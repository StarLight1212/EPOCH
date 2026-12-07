"""Official-public AlgoTune adapter for the manuscript's eight-row search view.

The first eight official training rows form the complete public view used by
evaluation, challenge, and endpoint selection.  Official test rows are never
opened by this adapter.
"""
from __future__ import annotations
from epoch._source import source_path

from hashlib import sha256
import json
from pathlib import Path
import shutil
from time import monotonic
from typing import Callable

from epoch.benchmarks.experiment_benchmark import load_experiment_data
from epoch.runtime.experiment_replay import CandidatePolicyError, CandidateReplayError, replay_candidate_measured
from epoch.control.task import load_research_task, seal_research_task
from epoch.core.canonical import canonical_json, content_id
from epoch.adapters.algotune.evaluator import (BENCHMARK_PYTHON, ALGOTUNE_ROOT, _validate_batch,
                                      candidate_algotune_instance, score_measured_algotune)
from epoch.core.research_policy_v2 import Observation, artifact_hash

class OfficialAlgoTuneAdapter:
    def __init__(self, task_root: Path, output: Path, proposer: Callable[[dict], str], *,
                 warmups: int = 1, repetitions: int = 3):
        self.source = Path(task_root).resolve()
        self.output = Path(output).resolve()
        if self.output.exists():
            raise ValueError('adapter output must be new')
        self.task = load_research_task(self.source/'task.json')
        metadata = self.task.metadata
        if (metadata.get('source_repository') != 'https://github.com/oripress/AlgoTune.git'
                or metadata.get('source_license') != 'MIT'):
            raise ValueError('official AlgoTune provenance required')
        data = load_experiment_data(self.source/'public_data.json')
        if data['split'] != 'public' or data['metric'] != 'algotune_speedup':
            raise ValueError('only official public AlgoTune input allowed')
        if len(data['records']) != 8:
            raise ValueError('the manuscript protocol requires exactly eight public train rows')
        files = {name: sha256((self.source/name).read_bytes()).hexdigest() for name in self.task.public_files}
        if content_id(dict(sorted(files.items()))) != self.task.workspace_hash:
            raise ValueError('public task bytes drifted')
        for name in self.task.public_files:
            if (self.source/name).is_symlink():
                raise ValueError('public task symlinks are forbidden')
        if type(warmups) is not int or not 0 <= warmups <= 3 or type(repetitions) is not int or not 1 <= repetitions <= 9:
            raise ValueError('invalid measured replay protocol')
        self.warmups, self.repetitions = warmups, repetitions
        self.data, self.proposer = data, proposer
        self.scope = 'official_public_inputs_only'
        # Every gate uses the same frozen public view.  This does not create an
        # undocumented validation split or expose terminal test rows.
        rows = list(range(8))
        self.indices = {'evaluate': rows, 'challenge': rows, 'verify': rows}
        self.output.mkdir(parents=True)
        self.workspace = self.output/'workspace'
        self.workspace.mkdir()
        for name in self.task.public_files:
            target = self.workspace/name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.source/name, target)
        self.files = files
        self.source_task_id = metadata['source_task_id']
        official = ALGOTUNE_ROOT/'AlgoTuneTasks'/self.source_task_id/f'{self.source_task_id}.py'
        self.official_source = official
        self.evaluator_hash = content_id({
            'official_source_sha256': sha256(official.read_bytes()).hexdigest(),
            'scoring_source_sha256': sha256(source_path("epoch_algotune_evaluator").read_bytes()).hexdigest(),
            'replay_source_sha256': sha256(source_path("autoresearch_experiment_replay").read_bytes()).hexdigest()})
        self.events = []
        self.receipt = {'format':'epoch-official-algotune-policy-adapter','version':2,
                        'task_id':self.task.task_id,'task_package_sha256':seal_research_task(self.task),
                        'source_revision':metadata['source_revision'],'source_data_revision':metadata['source_data_revision'],
                        'public_files_sha256':files,'input_stage_indices':self.indices,
                        'evidence_role':'public_search_and_selection',
                        'warmups':warmups,'repetitions':repetitions,'hidden_or_test_rows_opened':False,
                        'model_calls_before_adapter_freeze':0,'evaluator_sha256':self.evaluator_hash,
                        'limitations':['stage partitions are public, not a newly invented holdout',
                                       'finite official-input verification is not a universal proof']}
        self.receipt['result_sha256'] = content_id(self.receipt)
        (self.output/'adapter-freeze.json').write_text(canonical_json(self.receipt)+'\n')

    def initial_artifact(self):
        return (self.workspace/self.task.artifact_contract.candidate_path).read_text()

    def propose(self, view):
        self._immutable()
        return self.proposer(view)

    def _immutable(self):
        for name, expected in self.files.items():
            if sha256((self.workspace/name).read_bytes()).hexdigest() != expected:
                raise ValueError('canonical public support was mutated')

    def _run(self, stage, artifact):
        self._immutable()
        rows = [self.data['records'][index] for index in self.indices[stage]]
        instances = tuple(row['instance'] for row in rows)
        digest = artifact_hash(artifact)
        candidates = self.output/'candidates'
        candidates.mkdir(exist_ok=True)
        candidate = candidates/f'{digest}.py'
        if candidate.exists() and candidate.read_text() != artifact:
            raise ValueError('candidate content-address collision')
        candidate.write_text(artifact)
        start = monotonic()
        decisions = []
        worker_attempts = 0
        oracle_calls = 0

        def validate(task_id, cases):
            nonlocal oracle_calls
            oracle_calls += 1
            answer = _validate_batch(task_id, cases)
            decisions.extend(answer)
            return answer

        try:
            # Same fresh-process worker for each stage. The native candidate
            # directory is deliberately different from the bound support root.
            worker_attempts = len(rows)*(self.warmups+self.repetitions)
            measured = replay_candidate_measured(candidate, instances,
                timeout_seconds=float(self.task.metadata.get('replay_timeout_seconds',600)),
                warmups=self.warmups,repetitions=self.repetitions,
                python_executable=BENCHMARK_PYTHON,instance_resolver=candidate_algotune_instance,
                support_root=self.workspace)
            result = score_measured_algotune(rows, measured, validator=validate)
            status, score = ('valid', result.score) if result.correct else ('method_failure', None)
            evidence = {'stage':stage,'failed_source_row_indices':[i for i,ok in zip(self.indices[stage],decisions) if not ok],
                        'output_sha256':content_id(tuple(item['result'] for item in measured)),
                        'all_official_oracle_decisions':decisions,'universal_claim':False}
        except (CandidatePolicyError, CandidateReplayError) as error:
            status, score = 'method_failure', None
            evidence = {'stage':stage,'candidate_error_class':type(error).__name__}
            # This upper bound is not mislabeled as a realized worker count.
            worker_attempts = None
        except Exception as error:
            status, score = 'infrastructure_invalid', None
            evidence = {'stage':stage,'infrastructure_error_class':type(error).__name__}
            worker_attempts = None
        observation = Observation(digest,self.evaluator_hash,content_id(instances),'public',status,score,
                                  self.scope,canonical_json(evidence))
        event = {'stage':stage,'candidate_sha256':digest,'input_rows':len(rows),
                 'completed_worker_executions':worker_attempts,'oracle_process_calls':oracle_calls,
                 'wall_seconds':monotonic()-start,'status':status,'observation_sha256':content_id(observation)}
        self.events.append(event)
        with (self.output/'evaluator-ledger.jsonl').open('a') as stream:
            stream.write(canonical_json(event)+'\n')
        return observation

    def evaluate(self, artifact): return self._run('evaluate',artifact)
    def challenge(self, artifact): return self._run('challenge',artifact)
    def verify(self, artifact): return self._run('verify',artifact)
