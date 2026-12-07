"""Shared executable policy for new code/HPO adapters; never relabels old runs.

Adapters own scientific semantics and must execute public challenge/verifier
programs. A passed finite-input check only supports its declared scope, not a
universal mathematical theorem. Existing frozen workers do not use this module.
"""
from __future__ import annotations

from dataclasses import asdict, dataclass
from hashlib import sha256
import math
from pathlib import Path
from time import monotonic
from typing import Protocol

from epoch.core.canonical import content_id

VARIANTS = ('epoch', 'epoch-no-evidence-memory', 'epoch-no-falsifier',
            'epoch-no-proof-admission', 'epoch-no-phase-controller')

class ProposalBudgetExhausted(Exception):
    """The trusted transport exhausted a registered budget, not infrastructure."""

def artifact_hash(artifact: str) -> str:
    return sha256(artifact.encode()).hexdigest()

@dataclass(frozen=True)
class Observation:
    candidate_sha256: str
    evaluator_sha256: str
    input_sha256: str
    source_scope: str
    status: str  # valid, method_failure, infrastructure_invalid
    score: float | None
    claim_scope: str
    evidence: str
    evaluation_units: int | None = None

    def validate(self, artifact: str):
        if self.candidate_sha256 != artifact_hash(artifact):
            raise ValueError('observation belongs to a different candidate')
        for digest in (self.evaluator_sha256, self.input_sha256):
            if len(digest) != 64 or any(c not in '0123456789abcdef' for c in digest):
                raise ValueError('unbound evaluator or input')
        if self.source_scope not in ('train', 'dev', 'public'):
            raise ValueError('private/holdout/test evidence cannot guide search')
        if self.status not in ('valid', 'method_failure', 'infrastructure_invalid'):
            raise ValueError('unclassified observation')
        if not self.claim_scope or not self.evidence:
            raise ValueError('missing scientific scope or evidence')
        if self.evaluation_units is not None and (type(self.evaluation_units) is not int or self.evaluation_units < 0):
            raise ValueError('invalid realized evaluation cost')
        if self.status == 'infrastructure_invalid' and self.score is not None:
            raise ValueError('infrastructure outcome cannot have a score')
        if self.status == 'valid' and (isinstance(self.score, bool) or
                                     not isinstance(self.score, (float, int)) or
                                     not math.isfinite(self.score)):
            raise ValueError('valid observation requires a finite score')

class ResearchAdapter(Protocol):
    """Propose must use the passed view only; callbacks must execute their checks."""

    def propose(self, view: dict) -> str: ...
    def evaluate(self, artifact: str) -> Observation: ...
    def challenge(self, artifact: str) -> Observation: ...
    def verify(self, artifact: str) -> Observation: ...

@dataclass(frozen=True)
class Budget:
    proposals: int
    evaluations: int

    def __post_init__(self):
        if type(self.proposals) is not int or type(self.evaluations) is not int or self.proposals < 1 or self.evaluations < 3:
            raise ValueError('budget must allow initial public/verification and final verification')

def run_policy(adapter: ResearchAdapter, initial: str, *, budget: Budget, variant='epoch') -> dict:
    if variant not in VARIANTS:
        raise ValueError('unknown variant')
    features = {'evidence_memory': variant != 'epoch-no-evidence-memory',
                'falsifier': variant != 'epoch-no-falsifier',
                'proof_admission': variant != 'epoch-no-proof-admission',
                'phase_controller': variant != 'epoch-no-phase-controller'}
    started = monotonic()
    events, memory, seen = [], [], {artifact_hash(initial)}
    costs = {'proposals': 0, 'evaluate': 0, 'challenge': 0, 'verify': 0}
    remaining = budget.evaluations
    cost_function=getattr(adapter,'evaluation_cost',None)
    unit_costs={kind:cost_function(kind) if cost_function else 1 for kind in ('evaluate','challenge','verify')}
    if any(type(value) is not int or value<1 for value in unit_costs.values()):raise ValueError('invalid adapter evaluation cost')
    if remaining<unit_costs['evaluate']+2*unit_costs['verify']:raise ValueError('budget cannot fund initial and final verification')
    best, best_score, verified_fallback = initial, None, initial
    stagnation, failures = 0, 0
    status, reason = 'completed', 'proposal_budget_exhausted'
    final_observation = None

    class Infrastructure(Exception):
        pass

    def execute(kind, artifact):
        nonlocal remaining
        if remaining < unit_costs[kind]:
            raise RuntimeError('internal evaluation budget error')
        remaining -= unit_costs[kind]
        costs[kind] += 1
        t = monotonic()
        try:
            observation = getattr(adapter, kind)(artifact)
            observation.validate(artifact)
            actual = observation.evaluation_units
            if actual is not None:
                if actual > unit_costs[kind]:
                    raise ValueError('adapter exceeded declared evaluation cost')
                remaining += unit_costs[kind] - actual
        except Exception as error:
            events.append({'action': kind, 'candidate_sha256': artifact_hash(artifact),
                           'status': 'infrastructure_invalid', 'error_class': type(error).__name__,
                           'wall_seconds': monotonic()-t})
            raise Infrastructure from error
        events.append({'action': kind, 'observation': asdict(observation),
                       'wall_seconds': monotonic()-t})
        if observation.status == 'infrastructure_invalid':
            raise Infrastructure
        return observation

    try:
        initial_public = execute('evaluate', initial)
        initial_proof = execute('verify', initial)
        if initial_public.status != 'valid' or initial_proof.status != 'valid':
            status, reason = 'method_failure', 'initial_candidate_not_valid'
        else:
            best_score = initial_public.score
            final_observation = initial_proof
            for iteration in range(budget.proposals):
                # Reserve a final verifier call in every arm, including no-admission.
                next_cost = unit_costs['evaluate'] + int(features['falsifier'])*unit_costs['challenge'] + int(features['proof_admission'])*unit_costs['verify']
                if remaining < next_cost + unit_costs['verify']:
                    reason = 'evaluation_budget_reserved_for_final_verifier'
                    break
                phase = ('recover' if failures >= 2 else 'explore' if stagnation >= 2 else 'refine') if features['phase_controller'] else 'uncontrolled'
                view = {'iteration': iteration, 'current_artifact': best, 'current_score': best_score,
                        'phase': phase, 'remaining_evaluations': remaining,
                        'evidence': [dict(item) for item in memory] if features['evidence_memory'] else []}
                costs['proposals'] += 1
                try:
                    candidate = adapter.propose(view)
                except ProposalBudgetExhausted:
                    reason = 'registered_model_budget_exhausted'
                    break
                except Exception as error:
                    events.append({'action': 'propose', 'status': 'infrastructure_invalid', 'error_class': type(error).__name__})
                    raise Infrastructure from error
                if not isinstance(candidate, str) or not candidate.strip():
                    events.append({'action': 'propose', 'status': 'method_failure', 'reason': 'empty_or_invalid_artifact'})
                    failures += 1
                    continue
                digest = artifact_hash(candidate)
                events.append({'action': 'propose', 'iteration': iteration, 'candidate_sha256': digest,
                               'phase': phase, 'memory_records_supplied': len(view['evidence'])})
                if digest in seen:
                    events.append({'action': 'reject', 'reason': 'exact_artifact_duplicate', 'candidate_sha256': digest})
                    stagnation += 1
                    continue
                seen.add(digest)
                observation_start = len(events)
                public = execute('evaluate', candidate)
                decision = 'public_invalid'
                if public.status == 'valid':
                    decision = 'no_objective_gain'
                    if public.score > best_score:
                        challenge_ok = True
                        if features['falsifier']:
                            challenge = execute('challenge', candidate)
                            challenge_ok = challenge.status == 'valid'
                        if not challenge_ok:
                            decision = 'counterexample_found'
                        else:
                            proof_ok = True
                            if features['proof_admission']:
                                proof = execute('verify', candidate)
                                proof_ok = proof.status == 'valid'
                            if proof_ok:
                                best, best_score = candidate, public.score
                                if features['proof_admission']:
                                    verified_fallback, final_observation = candidate, proof
                                decision = 'accepted'
                            else:
                                decision = 'semantic_verifier_rejected'
                events.append({'action': 'decision', 'candidate_sha256': digest, 'decision': decision})
                memory.append({'candidate_sha256': digest, 'decision': decision, 'public_score': public.score,
                               'verified_observations': [e['observation'] for e in events[observation_start:] if 'observation' in e]})
                if decision == 'accepted':
                    stagnation, failures = 0, 0
                else:
                    stagnation += 1
                    failures += int(decision in ('public_invalid', 'counterexample_found', 'semantic_verifier_rejected'))
            final = execute('verify', best)
            if final.status != 'valid':
                status, reason = 'method_failure', 'final_semantic_verifier_rejected'
                best = verified_fallback
                best_score = None  # a rejected selected endpoint is not scored as the fallback's gain
            else:
                final_observation = final
    except Infrastructure:
        status, reason, best_score = 'infrastructure_invalid', 'adapter_or_evaluator_infrastructure', None
        best = verified_fallback
    result = {'format': 'epoch-shared-research-policy', 'version': 2,
              'method_architecture': 'epoch-shared-policy-v2',
              'policy_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
              'variant': variant, 'features': features, 'status': status, 'stop_reason': reason,
              'selected_artifact': best, 'selected_sha256': artifact_hash(best), 'public_score': best_score,
              'admitted_claim_scope': final_observation.claim_scope if final_observation is not None else None,
              'costs': costs, 'wall_seconds': monotonic()-started, 'events': events,
              'evaluation_unit_costs':unit_costs,'evaluation_budget_spent':budget.evaluations-remaining,
              'benchmark_claim_allowed': False,
              'integration_status': 'shared_core_only_pending_frozen_official_adapters_and_native_conformance'}
    result['result_sha256'] = content_id(result)
    return result
