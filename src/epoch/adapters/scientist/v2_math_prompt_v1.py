"""Explicit task-domain adaptation of pinned v2 prompts for CPU mathematics.

This is an adapted baseline, not unchanged scientific-model-training prompts.
Search, code generation, review and node selection implementations are retained.
"""
from hashlib import sha256
from pathlib import Path

SOURCES = {
    'agent_manager.py': '3abbc08428be8345baa106045bcbc82fcff115634579b11436a8181707208c89',
    'parallel_agent.py': '57d17fcf00509fef1756ac14b22992f9da66447c4ed97cb7b5a4fec031d6ed4e',
}
POLICY = 'native-v2-public-math-contract-prompts-v1'

def install_math_contract_prompts():
    from ai_scientist.treesearch import agent_manager, parallel_agent
    for module in (agent_manager, parallel_agent):
        path = Path(module.__file__)
        if sha256(path.read_bytes()).hexdigest() != SOURCES[path.name]:
            raise ValueError('unadmitted native prompt source')
    cls = agent_manager.AgentManager
    original = cls._get_task_desc_str
    if getattr(original, '_epoch_math_contract_policy', None) == POLICY:
        return {'policy': POLICY, 'already_installed': True}

    def description(self):
        rendered = original(self)
        requirements = self.task_desc.get('Experiments', [])
        if not isinstance(requirements, list) or any(not isinstance(item, str) for item in requirements):
            raise ValueError('public task requirements must be strings')
        return rendered + '\nPublic executable task requirements:\n' + '\n'.join(requirements) + '\n'

    def environment(self):
        return {'Installed Packages': 'This is a CPU mathematical-construction task. NumPy, SciPy and JAX are available. '
                'PyTorch is not installed. Do not assume other packages are available or install dependencies. '
                'Use the supplied official evaluator; the public task requirements specify the objective.'}

    def implementation(self):
        return {'Implementation guideline': [
            'Return one self-contained Python candidate preserving the supplied callable interface and official construction entrypoints.',
            'Preserve the supplied epoch_task_api run_public call and solve(instance) interface. The native interpreter sets __name__ to __main__ and supplies __file__.',
            'The authoritative objective is the supervisor-returned public_score with correctness true. Do not substitute density, area, training loss, or a self-reported score.',
            'run_public writes working/experiment_data.npy containing epoch_public metrics/public_score and correctness. Preserve this output; do not overwrite it with invented metrics.',
            'This fixed objective requires no model training, synthetic datasets, validation epochs or GPU operations.',
            f'Complete each candidate within {self.cfg.exec.timeout} seconds and the shared experiment budget.',
            'Use the actual execution error and official public feedback to debug failed candidates.',
        ]}

    description._epoch_math_contract_policy = POLICY
    cls._get_task_desc_str = description
    parallel_agent.MinimalAgent._prompt_environment = property(environment)
    parallel_agent.MinimalAgent._prompt_impl_guideline = property(implementation)
    return {'policy': POLICY, 'already_installed': False, 'source_hashes': SOURCES,
            'changed_surfaces': ['task requirement rendering', 'environment description', 'domain implementation instructions'],
            'native_search_policy_modified': False, 'upstream_files_modified': False}
