"""Isolated native v2 script-namespace and declared-timeout compatibility repair.

The pinned upstream interpreter remains on disk unchanged, under its own license.
Its method is transformed in memory at exactly one initialization expression.
This is an explicit adapter intervention, not an unmodified-upstream claim.
"""
import ast
import inspect
import json
import textwrap
from hashlib import sha256
from pathlib import Path

from epoch.core.canonical import canonical_json, content_id

UPSTREAM_INTERPRETER_SHA256 = '8e7c00573100c22384b8eefd72c87ee49fc2684907341ebd9ac5282a6c4ac7ad'
POLICY = 'native-v2-script-namespace-and-declared-timeout-v1'

def install_script_namespace():
    """Call at wrapper module import so macOS spawn children install it too."""
    from ai_scientist.treesearch import interpreter
    path = Path(interpreter.__file__)
    if sha256(path.read_bytes()).hexdigest() != UPSTREAM_INTERPRETER_SHA256:
        raise ValueError('unadmitted AI-Scientist-v2 interpreter source')
    original = interpreter.Interpreter._run_session
    if getattr(original, '_epoch_namespace_policy', None) == POLICY:
        return {'policy': POLICY, 'upstream_sha256': UPSTREAM_INTERPRETER_SHA256, 'already_installed': True}
    tree = ast.parse(textwrap.dedent(inspect.getsource(original)))
    targets = [node for node in ast.walk(tree) if isinstance(node, ast.AnnAssign)
               and isinstance(node.target, ast.Name) and node.target.id == 'global_scope']
    if len(targets) != 1 or not isinstance(targets[0].value, ast.Dict) or targets[0].value.keys:
        raise ValueError('pinned native global-scope initialization not found')
    targets[0].value = ast.parse(
        '{"__name__": "__main__", "__file__": str(self.working_dir / self.agent_file_name)}', mode='eval').body
    ast.fix_missing_locations(tree)
    namespace = dict(original.__globals__)
    exec(compile(tree, str(path) + ':epoch-script-namespace-v1', 'exec'), namespace)
    replacement = namespace['_run_session']
    replacement.__qualname__ = original.__qualname__
    replacement._epoch_namespace_policy = POLICY
    interpreter.Interpreter._run_session = replacement
    return {'policy': POLICY, 'upstream_sha256': UPSTREAM_INTERPRETER_SHA256, 'already_installed': False}

def prepare_repaired_workspace(task, root, *, seed, proxy_request_timeout_seconds=None):
    """Create fresh native control files; canonical public files stay unchanged."""
    from epoch.runtime.experiment_native import prepare_common_experiment_workspace
    from epoch.runtime.native import NativeWorkspace
    timeout = task.metadata.get('replay_timeout_seconds')
    if type(timeout) is not int or timeout < 1 or timeout * 1000 > task.limits.wall_ms:
        raise ValueError('v2 native timeout must fit the declared whole-cell wall budget')
    root = Path(root)
    originals = {name: sha256((root / name).read_bytes()).hexdigest() for name in task.public_files}
    prepared = prepare_common_experiment_workspace('ai-scientist-v2', task, root, seed=seed,
        proxy_request_timeout_seconds=proxy_request_timeout_seconds)
    config_path = root / 'native/ai-scientist-v2.yaml'
    config = config_path.read_text()
    if config.count('exec:\n  timeout: 30\n') != 1:
        raise ValueError('unrecognized native execution timeout template')
    config = config.replace('exec:\n  timeout: 30\n', f'exec:\n  timeout: {timeout}\n', 1)
    # Native selection and stage summaries otherwise fall back to gpt-4o.
    # Bind these real native model roles to the same frozen model as feedback.
    if config.count('  feedback:\n') != 1 or config.count('  vlm_feedback:\n') != 1 or config.count('  search:\n') != 1:
        raise ValueError('unrecognized native model-role configuration')
    feedback = config[config.index('  feedback:\n'):config.index('  vlm_feedback:\n')]
    extra = feedback.replace('  feedback:\n', '  summary:\n', 1) + feedback.replace('  feedback:\n', '  select_node:\n', 1)
    config = config.replace('  search:\n', extra + '  search:\n', 1)
    config_path.write_text(config)
    proposal_path = root / 'native/v2-task.json'
    proposal = json.loads(proposal_path.read_text())
    proposal['Experiments'].append(
        'Use the supervisor-returned public_score as the optimization metric. Preserve the '
        'run_public call and its experiment_data.npy output; self-reported alternative objectives '
        'do not replace official evaluation. The interpreter executes scripts with __name__ '
        'equal to __main__ and __file__ set to the actual candidate file.')
    proposal_path.write_text(canonical_json(proposal) + '\n')
    generated = dict(prepared.generated_files)
    for path in (config_path, proposal_path):
        generated[str(path.relative_to(root))] = sha256(path.read_bytes()).hexdigest()
    for name, digest in originals.items():
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise ValueError('canonical public file changed during adapter preparation')
    return NativeWorkspace('ai-scientist-v2', prepared.task_hash,
        content_id(dict(sorted(generated.items()))), generated)
