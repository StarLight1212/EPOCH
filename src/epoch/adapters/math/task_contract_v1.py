"""Unadmitted canonical domain contract; never rewrites running workspaces."""
import ast
from hashlib import sha256
import yaml
from epoch.core.canonical import content_id

def compile_contract(workspace,row):
    if row['cell_id']!=content_id({k:v for k,v in row.items() if k!='cell_id'}):
        raise ValueError('prepared row seal mismatch')
    names=('official_config.yaml','official_evaluator.py','experiment.py')
    sources={};hashes={}
    for name in names:
        path=workspace/name
        if not path.is_file() or path.is_symlink():raise ValueError('missing or symlink contract source')
        data=path.read_bytes();hashes[name]=sha256(data).hexdigest()
        expected=row['public_file_sha256'].get(name)
        if expected is None or hashes[name]!=expected:raise ValueError('contract source drift: '+name)
        sources[name]=data.decode('utf-8')
    config=yaml.safe_load(sources['official_config.yaml'])
    prompt=config.get('prompt',{}).get('system_message') if isinstance(config,dict) else None
    if not isinstance(prompt,str) or not prompt.strip():raise ValueError('missing official domain prompt')
    functions={n.name for n in ast.parse(sources['experiment.py']).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) and n.name!='solve' and not n.name.startswith('_')}
    calls=set();tree=ast.parse(sources['official_evaluator.py']);trees=[tree]
    # Parse generated Python templates without evaluating any interpolation.
    for node in ast.walk(tree):
        if isinstance(node,ast.JoinedStr):
            template=''.join(v.value if isinstance(v,ast.Constant) and isinstance(v.value,str) else '__EPOCH_TEMPLATE_HOLE__' for v in node.values)
            if 'program.' in template:
                try:trees.append(ast.parse(template))
                except SyntaxError:raise ValueError('generated evaluator template cannot be parsed statically')
    for tree in trees:
        for n in ast.walk(tree):
            if isinstance(n,ast.Attribute) and isinstance(n.value,ast.Name) and n.value.id in ('program','module','candidate_module'):
                if n.attr in functions:calls.add(n.attr)
    if len(calls)!=1:raise ValueError('scored callable unresolved or ambiguous')
    entry=next(iter(calls))
    text=('Official fixed-objective mathematical task: '+row['task_id']+'\n\n'+prompt+
          '\n\nExecution contract:\nEdit only experiment.py. The official evaluator calls '+entry+
          '; preserve its supplied signature. Preserve this construction entrypoint as well as the supplied solve(instance) / run_public wrapper. '
          'The wrapper is not a replacement mathematical objective. Do not modify official evaluators or task data.\n')
    value={'format':'epoch-math-domain-contract-v1','task_id':row['task_id'],
           'entrypoint_resolution':'unique_static_program_function_reference_in_evaluator_or_template',
           'scored_entrypoint':entry,'official_prompt_verbatim':prompt,'text':text,'source_sha256':hashes,
           'text_sha256':sha256(text.encode()).hexdigest(),'production_admitted':False}
    value['result_sha256']=content_id(value)
    return value
