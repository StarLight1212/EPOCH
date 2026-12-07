"""Extract code artifacts without requiring unused metadata to be strings."""
import ast,re
from epoch.runtime.worker import _json_object

def parse_artifact(text):
    if not isinstance(text,str) or not text.strip():raise ValueError('empty artifact response')
    try:payload=_json_object(text)
    except ValueError:payload=None
    if payload is not None:
        code=payload.get('code');source='json_code'
        if not isinstance(code,str) or not code.strip():raise ValueError('missing JSON code artifact')
    else:
        fences=re.findall(r'```(?:python|py)?\s*\n(.*?)```',text,flags=re.DOTALL)
        if len(fences)>1:raise ValueError('ambiguous multiple code artifacts')
        code=fences[0] if fences else text
        source='python_fence' if fences else 'python_program'
    code=code.strip()+'\n'
    if len(code.encode())>100000:raise ValueError('artifact exceeds neutral code byte limit')
    try:ast.parse(code)
    except SyntaxError as error:raise ValueError('artifact is not valid Python syntax') from error
    return code,source
