"""Prospective final-request task contract guard; no transport or dispatch."""
import copy
from hashlib import sha256
from epoch.core.canonical import canonical_json,content_id

START='[EPOCH_CANONICAL_TASK '
END='[/EPOCH_CANONICAL_TASK]'

def contract_block(contract):
    if contract.get('result_sha256')!=content_id({k:v for k,v in contract.items() if k!='result_sha256'}):
        raise ValueError('contract seal mismatch')
    text=contract.get('text')
    if not isinstance(text,str) or sha256(text.encode()).hexdigest()!=contract.get('text_sha256'):
        raise ValueError('contract text hash mismatch')
    if START in text or END in text:raise ValueError('reserved delimiter in contract')
    return START+contract['text_sha256']+']\n'+text+'\n'+END

def validate_request(payload,contract,*,max_bytes):
    if type(max_bytes)!=int or max_bytes<=0:raise ValueError('positive byte budget required')
    block=contract_block(contract)
    messages=payload.get('messages') if isinstance(payload,dict) else None
    if not isinstance(messages,list) or not messages:raise ValueError('messages required')
    systems=[];starts=0;ends=0
    for message in messages:
        if not isinstance(message,dict):raise ValueError('invalid message')
        value=message.get('content')
        if value is None:continue
        if not isinstance(value,str):raise ValueError('unsupported nontext content')
        starts+=value.count(START);ends+=value.count(END)
        if message.get('role')=='system':systems.append(value)
    if starts!=1 or ends!=1 or sum(s.count(block) for s in systems)!=1:
        raise ValueError('missing, altered, misplaced or duplicate task contract')
    encoded=canonical_json(payload).encode()
    if len(encoded)>max_bytes:raise ValueError('request byte budget exceeded; no truncation allowed')
    return {'request_sha256':sha256(encoded).hexdigest(),'request_bytes':len(encoded),
        'contract_text_sha256':contract['text_sha256'],'production_admitted':False,
        'token_budget_verified':False}

def attach_contract(payload,contract,*,max_bytes):
    result=copy.deepcopy(payload);messages=result.get('messages')
    if not isinstance(messages,list) or not messages:raise ValueError('messages required')
    for message in messages:
        content=message.get('content') if isinstance(message,dict) else None
        if isinstance(content,str) and (START in content or END in content):raise ValueError('contract already present')
    block=contract_block(contract)
    system=next((m for m in messages if m.get('role')=='system'),None)
    if system is None:messages.insert(0,{'role':'system','content':block})
    else:
        if not isinstance(system.get('content'),str):raise ValueError('system content must be text')
        system['content']+='\n\n'+block
    receipt=validate_request(result,contract,max_bytes=max_bytes)
    return result,receipt
