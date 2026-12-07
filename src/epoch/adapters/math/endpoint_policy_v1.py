"""Prespecified endpoint classification for the corrected fixed-objective study.

The caller must independently bind transport, artifacts and evaluator receipts.
This policy never chooses an alternative candidate or converts missing costs to zero.
"""
from math import isfinite

def classify_endpoint(*, budget_verified, resource_limits_satisfied, immutable_match, selected_sha256,
                      search_events, replay_rows, native_metric_good=None):
    evidence = {'native_metric_good': native_metric_good,
                'candidate_selection_changed_by_evaluator': False}
    if budget_verified is not True:
        return {**evidence, 'status': 'infrastructure_invalid', 'score': None,
                'reason': 'unverified or incomplete request accounting'}
    if resource_limits_satisfied is not True:
        return {**evidence, 'status': 'method_failure', 'score': 0.0,
                'reason': 'registered process resource limits were not satisfied'}
    if immutable_match is not True:
        return {**evidence, 'status': 'method_failure', 'score': 0.0,
                'reason': 'immutable public contract changed'}
    if not isinstance(selected_sha256, str) or len(selected_sha256) != 64:
        return {**evidence, 'status': 'method_failure', 'score': 0.0,
                'reason': 'no bound native-selected artifact'}
    bound = [row for row in search_events if row.get('candidate_sha256') == selected_sha256]
    if not bound:
        return {**evidence, 'status': 'method_failure', 'score': 0.0,
                'reason': 'selected artifact lacks an official search evaluation'}
    if len(replay_rows) != 2 or any(row.get('correct') is not True for row in replay_rows):
        return {**evidence, 'status': 'method_failure', 'score': 0.0,
                'reason': 'two correct endpoint replays required'}
    if any(row.get('candidate_sha256') != selected_sha256 for row in replay_rows):
        raise ValueError('replay evidence refers to a different selected artifact')
    scores = [row.get('score') for row in replay_rows]
    if any(type(value) not in (int, float) or not isfinite(value) or not 0 <= value <= 1 for value in scores):
        raise ValueError('malformed canonical replay score')
    outputs = [row.get('outputs_sha256') for row in replay_rows]
    if any(not isinstance(h, str) or len(h) != 64 for h in outputs):
        raise ValueError('missing canonical replay output hash')
    if scores[0] != scores[1] or outputs[0] != outputs[1]:
        return {**evidence, 'status': 'method_failure', 'score': 0.0,
                'reason': 'selected program is not repeatable under the fixed evaluator'}
    if not any(row.get('correct') is True and row.get('score') == scores[0] for row in bound):
        return {**evidence, 'status': 'method_failure', 'score': 0.0,
                'reason': 'clean endpoint does not reproduce an official search observation'}
    return {**evidence, 'status': 'verified_selected_endpoint', 'score': float(scores[0]),
            'reason': 'native-selected program bound to search and two identical official replays'}
