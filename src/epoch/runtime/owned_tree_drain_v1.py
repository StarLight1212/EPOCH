"""Bounded acknowledgement for a previously observed owned tree.

Not a sandbox and not a complete accounting guarantee. Caller must supply
only identities obtained by snapshot_tree for its own launched root.
"""
import math,time
import psutil
from epoch.runtime.process_budget_v1 import kill_owned_tree

def drain_observed_tree(root,known,*,deadline):
    if not math.isfinite(deadline):raise ValueError('finite absolute deadline required')
    kill_owned_tree(root,known)
    def remaining():
        result=[]
        for identity,p in known.items():
            try:
                if p.create_time()==identity[1] and p.is_running() and p.status()!=psutil.STATUS_ZOMBIE:result.append(identity[0])
            except (psutil.NoSuchProcess,psutil.ZombieProcess):pass
        return sorted(set(result))
    live=remaining()
    while live and time.monotonic()<deadline:
        time.sleep(min(.01,max(0,deadline-time.monotonic())))
        live=remaining()
    return {'status':'OBSERVED_TREE_QUIESCENT' if not live else 'OBSERVED_TREE_DRAIN_INCOMPLETE',
        'remaining_observed_pids':live,'observed_identities':len(known),
        'returned_after_deadline':time.monotonic()>deadline,
        'all_descendants_observed_claim':False,'kernel_accounting_complete_claim':False,
        'all_children_reaped_claim':False}
