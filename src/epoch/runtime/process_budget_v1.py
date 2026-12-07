"""POSIX process-tree budgets with explicit sampling limits and wait4 evidence.

The 100 ms monitor is a measured supervisory ceiling, not a cgroup sandbox.
CPU accounting combines live self time and reaped-child time without counting
both a live child and its reaped contribution. Normal-exit wait4 is the final
kernel account. On forced termination, un-reaped descendants may be absent
from wait4, so sampled CPU is retained and exact total is explicitly unknown.
"""
import ctypes,errno,os,signal,subprocess,sys,time
from pathlib import Path
import psutil

class DarwinRusageV2(ctypes.Structure):
    # macOS SDK sys/resource.h, struct rusage_info_v2 (160 bytes).
    _fields_=[('uuid',ctypes.c_uint8*16)]+[(name,ctypes.c_uint64) for name in (
        'user','system','idle','interrupt','pageins','wired','resident','footprint',
        'start','exit','child_user','child_system','child_idle','child_interrupt',
        'child_pageins','child_elapsed','read','written')]

_libproc=ctypes.CDLL('/usr/lib/libproc.dylib',use_errno=True) if sys.platform=='darwin' else None
_darwin_tick_seconds=None
if _libproc is not None:
    _libproc.proc_pid_rusage.argtypes=[ctypes.c_int,ctypes.c_int,ctypes.c_void_p]
    _libproc.proc_pid_rusage.restype=ctypes.c_int
    class Timebase(ctypes.Structure):
        _fields_=[('numer',ctypes.c_uint32),('denom',ctypes.c_uint32)]
    clock=ctypes.CDLL('/usr/lib/libSystem.B.dylib').mach_timebase_info
    clock.argtypes=[ctypes.POINTER(Timebase)];clock.restype=ctypes.c_int
    scale=Timebase()
    if clock(ctypes.byref(scale)) or scale.denom==0:raise RuntimeError('Darwin CPU timebase unavailable')
    _darwin_tick_seconds=scale.numer/scale.denom/1e9

def process_cpu_with_reaped_children(process):
    if _libproc is not None:
        # psutil documents children_user/system as always zero on macOS.
        # Native counters use Mach absolute ticks; Apple silicon is not 1 ns
        # per tick. Validate this conversion against kernel wait4 in tests.
        usage=DarwinRusageV2()
        if _libproc.proc_pid_rusage(process.pid,2,ctypes.byref(usage))!=0:
            code=ctypes.get_errno()
            if code==errno.ESRCH:raise psutil.NoSuchProcess(process.pid)
            if code in (errno.EPERM,errno.EACCES):raise psutil.AccessDenied(process.pid)
            raise OSError(code,'proc_pid_rusage failed')
        return (usage.user+usage.system+usage.child_user+usage.child_system)*_darwin_tick_seconds
    cpu=process.cpu_times()
    return cpu.user+cpu.system+cpu.children_user+cpu.children_system

def snapshot_tree(root, known):
    total_cpu=0.0;rss=0;live=[]
    def visit(process):
        nonlocal total_cpu,rss
        try:
            identity=(process.pid,process.create_time())
            # Read the parent's accumulated child time BEFORE visiting live
            # children. A child reaped during the traversal is picked up by
            # the parent's next sample, rather than counted twice.
            total_cpu+=process_cpu_with_reaped_children(process)
            rss+=process.memory_info().rss
            known[identity]=process;live.append(identity)
            children=process.children()
        except (psutil.NoSuchProcess,psutil.ZombieProcess):return
        for child in children:visit(child)
    visit(root)
    return {'cpu_seconds':total_cpu,'aggregate_rss_bytes':rss,'live_identities':live}

def kill_owned_tree(root,known):
    # Freeze the root before walking descendants, including children that
    # called setsid(). Identity checks prevent PID-reuse kills.
    def signal_if_same(identity,process,sig):
        try:
            if process.pid not in (1,os.getpid()) and process.create_time()==identity[1]:
                process.send_signal(sig)
        except (psutil.NoSuchProcess,psutil.ZombieProcess):pass
    try:signal_if_same((root.pid,root.create_time()),root,signal.SIGSTOP)
    except psutil.NoSuchProcess:pass
    for _ in range(3):
        snapshot_tree(root,known)
        for identity,process in list(known.items()):signal_if_same(identity,process,signal.SIGSTOP)
    for identity,process in reversed(list(known.items())):signal_if_same(identity,process,signal.SIGKILL)

def supervise(command,*,cwd,log_path,wall_seconds,cpu_seconds,memory_bytes,
              interval=0.1,environment=None,descendant_shutdown_grace_seconds=2.0):
    if min(wall_seconds,cpu_seconds,memory_bytes,interval)<=0 or interval>0.5:
        raise ValueError('invalid process budget')
    if descendant_shutdown_grace_seconds < 0 or descendant_shutdown_grace_seconds > 10:
        raise ValueError('invalid descendant shutdown grace')
    started=time.monotonic();known={};peak_cpu=0.0;peak_rss=0;samples=0
    reason=None;usage=None;returncode=None;sampling_error=None
    with Path(log_path).open('w') as log:
        process=subprocess.Popen(command,cwd=cwd,env=environment,stdout=log,
                                 stderr=subprocess.STDOUT,start_new_session=True)
        root=psutil.Process(process.pid)
        try:
            while True:
                try:
                    sample=snapshot_tree(root,known);samples+=1
                    peak_cpu=max(peak_cpu,sample['cpu_seconds'])
                    peak_rss=max(peak_rss,sample['aggregate_rss_bytes'])
                except psutil.AccessDenied as error:
                    reason='resource_observation_invalid';sampling_error=type(error).__name__
                pid,status,account=os.wait4(process.pid,os.WNOHANG)
                if pid:
                    usage=account;returncode=os.waitstatus_to_exitcode(status);process.returncode=returncode
                    break
                elapsed=time.monotonic()-started
                if reason is None:
                    reason=('wall_budget_exhausted' if elapsed>=wall_seconds else
                            'cpu_budget_exhausted' if peak_cpu>=cpu_seconds else
                            'memory_budget_exhausted' if peak_rss>=memory_bytes else None)
                if reason:
                    kill_owned_tree(root,known)
                    _,status,usage=os.wait4(process.pid,0)
                    returncode=os.waitstatus_to_exitcode(status);process.returncode=returncode
                    break
                time.sleep(interval)
        except BaseException:
            kill_owned_tree(root,known)
            try:
                _,status,usage=os.wait4(process.pid,0);process.returncode=os.waitstatus_to_exitcode(status)
            except ChildProcessError:pass
            raise
    # Cleanup any still-live owned descendants even after an apparently normal
    # root exit; their presence invalidates the completion/resource account.
    def surviving_known_descendants():
        answer=[]
        for identity,p in known.items():
            try:
                if p.create_time()==identity[1] and p.is_running() and p.status()!=psutil.STATUS_ZOMBIE:
                    answer.append(identity[0])
            except (psutil.NoSuchProcess,psutil.ZombieProcess):pass
        return answer
    surviving=surviving_known_descendants()
    initial_surviving=list(surviving)
    grace_started=time.monotonic()
    while surviving and time.monotonic()-grace_started<descendant_shutdown_grace_seconds:
        time.sleep(min(interval,descendant_shutdown_grace_seconds))
        surviving=surviving_known_descendants()
    if surviving:
        kill_owned_tree(root,known)
        reason=reason or 'orphan_descendants_after_root_exit'
    kernel_cpu=usage.ru_utime+usage.ru_stime
    # A process can exit between samples; final kernel accounting still checks
    # its CPU cap. RSS is sampled aggregate resident memory, not address space.
    if reason is None and kernel_cpu>cpu_seconds:reason='cpu_budget_exhausted_at_exit'
    elapsed=time.monotonic()-started
    if reason is None and elapsed>wall_seconds:reason='wall_budget_exhausted_at_exit'
    return {'status':'completed' if reason is None and returncode==0 else
                     'process_failed' if reason is None else reason,
            'root_pid':process.pid,'returncode':returncode,
            'wall_seconds':elapsed,'sampled_cpu_seconds_max':peak_cpu,
            'kernel_reaped_cpu_seconds':kernel_cpu,
            'kernel_cpu_complete_for_owned_tree':reason is None and not initial_surviving,
            'sampled_aggregate_rss_bytes_max':peak_rss,
            'limits':{'wall_seconds':wall_seconds,'cpu_seconds':cpu_seconds,'aggregate_rss_bytes':memory_bytes},
            'sampling_interval_seconds':interval,'samples':samples,
            'observed_process_count':len(known),
            'observed_process_identities':[{'pid':p,'create_time':t} for p,t in known],
            'observed_orphans_at_exit':surviving,
            'observed_live_descendants_at_root_exit':initial_surviving,
            'descendant_shutdown_grace_seconds':descendant_shutdown_grace_seconds,
            'descendant_shutdown_grace_elapsed_seconds':time.monotonic()-grace_started,
            'sampling_error':sampling_error,
            'strict_kernel_memory_enforcement':False,
            'online_cpu_backend':'Darwin proc_pid_rusage v2' if _libproc else 'psutil parent and reaped-child counters',
            'darwin_tick_seconds':_darwin_tick_seconds,
            'measurement_scope':'supervised process tree; sampled RSS and CPU, final wait4 where complete'}
