"""Serial subprocess guard for local proof export and replay on Windows or Linux."""
import ctypes as ct
import os
from pathlib import Path
import signal
import subprocess as sp
import sys
import time

from serial import ROOT, memory, limit


if sys.platform == "win32":
    # A job tied to this process keeps the default kernel launched by Lake
    # within the same working set limits and lifetime as Lake.
    from ctypes.wintypes import BOOL, DWORD, HANDLE, LPCWSTR, LPVOID

    class Limits(ct.Structure):
        _fields_ = [
            ("process_time", ct.c_int64), ("job_time", ct.c_int64), ("flags", DWORD),
            ("min_ws", ct.c_size_t), ("max_ws", ct.c_size_t), ("count", DWORD),
            ("affinity", ct.c_size_t), ("priority", DWORD), ("scheduling", DWORD),
            ("io", ct.c_uint64 * 6), ("process_mem", ct.c_size_t), ("job_mem", ct.c_size_t),
            ("peak_process", ct.c_size_t), ("peak_job", ct.c_size_t),
        ]

    system = ct.WinDLL("kernel32", use_last_error=True)
    system.CreateJobObjectW.argtypes = [LPVOID, LPCWSTR]
    system.CreateJobObjectW.restype = HANDLE
    system.SetInformationJobObject.argtypes = [HANDLE, ct.c_int, LPVOID, DWORD]
    system.SetInformationJobObject.restype = BOOL
    system.AssignProcessToJobObject.argtypes = [HANDLE, HANDLE]
    system.AssignProcessToJobObject.restype = BOOL
    system.CloseHandle.argtypes = [HANDLE]
    system.QueryInformationJobObject.argtypes = [HANDLE, ct.c_int, LPVOID, DWORD, LPVOID]
    system.OpenProcess.argtypes = [DWORD, BOOL, DWORD]
    system.OpenProcess.restype = HANDLE
    system.IsProcessInJob.argtypes = [HANDLE, HANDLE, ct.POINTER(BOOL)]
    system.GetExitCodeProcess.argtypes = [HANDLE, ct.POINTER(DWORD)]
    system.SetProcessWorkingSetSizeEx.argtypes = [HANDLE, ct.c_size_t, ct.c_size_t, DWORD]

    class Members(ct.Structure):
        _fields_ = [("assigned", DWORD), ("count", DWORD), ("ids", ct.c_size_t * 16)]

    def cap_children(job, capped, budget):
        members = Members()
        if not system.QueryInformationJobObject(job, 3, ct.byref(members), ct.sizeof(members), None):
            raise ct.WinError(ct.get_last_error())
        live = set(members.ids[:members.count])
        capped.intersection_update(live)
        for pid in live - capped:
            # PROCESS_SET_QUOTA and PROCESS_QUERY_LIMITED_INFORMATION.
            handle = system.OpenProcess(0x1100, False, pid)
            if not handle:
                if ct.get_last_error() == 87:  # exited
                    continue
                raise ct.WinError(ct.get_last_error())
            try:
                # A short-lived subprocess can exit before OpenProcess. Never
                # apply a quota to an unrelated process that reused its ID.
                member = BOOL()
                if not system.IsProcessInJob(handle, job, ct.byref(member)):
                    raise ct.WinError(ct.get_last_error())
                if not member.value:
                    continue
                if not system.SetProcessWorkingSetSizeEx(handle, 32 << 20, budget, 4):
                    err, code = ct.get_last_error(), DWORD()
                    if system.GetExitCodeProcess(handle, ct.byref(code)) and code.value != 259:
                        continue
                    raise ct.WinError(err)
                capped.add(pid)
            finally:
                system.CloseHandle(handle)

    def attach(child, processes):
        job = system.CreateJobObjectW(None, None)
        if not job:
            raise ct.WinError(ct.get_last_error())
        caps = Limits()
        # KILL_ON_JOB_CLOSE and ACTIVE_PROCESS. Lean maps Mathlib's large
        # private tables. Cap resident memory on each process separately.
        caps.flags = 0x2000 | 0x8
        caps.count = processes
        if not (system.SetInformationJobObject(job, 9, ct.byref(caps), ct.sizeof(caps))
                and system.AssignProcessToJobObject(job, int(child._handle))):
            err = ct.get_last_error()
            system.CloseHandle(job)
            raise ct.WinError(err)
        return job


def guarded(argv, env, *, cwd=ROOT, budget_mib=6144, processes=2, output=None, merge=False):
    """Stream large NDJSON exports straight to disk. Capture other diagnostics."""
    budget = budget_mib << 20
    total, free = memory()
    if 0.24 * total + budget > total:
        raise RuntimeError("Requested memory budget is too high for this machine")
    if free < 0.24 * total + budget:
        print("Waiting for available physical memory", flush=True)
        while free < 0.24 * total + budget:
            time.sleep(15)
            total, free = memory()
    win = sys.platform == "win32"
    start = time.monotonic()
    peak = 0.0
    job = None
    with sp.Popen(argv, cwd=cwd, env=env, start_new_session=not win,
                  stdout=output if output else sp.PIPE,
                  stderr=sp.PIPE if output and not merge else sp.STDOUT) as child:
        try:
            if win:
                job = attach(child, processes)
            limit(child, budget)
            capped = {child.pid}
            while True:
                if job:
                    cap_children(job, capped, budget)
                total, free = memory()
                peak = max(peak, 100 * (1 - free / total))
                if peak >= 77:
                    raise RuntimeError(f"Stopped at {peak:.2f}% system memory")
                try:
                    out, err = child.communicate(timeout=0.12)
                    break
                except sp.TimeoutExpired:
                    pass
        finally:
            if job:
                system.CloseHandle(job)
            if child.poll() is None:
                if win:
                    child.kill()
                else:
                    os.killpg(child.pid, signal.SIGKILL)
                child.communicate()
    elapsed = round(time.monotonic() - start, 2)
    text = ((out or b"") + (err or b"")).decode("utf-8", errors="replace").replace("\r\n", "\n")
    return dict(exit=child.returncode, seconds=elapsed, max_system_pct=round(peak, 2), output=text)


def local_env(scratch, bin_dir):
    scratch.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, TMP=str(scratch), TEMP=str(scratch), TMPDIR=str(scratch),
               LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1", RAYON_NUM_THREADS="1")
    paths = [str(bin_dir), env["PATH"]]
    if sys.platform == "win32":
        # Lake 4.35 resolves git and env by invoking which, including on Windows.
        msys = Path(env.get("ProgramFiles", "C:/Program Files")) / "Git/usr/bin"
        if (msys / "which.exe").is_file():
            paths.append(str(msys))
    env["PATH"] = os.pathsep.join(paths)
    return env
