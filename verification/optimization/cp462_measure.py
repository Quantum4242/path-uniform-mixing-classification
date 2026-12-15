#!/usr/bin/env python3
"""Measure a required build command once, without changing its proof or exit status.
Usage: python cp462_measure.py metrics.json -- lean ...
Linux GNU time required. Each concurrent module gets its own metrics file.
The recorded RSS is peak resident size of the measured command, not aggregate
RSS of an entire parallel CI job. Cold/warm cache and runner metadata must
be recorded by the calling workflow; do not compare unmatched environments.
"""
import json, os, platform, subprocess, sys, tempfile, time
from pathlib import Path

def main():
    if len(sys.argv)<4 or sys.argv[2]!='--':
        raise SystemExit('usage: cp462_measure.py metrics.json -- command ...')
    dest=Path(sys.argv[1]); cmd=sys.argv[3:]
    dest.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='cp462-time-') as td:
        raw=Path(td)/'time.txt'
        begin=time.monotonic()
        result=subprocess.run(['/usr/bin/time','-o',str(raw),'-f','%e\t%U\t%S\t%M\t%x','--',*cmd])
        elapsed=time.monotonic()-begin
        data={'command':cmd,'exit':result.returncode,'wall_seconds':elapsed,
              'cpu_user_seconds':None,'cpu_system_seconds':None,'peak_rss_kib':None,
              'logical_cpus':os.cpu_count(),'machine':platform.machine(),
              'runner_os':os.environ.get('RUNNER_OS'),'runner_arch':os.environ.get('RUNNER_ARCH'),
              'image_version':os.environ.get('ImageVersion')}
        if raw.is_file():
            fields=raw.read_text().splitlines()[-1].split('\t')
            if len(fields)==5:
                try:
                    wall,user,system,rss,code=fields
                    data.update(gnu_wall_seconds=float(wall),cpu_user_seconds=float(user),cpu_system_seconds=float(system),peak_rss_kib=int(rss),gnu_exit=int(code))
                except ValueError: pass
        tmp=dest.with_suffix(dest.suffix+'.tmp');tmp.write_text(json.dumps(data,indent=2)+'\n');tmp.replace(dest)
    return result.returncode if result.returncode>=0 else 128-result.returncode
if __name__=='__main__':sys.exit(main())
