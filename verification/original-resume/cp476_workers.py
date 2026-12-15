"""Memory-aware scheduling; do not modify the pinned verifier or source."""
import json,os,sys
from pathlib import Path
w=Path(sys.argv[1])
state=json.loads((w/'fresh-certification/state.json').read_text())
pending={p.stem:p for p in (w/'PathUAM').glob('*.lean') if p.stem not in state['status']}
cpu=len(os.sched_getaffinity(0))
memory=int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemTotal:')))*1024
for x in ('/sys/fs/cgroup/memory.max','/sys/fs/cgroup/memory/memory.limit_in_bytes'):
    p=Path(x)
    if p.exists() and p.read_text().strip().isdigit():memory=min(memory,int(p.read_text()))
heavy=any(p.stat().st_size>=100000 or n.endswith(('Coeff','Cover')) for n,p in pending.items())
jobs=2 if cpu>=2 and (memory>=24*1024**3 or (memory>=12*1024**3 and not heavy)) else 1
print(f'CP476 resources cpu={cpu}, memory={memory}, heavy_remaining={heavy}, pending={len(pending)}, workers={jobs}',file=sys.stderr)
print(jobs)
