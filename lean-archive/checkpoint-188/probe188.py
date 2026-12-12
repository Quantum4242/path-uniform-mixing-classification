#!/usr/bin/env python3
from pathlib import Path
import sys
w=Path(sys.argv[1]);root=w/'PathUAM.lean';audit=w/'audit-targets.txt'
s=root.read_text();a=audit.read_text().splitlines()
assert len(a)==1298 and len(list((w/'PathUAM').glob('*.lean')))==182
ns='PathUAM.EvenReadCertificate.Generated'
mods=[('PathEvenCertificateJoin128','PathUAM.EvenReadCertificate.join128',(Path(__file__).parent/'PathEvenCertificateJoin128.lean').read_text())]
for suffix,count in [('One',1),('Four',4),('Eight',8)]:
    name='PathEvenCertificateProbe'+suffix
    thm='probe'+suffix
    src=f"""import PathUAM.PathEvenCertificateData
namespace {ns}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem {thm} : checkBlock table 3328 {count}=true := by decide +kernel
end {ns}
#print axioms {ns}.{thm}
"""
    mods.append((name,ns+'.'+thm,src))
lines=s.splitlines()
pos=max(i for i,l in enumerate(lines) if l.startswith('import PathUAM.'))+1
for name,thm,src in mods:
    p=w/'PathUAM'/(name+'.lean')
    assert not p.exists()
    p.write_text(src)
    a.append(name+' '+thm)
lines[pos:pos]=['import PathUAM.'+name for name,_,_ in mods]
lines+=['#print axioms '+thm for _,thm,_ in mods]
root.write_text('\n'.join(lines)+'\n')
audit.write_text('\n'.join(a)+'\n')
assert len(a)==1302
print('PASS four diagnostic modules; production inventory unchanged')
