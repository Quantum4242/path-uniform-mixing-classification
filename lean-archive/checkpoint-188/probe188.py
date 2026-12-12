#!/usr/bin/env python3
"""Ephemeral diagnostic modules: never replace any production certificate."""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]);root=w/'PathUAM.lean';audit=w/'audit-targets.txt'
s=root.read_text();a=audit.read_text().splitlines()
assert len(a)==1298 and len(list((w/'PathUAM').glob('*.lean')))==182
ns='PathUAM.EvenReadCertificate.Generated'
p=w/'PathUAM'/'PathEvenCertificateJoin128.lean'
p.write_text((Path(__file__).parent/'PathEvenCertificateJoin128.lean').read_text())
imps=list(re.finditer(r'^import PathUAM\.\w+[ \t]* in [('One',3328,1),('Four',3328,4),('Eight',3328,8)]:
    name='PathEvenCertificateProbe'+suffix
    thm='probe'+suffix
    text=f"""import PathUAM.PathEvenCertificateData

namespace {ns}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem {thm} : checkBlock table {start} {count}=true := by decide +kernel

end {ns}
#print axioms {ns}.{thm}
"""
    p=w/'PathUAM'/(name+'.lean')
    assert not p.exists()
    p.write_text(text)
    imps=list(re.finditer(r'^import PathUAM\.\w+[ \t]*$',s,re.M))
    pos=imps[-1].end()
    s=s[:pos]+'\nimport PathUAM.'+name+s[pos:]
    s=s.rstrip()+f'\n#print axioms {ns}.{thm}\n'
    a.append(f'{name} {ns}.{thm}')
root.write_text(s)
audit.write_text('\n'.join(a)+'\n')
print('PASS three ephemeral diagnostic modules; production inventory unchanged in archive')
,s,re.M))
pos=imps[-1].end()
s=s[:pos]+'\nimport PathUAM.PathEvenCertificateJoin128'+s[pos:]
s=s.rstrip()+'\n#print axioms PathUAM.EvenReadCertificate.join128\n'
a.append('PathEvenCertificateJoin128 PathUAM.EvenReadCertificate.join128')
for suffix,start,count in [('One',3328,1),('Four',3328,4),('Eight',3328,8)]:
    name='PathEvenCertificateProbe'+suffix
    thm='probe'+suffix
    text=f"""import PathUAM.PathEvenCertificateData

namespace {ns}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem {thm} : checkBlock table {start} {count}=true := by decide +kernel

end {ns}
#print axioms {ns}.{thm}
"""
    p=w/'PathUAM'/(name+'.lean')
    assert not p.exists()
    p.write_text(text)
    imps=list(re.finditer(r'^import PathUAM\.\w+[ \t]*$',s,re.M))
    pos=imps[-1].end()
    s=s[:pos]+'\nimport PathUAM.'+name+s[pos:]
    s=s.rstrip()+f'\n#print axioms {ns}.{thm}\n'
    a.append(f'{name} {ns}.{thm}')
root.write_text(s)
audit.write_text('\n'.join(a)+'\n')
print('PASS three ephemeral diagnostic modules; production inventory unchanged in archive')
