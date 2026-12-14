#!/usr/bin/env python3
"""Verify exact CP335 q98b1 proof source against actual successful artifact.
Run only after CP310, CP298.5 and CP298.19, the replay script, and original CP334 Pos generator.
No new Lean certification is implied by source equality."""
from pathlib import Path
import hashlib,json,sys,re
w=Path(sys.argv[1]); d=w/'PathUAM'
expected=json.loads(Path(__file__).with_name('q98b1-frozen-hashes.json').read_text())
for k,h in expected.items():
    p=d/('PathEvenFiniteGapQ98B1'+k+'.lean')
    assert hashlib.sha256(p.read_bytes()).hexdigest()==h,(p,h)
p=d/'PathEvenFiniteGapQ98B1.lean'
s=p.read_text(); anchor='noncomputable section'
option='set_option linter.constructorNameAsVariable false\n\n'
assert s.count(anchor)==1 and option not in s
ns='PathUAM.EvenFiniteInteger.Certificates.q98_b1.'
assert re.findall(r'^#print axioms (\S+)',s,re.M)==[ns+'valid',ns+'positive_gap']
t=s.replace(anchor,option+anchor,1)
assert t.replace(option,'',1)==s
p.write_text(t)
print('CP338 exact 17 frozen q98b1 sources matched; wrapper only naming-linter setting added; no new kernel result')
