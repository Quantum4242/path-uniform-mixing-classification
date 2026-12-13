#!/usr/bin/env python3
"""Diagnostic pilot: prove each of the q20,b0 histogram equalities independently.

Run after the CP278 sector isolation. The original universally quantified
coefficient theorem, coverage and positive-gap checks are unchanged.
Private helpers are transitively audited by checked_coefficients.
"""
from pathlib import Path
import re,sys
d=Path(sys.argv[1])/'PathUAM'
p=d/'PathEvenFiniteGapQ20B0.lean'
s=p.read_text(encoding='utf-8-sig')
keys=re.search(r'^def keys : Finset Key := \{\s*([\s\S]*?)\}',s,re.M)
assert keys is not None
vs=re.findall(r'!\[[^\]\n]+\]',keys[1])
assert len(vs)==len(set(vs))==13,vs
assert re.sub(r'!\[[^\]\n]+\]|[\s,]','',keys[1])==''
pat=r'^set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem checked_coefficients : ∀ k∈keys,lookup k=iNumerator (\d+) (true|false) 8 \(liftKey k\) := by\n  decide \+kernel$'
ms=list(re.finditer(pat,s,re.M))
assert len(ms)==1
m=ms[0]
n,b=m[1],m[2]
assert b=='false'
opts='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
parts=[]
for i,v in enumerate(vs):
    parts.append(opts+f'private theorem checkedKey{i} : lookup {v}=iNumerator {n} {b} 8 (liftKey {v}) := by\n  decide +kernel\n')
head=m[0].removesuffix('  decide +kernel')
body='  intro k hk\n  simp only [keys, Finset.mem_insert, Finset.mem_singleton] at hk\n  rcases hk with '+' | '.join(['rfl']*len(vs))+'\n'
body+=''.join(f'  · exact checkedKey{i}\n' for i in range(len(vs)))
t=s[:m.start()]+'\n'.join(parts)+'\n'+head+body.rstrip('\n')+s[m.end():]
audit=r'^#print axioms (\S+)[ \t]*$'
assert re.findall(audit,s,re.M)==re.findall(audit,t,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M)
# The other original declarations and all coefficient values are byte-identical.
assert t.startswith(s[:m.start()]) and t.endswith(s[m.end():])
p.write_text(t)
print('CP284 q20 b0: 13 separate exact kernel coefficient proofs; no new audit target')
