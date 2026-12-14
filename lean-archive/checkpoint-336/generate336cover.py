#!/usr/bin/env python3
"""CP336 generalize actually certified q80 direct Cover pattern.
Only use on explicitly selected unfinished monolithic Cover modules.
The generator is a candidate, not a new kernel certificate.
"""
from pathlib import Path
import hashlib,json,sys
w=Path(sys.argv[1]); archive=Path(sys.argv[2]); q,b=map(int,sys.argv[3:5])
assert b in (0,1) and q in (70,98,100,110,112,130,140)
assert (q,b)!=(70,0),'frozen actual Cover, do not regenerate'
def blob(p):
    raw=p.read_bytes()
    return hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
d=json.loads((archive/'checkpoint-336/cover-block-data.json').read_text())
assert d['sourceBlobs']==[blob(archive/'checkpoint-223/finite-reconstruction.json'),blob(archive/'checkpoint-229/exact-gap-moments.json')]
c,=[c for c in d['cases'] if (c['q'],c['b'])==(q,b)]
assert c['pairs']==c['relations']*c['marks']
p=archive/'checkpoint-333/repair333q80cover.py'
assert blob(p)=='0751005d055d00688882035f7cb38d177f4009cb'
s=p.read_text()
def change(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b,1)
change('q=80',f'q={q}')
change('assert b in (0,1)',f'assert b=={b}')
change('assert (n,len(rs))==((20,41) if b==0 else (19,25))',f"assert (n,len(rs))==({c['n']},{c['relations']})")
change('PathEvenFiniteGapQ80B{b}Cover',f'PathEvenFiniteGapQ{q}B'+'{b}Cover')
change('PathEvenFiniteGapQ80B{b}Base',f'PathEvenFiniteGapQ{q}B'+'{b}Base')
change('q80_b{b}',f'q{q}_b'+'{b}')
change('assert keys==table and len(keys)==17',f"assert keys==table and len(keys)=={c['keys']}")
change('assert feasible==(4389 if b==0 else 2982)',f"assert feasible=={c['viable']}")
change('blocksize=4',f"blocksize={c['blockSize']}")
s=s.replace('cp333','cp336').replace('CP333','CP336')
compile(s,'generated-cp336-cover','exec')
# The underlying exact guard refuses already split proofs and checks all
# independently enumerated keys again before writing any Lean source.
sys.argv=['generated-cp336-cover',str(w),str(archive),str(b)]
exec(compile(s,'generated-cp336-cover','exec'),{'__name__':'__main__'})
