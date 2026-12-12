#!/usr/bin/env python3
"""Emit actual row-local proofs; no import or reduction of the table in Lean.
Diagnostic subset includes the first 192 rows and the dependency closure
of the previously failing row 3328. Every reference must point backwards."""
from pathlib import Path
import re,sys
w=Path(sys.argv[1]); targets=Path(sys.argv[2])
data=(w/'PathUAM'/'PathEvenCertificateData.lean').read_text()
rx=re.compile(r'^⟨(⟨.*⟩),(\[[^\]]*\]),(\[[^\]]*\])⟩,?$')
rows=[]
for line in data.splitlines():
    line=line.strip()
    if not line.startswith('⟨⟨'): continue
    m=rx.fullmatch(line)
    assert m, line[:200]
    key,coeff,refs=m.groups()
    refs=[int(x.strip()) for x in refs[1:-1].split(',') if x.strip()]
    assert all(0<=j<len(rows) for j in refs), (len(rows),refs)
    rows.append((key,coeff,refs))
assert len(rows)==6473,len(rows)
wanted=set(range(192))|{3328}
todo=list(wanted)
while todo:
    i=todo.pop()
    for j in rows[i][2]:
        if j not in wanted:
            wanted.add(j);todo.append(j)
ns='PathUAM.EvenReadCertificate.GeneratedLocal'
mod=lambda i: f'PathEvenLocalRows{i//64:03d}'
groups={}
for i in sorted(wanted): groups.setdefault(mod(i),[]).append(i)
audit=w/'audit-targets.txt'; root=w/'PathUAM.lean'
a=audit.read_text().splitlines(); lines=root.read_text().splitlines()
assert len(a)==1325
pos=max(i for i,l in enumerate(lines) if l.startswith('import PathUAM.'))+1
for name,indices in groups.items():
    deps=sorted({mod(j) for i in indices for j in rows[i][2] if mod(j)!=name})
    out=['import PathUAM.PathEvenLocalCertificate']+['import PathUAM.'+d for d in deps]
    out+=['','noncomputable section','namespace '+ns,'open EvenPolynomialRead','','set_option maxRecDepth 10000','set_option maxHeartbeats 2000000','']
    for i in indices:
        k,p,refs=rows[i]
        literal='['+','.join('('+rows[j][0]+','+rows[j][1]+')' for j in refs)+']'
        out += [f'theorem row_{i} (x : ℝ) : value x {p}=semantic x {k} := by',
                f'  apply local_row_sound x {k} {p} {literal}']
        if not refs:
            out+=['  · simp']
        else:
            out+=['  · intro z hz','    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz']
            if len(refs)==1:
                out+=['    subst z',f'    exact row_{refs[0]} x']
            else:
                out+=['    rcases hz with '+'|'.join(['rfl']*len(refs))]
                out += [f'    · exact row_{j} x' for j in refs]
        out+=['  · decide +kernel','']
        a.append(name+' '+ns+f'.row_{i}')
    out+=['end '+ns]+[f'#print axioms {ns}.row_{i}' for i in indices]
    path=w/'PathUAM'/(name+'.lean')
    assert not path.exists()
    path.write_text('\n'.join(out)+'\n')
    print(name,'rows',len(indices),'deps',len(deps),'bytes',path.stat().st_size)
lines[pos:pos]=['import PathUAM.'+name for name in groups]
lines += [f'#print axioms {ns}.row_{i}' for i in sorted(wanted)]
root.write_text('\n'.join(lines)+'\n');audit.write_text('\n'.join(a)+'\n')
targets.write_text('\n'.join(groups)+'\n')
print('LOCAL PROBE:',len(wanted),'of',len(rows),'rows in',len(groups),'modules; max references',max(len(rows[i][2]) for i in wanted))
