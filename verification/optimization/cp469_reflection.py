"""One-sector exact-type reflection candidate; leaves all original files untouched."""
import ast,collections,hashlib,json,re,sys
from pathlib import Path
def poly(s):
    s=re.sub(r'[()\s]','',s).replace('+-','-')
    if s[0] not in '+-':s='+'+s
    pieces=re.findall(r'([+-])([^+-]+)',s);assert ''.join(a+b for a,b in pieces)==s,s
    p=collections.Counter()
    for sign,t in pieces:
        if re.fullmatch(r'\d+',t):i,c=0,int(t)
        else:
            m=re.fullmatch(r'(?:(\d+)\*)?X(?:\^(\d+))?',t);assert m,t
            c,i=int(m[1] or 1),int(m[2] or 1)
        p[i]+=c if sign=='+' else -c
    return {k:v for k,v in p.items() if v}
def terms(p):return '['+','.join('('+str(k)+','+str(v)+')' for k,v in sorted(p.items()))+']'
w,out=map(Path,sys.argv[1:3]);out.mkdir(parents=True,exist_ok=True)
p=w/'PathUAM/PathEvenFiniteCases3Q130B1.lean';s=p.read_text()
assert hashlib.sha256(p.read_bytes()).hexdigest()=='f30a07313be5e5459d7905c79905f4d0c0674c6bbe4d168198faf4191fe50c1d'
cyc=(w/'PathUAM/PathEvenFiniteCyclotomic.lean').read_text()
phi=poly(re.search(r'^theorem cyc_260 : cyclotomic 260 ℚ = (.*?) := by',cyc,re.M)[1])
qs=re.findall(r'^private def quotientCol(\d+) : ℚ\[X\] := (.*)$',s,re.M)
assert [int(i) for i,_ in qs]==list(range(32))
Q=[poly(t) for _,t in qs]
M=ast.literal_eval(re.search(r'^def M\s*:[^\n]+? := (!\[.*?)(?=^\S|\Z)',s,re.M|re.S)[1].replace('!','').strip())
assert len(M)==96 and all(len(row)==32 for row in M)
for j,q in enumerate(Q):
    rhs=collections.Counter({i:M[i][j] for i in range(96) if M[i][j]})
    for i,a in phi.items():
        for k,b in q.items():rhs[i+k]+=a*b
    assert {k:v for k,v in rhs.items() if v}=={2*j+1:1,260-(2*j+1):1}
imports=s[:s.index('noncomputable section')]
defs=s[s.index('noncomputable section'):s.index('def free :')]
quot=s[s.index('set_option maxHeartbeats 0 in\nprivate def quotientCol0'):s.index('def decode :')]
head=s[s.index('theorem column_certificate'):s.index('  intro j\n',s.index('theorem column_certificate'))]
core=(Path(__file__).resolve().parent/'CP469IntegerPolynomial.lean').read_text()
decls='''private def cp469Cyc : CP469.Terms := @CYC@
private def cp469Quo : Fin 32 → CP469.Terms := @QUO@
private def cp469Col (j : Fin 32) : CP469.Terms :=
  List.ofFn (fun i : Fin 96 => (i.val,M i j))
private def cp469Lhs (j : Fin 32) : CP469.Terms :=
  [((sectorEmbedding 64 true j).val+1,1),
   (modulus 64*2-((sectorEmbedding 64 true j).val+1),1)]

theorem cp469_cyc : CP469.value cp469Cyc=cyclotomic (modulus 64*2) ℚ := by
  change CP469.value cp469Cyc=cyclotomic 260 ℚ
  rw [cyc_260]
  simp [cp469Cyc,CP469.value] <;> ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cp469_quo (j : Fin 32) : CP469.value (cp469Quo j)=Q j := by
  fin_cases j <;> norm_num [cp469Quo,CP469.value,Q,@QUOTIENTS@,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring

theorem cp469_col (j : Fin 32) :
    CP469.value (cp469Col j)=∑ i : Fin 96, C (M i j:ℚ)*X^i.val := by
  unfold cp469Col
  exact CP469.value_ofFn _

theorem cp469_lhs (j : Fin 32) :
    CP469.value (cp469Lhs j)=
      X^((sectorEmbedding 64 true j).val+1)+
      X^(modulus 64*2-((sectorEmbedding 64 true j).val+1)) := by
  simp [cp469Lhs,CP469.value]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cp469_checked (j : Fin 32) :
    CP469.zeroCoeffs (CP469.normalize
      (cp469Lhs j ++ CP469.negTerms (cp469Col j) ++
       CP469.negTerms (CP469.mulTerms cp469Cyc (cp469Quo j))))=true := by
  fin_cases j <;> decide +kernel

'''.replace('@CYC@',terms(phi)).replace('@QUO@','!['+','.join(terms(q) for q in Q)+']').replace('@QUOTIENTS@',','.join('quotientCol'+str(i) for i in range(32)))
body=head+'''  intro j
  have h := CP469.certificate (cp469Lhs j) (cp469Col j) cp469Cyc (cp469Quo j) (cp469_checked j)
  rw [cp469_lhs,cp469_col,cp469_cyc,cp469_quo] at h
  exact h
'''
core_names=['value_insert','value_normalize','value_zero','value_append','value_neg','value_shiftMul','value_mul','value_ofFn','certificate']
sector_names=['cp469_cyc','cp469_quo','cp469_col','cp469_lhs','cp469_checked','column_certificate']
names=['CP469.'+n for n in core_names]+['PathUAM.EvenFinitePrune.Concrete.q130_b1.'+n for n in sector_names]
outsource=imports+'\n'+core+'\n'+defs+quot+decls+'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'+body+'\nend q130_b1\nend PathUAM.EvenFinitePrune.Concrete\n'+''.join('#print axioms '+n+'\n' for n in names)
assert 'theorem row_certificate' not in outsource and 'theorem basis_certificate' not in outsource
(out/'CP469Reflection.lean').write_text(outsource)
(out/'targets.json').write_text(json.dumps(names))
print('CP469 PREPARED',len(names),'audit targets; candidate bytes',len(outsource.encode()))
