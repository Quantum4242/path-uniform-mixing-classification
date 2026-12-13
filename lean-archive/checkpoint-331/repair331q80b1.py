from pathlib import Path
import re,hashlib
from collections import Counter
import sys
w=Path(sys.argv[1])
d=w/'PathUAM'
root=w/'PathUAM.lean'
audit=w/'audit-targets.txt'
stem='PathEvenFiniteGapQ80B1Pos'
ns='PathUAM.EvenFiniteInteger.Certificates.q80_b1'
p=d/(stem+'.lean')
base=d/'PathEvenFiniteGapQ80B1Base.lean'
old="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem positive_integer : 0<fastGap true 79 (-524322671488) literalR lookup := by\n  decide +kernel"
common="def cp331MarkRow : EvenCorrection.Mark 19 → Fin 19\n  | .inl i => i\n  | .inr (.inl i) => i\n  | .inr (.inr (p,_)) => p.val.1\n\ndef cp331BlockIndex (x : EvenCorrection.Mark 19) : Fin 10 :=\n  ⟨(cp331MarkRow x).val / 2, by\n    have h := (cp331MarkRow x).isLt\n    omega⟩\n\ndef cp331BlockError (i : Fin 10) : ℤ :=\n  ∑ x : EvenCorrection.Mark 19, if cp331BlockIndex x=i then\n    |targetInteger true (-524322671488) x-fastMoment literalR lookup (EvenMarks.code x)| else 0\n\ntheorem cp331_sum_blocks : (∑ i : Fin 10,cp331BlockError i) =\n    ∑ x : EvenCorrection.Mark 19,\n      |targetInteger true (-524322671488) x-fastMoment literalR lookup (EvenMarks.code x)| := by\n  unfold cp331BlockError\n  rw [Finset.sum_comm]\n  apply Finset.sum_congr rfl\n  intro x _\n  rw [Finset.sum_eq_single (cp331BlockIndex x)]\n  · simp\n  · intro i _ hi\n    simp [Ne.symm hi]\n  · simp\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cp331_mass_checked : fastMoment literalR lookup 0 = 31394612919768 := by\n  decide +kernel"
blocks=["set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cp331_error_0 : cp331BlockError 0 = 453748388068 := by\n  decide +kernel","set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cp331_error_1 : cp331BlockError 1 = 288338624796 := by\n  decide +kernel","set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cp331_error_2 : cp331BlockError 2 = 358826326708 := by\n  decide +kernel","set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cp331_error_3 : cp331BlockError 3 = 227767658436 := by\n  decide +kernel","set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cp331_error_4 : cp331BlockError 4 = 263904265348 := by\n  decide +kernel","set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cp331_error_5 : cp331BlockError 5 = 167196692076 := by\n  decide +kernel","set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cp331_error_6 : cp331BlockError 6 = 168982203988 := by\n  decide +kernel","set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cp331_error_7 : cp331BlockError 7 = 106625725716 := by\n  decide +kernel","set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cp331_error_8 : cp331BlockError 8 = 74060142628 := by\n  decide +kernel","set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem cp331_error_9 : cp331BlockError 9 = 32581332434 := by\n  decide +kernel"]
final="private def cp331BlockTable : Fin 10 → ℤ := ![453748388068,288338624796,358826326708,227767658436,263904265348,167196692076,168982203988,106625725716,74060142628,32581332434]\n\nprivate theorem cp331_block_table (i : Fin 10) : cp331BlockError i=cp331BlockTable i := by\n  fin_cases i\n  · exact cp331_error_0\n  · exact cp331_error_1\n  · exact cp331_error_2\n  · exact cp331_error_3\n  · exact cp331_error_4\n  · exact cp331_error_5\n  · exact cp331_error_6\n  · exact cp331_error_7\n  · exact cp331_error_8\n  · exact cp331_error_9\n\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem positive_integer : 0<fastGap true 79 (-524322671488) literalR lookup := by\n  unfold fastGap\n  rw [cp331_mass_checked,←cp331_sum_blocks]\n  simp_rw [cp331_block_table]\n  have h : (∑ i : Fin 10,cp331BlockTable i)=2142031360198 := by decide +kernel\n  rw [h]\n  decide +kernel"
s=p.read_text()
assert s.count(old)==1
assert s.count('namespace q80_b1\n')==1
assert 'import PathUAM.PathEvenFiniteGapQ80B1Base\n' in s
pat=r'^#print axioms (\S+)[ \t]*$'
imp=r'^import PathUAM\.(\w+)[ \t]*$'
assert re.findall(pat,s,re.M)==[ns+'.positive_integer']
head,tail=s.split(old)
assert tail.strip().startswith('end q80_b1')
assert re.findall(pat,tail,re.M)==[ns+'.positive_integer']
def add_imports(t,mods):
    i=list(re.finditer(imp,t,re.M))[-1].end()
    return t[:i]+''.join('\nimport PathUAM.'+x for x in mods)+t[i:]
def module(h,body,names):
    return h+body+'\n\nend q80_b1\nend PathUAM.EvenFiniteInteger.Certificates\n'+''.join('#print axioms '+ns+'.'+x+'\n' for x in names)
cn=stem+'Blocks'
bn=[stem+'Block'+str(i).zfill(2) for i in range(10)]
new={cn:module(head,common,['cp331_sum_blocks','cp331_mass_checked'])}
for i,n in enumerate(bn):
    new[n]=module(add_imports(head,[cn]),blocks[i],['cp331_error_'+str(i)])
updated=add_imports(head,[cn]+bn)+final+tail
assert re.findall(pat,updated,re.M)==re.findall(pat,s,re.M)
original_rows=[tuple(x.split()) for x in audit.read_text().splitlines() if x.strip()]
original_root=root.read_text()
extra=[(n,t) for n,source in new.items() for t in re.findall(pat,source,re.M)]
assert len(extra)==12 and len(new)==11
assert len(set(t for _,t in original_rows+extra))==len(original_rows)+len(extra)
assert not any((d/(n+'.lean')).exists() for n in new)
guard=r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s'
assert all(not re.search(guard,x,re.M) for x in [updated,*new.values()])
old_base=hashlib.sha256(base.read_bytes()).hexdigest()
for n,source in new.items():
    (d/(n+'.lean')).write_text(source)
p.write_text(updated)
root.write_text(add_imports(original_root,list(new))+'\n'+''.join('#print axioms '+t+'\n' for _,t in extra))
audit.write_text(''.join(n+' '+t+'\n' for n,t in original_rows+extra))
assert hashlib.sha256(base.read_bytes()).hexdigest()==old_base
assert set(re.findall(imp,root.read_text(),re.M))=={q.stem for q in d.glob('*.lean')}=={n for n,t in original_rows+extra}
assert Counter(re.findall(pat,root.read_text(),re.M))==Counter(re.findall(pat,original_root,re.M))+Counter(t for _,t in extra)
print('CP331 q80b1 Pos: 10 disjoint two-row blocks, 11 diagnostic modules, 12 diagnostic audit names; original positive_integer unchanged')
print('CP331 Pos sha256',hashlib.sha256(p.read_bytes()).hexdigest())
