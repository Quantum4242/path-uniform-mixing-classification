from pathlib import Path
import re,sys
w=Path(sys.argv[1])
p=w/'PathUAM'/'PathEvenSectorInventory.lean'
s=p.read_text()
a='  have H := no_relation_le_four m (extend e c) h3'
b='  have H := EvenMixedLocalization.no_relation_le_four m (extend e c) h3'
assert s.count(a)==1
p.write_text(s.replace(a,b))
p=w/'PathUAM'/'PathEvenEnvelopeBridge.lean'
s=p.read_text()
a='  fin_cases p <;> cases b <;> norm_num [patternBound,patternDeviation,Matrix.cons_val_zero,Matrix.cons_val_succ]\n  all_goals first | '+' | '.join(f'exact bound_{b}_{p} n hn' for p in range(7) for b in range(2))
b='  fin_cases p\n'+ '\n'.join(f'  · cases b\n    · exact bound_0_{i} n hn\n    · exact bound_1_{i} n hn' for i in range(7))
assert s.count(a)==1
t=s.replace(a,b)
assert t.count('set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem grouped_pattern_bound')==1
t=t.replace('set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\ntheorem grouped_pattern_bound','set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 10000 in\ntheorem grouped_pattern_bound')
assert re.findall(r'^#print axioms .+$',s,re.M)==re.findall(r'^#print axioms .+$',t,re.M)
p.write_text(t)
print('PASS explicit case dispatch (14 certified bounds) and exact short-relation namespace')
