from pathlib import Path
import sys,re
p=Path(sys.argv[1])/'PathUAM'/'PathEvenCentral35Closure.lean'
s=p.read_text()
def rep(a,b):
    global s
    assert s.count(a)==1,a
    s=s.replace(a,b)
rep('physicalSignature a=(5,5) ∧ Single U b 5 1 ∧ c=a+b',
    'physicalSignature a=(5,5) ∧ Single U b 5 1 ∧ c=a+b ∧ ∀ i,a i=0 ∨ b i=0')
rep('actual_companion_single U c g hn hg h3 hU hb hz hlocal ha hr,hs⟩',
    '''actual_companion_single U c g hn hg h3 hU hb hz hlocal ha hr,hs,?_⟩
      intro i
      by_cases hi : (idx m (i,false)).val%g=0
      · right; simp [remainder,hi]
      · left; simp [restrict,hi]''')
rep('obtain ⟨v,hu,hs,hv,he⟩ := H c','obtain ⟨v,hu,hs,hv,he,hsep⟩ := H c')
rep('obtain ⟨v,hu,hs,hv,he⟩ := H x','obtain ⟨v,hu,hs,hv,he,hsep⟩ := H x')
p.write_text(s)
print('PASS strengthen actual companion data by disjoint physical support')
