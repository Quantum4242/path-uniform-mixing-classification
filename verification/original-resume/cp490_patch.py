"""CP490 minimal repair of the last module. No changes to the finite
pattern inventory, physical predicate, or cardinality bound."""
import hashlib
PATS=[('row25_24',2,5,2,4),('row25_25',2,5,2,5),('row26_26',2,6,2,6),('row28_28',2,8,2,8),('row35_35',3,5,3,5),('row36_36',3,6,3,6)]
OLD='c82373c621e94a65edc4af38b3106dc917e104c90f653a4f46b000a3f231b699'
NEW='d2bf0569dd0f99d3c4ec44d8334f9d9ad2dc8a14e3949a0fd200837d32f07c50'
def card_body(r,s):
    matches=[p for p in PATS if p[1:3]==(r,s)]
    is_sum=len(matches)==2
    def tp(r,s,u,v):return f'Fin 2 × AxisChoices {r} {u} × AxisChoices {s} {v}'
    typ=' ⊕ '.join('('+tp(*p[1:])+')' for p in matches)
    ls=[f'  let E : Pattern {r} {s} ≃ ({typ}) :=', '    { toFun := by','        intro p','        cases p with']
    for name,rr,ss,u,v in PATS:
        ls.append(f'        | {name} hr hs σ I J => '+(('exact Sum.inl (σ, I, J)' if name==matches[0][0] else 'exact Sum.inr (σ, I, J)') if is_sum and (rr,ss)==(r,s) else ('exact (σ, I, J)' if (rr,ss)==(r,s) else 'omega')))
    ls+=['      invFun := by']
    if is_sum:
        ls+=['        intro x','        rcases x with ⟨σ, I, J⟩ | ⟨σ, I, J⟩',f'        · exact Pattern.{matches[0][0]} rfl rfl σ I J',f'        · exact Pattern.{matches[1][0]} rfl rfl σ I J']
    else:
        ls+=['        rintro ⟨σ, I, J⟩',f'        exact Pattern.{matches[0][0]} rfl rfl σ I J']
    ls+=['      left_inv := by','        intro p','        cases p <;> first | rfl | omega','      right_inv := by']
    if is_sum:ls+=['        intro x','        rcases x with ⟨σ, I, J⟩ | ⟨σ, I, J⟩ <;> rfl }']
    else:ls+=['        rintro ⟨σ, I, J⟩','        rfl }']
    ls+=['  rw [Fintype.card_congr E]','  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, axisChoices_card] <;> decide']
    return '\n'.join(ls)
def patch(raw):
    assert hashlib.sha256(raw.encode()).hexdigest()==OLD
    old='  classical\n  simp [Pattern, axisChoices_card]'
    assert raw.count(old)==5
    for r,s in [(2,5),(2,6),(2,8),(3,5),(3,6)]:raw=raw.replace(old,card_body(r,s),1)
    def sub(a,b):
        nonlocal raw
        assert raw.count(a)==1,(a,raw.count(a))
        raw=raw.replace(a,b)
    sub('theorem allPatterns_card :','local instance allPatternsFintype : Fintype AllPatterns := by\n  unfold AllPatterns\n  infer_instance\n\ntheorem allPatterns_card :')
    sub('  simp [AllPatterns, pattern_card_25_5, pattern_card_26_6, pattern_card_28_8,\n    pattern_card_35_5, pattern_card_36_6]','  change Fintype.card (Pattern 2 5 ⊕ Pattern 2 6 ⊕ Pattern 2 8 ⊕ Pattern 3 5 ⊕ Pattern 3 6) = 20\n  simp only [Fintype.card_sum, pattern_card_25_5, pattern_card_26_6, pattern_card_28_8,\n    pattern_card_35_5, pattern_card_36_6] <;> decide')
    sub("      · simp [hi,hA',hsign]","      · rw [if_pos hi, hsign]\n        exact hA'")
    sub("      · simp [hj,hB',hsign]","      · rw [if_pos hj, hsign]\n        exact hB'")
    sub('  exact ⟨hcL.trans heL.symm,hcR.trans heR.symm⟩','  all_goals exact ⟨hcL.trans heL.symm,hcR.trans heR.symm⟩')
    sub('noncomputable instance actualRelationsFintype','noncomputable def actualRelationsFintype')
    sub('    Fintype.card (ActualRelations m r s g) ≤ 20 := by','    @Fintype.card (ActualRelations m r s g) (actualRelationsFintype m r s g hn hg hp hq hc hC) ≤ 20 := by')
    assert hashlib.sha256(raw.encode()).hexdigest()==NEW
    return raw
