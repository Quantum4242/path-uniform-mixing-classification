#!/usr/bin/env python3
from pathlib import Path
import re,sys
w=Path(sys.argv[1]); src=w/'PathUAM'
frozen=set(re.findall(r'^import PathUAM\.(\w+)\s*$',Path(sys.argv[2]).read_text(encoding='utf-8-sig'),re.M))
assert len(frozen)==75
edits={
  "PathEvenPrimePartition": [
    [
      "  unfold residue\n  rw [Finset.card_eq_sum_ones,Finset.sum_filter]\n  have H := CosetArrayTransport.coset_sum n g p r hn hr (fun _ => (1:ℕ))\n  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using H",
      "  let E := CosetArrayTransport.embed n g p r hn hr\n  have hs : residue n g r = (Finset.univ : Finset (Fin p)).image E := by\n    ext j\n    constructor\n    · intro hj\n      obtain ⟨i,hi⟩ := CosetArrayTransport.embed_surjective_on n g p r hn hr j\n        (Finset.mem_filter.mp hj).2\n      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩\n    · intro hj\n      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj\n      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,\n        CosetArrayTransport.embed_residue n g p r hn hr i⟩\n  rw [hs,Finset.card_image_of_injOn (CosetArrayTransport.embed_injective n g p r hn hr).injOn]\n  simp"
    ],
    [
      "    have hi : (0 : Fin (modulus m))∈C := by\n      rw [he]\n      simp [residue,h]\n    exact ((mem_support m c _).mp (hC hi)) (lift_fixed m c _ (Or.inl rfl))",
      "    let i : Fin (modulus m) := ⟨0,by unfold modulus; omega⟩\n    have hi : i∈C := by\n      rw [he]\n      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change 0%g=r; simp [h]⟩\n    exact ((mem_support m c i).mp (hC hi)) (lift_fixed m c i (Or.inl rfl))"
    ],
    [
      "    exact (Finset.disjoint_left.mp hdis) hx (by rw [he]; exact hx)",
      "    exact (Finset.disjoint_left.mp hdis) hx (show x∈R by rw [he]; exact hx)"
    ]
  ],
  "PathEvenMarkCoverage": [
    [
      "  simp [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,signedCode]",
      "  simp [Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_bool,signedCode,add_comm]"
    ]
  ],
  "PathEvenPolynomialRead": [
    [
      "  simp only [realHist,deviation,Int.cast_sub,he]\n  by_cases hk : k=0 <;> simp [hk]",
      "  have hcard : (↑(Finset.univ.filter (fun i => (v i).natAbs=k)).card : ℝ) = (counts v k : ℝ) := by\n    rw [← Finset.sum_filter] at he\n    simpa [Finset.sum_const,nsmul_eq_mul] using he\n  simp only [realHist,deviation,Int.cast_sub]\n  by_cases hk : k=0\n  · subst k\n    simpa [Int.natAbs_eq_zero] using hcard\n  · simpa [hk] using hcard"
    ]
  ]
}
out={}
for name, replacements in edits.items():
    assert name not in frozen
    p=src/(name+'.lean'); s=p.read_text(); t=s
    for a,b in replacements:
        assert t.count(a)==1,(name,a,t.count(a))
        t=t.replace(a,b)
    for rx in (r'^import .+$',r'^#print axioms .+$'):
        assert re.findall(rx,s,re.M)==re.findall(rx,t,re.M),name
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*axiom\s',t,re.M),name
    out[p]=t
for p,t in out.items():
    p.write_text(t); print('REPAIR',p.name)
print('PASS three exact-anchor guarded repairs; imports and audit targets unchanged')
