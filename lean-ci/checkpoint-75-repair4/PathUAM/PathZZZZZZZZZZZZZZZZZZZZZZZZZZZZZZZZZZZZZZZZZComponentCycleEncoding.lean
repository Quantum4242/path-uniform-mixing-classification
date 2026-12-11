import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZComponentCases

/-! DP I §3.4: transport the short central and noncentral five-cycles
into the same fine residue space used by the global Type I count. -/
noncomputable section
namespace PathUAM.ComponentCycleEncoding
open scoped BigOperators
open OddMoments FreeMoments OddCyclicLift ComponentDecomposition
open ComponentCases Central35Dilate CosetArrayTransport

/-- Fine residue of a point with fixed coarse residue. -/
theorem fine_residue (g r z : ℕ) (hg : 0<g) (hr : r<g) :
    (r+g*z)%(g*7) = r+g*(z%7) := by
  have hz := Nat.mod_lt z (by decide : 0<7)
  have hle := Nat.mul_le_mul_left g (show z%7+1≤7 by omega)
  rw [Nat.mul_add,mul_one] at hle
  have hb : r+g*(z%7)<g*7 := by omega
  have hD := Nat.div_add_mod z 7
  have he : r+g*z = (r+g*(z%7))+(g*7)*(z/7) := by
    calc
      _ = r+g*(7*(z/7)+z%7) := congrArg (fun x : ℕ => r+g*x) hD.symm
      _ = _ := by ring
  rw [he]
  exact CosetGeometry.residue_of_normal (g*7) _ _ hb

/-- A folded residue on a dilated index scales by the same factor. -/
theorem fold_scale (g x : ℕ) (hg : 0<g) :
    fold (g*7) (g*x)=g*fold 7 x := by
  have h := fine_residue g 0 x hg hg
  simp only [zero_add] at h
  unfold fold
  rw [h]
  have hz := Nat.mod_lt x (by decide : 0<7)
  have hsum : g*7 = g*(7-x%7)+g*(x%7) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : x%7≤7)]
  have he : g*7-g*(x%7)=g*(7-x%7) := by omega
  rw [he]
  by_cases hle : x%7≤7-x%7
  · rw [min_eq_left hle,min_eq_left (Nat.mul_le_mul_left g hle)]
  · have hr : 7-x%7≤x%7 := by omega
    rw [min_eq_right hr,min_eq_right (Nat.mul_le_mul_left g hr)]

/-- A short centered lattice of charge ±5 is an actual folded 5-cycle,
not merely a vector with five nonzero entries. -/
theorem central_short_code (a b d e f A : ℤ)
    (h : (a,b,d,e,f) ∈ Component35Short.shortFive)
    (hA : A=1 ∨ A= -1) (hQ : 7*(a+b)+5*(d+e+f)=5*A) :
    ∃ t : ℕ, 0<t ∧ t≤3 ∧ ∀ i : Fin 17,
      Q35.lattice a b d e f i=if fold 7 (i.val+1)=t then A else 0 := by
  simp only [Component35Short.shortFive,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at h
  rcases hA with rfl|rfl
  all_goals
    rcases h with h|h|h|h|h|h|h|h
    all_goals
      rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
      norm_num at hQ
    all_goals first
      | (refine ⟨2,?_,?_,?_⟩ <;> decide)
      | (refine ⟨3,?_,?_,?_⟩ <;> decide)
      | (refine ⟨1,?_,?_,?_⟩ <;> decide)

/-- The ambient centered component of charge ±5 is a fine 5-cycle. -/
theorem central_short_ambient (m g : ℕ) (hn : 2*m+1=g*35) (hg : 0<g)
    (c : Fin m → ℤ) (hc : Central m g c) (hw : weight c=5)
    (hz : Phase.freq (energy m) c=0) (A : ℤ) (hA : A=1 ∨ A= -1)
    (hQ : charge c=5*A) :
    ∃ t : ℕ, 0<t ∧ 2*t<g*7 ∧ ∀ i : Fin m,
      c i=if fold (g*7) (i.val+1)=t then A else 0 := by
  obtain ⟨_,_,a,b,d,e,f,hs,hv⟩ := central35_short m g hn hg c hc (by omega) (by omega) hz
  obtain ⟨_,hq,_,_,_⟩ := statistics m 17 g hn hg c hc
  change charge c=charge (restrict m 17 g hn hg c) at hq
  rw [hv,hQ] at hq
  change 5*A=Q35.charge (Q35.lattice a b d e f) at hq
  rw [Q35.charge_eq] at hq
  obtain ⟨t,ht,ht3,hcode⟩ := central_short_code a b d e f A hs hA hq.symm
  have htpos : 0<g*t := Nat.mul_pos hg ht
  have ht7 : 2*(g*t)<g*7 := by
    have hh : g*(2*t)<g*7 := Nat.mul_lt_mul_of_pos_left (show 2*t<7 by omega) hg
    calc
      2*(g*t) = g*(2*t) := by ring
      _ < g*7 := hh
  refine ⟨g*t,htpos,ht7,?_⟩
  intro i
  by_cases hd : g ∣ i.val+1
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ((image_iff m 17 g hn hg i).mpr hd)
    have hval := index_value m 17 g hn hg j
    have hcoef := congrFun hv j
    change c (index m 17 g hn hg j)=Q35.lattice a b d e f j at hcoef
    rw [hcoef,hcode,hval,fold_scale g _ hg]
    by_cases he : fold 7 (j.val+1)=t
    · simp [he]
    · have hne : g*fold 7 (j.val+1)≠g*t := fun h => he (Nat.eq_of_mul_eq_mul_left hg h)
      simp [he,hne]
  · rw [hc i hd]
    have hne : fold (g*7) (i.val+1)≠g*t := by
      intro h
      let hmod := (i.val+1)%(g*7)
      have hmodlt : hmod<g*7 := Nat.mod_lt _ (by positivity)
      change min hmod (g*7-hmod)=g*t at h
      have hdmod : g ∣ hmod := by
        by_cases hle : hmod≤g*7-hmod
        · rw [min_eq_left hle] at h
          exact ⟨t,h⟩
        · rw [min_eq_right (by omega)] at h
          have he : hmod=g*(7-t) := by
            have hs : g*7=g*(7-t)+g*t := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : t≤7)]
            omega
          exact ⟨7-t,he⟩
      have hzero : hmod%g=0 := Nat.mod_eq_zero_of_dvd hdmod
      change ((i.val+1)%(g*7))%g=0 at hzero
      rw [Nat.mod_mod_of_dvd _ (show g ∣ g*7 from ⟨7,rfl⟩)] at hzero
      exact hd (Nat.dvd_of_mod_eq_zero hzero)
    simp [hne]

/-- CRT columns are precisely the fine residue classes. This is the
coordinate bridge needed for noncentral five-cycle transport. -/
theorem column_residue (g r : ℕ) (hg : 0<g) (hr : r<g) (i : Fin 5) (j : Fin 7) :
    (r+g*(ResidueCoordinates.index 5 7 (i,j)).val)%(g*7)=r+g*((5*j.val)%7) := by
  rw [fine_residue g r _ hg hr]
  have h : (ResidueCoordinates.index 5 7 (i,j)).val%7=(5*j.val)%7 := by
    fin_cases i <;> fin_cases j <;> decide
  rw [h]

/-- For two complementary cyclic indices, a prescribed nonzero fine
residue is attained at exactly one of the indices when its folded label
is attained. The prescribed residue need not be the smaller one. -/
theorem reflected_residue_sum (n h d x y u : ℕ) (hh : 0<h) (hodd : h%2=1)
    (hn : n=h*d) (hxy : x+y=n) (hu : 0<u) (hU : u<h) (A : ℤ) :
    (if x%h=u then A else 0)+(if y%h=u then A else 0)=
      if fold h x=fold h u then A else 0 := by
  have hx := Nat.mod_lt x hh
  have hy := Nat.mod_lt y hh
  have hsum0 : (x%h+y%h)%h=0 := by rw [← Nat.add_mod,hxy,hn]; simp
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero hsum0
  have hk2 : k<2 := by
    by_contra! he
    have hb := Nat.mul_le_mul_left h he
    omega
  have hsum : x%h+y%h=0 ∨ x%h+y%h=h := by
    have he : k=0 ∨ k=1 := by omega
    rcases he with rfl|rfl <;> simp_all
  have hune : ¬ (x%h=u ∧ y%h=u) := by omega
  have he : fold h x=fold h u ↔ x%h=u ∨ y%h=u := by
    unfold fold
    rw [Nat.mod_eq_of_lt hU]
    by_cases h1 : x%h≤h-x%h
    · rw [min_eq_left h1]
      by_cases h2 : u≤h-u
      · rw [min_eq_left h2]; omega
      · rw [min_eq_right (by omega : h-u≤u)]; omega
    · rw [min_eq_right (by omega : h-x%h≤x%h)]
      by_cases h2 : u≤h-u
      · rw [min_eq_left h2]; omega
      · rw [min_eq_right (by omega : h-u≤u)]; omega
  by_cases h1 : x%h=u <;> by_cases h2 : y%h=u <;> simp_all

/-- Noncentral weight-five components give a complete fine 5-cycle, with
no other coefficients. The CRT column fixes the fine residue and its
reflection, even if the chosen residue is not the canonical smaller one. -/
theorem noncentral_short_ambient (m g r : ℕ) (hn : 2*m+1=g*35) (hr : 0<r)
    (hR : 2*r<g) (c : Fin m → ℤ)
    (hz : (∑ j ∈ support m c, if j.val%g=r then BlockLocalization.term m c j else 0)=0)
    (hw : weight (component m g r c)=5) (A : ℤ) (hA : A=1 ∨ A= -1)
    (hQ : charge (component m g r c)=5*A) :
    ∃ t : ℕ, 0<t ∧ 2*t<g*7 ∧ ∀ i : Fin m,
      component m g r c i=if fold (g*7) (i.val+1)=t then A else 0 := by
  have hg : 0<g := by omega
  have hrg : r<g := by omega
  obtain ⟨j0,B,hB,_,hq,hshape⟩ := Noncentral35Transport.actual_short m g r hn hr hR c hz (by omega) (by omega)
  have he : B=A := by
    have heq : 5*B=5*A := hq.symm.trans hQ
    omega
  subst B
  let u := r+g*((5*j0.val)%7)
  have hu : 0<u := by dsimp [u]; omega
  have hU : u<g*7 := by
    have hm := Nat.mod_lt (5*j0.val) (by decide : 0<7)
    have hle := Nat.mul_le_mul_left g (show (5*j0.val)%7+1≤7 by omega)
    rw [Nat.mul_add,mul_one] at hle
    dsimp [u]; omega
  have hucoarse : u%g=r := CosetGeometry.residue_of_normal g r _ hrg
  have hf (j : Fin (2*m+1)) (hj : j.val%g=r) :
      lift m c j=if j.val%(g*7)=u then A else 0 := by
    obtain ⟨z,rfl⟩ := embed_surjective_on (2*m+1) g 35 r hn hrg j hj
    obtain ⟨⟨i,k⟩,rfl⟩ := (ResidueCoordinates.index_bijective 5 7 (by decide)).2 z
    have hres := column_residue g r hg hrg i k
    change (embed (2*m+1) g 35 r hn hrg (ResidueCoordinates.index 5 7 (i,k))).val%(g*7)=r+g*((5*k.val)%7) at hres
    rw [hshape,hres]
    have hk : (r+g*((5*k.val)%7)=u) ↔ k=j0 := by
      constructor
      · intro hh
        have hm : g*((5*k.val)%7)=g*((5*j0.val)%7) := by dsimp [u] at hh; omega
        have hh' := Nat.eq_of_mul_eq_mul_left hg hm
        fin_cases k <;> fin_cases j0 <;> simp_all
      · intro hh; subst k; rfl
    by_cases he : k=j0
    · simp only [if_pos he,if_pos (hk.mpr he)]
    · have hne : r+g*((5*k.val)%7)≠u := fun hh => he (hk.mp hh)
      simp only [if_neg he,if_neg hne]
  have hterm (j : Fin (2*m+1)) :
      (if j.val%g=r then lift m c j else 0)=if j.val%(g*7)=u then A else 0 := by
    by_cases hj : j.val%g=r
    · rw [if_pos hj]; exact hf j hj
    · have hn' : j.val%(g*7)≠u := by
        intro hh
        have h := congrArg (fun z : ℕ => z%g) hh
        rw [Nat.mod_mod_of_dvd _ (show g ∣ g*7 from ⟨7,rfl⟩),hucoarse] at h
        exact hj h
      simp [hj,hn']
  have hodd : (g*7)%2=1 := by omega
  have ht : 0<fold (g*7) u ∧ 2*fold (g*7) u<g*7 := by
    unfold fold
    rw [Nat.mod_eq_of_lt hU]
    by_cases hh : u≤g*7-u
    · rw [min_eq_left hh]; omega
    · rw [min_eq_right (by omega : g*7-u≤u)]; omega
  refine ⟨fold (g*7) u,ht.1,ht.2,?_⟩
  intro i
  have hpair := congrArg₂ (fun a b : ℤ => a+b) (hterm (idx m (i,false))) (hterm (idx m (i,true)))
  simp only [lift_idx] at hpair
  change ((if (i.val+1)%g=r then c i else 0)+(if (2*m+1-(i.val+1))%g=r then c i else 0)) =
    (if (i.val+1)%(g*7)=u then A else 0)+(if (2*m+1-(i.val+1))%(g*7)=u then A else 0) at hpair
  have hxy : i.val+1+(2*m+1-(i.val+1))=2*m+1 := by have hi := i.isLt; omega
  rw [Noncentral35Transport.select_pair (2*m+1) g 35 _ _ r hg hn hxy hr hR] at hpair
  have hn5 : 2*m+1=(g*7)*5 := by simpa [Nat.mul_assoc] using hn
  rw [reflected_residue_sum (2*m+1) (g*7) 5 _ _ u (by positivity) hodd hn5 hxy hu hU] at hpair
  exact hpair

/-- No coefficient outside the two active coarse components is left over. -/
theorem two_component_sum (m g r s : ℕ) (hg : 0<g) (hne : r≠s)
    (c : Fin m → ℤ) (hlabels : labels m g c={r,s}) :
    c=component m g r c+component m g s c := by
  funext i
  by_cases h : c i=0
  · simp [component,h]
  · have hi := entry_label m g hg c i h
    rw [hlabels,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with hr|hs
    · have hns : fold g (i.val+1)≠s := by rw [hr]; exact hne
      simp only [Pi.add_apply,component,if_pos hr,if_neg hns,add_zero]
    · have hnr : fold g (i.val+1)≠r := by rw [hs]; exact Ne.symm hne
      simp only [Pi.add_apply,component,if_neg hnr,if_pos hs,zero_add]

/-- Given actual folded cycles for the two coarse components, their
opposite coefficients give exactly the Type I counting code. -/
theorem merge_cycles (m g r s u v : ℕ) (hg : 0<g) (hn : 2*m+1=g*35)
    (hne : r≠s) (c : Fin m → ℤ) (hlabels : labels m g c={r,s})
    (hu : 0<u) (hU : 2*u<g*7) (hv : 0<v) (hV : 2*v<g*7)
    (hr : ∀ i, component m g r c i=if fold (g*7) (i.val+1)=u then 1 else 0)
    (hs : ∀ i, component m g s c i=if fold (g*7) (i.val+1)=v then -1 else 0) :
    ∃ k : TypeICount.Code (g*7), TypeICount.Encodes m (g*7) c k := by
  have hn5 : 2*m+1=(g*7)*5 := by simpa [Nat.mul_assoc] using hn
  have huv : u≠v := by
    intro he
    have H := TypeICount.orbit_stat m (g*7) u hn5 hu hU 1 id rfl
    have hex : ∃ i : Fin m, fold (g*7) (i.val+1)=u := by
      by_contra! hh
      simp [hh] at H
    obtain ⟨i,hi⟩ := hex
    have hri := hr i
    have hsi := hs i
    rw [if_pos hi] at hri
    rw [← he,if_pos hi] at hsi
    have hcr : fold g (i.val+1)=r := by
      by_contra h; simp [component,h] at hri
    have hcs : fold g (i.val+1)=s := by
      by_contra h; simp [component,h] at hsi
    exact hne (hcr.symm.trans hcs)
  apply TypeICount.encode m (g*7) u v hu hv hU hV huv c
  intro i
  have h := congrFun (two_component_sum m g r s hg hne c hlabels) i
  change c i=component m g r c i+component m g s c i at h
  rw [h,hr,hs]
  by_cases hx : fold (g*7) (i.val+1)=u
  · have hy : fold (g*7) (i.val+1)≠v := fun h => huv (hx.symm.trans h)
    simp only [if_pos hx,if_neg hy,add_zero]
  · simp only [if_neg hx,zero_add]

/-- The actual two-component branch is covered by Type I, not merely
by its absolute coefficient-count shape. -/
theorem actual_two_typeI (m g r s : ℕ) (c : Fin m → ℤ) (hg : 0<g)
    (hn : 2*m+1=g*35) (hne : r≠s) (hlabels : labels m g c={r,s})
    (hr : weight (component m g r c)=5) (hs : weight (component m g s c)=5)
    (hQ : charge c=0 ∨ charge c=2)
    (hz : ∀ t : ℕ, (∑ j ∈ support m c, if j.val%g=t then BlockLocalization.term m c j else 0)=0) :
    ∃ k : TypeICount.Code (g*7), TypeICount.Encodes m (g*7) c k := by
  classical
  have hcycle (t : ℕ) (ht : t ∈ labels m g c) (hw : weight (component m g t c)=5)
      (A : ℤ) (hA : A=1 ∨ A= -1) (hcharge : charge (component m g t c)=5*A) :
      ∃ u : ℕ, 0<u ∧ 2*u<g*7 ∧ ∀ i : Fin m,
        component m g t c i=if fold (g*7) (i.val+1)=u then A else 0 := by
    by_cases he : t=0
    · subst t
      exact central_short_ambient m g hn hg _ (zero_component_central m g hg c) hw
        (component_zero m g 35 0 c hg hn hz) A hA hcharge
    · have hodd : g%2=1 := by omega
      exact noncentral_short_ambient m g t hn (by omega) (label_half m g t hg hodd c ht)
        c (hz t) hw A hA hcharge
  have hR : r ∈ labels m g c := by rw [hlabels]; simp
  have hS : s ∈ labels m g c := by rw [hlabels]; simp
  rcases two_opposite m g r s c hg hn hne hlabels hr hs hQ hz with h|h
  · obtain ⟨u,hu,hU,huv⟩ := hcycle r hR hr 1 (Or.inl rfl) (by omega)
    obtain ⟨v,hv,hV,hvv⟩ := hcycle s hS hs (-1) (Or.inr rfl) (by omega)
    exact merge_cycles m g r s u v hg hn hne c hlabels hu hU hv hV huv hvv
  · obtain ⟨u,hu,hU,huv⟩ := hcycle s hS hs 1 (Or.inl rfl) (by omega)
    obtain ⟨v,hv,hV,hvv⟩ := hcycle r hR hr (-1) (Or.inr rfl) (by omega)
    have he : labels m g c={s,r} := by rw [hlabels]; ext x; simp [or_comm]
    exact merge_cycles m g s r u v hg hn hne.symm c he hu hU hv hV huv hvv

#print axioms fine_residue
#print axioms fold_scale
#print axioms central_short_code
#print axioms central_short_ambient
#print axioms column_residue
#print axioms reflected_residue_sum
#print axioms noncentral_short_ambient
#print axioms two_component_sum
#print axioms merge_cycles
#print axioms actual_two_typeI
end PathUAM.ComponentCycleEncoding
