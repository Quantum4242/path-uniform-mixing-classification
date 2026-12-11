import PathUAM.PathZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZComponentCycleEncoding

/-! DP I §3.2. The actual disjoint pure-prime partition is converted to
one or two inverse pairs. Their half-axis statistics force two opposite
5-cycles, hence the same Type I encoding as in the mixed 35 branch. -/
noncomputable section
namespace PathUAM.PurePrimeCoverage
open scoped BigOperators
open OddMoments FreeMoments OddCyclicLift ComponentDecomposition
open BlockLocalization PrimePartition Localization Conductor385Closure
open Noncentral35Transport CosetArrayTransport ComponentCycleEncoding

local instance (m : ℕ) : NeZero (2*m+1) := ⟨by omega⟩

/-- A nonempty collection of at most four elements with a fixed-point-free
involution consists of one or two complete pairs. -/
theorem pair_cover {I : Type*} [DecidableEq I] (B : Finset I) (J : I → I)
    (hJ : Function.Involutive J) (hB : B.card≤4) (hN : B.Nonempty)
    (hclosed : ∀ x ∈ B, J x ∈ B ∧ J x≠x) :
    (∃ x ∈ B, B={x,J x}) ∨
    (∃ x ∈ B, ∃ y ∈ B, y≠x ∧ y≠J x ∧ B={x,J x,y,J y}) := by
  classical
  obtain ⟨x,hx⟩ := hN
  obtain ⟨hjx,hxne⟩ := hclosed x hx
  have hp : ({x,J x} : Finset I) ⊆ B := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  by_cases he : B={x,J x}
  · exact Or.inl ⟨x,hx,he⟩
  · have hmore : ∃ y ∈ B, y ∉ ({x,J x} : Finset I) := by
      by_contra! h
      exact he (Finset.Subset.antisymm (fun t ht => h t ht) hp)
    obtain ⟨y,hy,hyn⟩ := hmore
    have hyx : y≠x := by intro h; apply hyn; simp [h]
    have hyjx : y≠J x := by intro h; apply hyn; simp [h]
    obtain ⟨hjy,hyne⟩ := hclosed y hy
    have hjyx : J y≠x := by intro h; exact hyjx (by rw [← h,hJ])
    have hjyjx : J y≠J x := fun h => hyx (hJ.injective h)
    let T : Finset I := {x,J x,y,J y}
    have hT : T ⊆ B := by
      intro t ht
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl <;> assumption
    have hc : T.card=4 := by
      simp [T,hxne,Ne.symm hxne,hyx,Ne.symm hyx,hyjx,Ne.symm hyjx,
        hyne,Ne.symm hyne,hjyx,Ne.symm hjyx,hjyjx,Ne.symm hjyjx]
    have heq : T=B := Finset.eq_of_subset_of_card_le hT (by omega)
    exact Or.inr ⟨x,hx,y,hy,hyx,hyjx,heq.symm⟩

private theorem reflect_involution (m : ℕ) : Function.Involutive (reflect (2*m+1)) := by
  intro i
  by_cases h : i.val=0
  · have hi : i=0 := by
      apply Fin.ext
      change i.val = 0
      exact h
    subst i
    have hz : reflect (2*m+1) (0 : Fin (2*m+1))=0 := by
      apply Fin.ext
      simp [reflect]
    simp only [hz]
  · obtain ⟨⟨j,b⟩,rfl⟩ := idx_surj_nonzero m i h
    simp only [reflect_idx]
    all_goals cases b <;> rfl

/-- Each complete inverse block pair has one canonical nonzero residue
and a constant coefficient on its entire folded spectral support. -/
theorem pair_data (m : ℕ) (c : Fin m → ℤ) (C : Finset (Fin (2*m+1)))
    (hC : PrimeBlock m c C) :
    ∃ p g u : ℕ, ∃ A : ℤ, 5≤p ∧ 2*m+1=g*p ∧ 0<u ∧ 2*u<g ∧ A≠0 ∧
      (∀ i : Fin m, fold g (i.val+1)=u ↔
        idx m (i,false)∈C ∨ idx m (i,false)∈C.image (reflect (2*m+1))) ∧
      (∀ i : Fin m, fold g (i.val+1)=u → c i=A) := by
  classical
  obtain ⟨p,g,r,A,hp,hp5,hn,hr,hr0,hA,hcard,hcos,hcoeff⟩ := hC
  have hg : 0<g := by omega
  have hodd : g%2=1 := by
    by_contra h
    have he : g%2=0 := by omega
    have hmod := congrArg (fun x : ℕ => x%2) hn
    rw [Nat.mul_mod,he,zero_mul,Nat.zero_mod] at hmod
    omega
  let u := fold g r
  have hu : 0<u := by
    unfold u fold
    rw [Nat.mod_eq_of_lt hr]
    omega
  have hU : 2*u<g := by
    unfold u fold
    rw [Nat.mod_eq_of_lt hr]
    omega
  have hmem (i : Fin m) : fold g (i.val+1)=u ↔
      idx m (i,false)∈C ∨ idx m (i,false)∈C.image (reflect (2*m+1)) := by
    have hi := i.isLt
    have H := reflected_residue_sum (2*m+1) g p (i.val+1) (2*m+1-(i.val+1)) r
      hg hodd hn (by omega) (by omega) hr 1
    have hR : idx m (i,false)∈C.image (reflect (2*m+1)) ↔ idx m (i,true)∈C := by
      constructor
      · intro h
        obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp h
        have he := congrArg (reflect (2*m+1)) hj'
        rw [reflect_involution m j,reflect_idx] at he
        have hflip : (!false : Bool)=true := by decide
        rw [hflip] at he
        rw [← he]
        exact hj
      · intro h
        exact Finset.mem_image.mpr ⟨_,h,by rw [reflect_idx] <;> rfl⟩
    simp only [hR,hcos]
    change fold g (i.val+1)=u ↔ (i.val+1)%g=r ∨ (2*m+1-(i.val+1))%g=r
    change (if (i.val+1)%g=r then (1:ℤ) else 0)+
      (if (2*m+1-(i.val+1))%g=r then 1 else 0)=if fold g (i.val+1)=u then 1 else 0 at H
    by_cases h1 : (i.val+1)%g=r <;>
      by_cases h2 : (2*m+1-(i.val+1))%g=r <;>
      by_cases h3 : fold g (i.val+1)=u <;> simp_all
  refine ⟨p,g,u,A,hp5,hn,hu,hU,hA,hmem,?_⟩
  intro i hi
  rcases (hmem i).mp hi with h|h
  · simpa only [lift_idx] using hcoeff _ h
  · obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp h
    have he := hcoeff j hj
    rw [← lift_even m c j,hj',lift_idx] at he
    exact he

/-- For every odd prime period p, one canonical inverse coset contributes
p equal coefficients to the spectral half, not 2p. -/
theorem pair_stat (m p g u : ℕ) (hn : 2*m+1=g*p) (hu : 0<u) (hU : 2*u<g)
    (A : ℤ) (F : ℤ → ℤ) (hF : F 0=0) :
    (∑ i : Fin m, if fold g (i.val+1)=u then F A else 0)=(p:ℤ)*F A := by
  have hg : 0<g := by omega
  let c : Fin m → ℤ := fun _ => A
  have hc (j : Fin (2*m+1)) (hj : j.val%g=u) : lift m c j=A := by
    have hnz : j.val≠0 := by intro h; simp [h] at hj; omega
    obtain ⟨⟨i,b⟩,rfl⟩ := idx_surj_nonzero m j hnz
    rw [lift_idx]
  calc
    _ = ∑ i : Fin m, F (component m g u c i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : fold g (i.val+1)=u <;> simp [component,c,h,hF]
    _ = ∑ j : Fin (2*m+1), if j.val%g=u then F (lift m c j) else 0 :=
      (coset_component_stat m g p u hg hn hu hU c F hF).symm
    _ = ∑ j : Fin (2*m+1), if j.val%g=u then F A else 0 := by
      apply Finset.sum_congr rfl; intro j _
      by_cases h : j.val%g=u <;> simp [h,hc]
    _ = ∑ _j : Fin p, F A := coset_sum (2*m+1) g p u hn (by omega) (fun _ => F A)
    _ = (p:ℤ)*F A := by simp [nsmul_eq_mul]

private theorem cast_weight (m : ℕ) (c : Fin m → ℤ) :
    (weight c:ℤ)=∑ i, |c i| := by
  unfold weight
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0≤c i
  · rw [abs_of_nonneg h]; exact Int.natAbs_of_nonneg h
  · rw [abs_of_nonpos (by omega : c i≤0)]; exact Int.ofNat_natAbs_of_nonpos (by omega)

/-- Pure prime partitions, with all actual support covered, force Type I.
No hypotheses about the prime periods or the number of pairs are added. -/
theorem actual_pure_typeI (m : ℕ) (c : Fin m → ℤ) (hc : c≠0)
    (h3 : ¬ 3 ∣ 2*m+1) (hL : weight c≤10) (hQ : charge c=0 ∨ charge c=2)
    (hz : Phase.freq (energy m) c=0)
    (hnomix : ∀ C : Finset (Fin (2*m+1)), C ⊆ support m c → MinimalZero (term m c) C →
      ¬ MixedBlock m c C) :
    ∃ g : ℕ, 2*m+1=g*5 ∧ ∃ k : TypeICount.Code g, TypeICount.Encodes m g c k := by
  classical
  obtain ⟨B,hB,hblocks,hcover,hdisj,hclosed⟩ := paired_partition m c h3 hL hz hnomix
  let J (C : Finset (Fin (2*m+1))) := C.image (reflect (2*m+1))
  have hJ : Function.Involutive J := by
    intro C
    unfold J
    rw [Finset.image_image]
    have he : reflect (2*m+1) ∘ reflect (2*m+1)=id := funext (reflect_involution m)
    rw [he,Finset.image_id]
  have hN : B.Nonempty := by
    have hex : ∃ i : Fin m, c i≠0 := by
      by_contra! h
      exact hc (funext h)
    obtain ⟨i,hi⟩ := hex
    have hs : idx m (i,false)∈support m c := (mem_support m c _).mpr (by rwa [lift_idx])
    obtain ⟨C,hC,_⟩ := hcover _ hs
    exact ⟨C,hC⟩
  have hdata (C : Finset (Fin (2*m+1))) (hC : C∈B) := pair_data m c C (hblocks C hC).2
  rcases pair_cover B J hJ hB hN hclosed with h|h
  · obtain ⟨C,hC,hBC⟩ := h
    obtain ⟨p,g,u,A,hp,hn,hu,hU,hA,hmem,hcoeff⟩ := hdata C hC
    have hrep (i : Fin m) : c i=if fold g (i.val+1)=u then A else 0 := by
      by_cases hi : fold g (i.val+1)=u
      · simp [hi,hcoeff i hi]
      · rw [if_neg hi]
        by_contra hnz
        have hS : idx m (i,false)∈support m c := (mem_support m c _).mpr (by rwa [lift_idx])
        obtain ⟨D,hD,hiD⟩ := hcover _ hS
        rw [hBC] at hD
        simp only [Finset.mem_insert,Finset.mem_singleton] at hD
        apply hi; apply (hmem i).mpr
        rcases hD with rfl|rfl
        · exact Or.inl hiD
        · exact Or.inr hiD
    have hsum : charge c=(p:ℤ)*A := by
      unfold charge
      simp_rw [hrep]
      exact pair_stat m p g u hn hu hU A id rfl
    have hq : |(p:ℤ)*A|≤2 := by rw [← hsum]; rcases hQ with h|h <;> simp [h]
    exact (PureCycles.single_pair_impossible p A (by exact_mod_cast hp) hA hq).elim
  · obtain ⟨C,hC,D,hD,hDC,hDJ,hBCD⟩ := h
    obtain ⟨p,g,u,A,hp,hn,hu,hU,hA,hmem,hcoeff⟩ := hdata C hC
    obtain ⟨q,k,v,E,hq,hn',hv,hV,hE,hmem',hcoeff'⟩ := hdata D hD
    have hjc := (hclosed C hC).1
    have hjd := (hclosed D hD).1
    have hjDC : J D≠C := by intro h; exact hDJ (by rw [← h,hJ])
    have hjDJ : J D≠J C := fun h => hDC (hJ.injective h)
    have hdj : D≠J D := Ne.symm (hclosed D hD).2
    have hsep (i : Fin m) : ¬ (fold g (i.val+1)=u ∧ fold k (i.val+1)=v) := by
      rintro ⟨hi,hj⟩
      rcases (hmem i).mp hi with a|a <;> rcases (hmem' i).mp hj with b|b
      · exact (Finset.disjoint_left.mp (hdisj C hC D hD hDC.symm)) a b
      · exact (Finset.disjoint_left.mp (hdisj C hC (J D) hjd hjDC.symm)) a b
      · exact (Finset.disjoint_left.mp (hdisj (J C) hjc D hD hDJ.symm)) a b
      · exact (Finset.disjoint_left.mp (hdisj (J C) hjc (J D) hjd hjDJ.symm)) a b
    have hrep (i : Fin m) : c i=if fold g (i.val+1)=u then A else if fold k (i.val+1)=v then E else 0 := by
      by_cases hi : fold g (i.val+1)=u
      · simp [hi,hcoeff i hi]
      · by_cases hj : fold k (i.val+1)=v
        · simp [hi,hj,hcoeff' i hj]
        · simp only [hi,hj,ite_false]
          by_contra hnz
          have hS : idx m (i,false)∈support m c := (mem_support m c _).mpr (by rwa [lift_idx])
          obtain ⟨T,hT,hiT⟩ := hcover _ hS
          rw [hBCD] at hT
          simp only [Finset.mem_insert,Finset.mem_singleton] at hT
          rcases hT with rfl|rfl|rfl|rfl
          · exact hi ((hmem i).mpr (Or.inl hiT))
          · exact hi ((hmem i).mpr (Or.inr hiT))
          · exact hj ((hmem' i).mpr (Or.inl hiT))
          · exact hj ((hmem' i).mpr (Or.inr hiT))
    have hstat (F : ℤ → ℤ) (hF : F 0=0) : (∑ i : Fin m, F (c i))=(p:ℤ)*F A+(q:ℤ)*F E := by
      have he (i : Fin m) : F (c i)=(if fold g (i.val+1)=u then F A else 0)+
          (if fold k (i.val+1)=v then F E else 0) := by
        rw [hrep i]
        by_cases hi : fold g (i.val+1)=u
        · have hj : fold k (i.val+1)≠v := fun h => hsep i ⟨hi,h⟩
          simp [hi,hj]
        · by_cases hj : fold k (i.val+1)=v <;> simp [hi,hj,hF]
      simp_rw [he,Finset.sum_add_distrib]
      rw [pair_stat m p g u hn hu hU A F hF,pair_stat m q k v hn' hv hV E F hF]
    have hw := (cast_weight m c).trans (hstat (fun z => |z|) (by norm_num))
    have hch : charge c=(p:ℤ)*A+(q:ℤ)*E := hstat id rfl
    have hq' : |(p:ℤ)*A+(q:ℤ)*E|≤2 := by rw [← hch]; rcases hQ with h|h <;> simp [h]
    have hL' : (p:ℤ)*|A|+(q:ℤ)*|E|≤10 := by rw [← hw]; exact_mod_cast hL
    obtain ⟨hp',hq5int,hor⟩ := PureCycles.two_pairs_typeI p q A E (by exact_mod_cast hp)
      (by exact_mod_cast hq) hA hE hL' hq'
    have hp5 : p=5 := by exact_mod_cast hp'
    have hq5 : q=5 := by exact_mod_cast hq5int
    subst p; subst q
    have hgk : g=k := by omega
    subst k
    have huv : u≠v := by
      intro h
      have hs := pair_stat m 5 g u hn hu hU 1 id rfl
      have hex : ∃ i : Fin m, fold g (i.val+1)=u := by
        by_contra! hnz
        simp [hnz] at hs
      obtain ⟨i,hi⟩ := hex
      exact hsep i ⟨hi,hi.trans h⟩
    refine ⟨g,hn,?_⟩
    rcases hor with ⟨hA',hE'⟩|⟨hA',hE'⟩
    · exact TypeICount.encode m g u v hu hv hU hV huv c (by simpa [hA',hE'] using hrep)
    · apply TypeICount.encode m g v u hv hu hV hU huv.symm c
      intro i
      rw [hrep i,hA',hE']
      by_cases hi : fold g (i.val+1)=u
      · have hj : fold g (i.val+1)≠v := fun h => huv (hi.symm.trans h)
        simp only [if_pos hi,if_neg hj]
      · simp only [if_neg hi]

#print axioms pair_cover
#print axioms pair_data
#print axioms pair_stat
#print axioms actual_pure_typeI
end PathUAM.PurePrimeCoverage
