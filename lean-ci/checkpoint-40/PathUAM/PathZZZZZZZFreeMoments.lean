import PathUAM.PathZZZZZZLargePrimeGap
import PathUAM.PathZZZZZZQ25
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-! Dimension-independent version of the exact integer occupancy count
used in Q25. The only lattice test here is equality to zero. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.FreeMoments
open OddMoments LargePrimeGap
variable {m : ℕ}
abbrev Vec (m : ℕ) := Fin m → ℤ

set_option maxHeartbeats 4000000

abbrev Laurent (m : ℕ) := AddMonoidAlgebra ℝ (Vec m)
abbrev Test (m : ℕ) := Vec m → ℝ

private def translate : Multiplicative (Vec m) →* Module.End ℝ (Test m) where
  toFun u := { toFun := fun f v => f (v+u.toAdd), map_add' := by intros; rfl,
               map_smul' := by intros; rfl }
  map_one' := by ext f v; change f (v+0)=f v; rw [add_zero]
  map_mul' a b := by ext f v; change f (v+(a.toAdd+b.toAdd))=f ((v+a.toAdd)+b.toAdd); rw [add_assoc]

private def action (m : ℕ) := AddMonoidAlgebra.lift ℝ (Module.End ℝ (Test m)) (Vec m) translate
private def atom (u : Vec m) : Laurent m := AddMonoidAlgebra.single u 1
private def read (P : Laurent m) (f : Test m) (v : Vec m) := (action m P) f v
private theorem read_atom (u v : Vec m) (f : Test m) : read (atom u) f v = f (v+u) := by
  simp [read,action,atom,AddMonoidAlgebra.lift_single,translate]
private theorem read_prod (P Q : Laurent m) (f : Test m) (v : Vec m) :
    read (P*Q) f v = read P (read Q f) v := by
  change (action m (P*Q)) f v = (action m P) ((action m Q) f) v
  rw [map_mul]; rfl
private theorem read_sum {ι} (s : Finset ι) (P : ι → Laurent m) (f : Test m) (v : Vec m) :
    read (∑ i ∈ s,P i) f v = ∑ i ∈ s,read (P i) f v := by
  simp [read,action,map_sum,LinearMap.sum_apply,Finset.sum_apply]
private theorem read_scale (r : ℝ) (P : Laurent m) (f : Test m) (v : Vec m) :
    read (r • P) f v = r*read P f v := by simp [read,action,map_smul,smul_eq_mul]
private def hit (v : Vec m) : ℝ := if v=0 then 1 else 0
private def pos (i : Fin m) := atom (unit i)
private def minus (i : Fin m) := atom (-unit i)

private def raw (k : ℕ) (v : Vec m) : ℝ :=
  read (((∑ i : Fin m, pos i)*(∑ i : Fin m, minus i))^k) hit v

private theorem raw_succ (k : ℕ) (v : Vec m) : raw (k+1) v =
    ∑ i : Fin m, ∑ j : Fin m, raw k (v+(unit i-unit j)) := by
  simp only [raw,pow_succ',Finset.sum_mul,Finset.mul_sum,read_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [read_prod,read_prod, pos,minus,read_atom,read_atom]
  simp [sub_eq_add_neg,add_assoc]

private theorem raw_even (k : ℕ) (v : Vec m) : raw k (-v) = raw k v := by
  induction k generalizing v with
  | zero =>
    simp [raw,read,action,hit,neg_eq_zero]
  | succ k ih =>
    rw [raw_succ,raw_succ,Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [show -v + (unit j - unit i) = -(v+(unit i-unit j)) by abel, ih]

theorem coeff_raw (k : ℕ) (v : Vec m) : freeCoeff m k v = (m:ℝ)⁻¹^k * raw k v := by
  induction k generalizing v with
  | zero => simp [freeCoeff,raw,read,action,hit]
  | succ k ih =>
    have h (i j : Fin m) : raw k (unit i-unit j-v) = raw k (v+(unit j-unit i)) := by
      rw [show unit i-unit j-v = -(v+(unit j-unit i)) by abel,raw_even]
    simp only [freeCoeff,ih,h,raw_succ,pow_succ,Nat.cast_ofNat]
    simp_rw [show ∀ i j : Fin m, unit i-unit j+v = v+(unit i-unit j) from fun _ _ => add_comm ..]
    simp only [← mul_add,← mul_assoc,← Finset.mul_sum,Finset.sum_add_distrib]
    rw [show (∑ i : Fin m,∑ j : Fin m,raw k (v+(unit j-unit i))) =
      ∑ i : Fin m,∑ j : Fin m,raw k (v+(unit i-unit j)) from Finset.sum_comm]
    ring

private def series (l : List (Fin m)) (p n : ℕ) : Laurent m :=
  ((l.map pos).sum)^p * ((l.map minus).sum)^n

private def bump (v : Vec m) (i : Fin m) (a b : ℕ) : Vec m :=
  Function.update v i (v i + a - b)

private theorem action_powers (i : Fin m) (a b : ℕ) (P : Laurent m) (v : Vec m) :
    read ((pos i)^a * (minus i)^b * P) hit v = read P hit (bump v i a b) := by
  have he : (pos i)^a * (minus i)^b = atom (a • unit i + b • (-unit i)) := by
    simp [pos,minus,atom,AddMonoidAlgebra.single_pow,AddMonoidAlgebra.single_mul_single]
  rw [he,read_prod,read_atom]
  congr 1
  ext j
  by_cases h : j=i <;> simp [h,bump,unit,sub_eq_add_neg,add_assoc]

private theorem split_site (i : Fin m) (l : List (Fin m)) (p n : ℕ) (v : Vec m) :
    read (series (i::l) p n) hit v =
      ∑ a ∈ Finset.range (p+1), ∑ b ∈ Finset.range (n+1),
        ((p.choose a * n.choose b : ℕ):ℝ) * read (series l (p-a) (n-b)) hit (bump v i a b) := by
  simp only [series,List.map_cons,List.sum_cons,add_pow,Finset.sum_mul,Finset.mul_sum,read_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  rw [← read_scale,← action_powers]
  congr 1
  push_cast
  rw [Algebra.smul_def]; push_cast
  <;> ring

private def valid (l : List (Fin m)) (v : Vec m) := ∀ j, j ∉ l → v j = 0
private instance (l : List (Fin m)) (v : Vec m) : Decidable (valid l v) :=
  inferInstanceAs (Decidable (∀ _, _))

private theorem tail_count (l : List (Fin m)) (hd : l.Nodup)
    (v : Vec m) (p n : ℕ) : read (series l p n) hit v =
      if valid l v then (Q25.ways (l.map v) p n : ℝ) else 0 := by
  induction l generalizing v p n with
  | nil =>
    have hz : v = 0 ↔ valid [] v := by
      constructor
      · rintro rfl; intro j _; rfl
      · intro h; exact funext fun j => h j (by simp)
    by_cases hp : p=0 <;> by_cases hn : n=0 <;>
      simp [series,Q25.ways,hp,hn,read,action,hit,hz,zero_pow]
  | cons i l ih =>
    have hi := List.nodup_cons.mp hd
    have ok (a b : ℕ) : valid l (bump v i a b) ↔ valid (i::l) v ∧
        v i + a - b = 0 := by
      simp only [valid,bump]
      constructor
      · intro h
        refine ⟨fun j hj => ?_,?_⟩
        · have hj' : j≠i ∧ j∉l := by simpa using hj
          simpa [Function.update_of_ne hj'.1] using h j hj'.2
        · simpa only [Function.update_self] using h i hi.1
      · rintro ⟨h,e⟩ j hj
        by_cases he : j=i
        · subst j; simpa only [Function.update_self] using e
        · rw [Function.update_of_ne he]; exact h j (by simp [he,hj])
    have tail (a b : ℕ) : l.map (bump v i a b) = l.map v := by
      apply List.map_congr_left
      intro j hj
      have hji : j≠i := fun e => hi.1 (e ▸ hj)
      simp [bump,Function.update_of_ne,hji]
    rw [split_site]
    simp_rw [ih hi.2,ok,tail]
    by_cases hv : valid (i::l) v
    · simp only [hv,ite_true,true_and,List.map_cons,Q25.ways,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
        Nat.cast_mul]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      split_ifs <;> simp
    · simp [hv]

/-- Exact occupancy counting for every dimension and every degree. -/
theorem coeff_eq_ways (k : ℕ) (v : Vec m) :
    freeCoeff m k v = (m:ℝ)⁻¹^k * (Q25.ways (List.ofFn v) k k : ℝ) := by
  rw [coeff_raw]
  congr 1
  let sites : List (Fin m) := List.finRange m
  have allSites : sites = List.ofFn (fun i : Fin m => i) := by rfl
  have h (g : Fin m → Laurent m) : (sites.map g).sum = ∑ i, g i := by
    rw [allSites,List.map_ofFn,List.sum_ofFn]
    rfl
  have hr : raw k v = read (series sites k k) hit v := by
    unfold raw series; rw [h,h,mul_pow]
  have hd : sites.Nodup := List.nodup_finRange m
  have hv : valid sites v := by
    intro j hj
    exact False.elim (hj (by simp [sites]))
  rw [hr,tail_count sites hd,if_pos hv,allSites,List.map_ofFn]
  <;> rfl

/-- Independent mass counts reduce to the same scalar recursion at all m. -/
theorem mass_count (m k : ℕ) : freeCoeff m k 0 =
    (m:ℝ)⁻¹^k * (Q25.ways (List.replicate m 0) k k : ℝ) := by
  rw [coeff_eq_ways]
  have h : List.ofFn (0 : Vec m) = List.replicate m (0 : ℤ) := List.ofFn_const m 0
  rw [h]

private theorem raw_perm (e : Fin m ≃ Fin m) (k : ℕ) (v : Vec m) :
    raw k (v ∘ e) = raw k v := by
  induction k generalizing v with
  | zero =>
    have h : v ∘ e = 0 ↔ v = 0 := by
      constructor
      · intro he; ext j
        obtain ⟨i,rfl⟩ := e.surjective j
        exact congrFun he i
      · intro hv; subst v; rfl
    simp only [raw,pow_zero,read,map_one]; change hit (v ∘ e) = hit v
    simp only [hit,h]
  | succ k ih =>
    rw [raw_succ,raw_succ,← e.sum_comp (fun i => ∑ j : Fin m, raw k (v+(unit i-unit j)))]
    apply Finset.sum_congr rfl; intro i _
    rw [← e.sum_comp (fun j => raw k (v+(unit (e i)-unit j)))]
    apply Finset.sum_congr rfl; intro j _
    rw [← ih (v+(unit (e i)-unit (e j)))]
    congr 1
    ext x
    simp [Function.comp_def,unit]

/-- Relabelling the independent coordinates does not affect any Fourier coefficient. -/
theorem coeff_perm (e : Fin m ≃ Fin m) (k : ℕ) (v : Vec m) :
    freeCoeff m k (v ∘ e) = freeCoeff m k v := by
  rw [coeff_raw,coeff_raw,raw_perm]

theorem difference_equal (k : ℕ) (i j a b : Fin m) (hij : i ≠ j) (hab : a ≠ b) :
    freeCoeff m k (unit i-unit j) = freeCoeff m k (unit a-unit b) := by
  let s := Equiv.swap i a
  let e := s.trans (Equiv.swap (s j) b)
  have hsi : s i = a := Equiv.swap_apply_left i a
  have hsj : a ≠ s j := by
    intro h
    exact hij (s.injective (hsi.trans h))
  have hei : e i = a := by
    change Equiv.swap (s j) b (s i) = a
    rw [hsi, Equiv.swap_apply_of_ne_of_ne hsj hab]
  have hej : e j = b := Equiv.swap_apply_left (s j) b
  have hvec : (unit a-unit b) ∘ e = unit i-unit j := by
    ext x
    have ha : e x = a ↔ x=i := by rw [← hei]; exact e.injective.eq_iff
    have hb : e x = b ↔ x=j := by rw [← hej]; exact e.injective.eq_iff
    simp [Function.comp_def,unit,ha,hb]
  have h := coeff_perm e k (unit a-unit b)
  rwa [hvec] at h

/-- Charge is conserved by every pair step. -/
def charge (v : Vec m) : ℤ := ∑ i, v i

theorem zero_charge_coeff (k : ℕ) (v : Vec m) (h : charge v ≠ 0) :
    freeCoeff m k v = 0 := by
  induction k generalizing v with
  | zero =>
    have hn : v ≠ 0 := fun hv => h (by simp [hv,charge])
    simp [freeCoeff,hn]
  | succ k ih =>
    have ha (i j : Fin m) : charge (unit i-unit j+v) ≠ 0 := by
      simpa [charge,Finset.sum_add_distrib,Finset.sum_sub_distrib,unit] using h
    have hs (i j : Fin m) : charge (unit i-unit j-v) ≠ 0 := by
      simpa [charge,Finset.sum_sub_distrib,unit] using h
    have ha' (i j : Fin m) := ih _ (ha i j)
    have hs' (i j : Fin m) := ih _ (hs i j)
    simp [freeCoeff,ha',hs']

theorem ordinary_zero (i j : Fin m) : freeTrialCoeff m (unit i+unit j) = 0 := by
  have hn : charge (unit i+unit j) ≠ 0 := by
    simp [charge,unit,Finset.sum_add_distrib]
  simp [freeTrialCoeff,zero_charge_coeff _ _ hn]

/-- The exchangeable off-diagonal moment is determined by adjacent mass moments. -/
theorem difference_mass (k : ℕ) (a b : Fin m) (hab : a ≠ b) :
    ((m:ℝ)-1) * freeCoeff m k (unit a-unit b) = freeCoeff m (k+1) 0 - freeCoeff m k 0 := by
  let D := freeCoeff m k (unit a-unit b)
  let C := freeCoeff m k 0
  have h (i j : Fin m) : freeCoeff m k (unit i-unit j) = D + (if j=i then C-D else 0) := by
    by_cases hij : i=j
    · subst j; simp [C,D]
    · simp [D,Ne.symm hij,difference_equal k i j a b hij hab]
  have row (i : Fin m) : (∑ j : Fin m, freeCoeff m k (unit i-unit j)) = C + ((m:ℝ)-1)*D := by
    simp_rw [h]
    simp [Finset.sum_add_distrib]
    <;> ring
  have hs : freeCoeff m (k+1) 0 = C + ((m:ℝ)-1)*D := by
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le a.val |>.trans_lt a.isLt))
    rw [freeCoeff]
    simp only [add_zero,sub_zero]
    simp_rw [show ∀ i j : Fin m, (1/2:ℝ)*(freeCoeff m k (unit i-unit j)+freeCoeff m k (unit i-unit j)) =
      freeCoeff m k (unit i-unit j) from fun _ _ => by ring]
    rw [show (∑ i : Fin m, ∑ j : Fin m, freeCoeff m k (unit i-unit j)) =
      ∑ _i : Fin m, (C+((m:ℝ)-1)*D) from Finset.sum_congr rfl (fun i _ => row i)]
    simp [hm]
    <;> field_simp
  rw [hs]
  dsimp [C,D]
  <;> ring

end PathUAM.FreeMoments
#print axioms PathUAM.FreeMoments.coeff_eq_ways
#print axioms PathUAM.FreeMoments.mass_count
#print axioms PathUAM.FreeMoments.coeff_perm
#print axioms PathUAM.FreeMoments.difference_equal
#print axioms PathUAM.FreeMoments.zero_charge_coeff
#print axioms PathUAM.FreeMoments.ordinary_zero
#print axioms PathUAM.FreeMoments.difference_mass
