import PathUAM.PathZZZZZSpectrumReadout
import PathUAM.PathRepeatedFactor
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.MonoidAlgebra.Basic

noncomputable section
open scoped BigOperators
namespace PathUAM.Q25
open OddMoments
abbrev Vec := Fin 12 → ℤ

def row (v : Vec) : Fin 5 → Fin 5 → ℤ :=
  ![![0,v 4,v 9,v 9,v 4], ![v 0,v 5,v 10,v 8,v 3], ![v 1,v 6,v 11,v 7,v 2],
    ![v 2,v 7,v 11,v 6,v 1], ![v 3,v 8,v 10,v 5,v 0]]

def lattice (a b : ℤ) : Vec := ![a,b,b,a,0,a,b,b,a,0,a,b]

set_option maxHeartbeats 2000000 in
theorem kernel (v : Vec) : Phase.freq (energy 12) v = 0 ↔ ∃ a b : ℤ, v = lattice a b := by
  let w := Complex.exp (2*Real.pi*Complex.I/25)
  have hw : IsPrimitiveRoot w (5*5) := Complex.isPrimitiveRoot_exp _ (by decide)
  have h5 : IsPrimitiveRoot (w^5) 5 := IsPrimitiveRoot.pow (by decide : 0<5*5) hw rfl
  have conv : ((Phase.freq (energy 12) v : ℝ) : ℂ) =
      ∑ i : Fin 5, ∑ j : Fin 5, (row v i j : ℂ)*w^(5*j.val+i.val) := by
    simp only [Phase.freq,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,paired_energy]
    change (∑ i : Fin 12, (v i : ℂ)*(w^(i.val+1)+w^(25-(i.val+1)))) = _
    norm_num [Fin.sum_univ_succ,row,Fin.succ] <;> ring
  rw [← Complex.ofReal_eq_zero,conv]
  constructor
  · intro hz
    have rows := RepeatedFactor.residue_sums_zero 5 5 dvd_rfl hw (row v) hz
    have const (i : Fin 5) := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int (by decide : Nat.Prime 5) h5 _).mp (rows i)
    refine ⟨v 0,v 1,funext fun i => ?_⟩
    have c0 := const 0
    have c1 := const 1
    have c2 := const 2
    fin_cases i
    · rfl
    · rfl
    · exact c2 4 0
    · exact c1 4 0
    · exact c0 1 0
    · exact c1 1 0
    · exact c2 1 0
    · exact c2 3 0
    · exact c1 3 0
    · exact c0 2 0
    · exact c1 2 0
    · exact c2 2 0
  · rintro ⟨a,b,rfl⟩
    apply Finset.sum_eq_zero
    intro i _
    have h : ∀ j k : Fin 5, row (lattice a b) i j = row (lattice a b) i k := by
      intro j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
    have z := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int (by decide : Nat.Prime 5) h5 _).mpr h
    simp_rw [pow_add,pow_mul,← mul_assoc] 
    rw [← Finset.sum_mul]
    rw [z,zero_mul]

end PathUAM.Q25
#print axioms PathUAM.Q25.kernel



namespace PathUAM.Q25
open OddMoments
open scoped BigOperators
abbrev Laurent := AddMonoidAlgebra ℝ Vec
abbrev Test := Vec → ℝ

private def translate : Multiplicative Vec →* Module.End ℝ Test where
  toFun u := { toFun := fun f v => f (v+u.toAdd), map_add' := by intros; rfl,
               map_smul' := by intros; rfl }
  map_one' := by ext f v; change f (v+0)=f v; rw [add_zero]
  map_mul' a b := by ext f v; change f (v+(a.toAdd+b.toAdd))=f ((v+a.toAdd)+b.toAdd); rw [add_assoc]

private def action := AddMonoidAlgebra.lift ℝ (Module.End ℝ Test) Vec translate
private def atom (u : Vec) : Laurent := AddMonoidAlgebra.single u 1
private def read (P : Laurent) (f : Test) (v : Vec) := (action P) f v
private theorem read_atom (u v : Vec) (f : Test) : read (atom u) f v = f (v+u) := by
  simp [read,action,atom,AddMonoidAlgebra.lift_single,translate]
private theorem read_prod (P Q : Laurent) (f : Test) (v : Vec) :
    read (P*Q) f v = read P (read Q f) v := by
  change (action (P*Q)) f v = (action P) ((action Q) f) v
  rw [map_mul]; rfl
private theorem read_sum {ι} (s : Finset ι) (P : ι → Laurent) (f : Test) (v : Vec) :
    read (∑ i ∈ s,P i) f v = ∑ i ∈ s,read (P i) f v := by
  simp [read,action,map_sum,LinearMap.sum_apply,Finset.sum_apply]
private theorem read_scale (r : ℝ) (P : Laurent) (f : Test) (v : Vec) :
    read (r • P) f v = r*read P f v := by simp [read,action,map_smul,smul_eq_mul]
private def hit (v : Vec) : ℝ := if Phase.freq (energy 12) v=0 then 1 else 0
private def pos (i : Fin 12) := atom (unit i)
private def minus (i : Fin 12) := atom (-unit i)

private def raw (k : ℕ) (v : Vec) : ℝ :=
  read (((∑ i, pos i)*(∑ i, minus i))^k) hit v

private theorem raw_succ (k : ℕ) (v : Vec) : raw (k+1) v =
    ∑ i : Fin 12, ∑ j : Fin 12, raw k (v+(unit i-unit j)) := by
  simp only [raw,pow_succ',Finset.sum_mul,Finset.mul_sum,read_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [read_prod,read_prod, pos,minus,read_atom,read_atom]
  simp [sub_eq_add_neg,add_assoc]

private theorem raw_even (k : ℕ) (v : Vec) : raw k (-v) = raw k v := by
  induction k generalizing v with
  | zero =>
    simp [raw,read,action,hit,Phase.freq,Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]; split_ifs <;> simp_all
  | succ k ih =>
    rw [raw_succ,raw_succ,Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [show -v + (unit j - unit i) = -(v+(unit i-unit j)) by abel, ih]

theorem coeff_count (k : ℕ) (v : Vec) : coeff 12 k v = (12:ℝ)⁻¹^k * raw k v := by
  induction k generalizing v with
  | zero => simp [coeff,raw,read,action,hit]
  | succ k ih =>
    have h (i j : Fin 12) : raw k (unit i-unit j-v) = raw k (v+(unit j-unit i)) := by
      rw [show unit i-unit j-v = -(v+(unit j-unit i)) by abel,raw_even]
    simp only [coeff,ih,h,raw_succ,pow_succ,Nat.cast_ofNat]
    simp_rw [show ∀ i j : Fin 12, unit i-unit j+v = v+(unit i-unit j) from fun _ _ => add_comm ..]
    simp only [← mul_add,← mul_assoc,← Finset.mul_sum,Finset.sum_add_distrib]
    rw [show (∑ i : Fin 12,∑ j : Fin 12,raw k (v+(unit j-unit i))) =
      ∑ i : Fin 12,∑ j : Fin 12,raw k (v+(unit i-unit j)) from Finset.sum_comm]
    ring

end PathUAM.Q25
#print axioms PathUAM.Q25.coeff_count

namespace PathUAM.Q25
open OddMoments
open scoped BigOperators
private def series (l : List (Fin 12)) (p n : ℕ) : Laurent :=
  ((l.map pos).sum)^p * ((l.map minus).sum)^n

private def bump (v : Vec) (i : Fin 12) (a b : ℕ) : Vec :=
  Function.update v i (v i + a - b)

private theorem action_powers (i : Fin 12) (a b : ℕ) (P : Laurent) (v : Vec) :
    read ((pos i)^a * (minus i)^b * P) hit v = read P hit (bump v i a b) := by
  have he : (pos i)^a * (minus i)^b = atom (a • unit i + b • (-unit i)) := by
    simp [pos,minus,atom,AddMonoidAlgebra.single_pow,AddMonoidAlgebra.single_mul_single]
  rw [he,read_prod,read_atom]
  congr 1
  ext j
  by_cases h : j=i <;> simp [h,bump,unit,sub_eq_add_neg,add_assoc]

private theorem split_site (i : Fin 12) (l : List (Fin 12)) (p n : ℕ) (v : Vec) :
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

def ways : List ℤ → ℕ → ℕ → ℕ
  | [],p,n => if p=0 ∧ n=0 then 1 else 0
  | d::l,p,n => ∑ a ∈ Finset.range (p+1), ∑ b ∈ Finset.range (n+1),
      if d + a - b = 0 then p.choose a * n.choose b * ways l (p-a) (n-b) else 0

private def valid (l : List (Fin 12)) (v : Vec) := ∀ j, j ∉ l → v j = lattice (v 0) (v 1) j
private instance (l : List (Fin 12)) (v : Vec) : Decidable (valid l v) := inferInstanceAs (Decidable (∀ _, _))

private theorem tail_count (l : List (Fin 12)) (hd : l.Nodup) (h0 : 0 ∉ l) (h1 : 1 ∉ l)
    (v : Vec) (p n : ℕ) : read (series l p n) hit v =
      if valid l v then (ways (l.map fun j => v j-lattice (v 0) (v 1) j) p n : ℝ) else 0 := by
  induction l generalizing v p n with
  | nil =>
    have hz : Phase.freq (energy 12) v = 0 ↔ valid [] v := by
      rw [kernel]; constructor
      · rintro ⟨a,b,rfl⟩; intro j _; rfl
      · intro h; exact ⟨_,_,funext fun j => h j (by simp)⟩
    by_cases hp : p=0 <;> by_cases hn : n=0 <;>
      simp [series,ways,hp,hn,read,action,hit,hz,zero_pow]
  | cons i l ih =>
    have hi := List.nodup_cons.mp hd
    have nz : (0:Fin 12)≠i := fun h => h0 (h ▸ List.mem_cons_self)
    have no : (1:Fin 12)≠i := fun h => h1 (h ▸ List.mem_cons_self)
    have ht0 : (0:Fin 12) ∉ l := fun h => h0 (List.mem_cons_of_mem _ h)
    have ht1 : (1:Fin 12) ∉ l := fun h => h1 (List.mem_cons_of_mem _ h)
    have ok (a b : ℕ) : valid l (bump v i a b) ↔ valid (i::l) v ∧
        v i-lattice (v 0) (v 1) i + a - b = 0 := by
      simp only [valid,bump,Function.update_of_ne nz,Function.update_of_ne no]
      constructor
      · intro h
        refine ⟨fun j hj => ?_,?_⟩
        · have hj' : j≠i ∧ j∉l := by simpa using hj
          simpa [Function.update_of_ne hj'.1] using h j hj'.2
        · have e := h i hi.1
          rw [Function.update_self] at e; omega
      · rintro ⟨h,e⟩ j hj
        by_cases he : j=i
        · subst j; rw [Function.update_self]; omega
        · rw [Function.update_of_ne he]; exact h j (by simp [he,hj])
    have tail (a b : ℕ) :
        l.map (fun j => bump v i a b j-lattice (bump v i a b 0) (bump v i a b 1) j) =
        l.map (fun j => v j-lattice (v 0) (v 1) j) := by
      apply List.map_congr_left
      intro j hj
      have hji : j≠i := fun e => hi.1 (e ▸ hj)
      simp [bump,Function.update_of_ne,hji,nz,no]
    rw [split_site]
    simp_rw [ih hi.2 ht0 ht1,ok,tail]
    by_cases hv : valid (i::l) v
    · simp only [hv,ite_true,true_and,List.map_cons,ways,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
        Nat.cast_mul]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      split_ifs <;> simp
    · simp [hv]

end PathUAM.Q25

namespace PathUAM.Q25
open OddMoments
open scoped BigOperators
def rest : List (Fin 12) := [2,3,4,5,6,7,8,9,10,11]

private theorem after_two (v : Vec) (p n a b c d : ℕ) :
    read (series rest p n) hit (bump (bump v 0 a b) 1 c d) =
    (ways (rest.map fun i => v i - lattice (v 0 + a - b) (v 1 + c - d) i) p n : ℝ) := by
  let w := bump (bump v 0 a b) 1 c d
  have e0 : w 0 = v 0 + a-b := by simp [w,bump]
  have e1 : w 1 = v 1 + c-d := by simp [w,bump]
  have hv : valid rest w := by
    intro j hj
    fin_cases j <;> first | rfl | exact False.elim (hj (by decide))
  rw [tail_count rest (by decide) (by decide) (by decide) w,if_pos hv,e0,e1]
  congr 2

def count (k : ℕ) (v : Vec) : ℕ :=
  ∑ a ∈ Finset.range (k+1), ∑ b ∈ Finset.range (k+1),
    (k.choose a*k.choose b) * ∑ c ∈ Finset.range (k-a+1), ∑ d ∈ Finset.range (k-b+1),
    ((k-a).choose c*(k-b).choose d) *
    ways (rest.map fun i => v i - lattice (v 0+a-b) (v 1+c-d) i) (k-a-c) (k-b-d)

theorem coeff_eq_count (k : ℕ) (v : Vec) : coeff 12 k v = (12:ℝ)⁻¹^k * count k v := by
  rw [coeff_count]
  congr 1
  have allSites : (List.ofFn (fun i : Fin 12 => i)) = 0::1::rest := by decide
  have h (g : Fin 12 → Laurent) : ((0::1::rest).map g).sum = ∑ i, g i := by
    rw [← allSites,List.map_ofFn,List.sum_ofFn]
    rfl
  have hr : raw k v = read (series (0::1::rest) k k) hit v := by
    unfold raw series; rw [h,h,mul_pow]
  rw [hr,split_site]
  simp_rw [split_site,after_two]
  simp [count,Nat.cast_sum]

def scaled (v : Vec) : ℤ :=
  10000*12^4*(count 0 v : ℤ)-12000*12^3*(count 1 v : ℤ)+5000*12^2*(count 2 v : ℤ)-
    840*12*(count 3 v : ℤ)+49*(count 4 v : ℤ)

theorem trial_scaled (v : Vec) : trialCoeff 12 v = (scaled v : ℝ)/12^4 := by
  simp only [trialCoeff,coeff_eq_count,scaled]
  push_cast
  ring

end PathUAM.Q25
#print axioms PathUAM.Q25.trial_scaled

namespace PathUAM.Q25
open OddMoments
open scoped BigOperators

private def charge (v : Vec) := ∑ i, v i
private theorem zero_charge (k : ℕ) (v : Vec) (h : ¬ 5 ∣ charge v) : raw k v = 0 := by
  induction k generalizing v with
  | zero =>
    have hn : Phase.freq (energy 12) v ≠ 0 := by
      rintro hz
      obtain ⟨a,b,rfl⟩ := (kernel v).mp hz
      apply h
      refine ⟨a+b,?_⟩
      norm_num [charge,lattice,Fin.sum_univ_succ,Fin.succ]; ring
    simp [raw,read,action,hit,hn]
  | succ k ih =>
    rw [raw_succ]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    apply ih
    simpa [charge,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib,unit] using h

theorem ordinary_zero (i j : Fin 12) : trialCoeff 12 (unit i + unit j) = 0 := by
  have hn : ¬ 5 ∣ charge (unit i + unit j) := by
    simp [charge,unit,Finset.sum_add_distrib]
    <;> decide
  simp [trialCoeff,coeff_count,zero_charge _ _ hn]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem scaled_mass : scaled 0 = 84166740 := by decide +kernel

end PathUAM.Q25
#print axioms PathUAM.Q25.ordinary_zero
#print axioms PathUAM.Q25.scaled_mass
namespace PathUAM.Q25
open OddMoments

def label : Fin 12 → Fin 3 := ![0,1,1,0,2,0,1,1,0,2,0,1]

private theorem lattice_label (a b : ℤ) (i : Fin 12) :
    lattice a b i = (![a,b,0] : Fin 3 → ℤ) (label i) := by fin_cases i <;> rfl

private theorem raw_perm (e : Fin 12 ≃ Fin 12) (he : ∀ i, label (e i) = label i)
    (k : ℕ) (v : Vec) : raw k (v ∘ e) = raw k v := by
  induction k generalizing v with
  | zero =>
    have hl (a b : ℤ) (i : Fin 12) : lattice a b (e i) = lattice a b i := by
      simp only [lattice_label,he]
    have h : Phase.freq (energy 12) (v ∘ e) = 0 ↔ Phase.freq (energy 12) v = 0 := by
      rw [kernel,kernel]
      constructor
      · rintro ⟨a,b,h⟩
        refine ⟨a,b,funext fun j => ?_⟩
        obtain ⟨i,rfl⟩ := e.surjective j
        exact (congrFun h i).trans (hl a b i).symm
      · rintro ⟨a,b,rfl⟩; exact ⟨a,b,funext (hl a b)⟩
    simp only [raw,pow_zero,read,map_one]; change hit (v ∘ e) = hit v
    unfold hit
    by_cases hz : Phase.freq (energy 12) v = 0 <;> simp [h,hz]
  | succ k ih =>
    rw [raw_succ,raw_succ,← e.sum_comp (fun i => ∑ j : Fin 12, raw k (v+(unit i-unit j)))]
    apply Finset.sum_congr rfl; intro i _
    rw [← e.sum_comp (fun j => raw k (v+(unit (e i)-unit j)))]
    apply Finset.sum_congr rfl; intro j _
    rw [← ih (v+(unit (e i)-unit (e j)))]
    congr 1
    ext x
    simp [Function.comp_def,unit]

theorem scaled_relabel (e : Fin 12 ≃ Fin 12) (he : ∀ i, label (e i) = label i)
    (i j : Fin 12) : scaled (unit i-unit j) = scaled (unit (e i)-unit (e j)) := by
  have h (k : ℕ) : coeff 12 k (unit i-unit j) = coeff 12 k (unit (e i)-unit (e j)) := by
    rw [coeff_count,coeff_count,← raw_perm e he k (unit (e i)-unit (e j))]
    congr 2
    ext x
    simp [Function.comp_def,unit]
  have H : trialCoeff 12 (unit i-unit j) = trialCoeff 12 (unit (e i)-unit (e j)) := by
    simp only [trialCoeff,h]
  rw [trial_scaled,trial_scaled] at H
  exact_mod_cast (show (scaled (unit i-unit j):ℝ) = scaled (unit (e i)-unit (e j)) by linarith)

end PathUAM.Q25
#print axioms PathUAM.Q25.scaled_relabel

