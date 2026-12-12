import PathUAM.PathEvenCentral35Actual
import PathUAM.PathEvenCentral35Split
import PathUAM.PathEvenCentral35CompanionCount

/-! DP III §4.4. A reduced mixed block in a length-five relation
must have conductor 35. If the relation avoids the origin coset,
both possible locations of that block are excluded. -/
noncomputable section
open scoped BigOperators
namespace PathUAM.EvenCentral35
open EvenParity EvenProjective EvenBlockLocalization EvenMixedLocalization
open EvenLargeMixedCount Localization Conductor385Closure
variable {m : ℕ}

theorem small_reduced_prime_or35 (c : Fin m → ℤ)
    (h3 : ¬3∣modulus m) (C : Finset (Fin (modulus m)))
    (hC : C⊆support m c) (hm : MinimalZero (term m c) C)
    (hb : C.card≤10) (d g t : ℕ) (hd : 1<d) (hodd : d%2=1)
    (hsq : Squarefree d) (hn : modulus m=g*d) (ht : t<g)
    (hres : ∀ i∈C,i.val%g=t)
    (hred : ∀ p : ℕ,p.Prime → p∣d →
      ∃ i∈C,∃ j∈C,i.val%(g*p)≠j.val%(g*p)) :
    d.Prime ∨ (d=35 ∧ C.card=10) := by
  classical
  obtain ⟨S,hS,hcard,hs,hm'⟩ := selected_coset_transport c g d t hn ht C hC hm hres
  let B := EvenCosetTransport.coeff m c g d t hn ht
  let w := -(root m)^g
  have hw : IsPrimitiveRoot w d := EvenCosetTransport.reduced_root m g d hn hodd
  have hR (p : ℕ) (hp : p.Prime) (hpd : p∣d) :
      ∃ i∈S,∃ j∈S,i.val%p≠j.val%p :=
    selected_reduced g d t p hn ht C S hS (hred p hp hpd)
  have hf (p : ℕ) (hp : p.Prime) (hpd : p∣d) : 5≤p := by
    have hp2 := hp.two_le
    by_contra! he
    rcases (show p=2 ∨ p=3 ∨ p=4 by omega) with rfl|rfl|rfl
    · obtain ⟨k,hk⟩ := hpd
      omega
    · exact h3 (hpd.trans ⟨g,by rw [hn]; ring⟩)
    · norm_num at hp
  have hclass := ConductorInventory.normalized_inventory d hd hsq hw S B
    (fun i => i.val) (by omega) (fun i _ => i.isLt)
    (fun i _ j _ he => Fin.ext he) hm' hR hf
  have hmQ : MinimalZero (fun i : Fin d => ((B i:ℚ):ℂ)*w^i.val) S := by
    simpa only [Rat.cast_intCast] using hm'
  have hpair (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
      (hpd : p∣d) (hqd : q∣d) : p+q≤C.card+2 := by
    rw [← hcard]
    exact CyclicBudget.pair_of_divisors d hsq hw S (fun i => (B i:ℚ))
      (fun i => i.val) hmQ hR p q hp hq hne hpd hqd
  rcases hclass with hp|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl hp
  · have H := hpair 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact Or.inr ⟨rfl,by omega⟩
  · have H := hpair 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  · have H := hpair 5 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  · have H := hpair 5 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  · have H := hpair 7 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  · have H := hpair 7 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  · have H := hpair 5 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    omega

theorem anti_catalog_weight (x : Axis) (hx : x∈antiCatalog) :
    antiWeight x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2=10 := by
  have H : ∀ x∈antiCatalog,
      antiWeight x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2=10 := by decide +kernel
  exact H x hx

set_option maxHeartbeats 1000000 in
theorem weight_five_no_mixed_outside_zero (c : Fin m → ℤ) (G : ℕ)
    (hG : modulus m=G*35) (hout : ∀ i∈support m c,i.val%G≠0)
    (h3 : ¬3∣modulus m) (hb : OddMoments.weight c≤5)
    (hz : Phase.freq (energy m) c=0) :
    EvenPrimePartition.NoMixed m c := by
  intro C hC hm d g t hd hodd hsq hn ht hres hred
  have hcard : C.card≤10 := by
    have H := (Finset.card_le_card hC).trans (support_card_le m c)
    omega
  rcases small_reduced_prime_or35 c h3 C hC hm hcard d g t hd hodd hsq hn ht hres hred with
    hp|⟨rfl,h10⟩
  · exact hp
  have hg : g=G := by omega
  subst G
  have ht0 : t≠0 := by
    obtain ⟨i,hi⟩ := hm.1
    intro he
    exact hout i (hC hi) ((hres i hi).trans he)
  by_cases hcent : 2*t=g
  · have hsh : Shape 35 C.card := Or.inl (Or.inr (Or.inl ⟨rfl,by omega⟩))
    have hl := localize_mixed m c h3 (by omega) hz C hC hm 35 g t hn hsh (by decide) hres t
    have h5 := hred 5 (by decide) (by decide)
    have h7 := hred 7 (by decide) (by decide)
    let B := EvenRecenter.centered m c g 17 t hn ht
    have hcat : axes B∈antiCatalog :=
      actual_half_catalog c g t hn ht hcent h3 (by omega) hz C hC hm (by omega) hres h5 h7
    have hw := EvenCosetTransport.reduced_root m g 35 hn (by decide)
    have h0 : B 0=0 := EvenRecenter.centered_zero m c g 17 t hn ht hcent
    have ha : ∀ i,B (reflect 35 i)= -B i := EvenRecenter.centered_anti m c g 17 t hn ht hcent
    have he : (∑ i,(B i:ℂ)* (-(root m)^g)^i.val)=0 :=
      EvenRecenter.centered_eval_zero m c g 17 t hn ht hl
    have H := anti_axes_mass B hw he h0 ha
    have hw10 := anti_catalog_weight (axes B) hcat
    have hmass20 : (∑ i, |B i|)=(20:ℤ) := by
      rw [H,hw10]
      norm_num
    have H' := EvenRecenter.centered_mass m c g 17 t hn ht
    rw [← EvenCosetTransport.coset_mass m c g 35 t hn ht] at H'
    have hmle := local_mass_le c g 35 t hn ht
    have hL : (∑ i,(B i).natAbs)≤10 := H'.trans_le (hmle.trans (by omega))
    have hcast : (∑ i, |B i|)≤(10:ℤ) := by
      rw [← EvenAntiTransport.cast_mass]
      exact_mod_cast hL
    exact False.elim (by omega)
  · obtain ⟨_,h20,_,_,_⟩ := EvenNoncentral35.noncentral_pair c g t hn
      (by omega) ht hcent (by omega) C hC (by omega) hres
    have H := support_card_le m c
    omega

theorem remainder_outside (c : Fin m → ℤ) (g : ℕ) (hn : modulus m=g*35)
    (hg : 0<g) : ∀ i∈support m (remainder c g 0),i.val%g≠0 := by
  intro i hi h
  have H := (mem_support m (remainder c g 0) i).mp hi
  rw [lift_remainder c g 0 hn hg (Or.inl rfl) i,if_pos h] at H
  exact H rfl

theorem actual_companion_single (U : Finset (Fin m)) (c : Fin m → ℤ) (g : ℕ)
    (hn : modulus m=g*35) (hg : 0<g) (h3 : ¬3∣modulus m)
    (hU : ∀ i,c i≠0 → i∈U)
    (hb : OddMoments.weight c≤10) (hz : Phase.freq (energy m) c=0)
    (hl : (∑ j : Fin (modulus m),if j.val%g=0 then term m c j else 0)=0)
    (ha : restrict c g 0≠0) (hr : remainder c g 0≠0) :
    EvenPrimePairMass.Single U (remainder c g 0) 5 1 := by
  obtain ⟨_,hw,_⟩ := companion_budget c g 0 hn hg (Or.inl rfl) h3 hb hz hl ha hr
  have hR := (split_relation c g 0 hn hg (Or.inl rfl) hz hl).2
  have hp := weight_five_no_mixed_outside_zero (remainder c g 0) g hn
    (remainder_outside c g hn hg) h3 (by omega) hR
  have hU' : ∀ i,remainder c g 0 i≠0 → i∈U := by
    intro i hi
    apply hU
    intro he
    exact hi (by simp [remainder,he])
  have hnz : ∃ i,remainder c g 0 i≠0 := by
    by_contra! h
    apply hr
    funext i
    exact h i
  exact pure_weight_five U _ hU' h3 hR hp hw hnz

end PathUAM.EvenCentral35
#print axioms PathUAM.EvenCentral35.small_reduced_prime_or35
#print axioms PathUAM.EvenCentral35.anti_catalog_weight
#print axioms PathUAM.EvenCentral35.weight_five_no_mixed_outside_zero
#print axioms PathUAM.EvenCentral35.remainder_outside
#print axioms PathUAM.EvenCentral35.actual_companion_single
