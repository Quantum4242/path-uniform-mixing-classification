import PathUAM.PathEvenReadCertificate

/-! Local recurrence witnesses, avoiding evaluation of the complete table
on each row. A referenced value must have its own semantic proof. -/
noncomputable section
namespace PathUAM.EvenReadCertificate
open EvenPolynomialRead

def localLookup (q : Key) : List (Key × P) → Option P
  | [] => none
  | (k,p)::rs => if k=q then some p else localLookup q rs

theorem localLookup_mem (q : Key) (p : P) (rs : List (Key × P))
    (h : localLookup q rs=some p) : (q,p)∈rs := by
  induction rs with
  | nil => simp [localLookup] at h
  | cons a rs ih =>
    obtain ⟨k,v⟩ := a
    by_cases he : k=q
    · subst k
      have hv : v=p := by simpa [localLookup] using h
      subst v
      simp
    · exact List.mem_cons_of_mem _ (ih (by simpa [localLookup,he] using h))

theorem local_row_sound (x : ℝ) (q : Key) (p : P) (rs : List (Key × P))
    (href : ∀ z∈rs, value x z.2=semantic x z.1)
    (hc : (layer q).run (fun k => localLookup k rs)=some (trim p)) :
    value x p=semantic x q := by
  have hg (k : Key) (v : P) (h : localLookup k rs=some v) :
      value x v=semantic x k := href (k,v) (localLookup_mem k v rs h)
  have H := run_sound x _ hg (layer q) (trim p) hc
  rwa [value_trim,layer_sound] at H

theorem local_row_nil (x : ℝ) :
    value x [1]=semantic x ⟨false,[],0,[0]⟩ := by
  apply local_row_sound x _ _ []
  · simp
  · decide +kernel

end PathUAM.EvenReadCertificate
#print axioms PathUAM.EvenReadCertificate.localLookup_mem
#print axioms PathUAM.EvenReadCertificate.local_row_sound
#print axioms PathUAM.EvenReadCertificate.local_row_nil
