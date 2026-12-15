import CP444Support
import CP443Data

open scoped BigOperators Polynomial
open PathUAM.EvenFiniteInteger PathUAM.EvenFourier PathUAM.EvenHistogramRead

namespace CP445State

structure State where
  b : Bool
  word : List Bool
  K : ℕ
  r : ℤ
  h : IHist

def ofBins (b : Bool) (word : List Bool) (K : ℕ) (r : ℤ) (bins : List ℤ) : State :=
  ⟨b,word,K,r,fun j => if j ≤ K then bins[j]?.getD 0 else 0⟩

theorem bins_supported (b : Bool) (word : List Bool) (K : ℕ) (r : ℤ) (bins : List ℤ) :
    CP444Support.Supported (ofBins b word K r bins).h K := by
  intro j hj
  simp [ofBins,show ¬ j ≤ K by omega]

def checkSame (s t : State) : Bool :=
  decide (s.b = t.b ∧ s.word = t.word ∧ s.r = t.r ∧
    ∀ j : Fin (max s.K t.K+1), j.val ≠ 0 → s.h j.val = t.h j.val)

noncomputable def sem (s : State) : Polynomial ℤ :=
  CP438Polynomial.read s.b s.word s.K s.r s.h

theorem same_sound (s t : State)
    (hs : CP444Support.Supported s.h s.K) (ht : CP444Support.Supported t.h t.K)
    (hc : checkSame s t = true) : sem s = sem t := by
  have h : s.b = t.b ∧ s.word = t.word ∧ s.r = t.r ∧
    ∀ j : Fin (max s.K t.K+1), j.val ≠ 0 → s.h j.val = t.h j.val :=
      of_decide_eq_true hc
  rcases h with ⟨hb,hw,hr,hh⟩
  let L := max s.K t.K
  have he : ∀ j, j ≠ 0 → s.h j = t.h j := by
    intro j hj
    by_cases hjL : j < L+1
    · exact hh ⟨j,hjL⟩ hj
    · have hks : s.K ≤ L := le_max_left _ _
      have hkt : t.K ≤ L := le_max_right _ _
      rw [hs j (by omega), ht j (by omega)]
  unfold sem
  rw [CP444Support.read_bound s.b s.word s.K L s.r s.h (le_max_left _ _) hs,
    CP444Support.read_bound t.b t.word t.K L t.r t.h (le_max_right _ _) ht,
    hb,hw,hr]
  exact CP444Support.read_congr_positive t.b t.word L t.r s.h t.h he

def tail (s : State) (d : Bool) (ds : List Bool) : State :=
  ⟨s.b, ds, s.K+degree d, s.r, s.h⟩

def shifted (s : State) (d : Bool) (ds : List Bool) (k l : ℕ) : State :=
  ⟨s.b, ds, s.K+degree d, CP438Polynomial.moveRank s.r k l, iTransfer s.h k l⟩

theorem tail_supported (s : State) (d : Bool) (ds : List Bool)
    (h : CP444Support.Supported s.h s.K) :
    CP444Support.Supported (tail s d ds).h (tail s d ds).K := by
  exact CP444Support.supported_mono h (Nat.le_add_right _ _)

theorem shifted_supported (s : State) (d : Bool) (ds : List Bool) (k l : ℕ)
    (h : CP444Support.Supported s.h s.K) (hk : k ≤ s.K) (hl : l ≤ s.K+degree d) :
    CP444Support.Supported (shifted s d ds k l).h (shifted s d ds k l).K := by
  exact CP444Support.supported_transfer h (Nat.le_add_right _ _) (hk.trans (Nat.le_add_right _ _)) hl

/-- A raw transition with an affine coefficient a + b*n. -/
abbrev Term := State × ℤ × ℤ
def terms (s : State) (d : Bool) (ds : List Bool) : List Term :=
  (if iOffset s.b d = 0 then [] else [(tail s d ds,iOffset s.b d,0)]) ++
    (List.range (s.K+1)).flatMap (fun k =>
      if k ≠ 0 ∧ s.h k = 0 then [] else
        let a := if k=0 then -s.r else s.h k
        let b : ℤ := if k=0 then 1 else 0
        [(shifted s d ds k (k+degree d),a,b),
         (shifted s d ds k (lower k (degree d)),a,b)])

def weight (s : State) : ℕ :=
  (List.range (s.K+1)).foldl (fun a k => a+k*(s.h k).toNat) 0

structure Meta where
  state : State
  witness : List ℕ

/-- Check each witness index against the actual normalized successor state. -/
def links (states : ℕ → State) (i : ℕ) : List Term → List ℕ → Bool
  | [], [] => true
  | (s,_,_)::ts, j::js => decide (j < i) && checkSame s (states j) && links states i ts js
  | _, _ => false

def rawEdges : List Term → List ℕ → List CP443Coeff.Edge
  | (_,a,b)::ts, j::js => (j,a,b)::rawEdges ts js
  | _, _ => []

def sumA (es : List CP443Coeff.Edge) (j : ℕ) : ℤ :=
  es.foldl (fun a e => a + if e.1=j then e.2.1 else 0) 0
def sumB (es : List CP443Coeff.Edge) (j : ℕ) : ℤ :=
  es.foldl (fun a e => a + if e.1=j then e.2.2 else 0) 0

def checkMerged (es fs : List CP443Coeff.Edge) : Bool :=
  (es++fs).all (fun e => decide (sumA es e.1=sumA fs e.1 ∧ sumB es e.1=sumB fs e.1))

/-- A computable structural check, separate from arithmetic certificate validity.
The degree-prune branch still requires the semantic weight lemma. -/
def checkMeta (metadata : ℕ → Meta) (i : ℕ) (row : CP443Coeff.Row) : Bool :=
  let m := metadata i
  let s := m.state
  if weight s > wordDegree s.word then
    decide (row.constant=0) && row.edges.isEmpty && m.witness.isEmpty
  else
    match s.word with
    | [] => decide (row.constant=if s.r=0 then 1 else 0) && row.edges.isEmpty && m.witness.isEmpty
    | d::ds =>
      let ts := terms s d ds
      decide (row.constant=0) &&
      links (fun j => (metadata j).state) i ts m.witness &&
      checkMerged (rawEdges ts m.witness) row.edges

end CP445State

#print axioms CP445State.bins_supported
#print axioms CP445State.same_sound
#print axioms CP445State.tail_supported
#print axioms CP445State.shifted_supported
