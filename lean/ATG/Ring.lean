import ATG.Hamming

/-!
# Ring networks and local erasures

The two internal strong bonds are summed completely inside the pair factors.
Their dimension is arbitrary. Only the two weak bonds matter for the bound.
-/
namespace ATG
open Finset
variable {I K L M : Type} [Field K] [Fintype L] [Fintype I] [Fintype M]

structure RingData (I L K : Type) where
  horizontal : Bool
  a : Site I → I → L → K
  b : Site I → L → I → K
  c : Site I → I → L → K
  d : Site I → L → I → K

def RingData.eval (r : RingData I L K) : Tensor I K :=
  fun A B C D => ∑ i : I, ∑ j : I, ∑ k : L, ∑ l : L,
    if r.horizontal then
      r.a A i k * r.b B k j * r.c C j l * r.d D l i
    else
      r.a A i k * r.d D k j * r.c C j l * r.b B l i

def RingData.term (r : RingData I L K) (p : I × I) : Term I K :=
  if r.horizontal then
    .hor (fun A B => ∑ k, r.a A p.1 k * r.b B k p.2)
      (fun C D => ∑ l, r.c C p.2 l * r.d D l p.1)
  else
    .ver (fun A D => ∑ k, r.a A p.1 k * r.d D k p.2)
      (fun C B => ∑ l, r.c C p.2 l * r.b B l p.1)

theorem RingData.expand (r : RingData I L K) :
    r.eval = ∑ p : I × I, (r.term p).eval := by
  funext A B C D
  rw [Fintype.sum_prod_type]
  cases h : r.horizontal <;>
    simp only [RingData.eval, RingData.term, h, Bool.false_eq_true, ↓reduceIte,
      Term.eval, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc] <;>
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def terms (r : M → RingData I L K) (j : M × I × I) : Term I K :=
  (r j.1).term j.2

def network (r : M → RingData I L K) : Tensor I K := ∑ i, (r i).eval

theorem network_expand (r : M → RingData I L K) :
    network r = output (terms r) := by
  unfold network output
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => RingData.expand (r i)

variable [AddCommGroup I] [DecidableEq I]

theorem ring_hamming [DecidableEq K] (r : M → RingData I L K) (w : I → I → I → I → K) :
    countLabels w ≤ Fintype.card M * Fintype.card I ^ 3 +
      (errors (target w) (network r)).card := by
  rw [network_expand]
  convert hamming w (terms r) using 2
  simp [Fintype.card_prod, pow_succ, mul_left_comm, mul_comm]

/-- A mask is local: the four predicates may not inspect the other sites. -/
structure Mask (I : Type) where
  a : Site I → Bool
  b : Site I → Bool
  c : Site I → Bool
  d : Site I → Bool

def Mask.valid (m : Mask I) (A B C D : Site I) : Bool :=
  m.a A && m.b B && m.c C && m.d D

def Mask.weight (m : Mask I) (a b c j : I) : K :=
  if m.valid (b,c,j) (a,c,j) (a,b,j) (a,c,b) then 1 else 0

def Mask.apply (m : Mask I) (t : Tensor I K) : Tensor I K :=
  fun A B C D => if m.valid A B C D then t A B C D else 0

def Mask.erase (m : Mask I) (r : RingData I L K) : RingData I L K :=
  { horizontal := r.horizontal
    a := fun A i l => if m.a A then r.a A i l else 0
    b := fun B k j => if m.b B then r.b B k j else 0
    c := fun C j l => if m.c C then r.c C j l else 0
    d := fun D k i => if m.d D then r.d D k i else 0 }

omit [Fintype I] [AddCommGroup I] in
theorem Mask.apply_target (m : Mask I) :
    m.apply (target (fun _ _ _ _ => (1 : K))) = target m.weight := by
  funext A B C D
  obtain ⟨a,c,j⟩ := B
  obtain ⟨a',c',b⟩ := D
  by_cases ha : A = (b,c,j)
  · subst A
    by_cases hc : C = (a,b,j)
    · subst C
      by_cases h : a = a' ∧ c = c'
      · obtain ⟨rfl,rfl⟩ := h
        simp [apply, target, weight]
      · simp [apply, target, h]
    · simp [apply, target, hc]
  · simp [apply, target, ha]

omit [AddCommGroup I] [DecidableEq I] in
theorem Mask.apply_network (m : Mask I) (r : M → RingData I L K) :
    m.apply (network r) = network (fun i => m.erase (r i)) := by
  funext A B C D
  cases h₁ : m.a A <;> cases h₂ : m.b B <;> cases h₃ : m.c C <;>
    cases h₄ : m.d D <;>
    simp [apply, network, RingData.eval, erase, valid, h₁, h₂, h₃, h₄]

def Mask.mistakes [DecidableEq K] (m : Mask I) (r : M → RingData I L K) : Finset (Query I) :=
  univ.filter fun p =>
    m.valid p.1 p.2.1 p.2.2.1 p.2.2.2 = true ∧
    target (fun _ _ _ _ => (1 : K)) p.1 p.2.1 p.2.2.1 p.2.2.2 ≠
      network r p.1 p.2.1 p.2.2.1 p.2.2.2

theorem masked_ring [DecidableEq K] (m : Mask I) (r : M → RingData I L K) :
    countLabels (K := K) m.weight ≤ Fintype.card M * Fintype.card I ^ 3 +
      (m.mistakes r).card := by
  have h := ring_hamming (fun i => m.erase (r i)) (K := K) m.weight
  rw [← m.apply_target, ← m.apply_network] at h
  have he : errors (m.apply (target (fun _ _ _ _ => (1 : K)))) (m.apply (network r)) =
      m.mistakes r := by
    ext p
    unfold errors Mask.mistakes
    rw [Finset.mem_filter, Finset.mem_filter]
    cases hv : m.valid p.1 p.2.1 p.2.2.1 p.2.2.2 <;>
      simp [Mask.apply, hv]
  rwa [he] at h
end ATG
