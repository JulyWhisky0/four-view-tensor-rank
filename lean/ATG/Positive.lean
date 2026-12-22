import ATG.Strict
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Nonnegative networks

A rectangle contained in either permutation support can cover at most
one nonzero entry. All label counts below are explicit and finite.
-/
namespace ATG
open Finset
variable {I K J L M : Type} [DecidableEq I] [Field K]

def labelWeight (w : I → I → I → I → K) (p : Lab I) : K :=
  w p.1 p.2.1 p.2.2.1 p.2.2.2

theorem at_label (w : I → I → I → I → K) (p : Lab I) :
    target w (qa p) (qb p) (qc p) (qd p) = labelWeight w p := by
  simp [target,qa,qb,qc,qd,labelWeight]

theorem off_label (w : I → I → I → I → K) (A B C D : Site I)
    (h : target (fun _ _ _ _ => (1 : K)) A B C D = 0) :
    target w A B C D = 0 := by
  unfold target at *
  split_ifs at * <;> simp_all

theorem rect_unique (w : I → I → I → I → K) (u : Term I K)
    (hs : ∀ A B C D, target w A B C D = 0 → u.eval A B C D = 0)
    (p q : Lab I)
    (hp : u.eval (qa p) (qb p) (qc p) (qd p) ≠ 0)
    (hq : u.eval (qa q) (qb q) (qc q) (qd q) ≠ 0) : p = q := by
  by_contra h
  cases u with
  | hor f g =>
    have hz := hs (qa p) (qb p) (qc q) (qd q)
      (off_label w _ _ _ _ (by rw [perm_H, ite_eq_right h]))
    exact (mul_ne_zero (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hq)) hz
  | ver f g =>
    have hz := hs (qa p) (qb q) (qc q) (qd p)
      (off_label w _ _ _ _ (by rw [perm_V, ite_eq_right h]))
    exact (mul_ne_zero (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hq)) hz

variable [Fintype I] [Fintype J] [DecidableEq K]

/-- Support-compatible decompositions have no cancellation on zero entries. -/
theorem support_cost (w : I → I → I → I → K) (u : J → Term I K)
    (h : target w = output u)
    (hs : ∀ i A B C D, target w A B C D = 0 → (u i).eval A B C D = 0) :
    countLabels w ≤ Fintype.card J := by
  let P := univ.filter (fun p : Lab I => labelWeight w p ≠ 0)
  have hit (p : ↥P) : ∃ i : J, (u i).eval (qa p) (qb p) (qc p) (qd p) ≠ 0 := by
    have he : labelWeight w p ≠ 0 := (mem_filter.mp p.property).2
    rw [← at_label, h] at he
    simp only [output, Finset.sum_apply] at he
    obtain ⟨i,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    exact ⟨i,hn⟩
  choose f hf using hit
  have hf' : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    apply rect_unique w (u (f p)) (hs (f p)) p q (hf p)
    rw [he]
    exact hf q
  have hr := Fintype.card_le_of_injective f hf'
  rw [Fintype.card_coe] at hr
  exact hr

variable [LinearOrder K] [IsStrictOrderedRing K] [Fintype L] [Fintype M]

def RingData.Nonneg (r : RingData I L K) : Prop :=
  (∀ A i k, 0 ≤ r.a A i k) ∧ (∀ B k j, 0 ≤ r.b B k j) ∧
  (∀ C j l, 0 ≤ r.c C j l) ∧ (∀ D l i, 0 ≤ r.d D l i)

omit [DecidableEq I] [Fintype I] [DecidableEq K] in
theorem RingData.term_nonneg (r : RingData I L K) (hr : r.Nonneg)
    (p : I × I) (A B C D : Site I) : 0 ≤ (r.term p).eval A B C D := by
  obtain ⟨ha,hb,hc,hd⟩ := hr
  cases h : r.horizontal
  · simp only [RingData.term, h, Bool.false_eq_true, ↓reduceIte, Term.eval]
    exact mul_nonneg (sum_nonneg fun _ _ => mul_nonneg (ha ..) (hd ..))
      (sum_nonneg fun _ _ => mul_nonneg (hc ..) (hb ..))
  · simp only [RingData.term, h, ↓reduceIte, Term.eval]
    exact mul_nonneg (sum_nonneg fun _ _ => mul_nonneg (ha ..) (hb ..))
      (sum_nonneg fun _ _ => mul_nonneg (hc ..) (hd ..))

theorem nonneg_cost (w : I → I → I → I → K) (r : M → RingData I L K)
    (h : target w = network r) (hr : ∀ i, (r i).Nonneg) :
    countLabels w ≤ Fintype.card M * Fintype.card I ^ 2 := by
  rw [network_expand] at h
  have hs (i : M × I × I) (A B C D : Site I) (hz : target w A B C D = 0) :
      (terms r i).eval A B C D = 0 := by
    rw [h] at hz
    simp only [output, Finset.sum_apply] at hz
    have hn (j : M × I × I) : 0 ≤ (terms r j).eval A B C D :=
      RingData.term_nonneg _ (hr j.1) j.2 A B C D
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hz i (mem_univ i)
  simpa only [Fintype.card_prod, pow_two] using support_cost w (terms r) h hs

theorem nonneg_full (r : M → RingData I L K)
    (h : target (fun _ _ _ _ => (1 : K)) = network r)
    (hr : ∀ i, (r i).Nonneg) : Fintype.card I ^ 2 ≤ Fintype.card M := by
  classical
  have hcost := nonneg_cost _ r h hr
  simp [countLabels, Fintype.card_prod] at hcost
  by_cases hp : Fintype.card I = 0
  · simp [hp]
  · apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.pos_of_ne_zero hp) 2)
    convert hcost using 1
    ring
end ATG
