import ATG.BlockCount

/-!
# The error gap, and two bounds at a fixed number of hits
A nonsingleton block on n labels costs n²−n+1 extra mistakes.
Writing e=n−1, this is 3e+(e−1)². Concentrating all excess labels
in a single block gives the opposite bound.
-/
namespace ATG
open Finset
variable {I J : Type}

def penalty (e : ℕ) : ℕ := if e = 0 then 0 else e ^ 2 + e + 1

theorem penalty_super (a b : ℕ) : penalty a + penalty b ≤ penalty (a+b) := by
  by_cases ha : a = 0
  · simp [ha,penalty]
  by_cases hb : b = 0
  · simp [hb,penalty]
  have hn : a+b ≠ 0 := by omega
  simp only [penalty,ite_eq_right ha,ite_eq_right hb,ite_eq_right hn]
  have hp : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  nlinarith

theorem surcharge_bounds (n : ℕ) (hn : 0 < n) :
    3 * (n - 1) ≤ surcharge n ∧ surcharge n = penalty (n-1) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rcases e with _|e
  · decide
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,surcharge,penalty,
    ite_eq_left (show 1 < e+1+1 by omega),ite_eq_right (show e+1 ≠ 0 by omega)]
  have hh : (e+1+1)^2 = (e^2 + 3*e + 2) + (e+1+1) := by ring
  rw [hh,Nat.add_sub_cancel]
  constructor
  · omega
  · ring

theorem surcharge_total (s : Finset J) (n : J → ℕ) (hn : ∀ i, 0 < n i) :
    3 * (∑ i ∈ s, (n i - 1)) ≤ ∑ i ∈ s, surcharge (n i) ∧
      (∑ i ∈ s, surcharge (n i)) ≤ penalty (∑ i ∈ s, (n i - 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [penalty]
  | @insert i s hi ih =>
    simp only [sum_insert hi,Nat.mul_add]
    exact ⟨Nat.add_le_add (surcharge_bounds _ (hn i)).1 ih.1,
      (Nat.add_le_add (surcharge_bounds _ (hn i)).2.le ih.2).trans (penalty_super _ _)⟩

variable [Fintype I] [DecidableEq I] [Fintype J]
  {w : I → I → I → I → ℝ} {τ : ℝ} {u : J → Term I ℝ}

theorem Tight.hit_bounds (h : Tight w τ u) :
    Fintype.card J ≤ (hits w (output u)).card ∧
      (hits w (output u)).card ≤ countLabels w ∧
      3 * ((hits w (output u)).card - Fintype.card J) ≤
        (errors (target w) (output u)).card - (countLabels w - Fintype.card J) ∧
      (errors (target w) (output u)).card - (countLabels w - Fintype.card J) ≤
        penalty ((hits w (output u)).card - Fintype.card J) := by
  let n (i : J) := (blockLabels (u i)).card
  have hl : (hits w (output u)).card ≤ countLabels w :=
    card_le_card (hits_sub w (output u))
  have he : (∑ i, (n i - 1)) + Fintype.card J = (hits w (output u)).card := by
    rw [h.hit_count,← show ∑ _i : J, 1 = Fintype.card J by simp,←sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (h.nonempty i)
  have hh := surcharge_total univ n h.nonempty
  rw [show (∑ i, (n i - 1)) = (hits w (output u)).card - Fintype.card J by omega] at hh
  have hu : (errors (target w) (output u)).card + Fintype.card J =
      countLabels w + ∑ i, surcharge (n i) := h.error_count
  omega

theorem Tight.gap (h : Tight w τ u) :
    (errors (target w) (output u)).card = countLabels w - Fintype.card J ∨
    countLabels w - Fintype.card J + 3 ≤ (errors (target w) (output u)).card := by
  have hh := h.hit_bounds
  have he := h.error_count
  by_cases hk : (hits w (output u)).card = Fintype.card J
  · rw [hk,Nat.sub_self,penalty,ite_eq_left rfl] at hh
    omega
  · omega

end ATG
