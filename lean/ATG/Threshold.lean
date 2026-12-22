import ATG.Score

/-!
# An exact one-parameter lower certificate

At threshold τ ≥ 0, replace each measured diagonal y ≥ 0 by min(y,τ)
in the test, leaving the actual approximation unchanged. The resulting
lower bound is sharp after optimizing τ, even for unequal target weights.
-/
namespace ATG
open Finset
noncomputable section
variable {I J L M : Type}

theorem clip_test (w y τ : ℝ) (hy : 0 ≤ y) (ht : 0 ≤ τ) :
    ∃ a : ℝ, (0 ≤ a ∧ a ≤ 1) ∧
      min (w ^ 2) (τ ^ 2) + (a * y) ^ 2 ≤ (w - y) ^ 2 + 2 * τ * (a * y) := by
  by_cases h : y ≤ τ
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    rw [one_mul]
    rcases le_total w τ with hwt|htw
    · nlinarith only [min_le_left (w ^ 2) (τ ^ 2), mul_nonneg (sub_nonneg.mpr hwt) hy]
    · nlinarith only [min_le_right (w ^ 2) (τ ^ 2),
        mul_nonneg (sub_nonneg.mpr htw) (show 0 ≤ w + τ - 2 * y by linarith)]
  · have hp := lt_of_le_of_lt ht (lt_of_not_ge h)
    refine ⟨τ / y,⟨div_nonneg ht hy, (div_le_one hp).mpr (le_of_not_ge h)⟩,?_⟩
    rw [div_mul_cancel₀ _ hp.ne']
    nlinarith only [min_le_right (w ^ 2) (τ ^ 2), sq_nonneg (w-y)]

variable [Fintype I]

theorem energy_queries (Y : Tensor I ℝ) :
    energy Y = ∑ x, (coords Y x) ^ 2 := by
  unfold energy
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.sum_comm]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro B _
  conv_rhs => rw [Fintype.sum_prod_type]
  simp [coords, Real.norm_eq_abs]

variable [DecidableEq I]

theorem cost_identity (w : I → I → I → I → ℝ) (s : Lab I → ℝ) (Y : Tensor I ℝ) :
    cost s Y - energy (target w - Y) =
      ∑ p, ((s p * reading Y p) ^ 2 - (labelWeight w p - reading Y p) ^ 2) := by
  unfold cost
  rw [energy_queries, ← Finset.sum_sub_distrib, sum_points]
  · apply Finset.sum_congr rfl
    intro p _
    rw [attenuate_point]
    change _ - (reading (target w) p - reading Y p) ^ 2 = _
    rw [reading_target]
    rfl
  · intro x hx
    change _ - (coords (target w) x - coords Y x) ^ 2 = _
    rw [attenuate_else _ _ hx, target_off w _ hx]
    ring

def clipped (w : I → I → I → I → ℝ) (τ : ℝ) : ℝ :=
  ∑ p, min (labelWeight w p ^ 2) (τ ^ 2)

variable [Fintype J] [Fintype L] [Fintype M]

theorem threshold_bound (w : I → I → I → I → ℝ) (u : J → Term I ℝ)
    (hu : TermsNonneg u) {τ : ℝ} (ht : 0 ≤ τ) :
    clipped w τ ≤ (Fintype.card J : ℝ) * τ ^ 2 + energy (target w - output u) := by
  have hy (p : Lab I) : 0 ≤ reading (output u) p := by
    rw [reading, coords_output]
    exact Finset.sum_nonneg fun i _ => hu i _
  choose s hs hb using fun p => clip_test (labelWeight w p) _ τ (hy p) ht
  have hsum := Finset.sum_le_sum (s := univ) fun p _ => hb p
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hi := cost_identity w s (output u)
  rw [Finset.sum_sub_distrib] at hi
  have hscore := score_budget s hs u hu τ
  unfold score at hscore
  unfold clipped
  linarith only [hi, hsum, hscore]

theorem threshold_ring (w : I → I → I → I → ℝ) (r : M → RingData I L ℝ)
    (hr : ∀ i, (r i).Nonneg) {τ : ℝ} (ht : 0 ≤ τ) :
    clipped w τ ≤ ((Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) * τ ^ 2 +
      energy (target w - network r) := by
  rw [network_expand]
  simpa only [Fintype.card_prod, pow_two] using
    threshold_bound w (terms r) (nonneg_terms r hr) ht

end
end ATG
