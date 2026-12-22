import ATG.Energy

/-!
# Signing without probability

For each new summand at least one sign does not increase the squared
norm by more than the summand's own energy. The sign is shared by
all output coordinates. Two applications enforce a product of signs.
-/
namespace ATG
open Finset
variable {K U V : Type} [RCLike K] [Fintype V]

theorem sign_step (x y : V → K) :
    ∃ a : K, (a = 1 ∨ a = -1) ∧
      ∑ j, ‖x j + a * y j‖ ^ 2 ≤ (∑ j, ‖x j‖ ^ 2) + ∑ j, ‖y j‖ ^ 2 := by
  have hp : (∑ j, ‖x j + y j‖ ^ 2) + (∑ j, ‖x j - y j‖ ^ 2) =
      2 * ((∑ j, ‖x j‖ ^ 2) + ∑ j, ‖y j‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => parallelogram_law_with_norm K _ _
  by_cases h : (∑ j, ‖x j + y j‖ ^ 2) ≤ (∑ j, ‖x j‖ ^ 2) + ∑ j, ‖y j‖ ^ 2
  · exact ⟨1, Or.inl rfl, by simpa only [one_mul] using h⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    simp only [neg_one_mul, ← sub_eq_add_neg]
    linarith

theorem sign_energy (s : Finset U) (f : U → V → K) :
    ∃ σ : U → K, (∀ i, ‖σ i‖ = 1) ∧
      ∑ j, ‖∑ i ∈ s, σ i * f i j‖ ^ 2 ≤ ∑ i ∈ s, ∑ j, ‖f i j‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ,hσ,hs⟩ := ih
    obtain ⟨a,ha,hstep⟩ := sign_step (fun j => ∑ k ∈ s, σ k * f k j) (f i)
    refine ⟨Function.update σ i a, ?_, ?_⟩
    · intro k
      by_cases h : k = i
      · subst k
        rcases ha with rfl | rfl <;> simp
      · rw [Function.update_of_ne h, hσ]
    · have hsum (j : V) :
          ∑ k ∈ insert i s, Function.update σ i a k * f k j =
          (∑ k ∈ s, σ k * f k j) + a * f i j := by
        rw [Finset.sum_insert hi, Function.update_self, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun k hk => by
          rw [Function.update_of_ne (show k ≠ i by rintro rfl; contradiction)]
      simp only [hsum, Finset.sum_insert hi]
      rw [add_comm (∑ j, ‖f i j‖ ^ 2)]
      exact hstep.trans (add_le_add_left hs _)
end ATG
