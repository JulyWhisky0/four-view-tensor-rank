import ATG.Energy

namespace ATG
open Finset Matrix
variable {K U : Type} [RCLike K] [Fintype U] [DecidableEq U]

theorem partial_energy (M : Matrix U U K) (d : U → K) (s : Finset U)
    (hd : ∀ i ∈ s, ‖d i‖ = 1) {R : ℕ} (hr : M.rank ≤ R) :
    ((s.card - R : ℕ) : ℝ) ≤ ∑ i, ∑ j, ‖(Matrix.diagonal d - M) i j‖ ^ 2 := by
  let E := Matrix.diagonal d - M
  by_cases hc : R ≤ s.card
  · let f : ↥s → U := Subtype.val
    have hk := kernel_energy (M.submatrix f f) (d ∘ f) (fun i => hd i i.property)
    have hm : Matrix.diagonal (d ∘ f) - M.submatrix f f = E.submatrix f f := by
      ext i j
      simp [Matrix.diagonal_apply, E, f]
    rw [Fintype.card_coe, hm] at hk
    have hR : ((M.submatrix f f).rank : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast (Matrix.rank_submatrix_le M f f).trans hr
    have hcoe : ∑ i : ↥s, ∑ j : ↥s, ‖E.submatrix f f i j‖ ^ 2 ≤
        ∑ i, ∑ j, ‖E i j‖ ^ 2 := by
      simp only [Matrix.submatrix_apply, f]
      rw [Finset.sum_coe_sort s (fun i => ∑ j : ↥s, ‖E i j.val‖ ^ 2)]
      refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := s) fun i =>
        Finset.sum_nonneg fun j _ => sq_nonneg ‖E i j‖)
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_coe_sort s (fun j => ‖E i j‖ ^ 2)]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg ‖E i j‖
    rw [Nat.cast_sub hc, sub_le_iff_le_add']
    exact hk.trans (add_le_add hR hcoe)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hc), Nat.cast_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end ATG
