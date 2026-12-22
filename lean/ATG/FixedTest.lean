import ATG.Optimal

/-!
# A fixed test and the exact slack at every weight
The multiplier uses only the target and a positive cutoff. It is strictly
positive even off the support of the target. This makes equality rigid.
-/
namespace ATG
open Finset
noncomputable section
variable {I J : Type}

def scaleAt (w τ : ℝ) : ℝ := if τ < w then τ / w else 1

theorem scale_bounds (w : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    0 < scaleAt w τ ∧ scaleAt w τ ≤ 1 := by
  unfold scaleAt
  split
  · rename_i h
    exact ⟨div_pos hτ (hτ.trans h),(div_le_one (hτ.trans h)).mpr h.le⟩
  · exact ⟨zero_lt_one,le_rfl⟩

def diagGap (w y τ : ℝ) : ℝ :=
  (w - y) ^ 2 + 2 * τ * (scaleAt w τ * y) -
    (scaleAt w τ * y) ^ 2 - min (w ^ 2) (τ ^ 2)

theorem diagGap_large (y : ℝ) {w τ : ℝ} (ht : 0 < τ) (h : τ < w) :
    diagGap w y τ = (1 - (τ / w) ^ 2) * (w - y) ^ 2 := by
  have hw := ht.trans h
  rw [diagGap,scaleAt,ite_eq_left h,min_eq_right (pow_le_pow_left₀ ht.le h.le 2)]
  field_simp
  ring

theorem diagGap_small (y : ℝ) {w τ : ℝ} (hw : 0 ≤ w) (h : w ≤ τ) :
    diagGap w y τ = 2 * (τ - w) * y := by
  rw [diagGap,scaleAt,ite_eq_right h.not_gt,min_eq_left (pow_le_pow_left₀ hw h 2)]
  ring

theorem diagGap_spec {w y τ : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y) (ht : 0 < τ) :
    0 ≤ diagGap w y τ ∧
      (diagGap w y τ = 0 ↔ (τ < w → y = w) ∧ (w < τ → y = 0)) := by
  rcases lt_trichotomy τ w with h|h|h
  · rw [diagGap_large y ht h]
    have ha : 0 < 1 - (τ / w) ^ 2 := by
      have hk := (div_lt_one (ht.trans h)).mpr h
      have hp := div_pos ht (ht.trans h)
      nlinarith
    refine ⟨mul_nonneg ha.le (sq_nonneg _),?_⟩
    simp [ha.ne',h,h.not_gt,sub_eq_zero,eq_comm]
  · subst w
    simp [diagGap_small y ht.le le_rfl]
  · rw [diagGap_small y hw h.le]
    have ha : 0 < 2 * (τ - w) := mul_pos (by norm_num) (sub_pos.mpr h)
    exact ⟨mul_nonneg ha.le hy,by simp [ha.ne',h,h.not_gt]⟩

def testAt (w : I → I → I → I → ℝ) (τ : ℝ) (p : Lab I) : ℝ := scaleAt (labelWeight w p) τ

variable [Fintype I] [DecidableEq I] [Fintype J]

def budgetGap (s : Lab I → ℝ) (τ : ℝ) (u : J → Term I ℝ) : ℝ :=
  (Fintype.card J : ℝ) * τ ^ 2 + cost s (output u) - 2 * τ * score s (output u)

theorem split_gap (w : I → I → I → I → ℝ) (τ : ℝ) (u : J → Term I ℝ) :
    (Fintype.card J : ℝ) * τ ^ 2 + energy (target w - output u) - clipped w τ =
      (∑ p, diagGap (labelWeight w p) (reading (output u) p) τ) +
        budgetGap (testAt w τ) τ u := by
  have h := cost_identity w (testAt w τ) (output u)
  rw [sum_sub_distrib] at h
  unfold budgetGap clipped score testAt diagGap
  unfold testAt at h
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum]
  linarith only [h]

theorem cutoff_equality (w : I → I → I → I → ℝ) (hw : ∀ p, 0 ≤ labelWeight w p)
    {τ : ℝ} (ht : 0 < τ) (u : J → Term I ℝ) (hu : TermsNonneg u) :
    (Fintype.card J : ℝ) * τ ^ 2 + energy (target w - output u) = clipped w τ ↔
      (∀ p, (τ < labelWeight w p → reading (output u) p = labelWeight w p) ∧
        (labelWeight w p < τ → reading (output u) p = 0)) ∧
      budgetGap (testAt w τ) τ u = 0 := by
  have hy (p : Lab I) : 0 ≤ reading (output u) p := by
    rw [reading,coords_output]
    exact sum_nonneg fun i _ => hu i _
  have hg p := diagGap_spec (hw p) (hy p) ht
  have hs (p : Lab I) : 0 ≤ testAt w τ p ∧ testAt w τ p ≤ 1 :=
    ⟨(scale_bounds _ ht).1.le,(scale_bounds _ ht).2⟩
  have hb : 0 ≤ budgetGap (testAt w τ) τ u := sub_nonneg.mpr (score_budget _ hs u hu τ)
  have hsum := sum_nonneg (s := univ) (fun p _ => (hg p).1)
  rw [← sub_eq_zero,split_gap,add_eq_zero_iff_of_nonneg hsum hb,
    sum_eq_zero_iff_of_nonneg (fun p _ => (hg p).1)]
  simp only [mem_univ, forall_const, fun p => (hg p).2]

end
end ATG
