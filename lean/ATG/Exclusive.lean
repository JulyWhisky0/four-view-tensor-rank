import ATG.Grid

/-!
# Equality in the sum of squared costs
For a strictly positive test, there can be no shared nonzero entry.
-/
namespace ATG
open Finset
noncomputable section
variable {I J : Type} [Fintype J]

def Exclusive (u : J → Term I ℝ) : Prop :=
  ∀ i j x, coords (u i).eval x ≠ 0 → coords (u j).eval x ≠ 0 → i = j

theorem Exclusive.value {u : J → Term I ℝ} (h : Exclusive u)
    (i : J) (x : Query I) (hi : coords (u i).eval x ≠ 0) :
    coords (output u) x = coords (u i).eval x := by
  rw [coords_output]
  exact sum_eq_single i (fun j _ hji => by
    by_contra hj
    exact hji (h j i x hj hi)) (by simp)

theorem sq_sum_spec (f : J → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i ^ 2) ≤ (∑ i, f i) ^ 2 ∧
    ((∑ i, f i ^ 2) = (∑ i, f i) ^ 2 ↔
      ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) := by
  have hle (i : J) (_ : i ∈ univ) : f i ^ 2 ≤ f i * ∑ j, f j := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := f) (fun j _ => hf j) (mem_univ i)) (hf i)
  rw [pow_two (∑ i, f i),sum_mul]
  refine ⟨sum_le_sum hle,?_⟩
  rw [sum_eq_sum_iff_of_le hle]
  constructor
  · intro he i j hi hj
    by_contra hne
    have hh := he i (mem_univ _)
    rw [pow_two] at hh
    have hi' := mul_left_cancel₀ hi hh
    have hp : f i + f j ≤ ∑ k, f k := by
      classical
      have h := sum_le_univ_sum_of_nonneg (s := {i,j}) (f := f) hf
      rwa [sum_pair hne] at h
    exact hj (by linarith only [hi',hp,hf j])
  · intro he i _
    by_cases hi : f i = 0
    · simp [hi]
    have ht : ∑ j, f j = f i :=
      sum_eq_single i (fun j _ hji => by
        by_contra hj
        exact hji (he j i hj hi)) (by simp)
    rw [ht,pow_two]

variable [DecidableEq I]

theorem attenuate_pos (s : Lab I → ℝ) (hs : ∀ p, 0 < s p) (x : Query I) :
    0 < attenuate s x := by
  unfold attenuate
  split
  · apply hs
  · exact zero_lt_one

variable [Fintype I]

theorem exclusive_iff (s : Lab I → ℝ) (hs : ∀ p, 0 < s p)
    (u : J → Term I ℝ) (hu : TermsNonneg u) :
    (∑ i, cost s (u i).eval) = cost s (output u) ↔ Exclusive u := by
  let f (x : Query I) (i : J) := attenuate s x * coords (u i).eval x
  have hf (x : Query I) (i : J) : 0 ≤ f x i := mul_nonneg (attenuate_pos s hs x).le (hu i x)
  have htest (x : Query I) := sq_sum_spec (f x) (hf x)
  have hn (x : Query I) (i : J) : f x i ≠ 0 ↔ coords (u i).eval x ≠ 0 := by
    simp [f,(attenuate_pos s hs x).ne']
  unfold cost
  rw [sum_comm]
  simp only [coords_output,Finset.mul_sum]
  rw [sum_eq_sum_iff_of_le (fun x _ => (htest x).1)]
  constructor
  · intro he i j x hi hj
    exact (htest x).2.mp (he x (mem_univ _)) i j ((hn x i).mpr hi) ((hn x j).mpr hj)
  · intro he x _
    exact (htest x).2.mpr fun i j hi hj => he i j x ((hn x i).mp hi) ((hn x j).mp hj)

theorem budget_eq_iff (s : Lab I → ℝ) (hs : ∀ p, 0 < s p ∧ s p ≤ 1)
    (u : J → Term I ℝ) (hu : TermsNonneg u) (τ : ℝ) :
    budgetGap s τ u = 0 ↔ Exclusive u ∧
      ∀ i, score s (u i).eval = τ ∧ Grid s (u i) := by
  let a (i : J) := score s (u i).eval
  let b (i : J) := cost s (u i).eval
  let g (i : J) := (a i - τ) ^ 2 + (b i - a i ^ 2)
  have hs' (p : Lab I) : 0 ≤ s p ∧ s p ≤ 1 := ⟨(hs p).1.le,(hs p).2⟩
  have hb (i : J) : 0 ≤ b i - a i ^ 2 := sub_nonneg.mpr (score_term _ (hu i) s hs')
  have hg (i : J) (_ : i ∈ univ) : 0 ≤ g i := add_nonneg (sq_nonneg _) (hb i)
  have hi (i : J) : g i = 0 ↔ a i = τ ∧ Grid s (u i) := by
    unfold g
    rw [← score_eq_iff_grid _ (hu i) _ hs',
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (hb i),sq_eq_zero_iff,sub_eq_zero,sub_eq_zero]
    exact and_congr_right fun _ => eq_comm
  have hsum : ∑ i, g i = (Fintype.card J : ℝ) * τ ^ 2 + ∑ i, b i - 2 * τ * score s (output u) := by
    have hh (i : J) : g i = τ ^ 2 + b i - 2 * τ * a i := by unfold g; ring
    simp_rw [hh]
    rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,
        score_output]
  have hc : 0 ≤ cost s (output u) - ∑ i, b i := sub_nonneg.mpr (cost_output _ _ hu)
  have he : budgetGap s τ u = (cost s (output u) - ∑ i, b i) + ∑ i, g i := by
    rw [hsum,budgetGap]
    ring
  rw [he,add_eq_zero_iff_of_nonneg hc (sum_nonneg hg),sub_eq_zero,eq_comm,
    exclusive_iff s (fun p => (hs p).1) u hu,sum_eq_zero_iff_of_nonneg hg]
  simp only [hi,mem_univ,forall_const,a]

end
end ATG
