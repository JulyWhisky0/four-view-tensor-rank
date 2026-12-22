import ATG.Counting
import ATG.Frobenius

/-!
# A weighted diagonal test for nonnegative mixed-cut approximations

Each term is allowed to use either orientation. Attenuate the true
diagonal by arbitrary factors s in [0,1], leave all other queries intact.
The square of the sum of the resulting diagonal entries of one term
is bounded by its attenuated squared norm.
-/
namespace ATG
open Finset
noncomputable section
variable {I J : Type}

def labelOf (x : Query I) : Lab I := (x.2.1.1,x.1)

@[simp] theorem label_point (p : Lab I) : labelOf (point p) = p := rfl

variable [DecidableEq I]
def attenuate (s : Lab I → ℝ) (x : Query I) : ℝ :=
  if x = point (labelOf x) then s (labelOf x) else 1

@[simp] theorem attenuate_point (s : Lab I → ℝ) (p : Lab I) :
    attenuate s (point p) = s p := by simp [attenuate]

theorem attenuate_else (s : Lab I → ℝ) (x : Query I)
    (h : ∀ p, x ≠ point p) : attenuate s x = 1 := ite_eq_right (h _)

variable [Fintype I] [Fintype J]

def score (s : Lab I → ℝ) (Y : Tensor I ℝ) : ℝ := ∑ p, s p * reading Y p
def cost (s : Lab I → ℝ) (Y : Tensor I ℝ) : ℝ :=
  ∑ x, (attenuate s x * coords Y x) ^ 2

omit [Fintype I] in
theorem cross_pair (t : Term I ℝ) (h : ∀ x, 0 ≤ coords t.eval x)
    (s : Lab I → ℝ) (hs : ∀ p, 0 ≤ s p ∧ s p ≤ 1) (p q : Lab I) :
    2 * ((s p * reading t.eval p) * (s q * reading t.eval q)) ≤
      (attenuate s (cross t.isH p q) * coords t.eval (cross t.isH p q)) ^ 2 +
      (attenuate s (cross t.isH q p) * coords t.eval (cross t.isH q p)) ^ 2 := by
  by_cases he : p = q
  · subst q
    rw [cross_self, attenuate_point, reading]
    exact le_of_eq (by ring)
  · rw [attenuate_else _ _ (off_cross _ he), attenuate_else _ _ (off_cross _ (Ne.symm he)),
        one_mul, one_mul, mul_mul_mul_comm (s p) _ (s q), term_cross]
    have hpq := (mul_le_of_le_one_left (hs q).1 (hs p).2).trans (hs q).2
    have hxy := mul_nonneg (h (cross t.isH p q)) (h (cross t.isH q p))
    have hle := mul_le_of_le_one_left hxy hpq
    nlinarith only [hle, sq_nonneg (coords t.eval (cross t.isH p q) -
                                    coords t.eval (cross t.isH q p))]

theorem score_term (t : Term I ℝ) (h : ∀ x, 0 ≤ coords t.eval x)
    (s : Lab I → ℝ) (hs : ∀ p, 0 ≤ s p ∧ s p ≤ 1) :
    score s t.eval ^ 2 ≤ cost s t.eval := by
  let f (x : Query I) := (attenuate s x * coords t.eval x) ^ 2
  let g (p q : Lab I) := f (cross t.isH p q)
  have hc : (∑ p, ∑ q, g p q) ≤ cost s t.eval := by
    let e (u : Lab I × Lab I) := cross t.isH u.1 u.2
    have hinj : Function.Injective e := cross_injective t.isH
    have hsum := Finset.sum_le_univ_sum_of_nonneg
      (s := Finset.univ.image e) (f := f) (fun _ => sq_nonneg _)
    rw [Finset.sum_image hinj.injOn, Fintype.sum_prod_type] at hsum
    exact hsum
  have hd : 2 * (score s t.eval ^ 2) ≤ (∑ p, ∑ q, g p q) + (∑ q, ∑ p, g p q) := by
    unfold score
    rw [pow_two, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => cross_pair t h s hs p q
  rw [Finset.sum_comm (f := fun q p => g p q)] at hd
  linarith

omit [DecidableEq I] in
theorem score_output (s : Lab I → ℝ) (u : J → Term I ℝ) :
    score s (output u) = ∑ i, score s (u i).eval := by
  simp only [score, reading, coords_output, Finset.mul_sum]
  exact Finset.sum_comm

theorem cost_output (s : Lab I → ℝ) (u : J → Term I ℝ) (hu : TermsNonneg u) :
    ∑ i, cost s (u i).eval ≤ cost s (output u) := by
  unfold cost
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [coords_output, mul_pow]
  simp_rw [mul_pow]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => coords (u j).eval x) (fun j _ => hu j x) (mem_univ i))
    (hu i x)

theorem score_budget (s : Lab I → ℝ) (hs : ∀ p, 0 ≤ s p ∧ s p ≤ 1)
    (u : J → Term I ℝ) (hu : TermsNonneg u) (τ : ℝ) :
    2 * τ * score s (output u) ≤ (Fintype.card J : ℝ) * τ ^ 2 + cost s (output u) := by
  have hi (i : J) : 2 * τ * score s (u i).eval ≤ τ ^ 2 + cost s (u i).eval := by
    nlinarith only [score_term _ (hu i) s hs, sq_nonneg (score s (u i).eval - τ)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hh
  rw [score_output]
  exact hh.trans (add_le_add_right (cost_output s u hu) _)

end
end ATG
