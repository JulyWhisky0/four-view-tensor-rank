import ATG.FixedTest

/-!
# Equality in the one-term estimate
The support is a full square in the label grid of this term's own cut.
The two opposite off-diagonal readings have the same magnitude.
-/
namespace ATG
open Finset
noncomputable section
variable {I : Type} [DecidableEq I]

def tile (s : Lab I → ℝ) (t : Term I ℝ) (x : Query I) : ℝ :=
  (attenuate s x * coords t.eval x) ^ 2

def mass (s : Lab I → ℝ) (t : Term I ℝ) (p : Lab I) : ℝ := s p * reading t.eval p

structure Grid (s : Lab I → ℝ) (t : Term I ℝ) : Prop where
  outside : ∀ x, (∀ p q, x ≠ cross t.isH p q) → coords t.eval x = 0
  square : ∀ p q, tile s t (cross t.isH p q) = mass s t p * mass s t q

theorem pair_rigid (t : Term I ℝ) (h : ∀ x, 0 ≤ coords t.eval x)
    (s : Lab I → ℝ) (hs : ∀ p, 0 ≤ s p ∧ s p ≤ 1) (p q : Lab I)
    (he : 2 * (mass s t p * mass s t q) =
      tile s t (cross t.isH p q) + tile s t (cross t.isH q p)) :
    tile s t (cross t.isH p q) = mass s t p * mass s t q := by
  by_cases hp : p = q
  · subst q
    linarith only [he]
  have hprod : mass s t p * mass s t q ≤
      coords t.eval (cross t.isH p q) * coords t.eval (cross t.isH q p) := by
    unfold mass
    rw [mul_mul_mul_comm,term_cross]
    exact mul_le_of_le_one_left (mul_nonneg (h _) (h _))
      ((mul_le_of_le_one_left (hs q).1 (hs p).2).trans (hs q).2)
  simp only [tile,attenuate_else s _ (off_cross _ hp),
    attenuate_else s _ (off_cross _ (Ne.symm hp)),one_mul] at he ⊢
  have hz : coords t.eval (cross t.isH p q) - coords t.eval (cross t.isH q p) = 0 := by
    apply sq_eq_zero_iff.mp
    nlinarith only [hprod,he,sq_nonneg (coords t.eval (cross t.isH p q) -
      coords t.eval (cross t.isH q p))]
  rw [sub_eq_zero.mp hz] at he ⊢
  linarith only [he]

variable [Fintype I]

theorem grid_sum (s : Lab I → ℝ) (t : Term I ℝ) :
    (∑ p, ∑ q, tile s t (cross t.isH p q)) ≤ cost s t.eval ∧
    ((∑ p, ∑ q, tile s t (cross t.isH p q)) = cost s t.eval ↔
      ∀ x, (∀ p q, x ≠ cross t.isH p q) → coords t.eval x = 0) := by
  let e (u : Lab I × Lab I) := cross t.isH u.1 u.2
  let G := univ.image e
  have hs : (∑ x ∈ G, tile s t x) = ∑ p, ∑ q, tile s t (cross t.isH p q) := by
    unfold G
    rw [sum_image (cross_injective t.isH).injOn,Fintype.sum_prod_type]
  have ht : (∑ x ∈ (univ \ G), tile s t x) + ∑ x ∈ G, tile s t x = cost s t.eval :=
    sum_sdiff (subset_univ G)
  have hn (x : Query I) (_ : x ∈ (univ \ G)) : 0 ≤ tile s t x := sq_nonneg _
  have hp (x : Query I) : x ∈ (univ \ G) ↔ ∀ p q, x ≠ cross t.isH p q := by
    simp [G,e,eq_comm]
  have hz (x : Query I) (hx : x ∈ (univ \ G)) : tile s t x = 0 ↔ coords t.eval x = 0 := by
    have hx' (p : Lab I) : x ≠ point p := by
      rw [← cross_self t.isH]
      exact (hp x).mp hx p p
    simp [tile,attenuate_else s x hx']
  rw [← hs,← ht]
  refine ⟨le_add_of_nonneg_left (sum_nonneg hn),?_⟩
  constructor
  · intro he x hx
    have hzero : (∑ x ∈ (univ \ G), tile s t x) = 0 := by linarith only [he]
    exact (hz x ((hp x).mpr hx)).mp ((sum_eq_zero_iff_of_nonneg hn).mp hzero _ ((hp x).mpr hx))
  · intro ho
    rw [sum_eq_zero (s := (univ \ G)) (fun x hx => (hz x hx).mpr (ho x ((hp x).mp hx))),zero_add]

theorem score_eq_iff_grid (t : Term I ℝ) (h : ∀ x, 0 ≤ coords t.eval x)
    (s : Lab I → ℝ) (hs : ∀ p, 0 ≤ s p ∧ s p ≤ 1) :
    score s t.eval ^ 2 = cost s t.eval ↔ Grid s t := by
  let a (p q : Lab I) := 2 * (mass s t p * mass s t q)
  let b (p q : Lab I) := tile s t (cross t.isH p q)
  let c (p q : Lab I) := b p q + b q p
  have ha : ∑ p, ∑ q, a p q = 2 * score s t.eval ^ 2 := by
    rw [pow_two,score,sum_mul_sum]
    simp only [Finset.mul_sum,a,mass]
  have hc : ∑ p, ∑ q, c p q = 2 * ∑ p, ∑ q, b p q := by
    simp only [c,sum_add_distrib]
    rw [sum_comm (f := fun p q => b q p),two_mul]
  have hab (p : Lab I) (q : Lab I) : a p q ≤ c p q := cross_pair t h s hs p q
  have hrow (p : Lab I) (_ : p ∈ univ) : (∑ q, a p q) ≤ ∑ q, c p q :=
    sum_le_sum fun q _ => hab p q
  have hsum := sum_le_sum hrow
  have hg := grid_sum s t
  change (∑ p, ∑ q, b p q) ≤ _ ∧ ((∑ p, ∑ q, b p q) = _ ↔ _) at hg
  constructor
  · intro he
    have heq : ∑ p, ∑ q, a p q = ∑ p, ∑ q, c p q := by linarith only [hg.1,ha,hc,hsum,he]
    refine ⟨hg.2.mp (by linarith only [ha,hc,he,heq]),?_⟩
    intro p q
    have hr := (sum_eq_sum_iff_of_le hrow).mp heq p (mem_univ _)
    exact pair_rigid t h s hs p q ((sum_eq_sum_iff_of_le
      (fun j _ => hab p j)).mp hr q (mem_univ _))
  · intro H
    rw [← hg.2.mpr H.outside, pow_two, score, sum_mul_sum]
    simp only [b,H.square,mass]

end
end ATG
