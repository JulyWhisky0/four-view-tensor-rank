import ATG.SurveyCount
import Mathlib.Tactic.NormNum

/-!
# Exact area test

Coordinates in the table are (coordinate in pixels + 500) * 10^8,
so every intermediate comparison can be carried out on naturals.
The signed integer determinant is translation invariant. The cutoff
is strict: a triangle of exactly five square pixels is retained.
-/
namespace ATG.Survey

abbrev Obs := Fin 34 × ℕ × ℕ
abbrev Table := List Obs

def twiceScaled (p q r : Obs) : ℤ :=
  ((q.2.1 : ℤ) - p.2.1) * ((r.2.2 : ℤ) - p.2.2) -
    ((q.2.2 : ℤ) - p.2.2) * ((r.2.1 : ℤ) - p.2.1)

def small (p q r : Obs) : Bool :=
  let l := p.2.1 * q.2.2 + q.2.1 * r.2.2 + r.2.1 * p.2.2
  let h := p.2.2 * q.2.1 + q.2.2 * r.2.1 + r.2.2 * p.2.1
  decide (l < h + 100000000000000000) && decide (h < l + 100000000000000000)

theorem small_iff (p q r : Obs) :
    small p q r = true ↔ |twiceScaled p q r| < 2 * 5 * (10 ^ 8 : ℤ) ^ 2 := by
  have he : twiceScaled p q r =
      ((p.2.1 * q.2.2 + q.2.1 * r.2.2 + r.2.1 * p.2.2 : ℕ) : ℤ) -
      ((p.2.2 * q.2.1 + q.2.2 * r.2.1 + r.2.2 * p.2.1 : ℕ) : ℤ) := by
    unfold twiceScaled
    push_cast
    ring
  rw [he, abs_lt]
  simp only [small,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
  omega

theorem translate_det (x y a b c d u v : ℤ) :
    ((a+u)-(x+u))*((d+v)-(y+v))-((b+v)-(y+v))*((c+u)-(x+u)) =
      (a-x)*(d-y)-(b-y)*(c-x) := by ring

def failedAt (p : Obs) (ys zs : Table) : Failures 34 :=
  ys.flatMap fun q => (zs.filter (small p q)).map fun r => (p.1,q.1,r.1)

def failed (xs ys zs : Table) : Failures 34 :=
  xs.flatMap fun p => failedAt p ys zs

theorem failed_iff (xs ys zs : Table) (x : Site (Fin 34)) :
    x ∈ failed xs ys zs ↔ ∃ p ∈ xs, ∃ q ∈ ys, ∃ r ∈ zs,
      |twiceScaled p q r| < 2 * 5 * (10 ^ 8 : ℤ) ^ 2 ∧ (p.1,q.1,r.1) = x := by
  simp only [failed, failedAt, List.mem_flatMap, List.mem_map, List.mem_filter,
    small_iff, and_assoc]

end ATG.Survey
