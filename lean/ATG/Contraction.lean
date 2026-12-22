import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Convert
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Opposite-site contraction

Coordinates: A=(b,c,j), B=(a,c,j), C=(a,b,j), D=(a,c,b).
The last coordinate permutation at D is a change of basis only.
The label group is independent of the field of tensor entries.
-/
namespace ATG
open Matrix
open scoped BigOperators

abbrev Site (I : Type) := I × I × I
abbrev Tensor (I K : Type) := Site I → Site I → Site I → Site I → K

variable {I K : Type} [Field K]

/-- A term of type AB|CD or AD|BC. -/
inductive Term (I K : Type)
  | hor (u v : Site I → Site I → K)
  | ver (u v : Site I → Site I → K)

def Term.eval (T : Term I K) : Tensor I K :=
  match T with
  | .hor u v => fun A B C D => u A B * v C D
  | .ver u v => fun A B C D => u A D * v C B

section
variable [Fintype I]

/-- Contract A,C by weights x,z and relabel the D columns. -/
def contract (x z : Site I → K) (p : Site I → Site I)
    (T : Tensor I K) : Matrix (Site I) (Site I) K :=
  Matrix.of fun B D => ∑ A, ∑ C, (x A * z C) * T A B C (p D)

theorem term_outer (x z : Site I → K) (p : Site I → Site I)
    (t : Term I K) :
    ∃ u v : Site I → K, ∀ B D, contract x z p t.eval B D = u B * v D := by
  cases t with
  | hor u v =>
    refine ⟨fun B => ∑ A, x A * u A B, fun D => ∑ C, z C * v C (p D), ?_⟩
    intro B D
    simp only [contract, Matrix.of_apply, Term.eval, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by ring
  | ver u v =>
    refine ⟨fun B => ∑ C, z C * v C B, fun D => ∑ A, x A * u A (p D), ?_⟩
    intro B D
    rw [mul_comm]
    simp only [contract, Matrix.of_apply, Term.eval, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun C _ => by ring

/-- No rank-subadditivity oracle: explicitly factor through the summand index. -/
theorem contract_rank {J : Type} [Fintype J] (t : J → Term I K)
    (x z : Site I → K) (p : Site I → Site I) :
    (contract x z p (∑ i, (t i).eval)).rank ≤ Fintype.card J := by
  classical
  choose u v huv using fun i => term_outer x z p (t i)
  let L : Matrix (Site I) J K := Matrix.of fun B i => u i B
  let R : Matrix J (Site I) K := Matrix.of fun i D => v i D
  have h : contract x z p (∑ i, (t i).eval) = L * R := by
    ext B D
    rw [Matrix.mul_apply]
    simp only [L, R, Matrix.of_apply, ← huv, contract, Finset.sum_apply, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
end

section
variable [AddCommGroup I] [DecidableEq I]

def shift (t : I) (D : Site I) : Site I := (D.1, D.2.1, D.2.2 + t)
def select (t : I) (A : Site I) : K := if A.1 = A.2.2 + t then 1 else 0

/-- Consistency is carried by the labels. The mask can erase any subset of them. -/
def target (w : I → I → I → I → K) : Tensor I K :=
  fun A B C D =>
    if A = (D.2.2, B.2.1, B.2.2) then
      if C = (B.1, D.2.2, B.2.2) then
        if B.1 = D.1 ∧ B.2.1 = D.2.1 then w B.1 D.2.2 B.2.1 B.2.2 else 0
      else 0
    else 0

def fiber (w : I → I → I → I → K) (t : I) (B : Site I) : K :=
  w B.1 (B.2.2 + t) B.2.1 B.2.2

variable [Fintype I]

theorem target_contract (w : I → I → I → I → K) (t : I) :
    contract (select t) (fun _ => 1) (shift t) (target w) =
      Matrix.diagonal (fiber w t) := by
  ext ⟨a,c,j⟩ ⟨a',c',j'⟩
  simp [contract, target, shift, Finset.sum_ite_eq', Matrix.diagonal_apply,
    fiber, select, mul_ite]
  split_ifs <;> simp_all

theorem exact_cost {J : Type} [Fintype J] (u : J → Term I K)
    (h : target (fun _ _ _ _ => (1 : K)) = ∑ i, (u i).eval) :
    Fintype.card I ^ 3 ≤ Fintype.card J := by
  have r := contract_rank u (select (0 : I)) (fun _ => 1) (shift 0)
  rw [← h, target_contract] at r
  have hd : Matrix.diagonal (fiber (fun _ _ _ _ => (1 : K)) (0 : I)) =
      (1 : Matrix (Site I) (Site I) K) := by
    ext; simp [Matrix.diagonal_apply, Matrix.one_apply, fiber]
  rw [hd, Matrix.rank_one] at r
  simpa [Site, Fintype.card_prod, pow_succ, mul_assoc] using r
end
end ATG
