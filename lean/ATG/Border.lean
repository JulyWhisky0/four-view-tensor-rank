import ATG.Ring
import Mathlib.Algebra.MvPolynomial.Eval

/-!
An explicit determinant polynomial witnesses nonmembership in the
Zariski closure for costs strictly below the elementary threshold.
It does not settle equality at the threshold.
-/
namespace ATG
open Matrix MvPolynomial

variable {I K : Type} [Field K]

def coords (Y : Tensor I K) (p : Query I) : K := Y p.1 p.2.1 p.2.2.1 p.2.2.2

/-- Pointwise formulation of membership in the common zero set
of all polynomials vanishing on a family of tensors. -/
def InZeroClosure (P : Tensor I K → Prop) (Y : Tensor I K) : Prop :=
  ∀ f : MvPolynomial (Query I) K, (∀ Z, P Z → eval (coords Z) f = 0) →
    eval (coords Y) f = 0

variable [Fintype I] [AddCommGroup I] [DecidableEq I]

noncomputable def witness (I K : Type) [Fintype I] [AddCommGroup I] [DecidableEq I] [Field K] :
    MvPolynomial (Query I) K :=
  Matrix.det (Matrix.of (fun (B D : Site I) =>
    ∑ A : Site I, ∑ C' : Site I, C (select (K := K) (0 : I) A) *
      X (A,B,C',shift 0 D)))

theorem witness_eval (Y : Tensor I K) :
    eval (coords Y) (witness I K) =
    (contract (select (0 : I)) (fun _ => 1) (shift 0) Y).det := by
  unfold witness
  rw [RingHom.map_det]
  congr 1
  ext B D
  simp [contract, coords, RingHom.mapMatrix_apply, Matrix.map_apply]

theorem witness_target :
    eval (coords (target (fun _ _ _ _ => (1 : K)))) (witness I K) = 1 := by
  rw [witness_eval, target_contract]
  have hd : Matrix.diagonal (fiber (fun _ _ _ _ => (1 : K)) (0 : I)) =
      (1 : Matrix (Site I) (Site I) K) := by
    ext; simp [Matrix.diagonal_apply, Matrix.one_apply, fiber]
  rw [hd, Matrix.det_one]

theorem witness_vanish {J : Type} [Fintype J] (u : J → Term I K)
    (bound : Fintype.card J < Fintype.card I ^ 3) :
    eval (coords (output u)) (witness I K) = 0 := by
  rw [witness_eval]
  by_contra h
  have hr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have hh := contract_rank u (select (0 : I)) (fun _ => 1) (shift 0)
  apply bound.not_ge
  change Fintype.card I ^ 3 ≤ Fintype.card J
  have hcard : Fintype.card I ^ 3 = Fintype.card (Site I) := by
    simp [Site, Fintype.card_prod, pow_succ, mul_assoc]
  rw [hcard, ← hr]
  exact hh

theorem border_ring {L M : Type} [Fintype M] [Fintype L]
    (h : InZeroClosure (fun Y => ∃ r : M → RingData I L K, network r = Y)
      (target (fun _ _ _ _ => (1 : K)))) :
    Fintype.card I ≤ Fintype.card M := by
  by_contra! hc
  have hb : Fintype.card (M × I × I) < Fintype.card I ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod]
    have hp : 0 < Fintype.card I := Nat.zero_lt_of_lt hc
    convert Nat.mul_lt_mul_of_pos_right hc (Nat.mul_pos hp hp) using 1
    ring
  have ht := h (witness I K) (by
    rintro _ ⟨r,rfl⟩
    rw [network_expand]
    exact witness_vanish (terms r) hb)
  rw [witness_target] at ht
  exact one_ne_zero ht
end ATG
