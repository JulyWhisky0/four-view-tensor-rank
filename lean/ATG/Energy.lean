import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# A diagonal approximation bound over the reals or complexes

On the kernel of M, the error acts as the target. Bessel's inequality
applied to the conjugated rows counts this energy without an SVD.
-/
namespace ATG
open Matrix Finset
open scoped ComplexConjugate
variable {K U : Type} [RCLike K] [Fintype U] [DecidableEq U]

theorem kernel_energy (M : Matrix U U K) (d : U → K) (hd : ∀ i, ‖d i‖ = 1) :
    (Fintype.card U : ℝ) ≤ (M.rank : ℝ) +
      ∑ i, ∑ j, ‖(Matrix.diagonal d - M) i j‖ ^ 2 := by
  let S := LinearMap.ker (Matrix.toEuclideanLin M)
  let b := stdOrthonormalBasis K S
  let v : Fin (Module.finrank K S) → EuclideanSpace K U := S.subtypeₗᵢ ∘ b
  have hv : Orthonormal K v := b.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  let E := Matrix.diagonal d - M
  have hE (k : Fin (Module.finrank K S)) (i : U) :
      (E *ᵥ (v k).ofLp) i = d i * (v k).ofLp i := by
    have hk : Matrix.toEuclideanLin M (v k) = 0 := (b k).property
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply] at hk
    have h0 : M *ᵥ (v k).ofLp = 0 := congrArg WithLp.ofLp hk
    rw [show E = Matrix.diagonal d - M from rfl, Matrix.sub_mulVec,
      h0, sub_zero, Matrix.mulVec_diagonal]
  have hrow (i : U) :
      ∑ k, ‖(v k).ofLp i‖ ^ 2 ≤ ∑ j, ‖E i j‖ ^ 2 := by
    let z : EuclideanSpace K U := WithLp.toLp 2 (fun j => conj (E i j))
    have hp (k : Fin (Module.finrank K S)) :
        ‖inner K (v k) z‖ = ‖(v k).ofLp i‖ := by
      have h : inner K z (v k) = (E *ᵥ (v k).ofLp) i := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, z,
          starRingEnd_apply, star_star, Matrix.mulVec, dotProduct, mul_comm]
      rw [norm_inner_symm, h, hE k i, norm_mul, hd, one_mul]
    have hh := hv.sum_inner_products_le (s := Finset.univ) z
    simpa only [hp, EuclideanSpace.norm_sq_eq, z, WithLp.ofLp_toLp, RCLike.norm_conj] using hh
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  rw [Finset.sum_comm] at htotal
  have hker : (Module.finrank K S : ℝ) ≤ ∑ i, ∑ j, ‖E i j‖ ^ 2 := by
    simpa only [← EuclideanSpace.norm_sq_eq, hv.norm_eq_one, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using htotal
  have hdim : M.rank + Module.finrank K S = Fintype.card U := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin M)
    rw [finrank_euclideanSpace] at h
    unfold S
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal] at h ⊢
    rw [M.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun U K).toBasis
      (EuclideanSpace.basisFun U K).toBasis]
    exact h
  rw [← hdim, Nat.cast_add]
  exact add_le_add_right hker _
end ATG
