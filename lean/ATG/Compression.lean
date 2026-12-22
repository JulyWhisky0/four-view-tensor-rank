import ATG.Signs
import ATG.Hamming

/-!
# Compressing the residual tensor by two successive sign choices

The first sign depends only on A, the second only on C. The second is
chosen for the residual already contracted at A. No independent choice
for each (A,C) is permitted by the rank test.
-/
namespace ATG
open Finset Matrix
variable {K I : Type} [RCLike K] [Fintype I] [AddCommGroup I] [DecidableEq I]

noncomputable def energy (E : Tensor I K) : ℝ :=
  ∑ A, ∑ C, ∑ B, ∑ D, ‖E A B C D‖ ^ 2

noncomputable def sliceEnergy (t : I) (E : Tensor I K) : ℝ :=
  ∑ A, ∑ C, ∑ B, ∑ D, ‖(select t A : K) * E A B C D‖ ^ 2

theorem sum_sliceEnergy (E : Tensor I K) :
    ∑ t : I, sliceEnergy t E = energy E := by
  unfold sliceEnergy energy
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [Fintype.sum_eq_single (A.1 - A.2.2)]
  · simp [select]
  · intro t ht
    have hn : A.1 ≠ A.2.2 + t := by
      intro h
      apply ht
      rw [h, add_comm, add_sub_cancel_right]
    simp [select, hn]

def shiftEquiv (t : I) : Site I ≃ Site I where
  toFun := shift t
  invFun := shift (-t)
  left_inv := by rintro ⟨a,c,b⟩; simp [shift]
  right_inv := by rintro ⟨a,c,b⟩; simp [shift]

theorem compress (t : I) (E : Tensor I K) :
    ∃ σ z : Site I → K, (∀ A, ‖σ A‖ = 1) ∧ (∀ C, ‖z C‖ = 1) ∧
      ∑ B, ∑ D, ‖contract (fun A => σ A * select t A) z (shift t) E B D‖ ^ 2 ≤
        sliceEnergy t E := by
  let f (A : Site I) (p : Site I × Site I × Site I) :=
    (select t A : K) * E A p.2.1 p.1 p.2.2
  obtain ⟨σ,hσ,hf⟩ := sign_energy Finset.univ f
  let g (C : Site I) (p : Site I × Site I) := ∑ A, σ A * f A (C,p)
  obtain ⟨z,hz,hg⟩ := sign_energy Finset.univ g
  refine ⟨σ,z,hσ,hz,?_⟩
  have split₂ (u : Site I × Site I → ℝ) :
      ∑ i, u i = ∑ i, ∑ j, u (i,j) := Fintype.sum_prod_type _
  have split₃ (u : Site I × Site I × Site I → ℝ) :
      ∑ i, u i = ∑ i, ∑ j, u (i,j) := Fintype.sum_prod_type _
  simp only [split₃, split₂] at hf
  simp only [split₂] at hg
  refine le_trans ?_ (hg.trans hf)
  apply Finset.sum_le_sum
  intro B _
  let h (D : Site I) := ‖∑ C, z C * g C (B,D)‖ ^ 2
  change _ ≤ ∑ D, h D
  rw [← (shiftEquiv t).sum_comp h]
  apply Finset.sum_le_sum
  intro D _
  have he : contract (fun A => σ A * select t A) z (shift t) E B D =
      ∑ C, z C * g C (B,shift t D) := by
    simp only [contract, Matrix.of_apply, g, f, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact le_rfl

def signedFiber (w : I → I → I → I → K) (t : I) (σ z : Site I → K)
    (B : Site I) : K :=
  σ (B.2.2 + t,B.2.1,B.2.2) * z (B.1,B.2.2 + t,B.2.2) * fiber w t B

theorem signed_contract (w : I → I → I → I → K) (t : I) (σ z : Site I → K) :
    contract (fun A => σ A * select t A) z (shift t) (target w) =
      Matrix.diagonal (signedFiber w t σ z) := by
  ext ⟨a,c,j⟩ ⟨a',c',j'⟩
  simp [contract, target, shift, Finset.sum_ite_eq', Matrix.diagonal_apply,
    fiber, signedFiber, select, mul_ite]
  split_ifs <;> simp_all

end ATG
