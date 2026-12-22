import ATG.Closure
import ATG.Compression
import ATG.Partial

/-!
# Squared Frobenius error, including Zariski limits

The target can carry arbitrary phases on its support. For a local erasure,
the residual is zero on invalid inputs. All budgets and energies are
unnormalized. The subtraction inside deficit truncates at zero per shift.
-/
namespace ATG
open Finset Matrix
variable {K I : Type} [RCLike K] [Fintype I] [AddCommGroup I] [DecidableEq I]
  [DecidableEq K] {Y : Tensor I K} {R : ℕ}

omit [AddCommGroup I] [DecidableEq I] [DecidableEq K] in
theorem contract_sub (x z : Site I → K) (p : Site I → Site I) (T S : Tensor I K) :
    contract x z p (T - S) = contract x z p T - contract x z p S := by
  ext
  simp [contract, mul_sub, Finset.sum_sub_distrib]

theorem slice_bound (w : I → I → I → I → K)
    (hw : ∀ a b c j, w a b c j ≠ 0 → ‖w a b c j‖ = 1)
    (hy : Passes Y R) (t : I) :
    (((active w t).card - R : ℕ) : ℝ) ≤ sliceEnergy t (target w - Y) := by
  obtain ⟨σ,z,hσ,hz,h⟩ := compress t (target w - Y)
  rw [contract_sub, signed_contract] at h
  refine le_trans (partial_energy _ _ (active w t) ?_ (hy _ _ _)) h
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  simp only [signedFiber, norm_mul, hσ, hz, one_mul]
  exact hw _ _ _ _ hi'

theorem frobenius (w : I → I → I → I → K)
    (hw : ∀ a b c j, w a b c j ≠ 0 → ‖w a b c j‖ = 1)
    (hy : Passes Y R) :
    (deficit w R : ℝ) ≤ energy (target w - Y) := by
  rw [← sum_sliceEnergy]
  unfold deficit
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum fun t _ => slice_bound w hw hy t

noncomputable def Mask.errorEnergy (m : Mask I) (T : Tensor I K) : ℝ :=
  energy (m.apply (target (fun _ _ _ _ => (1 : K)) - T))

theorem Mask.frobenius (m : Mask I) (hy : Passes Y R) :
    (deficit (K := K) m.weight R : ℝ) ≤ m.errorEnergy Y := by
  have hw : ∀ a b c j, (m.weight a b c j : K) ≠ 0 → ‖(m.weight a b c j : K)‖ = 1 := by
    intro a b c j
    unfold Mask.weight
    split <;> simp
  have hf := ATG.frobenius _ hw (m.passes hy)
  rw [← m.apply_target] at hf
  have he (T : Tensor I K) : m.apply (T - Y) = m.apply T - m.apply Y := by
    funext A B C D
    cases h : m.valid A B C D <;> simp [Mask.apply, h]
  rwa [Mask.errorEnergy, he]

theorem border_frobenius (m : Mask I) (h : BorderBudget R Y) :
    (deficit (K := K) m.weight R : ℝ) ≤ m.errorEnergy Y :=
  m.frobenius (border_passes h)

theorem ring_frobenius {L M : Type} [Fintype L] [Fintype M]
    (m : Mask I) (r : M → RingData I L K) :
    (countLabels (K := K) m.weight : ℝ) ≤
      (Fintype.card M : ℝ) * (Fintype.card I : ℝ) ^ 3 + m.errorEnergy (network r) := by
  rw [network_expand]
  have hf := m.frobenius (output_passes (terms r))
  have hd := deficit_total (K := K) m.weight (Fintype.card (M × I × I))
  have hc := Nat.cast_le (α := ℝ) |>.mpr hd
  rw [Nat.cast_add, Nat.cast_mul, Fintype.card_prod, Fintype.card_prod,
      Nat.cast_mul, Nat.cast_mul] at hc
  rw [Fintype.card_prod, Fintype.card_prod] at hf
  refine hc.trans (add_le_add ?_ hf)
  exact le_of_eq (by ring)
end ATG
