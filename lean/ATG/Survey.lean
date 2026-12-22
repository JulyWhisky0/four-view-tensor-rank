import ATG.Examples
import ATG.MaskedOpt
import ATG.Cameras
import ATG.Tally

/-!
# Consequences for the 408 concrete image observations

There is no numerical premise about the retained support size in
this module. The sole data input consists of the integer coordinates
declared in ATG.Coordinates. Fin 34 is definitionally ZMod 34 here.
-/
namespace ATG.Survey

def mask : Mask (ZMod 34) :=
  fromLists (failed obsA0 obsA1 obsA2) (failed obsB0 obsB1 obsB2)
    (failed obsC0 obsC1 obsC2) (failed obsD0 obsD1 obsD2)

theorem count (K : Type) [Field K] [DecidableEq K] :
    countLabels (K := K) mask.weight = 1333922 := by
  unfold mask
  rw [checkA,checkB,checkC,checkD]
  exact list_count K

theorem two_errors {K L : Type} [Field K] [DecidableEq K] [Fintype L]
    (r : Fin 2 → RingData (ZMod 34) L K) :
    1255314 ≤ (mask.mistakes r).card :=
  errors34 mask r (count K)

theorem two_energy {K L : Type} [RCLike K] [DecidableEq K] [Fintype L]
    (r : Fin 2 → RingData (ZMod 34) L K) :
    (1255314 : ℝ) ≤ mask.errorEnergy (network r) := by
  have h := ring_frobenius mask r
  rw [count, Fintype.card_fin, ZMod.card] at h
  norm_num at h
  linarith

theorem two_border_errors {K : Type} [Field K] [DecidableEq K]
    {Y : Tensor (ZMod 34) K} (h : BorderBudget 2312 Y) :
    1255314 ≤ (mask.badQueries Y).card := by
  have hh := (deficit_total (K := K) mask.weight 2312).trans (Nat.add_le_add_left
    (border_hamming mask h) _)
  rw [count, ZMod.card] at hh
  omega

theorem two_border_energy {K : Type} [RCLike K] [DecidableEq K]
    {Y : Tensor (ZMod 34) K} (h : BorderBudget 2312 Y) :
    (1255314 : ℝ) ≤ mask.errorEnergy Y := by
  have hh := deficit_total (K := K) mask.weight 2312
  rw [count, ZMod.card] at hh
  have h' : 1255314 ≤ deficit (K := K) mask.weight 2312 := by omega
  exact le_trans (by exact_mod_cast h') (border_frobenius mask h)

theorem nonneg_lower {L : Type} [Fintype L] (r : Fin 2 → RingData (ZMod 34) L ℝ)
    (hr : ∀ i, (r i).Nonneg) :
    1331610 ≤ (mask.mistakes r).card ∧ (1331610 : ℝ) ≤ mask.errorEnergy (network r) := by
  have h := mask.lower r hr
  rw [count, Fintype.card_fin, ZMod.card] at h
  norm_num at h
  exact h

theorem nonneg_attain :
    ∃ r : Fin 2 → RingData (ZMod 34) (ZMod 34 × ZMod 34) ℝ,
      (∀ i, (r i).Nonneg ∧ (r i).horizontal = true) ∧
      (mask.mistakes r).card = 1331610 ∧ mask.errorEnergy (network r) = 1331610 := by
  have h := mask.attain (Fin 2)
  rw [count, Fintype.card_fin, ZMod.card] at h
  norm_num only at h
  exact h

theorem nonneg_exact (M : Type) [Fintype M] :
    (∃ r : M → RingData (ZMod 34) (ZMod 34 × ZMod 34) ℝ, (∀ i, (r i).Nonneg) ∧
      target mask.weight = network r) ↔ 1154 ≤ Fintype.card M :=
  masked_nonnegative34 mask (count ℝ)

end ATG.Survey
