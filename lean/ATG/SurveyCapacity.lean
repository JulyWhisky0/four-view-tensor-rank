import ATG.Capacity
import ATG.Plain
import ATG.SurveyCurve

/-!
# Two distinct, sharp thresholds for the actual four-camera instance
All quantified competitors may freely mix horizontal and vertical routes.
-/
namespace ATG.Survey
open Finset Blend
variable {L : Type} [Fintype L]

theorem capacity {r : Fin 2 → RingData (Fin 34) L ℝ} (hr : ∀ i, (r i).Nonneg)
    (hf : areaMask.errorEnergy (network r) = 1331610) :
    34 ≤ Fintype.card L ∧
      ((areaMask.mistakes r).card = 1331610 ∨
        (35 ≤ Fintype.card L ∧ 1331613 ≤ (areaMask.mistakes r).card)) := by
  have hn : Fintype.card (Fin 2) * Fintype.card (Fin 34) ^ 2 ≤
      countLabels (K := ℝ) areaMask.weight := by
    rw [retained,Fintype.card_fin,Fintype.card_fin]
    decide
  have hh := areaMask.capacity hr hn
  rw [retained,Fintype.card_fin,Fintype.card_fin] at hh
  norm_num only at hh
  have hx := hh hf
  exact hx

theorem joint_minimum_iff (L : Type) [Fintype L] :
    (∃ r : Fin 2 → RingData (Fin 34) L ℝ, (∀ i, (r i).Nonneg) ∧
      (areaMask.mistakes r).card = 1331610 ∧
      areaMask.errorEnergy (network r) = 1331610) ↔ 34 ≤ Fintype.card L := by
  constructor
  · rintro ⟨r,hr,_,hf⟩
    exact (capacity hr hf).1
  · intro hl
    obtain ⟨r,hr,hc,hf⟩ := panel_attain (fun _ : Fin 2 => true) areaMask (L := L) (by rwa [Fintype.card_fin])
      0 tag_inj panel_live
    rw [retained,Fintype.card_fin,Fintype.card_fin] at hc hf
    norm_num only at hf
    exact ⟨r,fun i => (hr i).1,hc,hf⟩

theorem energy_minimum_iff (L : Type) [Fintype L] :
    (∃ r : Fin 2 → RingData (Fin 34) L ℝ, (∀ i, (r i).Nonneg) ∧
      areaMask.errorEnergy (network r) = 1331610) ↔ 34 ≤ Fintype.card L := by
  constructor
  · rintro ⟨r,hr,hf⟩
    exact (capacity hr hf).1
  · intro hl
    obtain ⟨r,hr,_,hf⟩ := (joint_minimum_iff L).mpr hl
    exact ⟨r,hr,hf⟩

theorem separation_iff (L : Type) [Fintype L] :
    (∃ r : Fin 2 → RingData (Fin 34) L ℝ, (∀ i, (r i).Nonneg) ∧
      areaMask.errorEnergy (network r) = 1331610 ∧
      (areaMask.mistakes r).card ≠ 1331610) ↔ 35 ≤ Fintype.card L := by
  constructor
  · rintro ⟨r,hr,hf,he⟩
    exact ((capacity hr hf).2.resolve_left he).1
  · intro hl
    obtain ⟨r,hr,_,hf,he⟩ := two_curve L hl (1/2) (by norm_num) (by norm_num)
    exact ⟨r,fun i => (hr i).1,hf,by omega⟩

/-- Exactly the first two Hamming levels among energy minimizers. -/
theorem first_two_levels (L : Type) [Fintype L] (e : ℕ) (he : e ≤ 1331613) :
    (∃ r : Fin 2 → RingData (Fin 34) L ℝ, (∀ i, (r i).Nonneg) ∧
      areaMask.errorEnergy (network r) = 1331610 ∧ (areaMask.mistakes r).card = e) ↔
      (34 ≤ Fintype.card L ∧ e = 1331610) ∨ (35 ≤ Fintype.card L ∧ e = 1331613) := by
  constructor
  · rintro ⟨r,hr,hf,rfl⟩
    have hh := capacity hr hf
    omega
  · rintro (⟨hl,rfl⟩|⟨hl,rfl⟩)
    · obtain ⟨r,hr,hc,hf⟩ := (joint_minimum_iff L).mpr hl
      exact ⟨r,hr,hf,hc⟩
    · obtain ⟨r,hr,_,hf,hc⟩ := two_curve L hl (1/2) (by norm_num) (by norm_num)
      exact ⟨r,fun i => (hr i).1,hf,hc⟩

end ATG.Survey
