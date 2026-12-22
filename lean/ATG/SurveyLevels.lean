import ATG.SurveyCapacity
import ATG.Extremes

/-!
# Concrete endpoints for the observed mask

These sharp maxima and minima quantify over finite strong alphabets
without the standard size restriction. The realization uses Lab (Fin 34).
The small-gap theorems in SurveyCapacity fix the alphabet size instead.
-/
namespace ATG.Survey

theorem levels (k e : ℕ) :
    e ∈ areaMask.levelsAt (Fin 2) k ↔
      k ≤ 1333922 ∧ ∃ t : Blend.Slots (Fin 2) (Fin 34) → ℕ,
      k = 2312 + (∑ i, t i) ∧ e + 2312 = 1333922 + (∑ i, penalty (t i)) := by
  have h := areaMask.level_iff (Fin 2)
    (by rw [retained,Fintype.card_fin,Fintype.card_fin];decide) k e
  change e ∈ areaMask.levelsAt (Fin 2) k ↔ _ at h
  rw [retained,Fintype.card_fin,Fintype.card_fin] at h
  exact h

theorem all_hits :
    IsLeast (areaMask.levelsAt (Fin 2) 1333922) 769614242 ∧
    IsGreatest (areaMask.levelsAt (Fin 2) 1333922) 1773187855321 := by
  have h := areaMask.level_extremes (Fin 2) 1333922
    (by rw [Fintype.card_fin,Fintype.card_fin];decide) (by rw [retained])
  dsimp only at h
  rw [retained,Fintype.card_fin,Fintype.card_fin] at h
  have hl : 1333922 - 2*34^2 + balanced (2*34^2) (1333922-2*34^2) = 769614242 := by decide
  have hu : 1333922 - 2*34^2 + penalty (1333922-2*34^2) = 1773187855321 := by decide
  rwa [hl,hu] at h

theorem worst :
    IsGreatest (areaMask.energyLevels (Fin 2)) 1773187855321 := by
  have h := areaMask.worst (Fin 2)
    (by rw [retained,Fintype.card_fin,Fintype.card_fin];decide)
  rw [retained,Fintype.card_fin,Fintype.card_fin] at h
  exact h

end ATG.Survey
