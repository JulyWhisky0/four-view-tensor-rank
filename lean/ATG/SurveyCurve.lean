import ATG.PanelCurve
import ATG.SurveyTiles

namespace ATG.Survey
open Finset Blend

/-- Fin 34 is the distinguished concrete labelling of ZMod 34. -/
abbrev areaMask : Mask (Fin 34) := mask

theorem retained : countLabels (K := ℝ) areaMask.weight = 1333922 := count ℝ

theorem panel_live : panel 0 tag ⊆ liveSet (K := ℝ) areaMask.weight := by
  intro p hp
  obtain ⟨⟨m,i,j⟩,_,rfl⟩ := Finset.mem_image.mp hp
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have hh : (tag m).val < 3 := by unfold tag; simp only;omega
  exact ne_of_eq_of_ne (tile_live j i _ hh) one_ne_zero

def alternate : Lab (Fin 34) := (0,0,0,2)

theorem extra_live : alternate ∈ liveSet (K := ℝ) areaMask.weight := by
  apply mem_filter.mpr
  exact ⟨mem_univ _,ne_of_eq_of_ne (tile_live 0 0 2 (by decide)) one_ne_zero⟩

theorem extra_out : alternate ∉ panel 0 tag := by
  intro h
  obtain ⟨⟨m,i,j⟩,_,he⟩ := Finset.mem_image.mp h
  have hlast : tag m = 2 := congrArg (fun p : Lab (Fin 34) => p.2.2.2) he
  have hh : m.val = 2 := congrArg (Fin.val (n := 34)) hlast
  omega

/-- The two losses select different outputs, even in the original model.
There is one such effective output for every real x strictly between 0 and 1. -/
theorem two_curve (L : Type) [Fintype L] (hL : 35 ≤ Fintype.card L)
    (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    ∃ r : Fin 2 → RingData (Fin 34) L ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = true) ∧
      reading (areaMask.apply (network r)) (0,0,0,0) = x ∧
      areaMask.errorEnergy (network r) = 1331610 ∧ (areaMask.mistakes r).card = 1331613 := by
  have h := panel_curve areaMask L (by rw [Fintype.card_fin];exact hL) 0 tag_inj
    (0,0,0) panel_live alternate extra_live extra_out x hx hx'
  rw [retained,Fintype.card_fin,Fintype.card_fin] at h
  norm_num only at h
  exact h

theorem standard_curve (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    ∃ r : Fin 2 → RingData (ZMod 34) (ZMod 34 × ZMod 34) ℝ,
      (∀ i, (r i).Nonneg ∧ (r i).horizontal = true) ∧
      reading (mask.apply (network r)) (0,0,0,0) = x ∧
      mask.errorEnergy (network r) = 1331610 ∧ (mask.mistakes r).card = 1331613 :=
  two_curve (ZMod 34 × ZMod 34) (by rw [Fintype.card_prod,ZMod.card];decide) x hx hx'

end ATG.Survey
