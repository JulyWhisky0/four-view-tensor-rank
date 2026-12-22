import ATG.SurveyLevels
import ATG.Prescribed
import ATG.DirectedLevels

/-!
# A single prescribed H+V package on the 408 observations

At the standard strong dimension d², this is the precise orientation
pattern of H_d ⊕ V_d. We separately identify the minimum strong
dimension for the common optimum and for the first separation.
-/
namespace ATG.Survey
open Blend

def hv (i : Fin 2) : Bool := decide (i = 0)

theorem hv_order : hv 0 = true ∧ hv 1 = false := by decide

theorem package_winners :
    (areaMask.fixedWinners hv).ncard = Nat.choose 1333922 2312 := by
  rw [areaMask.fixedWinners_eq]
  exact two_winner_count

theorem package_joint (L : Type) [Fintype L] :
    (∃ r : Fin 2 → RingData (Fin 34) L ℝ,
      (∀ i, (r i).Nonneg ∧ (r i).horizontal = hv i) ∧
      (areaMask.mistakes r).card = 1331610 ∧
      areaMask.errorEnergy (network r) = 1331610) ↔ 34 ≤ Fintype.card L := by
  constructor
  · rintro ⟨r,hr,_,hf⟩
    exact (capacity (fun i => (hr i).1) hf).1
  · intro hl
    obtain ⟨r,hr,hc,hf⟩ := panel_attain hv areaMask (L := L) (by rwa [Fintype.card_fin])
      0 tag_inj panel_live
    rw [retained,Fintype.card_fin,Fintype.card_fin] at hc hf
    norm_num only at hf
    exact ⟨r,hr,hc,hf⟩

theorem package_curve (L : Type) [Fintype L] (hl : 35 ≤ Fintype.card L)
    (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    ∃ r : Fin 2 → RingData (Fin 34) L ℝ,
      (∀ i, (r i).Nonneg ∧ (r i).horizontal = hv i) ∧
      reading (areaMask.apply (network r)) (0,0,0,0) = x ∧
      areaMask.errorEnergy (network r) = 1331610 ∧ (areaMask.mistakes r).card = 1331613 := by
  have h := panel_curve_in hv areaMask L (by rw [Fintype.card_fin];exact hl) 0 tag_inj
    (0,0,0) hv_order.1 panel_live alternate extra_live extra_out x hx hx'
  rw [retained,Fintype.card_fin,Fintype.card_fin] at h
  norm_num only at h
  exact h

theorem package_first_two (L : Type) [Fintype L] (e : ℕ) (he : e ≤ 1331613) :
    (∃ r : Fin 2 → RingData (Fin 34) L ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = hv i) ∧
      areaMask.errorEnergy (network r) = 1331610 ∧ (areaMask.mistakes r).card = e) ↔
      (34 ≤ Fintype.card L ∧ e = 1331610) ∨ (35 ≤ Fintype.card L ∧ e = 1331613) := by
  constructor
  · rintro ⟨r,hr,hf,hc⟩
    exact (first_two_levels L e he).mp ⟨r,fun i => (hr i).1,hf,hc⟩
  · rintro (⟨hl,rfl⟩|⟨hl,rfl⟩)
    · obtain ⟨r,hr,hc,hf⟩ := (package_joint L).mpr hl
      exact ⟨r,hr,hf,hc⟩
    · obtain ⟨r,hr,_,hf,hc⟩ := package_curve L hl (1/2) (by norm_num) (by norm_num)
      exact ⟨r,hr,hf,hc⟩

theorem standard_package (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    ∃ r : Fin 2 → RingData (ZMod 34) (ZMod 34 × ZMod 34) ℝ,
      (∀ i, (r i).Nonneg) ∧ (r 0).horizontal = true ∧ (r 1).horizontal = false ∧
      reading (mask.apply (network r)) (0,0,0,0) = x ∧
      mask.errorEnergy (network r) = 1331610 ∧ (mask.mistakes r).card = 1331613 := by
  obtain ⟨r,hr,hy,hf,hc⟩ := package_curve (ZMod 34 × ZMod 34)
    (by rw [Fintype.card_prod,ZMod.card];decide) x hx hx'
  exact ⟨r,fun i => (hr i).1,(hr 0).2.trans hv_order.1,(hr 1).2.trans hv_order.2,hy,hf,hc⟩

theorem large_package_all_hits :
    IsLeast (areaMask.directedAt hv 1333922) 769614242 ∧
    IsGreatest (areaMask.directedAt hv 1333922) 1773187855321 := by
  rw [areaMask.directedAt_eq hv (by rw [retained,Fintype.card_fin,Fintype.card_fin];decide)]
  exact all_hits

end ATG.Survey
