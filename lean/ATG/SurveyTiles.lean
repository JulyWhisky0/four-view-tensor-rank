import ATG.SurveyWinners

/-!
# Three intact (a,c) tiles in the survey

Every label (a,0,c,j) with j = 0,1,2 survives. Test only the 72
rejected local triples that were already certified from the coordinates.
-/
namespace ATG.Survey
open Finset

theorem tiles_clear :
    (∀ x ∈ missA, x.1 ≠ 0 ∨ 3 ≤ x.2.2.val) ∧
    (∀ x ∈ missB, 3 ≤ x.2.2.val) ∧
    (∀ x ∈ missC, x.2.1 ≠ 0 ∨ 3 ≤ x.2.2.val) ∧
    (∀ x ∈ missD, x.2.2 ≠ 0) := by
  have h : (missA.all (fun x => decide (x.1 ≠ 0 ∨ 3 ≤ x.2.2.val)) = true) ∧
      (missB.all (fun x => decide (3 ≤ x.2.2.val)) = true) ∧
      (missC.all (fun x => decide (x.2.1 ≠ 0 ∨ 3 ≤ x.2.2.val)) = true) ∧
      (missD.all (fun x => decide (x.2.2 ≠ 0)) = true) := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

theorem tile_live (a c j : Fin 34) (hj : j.val < 3) :
    labelWeight (K := ℝ) mask.weight (a,0,c,j) = 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := tiles_clear
  have h₁ : (0,c,j) ∉ missA := fun h => hj.not_ge ((ha _ h).resolve_left (not_not.mpr rfl))
  have h₂ : (a,c,j) ∉ missB := fun h => hj.not_ge (hb _ h)
  have h₃ : (a,0,j) ∉ missC := fun h => hj.not_ge ((hc _ h).resolve_left (not_not.mpr rfl))
  have h₄ : (a,c,0) ∉ missD := fun h => hd _ h rfl
  rw [mask,checkA,checkB,checkC,checkD]
  change labelWeight (I := Fin 34) (K := ℝ)
    (fromLists missA missB missC missD).weight (a,0,c,j) = 1
  simp [labelWeight,Mask.weight,Mask.valid,fromLists,h₁,h₂,h₃,h₄]

def tag (m : Fin 2) : Fin 34 := ⟨m.val,by omega⟩

theorem tag_inj : Function.Injective tag := by
  intro m n h
  exact Fin.ext (congrArg (Fin.val (n := 34)) h)

end ATG.Survey
