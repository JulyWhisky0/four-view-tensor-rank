import ATG.Extremes

/-!
# All attainable integer levels survive preassigning route directions
For this claim strong edges carry the complete label set, not just I × I.
-/
namespace ATG
open Blend
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M]

def Mask.directedAt (m : Mask I) (o : M → Bool) (k : ℕ) : Set ℕ :=
  {e | ∃ r : M → RingData I (Lab I) ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = o i) ∧
    m.errorEnergy (network r) =
      ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) ∧
    (hits m.weight (m.apply (network r))).card = k ∧ (m.mistakes r).card = e}

theorem Mask.directedAt_eq (m : Mask I) (o : M → Bool)
    (hn : Fintype.card M * Fintype.card I ^ 2 ≤ countLabels (K := ℝ) m.weight) (k : ℕ) :
    m.directedAt o k = m.levelsAt M k := by
  ext e
  constructor
  · rintro ⟨r,hr,hf,hk,he⟩
    exact ⟨Lab I,inferInstance,r,fun i => (hr i).1,hf,hk,he⟩
  · intro h
    obtain ⟨hk,t,ht,he⟩ := (m.level_iff M hn k e).mp h
    obtain ⟨r,hr,hf,hits',herr⟩ := m.realize_levels o t (ht ▸ hk)
    exact ⟨r,hr,hf,hits'.trans ht.symm,Nat.add_right_cancel (herr.trans he.symm)⟩

theorem Mask.directed_all (m : Mask I) (o : M → Bool)
    (hn : Fintype.card M * Fintype.card I ^ 2 ≤ countLabels (K := ℝ) m.weight) :
    {e | ∃ r : M → RingData I (Lab I) ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = o i) ∧
      m.errorEnergy (network r) =
        ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) ∧
      (m.mistakes r).card = e} = m.energyLevels M := by
  ext e
  constructor
  · rintro ⟨r,hr,hf,he⟩
    exact ⟨Lab I,inferInstance,r,fun i => (hr i).1,hf,he⟩
  · rintro ⟨L,hL,r,hr,hf,he⟩
    let k := (hits m.weight (m.apply (network r))).card
    have hk : e ∈ m.levelsAt M k := ⟨L,hL,r,hr,hf,rfl,he⟩
    rw [← m.directedAt_eq o hn] at hk
    obtain ⟨r',hr',hf',_,he'⟩ := hk
    exact ⟨r',hr',hf',he'⟩

end ATG
