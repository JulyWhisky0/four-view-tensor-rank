import ATG.Oriented

/-!
# A continuum of best squared-error outputs with exactly three more mistakes

Only d+1 strong states are used if m complete tiles survive and there
is one further live label. All observations refer to the valid domain.
-/
namespace ATG.Blend
open Finset
variable {I M : Type} [DecidableEq I] [Fintype I] [Fintype M]

theorem panel_curve_in (o : M → Bool) (m : Mask I) (L : Type) [Fintype L]
    (hL : Fintype.card I + 1 ≤ Fintype.card L)
    (b : I) {d : M → I} (hd : Function.Injective d) (z : Slots M I) (ho : o z.1 = true)
    (hs : panel b d ⊆ liveSet (K := ℝ) m.weight)
    (q : Lab I) (hqa : q ∈ liveSet (K := ℝ) m.weight) (hq : q ∉ panel b d)
    (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    ∃ r : M → RingData I L ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = o i) ∧
      reading (m.apply (network r)) (tile b d z) = x ∧
      m.errorEnergy (network r) =
        ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) ∧
      (m.mistakes r).card = countLabels (K := ℝ) m.weight -
        Fintype.card M * Fintype.card I ^ 2 + 3 := by
  classical
  let : Nonempty I := ⟨b⟩
  obtain ⟨e⟩ := exists_port hL
  let s := Real.sqrt x
  let t := Real.sqrt (1-x)
  have hsx : s ^ 2 = x := Real.sq_sqrt hx.le
  have htx : t ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hx'.le)
  have hc : s ^ 2 + t ^ 2 = 1 := by rw [hsx,htx]; ring
  have h₁ : 1 ≠ s ^ 2 := by rw [hsx];exact hx'.ne'
  have h₂ : 1 ≠ t ^ 2 := by rw [htx];linarith
  have h₃ : 0 ≠ s * t :=
    (mul_pos (Real.sqrt_pos.mpr hx) (Real.sqrt_pos.mpr (sub_pos.mpr hx'))).ne
  let r := directed o e b d z q s t
  have hp : tile b d z ∈ panel b d := mem_image_of_mem _ (mem_univ _)
  refine ⟨r,directed_nonneg _ _ _ _ _ ho _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  rw [(m.losses r).1,(m.losses r).2]
  unfold r
  rw [directed_eval _ _ _ hd, mix_fixed hs hp hqa, mix_read hp hq, hsx,
    mix_energy hs hp hq hqa hc,mix_errors hs hp hq hqa h₁ h₂ h₃,unit_trim _ hs,
    m.trim_loss,trim_errors _ hs,panel_card b hd]
  exact ⟨rfl,rfl,rfl⟩

theorem panel_curve (m : Mask I) (L : Type) [Fintype L]
    (hL : Fintype.card I + 1 ≤ Fintype.card L)
    (b : I) {d : M → I} (hd : Function.Injective d) (z : Slots M I)
    (hs : panel b d ⊆ liveSet (K := ℝ) m.weight)
    (q : Lab I) (hqa : q ∈ liveSet (K := ℝ) m.weight) (hq : q ∉ panel b d)
    (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
    ∃ r : M → RingData I L ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = true) ∧
      reading (m.apply (network r)) (tile b d z) = x ∧
      m.errorEnergy (network r) =
        ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) ∧
      (m.mistakes r).card = countLabels (K := ℝ) m.weight -
        Fintype.card M * Fintype.card I ^ 2 + 3 := by
  exact panel_curve_in (fun _ => true) m L hL b hd z rfl hs q hqa hq x hx hx'

end ATG.Blend
