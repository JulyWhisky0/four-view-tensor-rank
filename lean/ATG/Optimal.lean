import ATG.Trim

/-!
# Best nonnegative approximation in both losses

For arbitrary nonnegative label weights, one horizontal network
simultaneously minimizes the number of wrong queries and squared
Frobenius loss among nonnegative mixtures of both orientations.
The lower bound even permits arbitrary finite strong-edge alphabets.
-/
namespace ATG
open Finset
noncomputable section
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M]

structure Top (w : I → I → I → I → ℝ) (R : ℕ) (S : Finset (Lab I)) (τ : ℝ) : Prop where
  supported : S ⊆ liveSet w
  size : S.card = min R (countLabels w)
  nonneg : 0 ≤ τ
  full : countLabels w ≤ R → τ = 0
  inside : ∀ p ∈ S, τ ≤ labelWeight w p
  outside : ∀ p, p ∉ S → labelWeight w p ≤ τ

omit [DecidableEq I] in
theorem exists_top (w : I → I → I → I → ℝ) (hw : ∀ p, 0 ≤ labelWeight w p) (R : ℕ) :
    ∃ S τ, Top w R S τ := by
  obtain ⟨S,τ,hsub,hsize,hτ,hz,hin,hout⟩ := choose_largest _ hw (liveSet w) R
  refine ⟨S,τ,hsub,hsize,hτ,hz,hin,?_⟩
  intro p hp
  by_cases h : labelWeight w p = 0
  · rwa [h]
  exact hout p (mem_filter.mpr ⟨mem_univ _,h⟩) hp

variable {w : I → I → I → I → ℝ} {R : ℕ} {S : Finset (Lab I)} {τ : ℝ}

theorem Top.certificate (h : Top w R S τ) (hw : ∀ p, 0 ≤ labelWeight w p) :
    clipped w τ = (R : ℝ) * τ ^ 2 + tailLoss w S := by
  have hc : (S.card : ℝ) * τ ^ 2 = (R : ℝ) * τ ^ 2 := by
    rcases le_total R (countLabels w) with hR|hR
    · rw [h.size,min_eq_left hR]
    · simp [h.full hR]
  have hsum : ∑ p : Lab I, (if p ∈ S then τ ^ 2 else 0) = (R : ℝ) * τ ^ 2 := by
    simpa using hc
  rw [← hsum, tailLoss, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ S
  · rw [ite_eq_left hp, ite_eq_left hp, add_zero, min_eq_right]
    exact pow_le_pow_left₀ h.nonneg (h.inside _ hp) _
  · rw [ite_eq_right hp, ite_eq_right hp, zero_add, min_eq_left]
    exact pow_le_pow_left₀ (hw p) (h.outside _ hp) _

theorem Top.best {L : Type} [Fintype L] (h : Top w (Fintype.card M * Fintype.card I ^ 2) S τ)
    (hw : ∀ p, 0 ≤ labelWeight w p) (r : M → RingData I L ℝ) (hr : ∀ i, (r i).Nonneg) :
    countLabels w - Fintype.card M * Fintype.card I ^ 2 ≤
      (errors (target w) (network r)).card ∧
    tailLoss w S ≤ energy (target w - network r) := by
  refine ⟨Nat.sub_le_iff_le_add'.mpr (count_nonneg w r hr),?_⟩
  have hb := threshold_ring w r hr h.nonneg
  rw [h.certificate hw] at hb
  exact le_of_add_le_add_left hb

theorem Top.attain (h : Top w (Fintype.card M * Fintype.card I ^ 2) S τ)
    (hw : ∀ p, 0 ≤ labelWeight w p) :
    ∃ r : M → RingData I (I × I) ℝ,
      (∀ i, (r i).Nonneg ∧ (r i).horizontal = true) ∧
      target (trim w S) = network r ∧
      (errors (target w) (network r)).card =
        countLabels w - Fintype.card M * Fintype.card I ^ 2 ∧
      energy (target w - network r) = tailLoss w S := by
  have hw' (p : Lab I) : 0 ≤ labelWeight (trim w S) p := by
    rw [trim_value]
    split
    · exact hw p
    · exact le_rfl
  have hc : countLabels (trim w S) ≤ Fintype.card M * Fintype.card I ^ 2 := by
    rw [trim_count _ h.supported, h.size]
    exact min_le_left _ _
  obtain ⟨f,hf⟩ := packing (M := M) _ hc
  refine ⟨fun i => route (trim w S) (f i), fun i => ⟨route_nonneg _ _ hw',rfl⟩,hf,?_⟩
  rw [← hf, trim_errors _ h.supported, trim_energy, h.size]
  exact ⟨by omega,rfl⟩

/-- Joint exact optimum with a checkable threshold certificate. -/
theorem optimal_nonnegative (M : Type) [Fintype M] (w : I → I → I → I → ℝ)
    (hw : ∀ p, 0 ≤ labelWeight w p) :
    ∃ S τ, Top w (Fintype.card M * Fintype.card I ^ 2) S τ ∧
      clipped w τ = ((Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) * τ ^ 2 + tailLoss w S ∧
      ∃ r : M → RingData I (I × I) ℝ,
        (∀ i, (r i).Nonneg ∧ (r i).horizontal = true) ∧ target (trim w S) = network r ∧
        (errors (target w) (network r)).card =
          countLabels w - Fintype.card M * Fintype.card I ^ 2 ∧
        energy (target w - network r) = tailLoss w S ∧
        ∀ (L : Type) [Fintype L] (r' : M → RingData I L ℝ), (∀ i, (r' i).Nonneg) →
          (errors (target w) (network r)).card ≤ (errors (target w) (network r')).card ∧
          energy (target w - network r) ≤ energy (target w - network r') := by
  obtain ⟨S,τ,h⟩ := exists_top w hw (Fintype.card M * Fintype.card I ^ 2)
  obtain ⟨r,hn,he,hc,hf⟩ := h.attain hw
  refine ⟨S,τ,h,h.certificate hw,r,hn,he,hc,hf,?_⟩
  intro L _ r' hr'
  rw [hc,hf]
  exact h.best hw r' hr'
end
end ATG
