import ATG.Sharpness

/-!
# Exact stability constant and uniqueness criterion

The constant is characterized by a universal inequality over all finite
strong-edge alphabets. The counterexample already uses standard edges.
The index pair exists automatically for 0 < R < number of positive labels.
-/
namespace ATG
open Finset
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M]
  {w : I → I → I → I → ℝ} {S : Finset (Lab I)} {a b : ℝ} {p q : Lab I}

omit [DecidableEq I] in
theorem exists_cutoff (w : I → I → I → I → ℝ) (hw : ∀ u, 0 ≤ labelWeight w u)
    (R : ℕ) (hR : 0 < R) (hN : R < countLabels w) :
    ∃ S a b p q, Cutoff w R S a b ∧ p ∈ S ∧ q ∉ S ∧
      labelWeight w p = a ∧ labelWeight w q = b ∧ 0 < b := by
  classical
  obtain ⟨S,τ,hs⟩ := exists_top w hw R
  have hc := hs.size.trans (min_eq_left hN.le)
  have hne : S.Nonempty := Finset.card_pos.mp (hc ▸ hR)
  have hout : (liveSet w \ S).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_sdiff_of_subset hs.supported,hc]
    exact Nat.sub_pos_of_lt hN
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image (labelWeight w) hne
  obtain ⟨q,hq,hmax⟩ := (liveSet w \ S).exists_max_image (labelWeight w) hout
  obtain ⟨hq',hq''⟩ := mem_sdiff.mp hq
  have ha := lt_of_le_of_ne (hw p) (Ne.symm (mem_filter.mp (hs.supported hp)).2)
  have hb := lt_of_le_of_ne (hw q) (Ne.symm (mem_filter.mp hq').2)
  refine ⟨S,_,_,p,q,⟨hw,ha,hb.le,(hs.outside q hq'').trans (hs.inside _ hp),hc,hmin,?_⟩,
    hp,hq'',rfl,rfl,hb⟩
  intro u hu
  by_cases h : labelWeight w u = 0
  · rw [h]
    exact hb.le
  exact hmax u (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hu⟩)

omit [DecidableEq I] in
theorem energy_nonneg (T : Tensor I ℝ) : 0 ≤ energy T := by
  rw [energy_queries]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem Cutoff.constant_iff (h : Cutoff w (Fintype.card M * Fintype.card I ^ 2) S a b)
    (hp : p ∈ S) (hq : q ∉ S) (ha : labelWeight w p = a) (hb : labelWeight w q = b)
    (c : ℝ) :
    (∀ (L : Type) [Fintype L] (r : M → RingData I L ℝ), (∀ i, (r i).Nonneg) →
      c * energy (target (trim w S) - network r) ≤ energy (target w - network r) - tailLoss w S)
      ↔ c ≤ 1 - b / a := by
  have hc : c ≤ 1 - b / a ↔ c * a ≤ a - b := by
    have hdiv : 1 - b / a = (a - b) / a := by rw [sub_div,div_self h.positive.ne']
    rw [hdiv,le_div_iff₀ h.positive]
  rw [hc]
  constructor
  · intro hh
    obtain ⟨r,hr,hd,he⟩ := h.sharp hp hq ha hb
    have hi := hh _ r fun i => (hr i).1
    rw [hd,he] at hi
    apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ) < 2 by norm_num) h.positive)
    convert hi using 1
    ring
  · intro hh L _ r hr
    apply le_of_mul_le_mul_left _ h.positive
    calc
      _ = (c * a) * energy (target (trim w S) - network r) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hh (energy_nonneg _)).trans (h.stability r hr)

theorem Cutoff.unique_iff (h : Cutoff w (Fintype.card M * Fintype.card I ^ 2) S a b)
    (hp : p ∈ S) (hq : q ∉ S) (ha : labelWeight w p = a) (hb : labelWeight w q = b) :
    (∀ (L : Type) [Fintype L] (r : M → RingData I L ℝ), (∀ i, (r i).Nonneg) →
      energy (target w - network r) = tailLoss w S → network r = target (trim w S))
      ↔ b < a := by
  constructor
  · intro hu
    by_contra! hba
    have heq := le_antisymm h.ordered hba
    obtain ⟨r,hr,hd,he⟩ := h.sharp hp hq ha hb
    rw [heq,sub_self,mul_zero] at he
    have hf := hu _ r (fun i => (hr i).1) (sub_eq_zero.mp he)
    rw [hf,sub_self] at hd
    have hz : energy (0 : Tensor I ℝ) = 0 := by simp [energy_queries,coords]
    rw [hz] at hd
    exact (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos h.positive 2)).ne hd
  · intro gap L _ r hr he
    exact h.unique gap r hr he.le

end ATG
