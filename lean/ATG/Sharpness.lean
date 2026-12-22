import ATG.Stability

/-!
# Attainment of the stability constant

Remove a least-weight retained label p and give its entire weight a
to a greatest-weight discarded label q. Routing still uses exactly
the old budget. The excess and the displacement can both be computed
on two coordinates. At a positive tie this yields another minimizer.
-/
namespace ATG
open Finset
noncomputable section
variable {I M : Type} [Fintype I] [DecidableEq I]

def relocate (w : I → I → I → I → ℝ) (S : Finset (Lab I)) (p q : Lab I) (a : ℝ) :
    I → I → I → I → ℝ :=
  fun i j k l => if (i,j,k,l) = q then a else trim w (S.erase p) i j k l

omit [Fintype I] in
theorem relocate_value (w : I → I → I → I → ℝ) (S : Finset (Lab I)) (p q : Lab I) (a : ℝ)
    (u : Lab I) : labelWeight (relocate w S p q a) u =
    if u = q then a else if u ∈ S.erase p then labelWeight w u else 0 := rfl

theorem energy_labels (w v : I → I → I → I → ℝ) :
    energy (target w - target v) = ∑ p, (labelWeight w p - labelWeight v p) ^ 2 := by
  rw [energy_queries, sum_points]
  · apply sum_congr rfl
    intro p _
    change (reading (target w) p - reading (target v) p) ^ 2 = _
    rw [reading_target, reading_target]
  · intro x hx
    change (coords (target w) x - coords (target v) x) ^ 2 = _
    simp [target_off _ _ hx]

variable {w : I → I → I → I → ℝ} {S : Finset (Lab I)} {a b : ℝ} {p q : Lab I}

theorem relocation_losses (hp : p ∈ S) (hq : q ∉ S)
    (ha : labelWeight w p = a) (hb : labelWeight w q = b) :
    energy (target (trim w S) - target (relocate w S p q a)) = 2 * a ^ 2 ∧
    energy (target w - target (relocate w S p q a)) - tailLoss w S = 2 * a * (a - b) := by
  have hn : p ≠ q := fun he => hq (he ▸ hp)
  rw [← trim_energy,energy_labels,energy_labels,energy_labels,← sum_sub_distrib]
  constructor
  · have hh : 2 * a ^ 2 = ∑ u : Lab I,
        ((if u = p then a ^ 2 else 0) + (if u = q then a ^ 2 else 0)) := by
      simp [sum_add_distrib,two_mul]
    rw [hh]
    apply sum_congr rfl
    intro u _
    rw [relocate_value,trim_value]
    by_cases hu : u = p
    · subst u
      simp [hp,hn,ha]
    by_cases hv : u = q
    · subst u
      simp [hq,hu]
    simp [hu,hv]
  · have hh : 2 * a * (a - b) = ∑ u : Lab I,
        ((if u = p then a ^ 2 else 0) + (if u = q then (b - a) ^ 2 - b ^ 2 else 0)) := by
      simp [sum_add_distrib]
      ring
    rw [hh]
    apply sum_congr rfl
    intro u _
    rw [relocate_value,trim_value]
    by_cases hu : u = p
    · subst u
      simp [hp,hn,ha]
    by_cases hv : u = q
    · subst u
      simp [hq,hu,hb]
    simp [hu,hv]

variable [Fintype M]

theorem Cutoff.sharp (h : Cutoff w (Fintype.card M * Fintype.card I ^ 2) S a b)
    (hp : p ∈ S) (hq : q ∉ S) (ha : labelWeight w p = a) (hb : labelWeight w q = b) :
    ∃ r : M → RingData I (I × I) ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = true) ∧
      energy (target (trim w S) - network r) = 2 * a ^ 2 ∧
      energy (target w - network r) - tailLoss w S = 2 * a * (a - b) := by
  let v := relocate w S p q a
  have hs : liveSet v ⊆ insert q (S.erase p) := by
    intro u hu
    have he := (mem_filter.mp hu).2
    unfold v at he
    rw [relocate_value] at he
    by_contra hx
    rw [mem_insert, not_or] at hx
    simp [hx.1,hx.2] at he
  have hc : countLabels v ≤ Fintype.card M * Fintype.card I ^ 2 := by
    change (liveSet v).card ≤ _
    rw [← h.size]
    apply (card_le_card hs).trans
    have hn : q ∉ S.erase p := fun hq' => hq (mem_erase.mp hq').2
    rw [card_insert_of_notMem hn,card_erase_of_mem hp]
    have hpos := card_pos.mpr ⟨p,hp⟩
    omega
  have hw (u : Lab I) : 0 ≤ labelWeight v u := by
    unfold v
    rw [relocate_value]
    split_ifs
    · exact h.positive.le
    · exact h.weights u
    · exact le_rfl
  obtain ⟨f,hf⟩ := packing (M := M) v hc
  refine ⟨fun i => route v (f i),fun i => ⟨route_nonneg _ _ hw,rfl⟩,?_⟩
  rw [← hf]
  exact relocation_losses hp hq ha hb

end
end ATG
