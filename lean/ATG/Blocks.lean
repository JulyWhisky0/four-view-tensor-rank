import ATG.Equality

/-!
# Singleton and nonsingleton blocks
The latter are exactly symmetric nonnegative rank-one patches with
trace equal to the threshold, supported entirely on the threshold ties.
-/
namespace ATG
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {w : I → I → I → I → ℝ} {τ : ℝ} {u : J → Term I ℝ}

theorem Tight.mass_single (h : Tight w τ u) (i : J) {p : Lab I}
    (hp : p ∈ blockLabels (u i)) (hc : (blockLabels (u i)).card = 1) :
    mass (testAt w τ) (u i) p = τ := by
  have he : (∑ q, mass (testAt w τ) (u i) q) = τ := h.total i
  refine Eq.trans (Eq.symm ?_) he
  apply sum_eq_single p
  · intro q _ hq
    have hz : reading (u i).eval q = 0 := by
      by_contra hn
      exact hq (card_le_one.mp hc.le _ ((in_block _ _).mpr hn) _ hp)
    rw [mass,hz,mul_zero]
  · simp

theorem Tight.mass_split (h : Tight w τ u) (i : J) (p : Lab I)
    (hc : 1 < (blockLabels (u i)).card) :
    mass (testAt w τ) (u i) p < τ := by
  have he : (∑ q, mass (testAt w τ) (u i) q) = τ := h.total i
  have hn : ∃ q ∈ blockLabels (u i), p ≠ q := by
    by_contra! hall
    exact hc.not_ge (card_le_one.mpr fun a ha b hb => (hall _ ha).symm.trans (hall _ hb))
  obtain ⟨q,hq,hne⟩ := hn
  have hl := sum_le_univ_sum_of_nonneg (s := {p,q}) (f := mass (testAt w τ) (u i))
    (fun k => (h.mass_pos i k).1)
  rw [sum_pair hne,he] at hl
  exact lt_of_lt_of_le (lt_add_of_pos_right _ ((h.mass_pos i q).2.mpr hq)) hl

theorem Tight.single (h : Tight w τ u) (i : J) {p : Lab I}
    (hp : p ∈ blockLabels (u i)) (hc : (blockLabels (u i)).card = 1) :
    reading (output u) p = labelWeight w p := by
  rcases (h.weight i hp).eq_or_lt with he|hlt
  · have hm := h.mass_single i hp hc
    rw [mass, testAt, scaleAt, ite_eq_right he.not_lt,one_mul] at hm
    exact (h.value i hp).trans (hm.trans he)
  · exact h.keep p hlt

theorem Tight.split (h : Tight w τ u) (i : J) {p : Lab I}
    (hp : p ∈ blockLabels (u i)) (hc : 1 < (blockLabels (u i)).card) :
    labelWeight w p = τ ∧ 0 < reading (output u) p ∧ reading (output u) p < τ := by
  have hm := h.mass_split i p hc
  have hv : labelWeight w p = τ := by
    refine le_antisymm (le_of_not_gt ?_) (h.weight i hp)
    intro hl
    rw [mass,testAt,scaleAt,ite_eq_left hl,← h.value i hp,h.keep p hl,
      div_mul_cancel₀ _ (h.positive.trans hl).ne'] at hm
    exact (lt_irrefl _ hm)
  rw [mass,testAt,scaleAt,ite_eq_right (by rw [hv]; exact lt_irrefl _),one_mul] at hm
  rw [h.value i hp]
  exact ⟨hv,lt_of_le_of_ne (h.nonneg i _) ((in_block _ _).mp hp).symm,hm⟩

theorem Tight.patch (h : Tight w τ u) (i : J) (hc : 1 < (blockLabels (u i)).card) :
    (∑ p ∈ blockLabels (u i), reading (output u) p) = τ ∧
      ∀ p ∈ blockLabels (u i), ∀ q ∈ blockLabels (u i),
        coords (output u) (cross (u i).isH p q) =
          Real.sqrt (reading (output u) p * reading (output u) q) := by
  have hs (p) (hp : p ∈ blockLabels (u i)) : testAt w τ p = 1 := by
    simp [testAt,scaleAt,(h.split i hp hc).1]
  have hm (p) (hp : p ∈ blockLabels (u i)) : mass (testAt w τ) (u i) p = reading (output u) p := by
    rw [mass,hs p hp,one_mul,h.value i hp]
  constructor
  · calc
      _ = ∑ p ∈ blockLabels (u i), mass (testAt w τ) (u i) p :=
        sum_congr rfl fun p hp => (hm p hp).symm
      _ = ∑ p, mass (testAt w τ) (u i) p := by
        apply sum_subset (subset_univ _)
        intro p _ hp
        have hz : reading (u i).eval p = 0 := by simpa using hp
        rw [mass,hz,mul_zero]
      _ = τ := h.total i
  · intro p hp q hq
    have ht := (h.grid i).square p q
    have ha : attenuate (testAt w τ) (cross (u i).isH p q) = 1 := by
      by_cases he : p = q
      · subst q
        rw [cross_self,attenuate_point,hs p hp]
      · exact attenuate_else _ _ (off_cross _ he)
    rw [tile,ha,one_mul,hm p hp,hm q hq] at ht
    have hn : cross (u i).isH p q ∈ blockQueries (u i) :=
      mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩
    rw [h.exclusive.value i _ ((h.support i _).mp hn),← ht,Real.sqrt_sq (h.nonneg i _)]

end
end ATG
