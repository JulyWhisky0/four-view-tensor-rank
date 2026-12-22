import ATG.Exclusive

/-!
# Necessary and sufficient equality conditions, for all nonnegative weights

Every nonzero cell belongs to one term. Its two label indices must both
be active in that same term. Large weights are retained, light weights
are deleted, and the remaining freedom is a collection of squares.
-/
namespace ATG
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {w : I → I → I → I → ℝ} {τ : ℝ} {u : J → Term I ℝ}

structure Tight (w : I → I → I → I → ℝ) (τ : ℝ) (u : J → Term I ℝ) : Prop where
  positive : 0 < τ
  nonneg : TermsNonneg u
  keep : ∀ p, τ < labelWeight w p → reading (output u) p = labelWeight w p
  drop : ∀ p, labelWeight w p < τ → reading (output u) p = 0
  exclusive : Exclusive u
  total : ∀ i, score (testAt w τ) (u i).eval = τ
  grid : ∀ i, Grid (testAt w τ) (u i)

theorem equality_iff (hw : ∀ p, 0 ≤ labelWeight w p) (ht : 0 < τ) (hu : TermsNonneg u) :
    (Fintype.card J : ℝ) * τ ^ 2 + energy (target w - output u) = clipped w τ ↔ Tight w τ u := by
  rw [cutoff_equality w hw ht u hu, budget_eq_iff (testAt w τ) (fun p => scale_bounds _ ht) u hu]
  exact ⟨fun h => ⟨ht,hu,fun p => (h.1 p).1,fun p => (h.1 p).2,h.2.1,
      fun i => (h.2.2 i).1,fun i => (h.2.2 i).2⟩,
    fun h => ⟨fun p => ⟨h.keep p,h.drop p⟩,h.exclusive,fun i => ⟨h.total i,h.grid i⟩⟩⟩

theorem Top.equality_iff {S : Finset (Lab I)} (h : Top w (Fintype.card J) S τ)
    (hw : ∀ p, 0 ≤ labelWeight w p) (ht : 0 < τ) (hu : TermsNonneg u) :
    energy (target w - output u) = tailLoss w S ↔ Tight w τ u := by
  rw [← ATG.equality_iff hw ht hu,h.certificate hw,add_right_inj]

def blockLabels (t : Term I ℝ) : Finset (Lab I) :=
  univ.filter fun p => reading t.eval p ≠ 0

def blockQueries (t : Term I ℝ) : Finset (Query I) :=
  (blockLabels t ×ˢ blockLabels t).image fun z => cross t.isH z.1 z.2

omit [DecidableEq I] in
@[simp] theorem in_block (t : Term I ℝ) (p : Lab I) :
    p ∈ blockLabels t ↔ reading t.eval p ≠ 0 := by simp [blockLabels]

theorem block_size (t : Term I ℝ) : (blockQueries t).card = (blockLabels t).card ^ 2 := by
  rw [blockQueries,card_image_of_injective _ (cross_injective t.isH),card_product,pow_two]

theorem Tight.support (h : Tight w τ u) (i : J) (x : Query I) :
    x ∈ blockQueries (u i) ↔ coords (u i).eval x ≠ 0 := by
  constructor
  · intro hx
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    have hv := mul_ne_zero ((in_block _ _).mp hp) ((in_block _ _).mp hq)
    rw [term_cross] at hv
    exact left_ne_zero_of_mul hv
  · intro hx
    have he : ∃ p q, x = cross (u i).isH p q := by
      by_contra! hn
      exact hx ((h.grid i).outside _ hn)
    obtain ⟨p,q,rfl⟩ := he
    have hn : tile (testAt w τ) (u i) (cross (u i).isH p q) ≠ 0 :=
      pow_ne_zero 2 (mul_ne_zero (attenuate_pos _ (fun _ => (scale_bounds _ h.positive).1) _).ne' hx)
    rw [(h.grid i).square] at hn
    refine mem_image.mpr ⟨(p,q),mem_product.mpr ⟨?_,?_⟩,rfl⟩
    · exact (in_block _ _).mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    · exact (in_block _ _).mpr (right_ne_zero_of_mul (right_ne_zero_of_mul hn))

theorem Tight.weight (h : Tight w τ u) (i : J) {p : Lab I}
    (hp : p ∈ blockLabels (u i)) : τ ≤ labelWeight w p := by
  by_contra! hl
  exact h.nonneg.noCancel i (point p) ((in_block _ _).mp hp) (h.drop _ hl)

theorem Tight.value (h : Tight w τ u) (i : J) {p : Lab I}
    (hp : p ∈ blockLabels (u i)) : reading (output u) p = reading (u i).eval p :=
  h.exclusive.value i _ ((in_block _ _).mp hp)

theorem Tight.mass_pos (h : Tight w τ u) (i : J) (p : Lab I) :
    0 ≤ mass (testAt w τ) (u i) p ∧
      (0 < mass (testAt w τ) (u i) p ↔ p ∈ blockLabels (u i)) := by
  have hs : 0 < testAt w τ p := (scale_bounds _ h.positive).1
  have hy : 0 ≤ reading (u i).eval p := h.nonneg i _
  rw [mass,in_block,mul_pos_iff_of_pos_left hs]
  exact ⟨mul_nonneg hs.le hy,hy.lt_iff_ne.trans ne_comm⟩

theorem Tight.nonempty (h : Tight w τ u) (i : J) : 0 < (blockLabels (u i)).card := by
  by_contra! hn
  have hz (p : Lab I) (_ : p ∈ univ) : reading (u i).eval p = 0 := by
    by_contra he
    exact (card_pos.mpr ⟨p,(in_block _ _).mpr he⟩).not_ge hn
  have he := h.total i
  simp only [score,fun p => hz p (mem_univ _),mul_zero,sum_const_zero] at he
  exact h.positive.ne he

end
end ATG
