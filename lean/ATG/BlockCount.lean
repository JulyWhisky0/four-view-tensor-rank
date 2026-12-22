import ATG.Blocks
import ATG.ExtraErrors

/-!
# An exact error count for every tight decomposition
We count the hit labels and the nonzero mistakes by disjoint unions.
-/
namespace ATG
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {w : I → I → I → I → ℝ} {τ : ℝ} {u : J → Term I ℝ}

theorem Tight.hit_count (h : Tight w τ u) :
    (hits w (output u)).card = ∑ i, (blockLabels (u i)).card := by
  have hd : (↑(univ : Finset J) : Set J).PairwiseDisjoint (fun i => blockLabels (u i)) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun p hi hj =>
      hij (h.exclusive i j (point p) ((in_block _ _).mp hi) ((in_block _ _).mp hj))
  have he : hits w (output u) = univ.biUnion fun i => blockLabels (u i) := by
    ext p
    rw [mem_biUnion]
    constructor
    · intro hp
      have hy : reading (output u) p ≠ 0 := (mem_filter.mp hp).2
      rw [reading,coords_output] at hy
      obtain ⟨i,hi,hp'⟩ := exists_ne_zero_of_sum_ne_zero hy
      exact ⟨i,hi,(in_block _ _).mpr hp'⟩
    · rintro ⟨i,_,hp⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(h.positive.trans_le (h.weight i hp)).ne'⟩,
        h.nonneg.noCancel i (point p) ((in_block _ _).mp hp)⟩
  rw [he]
  exact card_biUnion hd

def badBlock (t : Term I ℝ) : Finset (Query I) :=
  if 1 < (blockLabels t).card then blockQueries t else ∅

theorem Tight.mistake (h : Tight w τ u) (i : J) (x : Query I) (hx : x ∈ blockQueries (u i)) :
    coords (target w) x ≠ coords (output u) x ↔ 1 < (blockLabels (u i)).card := by
  have hy := h.nonneg.noCancel i x ((h.support i _).mp hx)
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,hq⟩ := mem_product.mp hpq
  change coords (target w) (cross _ p q) ≠ coords (output u) (cross _ p q) ↔ _
  by_cases he : p = q
  · subst q
    rw [cross_self]
    change reading (target w) p ≠ reading (output u) p ↔ _
    rw [reading_target]
    constructor
    · intro hn
      have hh := h.nonempty i
      by_contra! hc
      exact hn (h.single i hp (by omega)).symm
    · intro hc
      obtain ⟨hw,_,hy'⟩ := h.split i hp hc
      rw [hw]
      exact hy'.ne'
  · exact iff_of_true (ne_of_eq_of_ne (target_off _ _ (off_cross _ he)) hy.symm)
      (one_lt_card.mpr ⟨p,hp,q,hq,he⟩)


theorem Tight.extra_count (h : Tight w τ u) :
    (extras w (output u)).card =
      ∑ i, if 1 < (blockLabels (u i)).card then (blockLabels (u i)).card ^ 2 else 0 := by
  have hm (x : Query I) (i : J) : x ∈ badBlock (u i) ↔
      x ∈ blockQueries (u i) ∧ 1 < (blockLabels (u i)).card := by
    unfold badBlock
    split <;> simp_all only [notMem_empty, and_true, and_false]
  have hd : (↑(univ : Finset J) : Set J).PairwiseDisjoint (fun i => badBlock (u i)) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun x hi hj =>
      hij (h.exclusive i j x ((h.support i _).mp ((hm x i).mp hi).1)
        ((h.support j _).mp ((hm x j).mp hj).1))
  have he : extras w (output u) = univ.biUnion fun i => badBlock (u i) := by
    ext x
    rw [mem_biUnion]
    constructor
    · intro hx
      obtain ⟨he,hy⟩ := mem_filter.mp hx
      rw [coords_output] at hy
      obtain ⟨i,hi,hx'⟩ := exists_ne_zero_of_sum_ne_zero hy
      have hb := (h.support i _).mpr hx'
      exact ⟨i,hi,(hm x i).mpr ⟨hb,(h.mistake i x hb).mp (mem_filter.mp he).2⟩⟩
    · rintro ⟨i,_,hi⟩
      obtain ⟨hb,hc⟩ := (hm x i).mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(h.mistake i x hb).mpr hc⟩,
        h.nonneg.noCancel i x ((h.support i _).mp hb)⟩
  rw [he,card_biUnion hd]
  apply sum_congr rfl
  intro i _
  unfold badBlock
  split <;> simp [block_size]

/-- Extra Hamming loss for one block in an energy minimizer. -/
def surcharge (n : ℕ) : ℕ := if 1 < n then n ^ 2 - n + 1 else 0

theorem surcharge_eq (n : ℕ) (hn : 0 < n) :
    surcharge n + n = (if 1 < n then n ^ 2 else 0) + 1 := by
  unfold surcharge
  split
  · have hh : n ≤ n ^ 2 := by nlinarith
    omega
  · omega

theorem Tight.error_count (h : Tight w τ u) :
    (errors (target w) (output u)).card + Fintype.card J =
      countLabels w + ∑ i, surcharge (blockLabels (u i)).card := by
  have he := deletion_count w (output u)
  rw [h.hit_count,h.extra_count] at he
  have hh := sum_congr (s₁ := (univ : Finset J)) rfl
    (fun i _ => surcharge_eq _ (h.nonempty i))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at hh
  omega

end
end ATG
