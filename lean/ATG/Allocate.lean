import ATG.Patch
import Mathlib.Data.Fintype.BigOperators

/-!
# Realizing arbitrary positive block sizes

Choose a single injection from the dependent sum of the block indices
into the live labels. Use a uniform vector on each image. No enumeration
of the possible partitions is needed.
-/
namespace ATG.Patch
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

theorem allocate (m : Mask I) (n : J → ℕ) (hb : (∑ i, n i) ≤ countLabels (K := ℝ) m.weight) :
    ∃ S : J → Finset (Lab I), (∀ i, (S i).card = n i) ∧
      (∀ i, S i ⊆ liveSet (K := ℝ) m.weight) ∧
      ∀ i j p, p ∈ S i → p ∈ S j → i = j := by
  classical
  let U := liveSet (K := ℝ) m.weight
  have hc : Fintype.card ((i : J) × Fin (n i)) ≤ Fintype.card ↥U := by
    rw [Fintype.card_sigma,Fintype.card_coe]
    simp only [Fintype.card_fin]
    exact hb
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  let f (i : J) (k : Fin (n i)) := (g ⟨i,k⟩).val
  refine ⟨fun i => univ.image (f i),?_,?_,?_⟩
  · intro i
    have hi : Function.Injective (f i) := by
      intro a b he
      have hh : (⟨i,a⟩ : (i : J) × Fin (n i)) = ⟨i,b⟩ := g.injective (Subtype.ext he)
      exact eq_of_heq (Sigma.mk.inj hh).2
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · intro i p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact (g ⟨i,a⟩).property
  · intro i j p hp hq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    obtain ⟨b,_,hb'⟩ := mem_image.mp hq
    have h : (⟨j,b⟩ : (i : J) × Fin (n i)) = ⟨i,a⟩ := g.injective (Subtype.ext hb')
    exact (congrArg Sigma.fst h).symm

variable [DecidableEq I]

theorem uniform (m : Mask I) (o : J → Bool) (n : J → ℕ) (hn : ∀ i, 0 < n i)
    (hb : (∑ i, n i) ≤ countLabels (K := ℝ) m.weight) :
    ∃ f : J → Lab I → ℝ, Profile m f ∧
      ∀ i, (blockLabels (atom (o i) (f i))).card = n i := by
  obtain ⟨S,hc,hs,hd⟩ := allocate m n hb
  let a (i : J) := Real.sqrt (1 / (n i : ℝ))
  let f (i : J) (p : Lab I) := if p ∈ S i then a i else 0
  have hpos (i : J) : 0 < (n i : ℝ) := by exact_mod_cast hn i
  have ha (i : J) : 0 < a i := Real.sqrt_pos.mpr (div_pos zero_lt_one (hpos i))
  have he (i : J) (p : Lab I) : f i p ≠ 0 ↔ p ∈ S i := by
    by_cases hp : p ∈ S i <;> simp [f,hp,(ha i).ne']
  refine ⟨f,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i p
    unfold f
    split
    · exact (ha _).le
    · exact le_rfl
  · intro i
    have hf (p : Lab I) : f i p ^ 2 = if p ∈ S i then 1 / (n i : ℝ) else 0 := by
      by_cases hp : p ∈ S i
      · simp [f,hp,a]
      · simp [f,hp]
    simp_rw [hf]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,nsmul_eq_mul,
      one_div,mul_inv_cancel₀ (hpos i).ne']
  · exact fun i p hp => hs i ((he i p).mp hp)
  · exact fun i j p hp hq => hd i j p ((he i p).mp hp) ((he j p).mp hq)
  · intro i
    have hh : blockLabels (atom (o i) (f i)) = S i := by
      ext p
      rw [in_block,diag,← he]
      simp
    rw [hh,hc]

end
end ATG.Patch
