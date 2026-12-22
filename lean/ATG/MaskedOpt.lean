import ATG.Optimal

/-!
# Exact minima on the valid domain of a local mask
-/
namespace ATG
open Finset
noncomputable section
variable {I L M : Type} [Fintype I] [DecidableEq I] [Fintype L] [Fintype M]

omit [Fintype I] [DecidableEq I] [Fintype L] in
theorem Mask.erase_nonneg (m : Mask I) (r : RingData I L ℝ) (h : r.Nonneg) :
    (m.erase r).Nonneg := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  exact ⟨fun a i k => by simp only [erase]; split; exact ha ..; exact le_rfl,
    fun b k j => by simp only [erase]; split; exact hb ..; exact le_rfl,
    fun c j l => by simp only [erase]; split; exact hc ..; exact le_rfl,
    fun d l i => by simp only [erase]; split; exact hd ..; exact le_rfl⟩

theorem Mask.losses (m : Mask I) (r : M → RingData I L ℝ) :
    m.mistakes r = errors (target m.weight) (m.apply (network r)) ∧
    m.errorEnergy (network r) = energy (target m.weight - m.apply (network r)) := by
  rw [← m.apply_target]
  constructor
  · ext p
    unfold errors Mask.mistakes
    rw [Finset.mem_filter,Finset.mem_filter]
    cases hv : m.valid p.1 p.2.1 p.2.2.1 p.2.2.2 <;> simp [Mask.apply,hv]
  · unfold Mask.errorEnergy
    congr 1
    funext A B C D
    cases h : m.valid A B C D <;> simp [Mask.apply,h]

omit [Fintype I] [DecidableEq I] in
theorem Mask.weight_binary (m : Mask I) (p : Lab I) :
    labelWeight (K := ℝ) m.weight p = 0 ∨ labelWeight (K := ℝ) m.weight p = 1 := by
  unfold labelWeight Mask.weight
  split <;> simp

omit [DecidableEq I] in
theorem Mask.clipped (m : Mask I) :
    ATG.clipped m.weight 1 = (countLabels (K := ℝ) m.weight : ℝ) := by
  change _ = ((liveSet (K := ℝ) m.weight).card : ℝ)
  rw [liveSet,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  rcases m.weight_binary p with h|h <;> simp [h]

theorem Mask.lower (m : Mask I) (r : M → RingData I L ℝ) (hr : ∀ i, (r i).Nonneg) :
    countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 ≤
      (m.mistakes r).card ∧
    ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) ≤
      m.errorEnergy (network r) := by
  rw [(m.losses r).1,(m.losses r).2,m.apply_network]
  let r' := fun i => m.erase (r i)
  have h i : (r' i).Nonneg := m.erase_nonneg _ (hr i)
  refine ⟨Nat.sub_le_iff_le_add'.mpr (count_nonneg _ r' h),?_⟩
  have hf := threshold_ring m.weight r' h zero_le_one
  rw [m.clipped,one_pow,mul_one] at hf
  rcases le_total (Fintype.card M * Fintype.card I ^ 2) (countLabels (K := ℝ) m.weight)
    with hle|hle
  · rw [Nat.cast_sub hle,sub_le_iff_le_add']
    exact hf
  · rw [Nat.sub_eq_zero_of_le hle,Nat.cast_zero,energy_queries]
    exact sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype I] in
theorem Mask.trim_fixed (m : Mask I) (S : Finset (Lab I)) :
    m.apply (target (trim (K := ℝ) m.weight S)) = target (trim (K := ℝ) m.weight S) := by
  funext A B C D
  unfold Mask.apply
  split
  · rfl
  · rename_i hn
    symm
    by_contra h
    obtain ⟨p,⟨rfl,rfl,rfl,rfl⟩,hp⟩ := target_aligned _ h
    rw [trim_value] at hp
    simp [labelWeight, Mask.weight,qa,qb,qc,qd] at hp hn
    grind

theorem Mask.trim_loss (m : Mask I) (S : Finset (Lab I)) :
    energy (target (K := ℝ) m.weight - target (trim m.weight S)) =
      ((errors (target (K := ℝ) m.weight) (target (trim m.weight S))).card : ℝ) := by
  rw [energy_queries,errors,Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (coords (target (K := ℝ) m.weight) x - coords (target (trim m.weight S)) x) ^ 2 =
    ((if coords (target (K := ℝ) m.weight) x ≠ coords (target (trim m.weight S)) x
      then 1 else 0 : ℕ) : ℝ)
  by_cases he : ∃ p, x = point p
  · obtain ⟨p,rfl⟩ := he
    have eq (w : I → I → I → I → ℝ) : coords (target w) (point p) = labelWeight w p :=
      reading_target w p
    simp only [eq, trim_value]
    rcases m.weight_binary p with h|h <;> by_cases hm : p ∈ S <;> simp [h,hm]
  · push Not at he
    simp [target_off _ _ he]

theorem Mask.attain (m : Mask I) (M : Type) [Fintype M] :
    ∃ r : M → RingData I (I × I) ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = true) ∧
      (m.mistakes r).card = countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 ∧
      m.errorEnergy (network r) =
        ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) := by
  have hw (p : Lab I) : 0 ≤ labelWeight (K := ℝ) m.weight p := by
    rcases m.weight_binary p with h|h <;> simp [h]
  obtain ⟨S,τ,h⟩ := exists_top m.weight hw (Fintype.card M * Fintype.card I ^ 2)
  obtain ⟨r,hn,he,hc,_⟩ := h.attain hw
  refine ⟨r,hn,?_⟩
  rw [(m.losses r).1,(m.losses r).2,← he,m.trim_fixed,m.trim_loss,he,hc]
  exact ⟨rfl,rfl⟩

end
end ATG
