import ATG.BlendRoute
import ATG.BlendLoss

/-!
# An interval of squared-loss minimizers outside the Hamming minimum

The observation at one fixed true input can equal any number strictly
between zero and one. Two different choices give distinct outputs even
on valid queries. The construction uses d²+1 strong states per edge.
-/
namespace ATG.Blend
open Finset
variable {I M : Type} [DecidableEq I] [Fintype I] [Fintype M]
  {S : Finset (Lab I)} {p q : Lab I} {m : Mask I}

omit [DecidableEq I] in
theorem valid_point (hp : p ∈ liveSet (K := ℝ) m.weight) :
    m.valid (qa p) (qb p) (qc p) (qd p) = true := by
  have he := (mem_filter.mp hp).2
  by_contra hn
  apply he
  unfold labelWeight Mask.weight
  exact ite_eq_right hn

theorem masked_energy_le (m : Mask I) (Y : Tensor I ℝ) :
    m.errorEnergy Y ≤ energy (target m.weight - Y) := by
  rw [Mask.errorEnergy,← m.apply_target,energy_queries,energy_queries]
  apply Finset.sum_le_sum
  intro x _
  cases h : m.valid x.1 x.2.1 x.2.2.1 x.2.2.2 <;> simp [coords,Mask.apply,h,sq_nonneg]

theorem nonwinner (m : Mask I) {Y : Tensor I ℝ} (p : Lab I) (h : 0 < reading Y p)
    (h' : reading Y p < 1) : Y ∉ m.winners M := by
  intro hy
  obtain ⟨S,_,_,rfl⟩ := (m.winners_iff _).mp hy
  rw [reading_target,trim_value] at h h'
  rcases m.weight_binary p with he|he <;> by_cases hp : p ∈ S <;> simp_all

theorem curve (m : Mask I) (M : Type) [Fintype M]
    (hR : 0 < Fintype.card M * Fintype.card I ^ 2)
    (hN : Fintype.card M * Fintype.card I ^ 2 < countLabels (K := ℝ) m.weight) :
    ∃ p ∈ liveSet (K := ℝ) m.weight, ∀ x : ℝ, 0 < x → x < 1 →
    ∃ r : M → RingData I (Address I) ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = true) ∧
      reading (m.apply (network r)) p = x ∧
      m.errorEnergy (network r) =
        ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) ∧
      countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 <
        (m.mistakes r).card := by
  let U := liveSet (K := ℝ) m.weight
  let R := Fintype.card M * Fintype.card I ^ 2
  obtain ⟨S,hs,hcard⟩ := Finset.exists_subset_card_eq (s := U) (n := R) hN.le
  obtain ⟨p,hp⟩ := card_pos.mp (hcard.symm ▸ hR : 0 < S.card)
  have hd : (U \ S).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset hs,hcard]
    exact Nat.sub_pos_of_lt hN
  obtain ⟨q,hq⟩ := hd
  obtain ⟨hqa,hqn⟩ := mem_sdiff.mp hq
  refine ⟨p,hs hp,?_⟩
  intro x hx hx'
  let s := Real.sqrt x
  let t := Real.sqrt (1-x)
  have hsx : s ^ 2 = x := Real.sq_sqrt hx.le
  have hc : s ^ 2 + t ^ 2 = 1 := by
    rw [hsx,Real.sq_sqrt (sub_nonneg.mpr hx'.le)]
    ring
  obtain ⟨r,hr,he⟩ := realize (M := M) (q := q) hcard hp (Real.sqrt_nonneg x) (Real.sqrt_nonneg (1-x))
  have hn (i : M) := (hr i).1
  have hv : reading (m.apply (network r)) p = x := by
    rw [he]
    change (if m.valid (qa p) (qb p) (qc p) (qd p) then reading (mix S p q s t) p else 0) = _
    rw [valid_point (hs hp),ite_eq_left rfl,mix_read hp hqn,hsx]
  have hb := m.lower r hn
  refine ⟨r,hr,hv,le_antisymm ?_ hb.2,lt_of_le_of_ne hb.1 ?_⟩
  · apply (masked_energy_le m (network r)).trans
    rw [he, mix_energy hs hp hqn hqa hc,unit_trim m hs,m.trim_loss,
      trim_errors _ hs, hcard]
  · intro hcontra
    exact nonwinner (M := M) m p (Y := m.apply (network r)) (hv.symm ▸ hx)
      (hv.symm ▸ hx') ⟨_,inferInstance,r,hn,rfl,hcontra.symm⟩
end ATG.Blend
