import ATG.Blend

namespace ATG.Blend
open Finset
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]
  {S : Finset (Lab I)} {p q : Lab I} {m : Mask I}

theorem active_one (h : p ∈ liveSet (K := ℝ) m.weight) :
    coords (target (K := ℝ) m.weight) (point p) = 1 := by
  change reading _ _ = _
  rw [reading_target]
  exact (m.weight_binary p).resolve_left (mem_filter.mp h).2

theorem unit_point (S : Finset (Lab I)) (p : Lab I) :
    coords (unitTarget S) (point p) = if p ∈ S then 1 else 0 := by
  rw [unit_sum]
  simp [point_injective.eq_iff]

theorem mix_read (hp : p ∈ S) (hq : q ∉ S) (s t : ℝ) :
    reading (mix S p q s t) p = s ^ 2 := by
  have h : p ≠ q := fun he => hq (he ▸ hp)
  rw [reading,mix_value _ _ _ _ _ _ hp,unit_point, rectangle_value]
  simp [hp,point_injective.eq_iff,h,Ne.symm (off_cross true h p),
    Ne.symm (off_cross true (Ne.symm h) p)]

theorem mix_energy (hs : S ⊆ liveSet (K := ℝ) m.weight)
    (hp : p ∈ S) (hq : q ∉ S) (hqa : q ∈ liveSet (K := ℝ) m.weight)
    {s t : ℝ} (huv : s ^ 2 + t ^ 2 = 1) :
    energy (target m.weight - mix S p q s t) = energy (target (K := ℝ) m.weight - unitTarget S) := by
  let T := target (K := ℝ) m.weight
  have h : p ≠ q := fun he => hq (he ▸ hp)
  have h₁ := off_cross true h
  have h₂ := off_cross true (Ne.symm h)
  have h₃ : cross true p q ≠ cross true q p := fun he => h (cross_identifies he).1
  have h₄ : point p ≠ point q := point_injective.ne h
  have e (x : Query I) :
      (coords (T - mix S p q s t) x) ^ 2 - (coords (T - unitTarget S) x) ^ 2 =
      (if x = point p then (1 - s ^ 2) ^ 2 else 0) +
      (if x = point q then (1 - t ^ 2) ^ 2 - 1 else 0) +
      (if x = cross true p q then (s*t) ^ 2 else 0) +
      (if x = cross true q p then (s*t) ^ 2 else 0) := by
    change (coords T x - coords (mix S p q s t) x) ^ 2 -
      (coords T x - coords (unitTarget S) x) ^ 2 = _
    rw [mix_value _ _ _ _ _ _ hp,rectangle_value]
    by_cases hxp : x = point p
    · subst x
      simp [T,active_one (hs hp),unit_point,hp,h₄,Ne.symm (h₁ p),Ne.symm (h₂ p)]
    by_cases hxq : x = point q
    · subst x
      simp [T,active_one hqa,unit_point,hq,hxp,Ne.symm (h₁ q),Ne.symm (h₂ q)]
    by_cases hx : x = cross true p q
    · subst x
      simp [T,hxp,hxq,h₃,unitTarget,target_off _ _ h₁]
    by_cases hy : x = cross true q p
    · subst x
      simp [T,hxp,hxq,hx,unitTarget,target_off _ _ h₂]
    simp [hxp,hxq,hx,hy]
  apply sub_eq_zero.mp
  rw [energy_queries,energy_queries,← Finset.sum_sub_distrib]
  have ht := Finset.sum_congr (s₁ := univ) rfl (fun x _ => e x)
  refine ht.trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',mem_univ,↓reduceIte]
  calc
    _ = (s ^ 2 + t ^ 2 - 1) ^ 2 := by ring
    _ = 0 := by rw [huv];norm_num

end
end ATG.Blend
