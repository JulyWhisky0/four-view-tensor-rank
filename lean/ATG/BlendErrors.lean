import ATG.Curve

/-!
# Exact Hamming cost of mixing two unit labels

The two cross entries lie in the valid domain because all four masks
are local. The lost exact hit and the two false positives add three
mistakes. The second diagonal entry was already a mistake.
-/
namespace ATG.Blend
open Finset
variable {I : Type} [DecidableEq I] [Fintype I]
  {S : Finset (Lab I)} {p q : Lab I} {m : Mask I}

omit [DecidableEq I] in
theorem valid_cross (hp : p ∈ liveSet (K := ℝ) m.weight)
    (hq : q ∈ liveSet (K := ℝ) m.weight) :
    m.valid (qa p) (qb p) (qc q) (qd q) = true := by
  have h₁ := valid_point hp
  have h₂ := valid_point hq
  simp only [Mask.valid, Bool.and_eq_true] at *
  exact ⟨⟨h₁.1.1,h₂.1.2⟩, h₂.2⟩

theorem mix_fixed (hs : S ⊆ liveSet (K := ℝ) m.weight)
    (hp : p ∈ S) (hqa : q ∈ liveSet (K := ℝ) m.weight) (s t : ℝ) :
    m.apply (mix S p q s t) = mix S p q s t := by
  funext A B C D
  unfold Mask.apply
  split
  · rfl
  rename_i hin
  let x : Query I := (A,B,C,D)
  have hn (u v : Lab I) (hu : u ∈ liveSet (K := ℝ) m.weight)
      (hv : v ∈ liveSet (K := ℝ) m.weight) : x ≠ cross true u v := by
    intro he
    change (A,B,C,D) = (qa u,qb u,qc v,qd v) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    exact hin (valid_cross hu hv)
  have hn₁ : x ≠ point p := by rw [← cross_self true]; exact hn _ _ (hs hp) (hs hp)
  have hn₂ : x ≠ point q := by rw [← cross_self true]; exact hn _ _ hqa hqa
  have hzero : 0 = coords (target (K := ℝ) (trim m.weight S)) x := by
    have he := congrArg (fun Y => coords Y x) (m.trim_fixed S)
    simpa only [coords,x,Mask.apply,hin,Bool.false_eq_true,↓reduceIte] using he
  change 0 = coords (mix S p q s t) x
  rw [mix_value _ _ _ _ _ _ hp,rectangle_value,unit_trim m hs]
  simpa only [hn₁,hn₂,hn _ _ (hs hp) hqa,hn _ _ hqa (hs hp),↓reduceIte,
    sub_zero,add_zero] using hzero

theorem mix_errors (hs : S ⊆ liveSet (K := ℝ) m.weight)
    (hp : p ∈ S) (hq : q ∉ S) (hqa : q ∈ liveSet (K := ℝ) m.weight)
    {s t : ℝ} (hs₁ : 1 ≠ s ^ 2) (ht₁ : 1 ≠ t ^ 2) (hst : 0 ≠ s * t) :
    (errors (target m.weight) (mix S p q s t)).card =
      (errors (target (K := ℝ) m.weight) (unitTarget S)).card + 3 := by
  let T := target (K := ℝ) m.weight
  let bad (U : Tensor I ℝ) (x : Query I) : ℕ := if coords T x ≠ coords U x then 1 else 0
  have size (U : Tensor I ℝ) : (errors T U).card = ∑ x, bad U x := by
    rw [errors,card_filter]
    rfl
  have h : p ≠ q := fun he => hq (he ▸ hp)
  have h₁ := off_cross true h
  have h₂ := off_cross true (Ne.symm h)
  have h₃ : cross true p q ≠ cross true q p := fun he => h (cross_identifies he).1
  have h₄ : point p ≠ point q := point_injective.ne h
  have e (x : Query I) :
      bad (mix S p q s t) x = bad (unitTarget S) x +
        (if x = point p then 1 else 0) + (if x = cross true p q then 1 else 0) +
        (if x = cross true q p then 1 else 0) := by
    unfold bad
    rw [mix_value _ _ _ _ _ _ hp,rectangle_value]
    by_cases hxp : x = point p
    · subst x
      simp [T,active_one (hs hp),unit_point,hp,h₄,Ne.symm (h₁ p),Ne.symm (h₂ p),hs₁]
    by_cases hxq : x = point q
    · subst x
      simp [T,active_one hqa,unit_point,hq,hxp,Ne.symm (h₁ q),Ne.symm (h₂ q),ht₁]
    by_cases hx : x = cross true p q
    · subst x
      simp [T,hxp,hxq,h₃,unitTarget,target_off _ _ h₁,hst]
    by_cases hy : x = cross true q p
    · subst x
      simp [T,hxp,hxq,hx,unitTarget,target_off _ _ h₂,hst]
    simp [hxp,hxq,hx,hy]
  rw [size,size]
  refine (Finset.sum_congr rfl (fun x _ => e x)).trans ?_
  simp [Finset.sum_add_distrib,Nat.add_assoc]
end ATG.Blend
