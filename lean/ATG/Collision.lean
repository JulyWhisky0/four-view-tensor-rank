import ATG.ExtraErrors
import Mathlib.Data.Nat.Dist

/-!
# A pair of distinct errors for each non-anchor

For each nonzero true diagonal entry choose a summand that hits it.
Pick one representative for each chosen summand. A non-representative
and its representative force the two reversed cross queries. These
queries are distinct even across different cut orientations.
-/
namespace ATG
open Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K] [DecidableEq K]

omit [DecidableEq I] in
theorem representatives (w : I → I → I → I → K) (u : J → Term I K) :
    ∃ A : Finset (Lab I), A ⊆ hits w (output u) ∧ A.card ≤ Fintype.card J ∧
    ∀ p ∈ hits w (output u), ∃ q ∈ A, ∃ i,
      reading (u i).eval p ≠ 0 ∧ reading (u i).eval q ≠ 0 := by
  classical
  let H := hits w (output u)
  have hit (p : ↥H) : ∃ i, reading (u i).eval p.val ≠ 0 := by
    have hn : reading (output u) p.val ≠ 0 := (mem_filter.mp p.property).2
    rw [reading,coords_output] at hn
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact ⟨i,hi⟩
  choose f hf using hit
  let U := univ.image f
  have exists_p (i : ↥U) : ∃ p, f p = i.val := by
    obtain ⟨p,_,hp⟩ := mem_image.mp i.property
    exact ⟨p,hp⟩
  choose a ha using exists_p
  let g (i : ↥U) := (a i).val
  refine ⟨univ.image g,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (a i).property
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ,Fintype.card_coe]
    exact card_le_univ _
  · intro p hp
    let x : ↥H := ⟨p,hp⟩
    let i : ↥U := ⟨f x,mem_image_of_mem _ (mem_univ _)⟩
    refine ⟨g i,mem_image_of_mem _ (mem_univ _),f x,hf x,?_⟩
    have he := hf (a i)
    rw [ha] at he
    exact he

omit [Fintype I] [DecidableEq I] in
theorem crossed_pairs {D A : Finset (Lab I)} {E : Finset (Query I)}
    (hd : ∀ p ∈ D, p ∉ A)
    (h : ∀ p ∈ D, ∃ q ∈ A, ∃ b, cross b p q ∈ E ∧ cross b q p ∈ E) :
    2 * D.card ≤ E.card := by
  choose q hq b hb using fun p : ↥D => h p.val p.property
  let f (x : Bool × ↥D) : ↥E :=
    if x.1 then ⟨cross (b x.2) x.2.val (q x.2),(hb x.2).1⟩
    else ⟨cross (b x.2) (q x.2) x.2.val,(hb x.2).2⟩
  have hn (x y : ↥D) : x.val ≠ q y := by
    intro he
    exact hd x.val x.property (he.symm ▸ hq y)
  have hi : Function.Injective f := by
    rintro ⟨c,x⟩ ⟨d,y⟩ he
    have hh := congrArg Subtype.val he
    cases c <;> cases d <;> simp only [f,Bool.false_eq_true,↓reduceIte] at hh
    · exact Prod.ext rfl (Subtype.ext (cross_identifies hh).2)
    · exact False.elim (hn y x (cross_identifies hh).1.symm)
    · exact False.elim (hn x y (cross_identifies hh).1)
    · exact Prod.ext rfl (Subtype.ext (cross_identifies hh).1)
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f hi

theorem collision_bound (w : I → I → I → I → K) (u : J → Term I K) (hn : NoCancel u) :
    2 * ((hits w (output u)).card - Fintype.card J) ≤ (extras w (output u)).card := by
  obtain ⟨A,ha,hcard,hrep⟩ := representatives w u
  let D := hits w (output u) \ A
  have hd (p : Lab I) (hp : p ∈ D) : p ∉ A := (mem_sdiff.mp hp).2
  have he (p : Lab I) (hp : p ∈ D) :
      ∃ q ∈ A, ∃ b, cross b p q ∈ extras w (output u) ∧ cross b q p ∈ extras w (output u) := by
    obtain ⟨q,hq,i,hi,hj⟩ := hrep p (mem_sdiff.mp hp).1
    have hne : p ≠ q := fun he => hd p hp (he.symm ▸ hq)
    have hprod := mul_ne_zero hi hj
    rw [term_cross] at hprod
    have hx {v z : Lab I} (hvz : v ≠ z) (ht : coords (u i).eval (cross (u i).isH v z) ≠ 0) :
        cross (u i).isH v z ∈ extras w (output u) := by
      have hy := hn i _ ht
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hy⟩
      exact ne_of_eq_of_ne (target_off w _ (off_cross _ hvz)) (Ne.symm hy)
    exact ⟨q,hq,(u i).isH,hx hne (left_ne_zero_of_mul hprod),
      hx (Ne.symm hne) (right_ne_zero_of_mul hprod)⟩
  have hh := crossed_pairs hd he
  unfold D at hh
  rw [card_sdiff_of_subset ha] at hh
  omega

theorem hamming_stability (w : I → I → I → I → K) (u : J → Term I K) (hn : NoCancel u) :
    (extras w (output u)).card ≤
      2 * ((errors (target w) (output u)).card - (countLabels w - Fintype.card J)) ∧
    (countLabels w - Fintype.card J) +
      Nat.dist (hits w (output u)).card (min (Fintype.card J) (countLabels w)) ≤
        (errors (target w) (output u)).card := by
  have h₁ := deletion_count w (output u)
  have h₂ := collision_bound w u hn
  have h₃ : (hits w (output u)).card ≤ countLabels w := card_le_card (hits_sub _ _)
  unfold Nat.dist
  omega

theorem hamming_optimal_iff (w : I → I → I → I → K) (u : J → Term I K) (hn : NoCancel u) :
    (errors (target w) (output u)).card = countLabels w - Fintype.card J ↔
    ∃ S : Finset (Lab I), S ⊆ liveSet w ∧ S.card = min (Fintype.card J) (countLabels w) ∧
      output u = target (trim w S) := by
  constructor
  · intro he
    have h₁ := deletion_count w (output u)
    have h₂ := (hamming_stability w u hn).1
    have hz : (extras w (output u)).card = 0 := by omega
    exact ⟨_,hits_sub w (output u),by omega,no_extras w (output u) hz⟩
  · rintro ⟨S,hs,hc,hout⟩
    rw [hout,trim_errors _ hs,hc]
    omega

end ATG
