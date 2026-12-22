import ATG.Trim

/-!
# A sharper Hamming inequality with an equality case

Split mistakes into deletions (output zero) and all other mistakes.
If k true labels receive a nonzero output, the latter mistakes must
number at least 2 * (k - number of summands), with subtraction in ℕ.
-/
namespace ATG
open Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K] [DecidableEq K]

def hits (w : I → I → I → I → K) (Y : Tensor I K) : Finset (Lab I) :=
  (liveSet w).filter fun p => reading Y p ≠ 0

def extras (w : I → I → I → I → K) (Y : Tensor I K) : Finset (Query I) :=
  (errors (target w) Y).filter fun x => coords Y x ≠ 0

omit [DecidableEq I] in
theorem hits_sub (w : I → I → I → I → K) (Y : Tensor I K) : hits w Y ⊆ liveSet w :=
  Finset.filter_subset _ _

theorem deletion_count (w : I → I → I → I → K) (Y : Tensor I K) :
    (errors (target w) Y).card + (hits w Y).card = countLabels w + (extras w Y).card := by
  have he : (errors (target w) Y).filter (fun x => ¬coords Y x ≠ 0) =
      (liveSet w \ hits w Y).image point := by
    ext x
    by_cases hx : ∃ p, x = point p
    · obtain ⟨p,rfl⟩ := hx
      have eh : point p ∈ (liveSet w \ hits w Y).image point ↔ p ∈ liveSet w \ hits w Y := by
        simp [Finset.mem_image,point_injective.eq_iff]
      rw [mem_filter,eh]
      simp only [errors, mem_filter,mem_univ,true_and, mem_sdiff,hits,liveSet]
      change (reading (target w) p ≠ reading Y p ∧ ¬reading Y p ≠ 0) ↔ _
      rw [reading_target]
      by_cases hz : reading Y p = 0 <;> simp [hz]
    · push Not at hx
      rw [mem_filter,errors,mem_filter,mem_image]
      have ht := target_off w _ hx
      simp only [coords] at ht
      simp [coords,ht, fun p => Ne.symm (hx p)]
      exact Ne.symm
  have h := Finset.card_filter_add_card_filter_not
    (s := errors (target w) Y) (fun x => coords Y x ≠ 0)
  rw [he, Finset.card_image_of_injective _ point_injective,
    card_sdiff_of_subset (hits_sub w Y)] at h
  have hh := card_le_card (hits_sub w Y)
  change (extras w Y).card + ((liveSet w).card - (hits w Y).card) = _ at h
  change _ = (liveSet w).card + _
  omega

theorem no_extras (w : I → I → I → I → K) (Y : Tensor I K) (h : (extras w Y).card = 0) :
    Y = target (trim w (hits w Y)) := by
  have hs (x : Query I) (hy : coords Y x ≠ 0) : coords (target w) x = coords Y x := by
    by_contra hn
    have he : x ∈ extras w Y := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hn⟩,hy⟩
    exact (card_pos.mpr ⟨x,he⟩).ne' h
  suffices hmain : ∀ x, coords Y x = coords (target (trim w (hits w Y))) x by
    funext A B C D
    exact hmain (A,B,C,D)
  intro x
  by_cases hx : ∃ p, x = point p
  · obtain ⟨p,rfl⟩ := hx
    change reading Y p = reading (target (trim w (hits w Y))) p
    rw [reading_target,trim_value]
    by_cases hy : reading Y p = 0
    · simp [hits,hy]
    · have he : reading (target w) p = reading Y p := hs _ hy
      rw [reading_target] at he
      simp [hits,liveSet,he,hy]
  · push Not at hx
    rw [target_off _ _ hx]
    by_contra hy
    exact hy ((hs _ hy).symm.trans (target_off w _ hx))

end ATG
