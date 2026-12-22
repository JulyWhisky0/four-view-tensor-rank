import ATG.Route

/-!
# Exact capacity in the absence of cancellation

When local coefficients are nonnegative, the number of available slots
is the entire criterion for an arbitrary nonnegative weight function.
-/
namespace ATG
open Finset
variable {I K M : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]

abbrev Live (w : I → I → I → I → K) := {p : Lab I // labelWeight w p ≠ 0}

theorem decompose_target (w : I → I → I → I → K) :
    target w = ∑ p : Live w, atom w (some p.val) := by
  funext A B C D
  simp only [Finset.sum_apply]
  by_cases h : target w A B C D = 0
  · rw [h]
    symm
    apply Finset.sum_eq_zero
    intro p _
    have hn : ¬aligned p.val A B C D := by
      rintro ⟨rfl,rfl,rfl,rfl⟩
      rw [at_label] at h
      exact p.property h
    simp [atom, hn]
  · obtain ⟨p,hp,hpos⟩ := target_aligned w h
    let k : Live w := ⟨p,hpos⟩
    rw [Finset.sum_eq_single k]
    · have he : target w A B C D = labelWeight w p := by
        obtain ⟨rfl,rfl,rfl,rfl⟩ := hp
        exact at_label _ _
      rw [he]
      simp [atom,k,hp]
    · intro j _ hj
      have hh : ¬aligned j.val A B C D := fun e => hj (Subtype.ext (aligned_unique e hp))
      simp [atom,hh]
    · simp

variable [Fintype M]

theorem packing (w : I → I → I → I → K)
    (hc : countLabels w ≤ Fintype.card M * Fintype.card I ^ 2) :
    ∃ f : M → I × I → Option (Lab I),
      target w = network (fun i => route w (f i)) := by
  classical
  have hh : Fintype.card (Live w) ≤ Fintype.card (M × I × I) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_subtype]
    rw [pow_two] at hc
    exact hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hh
  let g : M × I × I → Option (Lab I) :=
    Function.extend e (fun p => some p.val) (fun _ => none)
  let h : Live w → Tensor I K := fun p => atom w (some p.val)
  have he (k : M × I × I) : atom w (g k) = Function.extend e h 0 k := by
    by_cases hs : ∃ p, e p = k
    · obtain ⟨p,rfl⟩ := hs
      simp only [g, e.injective.extend_apply, h]
    · simp only [g, Function.extend_apply' _ _ _ hs]
      rfl
  refine ⟨fun i p => g (i,p), ?_⟩
  have hsum := Finset.sum_extend_zero_of_injective (t := Finset.univ) h e.injective
    (fun i => Finset.mem_univ _)
  rw [Fintype.sum_prod_type] at hsum
  unfold network
  simp_rw [route_eval, he]
  exact (decompose_target w).trans hsum.symm

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem nonnegative_iff (w : I → I → I → I → K) (hw : ∀ p, 0 ≤ labelWeight w p) :
    (∃ r : M → RingData I (I × I) K, (∀ i, (r i).Nonneg) ∧ target w = network r) ↔
      countLabels w ≤ Fintype.card M * Fintype.card I ^ 2 := by
  constructor
  · rintro ⟨r,hr,h⟩
    exact nonneg_cost _ r h hr
  · intro hc
    obtain ⟨f,hf⟩ := packing (M := M) w hc
    exact ⟨fun i => route w (f i), fun i => route_nonneg w (f i) hw,hf⟩

theorem nonnegative_full_iff (I K M : Type) [Fintype I] [DecidableEq I]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype M] :
    (∃ r : M → RingData I (I × I) K, (∀ i, (r i).Nonneg) ∧
      target (fun _ _ _ _ => (1 : K)) = network r) ↔
      Fintype.card I ^ 2 ≤ Fintype.card M := by
  classical
  constructor
  · rintro ⟨r,hr,h⟩
    exact nonneg_full _ h hr
  · intro hc
    apply (nonnegative_iff _ (fun _ => zero_le_one)).mpr
    simp [countLabels, Fintype.card_prod]
    convert Nat.mul_le_mul_right (Fintype.card I ^ 2) hc using 1
    ring
end ATG
