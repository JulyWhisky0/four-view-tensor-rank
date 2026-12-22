import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic

/-!
# Selecting the largest entries, allowing ties and empty supports

The threshold is zero if all active entries fit. Otherwise every
selected entry is at least the threshold, every other entry at most it.
-/
namespace ATG
open Finset
variable {U : Type}

theorem choose_largest (g : U → ℝ) (hg : ∀ p, 0 ≤ g p) (s : Finset U) (R : ℕ) :
    ∃ S : Finset U, ∃ τ : ℝ, S ⊆ s ∧ S.card = min R s.card ∧
      0 ≤ τ ∧ (s.card ≤ R → τ = 0) ∧
      (∀ p ∈ S, τ ≤ g p) ∧ (∀ p ∈ s, p ∉ S → g p ≤ τ) := by
  classical
  induction R generalizing s with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅,0,by simp⟩
    obtain ⟨m,_,hm⟩ := s.exists_max_image g hne
    refine ⟨∅,g m,empty_subset _,by simp,hg _,?_,by simp,fun p hp _ => hm p hp⟩
    exact fun h => False.elim (hne.card_pos.not_ge h)
  | succ R ih =>
    rcases s.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅,0,by simp⟩
    obtain ⟨m,hmem,hm⟩ := s.exists_max_image g hne
    obtain ⟨S,τ,hsub,hcard,hτ,hzero,hin,hout⟩ := ih (s.erase m)
    have hn : m ∉ S := fun h => (mem_erase.mp (hsub h)).1 rfl
    rw [card_erase_of_mem hmem] at hcard hzero
    refine ⟨insert m S,min τ (g m),insert_subset hmem (hsub.trans (erase_subset _ _)), ?_,
      le_min hτ (hg _),?_,?_,?_⟩
    · rw [card_insert_of_notMem hn]
      have hp := hne.card_pos
      omega
    · intro h
      rw [hzero (by omega), min_eq_left (hg _)]
    · intro p hp
      rcases mem_insert.mp hp with rfl|h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hin p h)
    · intro p hp hn'
      rw [mem_insert, not_or] at hn'
      exact le_min (hout p (mem_erase.mpr ⟨hn'.1,hp⟩) hn'.2) (hm p hp)

end ATG
