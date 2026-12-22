import ATG.Collision
import ATG.MaskedOpt
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card

/-!
# Classifying and counting optimal effective outputs

Networks differing only on invalid queries are identified by zeroing
those queries first. Count tensors, not parameters. The strong-edge
alphabet in the definition may be any finite type.
-/
namespace ATG
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def Mask.winners (m : Mask I) (M : Type) [Fintype M] : Set (Tensor I ℝ) :=
  {Y | ∃ (L : Type) (_ : Fintype L) (r : M → RingData I L ℝ), (∀ i, (r i).Nonneg) ∧
    Y = m.apply (network r) ∧
    (m.mistakes r).card = countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2}

noncomputable def Mask.kept (m : Mask I) (M : Type) [Fintype M] : ℕ :=
  min (Fintype.card M * Fintype.card I ^ 2) (countLabels (K := ℝ) m.weight)

variable {M : Type} [Fintype M]

theorem Mask.winners_iff (m : Mask I) (Y : Tensor I ℝ) :
    Y ∈ m.winners M ↔ ∃ S ⊆ liveSet (K := ℝ) m.weight,
      S.card = m.kept M ∧ Y = target (trim m.weight S) := by
  constructor
  · rintro ⟨L,hl,r,hr,rfl,hc⟩
    rw [(m.losses r).1,m.apply_network,network_expand] at hc
    rw [m.apply_network,network_expand]
    let r' := fun i => m.erase (r i)
    have hn i : (r' i).Nonneg := m.erase_nonneg _ (hr i)
    have h := hamming_optimal_iff m.weight (terms r') (nonneg_terms r' hn).noCancel
    rw [Fintype.card_prod, Fintype.card_prod, ← pow_two] at h
    exact h.mp hc
  · rintro ⟨S,hsub,hcard,rfl⟩
    have hw (p : Lab I) : 0 ≤ labelWeight (trim (K := ℝ) m.weight S) p := by
      rw [trim_value]
      rcases m.weight_binary p with h|h <;> split <;> simp [h]
    have hc : countLabels (trim (K := ℝ) m.weight S) ≤ Fintype.card M * Fintype.card I ^ 2 :=
      (trim_count _ hsub).le.trans (hcard.le.trans (min_le_left _ _))
    obtain ⟨r,hr,h⟩ := (nonnegative_iff (M := M) _ hw).mpr hc
    refine ⟨I × I,inferInstance,r,hr,?_,?_⟩
    · rw [← h,m.trim_fixed]
    · rw [(m.losses r).1,← h,m.trim_fixed,trim_errors _ hsub,hcard,Mask.kept]
      omega

theorem Mask.winner_energy (m : Mask I) {Y : Tensor I ℝ} (hy : Y ∈ m.winners M) :
    energy (target m.weight - Y) =
      ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) := by
  obtain ⟨S,hsub,hsize,rfl⟩ := (m.winners_iff _).mp hy
  rw [m.trim_loss,trim_errors _ hsub,hsize,Mask.kept]
  congr 1
  omega

theorem trim_injective (w : I → I → I → I → ℝ) {S T : Finset (Lab I)}
    (hs : S ⊆ liveSet w) (ht : T ⊆ liveSet w)
    (h : target (trim w S) = target (trim w T)) : S = T := by
  ext p
  have hh := congrArg (fun Y => reading Y p) h
  simp only [reading_target,trim_value] at hh
  constructor
  · intro hp
    by_contra hq
    rw [ite_eq_left hp, ite_eq_right hq] at hh
    exact (mem_filter.mp (hs hp)).2 hh
  · intro hq
    by_contra hp
    rw [ite_eq_right hp, ite_eq_left hq] at hh
    exact (mem_filter.mp (ht hq)).2 hh.symm

theorem Mask.winner_count (m : Mask I) (M : Type) [Fintype M] :
    (m.winners M).ncard = Nat.choose (countLabels (K := ℝ) m.weight) (m.kept M) := by
  classical
  let P := (liveSet (K := ℝ) m.weight).powersetCard (m.kept M)
  let f := fun S => target (trim (K := ℝ) m.weight S)
  have he : m.winners M = (↑(P.image f) : Set (Tensor I ℝ)) := by
    ext Y
    rw [m.winners_iff,Finset.mem_coe,mem_image]
    simp only [P,mem_powersetCard,f]
    constructor
    · rintro ⟨S,hs,hc,hy⟩
      exact ⟨S,⟨hs,hc⟩,hy.symm⟩
    · rintro ⟨S,⟨hs,hc⟩,hy⟩
      exact ⟨S,hs,hc,hy.symm⟩
  have hi : Set.InjOn f (↑P : Set (Finset (Lab I))) := by
    intro S hs T ht hh
    exact trim_injective _ (mem_powersetCard.mp hs).1 (mem_powersetCard.mp ht).1 hh
  rw [he, Set.ncard_coe_finset,Finset.card_image_iff.mpr hi]
  exact Finset.card_powersetCard _ _

end ATG
