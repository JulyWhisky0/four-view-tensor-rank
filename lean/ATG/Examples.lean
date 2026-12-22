import ATG.Strict
import ATG.Packing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-! Numerical corollaries. The observed count is an explicit premise.
No enumeration of the 34^12 entries is used in Lean.
-/
namespace ATG

theorem ring34 {K M L : Type} [Field K] [Fintype M] [Fintype L]
    (r : M → RingData (ZMod 34) L K)
    (h : target (fun _ _ _ _ => (1 : K)) = network r) :
    35 ≤ Fintype.card M := by
  have : Fact (1 < (34 : ℕ)) := ⟨by decide⟩
  have ht := strict_ring r h
  rw [ZMod.card] at ht
  exact ht

theorem binary34 {L : Type} [Fintype L]
    (r : Fin 34 → RingData (ZMod 34) L (ZMod 2)) :
    target (fun _ _ _ _ => (1 : ZMod 2)) ≠ network r := by
  intro h
  have ht := ring34 r h
  rw [Fintype.card_fin] at ht
  exact (by decide : ¬ 35 ≤ 34) ht

theorem errors34 {K L : Type} [Field K] [DecidableEq K] [Fintype L]
    (m : Mask (ZMod 34)) (r : Fin 2 → RingData (ZMod 34) L K)
    (obs : countLabels (K := K) m.weight = 1333922) :
    1255314 ≤ (m.mistakes r).card := by
  have ht := masked_ring m r
  rw [obs, Fintype.card_fin, ZMod.card] at ht
  norm_num at ht
  omega

theorem noTwoAtFour {K L : Type} [Field K] [Fintype L]
    (r : Fin 2 → RingData (ZMod 4) L K) :
    target (fun _ _ _ _ => (1 : K)) ≠ network r := by
  have : Fact (1 < (4 : ℕ)) := ⟨by decide⟩
  intro h
  have ht := strict_ring r h
  rw [ZMod.card, Fintype.card_fin] at ht
  exact (by decide : ¬ 5 ≤ 2) ht

theorem nonnegative34 (K M : Type) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype M] :
    (∃ r : M → RingData (ZMod 34) (ZMod 34 × ZMod 34) K, (∀ i, (r i).Nonneg) ∧
      target (fun _ _ _ _ => (1 : K)) = network r) ↔ 1156 ≤ Fintype.card M := by
  rw [nonnegative_full_iff, ZMod.card]
  norm_num

theorem masked_nonnegative34 {K M : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype M] (m : Mask (ZMod 34)) (obs : countLabels (K := K) m.weight = 1333922) :
    (∃ r : M → RingData (ZMod 34) (ZMod 34 × ZMod 34) K, (∀ i, (r i).Nonneg) ∧
      target m.weight = network r) ↔ 1154 ≤ Fintype.card M := by
  have hw (p : Lab (ZMod 34)) : 0 ≤ labelWeight (K := K) m.weight p := by
    unfold labelWeight Mask.weight
    split <;> simp
  rw [nonnegative_iff _ hw, obs, ZMod.card]
  norm_num
  omega

end ATG
