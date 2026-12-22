import ATG.Opposite
import ATG.MaskedOpt

/-!
# A capacity obstruction for nonnegative optimal approximations
At least d strong states are necessary for attaining the global
squared-error bound in the nonsaturated case. With exactly d, every
such optimum is Hamming optimal too.
-/
namespace ATG
open Finset
variable {I L M : Type} [Fintype I] [DecidableEq I] [Fintype L] [Fintype M]
    {w : I → I → I → I → ℝ} {τ : ℝ} {r : M → RingData I L ℝ}

theorem Tight.capacity [Nonempty M] (h : Tight w τ (terms r)) (hr : ∀ m, (r m).Nonneg) :
    Fintype.card I ≤ Fintype.card L ∧
      ((errors (target w) (network r)).card =
          countLabels w - Fintype.card M * Fintype.card I ^ 2 ∨
        (Fintype.card I < Fintype.card L ∧
          countLabels w - Fintype.card M * Fintype.card I ^ 2 + 3 ≤
            (errors (target w) (network r)).card)) := by
  have hh := h.hit_bounds
  have ha := h.address_bound hr
  have hg := h.gap
  rw [network_expand]
  rw [Fintype.card_prod,Fintype.card_prod,← pow_two] at hh hg
  have hl : Fintype.card I ≤ Fintype.card L := by
    by_contra! hn
    have hc := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)) (Fintype.card_pos (α := M))
    omega
  refine ⟨hl,?_⟩
  rcases hg with he|he
  · exact Or.inl he
  · right
    refine ⟨lt_of_le_of_ne hl ?_,he⟩
    intro hz
    rw [← hz] at ha
    have hs := le_antisymm ha hh.1
    rw [hs,Nat.sub_self,penalty,ite_eq_left rfl] at hh
    omega

theorem Mask.tight_iff (m : Mask I) (hr : ∀ i, (r i).Nonneg)
    (hn : Fintype.card M * Fintype.card I ^ 2 ≤ countLabels (K := ℝ) m.weight) :
    m.errorEnergy (network r) =
      ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) ↔
    Tight m.weight 1 (terms fun i => m.erase (r i)) := by
  have hw (p : Lab I) : 0 ≤ labelWeight (K := ℝ) m.weight p := by
    rcases m.weight_binary p with h|h <;> simp [h]
  have hu := nonneg_terms (fun i => m.erase (r i)) (fun i => m.erase_nonneg _ (hr i))
  rw [← equality_iff hw zero_lt_one hu,m.clipped,one_pow,mul_one,
    Fintype.card_prod,Fintype.card_prod,← pow_two,(m.losses r).2,m.apply_network,
    network_expand (fun i => m.erase (r i)),Nat.cast_sub hn]
  constructor <;> intro he <;> linarith only [he]

theorem Mask.capacity [Nonempty M] (m : Mask I) (hr : ∀ i, (r i).Nonneg)
    (hn : Fintype.card M * Fintype.card I ^ 2 ≤ countLabels (K := ℝ) m.weight)
    (hf : m.errorEnergy (network r) =
      ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ)) :
    Fintype.card I ≤ Fintype.card L ∧
      ((m.mistakes r).card = countLabels (K := ℝ) m.weight -
          Fintype.card M * Fintype.card I ^ 2 ∨
        (Fintype.card I < Fintype.card L ∧
          countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 + 3 ≤
            (m.mistakes r).card)) := by
  have h := (m.tight_iff hr hn).mp hf
  rw [(m.losses r).1,m.apply_network]
  exact h.capacity (fun i => m.erase_nonneg _ (hr i))

end ATG
