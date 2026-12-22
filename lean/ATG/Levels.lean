import ATG.Capacity
import ATG.PatchRoute
import ATG.Allocate

/-!
# Complete discrete spectrum on the squared-error minimum

Keep track of the number of nonzero true readings as well as the Hamming
loss. Each slot receives e extra labels and costs penalty e. Every allowed
list is realized in any prescribed directions with at most |I|^4 strong states.
-/
namespace ATG
open Finset Blend
variable {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [Fintype J]

theorem Tight.levels {w : I → I → I → I → ℝ} {τ : ℝ} {u : J → Term I ℝ}
    (h : Tight w τ u) :
    (hits w (output u)).card ≤ countLabels w ∧ ∃ t : J → ℕ,
      (hits w (output u)).card = Fintype.card J + ∑ i, t i ∧
      (errors (target w) (output u)).card + Fintype.card J =
        countLabels w + ∑ i, penalty (t i) := by
  refine ⟨h.hit_bounds.2.1,fun i => (blockLabels (u i)).card - 1,?_,?_⟩
  · rw [h.hit_count,← show ∑ _i : J, 1 = Fintype.card J by simp,← sum_add_distrib]
    exact sum_congr rfl fun i _ => (Nat.add_sub_of_le (h.nonempty i)).symm
  · rw [h.error_count]
    exact congrArg (countLabels w + ·) (sum_congr rfl fun i _ => (surcharge_bounds _ (h.nonempty i)).2)

theorem Mask.realize_levels (m : Mask I) (o : M → Bool) (t : Slots M I → ℕ)
    (ht : Fintype.card M * Fintype.card I ^ 2 + (∑ i, t i) ≤ countLabels (K := ℝ) m.weight) :
    ∃ r : M → RingData I (Lab I) ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = o i) ∧
      m.errorEnergy (network r) =
        ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) ∧
      (hits m.weight (m.apply (network r))).card =
        Fintype.card M * Fintype.card I ^ 2 + ∑ i, t i ∧
      (m.mistakes r).card + Fintype.card M * Fintype.card I ^ 2 =
        countLabels (K := ℝ) m.weight + ∑ i, penalty (t i) := by
  let n (i : Slots M I) := 1 + t i
  have hn (i : Slots M I) : 0 < n i := Nat.add_pos_left zero_lt_one _
  have hr : Fintype.card (Slots M I) = Fintype.card M * Fintype.card I ^ 2 := by
    unfold Slots
    rw [Fintype.card_prod,Fintype.card_prod,pow_two]
  have hc : (∑ i, n i) = Fintype.card M * Fintype.card I ^ 2 + ∑ i, t i := by
    simp only [n,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,hr]
  obtain ⟨f,hf,hsize⟩ := Patch.uniform m (fun i : Slots M I => o i.1) n hn (hc.le.trans ht)
  let r := Patch.ringOf o f
  have h := hf.tight (fun i : Slots M I => o i.1)
  have hw (p : Lab I) : 0 ≤ labelWeight (K := ℝ) m.weight p := by
    rcases m.weight_binary p with h|h <;> simp [h]
  have he := (equality_iff hw zero_lt_one (hf.positive (fun i : Slots M I => o i.1))).mpr h
  rw [m.clipped,hr,one_pow,mul_one] at he
  refine ⟨r,hf.route_nonneg o,?_⟩
  rw [(m.losses r).2,(m.losses r).1]
  unfold r
  rw [hf.realize o,hf.fixed,Nat.cast_sub (by omega),h.hit_count,← hr,h.error_count]
  refine ⟨by rw [hr]; linarith only [he],?_,?_⟩
  · rw [hr,← hc]
    exact sum_congr rfl fun i _ => hsize i
  · apply congrArg (countLabels (K := ℝ) m.weight + ·)
    refine sum_congr rfl fun i _ => ?_
    rw [hsize,(surcharge_bounds _ (hn i)).2]
    simp [n]

theorem Mask.level_iff (m : Mask I) (M : Type) [Fintype M]
    (hn : Fintype.card M * Fintype.card I ^ 2 ≤ countLabels (K := ℝ) m.weight) (k e : ℕ) :
    (∃ (L : Type) (_ : Fintype L) (r : M → RingData I L ℝ), (∀ i, (r i).Nonneg) ∧
      m.errorEnergy (network r) =
        ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) ∧
      (hits m.weight (m.apply (network r))).card = k ∧ (m.mistakes r).card = e) ↔
      k ≤ countLabels (K := ℝ) m.weight ∧ ∃ t : Slots M I → ℕ,
        k = Fintype.card M * Fintype.card I ^ 2 + ∑ i, t i ∧
        e + Fintype.card M * Fintype.card I ^ 2 =
          countLabels (K := ℝ) m.weight + ∑ i, penalty (t i) := by
  constructor
  · rintro ⟨L,hl,r,hr,hf,rfl,rfl⟩
    have h := ((m.tight_iff hr hn).mp hf).levels
    rw [(m.losses r).1,m.apply_network,network_expand (fun i => m.erase (r i))]
    rw [Fintype.card_prod,Fintype.card_prod,← pow_two] at h
    exact h
  · rintro ⟨hk,t,ht,he⟩
    obtain ⟨r,hr,hf,hits',herr⟩ := m.realize_levels (fun _ => true) t (ht ▸ hk)
    exact ⟨Lab I,inferInstance,r,fun i => (hr i).1,hf,hits'.trans ht.symm,
      Nat.add_right_cancel (herr.trans he.symm)⟩

end ATG
