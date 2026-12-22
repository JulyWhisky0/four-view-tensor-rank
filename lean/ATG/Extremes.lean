import ATG.Levels
import ATG.Balance

/-!
# Sharp Hamming endpoints for a prescribed number of hits
The set of intermediate levels may have holes. Both endpoints below are
attained with finite strong edges, and all nonnegative mixtures obey them.
-/
namespace ATG
open Finset Blend
variable {I : Type} [Fintype I] [DecidableEq I]

def Mask.levelsAt (m : Mask I) (M : Type) [Fintype M] (k : ℕ) : Set ℕ :=
  {e | ∃ (L : Type) (_ : Fintype L) (r : M → RingData I L ℝ), (∀ i, (r i).Nonneg) ∧
    m.errorEnergy (network r) =
      ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) ∧
    (hits m.weight (m.apply (network r))).card = k ∧ (m.mistakes r).card = e}

theorem Mask.level_extremes [Nonempty I] (m : Mask I) (M : Type) [Fintype M] [Nonempty M]
    (k : ℕ) (hk : Fintype.card M * Fintype.card I ^ 2 ≤ k)
    (hn : k ≤ countLabels (K := ℝ) m.weight) :
    let R := Fintype.card M * Fintype.card I ^ 2
    let N := countLabels (K := ℝ) m.weight
    IsLeast (m.levelsAt M k) (N - R + balanced R (k - R)) ∧
    IsGreatest (m.levelsAt M k) (N - R + penalty (k - R)) := by
  let R := Fintype.card M * Fintype.card I ^ 2
  let N := countLabels (K := ℝ) m.weight
  change R ≤ k at hk
  change k ≤ N at hn
  have hc : Fintype.card (Slots M I) = R := by simp [Slots,Fintype.card_prod,R,pow_two]
  have level (e : ℕ) : e ∈ m.levelsAt M k ↔ ∃ t : Slots M I → ℕ,
      (∑ i, t i) = k - R ∧ (∑ i, penalty (t i)) = e - (N - R) ∧ N - R ≤ e := by
    rw [Mask.levelsAt,Set.mem_ofPred_eq,m.level_iff M (hk.trans hn)]
    change (k ≤ N ∧ ∃ t : Slots M I → ℕ,
      k = R + (∑ i, t i) ∧ e + R = N + (∑ i, penalty (t i))) ↔ _
    constructor
    · rintro ⟨_,t,ht,he⟩
      exact ⟨t,by omega,by omega,by omega⟩
    · rintro ⟨t,ht,he,hne⟩
      exact ⟨hn,t,by omega,by omega⟩
  have hb := balanced_exists (Slots M I) (k-R)
  rw [hc] at hb
  obtain ⟨s,hs,hb'⟩ := hb
  obtain ⟨z,hz,hz'⟩ := concentrated_exists (Slots M I) (k-R)
  change IsLeast _ (N - R + balanced R (k - R)) ∧ IsGreatest _ (N - R + penalty (k - R))
  constructor
  · constructor
    · apply (level _).mpr
      exact ⟨s,hs,by omega,by omega⟩
    · intro e he
      obtain ⟨t,ht,hp,hl⟩ := (level _).mp he
      have hu := penalty_sum_lower t
      rw [hc,ht,hp] at hu
      omega
  · constructor
    · apply (level _).mpr
      exact ⟨z,hz,by omega,by omega⟩
    · intro e he
      obtain ⟨t,ht,hp,hl⟩ := (level _).mp he
      have hu := penalty_sum_upper univ t
      rw [ht,hp] at hu
      omega

def Mask.energyLevels (m : Mask I) (M : Type) [Fintype M] : Set ℕ :=
  {e | ∃ (L : Type) (_ : Fintype L) (r : M → RingData I L ℝ), (∀ i, (r i).Nonneg) ∧
    m.errorEnergy (network r) =
      ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) ∧
    (m.mistakes r).card = e}

theorem Mask.worst [Nonempty I] (m : Mask I) (M : Type) [Fintype M] [Nonempty M]
    (hn : Fintype.card M * Fintype.card I ^ 2 < countLabels (K := ℝ) m.weight) :
    IsGreatest (m.energyLevels M)
      ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 + 1) ^ 2) := by
  let R := Fintype.card M * Fintype.card I ^ 2
  let N := countLabels (K := ℝ) m.weight
  change R < N at hn
  change IsGreatest _ ((N - R + 1) ^ 2)
  have he : (N - R + 1)^2 = N - R + penalty (N - R) := by
    have hh : N - R ≠ 0 := by omega
    rw [penalty,ite_eq_right hh]
    ring
  rw [he]
  constructor
  · obtain ⟨L,hL,r,hr,hf,_,hc⟩ := (m.level_extremes M N hn.le le_rfl).2.1
    exact ⟨L,hL,r,hr,hf,hc⟩
  · rintro e ⟨L,hL,r,hr,hf,hc⟩
    let k := (hits m.weight (m.apply (network r))).card
    have hk : e ∈ m.levelsAt M k := ⟨L,hL,r,hr,hf,rfl,hc⟩
    obtain ⟨hl,t,ht,_⟩ := (m.level_iff M hn.le k e).mp hk
    have hrk : R ≤ k := ht.symm ▸ Nat.le_add_right R _
    exact ((m.level_extremes M k hrk hl).2.2 hk).trans
      (Nat.add_le_add_left (penalty_mono (Nat.sub_le_sub_right hl R)) _)

end ATG
