import ATG.Factor
import ATG.Ring

/-!
# Strict exact lower bound

Two permutations of the four input sites give identity matrices.
At equality each block chooses only one orientation. The chosen columns
glue together to factor the large identity through the term index.
-/
namespace ATG
open Matrix

abbrev Lab (I : Type) := I × I × I × I
variable {I K J : Type} [Field K]

def qa (u : Lab I) : Site I := (u.2.1,u.2.2.1,u.2.2.2)
def qb (u : Lab I) : Site I := (u.1,u.2.2.1,u.2.2.2)
def qc (u : Lab I) : Site I := (u.1,u.2.1,u.2.2.2)
def qd (u : Lab I) : Site I := (u.1,u.2.2.1,u.2.1)

variable [DecidableEq I]
theorem perm_H (r s : Lab I) :
    target (fun _ _ _ _ => (1 : K)) (qa r) (qb r) (qc s) (qd s) =
      if r = s then 1 else 0 := by
  obtain ⟨a,b,c,j⟩ := r
  obtain ⟨a',b',c',j'⟩ := s
  simp [target, qa, qb, qc, qd, ← ite_and, eq_comm]
  split_ifs <;> simp_all

theorem perm_V (r s : Lab I) :
    target (fun _ _ _ _ => (1 : K)) (qa r) (qb s) (qc s) (qd r) =
      if r = s then 1 else 0 := by
  obtain ⟨a,b,c,j⟩ := r
  obtain ⟨a',b',c',j'⟩ := s
  simp [target, qa, qb, qc, qd, ← ite_and, and_assoc, eq_comm]
  split_ifs <;> simp_all

variable [Fintype I] [Fintype J] [Nontrivial I]

def usesH (t : J → Term I K) (s : Lab I) : Prop :=
  ∃ i j A, (t i).isH = true ∧ (t i).first A (s.1,s.2.2.1,j) ≠ 0

def rowFactor (t : J → Term I K) (r : Lab I) (i : J) : K :=
  if (t i).isH then (t i).first (qa r) (qb r)
  else (t i).first (qa r) (qd r)

noncomputable def colFactor (t : J → Term I K) (s : Lab I) (i : J) : K := by
  classical
  exact if usesH t s then
    if (t i).isH then (t i).second (qc s) (qd s) else 0
  else
    if (t i).isH then 0 else (t i).second (qc s) (qb s)

theorem saturation_forces_full (t : J → Term I K)
    (h : target (fun _ _ _ _ => (1 : K)) = output t)
    (hc : Fintype.card (Site I) = Fintype.card J) :
    Fintype.card (Lab I) ≤ Fintype.card J := by
  classical
  let L : Matrix (Lab I) J K := Matrix.of (rowFactor t)
  let R : Matrix J (Lab I) K := Matrix.of (fun i s => colFactor t s i)
  have hm : L * R = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hs : usesH t s
    · rw [← perm_H, h]
      simp only [output, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      obtain ⟨i,j,A,hi,hn⟩ := hs
      have he : usesH t s := ⟨i,j,A,hi,hn⟩
      cases ht : t k with
      | hor f g =>
        simp [L, R, colFactor, rowFactor, he, ht, Term.isH, Term.first, Term.second, Term.eval]
      | ver f g =>
        have hk : (t k).isH = false := by simp [ht, Term.isH]
        have hz := block_separation t h hc i k hi hk s.1 s.2.2.1 j s.2.1 A (qa r) hn
        rw [ht] at hz
        change f (qa r) (qd s) = 0 at hz
        simp [L, R, colFactor, rowFactor, he, ht, Term.isH, Term.first, Term.second,
          Term.eval, hz]
    · rw [← perm_V, h]
      simp only [output, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      cases ht : t k with
      | hor f g =>
        have hz : f (qa r) (qb s) = 0 := by
          by_contra hn
          apply hs
          exact ⟨k,s.2.2.2,qa r,by simp [ht, Term.isH],by rw [ht]; exact hn⟩
        simp [L, R, colFactor, rowFactor, hs, ht, Term.isH, Term.first, Term.second,
          Term.eval, hz]
      | ver f g =>
        simp [L, R, colFactor, rowFactor, hs, ht, Term.isH, Term.first, Term.second, Term.eval]
  have hr := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  rwa [hm, Matrix.rank_one] at hr

variable [AddCommGroup I]

theorem strict_cost (t : J → Term I K)
    (h : target (fun _ _ _ _ => (1 : K)) = output t) :
    Fintype.card I ^ 3 < Fintype.card J := by
  apply lt_of_le_of_ne (exact_cost t h)
  intro he
  have hc : Fintype.card (Site I) = Fintype.card J := by
    simpa [Site, Fintype.card_prod, pow_succ, mul_assoc] using he
  have hf := saturation_forces_full t h hc
  change Fintype.card (I × Site I) ≤ Fintype.card J at hf
  rw [← hc, Fintype.card_prod] at hf
  have hp := Nat.mul_lt_mul_of_pos_right (Fintype.one_lt_card (α := I))
    (Fintype.card_pos (α := Site I))
  rw [one_mul] at hp
  exact hp.not_ge hf

theorem strict_ring {L M : Type} [Fintype L] [Fintype M] (r : M → RingData I L K)
    (h : target (fun _ _ _ _ => (1 : K)) = network r) :
    Fintype.card I + 1 ≤ Fintype.card M := by
  rw [network_expand] at h
  have ht := strict_cost (terms r) h
  rw [Fintype.card_prod, Fintype.card_prod] at ht
  apply Nat.succ_le_of_lt
  by_contra! hle
  apply ht.not_ge
  convert Nat.mul_le_mul_right (Fintype.card I * Fintype.card I) hle using 1
  ring
end ATG
