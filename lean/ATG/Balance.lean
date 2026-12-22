import ATG.Penalty

/-!
# Exact extremal integer costs
Spread e extra labels as evenly as possible over the slots to minimize
the surcharge. Concentrate them on one slot to maximize it.
-/
namespace ATG
open Finset
variable {J : Type}

def slope (a : ℕ) : ℕ := if a = 0 then 3 else 2*a + 2

def balanced (r e : ℕ) : ℕ := r * penalty (e / r) + (e % r) * slope (e / r)

theorem penalty_step (a : ℕ) : penalty (a + 1) = penalty a + slope a := by
  by_cases ha : a = 0
  · subst a
    decide
  simp only [penalty,slope,ite_eq_right ha,ite_eq_right (Nat.succ_ne_zero a)]
  ring

theorem penalty_tangent (a t : ℕ) : penalty a + t * slope a ≤ penalty t + a * slope a := by
  rcases a with _|a
  · simpa [penalty,slope,mul_comm] using (surcharge_bounds (t+1) (by omega)).1.trans
      (surcharge_bounds (t+1) (by omega)).2.le
  rcases t with _|t
  · simp [penalty,slope]
    nlinarith
  simp only [penalty,slope,ite_eq_right (Nat.succ_ne_zero a),ite_eq_right (Nat.succ_ne_zero t)]
  by_cases h : t ≤ a
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ t by omega)
    nlinarith

theorem penalty_sum_upper (s : Finset J) (t : J → ℕ) :
    (∑ i ∈ s, penalty (t i)) ≤ penalty (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [penalty]
  | @insert i s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (Nat.add_le_add_left ih _).trans (penalty_super _ _)

theorem penalty_mono : Monotone penalty := by
  intro a b h
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_add_right _ _).trans (penalty_super a c)

variable [Fintype J]

theorem penalty_sum_lower (t : J → ℕ) :
    balanced (Fintype.card J) (∑ i, t i) ≤ ∑ i, penalty (t i) := by
  let r := Fintype.card J
  let e := ∑ i, t i
  let a := e / r
  let b := e % r
  have hd : e = b + r * a := (Nat.mod_add_div e r).symm
  have hh := sum_le_sum (s := univ) (fun i _ => penalty_tangent a (t i))
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
    smul_eq_mul,smul_eq_mul,← sum_mul] at hh
  change r * penalty a + e * slope a ≤ (∑ i, penalty (t i)) + r * (a * slope a) at hh
  rw [hd,add_mul,mul_assoc,← add_assoc] at hh
  exact Nat.le_of_add_le_add_right hh

theorem balanced_exists (J : Type) [Fintype J] [Nonempty J] (e : ℕ) :
    ∃ t : J → ℕ, (∑ i, t i) = e ∧ (∑ i, penalty (t i)) = balanced (Fintype.card J) e := by
  classical
  let r := Fintype.card J
  let a := e / r
  let b := e % r
  have hb : b ≤ (univ : Finset J).card := by
    rw [card_univ]
    exact (Nat.mod_lt e (Fintype.card_pos (α := J))).le
  obtain ⟨S,_,hc⟩ := exists_subset_card_eq hb
  let t (i : J) := a + if i ∈ S then 1 else 0
  have hs (v : ℕ) : (∑ i : J, if i ∈ S then v else 0) = b * v := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul]
  have hp (i : J) : penalty (t i) = penalty a + if i ∈ S then slope a else 0 := by
    by_cases hi : i ∈ S <;> simp [t,hi,penalty_step]
  refine ⟨t,?_,?_⟩
  · unfold t
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,hs,mul_one,add_comm]
    exact Nat.mod_add_div e r
  · simp_rw [hp]
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,hs]
    rfl

theorem concentrated_exists (J : Type) [Fintype J] [Nonempty J] (e : ℕ) :
    ∃ t : J → ℕ, (∑ i, t i) = e ∧ (∑ i, penalty (t i)) = penalty e := by
  classical
  let j := Classical.arbitrary J
  let t (i : J) := if i = j then e else 0
  have hp (i : J) : penalty (t i) = if i = j then penalty e else 0 := by
    by_cases hi : i = j <;> simp [t,hi,penalty]
  exact ⟨t,by simp [t],by simp_rw [hp]; simp⟩

end ATG
