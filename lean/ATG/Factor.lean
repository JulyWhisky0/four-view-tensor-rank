import ATG.Generic
import ATG.Hamming

/-!
# From a two-cut decomposition to block separation

We lift the decomposition to the generic field by a ring homomorphism.
The A variables are independent. The C variables are either the diagonal
selector or one matrix unit. No statement assumes that K is infinite.
-/
namespace ATG
open Matrix
open scoped BigOperators

variable {I J K F : Type} [Field K] [Field F]

def Term.isH : Term I K → Bool
  | .hor .. => true
  | .ver .. => false

def Term.first : Term I K → Site I → Site I → K
  | .hor f _ => f
  | .ver f _ => f

def Term.second : Term I K → Site I → Site I → K
  | .hor _ g => g
  | .ver _ g => g

variable [Fintype I] [Fintype J]

def pair (φ : K →+* F) (x : Site I → F) (f : Site I → Site I → K)
    (p : Site I) : F := ∑ i, x i * φ (f i p)

def left (φ : K →+* F) (x z : Site I → F) (t : J → Term I K) :
    Matrix (Site I) J F := Matrix.of fun p i =>
  (if (t i).isH then pair φ x (t i).first p else pair φ z (t i).second p) /
    x (p.2.2,p.2.1,p.2.2)

def right (φ : K →+* F) (x z : Site I → F) (t : J → Term I K) :
    Matrix J (Site I) F := Matrix.of fun i p =>
  if (t i).isH then pair φ z (t i).second p else pair φ x (t i).first p

omit [Fintype J] in
theorem term_factor (φ : K →+* F) (x z : Site I → F) (t : J → Term I K)
    (B D : Site I) (i : J) :
    left φ x z t B i * right φ x z t i D =
    (∑ A, ∑ C, x A * z C * φ ((t i).eval A B C D)) / x (B.2.2,B.2.1,B.2.2) := by
  simp only [left, right, Matrix.of_apply]
  rw [div_mul_eq_mul_div]
  congr 1
  cases t i with
  | hor f g =>
    simp only [Term.isH, Term.first, Term.second, ↓reduceIte, pair,
      Term.eval, Finset.sum_mul, Finset.mul_sum, map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | ver f g =>
    rw [mul_comm]
    simp only [Term.isH, Term.first, Term.second, Bool.false_eq_true, ↓reduceIte,
      pair, Term.eval, Finset.sum_mul, Finset.mul_sum, map_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq I]

theorem factored (φ : K →+* F) (x z : Site I → F) (t : J → Term I K)
    (h : target (fun _ _ _ _ => (1 : K)) = output t)
    (a c u a' c' v : I) :
    (left φ x z t * right φ x z t) (a,c,u) (a',c',v) =
    if a = a' ∧ c = c' then weight x u v c * z (a,v,u) else 0 := by
  have hs : (∑ i, ∑ A, ∑ C, x A * z C * φ ((t i).eval A (a,c,u) C (a',c',v))) =
      ∑ A, ∑ C, x A * z C * φ (target (fun _ _ _ _ => (1 : K)) A (a,c,u) C (a',c',v)) := by
    rw [h]
    simp only [output, Finset.sum_apply, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [Matrix.mul_apply]
  simp_rw [term_factor]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hs, ← div_eq_mul_inv]
  by_cases he : a = a' ∧ c = c'
  · simp [target, he, apply_ite φ, mul_ite, weight, div_mul_eq_mul_div]
  · simp [target, he]

def diagInput (I F : Type) [DecidableEq I] [Field F] (p : Site I) : F :=
  if p.2.1 = p.2.2 then 1 else 0

theorem normalized (φ : K →+* F) {x : Site I → F} (hx : Separates x)
    (t : J → Term I K) (h : target (fun _ _ _ _ => (1 : K)) = output t) :
    left φ x (diagInput I F) t * right φ x (diagInput I F) t = 1 := by
  ext ⟨a,c,u⟩ ⟨a',c',v⟩
  rw [factored φ x _ t h]
  by_cases ha : a = a' <;> by_cases hc : c = c' <;> by_cases hu : u = v <;>
    simp [Matrix.one_apply, diagInput, ha, hc, hu, weight, hx.nz, eq_comm]

theorem step_realized (φ : K →+* F) (x : Site I → F)
    (t : J → Term I K) (h : target (fun _ _ _ _ => (1 : K)) = output t)
    (a u v : I) (y : Site I → F) :
    let z := fun p : Site I => if p = (a,v,u) then (1 : F) else 0
    (left φ x z t * right φ x z t) *ᵥ y = step x a u v y := by
  dsimp only
  funext ⟨a',c,j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, factored φ x _ t h]
  by_cases hh : a' = a ∧ j = u
  · obtain ⟨rfl,rfl⟩ := hh
    simp [step, ite_mul, mul_ite, ite_and]
  · have hn : ∀ i : I, ¬ (a' = a ∧ i = v ∧ j = u) :=
      fun i e => hh ⟨e.1,e.2.2⟩
    simp [step, hh, hn]

variable [Nontrivial I]

theorem block_separation (t : J → Term I K)
    (h : target (fun _ _ _ _ => (1 : K)) = output t)
    (hc : Fintype.card (Site I) = Fintype.card J)
    (i k : J) (hi : (t i).isH = true) (hk : (t k).isH = false)
    (a c j b : I) (A A' : Site I) (hn : (t i).first A (a,c,j) ≠ 0) :
    (t k).first A' (a,c,b) = 0 := by
  classical
  let φ := embed I K
  let x := generic I K
  let z₀ := diagInput I (Ext I K)
  let L := left φ x z₀ t
  let R := right φ x z₀ t
  let H := fun l => (t l).isH
  have hx : Separates x := generic_sep I K
  have hlr : L * R = 1 := normalized φ hx t h
  have hrl := (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp hc).some).mp hlr
  have hs : ∀ a u v y, good H R y → good H R (step x a u v y) := by
    intro a u v y hy
    let z := fun p : Site I => if p = (a,v,u) then (1 : Ext I K) else 0
    rw [← step_realized φ x t h a u v y]
    apply good_transfer H L (left φ x z t) R (right φ x z t) hrl _ _ y hy
    · intro l hl p
      change (t l).isH = true at hl
      simp [L, left, hl]
    · intro l hl p
      change (t l).isH = false at hl
      simp [R, right, hl]
  have hn' : L (a,c,j) i ≠ 0 := by
    simp only [L, left, Matrix.of_apply, hi, ↓reduceIte]
    exact div_ne_zero (generic_detect I K (fun p => (t i).first p (a,c,j)) A hn) (hx.nz _)
  have hz := saturated_disjoint hx H L R hc hlr hs i k hi hk a c j b hn'
  simp only [R, right, Matrix.of_apply, hk, Bool.false_eq_true, ↓reduceIte] at hz
  by_contra hn''
  exact generic_detect I K (fun p => (t k).first p (a,c,b)) A' hn'' hz
end ATG
