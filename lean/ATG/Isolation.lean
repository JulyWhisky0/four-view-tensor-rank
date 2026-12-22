import ATG.Contraction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Equality obstruction for a saturated matrix factorization

The matrix family is normalized at one choice of the C input. One set of
left columns stays fixed, as does the complementary set of right rows.
At equality the latter rows annihilate an invariant subspace. We isolate
a single coordinate in it by polynomial filtering in the block index.
-/

namespace ATG
open Matrix
open scoped BigOperators
variable {I J F : Type} [Field F] [DecidableEq I]

def weight (x : Site I → F) (u v c : I) : F := x (v,c,u) / x (u,c,u)
def eigen (x : Site I → F) (u v c : I) : F :=
  weight x u v c * weight x v u c

structure Separates (x : Site I → F) : Prop where
  nz : ∀ p, x p ≠ 0
  sep : ∀ u v, u ≠ v → Function.Injective (eigen x u v)

omit [DecidableEq I] in
theorem Separates.weight_ne {x : Site I → F} (h : Separates x) (u v c : I) :
    weight x u v c ≠ 0 := div_ne_zero (h.nz _) (h.nz _)

def step (x : Site I → F) (a u v : I) (y : Site I → F) : Site I → F :=
  fun p => if p.1 = a ∧ p.2.2 = u then weight x u v p.2.1 * y (a,p.2.1,v) else 0

/-- A vector supported on one fixed a,u slice. -/
def slice (a u : I) (f : I → F) : Site I → F :=
  fun p => if p.1 = a ∧ p.2.2 = u then f p.2.1 else 0

theorem step_slice (x : Site I → F) (a u v : I) (f : I → F) :
    step x a u v (slice a v f) = slice a u (fun c => weight x u v c * f c) := by
  funext p
  simp [step, slice]

/-- A finite product of elementary annihilators, written as an induction
so no spectral decomposition over an algebraic closure is needed. -/
theorem filter_slice {x : Site I → F} (hx : Separates x)
    (P : (Site I → F) → Prop)
    (hsub : ∀ y z (k : F), P y → P z → P (y - k • z))
    (hs : ∀ a u v y, P y → P (step x a u v y))
    (a u v c : I) (huv : u ≠ v) (f : I → F) (hf : P (slice a u f)) (hn : f c ≠ 0)
    (S : Finset I) (hc : c ∉ S) :
    ∃ g : I → F, P (slice a u g) ∧ g c ≠ 0 ∧ ∀ i ∈ S, g i = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f, hf, hn, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨hci,hc'⟩ := not_or.mp (by simpa only [Finset.mem_insert] using hc)
    obtain ⟨g,hg,hg₀,hkill⟩ := ih hc'
    have hh := hs a u v _ (hs a v u _ hg)
    rw [step_slice, step_slice] at hh
    let e := eigen x u v
    refine ⟨fun j => (e j - e i)*g j, ?_, mul_ne_zero (sub_ne_zero.mpr
      (fun h => hci (hx.sep u v huv h))) hg₀, ?_⟩
    · have he := hsub _ _ (e i) hh hg
      convert he using 1
      funext p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, slice, e, eigen]
      split <;> ring
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simp
      · simp [hkill j h]

variable [Fintype I] [Nontrivial I]

theorem isolate {x : Site I → F} (hx : Separates x)
    (P : (Site I → F) → Prop)
    (hsub : ∀ y z (k : F), P y → P z → P (y - k • z))
    (hs : ∀ a u v y, P y → P (step x a u v y))
    (a c j b : I) (y : Site I → F) (hy : P y) (hn : y (a,c,j) ≠ 0) :
    ∃ k : F, k ≠ 0 ∧ P (Pi.single (a,c,b) k) := by
  obtain ⟨v,hv⟩ := exists_ne b
  let f : I → F := fun i => weight x b j i * y (a,i,j)
  have hf : P (slice a b f) := hs a b j y hy
  obtain ⟨g,hg,hgn,hkill⟩ := filter_slice hx P hsub hs a b v c (Ne.symm hv)
    f hf (mul_ne_zero (hx.weight_ne b j c) hn) (Finset.univ.erase c) (by simp)
  refine ⟨g c, hgn, ?_⟩
  have eq : slice a b g = Pi.single (a,c,b) (g c) := by
    funext ⟨a',c',b'⟩
    by_cases h : c' = c
    · subst c'
      simp [slice, Pi.single_apply, eq_comm]
    · have hz := hkill c' (by simp [h])
      simp [slice, h, hz]
  rwa [← eq]

variable [Fintype J] [DecidableEq J]

def good (h : J → Bool) (R : Matrix J (Site I) F) (y : Site I → F) : Prop :=
  ∀ j, h j = false → (R *ᵥ y) j = 0

omit [DecidableEq I] [Nontrivial I] [Fintype J] [DecidableEq J] in
theorem good_sub (h : J → Bool) (R : Matrix J (Site I) F)
    (y z : Site I → F) (k : F) (hy : good h R y) (hz : good h R z) :
    good h R (y - k • z) := by
  intro j hj
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  simp [hy j hj, hz j hj]

omit [DecidableEq I] [Nontrivial I] in
theorem good_transfer (h : J → Bool)
    (L L' : Matrix (Site I) J F) (R R' : Matrix J (Site I) F)
    (hi : R * L = 1)
    (hl : ∀ i, h i = true → ∀ p, L' p i = L p i)
    (hr : ∀ i, h i = false → ∀ p, R' i p = R i p)
    (y : Site I → F) (hy : good h R y) :
    good h R ((L' * R') *ᵥ y) := by
  have hv (i : J) (hit : h i = false) : (R' *ᵥ y) i = 0 := by
    have he : R' i = R i := funext (hr i hit)
    change R' i ⬝ᵥ y = 0
    rw [he]
    exact hy i hit
  have he : L' *ᵥ (R' *ᵥ y) = L *ᵥ (R' *ᵥ y) := by
    funext p
    change (∑ i, L' p i * (R' *ᵥ y) i) = ∑ i, L p i * (R' *ᵥ y) i
    apply Finset.sum_congr rfl
    intro i _
    cases hit : h i with
    | false => rw [hv i hit, mul_zero, mul_zero]
    | true => rw [hl i hit p]
  intro j hj
  rw [← Matrix.mulVec_mulVec, he, Matrix.mulVec_mulVec _ R L, hi, Matrix.one_mulVec]
  exact hv j hj

/-- The two kinds of summands cannot meet on a common block (a,c)
if the factorization is saturated. -/
theorem saturated_disjoint {x : Site I → F} (hx : Separates x)
    (h : J → Bool) (L : Matrix (Site I) J F) (R : Matrix J (Site I) F)
    (card : Fintype.card (Site I) = Fintype.card J) (hi : L * R = 1)
    (stable : ∀ a u v y, good h R y → good h R (step x a u v y))
    (i k : J) (hi' : h i = true) (hk : h k = false)
    (a c j b : I) (hn : L (a,c,j) i ≠ 0) : R k (a,c,b) = 0 := by
  classical
  have hrl := (Matrix.mul_eq_one_comm_of_equiv (Fintype.card_eq.mp card).some).mp hi
  have hg : good h R (L.col i) := by
    intro l hl
    have hne : l ≠ i := by rintro rfl; simp_all
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hrl, Matrix.one_mulVec]
    simp [hne]
  obtain ⟨t,ht,htt⟩ := isolate hx _ (good_sub h R) stable a c j b _ hg hn
  have hv := htt k hk
  rw [Matrix.mulVec_single] at hv
  change R k (a,c,b) * t = 0 at hv
  exact (mul_eq_zero.mp hv).resolve_right ht

end ATG
