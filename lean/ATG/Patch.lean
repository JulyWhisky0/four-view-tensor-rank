import ATG.Penalty
import ATG.BlendErrors

/-!
# Rank-one squares on arbitrary disjoint blocks of live labels
Start with arbitrary nonnegative unit vectors, with pairwise disjoint
supports. Their squares in any prescribed directions obey every condition in the exact
equality theorem, and their union is fixed by the local mask.
-/
namespace ATG.Patch
open Finset Blend
noncomputable section
variable {I J : Type} [DecidableEq I] [Fintype I]

def atom (o : Bool) (f : Lab I → ℝ) : Term I ℝ :=
  if o then
    .hor (fun A B => ∑ p, f p * front p A B)
      (fun C D => ∑ q, f q * back q D C)
  else
    .ver (fun A D => ∑ p, f p * Blend.pair qa qd p A D)
      (fun C B => ∑ q, f q * Blend.pair qc qb q C B)

omit [Fintype I] in
theorem vertical_cell (p q : Lab I) (x : Query I) :
    Blend.pair qa qd p x.1 x.2.2.2 * Blend.pair qc qb q x.2.2.1 x.2.1 =
      if x = cross false p q then 1 else 0 := by
  obtain ⟨A,B,C,D⟩ := x
  simp only [Blend.pair,cross,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq]
  split_ifs <;> simp_all

theorem expand (o : Bool) (f : Lab I → ℝ) (x : Query I) :
    coords (atom o f).eval x =
      ∑ p, ∑ q, if x = cross o p q then f p * f q else 0 := by
  cases o <;> simp only [coords,atom,Bool.false_eq_true,↓reduceIte,Term.eval,sum_mul_sum] <;>
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  · rw [mul_mul_mul_comm,vertical_cell]
    split <;> simp
  · rw [mul_mul_mul_comm,cell]
    split <;> simp

theorem entry (o : Bool) (f : Lab I → ℝ) (p q : Lab I) :
    coords (atom o f).eval (cross o p q) = f p * f q := by
  have he (u v : Lab I) : cross o p q = cross o u v ↔ p = u ∧ q = v :=
    ⟨cross_identifies,by rintro ⟨rfl,rfl⟩;rfl⟩
  rw [expand]
  simp only [he,ite_and,← ite_sum_zero,Finset.sum_ite_eq,mem_univ,↓reduceIte]

theorem diag (o : Bool) (f : Lab I → ℝ) (p : Lab I) : reading (atom o f).eval p = f p ^ 2 := by
  rw [reading,← cross_self o,entry,pow_two]

theorem locate (o : Bool) (f : Lab I → ℝ) {x : Query I} (hx : coords (atom o f).eval x ≠ 0) :
    ∃ p q, x = cross o p q ∧ f p ≠ 0 ∧ f q ≠ 0 := by
  rw [expand] at hx
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨q,_,hq⟩ := exists_ne_zero_of_sum_ne_zero hp
  split at hq
  · rename_i he
    exact ⟨p,q,he,left_ne_zero_of_mul hq,right_ne_zero_of_mul hq⟩
  · contradiction

theorem atom_grid (o : Bool) (f : Lab I → ℝ) : Grid (fun _ => 1) (atom o f) := by
  have ho : (atom o f).isH = o := by cases o <;> rfl
  constructor
  · intro x hx
    rw [ho] at hx
    by_contra hn
    obtain ⟨p,q,he,_⟩ := locate o f hn
    exact hx p q he
  · intro p q
    have ha (x : Query I) : attenuate (fun _ => 1) x = 1 := by simp [attenuate]
    rw [tile,ha,one_mul,mass,mass,diag,diag,ho,entry]
    ring

structure Profile (m : Mask I) (f : J → Lab I → ℝ) : Prop where
  nonneg : ∀ i p, 0 ≤ f i p
  unit : ∀ i, (∑ p, f i p ^ 2) = 1
  live : ∀ i p, f i p ≠ 0 → p ∈ liveSet (K := ℝ) m.weight
  apart : ∀ i j p, f i p ≠ 0 → f j p ≠ 0 → i = j

variable {m : Mask I} {f : J → Lab I → ℝ}

theorem Profile.positive (h : Profile m f) (o : J → Bool) : TermsNonneg (fun i => atom (o i) (f i)) := by
  intro i x
  rw [expand]
  refine sum_nonneg fun p _ => sum_nonneg fun q _ => ?_
  split
  · exact mul_nonneg (h.nonneg ..) (h.nonneg ..)
  · exact le_rfl

variable [Fintype J]

theorem Profile.tight (h : Profile m f) (o : J → Bool) : Tight m.weight 1 (fun i => atom (o i) (f i)) := by
  have he : testAt m.weight 1 = fun _ => 1 := by
    funext p
    rcases m.weight_binary p with hw|hw <;> norm_num [testAt,scaleAt,hw]
  refine ⟨zero_lt_one,h.positive o,?_,?_,?_,?_,?_⟩
  · intro p hp
    rcases m.weight_binary p with hw|hw <;> linarith
  · intro p hp
    rw [reading,coords_output]
    apply sum_eq_zero
    intro i _
    change reading (atom (o i) (f i)).eval p = 0
    rw [diag]
    by_contra hh
    have hl := h.live i p (by intro hz; simp [hz] at hh)
    have hw := (m.weight_binary p).resolve_left (mem_filter.mp hl).2
    exact hp.ne hw
  · intro i j x hi hj
    obtain ⟨p,q,hx,hp,_⟩ := locate (o i) (f i) hi
    obtain ⟨a,b,hy,ha,_⟩ := locate (o j) (f j) hj
    obtain ⟨rfl,rfl⟩ := cross_identifies (hx.symm.trans hy)
    exact h.apart i j _ hp ha
  · intro i
    rw [he,score]
    simp only [diag,one_mul,h.unit i]
  · rw [he]
    exact fun i => atom_grid (o i) (f i)

theorem Profile.fixed (h : Profile m f) (o : J → Bool) :
    m.apply (output (fun i => atom (o i) (f i))) = output (fun i => atom (o i) (f i)) := by
  funext A B C D
  unfold Mask.apply
  split
  · rfl
  · rename_i hv
    symm
    change coords (output (fun i => atom (o i) (f i))) (A,B,C,D) = 0
    rw [coords_output]
    apply sum_eq_zero
    intro i _
    by_contra hh
    obtain ⟨p,q,hx,hp,hq⟩ := locate (o i) (f i) hh
    have h₁ := valid_point (h.live i p hp)
    have h₂ := valid_point (h.live i q hq)
    cases ho : o i <;> simp only [cross,ho,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at hx <;>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := hx <;>
      simp only [Mask.valid,Bool.and_eq_true] at hv h₁ h₂ <;> tauto

end
end ATG.Patch
