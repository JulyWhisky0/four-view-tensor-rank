import ATG.Border

/-!
# Rank tests survive closure

Take a rank normal form *only at the tested point*. Keeping these two
basis changes constant turns its full-rank corner determinant into
a separating polynomial. No closed-image theorem is needed.
-/
namespace ATG
open Matrix MvPolynomial
variable {I U K : Type} [Field K] [Fintype U] [DecidableEq U]
  {P : Tensor I K → Prop} {Y : Tensor I K} {R : ℕ}

/-- Matrix obtained by evaluating a matrix of polynomials at a tensor. -/
noncomputable def atTensor (T : Tensor I K)
    (A : Matrix U U (MvPolynomial (Query I) K)) : Matrix U U K :=
  (eval (coords T)).mapMatrix A

theorem closed_rank (h : InZeroClosure P Y)
    (A : Matrix U U (MvPolynomial (Query I) K))
    (hp : ∀ T, P T → (atTensor T A).rank ≤ R) :
    (atTensor Y A).rank ≤ R := by
  let B := atTensor Y A
  obtain ⟨V,W,e,_,_,he⟩ := B.exists_rank_normal_form
  let f : Fin B.rank → U := fun i => e.symm (Sum.inl i)
  let D : Matrix U U (MvPolynomial (Query I) K) :=
    C.mapMatrix V * A * C.mapMatrix W
  let F := (D.submatrix f f).det
  have hd (T : Tensor I K) :
      eval (coords T) F = ((V * atTensor T A * W).submatrix f f).det := by
    unfold F
    rw [RingHom.map_det]
    have hc (L : Matrix U U K) :
        (eval (coords T)).mapMatrix (C.mapMatrix L) = L := by
      ext; simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    have hD : (eval (coords T)).mapMatrix D = V * atTensor T A * W := by
      unfold D
      rw [map_mul, map_mul, hc, hc]
      rfl
    rw [← hD]
    rfl
  by_contra! hlt
  have hz := h F (by
    intro T ht
    rw [hd]
    let L := V * atTensor T A * W
    have hl : (L.submatrix f f).rank ≤ R :=
      (Matrix.rank_submatrix_le L f f).trans
        ((Matrix.rank_mul_le_left _ W).trans
          ((Matrix.rank_mul_le_right V _).trans (hp T ht)))
    by_contra hn
    have hu : IsUnit (L.submatrix f f) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at hl
    exact hlt.not_ge hl)
  have hone : (V * atTensor Y A * W).submatrix f f = 1 := by
    change (V * B * W).submatrix f f = 1
    rw [he]
    ext i j
    simp only [Matrix.submatrix_apply, f, Equiv.apply_symm_apply,
      Matrix.fromBlocks_apply₁₁]
  rw [hd, hone, Matrix.det_one] at hz
  exact one_ne_zero hz

variable [Fintype I]

theorem closed_passes (h : InZeroClosure P Y)
    (hp : ∀ T, P T → Passes T R) : Passes Y R := by
  classical
  intro x z p
  let A : Matrix (Site I) (Site I) (MvPolynomial (Query I) K) :=
    Matrix.of fun B D => ∑ a, ∑ c, C (x a * z c) * X (a,B,c,p D)
  have he (T : Tensor I K) : atTensor T A = contract x z p T := by
    ext; simp [atTensor, A, contract, RingHom.mapMatrix_apply, Matrix.map_apply, coords]
  rw [← he]
  exact closed_rank h A fun T ht => by rw [he]; exact hp T ht x z p

/-- Rank at most R for the restricted pair of cuts. Zero terms are allowed. -/
def TwoCut (R : ℕ) (T : Tensor I K) : Prop :=
  ∃ u : Fin R → Term I K, output u = T

def BorderBudget (R : ℕ) (T : Tensor I K) : Prop := InZeroClosure (TwoCut R) T

theorem border_passes (h : BorderBudget R Y) : Passes Y R := by
  apply closed_passes h
  rintro _ ⟨u,rfl⟩
  simpa using output_passes u
/-- Erasing invalid inputs preserves the rank criterion, including at a
limit point. The predicates must factor across the four sites. -/
theorem Mask.passes (m : Mask I) (h : Passes Y R) : Passes (m.apply Y) R := by
  classical
  intro x z p
  let d : Site I → K := fun B => if m.b B then 1 else 0
  let e : Site I → K := fun D => if m.d (p D) then 1 else 0
  let x' : Site I → K := fun A => if m.a A then x A else 0
  let z' : Site I → K := fun C' => if m.c C' then z C' else 0
  have he : contract x z p (m.apply Y) =
      Matrix.diagonal d * contract x' z' p Y * Matrix.diagonal e := by
    ext B D
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [contract, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro C' _
    cases ha : m.a A <;> cases hb : m.b B <;> cases hc : m.c C' <;> cases hd : m.d (p D) <;>
      simp [Mask.apply, Mask.valid, d, e, x', z', ha, hb, hc, hd]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (h x' z' p))

variable [AddCommGroup I] [DecidableEq I] [DecidableEq K]

def Mask.badQueries (m : Mask I) (T : Tensor I K) : Finset (Query I) :=
  Finset.univ.filter fun p =>
    m.valid p.1 p.2.1 p.2.2.1 p.2.2.2 = true ∧
    coords (target (fun _ _ _ _ => (1 : K))) p ≠ coords T p

theorem border_hamming (m : Mask I) (h : BorderBudget R Y) :
    deficit (K := K) m.weight R ≤ (m.badQueries Y).card := by
  have hs := hamming_sharp (K := K) m.weight (m.passes (border_passes h))
  rw [← m.apply_target] at hs
  have he : errors (m.apply (target (fun _ _ _ _ => (1 : K)))) (m.apply Y) =
      m.badQueries Y := by
    ext p
    unfold errors Mask.badQueries
    rw [Finset.mem_filter, Finset.mem_filter]
    cases hv : m.valid p.1 p.2.1 p.2.2.1 p.2.2.2 <;>
      simp [Mask.apply, coords, hv]
  rwa [he] at hs
end ATG
