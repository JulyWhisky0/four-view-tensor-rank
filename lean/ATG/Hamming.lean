import ATG.Contraction

/-!
# Hamming robustness

Every erroneous query spoils at most one row in exactly one shift. Deleting
spoiled rows leaves a submatrix of full rank on the active, clean indices.
-/
namespace ATG
open Matrix Finset
variable {I K J : Type} [Fintype I] [AddCommGroup I] [DecidableEq I]
  [Field K] [DecidableEq K] [Fintype J]

abbrev Query (I : Type) := Site I × Site I × Site I × Site I

def errors (Y Z : Tensor I K) : Finset (Query I) :=
  univ.filter fun p => Y p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ Z p.1 p.2.1 p.2.2.1 p.2.2.2

def slot (p : Query I) : I := p.1.1 - p.1.2.2

def active (w : I → I → I → I → K) (t : I) : Finset (Site I) :=
  univ.filter fun i => fiber w t i ≠ 0

/-- Number of consistent assignments retained by the weight function. -/
def countLabels (w : I → I → I → I → K) : ℕ :=
  (univ.filter (fun p : I × I × I × I => w p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ 0)).card

def decode (I : Type) [AddCommGroup I] : I × Site I ≃ I × I × I × I where
  toFun := fun ⟨t,a,c,j⟩ => (a,j+t,c,j)
  invFun := fun ⟨a,b,c,j⟩ => (b-j,a,c,j)
  left_inv := by rintro ⟨t,a,c,j⟩; simp
  right_inv := by rintro ⟨a,b,c,j⟩; simp

omit [DecidableEq I] in
theorem sum_active (w : I → I → I → I → K) :
    countLabels w = ∑ t : I, (active w t).card := by
  let f : I × I × I × I → ℕ := fun p => if w p.1 p.2.1 p.2.2.1 p.2.2.2 ≠ 0 then 1 else 0
  have h := (decode I).sum_comp f
  rw [Fintype.sum_prod_type] at h
  unfold countLabels
  rw [Finset.card_filter]
  refine h.symm.trans ?_
  apply Finset.sum_congr rfl
  intro t _
  unfold active
  rw [Finset.card_filter]
  rfl

abbrev output (u : J → Term I K) : Tensor I K := ∑ i, (u i).eval

/-- All opposite-site contractions have rank at most R. -/
def Passes (Y : Tensor I K) (R : ℕ) : Prop :=
  ∀ x z p, (contract x z p Y).rank ≤ R

omit [AddCommGroup I] [DecidableEq I] [DecidableEq K] in
theorem output_passes (u : J → Term I K) : Passes (output u) (Fintype.card J) :=
  contract_rank u

theorem fiber_bound (w : I → I → I → I → K) {Y : Tensor I K} {R : ℕ}
    (hy : Passes Y R) (t : I) :
    (active w t).card ≤ R +
      ((errors (target w) Y).filter (fun p => slot p = t)).card := by
  let bad := (errors (target w) Y).filter (fun p => slot p = t)
  let rows := bad.image (fun p => p.2.1)
  let clean := active w t \ rows
  let M := contract (select t) (fun _ => 1) (shift t) Y
  have hrow (B : ↥clean) (D : Site I) :
      M B D = Matrix.diagonal (fiber w t) B D := by
    rw [← target_contract w t]
    apply Finset.sum_congr rfl
    intro A _
    apply Finset.sum_congr rfl
    intro C _
    by_cases ha : A.1 = A.2.2 + t
    · have he : target w A B C (shift t D) = Y A B C (shift t D) := by
        by_contra h
        have hb : (A,B.val,C,shift t D) ∈ bad := by
          simp [bad, errors, slot, ha, add_comm]
          exact h
        exact (Finset.mem_sdiff.mp B.property).2
          (Finset.mem_image.mpr ⟨(A,B.val,C,shift t D),hb,rfl⟩)
      rw [he]
    · simp [select, ha]
  have hdiag : M.submatrix (fun i : ↥clean => i.val) (fun i : ↥clean => i.val) =
      Matrix.diagonal (fun i : ↥clean => fiber w t i.val) := by
    ext i j
    rw [Matrix.submatrix_apply, hrow]
    simp [Matrix.diagonal_apply]
  have hone (i : ↥clean) : fiber w t i.val ≠ 0 :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp i.property).1).2
  have hr := (Matrix.rank_submatrix_le M (fun i : ↥clean => i.val)
    (fun i : ↥clean => i.val)).trans (hy _ _ _)
  rw [hdiag, Matrix.rank_diagonal, Fintype.card_subtype] at hr
  have hc : clean.card ≤ R := by simpa [hone] using hr
  have hi : rows.card ≤ bad.card := Finset.card_image_le
  have hs : active w t ⊆ clean ∪ rows := by
    intro i hi'
    by_cases hm : i ∈ rows
    · exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi',hm⟩)
  exact (Finset.card_le_card hs).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hc hi))

def deficit (w : I → I → I → I → K) (R : ℕ) : ℕ :=
  ∑ t : I, ((active w t).card - R)

omit [DecidableEq I] in
theorem deficit_total (w : I → I → I → I → K) (R : ℕ) :
    countLabels w ≤ Fintype.card I * R + deficit w R := by
  rw [sum_active]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    (show (active w t).card ≤ R + ((active w t).card - R) by omega))
  simpa [Finset.sum_add_distrib, deficit] using h

theorem hamming_sharp (w : I → I → I → I → K) {Y : Tensor I K} {R : ℕ}
    (hy : Passes Y R) : deficit w R ≤ (errors (target w) Y).card := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun t _ =>
    Nat.sub_le_iff_le_add'.mpr (fiber_bound w hy t))
  rw [Finset.sum_card_fiberwise_eq_card_filter] at h
  simpa [deficit] using h

theorem hamming (w : I → I → I → I → K) (u : J → Term I K) :
    countLabels w ≤ Fintype.card I * Fintype.card J + (errors (target w) (output u)).card :=
  (deficit_total w _).trans (Nat.add_le_add_left (hamming_sharp w (output_passes u)) _)

end ATG
