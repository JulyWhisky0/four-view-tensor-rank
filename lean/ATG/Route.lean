import ATG.Positive

/-!
# Routing d² independent atoms in one nonnegative ring

An atom is either one label assignment or an unused slot. A strong edge
carries both weak indices, so the four local tests have exactly one
internal labelling per active slot.
-/
namespace ATG
open Finset

variable {I K M : Type} [DecidableEq I] [Field K]

def aligned (p : Lab I) (A B C D : Site I) : Prop :=
  A = qa p ∧ B = qb p ∧ C = qc p ∧ D = qd p

instance matchDec (p : Lab I) (A B C D : Site I) : Decidable (aligned p A B C D) := by
  unfold aligned
  infer_instance

omit [DecidableEq I] in
theorem aligned_unique {p q : Lab I} {A B C D : Site I}
    (hp : aligned p A B C D) (hq : aligned q A B C D) : p = q := by
  have ha := hp.1.symm.trans hq.1
  have hb := hp.2.1.symm.trans hq.2.1
  exact Prod.ext (congrArg (fun x : Site I => x.1) hb) ha

theorem target_aligned {A B C D : Site I} (w : I → I → I → I → K)
    (h : target w A B C D ≠ 0) :
    ∃ p, aligned p A B C D ∧ labelWeight w p ≠ 0 := by
  obtain ⟨a,c,j⟩ := B
  obtain ⟨a',c',b⟩ := D
  refine ⟨(a,b,c,j), ?_⟩
  unfold target at h
  unfold aligned labelWeight
  simp only [qa, qb, qc, qd]
  grind

def atom (w : I → I → I → I → K) (o : Option (Lab I)) : Tensor I K :=
  match o with
  | none => fun _ _ _ _ => 0
  | some p => fun A B C D => if aligned p A B C D then labelWeight w p else 0

/-- The same slot is read at all four sites by verifying the adjacent components. -/
def route (w : I → I → I → I → K) (slot : I × I → Option (Lab I)) :
    RingData I (I × I) K where
  horizontal := true
  a := fun A i k => if k.1 = i then
    match slot k with
    | none => 0
    | some p => if A = qa p then labelWeight w p else 0
    else 0
  b := fun B k j => if k.2 = j then
    match slot k with
    | none => 0
    | some p => if B = qb p then 1 else 0
    else 0
  c := fun C j l => if l.2 = j then
    match slot l with
    | none => 0
    | some p => if C = qc p then 1 else 0
    else 0
  d := fun D l i => if l.1 = i then
    match slot l with
    | none => 0
    | some p => if D = qd p then 1 else 0
    else 0

theorem route_nonneg [LinearOrder K] [IsStrictOrderedRing K]
    (w : I → I → I → I → K) (slot : I × I → Option (Lab I))
    (hw : ∀ p, 0 ≤ labelWeight w p) : (route w slot).Nonneg := by
  unfold RingData.Nonneg
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intro a i j
    simp only [route]
    split <;> try exact le_rfl
    split <;> try exact le_rfl
    split <;> first | exact hw _ | exact le_rfl | exact zero_le_one

variable [Fintype I]

theorem route_one (w : I → I → I → I → K) (slot : I × I → Option (Lab I)) (i j : I) :
    ((route w slot).term (i,j)).eval = atom w (slot (i,j)) := by
  funext A B C D
  simp only [RingData.term, route, ↓reduceIte, Term.eval]
  rw [Finset.sum_eq_single (i,j), Finset.sum_eq_single (i,j)]
  · cases hs : slot (i,j) with
    | none => simp [atom]
    | some p =>
      simp only [atom, aligned]
      split_ifs <;> simp_all
  · rintro ⟨u,v⟩ _ h
    by_cases hu : u = i
    · have hv : v ≠ j := by intro he; exact h (Prod.ext hu he)
      simp [hv]
    · simp [hu]
  · simp
  · rintro ⟨u,v⟩ _ h
    by_cases hu : u = i
    · have hv : v ≠ j := by intro he; exact h (Prod.ext hu he)
      simp [hv]
    · simp [hu]
  · simp

theorem route_eval (w : I → I → I → I → K) (slot : I × I → Option (Lab I)) :
    (route w slot).eval = ∑ p, atom w (slot p) := by
  rw [RingData.expand]
  exact Finset.sum_congr rfl fun ⟨i,j⟩ _ => route_one w slot i j
end ATG
