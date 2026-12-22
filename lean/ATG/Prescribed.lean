import ATG.Winners

/-!
# Preassigning all route directions at standard strong dimension

The orientation of any isolated label slot can be reversed without
changing its output. All optimal Hamming tensors continue to be
attainable with a prescribed pattern, including a single H+V package.
-/
namespace ATG
open Finset
variable {I K M : Type} [DecidableEq I] [Field K]

def vertical (w : I → I → I → I → K) (slot : I × I → Option (Lab I)) :
    RingData I (I × I) K where
  horizontal := false
  a := (route w slot).a
  b B l i := if l.1 = i then
    match slot l with
    | none => 0
    | some p => if B = qb p then 1 else 0
    else 0
  c := (route w slot).c
  d D k j := if k.2 = j then
    match slot k with
    | none => 0
    | some p => if D = qd p then 1 else 0
    else 0

theorem vertical_nonneg [LinearOrder K] [IsStrictOrderedRing K]
    (w : I → I → I → I → K) (slot : I × I → Option (Lab I))
    (hw : ∀ p, 0 ≤ labelWeight w p) : (vertical w slot).Nonneg := by
  have hh := route_nonneg w slot hw
  refine ⟨hh.1,?_,hh.2.2.1,?_⟩
  all_goals
    intro A i j
    simp only [vertical]
    split <;> try exact le_rfl
    split <;> try exact le_rfl
    split <;> first | exact le_rfl | exact zero_le_one

variable [Fintype I]

theorem vertical_slot (w : I → I → I → I → K) (slot : I × I → Option (Lab I)) (i j : I) :
    ((vertical w slot).term (i,j)).eval = atom w (slot (i,j)) := by
  funext A B C D
  simp only [RingData.term,vertical,route,Bool.false_eq_true,↓reduceIte,Term.eval]
  rw [Finset.sum_eq_single (i,j),Finset.sum_eq_single (i,j)]
  · cases hs : slot (i,j) with
    | none => simp [atom]
    | some p =>
      simp only [atom,aligned]
      split_ifs <;> simp_all
  all_goals
    first | simp; done
          | rintro ⟨u,v⟩ _ h
            by_cases hu : u = i
            · have hv : v ≠ j := by intro he; exact h (Prod.ext hu he)
              simp [hv]
            · simp [hu]

theorem vertical_eq (w : I → I → I → I → K) (slot : I × I → Option (Lab I)) :
    (vertical w slot).eval = (route w slot).eval := by
  rw [RingData.expand,route_eval]
  exact sum_congr rfl fun ⟨i,j⟩ _ => vertical_slot w slot i j

variable [Fintype M]

theorem prescribed_iff [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K]
    (o : M → Bool) (w : I → I → I → I → K) (hw : ∀ p, 0 ≤ labelWeight w p) :
    (∃ r : M → RingData I (I × I) K, (∀ i, (r i).Nonneg ∧ (r i).horizontal = o i) ∧
       target w = network r) ↔ countLabels w ≤ Fintype.card M * Fintype.card I ^ 2 := by
  constructor
  · rintro ⟨r,hr,he⟩
    exact nonneg_cost _ r he fun i => (hr i).1
  · intro hc
    obtain ⟨f,hf⟩ := packing (M := M) w hc
    let r (i : M) := if o i then route w (f i) else vertical w (f i)
    refine ⟨r,?_,hf.trans ?_⟩
    · intro i
      cases h : o i
      · simpa only [r,h,Bool.false_eq_true,↓reduceIte] using
          And.intro (vertical_nonneg w (f i) hw) (show (vertical w (f i)).horizontal = false from rfl)
      · simpa only [r,h,↓reduceIte] using
          And.intro (route_nonneg w (f i) hw) (show (route w (f i)).horizontal = true from rfl)
    · apply sum_congr rfl
      intro i _
      unfold r
      split
      · rfl
      · exact (vertical_eq w _).symm

def Mask.fixedWinners (m : Mask I) (o : M → Bool) : Set (Tensor I ℝ) :=
  {Y | ∃ r : M → RingData I (I × I) ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = o i) ∧
    Y = m.apply (network r) ∧
    (m.mistakes r).card = countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2}

theorem Mask.fixedWinners_eq (m : Mask I) (o : M → Bool) :
    m.fixedWinners o = m.winners M := by
  ext Y
  constructor
  · rintro ⟨r,hr,hy,hc⟩
    exact ⟨I × I,inferInstance,r,fun i => (hr i).1,hy,hc⟩
  · intro hy
    obtain ⟨S,hsub,hcard,rfl⟩ := (m.winners_iff _).mp hy
    have hw (p : Lab I) : 0 ≤ labelWeight (trim (K := ℝ) m.weight S) p := by
      rw [trim_value]
      rcases m.weight_binary p with h|h <;> split <;> simp [h]
    have hc : countLabels (trim (K := ℝ) m.weight S) ≤ Fintype.card M * Fintype.card I ^ 2 :=
      (trim_count _ hsub).le.trans (hcard.le.trans (min_le_left _ _))
    obtain ⟨r,hr,h⟩ := (prescribed_iff o _ hw).mpr hc
    refine ⟨r,hr,?_,?_⟩
    · rw [← h,m.trim_fixed]
    · rw [(m.losses r).1,← h,m.trim_fixed,trim_errors _ hsub,hcard,Mask.kept]
      omega

end ATG
