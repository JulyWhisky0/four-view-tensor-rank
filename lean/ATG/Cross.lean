import ATG.Packing
import ATG.Border

/-!
# Crossed queries for the two permitted cuts

A crossed query records both labels uniquely, even when its orientation
is unknown. The two grids meet only on the correct diagonal.
-/
namespace ATG
open Finset
variable {I K : Type}

def point (p : Lab I) : Query I := (qa p,qb p,qc p,qd p)

def cross (hor : Bool) (p q : Lab I) : Query I :=
  if hor then (qa p,qb p,qc q,qd q) else (qa p,qb q,qc q,qd p)

theorem cross_self (h : Bool) (p : Lab I) : cross h p p = point p := by
  cases h <;> rfl

theorem cross_identifies {h h' : Bool} {p q r s : Lab I}
    (he : cross h p q = cross h' r s) : p = r ∧ q = s := by
  obtain ⟨a,b,c,j⟩ := p
  obtain ⟨a',b',c',j'⟩ := q
  obtain ⟨u,v,w,l⟩ := r
  obtain ⟨u',v',w',l'⟩ := s
  cases h <;> cases h' <;>
    simp only [cross, Bool.false_eq_true, ↓reduceIte, qa, qb, qc, qd, Prod.mk.injEq] at he ⊢ <;>
    grind

theorem point_injective : Function.Injective (point (I := I)) := by
  intro p q h
  rw [← cross_self true, ← cross_self true q] at h
  exact (cross_identifies h).1

theorem cross_injective (h : Bool) :
    Function.Injective (fun u : Lab I × Lab I => cross h u.1 u.2) :=
  fun _ _ he => Prod.ext (cross_identifies he).1 (cross_identifies he).2

theorem off_cross (h : Bool) {p q : Lab I} (hne : p ≠ q) (u : Lab I) :
    cross h p q ≠ point u := by
  intro he
  rw [← cross_self true] at he
  obtain ⟨rfl,rfl⟩ := cross_identifies he
  contradiction

variable [Field K]

def reading (Y : Tensor I K) (p : Lab I) : K := coords Y (point p)

theorem term_cross (t : Term I K) (p q : Lab I) :
    reading t.eval p * reading t.eval q =
    coords t.eval (cross t.isH p q) * coords t.eval (cross t.isH q p) := by
  cases t <;> simp [reading, coords, cross, point, Term.isH, Term.eval] <;> ring

variable [DecidableEq I]

theorem reading_target (w : I → I → I → I → K) (p : Lab I) :
    reading (target w) p = labelWeight w p := at_label w p

theorem target_off (w : I → I → I → I → K) (x : Query I)
    (h : ∀ p, x ≠ point p) : coords (target w) x = 0 := by
  by_contra hn
  obtain ⟨p,hp,_⟩ := target_aligned w hn
  apply h p
  exact Prod.ext hp.1 (Prod.ext hp.2.1 (Prod.ext hp.2.2.1 hp.2.2.2))

variable [Fintype I]
omit [DecidableEq I] in
theorem sum_points {V : Type} [AddCommMonoid V] (f : Query I → V)
    (hz : ∀ x, (∀ p, x ≠ point p) → f x = 0) :
    ∑ x, f x = ∑ p, f (point p) := by
  classical
  rw [← Finset.sum_image point_injective.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  exact hz _ fun p h => hx (Finset.mem_image.mpr ⟨p,mem_univ _,h.symm⟩)

end ATG
