import ATG.Cross

/-!
# Counting a local mask by sparse exclusions

A failed triple at one camera rules out every value of the fourth
label. Expand only these short lists. When two or more cameras fail,
charge the label once, to the first camera in the list.
-/
namespace ATG.Survey
open Finset
abbrev View (n : ℕ) := Lab (Fin n) ≃ Site (Fin n) × Fin n
abbrev Failures (n : ℕ) := List (Site (Fin n))

variable {n : ℕ}

def va : View n where
  toFun p := (qa p, p.1)
  invFun q := (q.2,q.1)
  left_inv _ := rfl
  right_inv _ := rfl

def vb : View n where
  toFun p := (qb p,p.2.1)
  invFun q := (q.1.1,q.2,q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def vc : View n where
  toFun p := (qc p,p.2.2.1)
  invFun q := (q.1.1,q.1.2.1,q.2,q.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def vd : View n where
  toFun p := (qd p,p.2.2.2)
  invFun q := (q.1.1,q.1.2.2,q.1.2.1,q.2)
  left_inv _ := rfl
  right_inv _ := rfl

def cylinder (e : View n) (l : Failures n) : List (Lab (Fin n)) :=
  (l ×ˢ List.finRange n).map e.symm

theorem mem_cylinder (e : View n) (l : Failures n) (p : Lab (Fin n)) :
    p ∈ cylinder e l ↔ (e p).1 ∈ l := by
  rw [cylinder,List.mem_map]
  constructor
  · rintro ⟨⟨u,k⟩,hu,rfl⟩
    rw [e.apply_symm_apply]
    exact (List.mem_product.mp hu).1
  · intro hp
    exact ⟨e p, List.mem_product.mpr ⟨hp,List.mem_finRange _⟩, e.symm_apply_apply p⟩

def prepend (e : View n) (l : Failures n) (xs : List (Lab (Fin n))) : List (Lab (Fin n)) :=
  cylinder e l ++ xs.filter (fun p => decide ((e p).1 ∉ l))

theorem mem_prepend (e : View n) (l : Failures n) (xs : List (Lab (Fin n))) (p : Lab (Fin n)) :
    p ∈ prepend e l xs ↔ (e p).1 ∈ l ∨ p ∈ xs := by
  simp only [prepend, List.mem_append, mem_cylinder, List.mem_filter, decide_eq_true_eq]
  tauto

theorem unique_prepend (e : View n) {l : Failures n} {xs : List (Lab (Fin n))}
    (hl : l.Nodup) (hx : xs.Nodup) : (prepend e l xs).Nodup := by
  apply List.Nodup.append
  · exact (hl.product (List.nodup_finRange _)).map e.symm.injective
  · exact hx.filter _
  · apply List.disjoint_left.mpr
    intro p hp hf
    exact of_decide_eq_true (List.mem_filter.mp hf).2 ((mem_cylinder _ _ _).mp hp)

def excluded (a b c d : Failures n) : List (Lab (Fin n)) :=
  prepend va a (prepend vb b (prepend vc c (prepend vd d [])))

def fromLists (a b c d : Failures n) : Mask (Fin n) where
  a p := decide (p ∉ a)
  b p := decide (p ∉ b)
  c p := decide (p ∉ c)
  d p := decide (p ∉ d)

variable (K : Type) [Field K] [DecidableEq K]

theorem count_from_lists {a b c d : Failures n} (ha : a.Nodup) (hb : b.Nodup)
    (hc : c.Nodup) (hd : d.Nodup) :
    countLabels (K := K) (fromLists a b c d).weight =
      n ^ 4 - (excluded a b c d).length := by
  have he : (excluded a b c d).Nodup :=
    unique_prepend _ ha (unique_prepend _ hb (unique_prepend _ hc
      (unique_prepend _ hd List.nodup_nil)))
  let m := fromLists a b c d
  have hs : univ.filter (fun p : Lab (Fin n) => labelWeight (K := K) m.weight p ≠ 0) =
      univ \ (excluded a b c d).toFinset := by
    ext p
    simp only [mem_filter, mem_univ,true_and, mem_sdiff,List.mem_toFinset,
      excluded, mem_prepend, List.not_mem_nil,or_false]
    have ifne (b : Bool) : (if b then (1 : K) else 0) ≠ 0 ↔ b = true := by
      cases b <;> simp
    simp only [labelWeight, m, Mask.weight, ifne]
    simp [Mask.valid, fromLists, va,vb,vc,vd,qa,qb,qc,qd,and_assoc]
  change (univ.filter (fun p : Lab (Fin n) => labelWeight (K := K) m.weight p ≠ 0)).card = _
  rw [hs,card_sdiff_of_subset (subset_univ _),List.toFinset_card_of_nodup he, card_univ]
  simp only [Lab, Fintype.card_prod, Fintype.card_fin]
  congr 1
  ring

end ATG.Survey
