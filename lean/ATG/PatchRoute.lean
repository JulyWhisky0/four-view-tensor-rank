import ATG.Patch

/-!
# Realizing a full family of disjoint squares
A strong address is a complete label. One end checks that this label
belongs to the specified row of weak slots. The other end supplies its
amplitude in the specified column. Disjointness makes the test exact.
-/
namespace ATG.Patch
open Finset Blend
noncomputable section
variable {I M : Type} [DecidableEq I] [Fintype I]

def write (f : I → I → Lab I → ℝ) (α : Lab I → Site I)
    (A : Site I) (i : I) (p : Lab I) : ℝ :=
  if A = α p ∧ ∃ j, f i j p ≠ 0 then 1 else 0

def read (f : I → I → Lab I → ℝ) (β : Lab I → Site I)
    (B : Site I) (p : Lab I) (j : I) : ℝ :=
  if B = β p then ∑ i, f i j p else 0

theorem patch_channel (f : I → I → Lab I → ℝ)
    (h : ∀ i j k l p, f i j p ≠ 0 → f k l p ≠ 0 → i = k)
    (α β : Lab I → Site I) (A B : Site I) (i j : I) (p : Lab I) :
    write f α A i p * read f β B p j = f i j p * Blend.pair α β p A B := by
  by_cases hi : ∃ l, f i l p ≠ 0
  · obtain ⟨l,hl⟩ := hi
    have hsum : ∑ k, f k j p = f i j p := by
      apply sum_eq_single i
      · intro k _ hk
        by_contra hn
        exact hk (h k j i l p hn hl)
      · simp
    have he : ∃ l, f i l p ≠ 0 := ⟨l,hl⟩
    simp only [write,read,Blend.pair,he,hsum,and_true]
    split_ifs <;> simp_all
  · have hz : f i j p = 0 := by by_contra hn; exact hi ⟨j,hn⟩
    simp [write,hi,hz]

def ringOf (o : M → Bool) (f : Slots M I → Lab I → ℝ) (m : M) : RingData I (Lab I) ℝ where
  horizontal := o m
  a := write (fun i j => f (m,i,j)) qa
  b := if o m then read (fun i j => f (m,i,j)) qb else read (fun j i => f (m,i,j)) qb
  c := write (fun j i => f (m,i,j)) qc
  d := if o m then read (fun j i => f (m,i,j)) qd else read (fun i j => f (m,i,j)) qd

variable {m : Mask I} {f : Slots M I → Lab I → ℝ}

theorem Profile.route_nonneg (h : Profile m f) (o : M → Bool) (l : M) :
    (ringOf o f l).Nonneg ∧ (ringOf o f l).horizontal = o l := by
  refine ⟨⟨?_,?_,?_,?_⟩,rfl⟩
  · intro A i p
    simp only [ringOf,write]
    split <;> norm_num
  · intro B p j
    cases he : o l <;> simp only [ringOf,he,Bool.false_eq_true,↓reduceIte,read] <;>
      split <;> first | exact le_rfl | exact sum_nonneg fun _ _ => h.nonneg _ _
  · intro C j p
    simp only [ringOf,write]
    split <;> norm_num
  · intro D p i
    cases he : o l <;> simp only [ringOf,he,Bool.false_eq_true,↓reduceIte,read] <;>
      split <;> first | exact le_rfl | exact sum_nonneg fun _ _ => h.nonneg _ _

theorem Profile.slots (h : Profile m f) (o : M → Bool) : terms (ringOf o f) = fun j => atom (o j.1) (f j) := by
  funext z
  obtain ⟨l,i,j⟩ := z
  have ha (a b c d : I) (p : Lab I) (hu : f (l,a,b) p ≠ 0) (hv : f (l,c,d) p ≠ 0) :
      a = c := congrArg (fun k : Slots M I => k.2.1) (h.apart _ _ p hu hv)
  have hc (a b c d : I) (p : Lab I) (hu : f (l,b,a) p ≠ 0) (hv : f (l,d,c) p ≠ 0) :
      a = c := congrArg (fun k : Slots M I => k.2.2) (h.apart _ _ p hu hv)
  cases he : o l <;> simp only [terms,RingData.term,ringOf,he,Bool.false_eq_true,↓reduceIte,atom] <;>
    congr 1
  · funext A D
    exact sum_congr rfl fun p _ => patch_channel (fun a b => f (l,a,b)) ha qa qd A D i j p
  · funext C B
    exact sum_congr rfl fun p _ => patch_channel (fun a b => f (l,b,a)) hc qc qb C B j i p
  · funext A B
    exact sum_congr rfl fun p _ => patch_channel (fun a b => f (l,a,b)) ha qa qb A B i j p
  · funext C D
    refine sum_congr rfl fun p _ => ?_
    rw [patch_channel (fun a b => f (l,b,a)) hc]
    simp [Blend.pair,back,and_comm]

variable [Fintype M]

theorem Profile.realize (h : Profile m f) (o : M → Bool) :
    network (ringOf o f) = output (fun i => atom (o i.1) (f i)) := by rw [network_expand,h.slots o]

end
end ATG.Patch
