import ATG.Plain

/-!
# A prescribed route pattern with one horizontal mixing slot
The special route uses the spare state. Every other route uses an
ordinary panel and can therefore have either direction.
-/
namespace ATG.Blend
open Finset
noncomputable section
variable {I L M : Type} [DecidableEq I] [DecidableEq L] [DecidableEq M]

def Port.embedding (e : Port I L) : I ↪ L :=
  ⟨e.tag,Function.LeftInverse.injective (f := e.tag) (g := e.read) e.decode⟩

def directed (o : M → Bool) (e : Port I L) (b : I) (d : M → I)
    (z : Slots M I) (q : Lab I) (s t : ℝ) (m : M) : RingData I L ℝ :=
  if m = z.1 then thin e b d z q s t m else plain o e.embedding e.read b d m

theorem directed_nonneg (o : M → Bool) (e : Port I L) (b : I) (d : M → I)
    (z : Slots M I) (ho : o z.1 = true) (q : Lab I) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (m : M) :
    (directed o e b d z q s t m).Nonneg ∧
      (directed o e b d z q s t m).horizontal = o m := by
  unfold directed
  split
  · rename_i he
    subst m
    exact ⟨thin_nonneg _ _ _ _ _ hs ht _,ho.symm⟩
  · exact ⟨plain_nonneg ..,rfl⟩

variable [Fintype I] [Fintype L] [Fintype M]

theorem directed_eval (o : M → Bool) (e : Port I L) (b : I) {d : M → I} (hd : Function.Injective d)
    (z : Slots M I) (q : Lab I) (s t : ℝ) :
    network (directed o e b d z q s t) = mix (panel b d) (tile b d z) q s t := by
  rw [← thin_eval e b hd z q s t,network_expand,network_expand,output,output]
  apply sum_congr rfl
  intro u _
  funext A B C D
  let x : Query I := (A,B,C,D)
  change coords (terms (directed o e b d z q s t) u).eval x =
    coords (terms (thin e b d z q s t) u).eval x
  by_cases hm : u.1 = z.1
  · simp only [terms,directed,ite_eq_left hm]
  · have hu : u ≠ z := fun he => hm (congrArg Prod.fst he)
    rw [thin_slot,ite_eq_right hu,← plain_slot o e.embedding (g := e.read) e.decode b d u x]
    simp only [terms,directed,ite_eq_right hm]

end
end ATG.Blend
