import ATG.Thin
import ATG.BlendErrors

/-!
# An ordinary panel needs only d strong states
At a full panel each weak address corresponds to a single label.
-/
namespace ATG.Blend
open Finset
noncomputable section
variable {I M L : Type} [DecidableEq I] [DecidableEq L]

def plain (o : M → Bool) (e : I ↪ L) (g : L → I) (b : I) (d : M → I) (m : M) : RingData I L ℝ where
  horizontal := o m
  a A i k := if k = e i then if A = (b,i,d m) then 1 else 0 else 0
  b B k j := if B = (if o m then (j,g k,d m) else (g k,j,d m)) then 1 else 0
  c C j l := if l = e j then if C = (j,b,d m) then 1 else 0 else 0
  d D l i := if D = (if o m then (g l,i,b) else (i,g l,b)) then 1 else 0

theorem plain_nonneg (o : M → Bool) (e : I ↪ L) (g : L → I) (b : I) (d : M → I) (m : M) :
    (plain o e g b d m).Nonneg := by
  simp only [RingData.Nonneg,plain]
  refine ⟨?_,?_,?_,?_⟩ <;> intros <;> split_ifs <;> first | exact le_rfl | exact zero_le_one

variable [Fintype L]

theorem plain_slot (o : M → Bool) (e : I ↪ L) {g : L → I} (hg : Function.LeftInverse g e) (b : I)
    (d : M → I) (u : Slots M I) (x : Query I) :
    coords (terms (plain o e g b d) u).eval x =
      if x = point (tile b d u) then 1 else 0 := by
  obtain ⟨m,i,j⟩ := u
  obtain ⟨A,B,C,D⟩ := x
  cases hh : o m <;>
    simp only [coords,terms,RingData.term,plain,hh,Bool.false_eq_true,↓reduceIte,
      Term.eval,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,hg i,hg j,
      point,tile,qa,qb,qc,qd,Prod.mk.injEq] <;> split_ifs <;> simp_all

variable [Fintype I] [Fintype M]

theorem plain_eval (o : M → Bool) (e : I ↪ L) {g : L → I} (hg : Function.LeftInverse g e)
    (b : I) {d : M → I} (hd : Function.Injective d) :
    network (plain o e g b d) = unitTarget (panel b d) := by
  rw [network_expand]
  suffices he : ∀ x, coords (output (terms (plain o e g b d))) x =
      coords (unitTarget (panel b d)) x by
    funext A B C D
    exact he (A,B,C,D)
  intro x
  rw [coords_output,unit_sum,panel,sum_image (tile_inj b hd).injOn]
  exact sum_congr rfl fun u _ => plain_slot o e hg b d u x

omit [DecidableEq L] in
theorem panel_attain (o : M → Bool) (m : Mask I) (hL : Fintype.card I ≤ Fintype.card L)
    (b : I) {d : M → I} (hd : Function.Injective d)
    (hs : panel b d ⊆ liveSet (K := ℝ) m.weight) :
    ∃ r : M → RingData I L ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = o i) ∧
      (m.mistakes r).card = countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 ∧
      m.errorEnergy (network r) =
        ((countLabels (K := ℝ) m.weight - Fintype.card M * Fintype.card I ^ 2 : ℕ) : ℝ) := by
  classical
  let : Nonempty I := ⟨b⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hL
  let r := plain o e (Function.invFun e) b d
  refine ⟨r,fun i => ⟨plain_nonneg ..,rfl⟩,?_⟩
  rw [(m.losses r).1,(m.losses r).2]
  unfold r
  rw [plain_eval o e (Function.leftInverse_invFun e.injective) b hd,unit_trim m hs,
    m.trim_fixed,m.trim_loss,trim_errors _ hs,panel_card b hd]
  exact ⟨rfl,rfl⟩

end
end ATG.Blend
