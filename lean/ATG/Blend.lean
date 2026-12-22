import ATG.Gap
import ATG.Winners

/-!
# Mixing two tied unit labels

Keep the ordinary horizontal cut. On the two labels use the rank-one
matrix (s,t)ᵀ(s,t) with s²+t²=1. Its two off-diagonal entries are
false positives. They never conflict with another true label.
-/
namespace ATG.Blend
open Finset
noncomputable section
variable {I : Type} [DecidableEq I]

def pair (α β : Lab I → Site I) (p : Lab I) (A B : Site I) : ℝ :=
  if A = α p ∧ B = β p then 1 else 0

def front := pair (I := I) qa qb
def back := pair (I := I) qd qc

theorem cell (p q : Lab I) (x : Query I) :
    front p x.1 x.2.1 * back q x.2.2.2 x.2.2.1 = if x = cross true p q then 1 else 0 := by
  obtain ⟨A,B,C,D⟩ := x
  simp only [front,back,pair,cross,↓reduceIte,Prod.mk.injEq]
  split_ifs <;> simp_all

def rectangle (p q : Lab I) (s t : ℝ) : Tensor I ℝ :=
  fun A B C D => (s * front p A B + t * front q A B) *
    (s * back p D C + t * back q D C)

theorem rectangle_value (p q : Lab I) (s t : ℝ) (x : Query I) :
    coords (rectangle p q s t) x =
      (if x = point p then s ^ 2 else 0) +
      (if x = point q then t ^ 2 else 0) +
      (if x = cross true p q then s * t else 0) +
      (if x = cross true q p then s * t else 0) := by
  have hd (a b : Lab I) (v : ℝ) :
      (if x = cross true a b then v else 0) =
        v * (front a x.1 x.2.1 * back b x.2.2.2 x.2.2.1) := by
    rw [cell]
    split <;> simp
  rw [← cross_self true p, ← cross_self true q,hd,hd,hd,hd]
  unfold coords rectangle
  ring

variable [Fintype I]

def unitTarget (S : Finset (Lab I)) : Tensor I ℝ :=
  target (trim (fun _ _ _ _ => 1) S)

theorem unit_sum (S : Finset (Lab I)) (x : Query I) :
    coords (unitTarget S) x = ∑ p ∈ S, if x = point p then (1 : ℝ) else 0 := by
  by_cases he : ∃ p, x = point p
  · obtain ⟨p,rfl⟩ := he
    change reading (target (trim (fun _ _ _ _ => (1:ℝ)) S)) p = _
    rw [reading_target,trim_value]
    simp [point_injective.eq_iff,labelWeight,Finset.sum_ite_eq]
  · push Not at he
    rw [unitTarget,target_off _ _ he]
    simp [he]

def mix (S : Finset (Lab I)) (p q : Lab I) (s t : ℝ) : Tensor I ℝ :=
  unitTarget (S.erase p) + rectangle p q s t

theorem unit_trim (m : Mask I) {S : Finset (Lab I)} (hs : S ⊆ liveSet (K := ℝ) m.weight) :
    unitTarget S = target (trim m.weight S) := by
  have hw (p : Lab I) (hp : p ∈ S) : labelWeight (K := ℝ) m.weight p = 1 :=
    (m.weight_binary p).resolve_left (mem_filter.mp (hs hp)).2
  unfold unitTarget
  congr 1
  funext i j k l
  by_cases hx : (i,j,k,l) ∈ S
  · simp only [trim,hx,↓reduceIte]
    exact (hw _ hx).symm
  · simp [trim,hx]

theorem mix_value (S : Finset (Lab I)) (p q : Lab I) (s t : ℝ) (x : Query I) (hp : p ∈ S) :
    coords (mix S p q s t) x = coords (unitTarget S) x -
      (if x = point p then 1 else 0) + coords (rectangle p q s t) x := by
  change coords (unitTarget (S.erase p)) x + _ = _
  rw [unit_sum, unit_sum, ← Finset.add_sum_erase _ _ hp]
  unfold coords
  ring

end
end ATG.Blend
