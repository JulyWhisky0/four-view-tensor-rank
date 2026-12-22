import ATG.Threshold
import ATG.Largest

/-!
# Exact losses of keeping a subset of the support
-/
namespace ATG
open Finset
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K]

def liveSet (w : I → I → I → I → K) : Finset (Lab I) :=
  univ.filter fun p => labelWeight w p ≠ 0

def trim (w : I → I → I → I → K) (S : Finset (Lab I)) : I → I → I → I → K :=
  fun a b c j => if (a,b,c,j) ∈ S then w a b c j else 0

omit [Fintype I] [DecidableEq K] in
theorem trim_value (w : I → I → I → I → K) (S : Finset (Lab I)) (p : Lab I) :
    labelWeight (trim w S) p = if p ∈ S then labelWeight w p else 0 := by rfl

theorem trim_count (w : I → I → I → I → K) {S : Finset (Lab I)} (hs : S ⊆ liveSet w) :
    countLabels (trim w S) = S.card := by
  have he : liveSet (trim w S) = S := by
    ext p
    rw [liveSet, mem_filter, trim_value]
    by_cases hp : p ∈ S
    · simp [hp,(mem_filter.mp (hs hp)).2]
    · simp [hp]
  exact congrArg Finset.card he

theorem trim_errors (w : I → I → I → I → K) {S : Finset (Lab I)} (hs : S ⊆ liveSet w) :
    (errors (target w) (target (trim w S))).card = countLabels w - S.card := by
  let f (x : Query I) := if coords (target w) x ≠ coords (target (trim w S)) x
    then (1 : ℕ) else 0
  have he : (errors (target w) (target (trim w S))).card = ∑ x, f x :=
    by rw [errors, Finset.card_filter]; rfl
  rw [he, sum_points]
  · change _ = (liveSet w).card - S.card
    have hf : liveSet w \ S = univ.filter (fun p => p ∈ liveSet w ∧ p ∉ S) := by
      ext; simp
    rw [← card_sdiff_of_subset hs, hf, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro p _
    change (if reading (target w) p ≠ reading (target (trim w S)) p then 1 else 0) = _
    rw [reading_target, reading_target, trim_value]
    by_cases hp : p ∈ S <;> simp [liveSet,hp]
  · intro x hx
    simp [f, target_off _ x hx]

def tailLoss (w : I → I → I → I → ℝ) (S : Finset (Lab I)) : ℝ :=
  ∑ p, if p ∈ S then 0 else labelWeight w p ^ 2

theorem trim_energy (w : I → I → I → I → ℝ) (S : Finset (Lab I)) :
    energy (target w - target (trim w S)) = tailLoss w S := by
  rw [energy_queries, sum_points]
  · apply Finset.sum_congr rfl
    intro p _
    change (reading (target w) p - reading (target (trim w S)) p) ^ 2 = _
    rw [reading_target, reading_target, trim_value]
    split <;> simp
  · intro x hx
    change (coords (target w) x - coords (target (trim w S)) x) ^ 2 = _
    simp [target_off _ x hx]

end
end ATG
