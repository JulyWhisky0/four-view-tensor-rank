import ATG.Isolation
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing

/-! The generic A input, over a purely transcendental extension.
Evaluation is only applied after clearing denominators, never to the field of fractions.
-/
namespace ATG
open MvPolynomial
variable (I K : Type) [Field K]

abbrev Poly := MvPolynomial (Site I) K
abbrev Ext := FractionRing (Poly I K)
noncomputable def push : Poly I K →+* Ext I K := algebraMap _ _
noncomputable def embed : K →+* Ext I K := (push I K).comp C
noncomputable def generic (p : Site I) : Ext I K := push I K (X p)

theorem push_inj : Function.Injective (push I K) :=
  IsFractionRing.injective (Poly I K) (Ext I K)

theorem generic_ne (p : Site I) : generic I K p ≠ 0 := by
  intro h
  have he : (X p : Poly I K) = 0 := push_inj I K (by rw [map_zero]; exact h)
  have := congrArg (MvPolynomial.eval (fun _ : Site I => (1 : K))) he
  simp at this

variable [DecidableEq I]

theorem generic_sep : Separates (generic I K) := by
  refine ⟨generic_ne I K, ?_⟩
  intro u v huv c d h
  by_contra hcd
  simp only [eigen, weight, div_mul_div_comm] at h
  have he := (div_eq_div_iff
    (mul_ne_zero (generic_ne I K (u,c,u)) (generic_ne I K (v,c,v)))
    (mul_ne_zero (generic_ne I K (u,d,u)) (generic_ne I K (v,d,v)))).mp h
  simp only [generic, ← map_mul] at he
  have hp := push_inj I K he
  let w : Site I → K := fun t => if t = (v,c,u) then 0 else 1
  have hv := congrArg (MvPolynomial.eval w) hp
  simp [w, huv, Ne.symm huv, Ne.symm hcd] at hv

variable [Fintype I]

theorem generic_detect (f : Site I → K) (i : Site I) (hf : f i ≠ 0) :
    (∑ p, generic I K p * embed I K (f p)) ≠ 0 := by
  intro h
  have hp : (∑ p, X p * C (f p) : Poly I K) = 0 := by
    apply push_inj I K
    simpa only [map_sum, map_mul, generic, embed, RingHom.comp_apply, map_zero] using h
  have hv := congrArg (MvPolynomial.eval (fun j => if j = i then (1 : K) else 0)) hp
  simp [ite_mul] at hv
  exact hf hv

end ATG
