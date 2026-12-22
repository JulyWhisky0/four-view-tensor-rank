import ATG.Cross

/-!
# Sharp Hamming bound under no cancellation

For each summand fix one nonzero diagonal entry as its anchor. Each
nonzero target entry consumes a distinct anchor or a distinct error.
No restriction on target magnitudes, signs or field is needed here.
-/
namespace ATG
open Finset
variable {I J K L M : Type} [Fintype I] [DecidableEq I] [Fintype J]
  [Field K] [DecidableEq K]

def NoCancel (u : J → Term I K) : Prop :=
  ∀ i x, coords (u i).eval x ≠ 0 → coords (output u) x ≠ 0

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem coords_output (u : J → Term I K) (x : Query I) :
    coords (output u) x = ∑ i, coords (u i).eval x := by
  simp only [coords, output, Finset.sum_apply]

theorem count_nocancel (w : I → I → I → I → K) (u : J → Term I K) (hn : NoCancel u) :
    countLabels w ≤ Fintype.card J + (errors (target w) (output u)).card := by
  classical
  let E := errors (target w) (output u)
  let S := Finset.univ.filter (fun p : Lab I => labelWeight w p ≠ 0)
  let anchor (i : J) : Option (Lab I) :=
    if h : ∃ p, reading (u i).eval p ≠ 0 then some h.choose else none
  let marks (p : Lab I) (z : J ⊕ ↥E) : Prop :=
    match z with
    | .inl i => anchor i = some p
    | .inr x => ∃ h q, x.val = cross h p q
  have assign (p : ↥S) : ∃ z, marks p.val z := by
    have hw : labelWeight w p.val ≠ 0 := (Finset.mem_filter.mp p.property).2
    by_cases hy : reading (output u) p.val = 0
    · have he : point p.val ∈ E := by
        apply Finset.mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        change reading (target w) p.val ≠ reading (output u) p.val
        rwa [reading_target, hy]
      exact ⟨.inr ⟨_,he⟩, true,p.val,(cross_self _ _).symm⟩
    · unfold reading at hy
      rw [coords_output] at hy
      obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      have hex : ∃ q, reading (u i).eval q ≠ 0 := ⟨p.val,hi⟩
      let q := hex.choose
      have ha : anchor i = some q := dite_eq_left hex
      by_cases he : p.val = q
      · exact ⟨.inl i, he.symm ▸ ha⟩
      · let x := cross (u i).isH p.val q
        have hx : coords (u i).eval x ≠ 0 := by
          have hprod : reading (u i).eval p.val * reading (u i).eval q ≠ 0 :=
            mul_ne_zero hi hex.choose_spec
          rw [term_cross] at hprod
          exact left_ne_zero_of_mul hprod
        have herr : x ∈ E := by
          apply Finset.mem_filter.mpr
          refine ⟨mem_univ _, ?_⟩
          change coords (target w) x ≠ coords (output u) x
          rw [target_off w x (off_cross _ he)]
          exact (hn i x hx).symm
        exact ⟨.inr ⟨x,herr⟩, (u i).isH, q, rfl⟩
  choose f hf using assign
  have hinj : Function.Injective f := by
    intro p r h
    have hp := hf p
    have hr := hf r
    rw [h] at hp
    apply Subtype.ext
    cases e : f r with
    | inl i =>
      rw [e] at hp hr
      exact Option.some.inj (Eq.trans (Eq.symm hp) hr)
    | inr x =>
      rw [e] at hp hr
      obtain ⟨b,q,hq⟩ := hp
      obtain ⟨c,s,hs⟩ := hr
      exact (cross_identifies (hq.symm.trans hs)).1
  have hh := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at hh
  exact hh

variable [LinearOrder K] [IsStrictOrderedRing K]

def TermsNonneg (u : J → Term I K) : Prop := ∀ i x, 0 ≤ coords (u i).eval x

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem TermsNonneg.noCancel {u : J → Term I K} (h : TermsNonneg u) : NoCancel u := by
  intro i x hi hz
  rw [coords_output] at hz
  exact hi ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j x)).mp hz i (mem_univ _))

variable [Fintype L] [Fintype M]

omit [Fintype I] [Fintype M] [DecidableEq I] [DecidableEq K] in
theorem nonneg_terms (r : M → RingData I L K) (h : ∀ i, (r i).Nonneg) :
    TermsNonneg (terms r) :=
  fun i _ => RingData.term_nonneg _ (h i.1) i.2 _ _ _ _

theorem count_nonneg (w : I → I → I → I → K) (r : M → RingData I L K)
    (h : ∀ i, (r i).Nonneg) :
    countLabels w ≤ Fintype.card M * Fintype.card I ^ 2 +
      (errors (target w) (network r)).card := by
  rw [network_expand]
  simpa only [Fintype.card_prod, pow_two] using
    count_nocancel w (terms r) (nonneg_terms r h).noCancel
end ATG
