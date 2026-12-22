import ATG.Penalty

/-!
# Expanding the same route by fixing the opposite pair of edges
No equality between the dimensions of the two types of edge is assumed.
-/
namespace ATG
open Finset
variable {I L M : Type}

theorem cross_oriented {h h' : Bool} {p q r s : Lab I} (hn : p ≠ q)
    (he : cross h p q = cross h' r s) : h = h' := by
  obtain ⟨rfl,rfl⟩ := cross_identifies he
  obtain ⟨a,b,c,j⟩ := p
  obtain ⟨u,v,w,k⟩ := q
  cases h <;> cases h' <;>
    simp only [cross,Bool.false_eq_true,↓reduceIte,qb,qd,Prod.mk.injEq] at he ⊢ <;> grind

variable [Fintype I] [Fintype L]

def RingData.opposite (r : RingData I L ℝ) (p : L × L) : Term I ℝ :=
  if r.horizontal then
    .ver (fun A D => ∑ i, r.a A i p.1 * r.d D p.2 i)
      (fun C B => ∑ j, r.c C j p.2 * r.b B p.1 j)
  else
    .hor (fun A B => ∑ i, r.a A i p.1 * r.b B p.2 i)
      (fun C D => ∑ j, r.c C j p.2 * r.d D p.1 j)

omit [Fintype L] in
theorem RingData.opposite_pos (r : RingData I L ℝ) (hr : r.Nonneg)
    (p : L × L) (x : Query I) : 0 ≤ coords (r.opposite p).eval x := by
  obtain ⟨ha,hb,hc,hd⟩ := hr
  unfold opposite
  split
  · exact mul_nonneg (sum_nonneg fun _ _ => mul_nonneg (ha ..) (hd ..))
      (sum_nonneg fun _ _ => mul_nonneg (hc ..) (hb ..))
  · exact mul_nonneg (sum_nonneg fun _ _ => mul_nonneg (ha ..) (hb ..))
      (sum_nonneg fun _ _ => mul_nonneg (hc ..) (hd ..))

theorem RingData.flip_expand (r : RingData I L ℝ) :
    r.eval = output r.opposite := by
  funext A B C D
  have flip_sum (f : I → I → L → L → ℝ) :
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    have hh := sum_comm (s := univ) (t := univ)
      (f := fun (p : I × I) (q : L × L) => f p.1 p.2 q.1 q.2)
    simpa only [Fintype.sum_prod_type] using hh
  rw [RingData.eval,flip_sum,output,Fintype.sum_prod_type]
  cases h : r.horizontal <;>
    simp only [opposite,h,Bool.false_eq_true,↓reduceIte,Term.eval,Finset.sum_apply,sum_mul_sum] <;>
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ =>
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_ <;> ring

variable [Fintype M] [DecidableEq I]
  {w : I → I → I → I → ℝ} {τ : ℝ} {r : M → RingData I L ℝ}

theorem Tight.no_reverse (h : Tight w τ (terms r)) (m : M)
    {p q : Lab I} (hn : p ≠ q) :
    coords (r m).eval (cross (!(r m).horizontal) p q) = 0 := by
  have he : (r m).eval = output (r m).term := (r m).expand
  rw [he,coords_output]
  apply sum_eq_zero
  intro z _
  apply (h.grid (m,z)).outside
  intro a b hh
  have ho := cross_oriented hn hh
  have ht : (terms r (m,z)).isH = (r m).horizontal := by
    cases hv : (r m).horizontal <;> simp [terms,RingData.term,hv,Term.isH]
  rw [ht] at ho
  cases hv : (r m).horizontal <;> simp [hv] at ho

theorem Tight.one_per_address (h : Tight w τ (terms r)) (hr : ∀ m, (r m).Nonneg) (m : M)
    (z : L × L) {p q : Lab I} (hp : reading ((r m).opposite z).eval p ≠ 0)
    (hq : reading ((r m).opposite z).eval q ≠ 0) : p = q := by
  by_contra hn
  have hv := mul_ne_zero hp hq
  rw [term_cross] at hv
  have ho : (((r m).opposite z).isH) = !(r m).horizontal := by
    cases hx : (r m).horizontal <;> simp [RingData.opposite,hx,Term.isH]
  rw [ho] at hv
  have hpos : TermsNonneg (r m).opposite := (r m).opposite_pos (hr m)
  have hh := hpos.noCancel z _ (left_ne_zero_of_mul hv)
  rw [← (r m).flip_expand] at hh
  exact hh (h.no_reverse m hn)

theorem Tight.address_bound (h : Tight w τ (terms r)) (hr : ∀ m, (r m).Nonneg) :
    (hits w (output (terms r))).card ≤ Fintype.card M * Fintype.card L ^ 2 := by
  let S := hits w (output (terms r))
  have ha (p : ↥S) : ∃ z : M × L × L,
      reading ((r z.1).opposite z.2).eval p.val ≠ 0 := by
    have hp : reading (output (terms r)) p.val ≠ 0 := (mem_filter.mp p.property).2
    rw [← network_expand,reading,network] at hp
    simp only [coords,Finset.sum_apply] at hp
    obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero hp
    change coords (r m).eval (point p.val) ≠ 0 at hm
    rw [(r m).flip_expand,coords_output] at hm
    obtain ⟨z,_,hz⟩ := exists_ne_zero_of_sum_ne_zero hm
    exact ⟨(m,z),hz⟩
  choose f hf using ha
  have hin : Function.Injective f := by
    intro p q he
    have hp := hf p
    rw [he] at hp
    exact Subtype.ext (h.one_per_address hr _ _ hp (hf q))
  have hh := Fintype.card_le_of_injective f hin
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_prod,← pow_two] at hh
  exact hh

end ATG
