import ATG.Blend

/-!
# A horizontal ring with one additional strong-edge address

The usual ordered pair is transmitted at 'some (i,j)'. The spare
address 'none' adds label q only at a single designated slot z.
Both sides use the same two amplitudes. Weak dimensions are unchanged.
-/
namespace ATG.Blend
open Finset
noncomputable section

abbrev Address (I : Type) := Option (I × I)
abbrev Slots (M I : Type) := M × I × I
variable {I M : Type} [DecidableEq I] [DecidableEq M]

def send (α : Lab I → Site I) (f : Slots M I → Lab I) (z : Slots M I)
    (q : Lab I) (s t : ℝ) (m : M) (A : Site I) (i : I) : Address I → ℝ
  | some u => if u.1 = i ∧ A = α (f (m,u)) then if (m,u) = z then s else 1 else 0
  | none => if m = z.1 ∧ i = z.2.1 ∧ A = α q then t else 0

def recv (β : Lab I → Site I) (f : Slots M I → Lab I) (z : Slots M I)
    (q : Lab I) (m : M) (B : Site I) (j : I) : Address I → ℝ
  | some u => if u.2 = j ∧ B = β (f (m,u)) then 1 else 0
  | none => if j = z.2.2 ∧ B = β q then 1 else 0

def line (f : Slots M I → Lab I) (z : Slots M I) (q : Lab I) (s t : ℝ) (m : M) :
    RingData I (Address I) ℝ where
  horizontal := true
  a A i k := send qa f z q s t m A i k
  b B k j := recv qb f z q m B j k
  c C j l := recv qc f z q m C j l
  d D l i := send qd f z q s t m D i l

theorem line_nonneg (f : Slots M I → Lab I) (z : Slots M I) (q : Lab I)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (m : M) : (line f z q s t m).Nonneg := by
  have send_pos (α : Lab I → Site I) (A : Site I) (i : I) (k : Address I) :
      0 ≤ send α f z q s t m A i k := by
    cases k <;> simp only [send] <;> split_ifs <;> first | exact hs | exact ht | exact le_rfl | exact zero_le_one
  have recv_pos (β : Lab I → Site I) (B : Site I) (j : I) (k : Address I) :
      0 ≤ recv β f z q m B j k := by
    cases k <;> simp only [recv] <;> split_ifs <;> first | exact le_rfl | exact zero_le_one
  exact ⟨send_pos qa,fun B k j => recv_pos qb B j k,recv_pos qc,fun D l i => send_pos qd D i l⟩

variable [Fintype I]

theorem channel (α β : Lab I → Site I) (f : Slots M I → Lab I) (z : Slots M I)
    (q : Lab I) (s t : ℝ) (m : M) (A B : Site I) (i j : I) :
    (∑ k : Address I, send α f z q s t m A i k * recv β f z q m B j k) =
      if (m,i,j) = z then s * pair α β (f (m,i,j)) A B + t * pair α β q A B
      else pair α β (f (m,i,j)) A B := by
  rw [Fintype.sum_option,Finset.sum_eq_single (i,j)]
  · obtain ⟨m',i',j'⟩ := z
    simp only [send,recv,Prod.mk.injEq, true_and,pair]
    by_cases hm : m = m' ∧ i = i' ∧ j = j'
    · obtain ⟨rfl,rfl,rfl⟩ := hm
      simp only [true_and, ↓reduceIte]
      split_ifs <;> simp_all
      ring
    · by_cases h₁ : m = m' ∧ i = i'
      · have hj : j ≠ j' := fun h => hm ⟨h₁.1,h₁.2,h⟩
        simp only [hj,false_and,↓reduceIte,mul_zero,zero_add]
        split_ifs <;> simp_all
      · have hf : ¬(m = m' ∧ i = i' ∧ A = α q) := fun h => h₁ ⟨h.1,h.2.1⟩
        simp only [hf,hm,↓reduceIte,zero_mul,zero_add]
        split_ifs <;> simp_all
  · rintro ⟨u,v⟩ _ h
    by_cases hu : u = i
    · have hv : v ≠ j := fun e => h (Prod.ext hu e)
      simp [recv,hv]
    · simp [send,hu]
  · simp

theorem slot_value (f : Slots M I → Lab I) (z : Slots M I) (q : Lab I)
    (s t : ℝ) (k : Slots M I) (x : Query I) :
    coords (terms (line f z q s t) k).eval x =
      if k = z then coords (rectangle (f z) q s t) x
      else if x = point (f k) then 1 else 0 := by
  obtain ⟨m,i,j⟩ := k
  change (∑ h, send qa f z q s t m x.1 i h * recv qb f z q m x.2.1 j h) *
    (∑ h, recv qc f z q m x.2.2.1 j h * send qd f z q s t m x.2.2.2 i h) = _
  have hswap (h : Address I) :
      recv qc f z q m x.2.2.1 j h * send qd f z q s t m x.2.2.2 i h =
      send qd f z q s t m x.2.2.2 i h * recv qc f z q m x.2.2.1 j h := mul_comm _ _
  simp only [hswap,channel]
  by_cases he : (m,i,j) = z
  · rw [ite_eq_left he,ite_eq_left he,ite_eq_left he,he]
    rfl
  · rw [ite_eq_right he,ite_eq_right he,ite_eq_right he]
    exact cell _ _ x

variable [Fintype M]

omit [DecidableEq M] in
theorem realize {S : Finset (Lab I)} (hc : S.card = Fintype.card M * Fintype.card I ^ 2)
    {p q : Lab I} (hp : p ∈ S) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ r : M → RingData I (Address I) ℝ, (∀ i, (r i).Nonneg ∧ (r i).horizontal = true) ∧
      network r = mix S p q s t := by
  classical
  let e : Slots M I ≃ ↥S := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,hc]
    simp [Slots,Fintype.card_prod,pow_two])
  let z := e.symm ⟨p,hp⟩
  let f (k : Slots M I) := (e k).val
  have hz : f z = p := by simp [f,z]
  have hinj : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨line f z q s t,fun m => ⟨line_nonneg f z q hs ht m,rfl⟩,?_⟩
  rw [network_expand]
  suffices he : ∀ x, coords (output (terms (line f z q s t))) x = coords (mix S p q s t) x by
    funext A B C D
    exact he (A,B,C,D)
  intro x
  let g (b : Lab I) : ℝ :=
    if b = p then coords (rectangle p q s t) x else if x = point b then 1 else 0
  rw [coords_output]
  have hsum : ∑ k, g (f k) = ∑ b ∈ S, g b :=
    (e.sum_comp (fun b => g b.val)).trans (Finset.sum_coe_sort S g)
  refine Eq.trans (b := ∑ k, g (f k)) ?_ ?_
  · apply Finset.sum_congr rfl
    intro k _
    rw [slot_value,hz]
    have hi : f k = p ↔ k = z := hz ▸ hinj.eq_iff
    simp only [g,hi]
  · rw [hsum,← Finset.add_sum_erase _ _ hp,add_comm]
    change _ = coords (unitTarget (S.erase p)) x + coords (rectangle p q s t) x
    rw [unit_sum]
    refine congrArg₂ (· + ·) ?_ (by simp [g])
    exact Finset.sum_congr rfl fun b hb => by simp [g,(mem_erase.mp hb).1]

end
end ATG.Blend
