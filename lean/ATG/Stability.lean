import ATG.Optimal

/-!
# Sharp stability at a gap in the target weights

Keep exactly R labels. If the kept weights are at least a > 0 and
the discarded weights at most b ≤ a, excess loss is at least
(1 - b/a) times squared distance to the truncated target.
The proof inflates only the discarded coordinates by a/b.
-/
namespace ATG
open Finset
noncomputable section
variable {I M L : Type} [DecidableEq I]

def boost (w : I → I → I → I → ℝ) (S : Finset (Lab I)) (k : ℝ) :
    I → I → I → I → ℝ :=
  fun a b c j => if (a,b,c,j) ∈ S then w a b c j else k * w a b c j

theorem boost_value (w : I → I → I → I → ℝ) (S : Finset (Lab I)) (k : ℝ) (p : Lab I) :
    labelWeight (boost w S k) p =
      if p ∈ S then labelWeight w p else k * labelWeight w p := rfl

theorem target_boost (w : I → I → I → I → ℝ) (S : Finset (Lab I)) (k : ℝ)
    (x : Query I) :
    coords (target (boost w S k)) x = coords (target (trim w S)) x +
      k * (coords (target w) x - coords (target (trim w S)) x) := by
  by_cases he : ∃ p, x = point p
  · obtain ⟨p,rfl⟩ := he
    have eq (v : I → I → I → I → ℝ) : coords (target v) (point p) = labelWeight v p :=
      reading_target v p
    simp only [eq,boost_value,trim_value]
    split <;> simp
  · push Not at he
    simp [target_off _ _ he]

variable [Fintype I]

omit [DecidableEq I] in
theorem interpolate_energy (T Z W Y : Tensor I ℝ) (k : ℝ)
    (hW : ∀ x, coords W x = coords Z x + k * (coords T x - coords Z x)) :
    energy (W - Y) - energy (W - Z) =
    k * (energy (T - Y) - energy (T - Z)) - (k - 1) * energy (Z - Y) := by
  simp only [energy_queries, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have h (A B : Tensor I ℝ) : coords (A - B) x = coords A x - coords B x := rfl
  simp only [h, hW]
  ring

structure Cutoff (w : I → I → I → I → ℝ) (R : ℕ) (S : Finset (Lab I)) (a b : ℝ) : Prop where
  weights : ∀ p, 0 ≤ labelWeight w p
  positive : 0 < a
  nonneg : 0 ≤ b
  ordered : b ≤ a
  size : S.card = R
  inside : ∀ p ∈ S, a ≤ labelWeight w p
  outside : ∀ p, p ∉ S → labelWeight w p ≤ b

variable {w : I → I → I → I → ℝ} {S : Finset (Lab I)} {R : ℕ} {a b : ℝ}

theorem Cutoff.inflated (h : Cutoff w R S a b) (hb : 0 < b) :
    clipped (boost w S (a / b)) a =
      (R : ℝ) * a ^ 2 + energy (target (boost w S (a / b)) - target (trim w S)) := by
  have he : trim (boost w S (a / b)) S = trim w S := by
    funext i j k l
    by_cases hp : (i,j,k,l) ∈ S <;> simp [trim,boost,hp]
  have hs : ∑ p : Lab I, (if p ∈ S then a ^ 2 else 0) = (R : ℝ) * a ^ 2 := by
    simp [h.size]
  rw [← hs, ← he, trim_energy, tailLoss, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [boost_value]
  by_cases hp : p ∈ S
  · simp only [hp,↓reduceIte,add_zero]
    exact min_eq_right (pow_le_pow_left₀ h.positive.le (h.inside p hp) 2)
  · simp only [hp,↓reduceIte,zero_add]
    have hd : 0 ≤ a / b := div_nonneg h.positive.le hb.le
    have hh := mul_le_mul_of_nonneg_left (h.outside p hp) hd
    rw [div_mul_cancel₀ a hb.ne'] at hh
    exact min_eq_left (pow_le_pow_left₀ (mul_nonneg hd (h.weights p)) hh 2)
omit [DecidableEq I] in
theorem energy_le_zero {T Y : Tensor I ℝ} (h : energy (T - Y) ≤ 0) : Y = T := by
  rw [energy_queries] at h
  funext A B C D
  have hl := Finset.single_le_sum
    (f := fun x => (coords (T - Y) x) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (A,B,C,D))
  have he : (T A B C D - Y A B C D) ^ 2 = (0 : ℝ) := le_antisymm (hl.trans h) (sq_nonneg _)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp he)).symm

variable [Fintype M] [Fintype L]

theorem Cutoff.stability (h : Cutoff w (Fintype.card M * Fintype.card I ^ 2) S a b)
    (r : M → RingData I L ℝ) (hr : ∀ i, (r i).Nonneg) :
    (a - b) * energy (target (trim w S) - network r) ≤
      a * (energy (target w - network r) - tailLoss w S) := by
  rw [← trim_energy]
  rcases h.nonneg.eq_or_lt with he | hb
  · have hw : trim w S = w := by
      funext i j k l
      by_cases hp : (i,j,k,l) ∈ S
      · simp [trim,hp]
      · have hh := le_antisymm ((h.outside _ hp).trans he.ge) (h.weights _)
        simpa only [trim,hp,↓reduceIte] using (show 0 = w i j k l from hh.symm)
    rw [hw, ← he, sub_self]
    have hz : energy (0 : Tensor I ℝ) = 0 := by simp [energy_queries,coords]
    rw [hz, sub_zero, sub_zero]
  · have hi := threshold_ring (boost w S (a / b)) r hr h.positive.le
    rw [h.inflated hb] at hi
    have hn := sub_nonneg.mpr (le_of_add_le_add_left hi)
    rw [interpolate_energy _ _ _ _ _ (target_boost w S (a / b))] at hn
    have hx := mul_nonneg hb.le hn
    have hscale : b * (a / b) = a := by rw [mul_comm,div_mul_cancel₀ _ hb.ne']
    rw [mul_sub b, ← mul_assoc b, hscale, ← mul_assoc b, mul_sub b, hscale, mul_one] at hx
    exact sub_nonneg.mp hx

theorem Cutoff.unique (h : Cutoff w (Fintype.card M * Fintype.card I ^ 2) S a b)
    (gap : b < a) (r : M → RingData I L ℝ) (hr : ∀ i, (r i).Nonneg)
    (best : energy (target w - network r) ≤ tailLoss w S) :
    network r = target (trim w S) := by
  apply energy_le_zero
  apply le_of_mul_le_mul_left _ (sub_pos.mpr gap)
  rw [mul_zero]
  exact (h.stability r hr).trans (mul_nonpos_of_nonneg_of_nonpos h.positive.le (sub_nonpos.mpr best))

end
end ATG
