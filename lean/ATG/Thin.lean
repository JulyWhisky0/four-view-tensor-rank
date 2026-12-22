import ATG.Curve

/-!
# Strong-edge compression for complete (a,c) tiles

A chosen slot (m,i,j) holds the label (j,b,i,d m). The first site
only needs i and the third only j. Thus each pair can use one strong
address per weak symbol, plus one extra address at a single special slot.
-/
namespace ATG.Blend
open Finset
noncomputable section
variable {I M L : Type} [DecidableEq I] [DecidableEq L] [DecidableEq M]

structure Port (I L : Type) where
  tag : I → L
  spare : L
  read : L → I
  fresh : ∀ i, tag i ≠ spare
  decode : ∀ i, read (tag i) = i

omit [DecidableEq I] [DecidableEq L] in
theorem exists_port [Fintype I] [Nonempty I] [Fintype L]
    (h : Fintype.card I + 1 ≤ Fintype.card L) : Nonempty (Port I L) := by
  have hc : Fintype.card (Option I) ≤ Fintype.card L := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let tag := fun i => e (some i)
  have hi : Function.Injective tag := e.injective.comp (Option.some_injective I)
  exact ⟨tag,e none,Function.invFun tag,fun i => e.injective.ne (by simp), fun i => Function.leftInverse_invFun hi i⟩

def tile (b : I) (d : M → I) (u : Slots M I) : Lab I := (u.2.2,b,u.2.1,d u.1)

omit [DecidableEq I] [DecidableEq M] in
theorem tile_inj (b : I) {d : M → I} (hd : Function.Injective d) :
    Function.Injective (tile b d) := by
  rintro ⟨m,i,j⟩ ⟨n,u,v⟩ h
  simp only [tile,Prod.mk.injEq] at h ⊢
  exact ⟨hd h.2.2.2,h.2.2.1,h.1⟩

def writer (e : Port I L) (F : I → Site I) (Q : Site I) (i₀ : I)
    (A : Site I) (i : I) (k : L) : ℝ :=
  (if k = e.tag i then if A = F i then 1 else 0 else 0) +
  (if k = e.spare then if i = i₀ ∧ A = Q then 1 else 0 else 0)

def reader (e : Port I L) (G : I → I → Site I) (Q : Site I)
    (i₀ j₀ : I) (m m₀ : M) (s t : ℝ) (B : Site I) (j : I) (k : L) : ℝ :=
  if k = e.spare then if m = m₀ ∧ j = j₀ ∧ B = Q then t else 0
  else if B = G (e.read k) j then
    if m = m₀ ∧ e.read k = i₀ ∧ j = j₀ then s else 1
  else 0

theorem slim_channel [Fintype L] (e : Port I L) (F : I → Site I) (G : I → I → Site I)
    (Q U : Site I) (i₀ j₀ : I) (m m₀ : M) (s t : ℝ) (A B : Site I) (i j : I) :
    ∑ k, writer e F Q i₀ A i k * reader e G U i₀ j₀ m m₀ s t B j k =
      if m = m₀ ∧ i = i₀ ∧ j = j₀ then
        s * (if A = F i ∧ B = G i j then 1 else 0) + t * (if A = Q ∧ B = U then 1 else 0)
      else if A = F i ∧ B = G i j then 1 else 0 := by
  simp only [writer,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq',mem_univ,↓reduceIte]
  simp only [reader,e.fresh,e.decode,↓reduceIte,one_mul]
  split_ifs <;> simp_all
  grind

def thin (e : Port I L) (b : I) (d : M → I) (z : Slots M I) (q : Lab I)
    (s t : ℝ) (m : M) : RingData I L ℝ where
  horizontal := true
  a A i k := writer e (fun u => (b,u,d m)) (qa q) z.2.1 A i k
  b B k j := reader e (fun u v => (v,u,d m)) (qb q) z.2.1 z.2.2 m z.1 s t B j k
  c C j k := writer e (fun v => (v,b,d m)) (qc q) z.2.2 C j k
  d D k i := reader e (fun v u => (v,u,b)) (qd q) z.2.2 z.2.1 m z.1 s t D i k

omit [DecidableEq M] in
theorem writer_pos (e : Port I L) (F : I → Site I) (Q : Site I) (i₀ : I)
    (A : Site I) (i : I) (k : L) : 0 ≤ writer e F Q i₀ A i k := by
  unfold writer
  apply add_nonneg <;> split_ifs <;> first | exact le_rfl | exact zero_le_one

theorem reader_pos (e : Port I L) (G : I → I → Site I) (Q : Site I)
    (i₀ j₀ : I) (m m₀ : M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (B : Site I) (j : I) (k : L) : 0 ≤ reader e G Q i₀ j₀ m m₀ s t B j k := by
  unfold reader
  split_ifs <;> first | exact hs | exact ht | exact le_rfl | exact zero_le_one

theorem thin_nonneg (e : Port I L) (b : I) (d : M → I) (z : Slots M I) (q : Lab I)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (m : M) :
    (thin e b d z q s t m).Nonneg := by
  simp only [RingData.Nonneg,thin]
  exact ⟨fun _ _ _ => writer_pos .., fun B k j => reader_pos e _ _ _ _ m z.1 hs ht B j k,
    fun _ _ _ => writer_pos ..,fun D k i => reader_pos e _ _ _ _ m z.1 hs ht D i k⟩

variable [Fintype L]
theorem thin_slot (e : Port I L) (b : I) (d : M → I) (z : Slots M I) (q : Lab I)
    (s t : ℝ) (u : Slots M I) (x : Query I) :
    coords (terms (thin e b d z q s t) u).eval x =
      if u = z then coords (rectangle (tile b d z) q s t) x
      else if x = point (tile b d u) then 1 else 0 := by
  obtain ⟨m,i,j⟩ := u
  obtain ⟨n,k,l⟩ := z
  simp only [coords,terms,RingData.term,thin,↓reduceIte,Term.eval,slim_channel,Prod.mk.injEq]
  have he : (m = n ∧ j = l ∧ i = k) ↔ (m = n ∧ i = k ∧ j = l) := by tauto
  simp only [he]
  have flip (a c : Site I) :
      (if x.2.2.1 = a ∧ x.2.2.2 = c then (1:ℝ) else 0) =
      (if x.2.2.2 = c ∧ x.2.2.1 = a then (1:ℝ) else 0) := by
    simp [and_comm]
  by_cases h : m = n ∧ i = k ∧ j = l
  · obtain ⟨rfl,rfl,rfl⟩ := h
    simp only [true_and,↓reduceIte,rectangle,front,back,pair]
    rw [flip,flip]
    rfl
  · simp only [h,↓reduceIte]
    rw [flip]
    exact cell (tile b d (m,i,j)) (tile b d (m,i,j)) x

variable [Fintype I] [Fintype M]

def panel (b : I) (d : M → I) : Finset (Lab I) := univ.image (tile b d)

omit [DecidableEq M] in
theorem panel_card (b : I) {d : M → I} (hd : Function.Injective d) :
    (panel b d).card = Fintype.card M * Fintype.card I ^ 2 := by
  rw [panel,card_image_of_injective _ (tile_inj b hd),card_univ]
  simp [Slots, Fintype.card_prod,pow_two]

theorem thin_eval (e : Port I L) (b : I) {d : M → I} (hd : Function.Injective d)
    (z : Slots M I) (q : Lab I) (s t : ℝ) :
    network (thin e b d z q s t) = mix (panel b d) (tile b d z) q s t := by
  rw [network_expand]
  let f := tile b d
  let p := f z
  let S := panel b d
  have hp : p ∈ S := Finset.mem_image_of_mem _ (mem_univ _)
  let r := thin e b d z q s t
  suffices he : ∀ x, coords (output (terms r)) x = coords (mix S p q s t) x by
    funext A B C D
    exact he (A,B,C,D)
  intro x
  let g (u : Lab I) : ℝ :=
    if u = p then coords (rectangle p q s t) x else if x = point u then 1 else 0
  have hsum : ∑ k, g (f k) = ∑ a ∈ S, g a :=
    (Finset.sum_image (f := g) (s := univ) (tile_inj b hd).injOn).symm
  rw [coords_output]
  refine Eq.trans (b := ∑ k, g (f k)) ?_ ?_
  · apply Finset.sum_congr rfl
    intro k _
    unfold r
    rw [thin_slot]
    simp only [g,p,f,(tile_inj b hd).eq_iff]
  · rw [hsum,← Finset.add_sum_erase _ _ hp,add_comm]
    change _ = coords (unitTarget (S.erase p)) x + coords (rectangle p q s t) x
    rw [unit_sum]
    refine congrArg₂ (· + ·) ?_ (by simp [g])
    exact Finset.sum_congr rfl fun u hu => by simp [g,(mem_erase.mp hu).1]
end
end ATG.Blend
