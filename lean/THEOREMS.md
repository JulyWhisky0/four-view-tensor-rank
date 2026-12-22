# 具名定理索引

共 336 条。每个类型签名由 Lean 直接输出。链接给出原始文件和行号，公理记录来自本次 `#print axioms`。

[返回复核说明](README.md) · [中文证明稿](proof.pdf) · [纯文本签名](logs/statements.txt) · [公理报告](logs/Audit.txt)

## 公理汇总

| 依赖 | 定理数 |
| --- | --- |
| propext, Classical.choice, Quot.sound | 296 |
| propext | 23 |
| propext, Quot.sound | 14 |
| 无 | 3 |

## 速查

[Package](#package) · [SurveyLevels](#surveylevels) · [DirectedLevels](#directedlevels) · [SurveyCapacity](#surveycapacity) · [Survey](#survey) · [Capacity](#capacity)

[Extremes](#extremes) · [Levels](#levels) · [Penalty](#penalty) · [BlockCount](#blockcount) · [Blocks](#blocks) · [Equality](#equality)

[Gap](#gap) · [Optimal](#optimal) · [Strict](#strict) · [Contraction](#contraction) · [Isolation](#isolation) · [Generic](#generic)

[Hamming](#hamming) · [Factor](#factor) · [Ring](#ring) · [Positive](#positive) · [Route](#route) · [Packing](#packing)

[Border](#border) · [Cross](#cross) · [Counting](#counting) · [Closure](#closure) · [Energy](#energy) · [Signs](#signs)

[Compression](#compression) · [Partial](#partial) · [Frobenius](#frobenius) · [Score](#score) · [Threshold](#threshold) · [Largest](#largest)

[Trim](#trim) · [FixedTest](#fixedtest) · [Grid](#grid) · [Exclusive](#exclusive) · [ExtraErrors](#extraerrors) · [Opposite](#opposite)

[MaskedOpt](#maskedopt) · [Stability](#stability) · [Sharpness](#sharpness) · [Collision](#collision) · [Winners](#winners) · [Blend](#blend)

[BlendRoute](#blendroute) · [BlendLoss](#blendloss) · [Curve](#curve) · [Thin](#thin) · [BlendErrors](#blenderrors) · [Plain](#plain)

[Oriented](#oriented) · [PanelCurve](#panelcurve) · [Examples](#examples) · [SurveyCount](#surveycount) · [Area](#area) · [Coordinates](#coordinates)

[Cameras](#cameras) · [Tally](#tally) · [SurveyWinners](#surveywinners) · [SurveyTiles](#surveytiles) · [SurveyCurve](#surveycurve) · [Patch](#patch)

[PatchRoute](#patchroute) · [Allocate](#allocate) · [Balance](#balance) · [Prescribed](#prescribed)

## Package

### ATG.Survey.hv_order

[ATG/Package.lean 第 17 行](ATG/Package.lean#L17)　公理依赖为 propext

~~~lean
ATG.Survey.hv_order : ATG.Survey.hv 0 = true ∧ ATG.Survey.hv 1 = false
~~~

### ATG.Survey.package_winners

[ATG/Package.lean 第 19 行](ATG/Package.lean#L19)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.package_winners : (ATG.Survey.areaMask.fixedWinners ATG.Survey.hv).ncard = Nat.choose 1333922 2312
~~~

### ATG.Survey.package_joint

[ATG/Package.lean 第 24 行](ATG/Package.lean#L24)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.package_joint (L : Type) [Fintype L] :
  (∃ r,
      (∀ (i : Fin 2), (r i).Nonneg ∧ (r i).horizontal = ATG.Survey.hv i) ∧
        (ATG.Survey.areaMask.mistakes r).card = 1331610 ∧ ATG.Survey.areaMask.errorEnergy (ATG.network r) = 1331610) ↔
    34 ≤ Fintype.card L
~~~

### ATG.Survey.package_curve

[ATG/Package.lean 第 39 行](ATG/Package.lean#L39)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.package_curve (L : Type) [Fintype L] (hl : 35 ≤ Fintype.card L) (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
  ∃ r,
    (∀ (i : Fin 2), (r i).Nonneg ∧ (r i).horizontal = ATG.Survey.hv i) ∧
      ATG.reading (ATG.Survey.areaMask.apply (ATG.network r)) (0, 0, 0, 0) = x ∧
        ATG.Survey.areaMask.errorEnergy (ATG.network r) = 1331610 ∧ (ATG.Survey.areaMask.mistakes r).card = 1331613
~~~

### ATG.Survey.package_first_two

[ATG/Package.lean 第 51 行](ATG/Package.lean#L51)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.package_first_two (L : Type) [Fintype L] (e : ℕ) (he : e ≤ 1331613) :
  (∃ r,
      (∀ (i : Fin 2), (r i).Nonneg ∧ (r i).horizontal = ATG.Survey.hv i) ∧
        ATG.Survey.areaMask.errorEnergy (ATG.network r) = 1331610 ∧ (ATG.Survey.areaMask.mistakes r).card = e) ↔
    34 ≤ Fintype.card L ∧ e = 1331610 ∨ 35 ≤ Fintype.card L ∧ e = 1331613
~~~

### ATG.Survey.standard_package

[ATG/Package.lean 第 64 行](ATG/Package.lean#L64)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.standard_package (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
  ∃ r,
    (∀ (i : Fin 2), (r i).Nonneg) ∧
      (r 0).horizontal = true ∧
        (r 1).horizontal = false ∧
          ATG.reading (ATG.Survey.mask.apply (ATG.network r)) (0, 0, 0, 0) = x ∧
            ATG.Survey.mask.errorEnergy (ATG.network r) = 1331610 ∧ (ATG.Survey.mask.mistakes r).card = 1331613
~~~

### ATG.Survey.large_package_all_hits

[ATG/Package.lean 第 73 行](ATG/Package.lean#L73)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.large_package_all_hits :
  IsLeast (ATG.Survey.areaMask.directedAt ATG.Survey.hv 1333922) 769614242 ∧
    IsGreatest (ATG.Survey.areaMask.directedAt ATG.Survey.hv 1333922) 1773187855321
~~~

## SurveyLevels

### ATG.Survey.levels

[ATG/SurveyLevels.lean 第 13 行](ATG/SurveyLevels.lean#L13)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.levels (k e : ℕ) :
  e ∈ ATG.Survey.areaMask.levelsAt (Fin 2) k ↔
    k ≤ 1333922 ∧ ∃ t, k = 2312 + ∑ i, t i ∧ e + 2312 = 1333922 + ∑ i, ATG.penalty (t i)
~~~

### ATG.Survey.all_hits

[ATG/SurveyLevels.lean 第 23 行](ATG/SurveyLevels.lean#L23)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.all_hits :
  IsLeast (ATG.Survey.areaMask.levelsAt (Fin 2) 1333922) 769614242 ∧
    IsGreatest (ATG.Survey.areaMask.levelsAt (Fin 2) 1333922) 1773187855321
~~~

### ATG.Survey.worst

[ATG/SurveyLevels.lean 第 34 行](ATG/SurveyLevels.lean#L34)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.worst : IsGreatest (ATG.Survey.areaMask.energyLevels (Fin 2)) 1773187855321
~~~

## DirectedLevels

### ATG.Mask.directedAt_eq

[ATG/DirectedLevels.lean 第 17 行](ATG/DirectedLevels.lean#L17)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.directedAt_eq {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] (m : ATG.Mask I) (o : M → Bool)
  (hn : Fintype.card M * Fintype.card I ^ 2 ≤ ATG.countLabels m.weight) (k : ℕ) : m.directedAt o k = m.levelsAt M k
~~~

### ATG.Mask.directed_all

[ATG/DirectedLevels.lean 第 29 行](ATG/DirectedLevels.lean#L29)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.directed_all {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] (m : ATG.Mask I) (o : M → Bool)
  (hn : Fintype.card M * Fintype.card I ^ 2 ≤ ATG.countLabels m.weight) :
  {e |
      ∃ r,
        (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = o i) ∧
          m.errorEnergy (ATG.network r) = ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2) ∧
            (m.mistakes r).card = e} =
    m.energyLevels M
~~~

## SurveyCapacity

### ATG.Survey.capacity

[ATG/SurveyCapacity.lean 第 13 行](ATG/SurveyCapacity.lean#L13)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.capacity {L : Type} [Fintype L] {r : Fin 2 → ATG.RingData (Fin 34) L ℝ} (hr : ∀ (i : Fin 2), (r i).Nonneg)
  (hf : ATG.Survey.areaMask.errorEnergy (ATG.network r) = 1331610) :
  34 ≤ Fintype.card L ∧
    ((ATG.Survey.areaMask.mistakes r).card = 1331610 ∨
      35 ≤ Fintype.card L ∧ 1331613 ≤ (ATG.Survey.areaMask.mistakes r).card)
~~~

### ATG.Survey.joint_minimum_iff

[ATG/SurveyCapacity.lean 第 28 行](ATG/SurveyCapacity.lean#L28)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.joint_minimum_iff (L : Type) [Fintype L] :
  (∃ r,
      (∀ (i : Fin 2), (r i).Nonneg) ∧
        (ATG.Survey.areaMask.mistakes r).card = 1331610 ∧ ATG.Survey.areaMask.errorEnergy (ATG.network r) = 1331610) ↔
    34 ≤ Fintype.card L
~~~

### ATG.Survey.energy_minimum_iff

[ATG/SurveyCapacity.lean 第 42 行](ATG/SurveyCapacity.lean#L42)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.energy_minimum_iff (L : Type) [Fintype L] :
  (∃ r, (∀ (i : Fin 2), (r i).Nonneg) ∧ ATG.Survey.areaMask.errorEnergy (ATG.network r) = 1331610) ↔ 34 ≤ Fintype.card L
~~~

### ATG.Survey.separation_iff

[ATG/SurveyCapacity.lean 第 52 行](ATG/SurveyCapacity.lean#L52)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.separation_iff (L : Type) [Fintype L] :
  (∃ r,
      (∀ (i : Fin 2), (r i).Nonneg) ∧
        ATG.Survey.areaMask.errorEnergy (ATG.network r) = 1331610 ∧ (ATG.Survey.areaMask.mistakes r).card ≠ 1331610) ↔
    35 ≤ Fintype.card L
~~~

### ATG.Survey.first_two_levels

[ATG/SurveyCapacity.lean 第 64 行](ATG/SurveyCapacity.lean#L64)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.first_two_levels (L : Type) [Fintype L] (e : ℕ) (he : e ≤ 1331613) :
  (∃ r,
      (∀ (i : Fin 2), (r i).Nonneg) ∧
        ATG.Survey.areaMask.errorEnergy (ATG.network r) = 1331610 ∧ (ATG.Survey.areaMask.mistakes r).card = e) ↔
    34 ≤ Fintype.card L ∧ e = 1331610 ∨ 35 ≤ Fintype.card L ∧ e = 1331613
~~~

## Survey

### ATG.Survey.count

[ATG/Survey.lean 第 19 行](ATG/Survey.lean#L19)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.count (K : Type) [Field K] [DecidableEq K] : ATG.countLabels ATG.Survey.mask.weight = 1333922
~~~

### ATG.Survey.two_errors

[ATG/Survey.lean 第 25 行](ATG/Survey.lean#L25)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.two_errors {K L : Type} [Field K] [DecidableEq K] [Fintype L] (r : Fin 2 → ATG.RingData (ZMod 34) L K) :
  1255314 ≤ (ATG.Survey.mask.mistakes r).card
~~~

### ATG.Survey.two_energy

[ATG/Survey.lean 第 30 行](ATG/Survey.lean#L30)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.two_energy {K L : Type} [RCLike K] [DecidableEq K] [Fintype L] (r : Fin 2 → ATG.RingData (ZMod 34) L K) :
  1255314 ≤ ATG.Survey.mask.errorEnergy (ATG.network r)
~~~

### ATG.Survey.two_border_errors

[ATG/Survey.lean 第 38 行](ATG/Survey.lean#L38)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.two_border_errors {K : Type} [Field K] [DecidableEq K] {Y : ATG.Tensor (ZMod 34) K}
  (h : ATG.BorderBudget 2312 Y) : 1255314 ≤ (ATG.Survey.mask.badQueries Y).card
~~~

### ATG.Survey.two_border_energy

[ATG/Survey.lean 第 46 行](ATG/Survey.lean#L46)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.two_border_energy {K : Type} [RCLike K] [DecidableEq K] {Y : ATG.Tensor (ZMod 34) K}
  (h : ATG.BorderBudget 2312 Y) : 1255314 ≤ ATG.Survey.mask.errorEnergy Y
~~~

### ATG.Survey.nonneg_lower

[ATG/Survey.lean 第 54 行](ATG/Survey.lean#L54)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.nonneg_lower {L : Type} [Fintype L] (r : Fin 2 → ATG.RingData (ZMod 34) L ℝ)
  (hr : ∀ (i : Fin 2), (r i).Nonneg) :
  1331610 ≤ (ATG.Survey.mask.mistakes r).card ∧ 1331610 ≤ ATG.Survey.mask.errorEnergy (ATG.network r)
~~~

### ATG.Survey.nonneg_attain

[ATG/Survey.lean 第 62 行](ATG/Survey.lean#L62)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.nonneg_attain :
  ∃ r,
    (∀ (i : Fin 2), (r i).Nonneg ∧ (r i).horizontal = true) ∧
      (ATG.Survey.mask.mistakes r).card = 1331610 ∧ ATG.Survey.mask.errorEnergy (ATG.network r) = 1331610
~~~

### ATG.Survey.nonneg_exact

[ATG/Survey.lean 第 71 行](ATG/Survey.lean#L71)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.nonneg_exact (M : Type) [Fintype M] :
  (∃ r, (∀ (i : M), (r i).Nonneg) ∧ ATG.target ATG.Survey.mask.weight = ATG.network r) ↔ 1154 ≤ Fintype.card M
~~~

## Capacity

### ATG.Tight.capacity

[ATG/Capacity.lean 第 15 行](ATG/Capacity.lean#L15)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.capacity {I L M : Type} [Fintype I] [DecidableEq I] [Fintype L] [Fintype M] {w : I → I → I → I → ℝ} {τ : ℝ}
  {r : M → ATG.RingData I L ℝ} [Nonempty M] (h : ATG.Tight w τ (ATG.terms r)) (hr : ∀ (m : M), (r m).Nonneg) :
  Fintype.card I ≤ Fintype.card L ∧
    ((ATG.errors (ATG.target w) (ATG.network r)).card = ATG.countLabels w - Fintype.card M * Fintype.card I ^ 2 ∨
      Fintype.card I < Fintype.card L ∧
        ATG.countLabels w - Fintype.card M * Fintype.card I ^ 2 + 3 ≤ (ATG.errors (ATG.target w) (ATG.network r)).card)
~~~

### ATG.Mask.tight_iff

[ATG/Capacity.lean 第 43 行](ATG/Capacity.lean#L43)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.tight_iff {I L M : Type} [Fintype I] [DecidableEq I] [Fintype L] [Fintype M] {r : M → ATG.RingData I L ℝ}
  (m : ATG.Mask I) (hr : ∀ (i : M), (r i).Nonneg)
  (hn : Fintype.card M * Fintype.card I ^ 2 ≤ ATG.countLabels m.weight) :
  m.errorEnergy (ATG.network r) = ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2) ↔
    ATG.Tight m.weight 1 (ATG.terms fun i => m.erase (r i))
~~~

### ATG.Mask.capacity

[ATG/Capacity.lean 第 56 行](ATG/Capacity.lean#L56)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.capacity {I L M : Type} [Fintype I] [DecidableEq I] [Fintype L] [Fintype M] {r : M → ATG.RingData I L ℝ}
  [Nonempty M] (m : ATG.Mask I) (hr : ∀ (i : M), (r i).Nonneg)
  (hn : Fintype.card M * Fintype.card I ^ 2 ≤ ATG.countLabels m.weight)
  (hf : m.errorEnergy (ATG.network r) = ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2)) :
  Fintype.card I ≤ Fintype.card L ∧
    ((m.mistakes r).card = ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2 ∨
      Fintype.card I < Fintype.card L ∧
        ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2 + 3 ≤ (m.mistakes r).card)
~~~

## Extremes

### ATG.Mask.level_extremes

[ATG/Extremes.lean 第 19 行](ATG/Extremes.lean#L19)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.level_extremes {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (m : ATG.Mask I) (M : Type) [Fintype M]
  [Nonempty M] (k : ℕ) (hk : Fintype.card M * Fintype.card I ^ 2 ≤ k) (hn : k ≤ ATG.countLabels m.weight) :
  have R := Fintype.card M * Fintype.card I ^ 2;
  have N := ATG.countLabels m.weight;
  IsLeast (m.levelsAt M k) (N - R + ATG.balanced R (k - R)) ∧ IsGreatest (m.levelsAt M k) (N - R + ATG.penalty (k - R))
~~~

### ATG.Mask.worst

[ATG/Extremes.lean 第 70 行](ATG/Extremes.lean#L70)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.worst {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (m : ATG.Mask I) (M : Type) [Fintype M] [Nonempty M]
  (hn : Fintype.card M * Fintype.card I ^ 2 < ATG.countLabels m.weight) :
  IsGreatest (m.energyLevels M) ((ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2 + 1) ^ 2)
~~~

## Levels

### ATG.Tight.levels

[ATG/Levels.lean 第 16 行](ATG/Levels.lean#L16)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.levels {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) :
  (ATG.hits w (ATG.output u)).card ≤ ATG.countLabels w ∧
    ∃ t,
      (ATG.hits w (ATG.output u)).card = Fintype.card J + ∑ i, t i ∧
        (ATG.errors (ATG.target w) (ATG.output u)).card + Fintype.card J = ATG.countLabels w + ∑ i, ATG.penalty (t i)
~~~

### ATG.Mask.realize_levels

[ATG/Levels.lean 第 28 行](ATG/Levels.lean#L28)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.realize_levels {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] (m : ATG.Mask I) (o : M → Bool)
  (t : ATG.Blend.Slots M I → ℕ) (ht : Fintype.card M * Fintype.card I ^ 2 + ∑ i, t i ≤ ATG.countLabels m.weight) :
  ∃ r,
    (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = o i) ∧
      m.errorEnergy (ATG.network r) = ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2) ∧
        (ATG.hits m.weight (m.apply (ATG.network r))).card = Fintype.card M * Fintype.card I ^ 2 + ∑ i, t i ∧
          (m.mistakes r).card + Fintype.card M * Fintype.card I ^ 2 = ATG.countLabels m.weight + ∑ i, ATG.penalty (t i)
~~~

### ATG.Mask.level_iff

[ATG/Levels.lean 第 63 行](ATG/Levels.lean#L63)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.level_iff {I : Type} [Fintype I] [DecidableEq I] (m : ATG.Mask I) (M : Type) [Fintype M]
  (hn : Fintype.card M * Fintype.card I ^ 2 ≤ ATG.countLabels m.weight) (k e : ℕ) :
  (∃ L x r,
      (∀ (i : M), (r i).Nonneg) ∧
        m.errorEnergy (ATG.network r) = ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2) ∧
          (ATG.hits m.weight (m.apply (ATG.network r))).card = k ∧ (m.mistakes r).card = e) ↔
    k ≤ ATG.countLabels m.weight ∧
      ∃ t,
        k = Fintype.card M * Fintype.card I ^ 2 + ∑ i, t i ∧
          e + Fintype.card M * Fintype.card I ^ 2 = ATG.countLabels m.weight + ∑ i, ATG.penalty (t i)
~~~

## Penalty

### ATG.penalty_super

[ATG/Penalty.lean 第 15 行](ATG/Penalty.lean#L15)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.penalty_super (a b : ℕ) : ATG.penalty a + ATG.penalty b ≤ ATG.penalty (a + b)
~~~

### ATG.surcharge_bounds

[ATG/Penalty.lean 第 25 行](ATG/Penalty.lean#L25)　公理依赖为 propext, Quot.sound

~~~lean
ATG.surcharge_bounds (n : ℕ) (hn : 0 < n) : 3 * (n - 1) ≤ ATG.surcharge n ∧ ATG.surcharge n = ATG.penalty (n - 1)
~~~

### ATG.surcharge_total

[ATG/Penalty.lean 第 38 行](ATG/Penalty.lean#L38)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.surcharge_total {J : Type} (s : Finset J) (n : J → ℕ) (hn : ∀ (i : J), 0 < n i) :
  3 * ∑ i ∈ s, (n i - 1) ≤ ∑ i ∈ s, ATG.surcharge (n i) ∧
    ∑ i ∈ s, ATG.surcharge (n i) ≤ ATG.penalty (∑ i ∈ s, (n i - 1))
~~~

### ATG.Tight.hit_bounds

[ATG/Penalty.lean 第 52 行](ATG/Penalty.lean#L52)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.hit_bounds {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) :
  Fintype.card J ≤ (ATG.hits w (ATG.output u)).card ∧
    (ATG.hits w (ATG.output u)).card ≤ ATG.countLabels w ∧
      3 * ((ATG.hits w (ATG.output u)).card - Fintype.card J) ≤
          (ATG.errors (ATG.target w) (ATG.output u)).card - (ATG.countLabels w - Fintype.card J) ∧
        (ATG.errors (ATG.target w) (ATG.output u)).card - (ATG.countLabels w - Fintype.card J) ≤
          ATG.penalty ((ATG.hits w (ATG.output u)).card - Fintype.card J)
~~~

### ATG.Tight.gap

[ATG/Penalty.lean 第 71 行](ATG/Penalty.lean#L71)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.gap {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) :
  (ATG.errors (ATG.target w) (ATG.output u)).card = ATG.countLabels w - Fintype.card J ∨
    ATG.countLabels w - Fintype.card J + 3 ≤ (ATG.errors (ATG.target w) (ATG.output u)).card
~~~

## BlockCount

### ATG.Tight.hit_count

[ATG/BlockCount.lean 第 14 行](ATG/BlockCount.lean#L14)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.hit_count {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) : (ATG.hits w (ATG.output u)).card = ∑ i, (ATG.blockLabels (u i)).card
~~~

### ATG.Tight.mistake

[ATG/BlockCount.lean 第 38 行](ATG/BlockCount.lean#L38)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.mistake {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) (i : J) (x : ATG.Query I) (hx : x ∈ ATG.blockQueries (u i)) :
  ATG.coords (ATG.target w) x ≠ ATG.coords (ATG.output u) x ↔ 1 < (ATG.blockLabels (u i)).card
~~~

### ATG.Tight.extra_count

[ATG/BlockCount.lean 第 62 行](ATG/BlockCount.lean#L62)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.extra_count {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) :
  (ATG.extras w (ATG.output u)).card =
    ∑ i, if 1 < (ATG.blockLabels (u i)).card then (ATG.blockLabels (u i)).card ^ 2 else 0
~~~

### ATG.surcharge_eq

[ATG/BlockCount.lean 第 97 行](ATG/BlockCount.lean#L97)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.surcharge_eq (n : ℕ) (hn : 0 < n) : ATG.surcharge n + n = (if 1 < n then n ^ 2 else 0) + 1
~~~

### ATG.Tight.error_count

[ATG/BlockCount.lean 第 105 行](ATG/BlockCount.lean#L105)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.error_count {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) :
  (ATG.errors (ATG.target w) (ATG.output u)).card + Fintype.card J =
    ATG.countLabels w + ∑ i, ATG.surcharge (ATG.blockLabels (u i)).card
~~~

## Blocks

### ATG.Tight.mass_single

[ATG/Blocks.lean 第 14 行](ATG/Blocks.lean#L14)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.mass_single {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) (i : J) {p : ATG.Lab I} (hp : p ∈ ATG.blockLabels (u i))
  (hc : (ATG.blockLabels (u i)).card = 1) : ATG.mass (ATG.testAt w τ) (u i) p = τ
~~~

### ATG.Tight.mass_split

[ATG/Blocks.lean 第 27 行](ATG/Blocks.lean#L27)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.mass_split {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) (i : J) (p : ATG.Lab I) (hc : 1 < (ATG.blockLabels (u i)).card) :
  ATG.mass (ATG.testAt w τ) (u i) p < τ
~~~

### ATG.Tight.single

[ATG/Blocks.lean 第 40 行](ATG/Blocks.lean#L40)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.single {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) (i : J) {p : ATG.Lab I} (hp : p ∈ ATG.blockLabels (u i))
  (hc : (ATG.blockLabels (u i)).card = 1) : ATG.reading (ATG.output u) p = ATG.labelWeight w p
~~~

### ATG.Tight.split

[ATG/Blocks.lean 第 49 行](ATG/Blocks.lean#L49)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.split {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) (i : J) {p : ATG.Lab I} (hp : p ∈ ATG.blockLabels (u i))
  (hc : 1 < (ATG.blockLabels (u i)).card) :
  ATG.labelWeight w p = τ ∧ 0 < ATG.reading (ATG.output u) p ∧ ATG.reading (ATG.output u) p < τ
~~~

### ATG.Tight.patch

[ATG/Blocks.lean 第 63 行](ATG/Blocks.lean#L63)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.patch {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) (i : J) (hc : 1 < (ATG.blockLabels (u i)).card) :
  ∑ p ∈ ATG.blockLabels (u i), ATG.reading (ATG.output u) p = τ ∧
    ∀ p ∈ ATG.blockLabels (u i),
      ∀ q ∈ ATG.blockLabels (u i),
        ATG.coords (ATG.output u) (ATG.cross (u i).isH p q) =
          √(ATG.reading (ATG.output u) p * ATG.reading (ATG.output u) q)
~~~

## Equality

### ATG.equality_iff

[ATG/Equality.lean 第 25 行](ATG/Equality.lean#L25)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.equality_iff {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p) (ht : 0 < τ) (hu : ATG.TermsNonneg u) :
  ↑(Fintype.card J) * τ ^ 2 + ATG.energy (ATG.target w - ATG.output u) = ATG.clipped w τ ↔ ATG.Tight w τ u
~~~

### ATG.Top.equality_iff

[ATG/Equality.lean 第 32 行](ATG/Equality.lean#L32)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Top.equality_iff {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} {S : Finset (ATG.Lab I)} (h : ATG.Top w (Fintype.card J) S τ)
  (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p) (ht : 0 < τ) (hu : ATG.TermsNonneg u) :
  ATG.energy (ATG.target w - ATG.output u) = ATG.tailLoss w S ↔ ATG.Tight w τ u
~~~

### ATG.in_block

[ATG/Equality.lean 第 44 行](ATG/Equality.lean#L44)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.in_block {I : Type} [Fintype I] (t : ATG.Term I ℝ) (p : ATG.Lab I) :
  p ∈ ATG.blockLabels t ↔ ATG.reading t.eval p ≠ 0
~~~

### ATG.block_size

[ATG/Equality.lean 第 47 行](ATG/Equality.lean#L47)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.block_size {I : Type} [Fintype I] [DecidableEq I] (t : ATG.Term I ℝ) :
  (ATG.blockQueries t).card = (ATG.blockLabels t).card ^ 2
~~~

### ATG.Tight.support

[ATG/Equality.lean 第 50 行](ATG/Equality.lean#L50)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.support {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) (i : J) (x : ATG.Query I) :
  x ∈ ATG.blockQueries (u i) ↔ ATG.coords (u i).eval x ≠ 0
~~~

### ATG.Tight.weight

[ATG/Equality.lean 第 71 行](ATG/Equality.lean#L71)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.weight {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) (i : J) {p : ATG.Lab I} (hp : p ∈ ATG.blockLabels (u i)) :
  τ ≤ ATG.labelWeight w p
~~~

### ATG.Tight.value

[ATG/Equality.lean 第 76 行](ATG/Equality.lean#L76)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.value {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) (i : J) {p : ATG.Lab I} (hp : p ∈ ATG.blockLabels (u i)) :
  ATG.reading (ATG.output u) p = ATG.reading (u i).eval p
~~~

### ATG.Tight.mass_pos

[ATG/Equality.lean 第 80 行](ATG/Equality.lean#L80)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.mass_pos {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) (i : J) (p : ATG.Lab I) :
  0 ≤ ATG.mass (ATG.testAt w τ) (u i) p ∧ (0 < ATG.mass (ATG.testAt w τ) (u i) p ↔ p ∈ ATG.blockLabels (u i))
~~~

### ATG.Tight.nonempty

[ATG/Equality.lean 第 88 行](ATG/Equality.lean#L88)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.nonempty {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {w : I → I → I → I → ℝ} {τ : ℝ}
  {u : J → ATG.Term I ℝ} (h : ATG.Tight w τ u) (i : J) : 0 < (ATG.blockLabels (u i)).card
~~~

## Gap

### ATG.exists_cutoff

[ATG/Gap.lean 第 16 行](ATG/Gap.lean#L16)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.exists_cutoff {I : Type} [Fintype I] (w : I → I → I → I → ℝ) (hw : ∀ (u : ATG.Lab I), 0 ≤ ATG.labelWeight w u)
  (R : ℕ) (hR : 0 < R) (hN : R < ATG.countLabels w) :
  ∃ S a b p q, ATG.Cutoff w R S a b ∧ p ∈ S ∧ q ∉ S ∧ ATG.labelWeight w p = a ∧ ATG.labelWeight w q = b ∧ 0 < b
~~~

### ATG.energy_nonneg

[ATG/Gap.lean 第 42 行](ATG/Gap.lean#L42)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.energy_nonneg {I : Type} [Fintype I] (T : ATG.Tensor I ℝ) : 0 ≤ ATG.energy T
~~~

### ATG.Cutoff.constant_iff

[ATG/Gap.lean 第 46 行](ATG/Gap.lean#L46)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Cutoff.constant_iff {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] {w : I → I → I → I → ℝ}
  {S : Finset (ATG.Lab I)} {a b : ℝ} {p q : ATG.Lab I} (h : ATG.Cutoff w (Fintype.card M * Fintype.card I ^ 2) S a b)
  (hp : p ∈ S) (hq : q ∉ S) (ha : ATG.labelWeight w p = a) (hb : ATG.labelWeight w q = b) (c : ℝ) :
  (∀ (L : Type) [inst : Fintype L] (r : M → ATG.RingData I L ℝ),
      (∀ (i : M), (r i).Nonneg) →
        c * ATG.energy (ATG.target (ATG.trim w S) - ATG.network r) ≤
          ATG.energy (ATG.target w - ATG.network r) - ATG.tailLoss w S) ↔
    c ≤ 1 - b / a
~~~

### ATG.Cutoff.unique_iff

[ATG/Gap.lean 第 70 行](ATG/Gap.lean#L70)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Cutoff.unique_iff {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] {w : I → I → I → I → ℝ}
  {S : Finset (ATG.Lab I)} {a b : ℝ} {p q : ATG.Lab I} (h : ATG.Cutoff w (Fintype.card M * Fintype.card I ^ 2) S a b)
  (hp : p ∈ S) (hq : q ∉ S) (ha : ATG.labelWeight w p = a) (hb : ATG.labelWeight w q = b) :
  (∀ (L : Type) [inst : Fintype L] (r : M → ATG.RingData I L ℝ),
      (∀ (i : M), (r i).Nonneg) →
        ATG.energy (ATG.target w - ATG.network r) = ATG.tailLoss w S → ATG.network r = ATG.target (ATG.trim w S)) ↔
    b < a
~~~

## Optimal

### ATG.exists_top

[ATG/Optimal.lean 第 25 行](ATG/Optimal.lean#L25)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.exists_top {I : Type} [Fintype I] (w : I → I → I → I → ℝ) (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p)
  (R : ℕ) : ∃ S τ, ATG.Top w R S τ
~~~

### ATG.Top.certificate

[ATG/Optimal.lean 第 36 行](ATG/Optimal.lean#L36)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Top.certificate {I : Type} [Fintype I] [DecidableEq I] {w : I → I → I → I → ℝ} {R : ℕ} {S : Finset (ATG.Lab I)}
  {τ : ℝ} (h : ATG.Top w R S τ) (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p) :
  ATG.clipped w τ = ↑R * τ ^ 2 + ATG.tailLoss w S
~~~

### ATG.Top.best

[ATG/Optimal.lean 第 53 行](ATG/Optimal.lean#L53)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Top.best {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] {w : I → I → I → I → ℝ} {S : Finset (ATG.Lab I)}
  {τ : ℝ} {L : Type} [Fintype L] (h : ATG.Top w (Fintype.card M * Fintype.card I ^ 2) S τ)
  (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p) (r : M → ATG.RingData I L ℝ) (hr : ∀ (i : M), (r i).Nonneg) :
  ATG.countLabels w - Fintype.card M * Fintype.card I ^ 2 ≤ (ATG.errors (ATG.target w) (ATG.network r)).card ∧
    ATG.tailLoss w S ≤ ATG.energy (ATG.target w - ATG.network r)
~~~

### ATG.Top.attain

[ATG/Optimal.lean 第 63 行](ATG/Optimal.lean#L63)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Top.attain {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] {w : I → I → I → I → ℝ} {S : Finset (ATG.Lab I)}
  {τ : ℝ} (h : ATG.Top w (Fintype.card M * Fintype.card I ^ 2) S τ) (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p) :
  ∃ r,
    (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = true) ∧
      ATG.target (ATG.trim w S) = ATG.network r ∧
        (ATG.errors (ATG.target w) (ATG.network r)).card = ATG.countLabels w - Fintype.card M * Fintype.card I ^ 2 ∧
          ATG.energy (ATG.target w - ATG.network r) = ATG.tailLoss w S
~~~

### ATG.optimal_nonnegative

[ATG/Optimal.lean 第 85 行](ATG/Optimal.lean#L85)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.optimal_nonnegative {I : Type} [Fintype I] [DecidableEq I] (M : Type) [Fintype M] (w : I → I → I → I → ℝ)
  (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p) :
  ∃ S τ,
    ATG.Top w (Fintype.card M * Fintype.card I ^ 2) S τ ∧
      ATG.clipped w τ = ↑(Fintype.card M * Fintype.card I ^ 2) * τ ^ 2 + ATG.tailLoss w S ∧
        ∃ r,
          (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = true) ∧
            ATG.target (ATG.trim w S) = ATG.network r ∧
              (ATG.errors (ATG.target w) (ATG.network r)).card =
                  ATG.countLabels w - Fintype.card M * Fintype.card I ^ 2 ∧
                ATG.energy (ATG.target w - ATG.network r) = ATG.tailLoss w S ∧
                  ∀ (L : Type) [inst : Fintype L] (r' : M → ATG.RingData I L ℝ),
                    (∀ (i : M), (r' i).Nonneg) →
                      (ATG.errors (ATG.target w) (ATG.network r)).card ≤
                          (ATG.errors (ATG.target w) (ATG.network r')).card ∧
                        ATG.energy (ATG.target w - ATG.network r) ≤ ATG.energy (ATG.target w - ATG.network r')
~~~

## Strict

### ATG.perm_H

[ATG/Strict.lean 第 23 行](ATG/Strict.lean#L23)　公理依赖为 propext, Quot.sound

~~~lean
ATG.perm_H {I K : Type} [Field K] [DecidableEq I] (r s : ATG.Lab I) :
  ATG.target (fun x x_1 x_2 x_3 => 1) (ATG.qa r) (ATG.qb r) (ATG.qc s) (ATG.qd s) = if r = s then 1 else 0
~~~

### ATG.perm_V

[ATG/Strict.lean 第 31 行](ATG/Strict.lean#L31)　公理依赖为 propext, Quot.sound

~~~lean
ATG.perm_V {I K : Type} [Field K] [DecidableEq I] (r s : ATG.Lab I) :
  ATG.target (fun x x_1 x_2 x_3 => 1) (ATG.qa r) (ATG.qb s) (ATG.qc s) (ATG.qd r) = if r = s then 1 else 0
~~~

### ATG.saturation_forces_full

[ATG/Strict.lean 第 55 行](ATG/Strict.lean#L55)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.saturation_forces_full {I K J : Type} [Field K] [DecidableEq I] [Fintype I] [Fintype J] [Nontrivial I]
  (t : J → ATG.Term I K) (h : (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.output t)
  (hc : Fintype.card (ATG.Site I) = Fintype.card J) : Fintype.card (ATG.Lab I) ≤ Fintype.card J
~~~

### ATG.strict_cost

[ATG/Strict.lean 第 101 行](ATG/Strict.lean#L101)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.strict_cost {I K J : Type} [Field K] [DecidableEq I] [Fintype I] [Fintype J] [Nontrivial I] [AddCommGroup I]
  (t : J → ATG.Term I K) (h : (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.output t) : Fintype.card I ^ 3 < Fintype.card J
~~~

### ATG.strict_ring

[ATG/Strict.lean 第 116 行](ATG/Strict.lean#L116)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.strict_ring {I K : Type} [Field K] [DecidableEq I] [Fintype I] [Nontrivial I] [AddCommGroup I] {L M : Type}
  [Fintype L] [Fintype M] (r : M → ATG.RingData I L K) (h : (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.network r) :
  Fintype.card I + 1 ≤ Fintype.card M
~~~

## Contraction

### ATG.term_outer

[ATG/Contraction.lean 第 41 行](ATG/Contraction.lean#L41)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.term_outer {I K : Type} [Field K] [Fintype I] (x z : ATG.Site I → K) (p : ATG.Site I → ATG.Site I)
  (t : ATG.Term I K) : ∃ u v, ∀ (B D : ATG.Site I), ATG.contract x z p t.eval B D = u B * v D
~~~

### ATG.contract_rank

[ATG/Contraction.lean 第 60 行](ATG/Contraction.lean#L60)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.contract_rank {I K : Type} [Field K] [Fintype I] {J : Type} [Fintype J] (t : J → ATG.Term I K)
  (x z : ATG.Site I → K) (p : ATG.Site I → ATG.Site I) : (ATG.contract x z p (∑ i, (t i).eval)).rank ≤ Fintype.card J
~~~

### ATG.target_contract

[ATG/Contraction.lean 第 98 行](ATG/Contraction.lean#L98)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.target_contract {I K : Type} [Field K] [AddCommGroup I] [DecidableEq I] [Fintype I] (w : I → I → I → I → K)
  (t : I) : ATG.contract (ATG.select t) (fun x => 1) (ATG.shift t) (ATG.target w) = Matrix.diagonal (ATG.fiber w t)
~~~

### ATG.exact_cost

[ATG/Contraction.lean 第 106 行](ATG/Contraction.lean#L106)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.exact_cost {I K : Type} [Field K] [AddCommGroup I] [DecidableEq I] [Fintype I] {J : Type} [Fintype J]
  (u : J → ATG.Term I K) (h : (ATG.target fun x x_1 x_2 x_3 => 1) = ∑ i, (u i).eval) :
  Fintype.card I ^ 3 ≤ Fintype.card J
~~~

## Isolation

### ATG.Separates.weight_ne

[ATG/Isolation.lean 第 28 行](ATG/Isolation.lean#L28)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Separates.weight_ne {I F : Type} [Field F] {x : ATG.Site I → F} (h : ATG.Separates x) (u v c : I) :
  ATG.weight x u v c ≠ 0
~~~

### ATG.step_slice

[ATG/Isolation.lean 第 38 行](ATG/Isolation.lean#L38)　公理依赖为 propext, Quot.sound

~~~lean
ATG.step_slice {I F : Type} [Field F] [DecidableEq I] (x : ATG.Site I → F) (a u v : I) (f : I → F) :
  ATG.step x a u v (ATG.slice a v f) = ATG.slice a u fun c => ATG.weight x u v c * f c
~~~

### ATG.filter_slice

[ATG/Isolation.lean 第 45 行](ATG/Isolation.lean#L45)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.filter_slice {I F : Type} [Field F] [DecidableEq I] {x : ATG.Site I → F} (hx : ATG.Separates x)
  (P : (ATG.Site I → F) → Prop) (hsub : ∀ (y z : ATG.Site I → F) (k : F), P y → P z → P (y - k • z))
  (hs : ∀ (a u v : I) (y : ATG.Site I → F), P y → P (ATG.step x a u v y)) (a u v c : I) (huv : u ≠ v) (f : I → F)
  (hf : P (ATG.slice a u f)) (hn : f c ≠ 0) (S : Finset I) (hc : c ∉ S) :
  ∃ g, P (ATG.slice a u g) ∧ g c ≠ 0 ∧ ∀ i ∈ S, g i = 0
~~~

### ATG.isolate

[ATG/Isolation.lean 第 74 行](ATG/Isolation.lean#L74)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.isolate {I F : Type} [Field F] [DecidableEq I] [Fintype I] [Nontrivial I] {x : ATG.Site I → F}
  (hx : ATG.Separates x) (P : (ATG.Site I → F) → Prop)
  (hsub : ∀ (y z : ATG.Site I → F) (k : F), P y → P z → P (y - k • z))
  (hs : ∀ (a u v : I) (y : ATG.Site I → F), P y → P (ATG.step x a u v y)) (a c j b : I) (y : ATG.Site I → F) (hy : P y)
  (hn : y (a, c, j) ≠ 0) : ∃ k, k ≠ 0 ∧ P (Pi.single (a, c, b) k)
~~~

### ATG.good_sub

[ATG/Isolation.lean 第 101 行](ATG/Isolation.lean#L101)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.good_sub {I J F : Type} [Field F] [Fintype I] (h : J → Bool) (R : Matrix J (ATG.Site I) F) (y z : ATG.Site I → F)
  (k : F) (hy : ATG.good h R y) (hz : ATG.good h R z) : ATG.good h R (y - k • z)
~~~

### ATG.good_transfer

[ATG/Isolation.lean 第 109 行](ATG/Isolation.lean#L109)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.good_transfer {I J F : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq J] (h : J → Bool)
  (L L' : Matrix (ATG.Site I) J F) (R R' : Matrix J (ATG.Site I) F) (hi : R * L = 1)
  (hl : ∀ (i : J), h i = true → ∀ (p : ATG.Site I), L' p i = L p i)
  (hr : ∀ (i : J), h i = false → ∀ (p : ATG.Site I), R' i p = R i p) (y : ATG.Site I → F) (hy : ATG.good h R y) :
  ATG.good h R ((L' * R').mulVec y)
~~~

### ATG.saturated_disjoint

[ATG/Isolation.lean 第 135 行](ATG/Isolation.lean#L135)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.saturated_disjoint {I J F : Type} [Field F] [DecidableEq I] [Fintype I] [Nontrivial I] [Fintype J] [DecidableEq J]
  {x : ATG.Site I → F} (hx : ATG.Separates x) (h : J → Bool) (L : Matrix (ATG.Site I) J F) (R : Matrix J (ATG.Site I) F)
  (card : Fintype.card (ATG.Site I) = Fintype.card J) (hi : L * R = 1)
  (stable : ∀ (a u v : I) (y : ATG.Site I → F), ATG.good h R y → ATG.good h R (ATG.step x a u v y)) (i k : J)
  (hi' : h i = true) (hk : h k = false) (a c j b : I) (hn : L (a, c, j) i ≠ 0) : R k (a, c, b) = 0
~~~

## Generic

### ATG.push_inj

[ATG/Generic.lean 第 18 行](ATG/Generic.lean#L18)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.push_inj (I K : Type) [Field K] : Function.Injective ⇑(ATG.push I K)
~~~

### ATG.generic_ne

[ATG/Generic.lean 第 21 行](ATG/Generic.lean#L21)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.generic_ne (I K : Type) [Field K] (p : ATG.Site I) : ATG.generic I K p ≠ 0
~~~

### ATG.generic_sep

[ATG/Generic.lean 第 29 行](ATG/Generic.lean#L29)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.generic_sep (I K : Type) [Field K] [DecidableEq I] : ATG.Separates (ATG.generic I K)
~~~

### ATG.generic_detect

[ATG/Generic.lean 第 45 行](ATG/Generic.lean#L45)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.generic_detect (I K : Type) [Field K] [DecidableEq I] [Fintype I] (f : ATG.Site I → K) (i : ATG.Site I)
  (hf : f i ≠ 0) : ∑ p, ATG.generic I K p * (ATG.embed I K) (f p) ≠ 0
~~~

## Hamming

### ATG.sum_active

[ATG/Hamming.lean 第 35 行](ATG/Hamming.lean#L35)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.sum_active {I K : Type} [Fintype I] [AddCommGroup I] [Field K] [DecidableEq K] (w : I → I → I → I → K) :
  ATG.countLabels w = ∑ t, (ATG.active w t).card
~~~

### ATG.output_passes

[ATG/Hamming.lean 第 56 行](ATG/Hamming.lean#L56)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.output_passes {I K J : Type} [Fintype I] [Field K] [Fintype J] (u : J → ATG.Term I K) :
  ATG.Passes (ATG.output u) (Fintype.card J)
~~~

### ATG.fiber_bound

[ATG/Hamming.lean 第 59 行](ATG/Hamming.lean#L59)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.fiber_bound {I K : Type} [Fintype I] [AddCommGroup I] [DecidableEq I] [Field K] [DecidableEq K]
  (w : I → I → I → I → K) {Y : ATG.Tensor I K} {R : ℕ} (hy : ATG.Passes Y R) (t : I) :
  (ATG.active w t).card ≤ R + {p ∈ ATG.errors (ATG.target w) Y | ATG.slot p = t}.card
~~~

### ATG.deficit_total

[ATG/Hamming.lean 第 108 行](ATG/Hamming.lean#L108)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.deficit_total {I K : Type} [Fintype I] [AddCommGroup I] [Field K] [DecidableEq K] (w : I → I → I → I → K) (R : ℕ) :
  ATG.countLabels w ≤ Fintype.card I * R + ATG.deficit w R
~~~

### ATG.hamming_sharp

[ATG/Hamming.lean 第 115 行](ATG/Hamming.lean#L115)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.hamming_sharp {I K : Type} [Fintype I] [AddCommGroup I] [DecidableEq I] [Field K] [DecidableEq K]
  (w : I → I → I → I → K) {Y : ATG.Tensor I K} {R : ℕ} (hy : ATG.Passes Y R) :
  ATG.deficit w R ≤ (ATG.errors (ATG.target w) Y).card
~~~

### ATG.hamming

[ATG/Hamming.lean 第 122 行](ATG/Hamming.lean#L122)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.hamming {I K J : Type} [Fintype I] [AddCommGroup I] [DecidableEq I] [Field K] [DecidableEq K] [Fintype J]
  (w : I → I → I → I → K) (u : J → ATG.Term I K) :
  ATG.countLabels w ≤ Fintype.card I * Fintype.card J + (ATG.errors (ATG.target w) (ATG.output u)).card
~~~

## Factor

### ATG.term_factor

[ATG/Factor.lean 第 44 行](ATG/Factor.lean#L44)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.term_factor {I J K F : Type} [Field K] [Field F] [Fintype I] (φ : K →+* F) (x z : ATG.Site I → F)
  (t : J → ATG.Term I K) (B D : ATG.Site I) (i : J) :
  ATG.left φ x z t B i * ATG.right φ x z t i D =
    (∑ A, ∑ C, x A * z C * φ ((t i).eval A B C D)) / x (B.2.2, B.2.1, B.2.2)
~~~

### ATG.factored

[ATG/Factor.lean 第 66 行](ATG/Factor.lean#L66)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.factored {I J K F : Type} [Field K] [Field F] [Fintype I] [Fintype J] [DecidableEq I] (φ : K →+* F)
  (x z : ATG.Site I → F) (t : J → ATG.Term I K) (h : (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.output t)
  (a c u a' c' v : I) :
  (ATG.left φ x z t * ATG.right φ x z t) (a, c, u) (a', c', v) =
    if a = a' ∧ c = c' then ATG.weight x u v c * z (a, v, u) else 0
~~~

### ATG.normalized

[ATG/Factor.lean 第 88 行](ATG/Factor.lean#L88)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.normalized {I J K F : Type} [Field K] [Field F] [Fintype I] [Fintype J] [DecidableEq I] (φ : K →+* F)
  {x : ATG.Site I → F} (hx : ATG.Separates x) (t : J → ATG.Term I K)
  (h : (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.output t) :
  ATG.left φ x (ATG.diagInput I F) t * ATG.right φ x (ATG.diagInput I F) t = 1
~~~

### ATG.step_realized

[ATG/Factor.lean 第 96 行](ATG/Factor.lean#L96)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.step_realized {I J K F : Type} [Field K] [Field F] [Fintype I] [Fintype J] [DecidableEq I] (φ : K →+* F)
  (x : ATG.Site I → F) (t : J → ATG.Term I K) (h : (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.output t) (a u v : I)
  (y : ATG.Site I → F) :
  have z := fun p => if p = (a, v, u) then 1 else 0;
  (ATG.left φ x z t * ATG.right φ x z t).mulVec y = ATG.step x a u v y
~~~

### ATG.block_separation

[ATG/Factor.lean 第 113 行](ATG/Factor.lean#L113)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.block_separation {I J K : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I] [Nontrivial I]
  (t : J → ATG.Term I K) (h : (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.output t)
  (hc : Fintype.card (ATG.Site I) = Fintype.card J) (i k : J) (hi : (t i).isH = true) (hk : (t k).isH = false)
  (a c j b : I) (A A' : ATG.Site I) (hn : (t i).first A (a, c, j) ≠ 0) : (t k).first A' (a, c, b) = 0
~~~

## Ring

### ATG.RingData.expand

[ATG/Ring.lean 第 35 行](ATG/Ring.lean#L35)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.RingData.expand {I K L : Type} [Field K] [Fintype L] [Fintype I] (r : ATG.RingData I L K) :
  r.eval = ∑ p, (r.term p).eval
~~~

### ATG.network_expand

[ATG/Ring.lean 第 49 行](ATG/Ring.lean#L49)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.network_expand {I K L M : Type} [Field K] [Fintype L] [Fintype I] [Fintype M] (r : M → ATG.RingData I L K) :
  ATG.network r = ATG.output (ATG.terms r)
~~~

### ATG.ring_hamming

[ATG/Ring.lean 第 57 行](ATG/Ring.lean#L57)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.ring_hamming {I K L M : Type} [Field K] [Fintype L] [Fintype I] [Fintype M] [AddCommGroup I] [DecidableEq I]
  [DecidableEq K] (r : M → ATG.RingData I L K) (w : I → I → I → I → K) :
  ATG.countLabels w ≤ Fintype.card M * Fintype.card I ^ 3 + (ATG.errors (ATG.target w) (ATG.network r)).card
~~~

### ATG.Mask.apply_target

[ATG/Ring.lean 第 88 行](ATG/Ring.lean#L88)　公理依赖为 propext, Quot.sound

~~~lean
ATG.Mask.apply_target {I K : Type} [Field K] [DecidableEq I] (m : ATG.Mask I) :
  m.apply (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.target m.weight
~~~

### ATG.Mask.apply_network

[ATG/Ring.lean 第 105 行](ATG/Ring.lean#L105)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.apply_network {I K L M : Type} [Field K] [Fintype L] [Fintype I] [Fintype M] (m : ATG.Mask I)
  (r : M → ATG.RingData I L K) : m.apply (ATG.network r) = ATG.network fun i => m.erase (r i)
~~~

### ATG.masked_ring

[ATG/Ring.lean 第 118 行](ATG/Ring.lean#L118)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.masked_ring {I K L M : Type} [Field K] [Fintype L] [Fintype I] [Fintype M] [AddCommGroup I] [DecidableEq I]
  [DecidableEq K] (m : ATG.Mask I) (r : M → ATG.RingData I L K) :
  ATG.countLabels m.weight ≤ Fintype.card M * Fintype.card I ^ 3 + (m.mistakes r).card
~~~

## Positive

### ATG.at_label

[ATG/Positive.lean 第 17 行](ATG/Positive.lean#L17)　公理依赖为 propext, Quot.sound

~~~lean
ATG.at_label {I K : Type} [DecidableEq I] [Field K] (w : I → I → I → I → K) (p : ATG.Lab I) :
  ATG.target w (ATG.qa p) (ATG.qb p) (ATG.qc p) (ATG.qd p) = ATG.labelWeight w p
~~~

### ATG.off_label

[ATG/Positive.lean 第 21 行](ATG/Positive.lean#L21)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.off_label {I K : Type} [DecidableEq I] [Field K] (w : I → I → I → I → K) (A B C D : ATG.Site I)
  (h : ATG.target (fun x x_1 x_2 x_3 => 1) A B C D = 0) : ATG.target w A B C D = 0
~~~

### ATG.rect_unique

[ATG/Positive.lean 第 27 行](ATG/Positive.lean#L27)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.rect_unique {I K : Type} [DecidableEq I] [Field K] (w : I → I → I → I → K) (u : ATG.Term I K)
  (hs : ∀ (A B C D : ATG.Site I), ATG.target w A B C D = 0 → u.eval A B C D = 0) (p q : ATG.Lab I)
  (hp : u.eval (ATG.qa p) (ATG.qb p) (ATG.qc p) (ATG.qd p) ≠ 0)
  (hq : u.eval (ATG.qa q) (ATG.qb q) (ATG.qc q) (ATG.qd q) ≠ 0) : p = q
~~~

### ATG.support_cost

[ATG/Positive.lean 第 46 行](ATG/Positive.lean#L46)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.support_cost {I K J : Type} [DecidableEq I] [Field K] [Fintype I] [Fintype J] [DecidableEq K]
  (w : I → I → I → I → K) (u : J → ATG.Term I K) (h : ATG.target w = ATG.output u)
  (hs : ∀ (i : J) (A B C D : ATG.Site I), ATG.target w A B C D = 0 → (u i).eval A B C D = 0) :
  ATG.countLabels w ≤ Fintype.card J
~~~

### ATG.RingData.term_nonneg

[ATG/Positive.lean 第 75 行](ATG/Positive.lean#L75)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.RingData.term_nonneg {I K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype L]
  (r : ATG.RingData I L K) (hr : r.Nonneg) (p : I × I) (A B C D : ATG.Site I) : 0 ≤ (r.term p).eval A B C D
~~~

### ATG.nonneg_cost

[ATG/Positive.lean 第 86 行](ATG/Positive.lean#L86)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.nonneg_cost {I K L M : Type} [DecidableEq I] [Field K] [Fintype I] [DecidableEq K] [LinearOrder K]
  [IsStrictOrderedRing K] [Fintype L] [Fintype M] (w : I → I → I → I → K) (r : M → ATG.RingData I L K)
  (h : ATG.target w = ATG.network r) (hr : ∀ (i : M), (r i).Nonneg) :
  ATG.countLabels w ≤ Fintype.card M * Fintype.card I ^ 2
~~~

### ATG.nonneg_full

[ATG/Positive.lean 第 99 行](ATG/Positive.lean#L99)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.nonneg_full {I K L M : Type} [DecidableEq I] [Field K] [Fintype I] [DecidableEq K] [LinearOrder K]
  [IsStrictOrderedRing K] [Fintype L] [Fintype M] (r : M → ATG.RingData I L K)
  (h : (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.network r) (hr : ∀ (i : M), (r i).Nonneg) :
  Fintype.card I ^ 2 ≤ Fintype.card M
~~~

## Route

### ATG.aligned_unique

[ATG/Route.lean 第 23 行](ATG/Route.lean#L23)　公理依赖为 无

~~~lean
ATG.aligned_unique {I : Type} {p q : ATG.Lab I} {A B C D : ATG.Site I} (hp : ATG.aligned p A B C D)
  (hq : ATG.aligned q A B C D) : p = q
~~~

### ATG.target_aligned

[ATG/Route.lean 第 29 行](ATG/Route.lean#L29)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.target_aligned {I K : Type} [DecidableEq I] [Field K] {A B C D : ATG.Site I} (w : I → I → I → I → K)
  (h : ATG.target w A B C D ≠ 0) : ∃ p, ATG.aligned p A B C D ∧ ATG.labelWeight w p ≠ 0
~~~

### ATG.route_nonneg

[ATG/Route.lean 第 70 行](ATG/Route.lean#L70)　公理依赖为 propext, Quot.sound

~~~lean
ATG.route_nonneg {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K] (w : I → I → I → I → K)
  (slot : I × I → Option (ATG.Lab I)) (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p) : (ATG.route w slot).Nonneg
~~~

### ATG.route_one

[ATG/Route.lean 第 84 行](ATG/Route.lean#L84)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.route_one {I K : Type} [DecidableEq I] [Field K] [Fintype I] (w : I → I → I → I → K)
  (slot : I × I → Option (ATG.Lab I)) (i j : I) : ((ATG.route w slot).term (i, j)).eval = ATG.atom w (slot (i, j))
~~~

### ATG.route_eval

[ATG/Route.lean 第 107 行](ATG/Route.lean#L107)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.route_eval {I K : Type} [DecidableEq I] [Field K] [Fintype I] (w : I → I → I → I → K)
  (slot : I × I → Option (ATG.Lab I)) : (ATG.route w slot).eval = ∑ p, ATG.atom w (slot p)
~~~

## Packing

### ATG.decompose_target

[ATG/Packing.lean 第 15 行](ATG/Packing.lean#L15)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.decompose_target {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] (w : I → I → I → I → K) :
  ATG.target w = ∑ p, ATG.atom w (some ↑p)
~~~

### ATG.packing

[ATG/Packing.lean 第 44 行](ATG/Packing.lean#L44)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.packing {I K M : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] [Fintype M] (w : I → I → I → I → K)
  (hc : ATG.countLabels w ≤ Fintype.card M * Fintype.card I ^ 2) :
  ∃ f, ATG.target w = ATG.network fun i => ATG.route w (f i)
~~~

### ATG.nonnegative_iff

[ATG/Packing.lean 第 73 行](ATG/Packing.lean#L73)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.nonnegative_iff {I K M : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] [Fintype M] [LinearOrder K]
  [IsStrictOrderedRing K] (w : I → I → I → I → K) (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p) :
  (∃ r, (∀ (i : M), (r i).Nonneg) ∧ ATG.target w = ATG.network r) ↔
    ATG.countLabels w ≤ Fintype.card M * Fintype.card I ^ 2
~~~

### ATG.nonnegative_full_iff

[ATG/Packing.lean 第 83 行](ATG/Packing.lean#L83)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.nonnegative_full_iff (I K M : Type) [Fintype I] [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Fintype M] :
  (∃ r, (∀ (i : M), (r i).Nonneg) ∧ (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.network r) ↔
    Fintype.card I ^ 2 ≤ Fintype.card M
~~~

## Border

### ATG.witness_eval

[ATG/Border.lean 第 30 行](ATG/Border.lean#L30)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.witness_eval {I K : Type} [Field K] [Fintype I] [AddCommGroup I] [DecidableEq I] (Y : ATG.Tensor I K) :
  (MvPolynomial.eval (ATG.coords Y)) (ATG.witness I K) = (ATG.contract (ATG.select 0) (fun x => 1) (ATG.shift 0) Y).det
~~~

### ATG.witness_target

[ATG/Border.lean 第 39 行](ATG/Border.lean#L39)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.witness_target {I K : Type} [Field K] [Fintype I] [AddCommGroup I] [DecidableEq I] :
  (MvPolynomial.eval (ATG.coords (ATG.target fun x x_1 x_2 x_3 => 1))) (ATG.witness I K) = 1
~~~

### ATG.witness_vanish

[ATG/Border.lean 第 47 行](ATG/Border.lean#L47)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.witness_vanish {I K : Type} [Field K] [Fintype I] [AddCommGroup I] [DecidableEq I] {J : Type} [Fintype J]
  (u : J → ATG.Term I K) (bound : Fintype.card J < Fintype.card I ^ 3) :
  (MvPolynomial.eval (ATG.coords (ATG.output u))) (ATG.witness I K) = 0
~~~

### ATG.border_ring

[ATG/Border.lean 第 61 行](ATG/Border.lean#L61)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.border_ring {I K : Type} [Field K] [Fintype I] [AddCommGroup I] [DecidableEq I] {L M : Type} [Fintype M] [Fintype L]
  (h : ATG.InZeroClosure (fun Y => ∃ r, ATG.network r = Y) (ATG.target fun x x_1 x_2 x_3 => 1)) :
  Fintype.card I ≤ Fintype.card M
~~~

## Cross

### ATG.cross_self

[ATG/Cross.lean 第 19 行](ATG/Cross.lean#L19)　公理依赖为 无

~~~lean
ATG.cross_self {I : Type} (h : Bool) (p : ATG.Lab I) : ATG.cross h p p = ATG.point p
~~~

### ATG.cross_identifies

[ATG/Cross.lean 第 22 行](ATG/Cross.lean#L22)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.cross_identifies {I : Type} {h h' : Bool} {p q r s : ATG.Lab I} (he : ATG.cross h p q = ATG.cross h' r s) :
  p = r ∧ q = s
~~~

### ATG.point_injective

[ATG/Cross.lean 第 32 行](ATG/Cross.lean#L32)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.point_injective {I : Type} : Function.Injective ATG.point
~~~

### ATG.cross_injective

[ATG/Cross.lean 第 37 行](ATG/Cross.lean#L37)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.cross_injective {I : Type} (h : Bool) : Function.Injective fun u => ATG.cross h u.1 u.2
~~~

### ATG.off_cross

[ATG/Cross.lean 第 41 行](ATG/Cross.lean#L41)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.off_cross {I : Type} (h : Bool) {p q : ATG.Lab I} (hne : p ≠ q) (u : ATG.Lab I) : ATG.cross h p q ≠ ATG.point u
~~~

### ATG.term_cross

[ATG/Cross.lean 第 52 行](ATG/Cross.lean#L52)　公理依赖为 propext, Quot.sound

~~~lean
ATG.term_cross {I K : Type} [Field K] (t : ATG.Term I K) (p q : ATG.Lab I) :
  ATG.reading t.eval p * ATG.reading t.eval q =
    ATG.coords t.eval (ATG.cross t.isH p q) * ATG.coords t.eval (ATG.cross t.isH q p)
~~~

### ATG.reading_target

[ATG/Cross.lean 第 59 行](ATG/Cross.lean#L59)　公理依赖为 propext, Quot.sound

~~~lean
ATG.reading_target {I K : Type} [Field K] [DecidableEq I] (w : I → I → I → I → K) (p : ATG.Lab I) :
  ATG.reading (ATG.target w) p = ATG.labelWeight w p
~~~

### ATG.target_off

[ATG/Cross.lean 第 62 行](ATG/Cross.lean#L62)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.target_off {I K : Type} [Field K] [DecidableEq I] (w : I → I → I → I → K) (x : ATG.Query I)
  (h : ∀ (p : ATG.Lab I), x ≠ ATG.point p) : ATG.coords (ATG.target w) x = 0
~~~

### ATG.sum_points

[ATG/Cross.lean 第 71 行](ATG/Cross.lean#L71)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.sum_points {I : Type} [Fintype I] {V : Type} [AddCommMonoid V] (f : ATG.Query I → V)
  (hz : ∀ (x : ATG.Query I), (∀ (p : ATG.Lab I), x ≠ ATG.point p) → f x = 0) : ∑ x, f x = ∑ p, f (ATG.point p)
~~~

## Counting

### ATG.coords_output

[ATG/Counting.lean 第 19 行](ATG/Counting.lean#L19)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.coords_output {I J K : Type} [Fintype J] [Field K] (u : J → ATG.Term I K) (x : ATG.Query I) :
  ATG.coords (ATG.output u) x = ∑ i, ATG.coords (u i).eval x
~~~

### ATG.count_nocancel

[ATG/Counting.lean 第 23 行](ATG/Counting.lean#L23)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.count_nocancel {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K] [DecidableEq K]
  (w : I → I → I → I → K) (u : J → ATG.Term I K) (hn : ATG.NoCancel u) :
  ATG.countLabels w ≤ Fintype.card J + (ATG.errors (ATG.target w) (ATG.output u)).card
~~~

### ATG.TermsNonneg.noCancel

[ATG/Counting.lean 第 89 行](ATG/Counting.lean#L89)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.TermsNonneg.noCancel {I J K : Type} [Fintype J] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {u : J → ATG.Term I K} (h : ATG.TermsNonneg u) : ATG.NoCancel u
~~~

### ATG.nonneg_terms

[ATG/Counting.lean 第 97 行](ATG/Counting.lean#L97)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.nonneg_terms {I K L M : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype L]
  (r : M → ATG.RingData I L K) (h : ∀ (i : M), (r i).Nonneg) : ATG.TermsNonneg (ATG.terms r)
~~~

### ATG.count_nonneg

[ATG/Counting.lean 第 101 行](ATG/Counting.lean#L101)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.count_nonneg {I K L M : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] [LinearOrder K]
  [IsStrictOrderedRing K] [Fintype L] [Fintype M] (w : I → I → I → I → K) (r : M → ATG.RingData I L K)
  (h : ∀ (i : M), (r i).Nonneg) :
  ATG.countLabels w ≤ Fintype.card M * Fintype.card I ^ 2 + (ATG.errors (ATG.target w) (ATG.network r)).card
~~~

## Closure

### ATG.closed_rank

[ATG/Closure.lean 第 20 行](ATG/Closure.lean#L20)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.closed_rank {I U K : Type} [Field K] [Fintype U] [DecidableEq U] {P : ATG.Tensor I K → Prop} {Y : ATG.Tensor I K}
  {R : ℕ} (h : ATG.InZeroClosure P Y) (A : Matrix U U (MvPolynomial (ATG.Query I) K))
  (hp : ∀ (T : ATG.Tensor I K), P T → (ATG.atTensor T A).rank ≤ R) : (ATG.atTensor Y A).rank ≤ R
~~~

### ATG.closed_passes

[ATG/Closure.lean 第 68 行](ATG/Closure.lean#L68)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.closed_passes {I K : Type} [Field K] {P : ATG.Tensor I K → Prop} {Y : ATG.Tensor I K} {R : ℕ} [Fintype I]
  (h : ATG.InZeroClosure P Y) (hp : ∀ (T : ATG.Tensor I K), P T → ATG.Passes T R) : ATG.Passes Y R
~~~

### ATG.border_passes

[ATG/Closure.lean 第 85 行](ATG/Closure.lean#L85)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.border_passes {I K : Type} [Field K] {Y : ATG.Tensor I K} {R : ℕ} [Fintype I] (h : ATG.BorderBudget R Y) :
  ATG.Passes Y R
~~~

### ATG.Mask.passes

[ATG/Closure.lean 第 91 行](ATG/Closure.lean#L91)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.passes {I K : Type} [Field K] {Y : ATG.Tensor I K} {R : ℕ} [Fintype I] (m : ATG.Mask I) (h : ATG.Passes Y R) :
  ATG.Passes (m.apply Y) R
~~~

### ATG.border_hamming

[ATG/Closure.lean 第 120 行](ATG/Closure.lean#L120)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.border_hamming {I K : Type} [Field K] {Y : ATG.Tensor I K} {R : ℕ} [Fintype I] [AddCommGroup I] [DecidableEq I]
  [DecidableEq K] (m : ATG.Mask I) (h : ATG.BorderBudget R Y) : ATG.deficit m.weight R ≤ (m.badQueries Y).card
~~~

## Energy

### ATG.kernel_energy

[ATG/Energy.lean 第 16 行](ATG/Energy.lean#L16)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.kernel_energy {K U : Type} [RCLike K] [Fintype U] [DecidableEq U] (M : Matrix U U K) (d : U → K)
  (hd : ∀ (i : U), ‖d i‖ = 1) : ↑(Fintype.card U) ≤ ↑M.rank + ∑ i, ∑ j, ‖(Matrix.diagonal d - M) i j‖ ^ 2
~~~

## Signs

### ATG.sign_step

[ATG/Signs.lean 第 14 行](ATG/Signs.lean#L14)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.sign_step {K V : Type} [RCLike K] [Fintype V] (x y : V → K) :
  ∃ a, (a = 1 ∨ a = -1) ∧ ∑ j, ‖x j + a * y j‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 + ∑ j, ‖y j‖ ^ 2
~~~

### ATG.sign_energy

[ATG/Signs.lean 第 27 行](ATG/Signs.lean#L27)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.sign_energy {K U V : Type} [RCLike K] [Fintype V] (s : Finset U) (f : U → V → K) :
  ∃ σ, (∀ (i : U), ‖σ i‖ = 1) ∧ ∑ j, ‖∑ i ∈ s, σ i * f i j‖ ^ 2 ≤ ∑ i ∈ s, ∑ j, ‖f i j‖ ^ 2
~~~

## Compression

### ATG.sum_sliceEnergy

[ATG/Compression.lean 第 21 行](ATG/Compression.lean#L21)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.sum_sliceEnergy {K I : Type} [RCLike K] [Fintype I] [AddCommGroup I] [DecidableEq I] (E : ATG.Tensor I K) :
  ∑ t, ATG.sliceEnergy t E = ATG.energy E
~~~

### ATG.compress

[ATG/Compression.lean 第 42 行](ATG/Compression.lean#L42)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.compress {K I : Type} [RCLike K] [Fintype I] [AddCommGroup I] [DecidableEq I] (t : I) (E : ATG.Tensor I K) :
  ∃ σ z,
    (∀ (A : ATG.Site I), ‖σ A‖ = 1) ∧
      (∀ (C : ATG.Site I), ‖z C‖ = 1) ∧
        ∑ B, ∑ D, ‖ATG.contract (fun A => σ A * ATG.select t A) z (ATG.shift t) E B D‖ ^ 2 ≤ ATG.sliceEnergy t E
~~~

### ATG.signed_contract

[ATG/Compression.lean 第 78 行](ATG/Compression.lean#L78)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.signed_contract {K I : Type} [RCLike K] [Fintype I] [AddCommGroup I] [DecidableEq I] (w : I → I → I → I → K) (t : I)
  (σ z : ATG.Site I → K) :
  ATG.contract (fun A => σ A * ATG.select t A) z (ATG.shift t) (ATG.target w) =
    Matrix.diagonal (ATG.signedFiber w t σ z)
~~~

## Partial

### ATG.partial_energy

[ATG/Partial.lean 第 7 行](ATG/Partial.lean#L7)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.partial_energy {K U : Type} [RCLike K] [Fintype U] [DecidableEq U] (M : Matrix U U K) (d : U → K) (s : Finset U)
  (hd : ∀ i ∈ s, ‖d i‖ = 1) {R : ℕ} (hr : M.rank ≤ R) : ↑(s.card - R) ≤ ∑ i, ∑ j, ‖(Matrix.diagonal d - M) i j‖ ^ 2
~~~

## Frobenius

### ATG.contract_sub

[ATG/Frobenius.lean 第 18 行](ATG/Frobenius.lean#L18)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.contract_sub {K I : Type} [RCLike K] [Fintype I] (x z : ATG.Site I → K) (p : ATG.Site I → ATG.Site I)
  (T S : ATG.Tensor I K) : ATG.contract x z p (T - S) = ATG.contract x z p T - ATG.contract x z p S
~~~

### ATG.slice_bound

[ATG/Frobenius.lean 第 23 行](ATG/Frobenius.lean#L23)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.slice_bound {K I : Type} [RCLike K] [Fintype I] [AddCommGroup I] [DecidableEq I] [DecidableEq K]
  {Y : ATG.Tensor I K} {R : ℕ} (w : I → I → I → I → K) (hw : ∀ (a b c j : I), w a b c j ≠ 0 → ‖w a b c j‖ = 1)
  (hy : ATG.Passes Y R) (t : I) : ↑((ATG.active w t).card - R) ≤ ATG.sliceEnergy t (ATG.target w - Y)
~~~

### ATG.frobenius

[ATG/Frobenius.lean 第 35 行](ATG/Frobenius.lean#L35)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.frobenius {K I : Type} [RCLike K] [Fintype I] [AddCommGroup I] [DecidableEq I] [DecidableEq K] {Y : ATG.Tensor I K}
  {R : ℕ} (w : I → I → I → I → K) (hw : ∀ (a b c j : I), w a b c j ≠ 0 → ‖w a b c j‖ = 1) (hy : ATG.Passes Y R) :
  ↑(ATG.deficit w R) ≤ ATG.energy (ATG.target w - Y)
~~~

### ATG.Mask.frobenius

[ATG/Frobenius.lean 第 47 行](ATG/Frobenius.lean#L47)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.frobenius {K I : Type} [RCLike K] [Fintype I] [AddCommGroup I] [DecidableEq I] [DecidableEq K]
  {Y : ATG.Tensor I K} {R : ℕ} (m : ATG.Mask I) (hy : ATG.Passes Y R) : ↑(ATG.deficit m.weight R) ≤ m.errorEnergy Y
~~~

### ATG.border_frobenius

[ATG/Frobenius.lean 第 60 行](ATG/Frobenius.lean#L60)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.border_frobenius {K I : Type} [RCLike K] [Fintype I] [AddCommGroup I] [DecidableEq I] [DecidableEq K]
  {Y : ATG.Tensor I K} {R : ℕ} (m : ATG.Mask I) (h : ATG.BorderBudget R Y) : ↑(ATG.deficit m.weight R) ≤ m.errorEnergy Y
~~~

### ATG.ring_frobenius

[ATG/Frobenius.lean 第 64 行](ATG/Frobenius.lean#L64)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.ring_frobenius {K I : Type} [RCLike K] [Fintype I] [AddCommGroup I] [DecidableEq I] [DecidableEq K] {L M : Type}
  [Fintype L] [Fintype M] (m : ATG.Mask I) (r : M → ATG.RingData I L K) :
  ↑(ATG.countLabels m.weight) ≤ ↑(Fintype.card M) * ↑(Fintype.card I) ^ 3 + m.errorEnergy (ATG.network r)
~~~

## Score

### ATG.label_point

[ATG/Score.lean 第 19 行](ATG/Score.lean#L19)　公理依赖为 无

~~~lean
ATG.label_point {I : Type} (p : ATG.Lab I) : ATG.labelOf (ATG.point p) = p
~~~

### ATG.attenuate_point

[ATG/Score.lean 第 25 行](ATG/Score.lean#L25)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.attenuate_point {I : Type} [DecidableEq I] (s : ATG.Lab I → ℝ) (p : ATG.Lab I) : ATG.attenuate s (ATG.point p) = s p
~~~

### ATG.attenuate_else

[ATG/Score.lean 第 28 行](ATG/Score.lean#L28)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.attenuate_else {I : Type} [DecidableEq I] (s : ATG.Lab I → ℝ) (x : ATG.Query I)
  (h : ∀ (p : ATG.Lab I), x ≠ ATG.point p) : ATG.attenuate s x = 1
~~~

### ATG.cross_pair

[ATG/Score.lean 第 38 行](ATG/Score.lean#L38)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.cross_pair {I : Type} [DecidableEq I] (t : ATG.Term I ℝ) (h : ∀ (x : ATG.Query I), 0 ≤ ATG.coords t.eval x)
  (s : ATG.Lab I → ℝ) (hs : ∀ (p : ATG.Lab I), 0 ≤ s p ∧ s p ≤ 1) (p q : ATG.Lab I) :
  2 * (s p * ATG.reading t.eval p * (s q * ATG.reading t.eval q)) ≤
    (ATG.attenuate s (ATG.cross t.isH p q) * ATG.coords t.eval (ATG.cross t.isH p q)) ^ 2 +
      (ATG.attenuate s (ATG.cross t.isH q p) * ATG.coords t.eval (ATG.cross t.isH q p)) ^ 2
~~~

### ATG.score_term

[ATG/Score.lean 第 55 行](ATG/Score.lean#L55)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.score_term {I : Type} [DecidableEq I] [Fintype I] (t : ATG.Term I ℝ)
  (h : ∀ (x : ATG.Query I), 0 ≤ ATG.coords t.eval x) (s : ATG.Lab I → ℝ) (hs : ∀ (p : ATG.Lab I), 0 ≤ s p ∧ s p ≤ 1) :
  ATG.score s t.eval ^ 2 ≤ ATG.cost s t.eval
~~~

### ATG.score_output

[ATG/Score.lean 第 79 行](ATG/Score.lean#L79)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.score_output {I J : Type} [Fintype I] [Fintype J] (s : ATG.Lab I → ℝ) (u : J → ATG.Term I ℝ) :
  ATG.score s (ATG.output u) = ∑ i, ATG.score s (u i).eval
~~~

### ATG.cost_output

[ATG/Score.lean 第 84 行](ATG/Score.lean#L84)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.cost_output {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] (s : ATG.Lab I → ℝ) (u : J → ATG.Term I ℝ)
  (hu : ATG.TermsNonneg u) : ∑ i, ATG.cost s (u i).eval ≤ ATG.cost s (ATG.output u)
~~~

### ATG.score_budget

[ATG/Score.lean 第 102 行](ATG/Score.lean#L102)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.score_budget {I J : Type} [DecidableEq I] [Fintype I] [Fintype J] (s : ATG.Lab I → ℝ)
  (hs : ∀ (p : ATG.Lab I), 0 ≤ s p ∧ s p ≤ 1) (u : J → ATG.Term I ℝ) (hu : ATG.TermsNonneg u) (τ : ℝ) :
  2 * τ * ATG.score s (ATG.output u) ≤ ↑(Fintype.card J) * τ ^ 2 + ATG.cost s (ATG.output u)
~~~

## Threshold

### ATG.clip_test

[ATG/Threshold.lean 第 15 行](ATG/Threshold.lean#L15)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.clip_test (w y τ : ℝ) (hy : 0 ≤ y) (ht : 0 ≤ τ) :
  ∃ a, (0 ≤ a ∧ a ≤ 1) ∧ min (w ^ 2) (τ ^ 2) + (a * y) ^ 2 ≤ (w - y) ^ 2 + 2 * τ * (a * y)
~~~

### ATG.energy_queries

[ATG/Threshold.lean 第 32 行](ATG/Threshold.lean#L32)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.energy_queries {I : Type} [Fintype I] (Y : ATG.Tensor I ℝ) : ATG.energy Y = ∑ x, ATG.coords Y x ^ 2
~~~

### ATG.cost_identity

[ATG/Threshold.lean 第 47 行](ATG/Threshold.lean#L47)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.cost_identity {I : Type} [Fintype I] [DecidableEq I] (w : I → I → I → I → ℝ) (s : ATG.Lab I → ℝ)
  (Y : ATG.Tensor I ℝ) :
  ATG.cost s Y - ATG.energy (ATG.target w - Y) =
    ∑ p, ((s p * ATG.reading Y p) ^ 2 - (ATG.labelWeight w p - ATG.reading Y p) ^ 2)
~~~

### ATG.threshold_bound

[ATG/Threshold.lean 第 68 行](ATG/Threshold.lean#L68)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.threshold_bound {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (w : I → I → I → I → ℝ) (u : J → ATG.Term I ℝ)
  (hu : ATG.TermsNonneg u) {τ : ℝ} (ht : 0 ≤ τ) :
  ATG.clipped w τ ≤ ↑(Fintype.card J) * τ ^ 2 + ATG.energy (ATG.target w - ATG.output u)
~~~

### ATG.threshold_ring

[ATG/Threshold.lean 第 84 行](ATG/Threshold.lean#L84)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.threshold_ring {I L M : Type} [Fintype I] [DecidableEq I] [Fintype L] [Fintype M] (w : I → I → I → I → ℝ)
  (r : M → ATG.RingData I L ℝ) (hr : ∀ (i : M), (r i).Nonneg) {τ : ℝ} (ht : 0 ≤ τ) :
  ATG.clipped w τ ≤ ↑(Fintype.card M * Fintype.card I ^ 2) * τ ^ 2 + ATG.energy (ATG.target w - ATG.network r)
~~~

## Largest

### ATG.choose_largest

[ATG/Largest.lean 第 15 行](ATG/Largest.lean#L15)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.choose_largest {U : Type} (g : U → ℝ) (hg : ∀ (p : U), 0 ≤ g p) (s : Finset U) (R : ℕ) :
  ∃ S τ, S ⊆ s ∧ S.card = min R s.card ∧ 0 ≤ τ ∧ (s.card ≤ R → τ = 0) ∧ (∀ p ∈ S, τ ≤ g p) ∧ ∀ p ∈ s, p ∉ S → g p ≤ τ
~~~

## Trim

### ATG.trim_value

[ATG/Trim.lean 第 19 行](ATG/Trim.lean#L19)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.trim_value {I K : Type} [DecidableEq I] [Field K] (w : I → I → I → I → K) (S : Finset (ATG.Lab I)) (p : ATG.Lab I) :
  ATG.labelWeight (ATG.trim w S) p = if p ∈ S then ATG.labelWeight w p else 0
~~~

### ATG.trim_count

[ATG/Trim.lean 第 22 行](ATG/Trim.lean#L22)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.trim_count {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] (w : I → I → I → I → K)
  {S : Finset (ATG.Lab I)} (hs : S ⊆ ATG.liveSet w) : ATG.countLabels (ATG.trim w S) = S.card
~~~

### ATG.trim_errors

[ATG/Trim.lean 第 32 行](ATG/Trim.lean#L32)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.trim_errors {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] (w : I → I → I → I → K)
  {S : Finset (ATG.Lab I)} (hs : S ⊆ ATG.liveSet w) :
  (ATG.errors (ATG.target w) (ATG.target (ATG.trim w S))).card = ATG.countLabels w - S.card
~~~

### ATG.trim_energy

[ATG/Trim.lean 第 54 行](ATG/Trim.lean#L54)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.trim_energy {I : Type} [Fintype I] [DecidableEq I] (w : I → I → I → I → ℝ) (S : Finset (ATG.Lab I)) :
  ATG.energy (ATG.target w - ATG.target (ATG.trim w S)) = ATG.tailLoss w S
~~~

## FixedTest

### ATG.scale_bounds

[ATG/FixedTest.lean 第 15 行](ATG/FixedTest.lean#L15)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.scale_bounds (w : ℝ) {τ : ℝ} (hτ : 0 < τ) : 0 < ATG.scaleAt w τ ∧ ATG.scaleAt w τ ≤ 1
~~~

### ATG.diagGap_large

[ATG/FixedTest.lean 第 27 行](ATG/FixedTest.lean#L27)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.diagGap_large (y : ℝ) {w τ : ℝ} (ht : 0 < τ) (h : τ < w) : ATG.diagGap w y τ = (1 - (τ / w) ^ 2) * (w - y) ^ 2
~~~

### ATG.diagGap_small

[ATG/FixedTest.lean 第 34 行](ATG/FixedTest.lean#L34)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.diagGap_small (y : ℝ) {w τ : ℝ} (hw : 0 ≤ w) (h : w ≤ τ) : ATG.diagGap w y τ = 2 * (τ - w) * y
~~~

### ATG.diagGap_spec

[ATG/FixedTest.lean 第 39 行](ATG/FixedTest.lean#L39)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.diagGap_spec {w y τ : ℝ} (hw : 0 ≤ w) (hy : 0 ≤ y) (ht : 0 < τ) :
  0 ≤ ATG.diagGap w y τ ∧ (ATG.diagGap w y τ = 0 ↔ (τ < w → y = w) ∧ (w < τ → y = 0))
~~~

### ATG.split_gap

[ATG/FixedTest.lean 第 63 行](ATG/FixedTest.lean#L63)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.split_gap {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (w : I → I → I → I → ℝ) (τ : ℝ)
  (u : J → ATG.Term I ℝ) :
  ↑(Fintype.card J) * τ ^ 2 + ATG.energy (ATG.target w - ATG.output u) - ATG.clipped w τ =
    ∑ p, ATG.diagGap (ATG.labelWeight w p) (ATG.reading (ATG.output u) p) τ + ATG.budgetGap (ATG.testAt w τ) τ u
~~~

### ATG.cutoff_equality

[ATG/FixedTest.lean 第 74 行](ATG/FixedTest.lean#L74)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.cutoff_equality {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (w : I → I → I → I → ℝ)
  (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p) {τ : ℝ} (ht : 0 < τ) (u : J → ATG.Term I ℝ)
  (hu : ATG.TermsNonneg u) :
  ↑(Fintype.card J) * τ ^ 2 + ATG.energy (ATG.target w - ATG.output u) = ATG.clipped w τ ↔
    (∀ (p : ATG.Lab I),
        (τ < ATG.labelWeight w p → ATG.reading (ATG.output u) p = ATG.labelWeight w p) ∧
          (ATG.labelWeight w p < τ → ATG.reading (ATG.output u) p = 0)) ∧
      ATG.budgetGap (ATG.testAt w τ) τ u = 0
~~~

## Grid

### ATG.pair_rigid

[ATG/Grid.lean 第 22 行](ATG/Grid.lean#L22)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.pair_rigid {I : Type} [DecidableEq I] (t : ATG.Term I ℝ) (h : ∀ (x : ATG.Query I), 0 ≤ ATG.coords t.eval x)
  (s : ATG.Lab I → ℝ) (hs : ∀ (p : ATG.Lab I), 0 ≤ s p ∧ s p ≤ 1) (p q : ATG.Lab I)
  (he :
    2 * (ATG.mass s t p * ATG.mass s t q) = ATG.tile s t (ATG.cross t.isH p q) + ATG.tile s t (ATG.cross t.isH q p)) :
  ATG.tile s t (ATG.cross t.isH p q) = ATG.mass s t p * ATG.mass s t q
~~~

### ATG.grid_sum

[ATG/Grid.lean 第 47 行](ATG/Grid.lean#L47)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.grid_sum {I : Type} [DecidableEq I] [Fintype I] (s : ATG.Lab I → ℝ) (t : ATG.Term I ℝ) :
  ∑ p, ∑ q, ATG.tile s t (ATG.cross t.isH p q) ≤ ATG.cost s t.eval ∧
    (∑ p, ∑ q, ATG.tile s t (ATG.cross t.isH p q) = ATG.cost s t.eval ↔
      ∀ (x : ATG.Query I), (∀ (p q : ATG.Lab I), x ≠ ATG.cross t.isH p q) → ATG.coords t.eval x = 0)
~~~

### ATG.score_eq_iff_grid

[ATG/Grid.lean 第 75 行](ATG/Grid.lean#L75)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.score_eq_iff_grid {I : Type} [DecidableEq I] [Fintype I] (t : ATG.Term I ℝ)
  (h : ∀ (x : ATG.Query I), 0 ≤ ATG.coords t.eval x) (s : ATG.Lab I → ℝ) (hs : ∀ (p : ATG.Lab I), 0 ≤ s p ∧ s p ≤ 1) :
  ATG.score s t.eval ^ 2 = ATG.cost s t.eval ↔ ATG.Grid s t
~~~

## Exclusive

### ATG.Exclusive.value

[ATG/Exclusive.lean 第 15 行](ATG/Exclusive.lean#L15)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Exclusive.value {I J : Type} [Fintype J] {u : J → ATG.Term I ℝ} (h : ATG.Exclusive u) (i : J) (x : ATG.Query I)
  (hi : ATG.coords (u i).eval x ≠ 0) : ATG.coords (ATG.output u) x = ATG.coords (u i).eval x
~~~

### ATG.sq_sum_spec

[ATG/Exclusive.lean 第 23 行](ATG/Exclusive.lean#L23)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.sq_sum_spec {J : Type} [Fintype J] (f : J → ℝ) (hf : ∀ (i : J), 0 ≤ f i) :
  ∑ i, f i ^ 2 ≤ (∑ i, f i) ^ 2 ∧ (∑ i, f i ^ 2 = (∑ i, f i) ^ 2 ↔ ∀ (i j : J), f i ≠ 0 → f j ≠ 0 → i = j)
~~~

### ATG.attenuate_pos

[ATG/Exclusive.lean 第 55 行](ATG/Exclusive.lean#L55)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.attenuate_pos {I : Type} [DecidableEq I] (s : ATG.Lab I → ℝ) (hs : ∀ (p : ATG.Lab I), 0 < s p) (x : ATG.Query I) :
  0 < ATG.attenuate s x
~~~

### ATG.exclusive_iff

[ATG/Exclusive.lean 第 64 行](ATG/Exclusive.lean#L64)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.exclusive_iff {I J : Type} [Fintype J] [DecidableEq I] [Fintype I] (s : ATG.Lab I → ℝ)
  (hs : ∀ (p : ATG.Lab I), 0 < s p) (u : J → ATG.Term I ℝ) (hu : ATG.TermsNonneg u) :
  ∑ i, ATG.cost s (u i).eval = ATG.cost s (ATG.output u) ↔ ATG.Exclusive u
~~~

### ATG.budget_eq_iff

[ATG/Exclusive.lean 第 82 行](ATG/Exclusive.lean#L82)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.budget_eq_iff {I J : Type} [Fintype J] [DecidableEq I] [Fintype I] (s : ATG.Lab I → ℝ)
  (hs : ∀ (p : ATG.Lab I), 0 < s p ∧ s p ≤ 1) (u : J → ATG.Term I ℝ) (hu : ATG.TermsNonneg u) (τ : ℝ) :
  ATG.budgetGap s τ u = 0 ↔ ATG.Exclusive u ∧ ∀ (i : J), ATG.score s (u i).eval = τ ∧ ATG.Grid s (u i)
~~~

## ExtraErrors

### ATG.hits_sub

[ATG/ExtraErrors.lean 第 21 行](ATG/ExtraErrors.lean#L21)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.hits_sub {I K : Type} [Fintype I] [Field K] [DecidableEq K] (w : I → I → I → I → K) (Y : ATG.Tensor I K) :
  ATG.hits w Y ⊆ ATG.liveSet w
~~~

### ATG.deletion_count

[ATG/ExtraErrors.lean 第 24 行](ATG/ExtraErrors.lean#L24)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.deletion_count {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] (w : I → I → I → I → K)
  (Y : ATG.Tensor I K) :
  (ATG.errors (ATG.target w) Y).card + (ATG.hits w Y).card = ATG.countLabels w + (ATG.extras w Y).card
~~~

### ATG.no_extras

[ATG/ExtraErrors.lean 第 53 行](ATG/ExtraErrors.lean#L53)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.no_extras {I K : Type} [Fintype I] [DecidableEq I] [Field K] [DecidableEq K] (w : I → I → I → I → K)
  (Y : ATG.Tensor I K) (h : (ATG.extras w Y).card = 0) : Y = ATG.target (ATG.trim w (ATG.hits w Y))
~~~

## Opposite

### ATG.cross_oriented

[ATG/Opposite.lean 第 11 行](ATG/Opposite.lean#L11)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.cross_oriented {I : Type} {h h' : Bool} {p q r s : ATG.Lab I} (hn : p ≠ q)
  (he : ATG.cross h p q = ATG.cross h' r s) : h = h'
~~~

### ATG.RingData.opposite_pos

[ATG/Opposite.lean 第 30 行](ATG/Opposite.lean#L30)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.RingData.opposite_pos {I L : Type} [Fintype I] (r : ATG.RingData I L ℝ) (hr : r.Nonneg) (p : L × L)
  (x : ATG.Query I) : 0 ≤ ATG.coords (r.opposite p).eval x
~~~

### ATG.RingData.flip_expand

[ATG/Opposite.lean 第 40 行](ATG/Opposite.lean#L40)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.RingData.flip_expand {I L : Type} [Fintype I] [Fintype L] (r : ATG.RingData I L ℝ) : r.eval = ATG.output r.opposite
~~~

### ATG.Tight.no_reverse

[ATG/Opposite.lean 第 57 行](ATG/Opposite.lean#L57)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.no_reverse {I L M : Type} [Fintype I] [Fintype L] [Fintype M] [DecidableEq I] {w : I → I → I → I → ℝ} {τ : ℝ}
  {r : M → ATG.RingData I L ℝ} (h : ATG.Tight w τ (ATG.terms r)) (m : M) {p q : ATG.Lab I} (hn : p ≠ q) :
  ATG.coords (r m).eval (ATG.cross (!(r m).horizontal) p q) = 0
~~~

### ATG.Tight.one_per_address

[ATG/Opposite.lean 第 72 行](ATG/Opposite.lean#L72)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.one_per_address {I L M : Type} [Fintype I] [Fintype L] [Fintype M] [DecidableEq I] {w : I → I → I → I → ℝ}
  {τ : ℝ} {r : M → ATG.RingData I L ℝ} (h : ATG.Tight w τ (ATG.terms r)) (hr : ∀ (m : M), (r m).Nonneg) (m : M)
  (z : L × L) {p q : ATG.Lab I} (hp : ATG.reading ((r m).opposite z).eval p ≠ 0)
  (hq : ATG.reading ((r m).opposite z).eval q ≠ 0) : p = q
~~~

### ATG.Tight.address_bound

[ATG/Opposite.lean 第 86 行](ATG/Opposite.lean#L86)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Tight.address_bound {I L M : Type} [Fintype I] [Fintype L] [Fintype M] [DecidableEq I] {w : I → I → I → I → ℝ}
  {τ : ℝ} {r : M → ATG.RingData I L ℝ} (h : ATG.Tight w τ (ATG.terms r)) (hr : ∀ (m : M), (r m).Nonneg) :
  (ATG.hits w (ATG.output (ATG.terms r))).card ≤ Fintype.card M * Fintype.card L ^ 2
~~~

## MaskedOpt

### ATG.Mask.erase_nonneg

[ATG/MaskedOpt.lean 第 12 行](ATG/MaskedOpt.lean#L12)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.erase_nonneg {I L : Type} (m : ATG.Mask I) (r : ATG.RingData I L ℝ) (h : r.Nonneg) : (m.erase r).Nonneg
~~~

### ATG.Mask.losses

[ATG/MaskedOpt.lean 第 20 行](ATG/MaskedOpt.lean#L20)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.losses {I L M : Type} [Fintype I] [DecidableEq I] [Fintype L] [Fintype M] (m : ATG.Mask I)
  (r : M → ATG.RingData I L ℝ) :
  m.mistakes r = ATG.errors (ATG.target m.weight) (m.apply (ATG.network r)) ∧
    m.errorEnergy (ATG.network r) = ATG.energy (ATG.target m.weight - m.apply (ATG.network r))
~~~

### ATG.Mask.weight_binary

[ATG/MaskedOpt.lean 第 35 行](ATG/MaskedOpt.lean#L35)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.weight_binary {I : Type} (m : ATG.Mask I) (p : ATG.Lab I) :
  ATG.labelWeight m.weight p = 0 ∨ ATG.labelWeight m.weight p = 1
~~~

### ATG.Mask.clipped

[ATG/MaskedOpt.lean 第 41 行](ATG/MaskedOpt.lean#L41)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.clipped {I : Type} [Fintype I] (m : ATG.Mask I) : ATG.clipped m.weight 1 = ↑(ATG.countLabels m.weight)
~~~

### ATG.Mask.lower

[ATG/MaskedOpt.lean 第 49 行](ATG/MaskedOpt.lean#L49)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.lower {I L M : Type} [Fintype I] [DecidableEq I] [Fintype L] [Fintype M] (m : ATG.Mask I)
  (r : M → ATG.RingData I L ℝ) (hr : ∀ (i : M), (r i).Nonneg) :
  ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2 ≤ (m.mistakes r).card ∧
    ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2) ≤ m.errorEnergy (ATG.network r)
~~~

### ATG.Mask.trim_fixed

[ATG/MaskedOpt.lean 第 68 行](ATG/MaskedOpt.lean#L68)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.trim_fixed {I : Type} [DecidableEq I] (m : ATG.Mask I) (S : Finset (ATG.Lab I)) :
  m.apply (ATG.target (ATG.trim m.weight S)) = ATG.target (ATG.trim m.weight S)
~~~

### ATG.Mask.trim_loss

[ATG/MaskedOpt.lean 第 82 行](ATG/MaskedOpt.lean#L82)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.trim_loss {I : Type} [Fintype I] [DecidableEq I] (m : ATG.Mask I) (S : Finset (ATG.Lab I)) :
  ATG.energy (ATG.target m.weight - ATG.target (ATG.trim m.weight S)) =
    ↑(ATG.errors (ATG.target m.weight) (ATG.target (ATG.trim m.weight S))).card
~~~

### ATG.Mask.attain

[ATG/MaskedOpt.lean 第 100 行](ATG/MaskedOpt.lean#L100)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.attain {I : Type} [Fintype I] [DecidableEq I] (m : ATG.Mask I) (M : Type) [Fintype M] :
  ∃ r,
    (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = true) ∧
      (m.mistakes r).card = ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2 ∧
        m.errorEnergy (ATG.network r) = ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2)
~~~

## Stability

### ATG.boost_value

[ATG/Stability.lean 第 20 行](ATG/Stability.lean#L20)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.boost_value {I : Type} [DecidableEq I] (w : I → I → I → I → ℝ) (S : Finset (ATG.Lab I)) (k : ℝ) (p : ATG.Lab I) :
  ATG.labelWeight (ATG.boost w S k) p = if p ∈ S then ATG.labelWeight w p else k * ATG.labelWeight w p
~~~

### ATG.target_boost

[ATG/Stability.lean 第 24 行](ATG/Stability.lean#L24)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.target_boost {I : Type} [DecidableEq I] (w : I → I → I → I → ℝ) (S : Finset (ATG.Lab I)) (k : ℝ) (x : ATG.Query I) :
  ATG.coords (ATG.target (ATG.boost w S k)) x =
    ATG.coords (ATG.target (ATG.trim w S)) x +
      k * (ATG.coords (ATG.target w) x - ATG.coords (ATG.target (ATG.trim w S)) x)
~~~

### ATG.interpolate_energy

[ATG/Stability.lean 第 40 行](ATG/Stability.lean#L40)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.interpolate_energy {I : Type} [Fintype I] (T Z W Y : ATG.Tensor I ℝ) (k : ℝ)
  (hW : ∀ (x : ATG.Query I), ATG.coords W x = ATG.coords Z x + k * (ATG.coords T x - ATG.coords Z x)) :
  ATG.energy (W - Y) - ATG.energy (W - Z) = k * (ATG.energy (T - Y) - ATG.energy (T - Z)) - (k - 1) * ATG.energy (Z - Y)
~~~

### ATG.Cutoff.inflated

[ATG/Stability.lean 第 62 行](ATG/Stability.lean#L62)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Cutoff.inflated {I : Type} [DecidableEq I] [Fintype I] {w : I → I → I → I → ℝ} {S : Finset (ATG.Lab I)} {R : ℕ}
  {a b : ℝ} (h : ATG.Cutoff w R S a b) (hb : 0 < b) :
  ATG.clipped (ATG.boost w S (a / b)) a =
    ↑R * a ^ 2 + ATG.energy (ATG.target (ATG.boost w S (a / b)) - ATG.target (ATG.trim w S))
~~~

### ATG.energy_le_zero

[ATG/Stability.lean 第 83 行](ATG/Stability.lean#L83)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.energy_le_zero {I : Type} [Fintype I] {T Y : ATG.Tensor I ℝ} (h : ATG.energy (T - Y) ≤ 0) : Y = T
~~~

### ATG.Cutoff.stability

[ATG/Stability.lean 第 93 行](ATG/Stability.lean#L93)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Cutoff.stability {I M L : Type} [DecidableEq I] [Fintype I] {w : I → I → I → I → ℝ} {S : Finset (ATG.Lab I)}
  {a b : ℝ} [Fintype M] [Fintype L] (h : ATG.Cutoff w (Fintype.card M * Fintype.card I ^ 2) S a b)
  (r : M → ATG.RingData I L ℝ) (hr : ∀ (i : M), (r i).Nonneg) :
  (a - b) * ATG.energy (ATG.target (ATG.trim w S) - ATG.network r) ≤
    a * (ATG.energy (ATG.target w - ATG.network r) - ATG.tailLoss w S)
~~~

### ATG.Cutoff.unique

[ATG/Stability.lean 第 117 行](ATG/Stability.lean#L117)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Cutoff.unique {I M L : Type} [DecidableEq I] [Fintype I] {w : I → I → I → I → ℝ} {S : Finset (ATG.Lab I)} {a b : ℝ}
  [Fintype M] [Fintype L] (h : ATG.Cutoff w (Fintype.card M * Fintype.card I ^ 2) S a b) (gap : b < a)
  (r : M → ATG.RingData I L ℝ) (hr : ∀ (i : M), (r i).Nonneg)
  (best : ATG.energy (ATG.target w - ATG.network r) ≤ ATG.tailLoss w S) : ATG.network r = ATG.target (ATG.trim w S)
~~~

## Sharpness

### ATG.relocate_value

[ATG/Sharpness.lean 第 21 行](ATG/Sharpness.lean#L21)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.relocate_value {I : Type} [DecidableEq I] (w : I → I → I → I → ℝ) (S : Finset (ATG.Lab I)) (p q : ATG.Lab I) (a : ℝ)
  (u : ATG.Lab I) :
  ATG.labelWeight (ATG.relocate w S p q a) u = if u = q then a else if u ∈ S.erase p then ATG.labelWeight w u else 0
~~~

### ATG.energy_labels

[ATG/Sharpness.lean 第 25 行](ATG/Sharpness.lean#L25)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.energy_labels {I : Type} [Fintype I] [DecidableEq I] (w v : I → I → I → I → ℝ) :
  ATG.energy (ATG.target w - ATG.target v) = ∑ p, (ATG.labelWeight w p - ATG.labelWeight v p) ^ 2
~~~

### ATG.relocation_losses

[ATG/Sharpness.lean 第 38 行](ATG/Sharpness.lean#L38)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.relocation_losses {I : Type} [Fintype I] [DecidableEq I] {w : I → I → I → I → ℝ} {S : Finset (ATG.Lab I)} {a b : ℝ}
  {p q : ATG.Lab I} (hp : p ∈ S) (hq : q ∉ S) (ha : ATG.labelWeight w p = a) (hb : ATG.labelWeight w q = b) :
  ATG.energy (ATG.target (ATG.trim w S) - ATG.target (ATG.relocate w S p q a)) = 2 * a ^ 2 ∧
    ATG.energy (ATG.target w - ATG.target (ATG.relocate w S p q a)) - ATG.tailLoss w S = 2 * a * (a - b)
~~~

### ATG.Cutoff.sharp

[ATG/Sharpness.lean 第 77 行](ATG/Sharpness.lean#L77)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Cutoff.sharp {I M : Type} [Fintype I] [DecidableEq I] {w : I → I → I → I → ℝ} {S : Finset (ATG.Lab I)} {a b : ℝ}
  {p q : ATG.Lab I} [Fintype M] (h : ATG.Cutoff w (Fintype.card M * Fintype.card I ^ 2) S a b) (hp : p ∈ S) (hq : q ∉ S)
  (ha : ATG.labelWeight w p = a) (hb : ATG.labelWeight w q = b) :
  ∃ r,
    (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = true) ∧
      ATG.energy (ATG.target (ATG.trim w S) - ATG.network r) = 2 * a ^ 2 ∧
        ATG.energy (ATG.target w - ATG.network r) - ATG.tailLoss w S = 2 * a * (a - b)
~~~

## Collision

### ATG.representatives

[ATG/Collision.lean 第 17 行](ATG/Collision.lean#L17)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.representatives {I J K : Type} [Fintype I] [Fintype J] [Field K] [DecidableEq K] (w : I → I → I → I → K)
  (u : J → ATG.Term I K) :
  ∃ A ⊆ ATG.hits w (ATG.output u),
    A.card ≤ Fintype.card J ∧
      ∀ p ∈ ATG.hits w (ATG.output u), ∃ q ∈ A, ∃ i, ATG.reading (u i).eval p ≠ 0 ∧ ATG.reading (u i).eval q ≠ 0
~~~

### ATG.crossed_pairs

[ATG/Collision.lean 第 51 行](ATG/Collision.lean#L51)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.crossed_pairs {I : Type} {D A : Finset (ATG.Lab I)} {E : Finset (ATG.Query I)} (hd : ∀ p ∈ D, p ∉ A)
  (h : ∀ p ∈ D, ∃ q ∈ A, ∃ b, ATG.cross b p q ∈ E ∧ ATG.cross b q p ∈ E) : 2 * D.card ≤ E.card
~~~

### ATG.collision_bound

[ATG/Collision.lean 第 72 行](ATG/Collision.lean#L72)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.collision_bound {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K] [DecidableEq K]
  (w : I → I → I → I → K) (u : J → ATG.Term I K) (hn : ATG.NoCancel u) :
  2 * ((ATG.hits w (ATG.output u)).card - Fintype.card J) ≤ (ATG.extras w (ATG.output u)).card
~~~

### ATG.hamming_stability

[ATG/Collision.lean 第 96 行](ATG/Collision.lean#L96)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.hamming_stability {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K] [DecidableEq K]
  (w : I → I → I → I → K) (u : J → ATG.Term I K) (hn : ATG.NoCancel u) :
  (ATG.extras w (ATG.output u)).card ≤
      2 * ((ATG.errors (ATG.target w) (ATG.output u)).card - (ATG.countLabels w - Fintype.card J)) ∧
    ATG.countLabels w - Fintype.card J +
        (ATG.hits w (ATG.output u)).card.dist (min (Fintype.card J) (ATG.countLabels w)) ≤
      (ATG.errors (ATG.target w) (ATG.output u)).card
~~~

### ATG.hamming_optimal_iff

[ATG/Collision.lean 第 108 行](ATG/Collision.lean#L108)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.hamming_optimal_iff {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [Field K] [DecidableEq K]
  (w : I → I → I → I → K) (u : J → ATG.Term I K) (hn : ATG.NoCancel u) :
  (ATG.errors (ATG.target w) (ATG.output u)).card = ATG.countLabels w - Fintype.card J ↔
    ∃ S ⊆ ATG.liveSet w, S.card = min (Fintype.card J) (ATG.countLabels w) ∧ ATG.output u = ATG.target (ATG.trim w S)
~~~

## Winners

### ATG.Mask.winners_iff

[ATG/Winners.lean 第 27 行](ATG/Winners.lean#L27)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.winners_iff {I : Type} [Fintype I] [DecidableEq I] {M : Type} [Fintype M] (m : ATG.Mask I)
  (Y : ATG.Tensor I ℝ) :
  Y ∈ m.winners M ↔ ∃ S ⊆ ATG.liveSet m.weight, S.card = m.kept M ∧ Y = ATG.target (ATG.trim m.weight S)
~~~

### ATG.Mask.winner_energy

[ATG/Winners.lean 第 51 行](ATG/Winners.lean#L51)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.winner_energy {I : Type} [Fintype I] [DecidableEq I] {M : Type} [Fintype M] (m : ATG.Mask I)
  {Y : ATG.Tensor I ℝ} (hy : Y ∈ m.winners M) :
  ATG.energy (ATG.target m.weight - Y) = ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2)
~~~

### ATG.trim_injective

[ATG/Winners.lean 第 59 行](ATG/Winners.lean#L59)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.trim_injective {I : Type} [Fintype I] [DecidableEq I] (w : I → I → I → I → ℝ) {S T : Finset (ATG.Lab I)}
  (hs : S ⊆ ATG.liveSet w) (ht : T ⊆ ATG.liveSet w) (h : ATG.target (ATG.trim w S) = ATG.target (ATG.trim w T)) : S = T
~~~

### ATG.Mask.winner_count

[ATG/Winners.lean 第 75 行](ATG/Winners.lean#L75)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.winner_count {I : Type} [Fintype I] [DecidableEq I] (m : ATG.Mask I) (M : Type) [Fintype M] :
  (m.winners M).ncard = (ATG.countLabels m.weight).choose (m.kept M)
~~~

## Blend

### ATG.Blend.cell

[ATG/Blend.lean 第 22 行](ATG/Blend.lean#L22)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.cell {I : Type} [DecidableEq I] (p q : ATG.Lab I) (x : ATG.Query I) :
  ATG.Blend.front p x.1 x.2.1 * ATG.Blend.back q x.2.2.2 x.2.2.1 = if x = ATG.cross true p q then 1 else 0
~~~

### ATG.Blend.rectangle_value

[ATG/Blend.lean 第 32 行](ATG/Blend.lean#L32)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.rectangle_value {I : Type} [DecidableEq I] (p q : ATG.Lab I) (s t : ℝ) (x : ATG.Query I) :
  ATG.coords (ATG.Blend.rectangle p q s t) x =
    (((if x = ATG.point p then s ^ 2 else 0) + if x = ATG.point q then t ^ 2 else 0) +
        if x = ATG.cross true p q then s * t else 0) +
      if x = ATG.cross true q p then s * t else 0
~~~

### ATG.Blend.unit_sum

[ATG/Blend.lean 第 52 行](ATG/Blend.lean#L52)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.unit_sum {I : Type} [DecidableEq I] [Fintype I] (S : Finset (ATG.Lab I)) (x : ATG.Query I) :
  ATG.coords (ATG.Blend.unitTarget S) x = ∑ p ∈ S, if x = ATG.point p then 1 else 0
~~~

### ATG.Blend.unit_trim

[ATG/Blend.lean 第 66 行](ATG/Blend.lean#L66)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.unit_trim {I : Type} [DecidableEq I] [Fintype I] (m : ATG.Mask I) {S : Finset (ATG.Lab I)}
  (hs : S ⊆ ATG.liveSet m.weight) : ATG.Blend.unitTarget S = ATG.target (ATG.trim m.weight S)
~~~

### ATG.Blend.mix_value

[ATG/Blend.lean 第 78 行](ATG/Blend.lean#L78)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.mix_value {I : Type} [DecidableEq I] [Fintype I] (S : Finset (ATG.Lab I)) (p q : ATG.Lab I) (s t : ℝ)
  (x : ATG.Query I) (hp : p ∈ S) :
  ATG.coords (ATG.Blend.mix S p q s t) x =
    (ATG.coords (ATG.Blend.unitTarget S) x - if x = ATG.point p then 1 else 0) +
      ATG.coords (ATG.Blend.rectangle p q s t) x
~~~

## BlendRoute

### ATG.Blend.line_nonneg

[ATG/BlendRoute.lean 第 36 行](ATG/BlendRoute.lean#L36)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.line_nonneg {I M : Type} [DecidableEq I] [DecidableEq M] (f : ATG.Blend.Slots M I → ATG.Lab I)
  (z : ATG.Blend.Slots M I) (q : ATG.Lab I) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (m : M) :
  (ATG.Blend.line f z q s t m).Nonneg
~~~

### ATG.Blend.channel

[ATG/BlendRoute.lean 第 48 行](ATG/BlendRoute.lean#L48)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.channel {I M : Type} [DecidableEq I] [DecidableEq M] [Fintype I] (α β : ATG.Lab I → ATG.Site I)
  (f : ATG.Blend.Slots M I → ATG.Lab I) (z : ATG.Blend.Slots M I) (q : ATG.Lab I) (s t : ℝ) (m : M) (A B : ATG.Site I)
  (i j : I) :
  ∑ k, ATG.Blend.send α f z q s t m A i k * ATG.Blend.recv β f z q m B j k =
    if (m, i, j) = z then s * ATG.Blend.pair α β (f (m, i, j)) A B + t * ATG.Blend.pair α β q A B
    else ATG.Blend.pair α β (f (m, i, j)) A B
~~~

### ATG.Blend.slot_value

[ATG/BlendRoute.lean 第 75 行](ATG/BlendRoute.lean#L75)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.slot_value {I M : Type} [DecidableEq I] [DecidableEq M] [Fintype I] (f : ATG.Blend.Slots M I → ATG.Lab I)
  (z : ATG.Blend.Slots M I) (q : ATG.Lab I) (s t : ℝ) (k : ATG.Blend.Slots M I) (x : ATG.Query I) :
  ATG.coords (ATG.terms (ATG.Blend.line f z q s t) k).eval x =
    if k = z then ATG.coords (ATG.Blend.rectangle (f z) q s t) x else if x = ATG.point (f k) then 1 else 0
~~~

### ATG.Blend.realize

[ATG/BlendRoute.lean 第 96 行](ATG/BlendRoute.lean#L96)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.realize {I M : Type} [DecidableEq I] [Fintype I] [Fintype M] {S : Finset (ATG.Lab I)}
  (hc : S.card = Fintype.card M * Fintype.card I ^ 2) {p q : ATG.Lab I} (hp : p ∈ S) {s t : ℝ} (hs : 0 ≤ s)
  (ht : 0 ≤ t) : ∃ r, (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = true) ∧ ATG.network r = ATG.Blend.mix S p q s t
~~~

## BlendLoss

### ATG.Blend.active_one

[ATG/BlendLoss.lean 第 9 行](ATG/BlendLoss.lean#L9)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.active_one {I : Type} [DecidableEq I] [Fintype I] {p : ATG.Lab I} {m : ATG.Mask I}
  (h : p ∈ ATG.liveSet m.weight) : ATG.coords (ATG.target m.weight) (ATG.point p) = 1
~~~

### ATG.Blend.unit_point

[ATG/BlendLoss.lean 第 15 行](ATG/BlendLoss.lean#L15)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.unit_point {I : Type} [DecidableEq I] [Fintype I] (S : Finset (ATG.Lab I)) (p : ATG.Lab I) :
  ATG.coords (ATG.Blend.unitTarget S) (ATG.point p) = if p ∈ S then 1 else 0
~~~

### ATG.Blend.mix_read

[ATG/BlendLoss.lean 第 20 行](ATG/BlendLoss.lean#L20)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.mix_read {I : Type} [DecidableEq I] [Fintype I] {S : Finset (ATG.Lab I)} {p q : ATG.Lab I} (hp : p ∈ S)
  (hq : q ∉ S) (s t : ℝ) : ATG.reading (ATG.Blend.mix S p q s t) p = s ^ 2
~~~

### ATG.Blend.mix_energy

[ATG/BlendLoss.lean 第 27 行](ATG/BlendLoss.lean#L27)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.mix_energy {I : Type} [DecidableEq I] [Fintype I] {S : Finset (ATG.Lab I)} {p q : ATG.Lab I} {m : ATG.Mask I}
  (hs : S ⊆ ATG.liveSet m.weight) (hp : p ∈ S) (hq : q ∉ S) (hqa : q ∈ ATG.liveSet m.weight) {s t : ℝ}
  (huv : s ^ 2 + t ^ 2 = 1) :
  ATG.energy (ATG.target m.weight - ATG.Blend.mix S p q s t) = ATG.energy (ATG.target m.weight - ATG.Blend.unitTarget S)
~~~

## Curve

### ATG.Blend.valid_point

[ATG/Curve.lean 第 17 行](ATG/Curve.lean#L17)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.valid_point {I : Type} [Fintype I] {p : ATG.Lab I} {m : ATG.Mask I} (hp : p ∈ ATG.liveSet m.weight) :
  m.valid (ATG.qa p) (ATG.qb p) (ATG.qc p) (ATG.qd p) = true
~~~

### ATG.Blend.masked_energy_le

[ATG/Curve.lean 第 25 行](ATG/Curve.lean#L25)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.masked_energy_le {I : Type} [DecidableEq I] [Fintype I] (m : ATG.Mask I) (Y : ATG.Tensor I ℝ) :
  m.errorEnergy Y ≤ ATG.energy (ATG.target m.weight - Y)
~~~

### ATG.Blend.nonwinner

[ATG/Curve.lean 第 32 行](ATG/Curve.lean#L32)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.nonwinner {I M : Type} [DecidableEq I] [Fintype I] [Fintype M] (m : ATG.Mask I) {Y : ATG.Tensor I ℝ}
  (p : ATG.Lab I) (h : 0 < ATG.reading Y p) (h' : ATG.reading Y p < 1) : Y ∉ m.winners M
~~~

### ATG.Blend.curve

[ATG/Curve.lean 第 39 行](ATG/Curve.lean#L39)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.curve {I : Type} [DecidableEq I] [Fintype I] (m : ATG.Mask I) (M : Type) [Fintype M]
  (hR : 0 < Fintype.card M * Fintype.card I ^ 2) (hN : Fintype.card M * Fintype.card I ^ 2 < ATG.countLabels m.weight) :
  ∃ p ∈ ATG.liveSet m.weight,
    ∀ (x : ℝ),
      0 < x →
        x < 1 →
          ∃ r,
            (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = true) ∧
              ATG.reading (m.apply (ATG.network r)) p = x ∧
                m.errorEnergy (ATG.network r) = ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2) ∧
                  ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2 < (m.mistakes r).card
~~~

## Thin

### ATG.Blend.exists_port

[ATG/Thin.lean 第 23 行](ATG/Thin.lean#L23)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.exists_port {I L : Type} [Fintype I] [Nonempty I] [Fintype L] (h : Fintype.card I + 1 ≤ Fintype.card L) :
  Nonempty (ATG.Blend.Port I L)
~~~

### ATG.Blend.tile_inj

[ATG/Thin.lean 第 34 行](ATG/Thin.lean#L34)　公理依赖为 propext

~~~lean
ATG.Blend.tile_inj {I M : Type} (b : I) {d : M → I} (hd : Function.Injective d) :
  Function.Injective (ATG.Blend.tile b d)
~~~

### ATG.Blend.slim_channel

[ATG/Thin.lean 第 52 行](ATG/Thin.lean#L52)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.slim_channel {I M L : Type} [DecidableEq I] [DecidableEq L] [DecidableEq M] [Fintype L]
  (e : ATG.Blend.Port I L) (F : I → ATG.Site I) (G : I → I → ATG.Site I) (Q U : ATG.Site I) (i₀ j₀ : I) (m m₀ : M)
  (s t : ℝ) (A B : ATG.Site I) (i j : I) :
  ∑ k, ATG.Blend.writer e F Q i₀ A i k * ATG.Blend.reader e G U i₀ j₀ m m₀ s t B j k =
    if m = m₀ ∧ i = i₀ ∧ j = j₀ then (s * if A = F i ∧ B = G i j then 1 else 0) + t * if A = Q ∧ B = U then 1 else 0
    else if A = F i ∧ B = G i j then 1 else 0
~~~

### ATG.Blend.writer_pos

[ATG/Thin.lean 第 73 行](ATG/Thin.lean#L73)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.writer_pos {I L : Type} [DecidableEq I] [DecidableEq L] (e : ATG.Blend.Port I L) (F : I → ATG.Site I)
  (Q : ATG.Site I) (i₀ : I) (A : ATG.Site I) (i : I) (k : L) : 0 ≤ ATG.Blend.writer e F Q i₀ A i k
~~~

### ATG.Blend.reader_pos

[ATG/Thin.lean 第 78 行](ATG/Thin.lean#L78)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.reader_pos {I M L : Type} [DecidableEq I] [DecidableEq L] [DecidableEq M] (e : ATG.Blend.Port I L)
  (G : I → I → ATG.Site I) (Q : ATG.Site I) (i₀ j₀ : I) (m m₀ : M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (B : ATG.Site I)
  (j : I) (k : L) : 0 ≤ ATG.Blend.reader e G Q i₀ j₀ m m₀ s t B j k
~~~

### ATG.Blend.thin_nonneg

[ATG/Thin.lean 第 84 行](ATG/Thin.lean#L84)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.thin_nonneg {I M L : Type} [DecidableEq I] [DecidableEq L] [DecidableEq M] (e : ATG.Blend.Port I L) (b : I)
  (d : M → I) (z : ATG.Blend.Slots M I) (q : ATG.Lab I) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (m : M) :
  (ATG.Blend.thin e b d z q s t m).Nonneg
~~~

### ATG.Blend.thin_slot

[ATG/Thin.lean 第 92 行](ATG/Thin.lean#L92)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.thin_slot {I M L : Type} [DecidableEq I] [DecidableEq L] [DecidableEq M] [Fintype L] (e : ATG.Blend.Port I L)
  (b : I) (d : M → I) (z : ATG.Blend.Slots M I) (q : ATG.Lab I) (s t : ℝ) (u : ATG.Blend.Slots M I) (x : ATG.Query I) :
  ATG.coords (ATG.terms (ATG.Blend.thin e b d z q s t) u).eval x =
    if u = z then ATG.coords (ATG.Blend.rectangle (ATG.Blend.tile b d z) q s t) x
    else if x = ATG.point (ATG.Blend.tile b d u) then 1 else 0
~~~

### ATG.Blend.panel_card

[ATG/Thin.lean 第 120 行](ATG/Thin.lean#L120)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.panel_card {I M : Type} [DecidableEq I] [Fintype I] [Fintype M] (b : I) {d : M → I}
  (hd : Function.Injective d) : (ATG.Blend.panel b d).card = Fintype.card M * Fintype.card I ^ 2
~~~

### ATG.Blend.thin_eval

[ATG/Thin.lean 第 125 行](ATG/Thin.lean#L125)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.thin_eval {I M L : Type} [DecidableEq I] [DecidableEq L] [DecidableEq M] [Fintype L] [Fintype I] [Fintype M]
  (e : ATG.Blend.Port I L) (b : I) {d : M → I} (hd : Function.Injective d) (z : ATG.Blend.Slots M I) (q : ATG.Lab I)
  (s t : ℝ) :
  ATG.network (ATG.Blend.thin e b d z q s t) = ATG.Blend.mix (ATG.Blend.panel b d) (ATG.Blend.tile b d z) q s t
~~~

## BlendErrors

### ATG.Blend.valid_cross

[ATG/BlendErrors.lean 第 16 行](ATG/BlendErrors.lean#L16)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.valid_cross {I : Type} [Fintype I] {p q : ATG.Lab I} {m : ATG.Mask I} (hp : p ∈ ATG.liveSet m.weight)
  (hq : q ∈ ATG.liveSet m.weight) : m.valid (ATG.qa p) (ATG.qb p) (ATG.qc q) (ATG.qd q) = true
~~~

### ATG.Blend.mix_fixed

[ATG/BlendErrors.lean 第 24 行](ATG/BlendErrors.lean#L24)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.mix_fixed {I : Type} [DecidableEq I] [Fintype I] {S : Finset (ATG.Lab I)} {p q : ATG.Lab I} {m : ATG.Mask I}
  (hs : S ⊆ ATG.liveSet m.weight) (hp : p ∈ S) (hqa : q ∈ ATG.liveSet m.weight) (s t : ℝ) :
  m.apply (ATG.Blend.mix S p q s t) = ATG.Blend.mix S p q s t
~~~

### ATG.Blend.mix_errors

[ATG/BlendErrors.lean 第 50 行](ATG/BlendErrors.lean#L50)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.mix_errors {I : Type} [DecidableEq I] [Fintype I] {S : Finset (ATG.Lab I)} {p q : ATG.Lab I} {m : ATG.Mask I}
  (hs : S ⊆ ATG.liveSet m.weight) (hp : p ∈ S) (hq : q ∉ S) (hqa : q ∈ ATG.liveSet m.weight) {s t : ℝ} (hs₁ : 1 ≠ s ^ 2)
  (ht₁ : 1 ≠ t ^ 2) (hst : 0 ≠ s * t) :
  (ATG.errors (ATG.target m.weight) (ATG.Blend.mix S p q s t)).card =
    (ATG.errors (ATG.target m.weight) (ATG.Blend.unitTarget S)).card + 3
~~~

## Plain

### ATG.Blend.plain_nonneg

[ATG/Plain.lean 第 20 行](ATG/Plain.lean#L20)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.plain_nonneg {I M L : Type} [DecidableEq I] [DecidableEq L] (o : M → Bool) (e : I ↪ L) (g : L → I) (b : I)
  (d : M → I) (m : M) : (ATG.Blend.plain o e g b d m).Nonneg
~~~

### ATG.Blend.plain_slot

[ATG/Plain.lean 第 27 行](ATG/Plain.lean#L27)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.plain_slot {I M L : Type} [DecidableEq I] [DecidableEq L] [Fintype L] (o : M → Bool) (e : I ↪ L) {g : L → I}
  (hg : Function.LeftInverse g ⇑e) (b : I) (d : M → I) (u : ATG.Blend.Slots M I) (x : ATG.Query I) :
  ATG.coords (ATG.terms (ATG.Blend.plain o e g b d) u).eval x = if x = ATG.point (ATG.Blend.tile b d u) then 1 else 0
~~~

### ATG.Blend.plain_eval

[ATG/Plain.lean 第 40 行](ATG/Plain.lean#L40)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.plain_eval {I M L : Type} [DecidableEq I] [DecidableEq L] [Fintype L] [Fintype I] [Fintype M] (o : M → Bool)
  (e : I ↪ L) {g : L → I} (hg : Function.LeftInverse g ⇑e) (b : I) {d : M → I} (hd : Function.Injective d) :
  ATG.network (ATG.Blend.plain o e g b d) = ATG.Blend.unitTarget (ATG.Blend.panel b d)
~~~

### ATG.Blend.panel_attain

[ATG/Plain.lean 第 53 行](ATG/Plain.lean#L53)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.panel_attain {I M L : Type} [DecidableEq I] [Fintype L] [Fintype I] [Fintype M] (o : M → Bool)
  (m : ATG.Mask I) (hL : Fintype.card I ≤ Fintype.card L) (b : I) {d : M → I} (hd : Function.Injective d)
  (hs : ATG.Blend.panel b d ⊆ ATG.liveSet m.weight) :
  ∃ r,
    (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = o i) ∧
      (m.mistakes r).card = ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2 ∧
        m.errorEnergy (ATG.network r) = ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2)
~~~

## Oriented

### ATG.Blend.directed_nonneg

[ATG/Oriented.lean 第 20 行](ATG/Oriented.lean#L20)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.directed_nonneg {I L M : Type} [DecidableEq I] [DecidableEq L] [DecidableEq M] (o : M → Bool)
  (e : ATG.Blend.Port I L) (b : I) (d : M → I) (z : ATG.Blend.Slots M I) (ho : o z.1 = true) (q : ATG.Lab I) {s t : ℝ}
  (hs : 0 ≤ s) (ht : 0 ≤ t) (m : M) :
  (ATG.Blend.directed o e b d z q s t m).Nonneg ∧ (ATG.Blend.directed o e b d z q s t m).horizontal = o m
~~~

### ATG.Blend.directed_eval

[ATG/Oriented.lean 第 34 行](ATG/Oriented.lean#L34)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.directed_eval {I L M : Type} [DecidableEq I] [DecidableEq L] [DecidableEq M] [Fintype I] [Fintype L]
  [Fintype M] (o : M → Bool) (e : ATG.Blend.Port I L) (b : I) {d : M → I} (hd : Function.Injective d)
  (z : ATG.Blend.Slots M I) (q : ATG.Lab I) (s t : ℝ) :
  ATG.network (ATG.Blend.directed o e b d z q s t) = ATG.Blend.mix (ATG.Blend.panel b d) (ATG.Blend.tile b d z) q s t
~~~

## PanelCurve

### ATG.Blend.panel_curve_in

[ATG/PanelCurve.lean 第 13 行](ATG/PanelCurve.lean#L13)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.panel_curve_in {I M : Type} [DecidableEq I] [Fintype I] [Fintype M] (o : M → Bool) (m : ATG.Mask I) (L : Type)
  [Fintype L] (hL : Fintype.card I + 1 ≤ Fintype.card L) (b : I) {d : M → I} (hd : Function.Injective d)
  (z : ATG.Blend.Slots M I) (ho : o z.1 = true) (hs : ATG.Blend.panel b d ⊆ ATG.liveSet m.weight) (q : ATG.Lab I)
  (hqa : q ∈ ATG.liveSet m.weight) (hq : q ∉ ATG.Blend.panel b d) (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
  ∃ r,
    (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = o i) ∧
      ATG.reading (m.apply (ATG.network r)) (ATG.Blend.tile b d z) = x ∧
        m.errorEnergy (ATG.network r) = ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2) ∧
          (m.mistakes r).card = ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2 + 3
~~~

### ATG.Blend.panel_curve

[ATG/PanelCurve.lean 第 47 行](ATG/PanelCurve.lean#L47)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Blend.panel_curve {I M : Type} [DecidableEq I] [Fintype I] [Fintype M] (m : ATG.Mask I) (L : Type) [Fintype L]
  (hL : Fintype.card I + 1 ≤ Fintype.card L) (b : I) {d : M → I} (hd : Function.Injective d) (z : ATG.Blend.Slots M I)
  (hs : ATG.Blend.panel b d ⊆ ATG.liveSet m.weight) (q : ATG.Lab I) (hqa : q ∈ ATG.liveSet m.weight)
  (hq : q ∉ ATG.Blend.panel b d) (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
  ∃ r,
    (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = true) ∧
      ATG.reading (m.apply (ATG.network r)) (ATG.Blend.tile b d z) = x ∧
        m.errorEnergy (ATG.network r) = ↑(ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2) ∧
          (m.mistakes r).card = ATG.countLabels m.weight - Fintype.card M * Fintype.card I ^ 2 + 3
~~~

## Examples

### ATG.ring34

[ATG/Examples.lean 第 11 行](ATG/Examples.lean#L11)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.ring34 {K M L : Type} [Field K] [Fintype M] [Fintype L] (r : M → ATG.RingData (ZMod 34) L K)
  (h : (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.network r) : 35 ≤ Fintype.card M
~~~

### ATG.binary34

[ATG/Examples.lean 第 20 行](ATG/Examples.lean#L20)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.binary34 {L : Type} [Fintype L] (r : Fin 34 → ATG.RingData (ZMod 34) L (ZMod 2)) :
  (ATG.target fun x x_1 x_2 x_3 => 1) ≠ ATG.network r
~~~

### ATG.errors34

[ATG/Examples.lean 第 28 行](ATG/Examples.lean#L28)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.errors34 {K L : Type} [Field K] [DecidableEq K] [Fintype L] (m : ATG.Mask (ZMod 34))
  (r : Fin 2 → ATG.RingData (ZMod 34) L K) (obs : ATG.countLabels m.weight = 1333922) : 1255314 ≤ (m.mistakes r).card
~~~

### ATG.noTwoAtFour

[ATG/Examples.lean 第 37 行](ATG/Examples.lean#L37)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.noTwoAtFour {K L : Type} [Field K] [Fintype L] (r : Fin 2 → ATG.RingData (ZMod 4) L K) :
  (ATG.target fun x x_1 x_2 x_3 => 1) ≠ ATG.network r
~~~

### ATG.nonnegative34

[ATG/Examples.lean 第 46 行](ATG/Examples.lean#L46)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.nonnegative34 (K M : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype M] :
  (∃ r, (∀ (i : M), (r i).Nonneg) ∧ (ATG.target fun x x_1 x_2 x_3 => 1) = ATG.network r) ↔ 1156 ≤ Fintype.card M
~~~

### ATG.masked_nonnegative34

[ATG/Examples.lean 第 53 行](ATG/Examples.lean#L53)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.masked_nonnegative34 {K M : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype M]
  (m : ATG.Mask (ZMod 34)) (obs : ATG.countLabels m.weight = 1333922) :
  (∃ r, (∀ (i : M), (r i).Nonneg) ∧ ATG.target m.weight = ATG.network r) ↔ 1154 ≤ Fintype.card M
~~~

## SurveyCount

### ATG.Survey.mem_cylinder

[ATG/SurveyCount.lean 第 44 行](ATG/SurveyCount.lean#L44)　公理依赖为 propext, Quot.sound

~~~lean
ATG.Survey.mem_cylinder {n : ℕ} (e : ATG.Survey.View n) (l : ATG.Survey.Failures n) (p : ATG.Lab (Fin n)) :
  p ∈ ATG.Survey.cylinder e l ↔ (e p).1 ∈ l
~~~

### ATG.Survey.mem_prepend

[ATG/SurveyCount.lean 第 57 行](ATG/SurveyCount.lean#L57)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.mem_prepend {n : ℕ} (e : ATG.Survey.View n) (l : ATG.Survey.Failures n) (xs : List (ATG.Lab (Fin n)))
  (p : ATG.Lab (Fin n)) : p ∈ ATG.Survey.prepend e l xs ↔ (e p).1 ∈ l ∨ p ∈ xs
~~~

### ATG.Survey.unique_prepend

[ATG/SurveyCount.lean 第 62 行](ATG/SurveyCount.lean#L62)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.unique_prepend {n : ℕ} (e : ATG.Survey.View n) {l : ATG.Survey.Failures n} {xs : List (ATG.Lab (Fin n))}
  (hl : List.Nodup l) (hx : xs.Nodup) : (ATG.Survey.prepend e l xs).Nodup
~~~

### ATG.Survey.count_from_lists

[ATG/SurveyCount.lean 第 82 行](ATG/SurveyCount.lean#L82)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.count_from_lists {n : ℕ} (K : Type) [Field K] [DecidableEq K] {a b c d : ATG.Survey.Failures n}
  (ha : List.Nodup a) (hb : List.Nodup b) (hc : List.Nodup c) (hd : List.Nodup d) :
  ATG.countLabels (ATG.Survey.fromLists a b c d).weight = n ^ 4 - (ATG.Survey.excluded a b c d).length
~~~

## Area

### ATG.Survey.small_iff

[ATG/Area.lean 第 26 行](ATG/Area.lean#L26)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.small_iff (p q r : ATG.Survey.Obs) :
  ATG.Survey.small p q r = true ↔ |ATG.Survey.twiceScaled p q r| < 2 * 5 * (10 ^ 8) ^ 2
~~~

### ATG.Survey.translate_det

[ATG/Area.lean 第 39 行](ATG/Area.lean#L39)　公理依赖为 propext, Quot.sound

~~~lean
ATG.Survey.translate_det (x y a b c d u v : ℤ) :
  (a + u - (x + u)) * (d + v - (y + v)) - (b + v - (y + v)) * (c + u - (x + u)) = (a - x) * (d - y) - (b - y) * (c - x)
~~~

### ATG.Survey.failed_iff

[ATG/Area.lean 第 49 行](ATG/Area.lean#L49)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.failed_iff (xs ys zs : ATG.Survey.Table) (x : ATG.Site (Fin 34)) :
  x ∈ ATG.Survey.failed xs ys zs ↔
    ∃ p ∈ xs, ∃ q ∈ ys, ∃ r ∈ zs, |ATG.Survey.twiceScaled p q r| < 2 * 5 * (10 ^ 8) ^ 2 ∧ (p.1, q.1, r.1) = x
~~~

## Coordinates

### ATG.Survey.labelsA0

[ATG/Coordinates.lean 第 42 行](ATG/Coordinates.lean#L42)　公理依赖为 propext

~~~lean
ATG.Survey.labelsA0 : List.map Prod.fst ATG.Survey.obsA0 = List.finRange 34
~~~

### ATG.Survey.labelsA1

[ATG/Coordinates.lean 第 80 行](ATG/Coordinates.lean#L80)　公理依赖为 propext

~~~lean
ATG.Survey.labelsA1 : List.map Prod.fst ATG.Survey.obsA1 = List.finRange 34
~~~

### ATG.Survey.labelsA2

[ATG/Coordinates.lean 第 118 行](ATG/Coordinates.lean#L118)　公理依赖为 propext

~~~lean
ATG.Survey.labelsA2 : List.map Prod.fst ATG.Survey.obsA2 = List.finRange 34
~~~

### ATG.Survey.nodupA

[ATG/Coordinates.lean 第 136 行](ATG/Coordinates.lean#L136)　公理依赖为 propext

~~~lean
ATG.Survey.nodupA : List.Nodup ATG.Survey.missA
~~~

### ATG.Survey.labelsB0

[ATG/Coordinates.lean 第 174 行](ATG/Coordinates.lean#L174)　公理依赖为 propext

~~~lean
ATG.Survey.labelsB0 : List.map Prod.fst ATG.Survey.obsB0 = List.finRange 34
~~~

### ATG.Survey.labelsB1

[ATG/Coordinates.lean 第 212 行](ATG/Coordinates.lean#L212)　公理依赖为 propext

~~~lean
ATG.Survey.labelsB1 : List.map Prod.fst ATG.Survey.obsB1 = List.finRange 34
~~~

### ATG.Survey.labelsB2

[ATG/Coordinates.lean 第 250 行](ATG/Coordinates.lean#L250)　公理依赖为 propext

~~~lean
ATG.Survey.labelsB2 : List.map Prod.fst ATG.Survey.obsB2 = List.finRange 34
~~~

### ATG.Survey.nodupB

[ATG/Coordinates.lean 第 263 行](ATG/Coordinates.lean#L263)　公理依赖为 propext

~~~lean
ATG.Survey.nodupB : List.Nodup ATG.Survey.missB
~~~

### ATG.Survey.labelsC0

[ATG/Coordinates.lean 第 301 行](ATG/Coordinates.lean#L301)　公理依赖为 propext

~~~lean
ATG.Survey.labelsC0 : List.map Prod.fst ATG.Survey.obsC0 = List.finRange 34
~~~

### ATG.Survey.labelsC1

[ATG/Coordinates.lean 第 339 行](ATG/Coordinates.lean#L339)　公理依赖为 propext

~~~lean
ATG.Survey.labelsC1 : List.map Prod.fst ATG.Survey.obsC1 = List.finRange 34
~~~

### ATG.Survey.labelsC2

[ATG/Coordinates.lean 第 377 行](ATG/Coordinates.lean#L377)　公理依赖为 propext

~~~lean
ATG.Survey.labelsC2 : List.map Prod.fst ATG.Survey.obsC2 = List.finRange 34
~~~

### ATG.Survey.nodupC

[ATG/Coordinates.lean 第 410 行](ATG/Coordinates.lean#L410)　公理依赖为 propext

~~~lean
ATG.Survey.nodupC : List.Nodup ATG.Survey.missC
~~~

### ATG.Survey.labelsD0

[ATG/Coordinates.lean 第 448 行](ATG/Coordinates.lean#L448)　公理依赖为 propext

~~~lean
ATG.Survey.labelsD0 : List.map Prod.fst ATG.Survey.obsD0 = List.finRange 34
~~~

### ATG.Survey.labelsD1

[ATG/Coordinates.lean 第 486 行](ATG/Coordinates.lean#L486)　公理依赖为 propext

~~~lean
ATG.Survey.labelsD1 : List.map Prod.fst ATG.Survey.obsD1 = List.finRange 34
~~~

### ATG.Survey.labelsD2

[ATG/Coordinates.lean 第 524 行](ATG/Coordinates.lean#L524)　公理依赖为 propext

~~~lean
ATG.Survey.labelsD2 : List.map Prod.fst ATG.Survey.obsD2 = List.finRange 34
~~~

### ATG.Survey.nodupD

[ATG/Coordinates.lean 第 544 行](ATG/Coordinates.lean#L544)　公理依赖为 propext

~~~lean
ATG.Survey.nodupD : List.Nodup ATG.Survey.missD
~~~

## Cameras

### ATG.Survey.checkA

[ATG/Cameras.lean 第 14 行](ATG/Cameras.lean#L14)　公理依赖为 propext

~~~lean
ATG.Survey.checkA : ATG.Survey.failed ATG.Survey.obsA0 ATG.Survey.obsA1 ATG.Survey.obsA2 = ATG.Survey.missA
~~~

### ATG.Survey.checkB

[ATG/Cameras.lean 第 16 行](ATG/Cameras.lean#L16)　公理依赖为 propext

~~~lean
ATG.Survey.checkB : ATG.Survey.failed ATG.Survey.obsB0 ATG.Survey.obsB1 ATG.Survey.obsB2 = ATG.Survey.missB
~~~

### ATG.Survey.checkC

[ATG/Cameras.lean 第 18 行](ATG/Cameras.lean#L18)　公理依赖为 propext

~~~lean
ATG.Survey.checkC : ATG.Survey.failed ATG.Survey.obsC0 ATG.Survey.obsC1 ATG.Survey.obsC2 = ATG.Survey.missC
~~~

### ATG.Survey.checkD

[ATG/Cameras.lean 第 20 行](ATG/Cameras.lean#L20)　公理依赖为 propext

~~~lean
ATG.Survey.checkD : ATG.Survey.failed ATG.Survey.obsD0 ATG.Survey.obsD1 ATG.Survey.obsD2 = ATG.Survey.missD
~~~

## Tally

### ATG.Survey.excluded_count

[ATG/Tally.lean 第 7 行](ATG/Tally.lean#L7)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.excluded_count :
  (ATG.Survey.excluded ATG.Survey.missA ATG.Survey.missB ATG.Survey.missC ATG.Survey.missD).length = 2414
~~~

### ATG.Survey.list_count

[ATG/Tally.lean 第 10 行](ATG/Tally.lean#L10)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.list_count (K : Type) [Field K] [DecidableEq K] :
  ATG.countLabels (ATG.Survey.fromLists ATG.Survey.missA ATG.Survey.missB ATG.Survey.missC ATG.Survey.missD).weight =
    1333922
~~~

## SurveyWinners

### ATG.Survey.two_kept

[ATG/SurveyWinners.lean 第 6 行](ATG/SurveyWinners.lean#L6)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.two_kept : ATG.Survey.mask.kept (Fin 2) = 2312
~~~

### ATG.Survey.two_winner_count

[ATG/SurveyWinners.lean 第 11 行](ATG/SurveyWinners.lean#L11)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.two_winner_count : (ATG.Survey.mask.winners (Fin 2)).ncard = Nat.choose 1333922 2312
~~~

### ATG.Survey.two_winner_iff

[ATG/SurveyWinners.lean 第 15 行](ATG/SurveyWinners.lean#L15)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.two_winner_iff (Y : ATG.Tensor (ZMod 34) ℝ) :
  Y ∈ ATG.Survey.mask.winners (Fin 2) ↔
    ∃ S ⊆ ATG.liveSet ATG.Survey.mask.weight, S.card = 2312 ∧ Y = ATG.target (ATG.trim ATG.Survey.mask.weight S)
~~~

### ATG.Survey.two_winner_loss

[ATG/SurveyWinners.lean 第 20 行](ATG/SurveyWinners.lean#L20)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.two_winner_loss {Y : ATG.Tensor (ZMod 34) ℝ} (h : Y ∈ ATG.Survey.mask.winners (Fin 2)) :
  ATG.energy (ATG.target ATG.Survey.mask.weight - Y) = 1331610
~~~

## SurveyTiles

### ATG.Survey.tiles_clear

[ATG/SurveyTiles.lean 第 12 行](ATG/SurveyTiles.lean#L12)　公理依赖为 propext, Quot.sound

~~~lean
ATG.Survey.tiles_clear :
  (∀ x ∈ ATG.Survey.missA, x.1 ≠ 0 ∨ 3 ≤ ↑x.2.2) ∧
    (∀ x ∈ ATG.Survey.missB, 3 ≤ ↑x.2.2) ∧
      (∀ x ∈ ATG.Survey.missC, x.2.1 ≠ 0 ∨ 3 ≤ ↑x.2.2) ∧ ∀ x ∈ ATG.Survey.missD, x.2.2 ≠ 0
~~~

### ATG.Survey.tile_live

[ATG/SurveyTiles.lean 第 23 行](ATG/SurveyTiles.lean#L23)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.tile_live (a c j : Fin 34) (hj : ↑j < 3) : ATG.labelWeight ATG.Survey.mask.weight (a, 0, c, j) = 1
~~~

### ATG.Survey.tag_inj

[ATG/SurveyTiles.lean 第 37 行](ATG/SurveyTiles.lean#L37)　公理依赖为 propext, Quot.sound

~~~lean
ATG.Survey.tag_inj : Function.Injective ATG.Survey.tag
~~~

## SurveyCurve

### ATG.Survey.retained

[ATG/SurveyCurve.lean 第 10 行](ATG/SurveyCurve.lean#L10)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.retained : ATG.countLabels ATG.Survey.areaMask.weight = 1333922
~~~

### ATG.Survey.panel_live

[ATG/SurveyCurve.lean 第 12 行](ATG/SurveyCurve.lean#L12)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.panel_live : ATG.Blend.panel 0 ATG.Survey.tag ⊆ ATG.liveSet ATG.Survey.areaMask.weight
~~~

### ATG.Survey.extra_live

[ATG/SurveyCurve.lean 第 22 行](ATG/SurveyCurve.lean#L22)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.extra_live : ATG.Survey.alternate ∈ ATG.liveSet ATG.Survey.areaMask.weight
~~~

### ATG.Survey.extra_out

[ATG/SurveyCurve.lean 第 26 行](ATG/SurveyCurve.lean#L26)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.extra_out : ATG.Survey.alternate ∉ ATG.Blend.panel 0 ATG.Survey.tag
~~~

### ATG.Survey.two_curve

[ATG/SurveyCurve.lean 第 35 行](ATG/SurveyCurve.lean#L35)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.two_curve (L : Type) [Fintype L] (hL : 35 ≤ Fintype.card L) (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
  ∃ r,
    (∀ (i : Fin 2), (r i).Nonneg ∧ (r i).horizontal = true) ∧
      ATG.reading (ATG.Survey.areaMask.apply (ATG.network r)) (0, 0, 0, 0) = x ∧
        ATG.Survey.areaMask.errorEnergy (ATG.network r) = 1331610 ∧ (ATG.Survey.areaMask.mistakes r).card = 1331613
~~~

### ATG.Survey.standard_curve

[ATG/SurveyCurve.lean 第 46 行](ATG/SurveyCurve.lean#L46)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Survey.standard_curve (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
  ∃ r,
    (∀ (i : Fin 2), (r i).Nonneg ∧ (r i).horizontal = true) ∧
      ATG.reading (ATG.Survey.mask.apply (ATG.network r)) (0, 0, 0, 0) = x ∧
        ATG.Survey.mask.errorEnergy (ATG.network r) = 1331610 ∧ (ATG.Survey.mask.mistakes r).card = 1331613
~~~

## Patch

### ATG.Patch.vertical_cell

[ATG/Patch.lean 第 24 行](ATG/Patch.lean#L24)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.vertical_cell {I : Type} [DecidableEq I] (p q : ATG.Lab I) (x : ATG.Query I) :
  ATG.Blend.pair ATG.qa ATG.qd p x.1 x.2.2.2 * ATG.Blend.pair ATG.qc ATG.qb q x.2.2.1 x.2.1 =
    if x = ATG.cross false p q then 1 else 0
~~~

### ATG.Patch.expand

[ATG/Patch.lean 第 31 行](ATG/Patch.lean#L31)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.expand {I : Type} [DecidableEq I] [Fintype I] (o : Bool) (f : ATG.Lab I → ℝ) (x : ATG.Query I) :
  ATG.coords (ATG.Patch.atom o f).eval x = ∑ p, ∑ q, if x = ATG.cross o p q then f p * f q else 0
~~~

### ATG.Patch.entry

[ATG/Patch.lean 第 41 行](ATG/Patch.lean#L41)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.entry {I : Type} [DecidableEq I] [Fintype I] (o : Bool) (f : ATG.Lab I → ℝ) (p q : ATG.Lab I) :
  ATG.coords (ATG.Patch.atom o f).eval (ATG.cross o p q) = f p * f q
~~~

### ATG.Patch.diag

[ATG/Patch.lean 第 48 行](ATG/Patch.lean#L48)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.diag {I : Type} [DecidableEq I] [Fintype I] (o : Bool) (f : ATG.Lab I → ℝ) (p : ATG.Lab I) :
  ATG.reading (ATG.Patch.atom o f).eval p = f p ^ 2
~~~

### ATG.Patch.locate

[ATG/Patch.lean 第 51 行](ATG/Patch.lean#L51)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.locate {I : Type} [DecidableEq I] [Fintype I] (o : Bool) (f : ATG.Lab I → ℝ) {x : ATG.Query I}
  (hx : ATG.coords (ATG.Patch.atom o f).eval x ≠ 0) : ∃ p q, x = ATG.cross o p q ∧ f p ≠ 0 ∧ f q ≠ 0
~~~

### ATG.Patch.atom_grid

[ATG/Patch.lean 第 61 行](ATG/Patch.lean#L61)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.atom_grid {I : Type} [DecidableEq I] [Fintype I] (o : Bool) (f : ATG.Lab I → ℝ) :
  ATG.Grid (fun x => 1) (ATG.Patch.atom o f)
~~~

### ATG.Patch.Profile.positive

[ATG/Patch.lean 第 82 行](ATG/Patch.lean#L82)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.Profile.positive {I J : Type} [DecidableEq I] [Fintype I] {m : ATG.Mask I} {f : J → ATG.Lab I → ℝ}
  (h : ATG.Patch.Profile m f) (o : J → Bool) : ATG.TermsNonneg fun i => ATG.Patch.atom (o i) (f i)
~~~

### ATG.Patch.Profile.tight

[ATG/Patch.lean 第 92 行](ATG/Patch.lean#L92)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.Profile.tight {I J : Type} [DecidableEq I] [Fintype I] {m : ATG.Mask I} {f : J → ATG.Lab I → ℝ} [Fintype J]
  (h : ATG.Patch.Profile m f) (o : J → Bool) : ATG.Tight m.weight 1 fun i => ATG.Patch.atom (o i) (f i)
~~~

### ATG.Patch.Profile.fixed

[ATG/Patch.lean 第 120 行](ATG/Patch.lean#L120)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.Profile.fixed {I J : Type} [DecidableEq I] [Fintype I] {m : ATG.Mask I} {f : J → ATG.Lab I → ℝ} [Fintype J]
  (h : ATG.Patch.Profile m f) (o : J → Bool) :
  m.apply (ATG.output fun i => ATG.Patch.atom (o i) (f i)) = ATG.output fun i => ATG.Patch.atom (o i) (f i)
~~~

## PatchRoute

### ATG.Patch.patch_channel

[ATG/PatchRoute.lean 第 22 行](ATG/PatchRoute.lean#L22)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.patch_channel {I : Type} [DecidableEq I] [Fintype I] (f : I → I → ATG.Lab I → ℝ)
  (h : ∀ (i j k l : I) (p : ATG.Lab I), f i j p ≠ 0 → f k l p ≠ 0 → i = k) (α β : ATG.Lab I → ATG.Site I)
  (A B : ATG.Site I) (i j : I) (p : ATG.Lab I) :
  ATG.Patch.write f α A i p * ATG.Patch.read f β B p j = f i j p * ATG.Blend.pair α β p A B
~~~

### ATG.Patch.Profile.route_nonneg

[ATG/PatchRoute.lean 第 49 行](ATG/PatchRoute.lean#L49)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.Profile.route_nonneg {I M : Type} [DecidableEq I] [Fintype I] {m : ATG.Mask I}
  {f : ATG.Blend.Slots M I → ATG.Lab I → ℝ} (h : ATG.Patch.Profile m f) (o : M → Bool) (l : M) :
  (ATG.Patch.ringOf o f l).Nonneg ∧ (ATG.Patch.ringOf o f l).horizontal = o l
~~~

### ATG.Patch.Profile.slots

[ATG/PatchRoute.lean 第 65 行](ATG/PatchRoute.lean#L65)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.Profile.slots {I M : Type} [DecidableEq I] [Fintype I] {m : ATG.Mask I}
  {f : ATG.Blend.Slots M I → ATG.Lab I → ℝ} (h : ATG.Patch.Profile m f) (o : M → Bool) :
  ATG.terms (ATG.Patch.ringOf o f) = fun j => ATG.Patch.atom (o j.1) (f j)
~~~

### ATG.Patch.Profile.realize

[ATG/PatchRoute.lean 第 87 行](ATG/PatchRoute.lean#L87)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.Profile.realize {I M : Type} [DecidableEq I] [Fintype I] {m : ATG.Mask I}
  {f : ATG.Blend.Slots M I → ATG.Lab I → ℝ} [Fintype M] (h : ATG.Patch.Profile m f) (o : M → Bool) :
  ATG.network (ATG.Patch.ringOf o f) = ATG.output fun i => ATG.Patch.atom (o i.1) (f i)
~~~

## Allocate

### ATG.Patch.allocate

[ATG/Allocate.lean 第 16 行](ATG/Allocate.lean#L16)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.allocate {I J : Type} [Fintype I] [Fintype J] (m : ATG.Mask I) (n : J → ℕ)
  (hb : ∑ i, n i ≤ ATG.countLabels m.weight) :
  ∃ S, (∀ (i : J), (S i).card = n i) ∧ (∀ (i : J), S i ⊆ ATG.liveSet m.weight) ∧ ∀ (i j : J), ∀ p ∈ S i, p ∈ S j → i = j
~~~

### ATG.Patch.uniform

[ATG/Allocate.lean 第 46 行](ATG/Allocate.lean#L46)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Patch.uniform {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (m : ATG.Mask I) (o : J → Bool) (n : J → ℕ)
  (hn : ∀ (i : J), 0 < n i) (hb : ∑ i, n i ≤ ATG.countLabels m.weight) :
  ∃ f, ATG.Patch.Profile m f ∧ ∀ (i : J), (ATG.blockLabels (ATG.Patch.atom (o i) (f i))).card = n i
~~~

## Balance

### ATG.penalty_step

[ATG/Balance.lean 第 16 行](ATG/Balance.lean#L16)　公理依赖为 propext

~~~lean
ATG.penalty_step (a : ℕ) : ATG.penalty (a + 1) = ATG.penalty a + ATG.slope a
~~~

### ATG.penalty_tangent

[ATG/Balance.lean 第 23 行](ATG/Balance.lean#L23)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.penalty_tangent (a t : ℕ) : ATG.penalty a + t * ATG.slope a ≤ ATG.penalty t + a * ATG.slope a
~~~

### ATG.penalty_sum_upper

[ATG/Balance.lean 第 37 行](ATG/Balance.lean#L37)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.penalty_sum_upper {J : Type} (s : Finset J) (t : J → ℕ) : ∑ i ∈ s, ATG.penalty (t i) ≤ ATG.penalty (∑ i ∈ s, t i)
~~~

### ATG.penalty_mono

[ATG/Balance.lean 第 46 行](ATG/Balance.lean#L46)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.penalty_mono : Monotone ATG.penalty
~~~

### ATG.penalty_sum_lower

[ATG/Balance.lean 第 53 行](ATG/Balance.lean#L53)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.penalty_sum_lower {J : Type} [Fintype J] (t : J → ℕ) :
  ATG.balanced (Fintype.card J) (∑ i, t i) ≤ ∑ i, ATG.penalty (t i)
~~~

### ATG.balanced_exists

[ATG/Balance.lean 第 67 行](ATG/Balance.lean#L67)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.balanced_exists (J : Type) [Fintype J] [Nonempty J] (e : ℕ) :
  ∃ t, ∑ i, t i = e ∧ ∑ i, ATG.penalty (t i) = ATG.balanced (Fintype.card J) e
~~~

### ATG.concentrated_exists

[ATG/Balance.lean 第 90 行](ATG/Balance.lean#L90)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.concentrated_exists (J : Type) [Fintype J] [Nonempty J] (e : ℕ) :
  ∃ t, ∑ i, t i = e ∧ ∑ i, ATG.penalty (t i) = ATG.penalty e
~~~

## Prescribed

### ATG.vertical_nonneg

[ATG/Prescribed.lean 第 30 行](ATG/Prescribed.lean#L30)　公理依赖为 propext, Quot.sound

~~~lean
ATG.vertical_nonneg {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (w : I → I → I → I → K) (slot : I × I → Option (ATG.Lab I)) (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p) :
  (ATG.vertical w slot).Nonneg
~~~

### ATG.vertical_slot

[ATG/Prescribed.lean 第 44 行](ATG/Prescribed.lean#L44)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.vertical_slot {I K : Type} [DecidableEq I] [Field K] [Fintype I] (w : I → I → I → I → K)
  (slot : I × I → Option (ATG.Lab I)) (i j : I) : ((ATG.vertical w slot).term (i, j)).eval = ATG.atom w (slot (i, j))
~~~

### ATG.vertical_eq

[ATG/Prescribed.lean 第 62 行](ATG/Prescribed.lean#L62)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.vertical_eq {I K : Type} [DecidableEq I] [Field K] [Fintype I] (w : I → I → I → I → K)
  (slot : I × I → Option (ATG.Lab I)) : (ATG.vertical w slot).eval = (ATG.route w slot).eval
~~~

### ATG.prescribed_iff

[ATG/Prescribed.lean 第 69 行](ATG/Prescribed.lean#L69)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.prescribed_iff {I K M : Type} [DecidableEq I] [Field K] [Fintype I] [Fintype M] [DecidableEq K] [LinearOrder K]
  [IsStrictOrderedRing K] (o : M → Bool) (w : I → I → I → I → K) (hw : ∀ (p : ATG.Lab I), 0 ≤ ATG.labelWeight w p) :
  (∃ r, (∀ (i : M), (r i).Nonneg ∧ (r i).horizontal = o i) ∧ ATG.target w = ATG.network r) ↔
    ATG.countLabels w ≤ Fintype.card M * Fintype.card I ^ 2
~~~

### ATG.Mask.fixedWinners_eq

[ATG/Prescribed.lean 第 98 行](ATG/Prescribed.lean#L98)　公理依赖为 propext, Classical.choice, Quot.sound

~~~lean
ATG.Mask.fixedWinners_eq {I M : Type} [DecidableEq I] [Fintype I] [Fintype M] (m : ATG.Mask I) (o : M → Bool) :
  m.fixedWinners o = m.winners M
~~~
