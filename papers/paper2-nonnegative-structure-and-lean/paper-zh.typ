// =========================================================================
// 论文 II（中文版）：四视图一致性张量的最优非负逼近、方块结构与 Lean 4 形式化
// 统一经典学术排版风格（黑灰单色、宋体正文、楷体定理、Computer Modern 数学）
// =========================================================================

#let ink = rgb("#141414")
#let muted = rgb("#555555")
#let rule-color = rgb("#b8b8b8")
#let accent-bar = rgb("#2b2b2b")
#let subtle-bg = rgb("#f6f6f7")

#let serif-body = ("New Computer Modern", "STSong")
#let serif-bold = ("New Computer Modern", "STZhongsong")
#let sans-head = ("New Computer Modern", "SimHei")
#let kaiti-body = ("New Computer Modern", "STKaiti")
#let mono-font = ("Consolas", "STSong")

#set document(
  title: "四视图一致性张量的最优非负逼近、方块结构与 Lean 4 形式化",
  date: datetime(year: 2026, month: 12, day: 22),
)

#set page(
  paper: "a4",
  margin: (left: 25mm, right: 25mm, top: 24mm, bottom: 24mm),
  header: context {
    if counter(page).get().first() > 1 {
      set text(font: serif-body, size: 8.5pt, fill: muted)
      stack(
        dir: ttb,
        spacing: 4pt,
        [四视图一致性张量的最优非负逼近、方块结构与 Lean 4 形式化 #h(1fr) #counter(page).display()],
        line(length: 100%, stroke: 0.4pt + rule-color),
      )
    }
  },
  footer: context {
    if counter(page).get().first() == 1 {
      align(center, text(font: serif-body, size: 8.5pt, fill: muted)[— 1 —])
    }
  },
)

#set text(
  font: serif-body,
  lang: "zh",
  size: 10.5pt,
  fill: ink,
  cjk-latin-spacing: auto,
)

#show math.equation: set text(font: "New Computer Modern Math", size: 10.5pt)
#show math.equation.where(block: true): set block(above: 0.75em, below: 0.75em)

#set par(
  justify: true,
  leading: 0.85em,
  spacing: 0.72em,
  first-line-indent: (amount: 2em, all: true),
)

#show strong: set text(font: serif-bold)
#show link: set text(fill: rgb("#1f3a5f"))
#show figure: set block(above: 0.9em, below: 1.15em)
#show figure.caption: it => block(above: 0.35em, below: 0.55em, text(font: serif-body, size: 9.2pt, fill: rgb("#333333"), it))

#set heading(numbering: "1.1")

#show heading.where(level: 1): it => {
  v(1.25em, weak: true)
  block(breakable: false, sticky: true, below: 0.7em)[
    #set par(first-line-indent: 0pt)
    #set text(font: sans-head, size: 13pt, weight: "bold", fill: ink)
    #if it.numbering != none {
      counter(heading).display(it.numbering)
      h(0.65em)
    }
    #it.body
  ]
}

#show heading.where(level: 2): it => {
  v(0.9em, weak: true)
  block(breakable: false, sticky: true, below: 0.48em)[
    #set par(first-line-indent: 0pt)
    #set text(font: sans-head, size: 11pt, weight: "bold", fill: ink)
    #if it.numbering != none {
      counter(heading).display(it.numbering)
      h(0.55em)
    }
    #it.body
  ]
}

#let thm-env(kind, num, title: none, breakable: false, body) = {
  v(0.65em, weak: true)
  block(
    width: 100%,
    breakable: breakable,
    inset: (left: 10pt, right: 6pt, top: 6.5pt, bottom: 6.5pt),
    stroke: (left: 1.5pt + accent-bar),
    fill: subtle-bg,
  )[
    #set par(first-line-indent: 0pt, leading: 0.84em, spacing: 0.52em)
    #text(font: sans-head, weight: "bold")[#kind #num]#if title != none [#text(font: sans-head, weight: "bold")[（#title）]]#h(0.55em)#text(font: kaiti-body)[#body]
  ]
  v(0.65em, weak: true)
}

#let proof(title: "证明", body) = {
  v(0.35em, weak: true)
  [#h(-2em)#text(font: sans-head, weight: "bold")[#title.]#h(0.5em)#body #h(1fr) $square$]
  v(0.65em, weak: true)
}

#let remark(title: "注", body) = {
  v(0.35em, weak: true)
  [#h(-2em)#text(font: sans-head, weight: "bold")[#title.]#h(0.5em)#body]
  v(0.5em, weak: true)
}

#let leanref(s) = {
  v(0.25em, weak: true)
  block(breakable: false, inset: (left: 6pt, top: 2pt, bottom: 2pt), stroke: (left: 1pt + rule-color))[
    #set par(first-line-indent: 0pt, leading: 0.65em)
    #text(font: sans-head, size: 8.2pt, fill: muted)[Lean 4 对应定理]#h(0.5em)#text(font: mono-font, size: 8.2pt, fill: rgb("#333333"), s)
  ]
  v(0.45em, weak: true)
}

#let booktable(columns: auto, align: auto, header, ..rows) = {
  v(0.5em, weak: true)
  table(
    columns: columns,
    align: align,
    stroke: none,
    inset: (x: 7pt, y: 5pt),
    table.hline(stroke: 0.9pt + ink),
    table.header(
      ..header.map(h => text(font: sans-head, size: 9.5pt, weight: "bold", h)),
      table.hline(stroke: 0.45pt + ink),
    ),
    ..rows,
    table.hline(stroke: 0.9pt + ink),
  )
  v(0.5em, weak: true)
}

// =========================================================================
// 标题与摘要
// =========================================================================

#align(center)[
  #set par(first-line-indent: 0pt, leading: 0.7em)
  #text(font: sans-head, size: 17pt, weight: "bold", fill: ink)[
    四视图一致性张量的最优非负逼近、\ 方块结构与 Lean 4 形式化
  ]
  #v(7pt)
  #text(font: serif-body, size: 9.5pt, fill: muted)[
    预印本与形式化报告 · 2026 年 12 月 22 日 · 全文全部结论均已于 Lean 4.36.0 机检通过
  ]
]

#v(8pt)
#line(length: 100%, stroke: 0.5pt + rule-color)
#v(6pt)

#block(inset: (x: 10pt))[
  #set par(first-line-indent: 0pt, leading: 0.8em)
  #set text(size: 9.5pt)
  #text(font: sans-head, weight: "bold")[摘要]#h(0.7em)#text(font: kaiti-body)[
    本文建立非负四视图环形张量网络在逐查询错项数（$L_0$ 损失）与平方 Frobenius 误差（$L_2$ 损失）下的完整精确理论，并在 Lean 4.36.0 中给出无 `sorry`、无自定义公理的全链路形式化证明（共 $70$ 个模块、$5\,955$ 行代码、$336$ 条具名定理，经 `leanchecker-paranoid` 与独立检查器 Lean4Lean 复核）。对任意非负权重目标与局部筛选（正支撑大小 $N$、网络两切割容量 $R = m d^2$、$r = min(N, R)$），我们证明存在任意预设方向的非负网络同时达到精确最小值 $min E = N - r$ 与 $min F = sum_(k = r + 1)^N w_k^2$，全部最少错项输出恰好有 $binom(N, r)$ 个；当 $0 < R < N$ 且截断处权重为 $a >= b > 0$ 时，建立锐稳定性不等式 $F(Y) - F(Z) >= (1 - b/a) norm(Y - Z)_F^2$，并证最优输出唯一当且仅当 $a > b$。进一步地，刻画全部平方误差最优解的严格方块结构：不同分解项支撑互不重叠，多标签方块全部落在临界并列层且非对角读数为对角读数的几何平均。在单位权重下，由此得到所有平方误差最优解之（命中数，错项数）的完整整数可达判定 $k = R + sum e_i <= N$、$E = N - R + sum g(e_i)$（$g(0) = 0$，$g(e) = e^2 + e + 1$），严格证明错项数一旦偏离全局最优就至少跳增 $3$ 项，同时给出固定命中数与全局极值公式以及强边维数的精确门槛（对 BAL 四视图实测样本，强边状态数 $<= 33$ 不可达、$= 34$ 必同时最优、$>= 35$ 才出现两种损失分离）。最后，本库亦形式化了允许正负抵消时任意域上的班次收缩错项与平方误差下界（含多项式零点闭包）、无筛选精确表示的严格 $d + 1$ 路下界，以及从 $408$ 个整数像点坐标到 $1\,333\,922$ 个有效真匹配的内核重算。
  ]
  #v(5pt)
  #text(font: sans-head, weight: "bold")[关键词]#h(0.7em)非负张量环；平方 Frobenius 误差；锐稳定性；方块结构；Lean 4 形式化；分割秩
]

#v(6pt)
#line(length: 100%, stroke: 0.5pt + rule-color)
#v(6pt)

// =========================================================================
// 第 1 节　模型设定与主要结论
// =========================================================================

= 模型设定与主要结论

本文作为论文 I 的配套形式化与非负结构理论研究，聚焦于四视图一致性张量在*非负局部表*环形网络下的精确逼近极限、最优解结构分类以及全链路 Lean 4 机器验证。与论文 I 处理的一般有符号边界秩和渐近谱不同，本文全部定理（含第 6–7 节的有符号精确下界与实测样本内核验证）均已在 `lean/` 目录下的 Lean 4.36.0 库中完整形式化，不引入任何额外公理。

== 四视图目标与非负张量环网络

设 $I$ 为大小为 $d$ 的有限标签集合，$p = (a, b, c, j) in I^4$。四个视图各缺席一个标签，其局部读数定义为
$ A_p = (b, c, j), quad B_p = (a, c, j), quad C_p = (a, b, j), quad D_p = (a, c, b), $
记一致查询四元组为 $P_p = (A_p, B_p, C_p, D_p)$（注：此处将论文 I 中 $D$ 位的后两维坐标互换，仅改变局部编号，不改变张量结构）。给定非负实权重 $w_p >= 0$，定义目标张量 $T$ 满足 $T(P_p) = w_p$，其余不一致查询处均为 $0$。记正支撑 $U = {p in I^4 : w_p > 0}$，$N = |U|$，并将 $U$ 上权重按降序排列为 $w_1 >= w_2 >= dots.c >= w_N > 0$。

一路横向非负张量环使用四张非负局部表 $A', B', C', D'$，弱边状态集为 $I$、强边状态集为任意有限集 $L$，其输出为
$ Y(A, B, C, D) = sum_(i, j in I) sum_(k, l in L) A'(A, i, k) B'(B, k, j) C'(C, j, l) D'(D, l, i). $
纵向环则交换 $B, D$ 处的边连接方式。将 $m$ 路（横纵方向可任意预设或混合）输出相加构成网络总输出。对每路固定一对弱边符号 $(i, j) in I^2$，对强边 $(k, l)$ 求和恰好产生一个 $A B | C D$（横向）或 $A D | B C$（纵向）的外积型非负项，总项数为 $R = m d^2$。本文全部下界对任意有限强边集合 $L$ 均成立；而取 $|L| = d^2$（甚至特定构造下的 $|L| = d$ 或 $d + 1$）即可达到相应极值。

*局部筛选的等价化归.*　当四个位置各自独立拒绝部分局部三元组、仅四处同时通过才记为有效查询时，将各局部表在被拒绝输入处清零即可使网络在全部无效查询处恒为零，对目标张量亦作同样处理。由此全空间误差恒等于原有效域误差，且下文统计不同输出个数时，所有无效查询均固定为零。若筛选依赖四处的联合信息，此化归不再适用。

== 主要结果概览

#thm-env("定理", "1", title: "非负张量环的精确最小损失")[
  记 $r = min(N, R)$。对任意预设的各路方向组合，存在非负张量环网络同时达到逐查询精确错项数 $E$ 与未归一化平方 Frobenius 误差 $F = norm(T - Y)_F^2$ 的全局最小值：
  $ min E = N - r, quad min F = sum_(k = r + 1)^N w_k^2. $
  当强边状态数 $|L| >= d^2$ 时，保留权重最大的任意 $r$ 个正例（并列处任选）即可同时达到上述两项极值。
]

在单位权重情形下，虽然每一个最少错项输出都必然使平方误差最小，但反过来并非所有平方误差最优解都能使错项数最少。以 BAL 车载摄影测量四图样本（相机 $9, 12, 14, 15$，$d = 34$，面积门槛 $5" px"^2$）为例，Lean 内核直接从 $408$ 个整数像点坐标算出 $N = 1\,333\,922$ 个单位权重有效真匹配；固定一横一纵资源包（$m = 2$，$R = 2 times 34^2 = 2\,312$），两种损失的全局最小值均为 $1\,331\,610$，但二者的分离严格受控于每条强边的状态数 $|L|$，如表 1 所示。

#figure(
  booktable(
    columns: (1.2fr, 3.1fr),
    align: (left, left),
    ([每条强边状态数 $|L|$], [要求达到全局最优平方误差 $F = 1\,331\,610$ 时的精确行为]),
    [$|L| <= 33$], [不可达：任何此类非负网络均无法达到 $F = 1\,331\,610$。],
    [$|L| = 34$], [可以达到，且*所有*达到者必然同时满足最少错项 $E = 1\,331\,610$。],
    [$|L| >= 35$], [可以同时最优；若 $E$ 偏离最优，第一档精确跳增至 $E = 1\,331\,613$（恰多 $3$ 项，不存在 $+1$ 或 $+2$ 项）。],
    [原模型 $|L| = 1\,156$], [上述两档均可实现；且对每个 $0 < x < 1$，第二档均存在一个在指定真匹配 $(0, 0, 0, 0)$ 处输出连续值 $x$ 的解。],
  ),
  caption: [BAL 四图实测样本（$N = 1\,333\,922, R = 2\,312$）在一横一纵非负模型下的强边相变],
)

#leanref("ATG.optimal_nonnegative · ATG.Survey.package_winners · ATG.Survey.package_first_two · ATG.Survey.standard_package")

// =========================================================================
// 第 2 节　交叉查询与最少错项输出的完整分类
// =========================================================================

= 交叉查询与最少错项输出的完整分类

== 达到上界的 $0$-$1$ 构造

给定任意正例子集 $S subset.eq U$ 且 $|S| <= R$，将 $S$ 中每个标签单射分配至某一路的一个弱边符号对 $(i, j) in I^2$，并令该路两条强边均传递完整符号对 $(i, j)$（只需 $|L| = d^2$）。对横向路，令 $A, B$ 分别核验强边第一、第二分量与入射弱边符号一致，$C, D$ 按相反次序核验；四处核验共同锁定两条强边同为 $(i, j)$。未被占用的槽位输出零；已占用槽位输出对应 $P_p$ 的四个标准基向量，并在 $A$ 表乘以权重 $w_p$。对预设的纵向路，仅需改由 $D$ 核验第一条强边的第二分量、$B$ 核验另一条强边的第一分量。所得网络精确输出仅保留 $S$ 的截断张量 $T_S$。

== 交叉查询的来源唯一性与碰撞下界

每一个展开乘积项 $V$ 均附带一个方向 $h in {H, V}$。对任意有序标签对 $(p, q) in I^4 times I^4$，定义方向 $H$ 与方向 $V$ 的*交叉查询*：
$ X_H (p, q) = (A_p, B_p, C_q, D_q), quad X_V (p, q) = (A_p, B_q, C_q, D_p). $

#thm-env("引理", "2.1", title: "交叉查询来源唯一性与乘积恒等式")[
  若 $X_h (p, q) = X_(h') (u, v)$，则必有 $p = u$ 且 $q = v$（即便 $h != h'$）。特别地，当 $p != q$ 时，$X_h (p, q)$ 不是一致查询，其目标值为零。此外，对任意方向为 $h$ 的乘积项 $V$，恒有
  $ V(P_p) V(P_q) = V(X_h (p, q)) V(X_h (q, p)). $
]

#proof[
  当 $h = h'$ 时，任意一对相邻位置（如 $A_p, B_p$）的读数合起来即唯一还原全部四个标签坐标，故 $(p, q) = (u, v)$。当 $h != h'$ 时（不妨设 $h = H, h' = V$），由 $A_p = A_u$ 与 $D_q = D_u$ 知 $u$ 与 $p$ 共享 $(b, c, j)$ 而与 $q$ 共享 $(a, c, b)$，再由 $B_p = B_v$ 与 $C_q = C_v$ 迫使 $p, q$ 共享全部四个标签 $(a, b, c, j)$，从而 $p = q = u = v$。乘积恒等式直接由 $V$ 按 $A B | C D$（或 $A D | B C$）分解为两因子之积立得。
]

#thm-env("定理", "2", title: "超额命中碰撞界与最少错项分类")[
  设 $Y = sum_(i=1)^R V_i$ 满足无抵消条件（凡 $V_i$ 在某查询处非零，则总输出 $Y$ 在该处亦非零；所有非负分解自然满足此条件）。记 $k$ 为 $U$ 中输出非零的标签数，$B$ 为输出非零却与目标不等的查询数，于是 $E = N - k + B$。则有
  $ B >= 2 max(0, k - R), quad E >= N - r + abs(k - r), quad B <= 2 (E - (N - r)). $
  从而 $E = N - r$ 当且仅当 $k = r$ 且 $B = 0$，即输出恰为保留某 $r$ 个正例之截断张量 $T_S$。当 $|L| >= d^2$ 时，最少错项的有效输出总数恰好为 $binom(N, r)$。
]

#proof[
  为每个被命中的标签 $p in U$ 指定一个使 $V_i(P_p) != 0$ 的分解项，按所指项分组并在每组任选一个代表（至多 $R$ 个代表）。对每个非代表 $p$ 与其同组代表 $q$（$p != q$），由引理 2.1 的乘积恒等式，两个交叉查询 $X_h (p, q)$ 与 $X_h (q, p)$ 均使该项非零，由无抵消条件皆为总输出的误报。因代表集与非代表集互斥且引理 2.1 保证有序对 $(p, q)$ 与 $(q, p)$ 映射到互异查询，全部 $2 max(0, k - R)$ 个误报两两不同，故 $B >= 2 max(0, k - R)$。

  当 $k <= r$ 时，$E - (N - r) = r - k + B >= abs(k - r)$ 且 $B <= E - (N - r)$；当 $k > r$ 时必有 $r = R$，从而 $B >= 2(k - r)$，得 $E - (N - r) = B - (k - r) >= B / 2 >= k - r$。取等迫使 $k = r$ 且 $B = 0$，恰对应 $Y = T_S$（$|S| = r$）。不同子集 $S$ 在对称差处取值不同，故恰有 $binom(N, r)$ 个不同有效输出。
]

#remark[
  上述计数证明在任意域上成立，仅依赖无抵消条件。对 BAL 样本，最少错项的有效输出总数恰为 $binom(1\,333\,922, 2\,312)$（一个 $7\,385$ 位的整数）。
]

#leanref("ATG.packing · ATG.cross_identifies · ATG.collision_bound · ATG.hamming_stability · ATG.hamming_optimal_iff · ATG.Mask.winners_iff · ATG.Mask.fixedWinners_eq")

// =========================================================================
// 第 3 节　加权平方误差下界与锐稳定性
// =========================================================================

= 加权平方误差下界与锐稳定性

本节将误差衡量转向未归一化平方 Frobenius 范数 $F = norm(T - Y)_F^2$，在任意非负权重下建立精确截断下界与最优稳定性常数。

== 对角缩放检验与精确平方误差下界

设每个分解项 $V_i$ 逐项非负，$Y = sum_(i=1)^R V_i$，记 $y_p = Y(P_p)$（本节允许 $p$ 遍历全部 $I^4$）。任取缩放向量 $0 <= s_p <= 1$，将张量在一致查询 $P_p$ 处乘以 $s_p$、其余位置保持不变，记该对角算子为 $D_s$，并置
$ ell_s (V) = sum_p s_p V(P_p), quad C_s (V) = norm(D_s V)_F^2. $

#thm-env("定理", "3", title: "任意非负权重的精确平方误差下界")[
  对任意非负权重目标 $T$ 与任意阈值 $tau >= 0$，任何容量为 $R$（强边集 $L$ 任意有限）的非负网络输出 $Y$ 均满足
  $ F = norm(T - Y)_F^2 >= sum_(p in I^4) min(w_p^2, tau^2) - R tau^2. $
  特别地，取 $w_(R+1) <= tau <= w_R$（当 $0 < R < N$）、$tau = 0$（当 $R >= N$）或 $tau >= w_1$（当 $R = 0$），立得 $F >= sum_(k = r + 1)^N w_k^2$，与第 2.1 节截断构造精确吻合。
]

#proof[
  *第一步（单项预算不等式）.* 对方向为 $h$ 的单项 $V$ 展开 $ell_s (V)^2$：对角项恰等于 $C_s (V)$ 中一致查询的贡献；对 $p != q$，利用 $0 <= s_p, s_q <= 1$ 与引理 2.1 得
  $ 2 s_p s_q V(P_p) V(P_q) <= 2 V(X_h (p, q)) V(X_h (q, p)) <= V(X_h (p, q))^2 + V(X_h (q, p))^2. $
  因这些交叉查询两两互异且在 $D_s$ 下缩放系数为 $1$，求和即得 $ell_s (V)^2 <= C_s (V)$。由各项逐项非负，$sum_(i=1)^R C_s (V_i) <= C_s (Y)$。再对每项应用 $(ell_s (V_i) - tau)^2 >= 0$ 并求和，得
  $ 2 tau ell_s (Y) <= R tau^2 + C_s (Y). $

  *第二步（截断逐点不等式）.* 选取 $s_p in [0, 1]$ 使 $s_p y_p = min(y_p, tau)$（$y_p = 0$ 时取 $s_p = 1$）。令 $w = w_p, y = y_p, v = min(y, tau)$，校验逐点不等式
  $ min(w^2, tau^2) + v^2 <= (w - y)^2 + 2 tau v. $
  若 $y >= tau$，右减左为 $(w - y)^2 + tau^2 - min(w^2, tau^2) >= 0$；若 $y <= tau$，右减左为 $w^2 - min(w^2, tau^2) + 2(tau - w) y$，其在 $w <= tau$ 时显然非负，在 $w >= tau$ 时化为 $(w - tau)(w + tau - 2 y) >= 0$。

  对全部 $p in I^4$ 求和，并在两侧同加全部不一致查询（目标值为零）上的 $Y$ 平方和，得
  $ sum_p min(w_p^2, tau^2) + C_s (Y) <= F + 2 tau ell_s (Y). $
  代入第一步消去 $C_s (Y)$ 即证。
]

#leanref("ATG.score_term · ATG.score_budget · ATG.clip_test · ATG.threshold_bound · ATG.Top.certificate · ATG.Top.attain · ATG.optimal_nonnegative")

== 锐稳定性与最优解唯一性

设 $0 < R < N$，$S$ 为权重最大的 $R$ 个标签，$Z = T_S$，记截断处相邻权重为 $a = w_R >= b = w_(R+1) > 0$。对任意可行非负网络输出 $Y$，记误差超额与距离平方分别为
$ Delta = norm(T - Y)_F^2 - norm(T - Z)_F^2, quad D = norm(Z - Y)_F^2. $

#thm-env("定理", "4", title: "锐稳定性与唯一性充要条件")[
  对所有可行非负网络输出 $Y$，恒有稳定性不等式
  $ Delta >= (1 - b / a) D, $
  且常数 $1 - b/a$ 不能再提高。特别地，平方误差最优输出张量唯一当且仅当截断处存在严格权重间隙 $a > b$（不要求局部表参数化唯一）。
]

#proof[
  *稳定性.* 令 $k = a / b >= 1$，构造辅助目标 $W = Z + k(T - Z)$。保留项权重均 $>= a$，被放大后的舍弃项权重均 $<= k b = a$，故 $S$ 仍是 $W$ 的一组前 $R$ 大标签。由定理 3 知 $norm(W - Y)_F^2 - norm(W - Z)_F^2 >= 0$。对每一查询记 $e = Z - Y, v = T - Z$，逐项恒等式
  $ (e + k v)^2 - (k v)^2 = k ((e + v)^2 - v^2) - (k - 1) e^2 $
  求和即得 $k Delta - (k - 1) D >= 0$，除以 $k > 0$ 即证（当 $b = 0$ 时 $Z = T$，直接有 $Delta = D$）。

  *锐性与唯一性.* 选取权重为 $a$ 的末位保留标签 $p$ 与权重为 $b$ 的首位舍弃标签 $q$，将分配给 $p$ 的幅值 $a$ 整体移交给 $q$，其余不变。所得张量仍可由纯横向 $R$ 槽非负网络实现，且在仅有的两个变动坐标上给出 $D = a^2 + a^2 = 2 a^2$ 与 $Delta = a^2 + (a - b)^2 - b^2 = 2 a(a - b)$，恰取到 $Delta / D = 1 - b/a$。当 $a = b$ 时 $D > 0$ 而 $Delta = 0$，表明最优解不唯一；当 $a > b$ 时 $Delta = 0$ 强制 $D = 0$，即最优输出张量唯一。
]

#remark[
  取 $d = 2, m = 1, R = 4$ 与六个权重 $9, 7, 5, 4, 2, 1$，最小平方误差为 $2^2 + 1^2 = 5$。将第 $4$ 项输出 $4$ 移至第 $5$ 项后损失增至 $21$，得 $Delta = 16, D = 32$，精确验证 $Delta / D = 1 - 2/4 = 1/2$。
]

#leanref("ATG.exists_cutoff · ATG.interpolate_energy · ATG.Cutoff.stability · ATG.Cutoff.sharp · ATG.Cutoff.constant_iff · ATG.Cutoff.unique_iff")

// =========================================================================
// 第 4 节　平方误差最优解的连续反例与方块结构定理
// =========================================================================

= 平方误差最优解的连续反例与方块结构定理

当截断处存在权重并列（$a = b$，例如单位权重且 $0 < R < N$）时，定理 4 允许非唯一的最优输出。一个自然的问题是：除了在 $binom(N, r)$ 个截断张量 $T_S$ 之间切换之外，是否存在本质上不同、甚至具有更多错项的平方误差最优解？

== 连续混合反例与 $35$ 状态实测压缩

设真匹配权重全为 $1$ 且 $0 < R < N$。从某组 $R$ 个保留正例中任取 $p$，再任取一个未保留正例 $q$。在横向切割下，将 $P_p, P_q, X_H(p, q), X_H(q, p)$ 构成的 $2 times 2$ 子阵由 $mat(1, 0; 0, 0)$ 替换为非负秩 $1$ 外积
$ mat(s^2, s t; s t, t^2) = mat(x, sqrt(x(1-x)); sqrt(x(1-x)), 1-x), quad s = sqrt(x), space t = sqrt(1-x), space 0 < x < 1. $
这四个位置的局部输入均取自有效标签 $p$ 或 $q$，故全部有效。目标值在这四处构成二阶单位阵 $I_2$，替换前平方误差和为 $1$，替换后仍为 $(1 - x)^2 + x^2 + 2 x(1 - x) = 1$；然而在 $P_p, X_H(p, q), X_H(q, p)$ 三处由正确变为错误（$P_q$ 原本即错），总错项数精确增加 $3$ 项。

在四张局部表中，仅需在原有强边状态外增设 $1$ 个备用状态，且仅针对承载 $p$ 的弱边对启用：常规状态在 $A, B$ 侧输出 $s$ 倍的 $p$ 行、备用状态输出 $t$ 倍的 $q$ 行，$C, D$ 侧对列作对称处理，求和相乘即得上述外积。特别地，对 BAL 四图实测样本，四台相机的局部排除表保证了凡满足 $b = 0$ 且 $j in {0, 1, 2}$ 的全部 $(a, c)$ 组合皆有效；令横向路取 $j = 0$、纵向路取 $j = 1$，将弱边 $(u, v)$ 映射到 $(v, 0, u, j)$，强边仅需传递 $u$ 或 $v$ 共 $34$ 个常规状态即可同时达到两种最优值；在 $p = (0, 0, 0, 0)$ 处增设 $1$ 个备用状态混入 $q = (0, 0, 0, 2)$，仅用 $|L| = 35$ 个强边状态即可对任意 $0 < x < 1$ 实现 $F = 1\,331\,610$ 且 $E = 1\,331\,613$（例如取 $s = 3/5, t = 4/5$，四处输出分别为 $9/25, 16/25, 12/25, 12/25$）。

#leanref("ATG.Blend.mix_errors · ATG.Blend.mix_energy · ATG.Blend.directed_eval · ATG.Blend.panel_curve_in · ATG.Survey.tiles_clear · ATG.Survey.package_curve")

== 平方误差取等的充要条件与方块结构定理

下面证明上述二标签混合并非特例，而是所有平方误差最优解普遍服从的严格分块结构的最小实例。

#thm-env("定理", "5", title: "平方误差最优解的方块结构定理")[
  设 $0 < R < N$，取临界权重 $tau = w_R > 0$。一个容量为 $R$ 的非负网络分解 $Y = sum_(i=1)^R V_i$ 达到全局最小平方误差 $F_* = sum_p min(w_p^2, tau^2) - R tau^2$，当且仅当将每个分解项在一致查询上的正支撑记为 $S_i = {p in I^4 : V_i(P_p) > 0}$ 时，以下条件同时成立：
  1. 集合 $S_1, dots, S_R$ 均非空且两两互不相交，且 $V_i$ 的全部非零支撑恰好落在 $S_i times S_i$ 的交叉查询格点 ${X_(h_i)(p, q) : p, q in S_i}$ 上；
  2. 所有严格重于 $tau$ 的标签（$w_p > tau$）均构成单元素方块且精确保留（$y_p = w_p$）；所有严格轻于 $tau$ 的标签（$w_p < tau$）均不出现在任何 $S_i$ 中（$y_p = 0$）；
  3. 对每个单元素方块 $S_i = {p}$，有 $y_p = w_p$；对每个多标签方块（$|S_i| >= 2$），块内全部标签权重必恒等于 $tau$，且输出满足
  $ sum_(p in S_i) y_p = tau, quad Y(X_(h_i)(p, q)) = sqrt(y_p y_q) quad (forall p, q in S_i). $
]

#proof[
  改由目标权重固定严格正的缩放系数 $s_p = tau / w_p$（若 $w_p > tau$）及 $s_p = 1$（若 $w_p <= tau$），记缩放质量 $m_(i p) = s_p V_i(P_p)$。将定理 3 的下界 $F_*$ 从 $F$ 中精确减去，直接代数展开可将余量 $F - F_*$ 分解为四类非负数之和：
  $ F - F_* = sum_p phi_p(y_p) + sum_(i=1)^R (ell_s (V_i) - tau)^2 + sum_(i=1)^R (C_s (V_i) - ell_s (V_i)^2) + (C_s (Y) - sum_(i=1)^R C_s (V_i)), $
  其中第一类逐标签余量为
  $ phi_p(y) = (w_p - y)^2 + 2 tau s_p y - (s_p y)^2 - min(w_p^2, tau^2) = cases((1 - (tau / w_p)^2)(w_p - y)^2 & quad w_p > tau, 2(tau - w_p) y & quad w_p <= tau). $

  $F = F_*$ 当且仅当上述四项同时为零：
  - 第一项为零强制：$w_p > tau$ 时 $y_p = w_p$，$w_p < tau$ 时 $y_p = 0$。
  - 第四项为零（因 $s_p > 0$ 且各项非负）当且仅当不同分解项 $V_i, V_j$ 的非零查询互不重叠，特别地 $S_i$ 两两不交。
  - 第二项为零强制每项总缩放质量 $ell_s (V_i) = sum_(p in S_i) m_(i p) = tau > 0$，故 $S_i$ 皆非空。
  - 第三项为零强制定理 3 第一步中的每处不等式均取等：首先 $V_i$ 在交叉格点 $X_(h_i)(S_i times S_i)$ 之外必恒为零；其次对块内任意 $p != q$，记 $u = V_i(X_(h_i)(p, q)), v = V_i(X_(h_i)(q, p))$，由 $2 m_(i p) m_(i q) <= 2 u v <= u^2 + v^2$ 取等，迫使 $s_p = s_q = 1$（否则 $m_(i p) < V_i(P_p)$ 导致严格不等，或者更直接地，若块内含 $w_p > tau$ 则第一项已迫使 $y_p = w_p$，从而 $m_(i p) = tau$ 占满全部质量，不可能再有第二个元素）、$u = v$ 且 $u = sqrt(y_p y_q)$。

  反之，满足 1–3 时四类非负余量逐项为零，故 $F = F_*$。
]

#leanref("ATG.split_gap · ATG.score_eq_iff_grid · ATG.exclusive_iff · ATG.Top.equality_iff · ATG.Tight.support · ATG.Tight.single · ATG.Tight.split · ATG.Tight.patch")

// =========================================================================
// 第 5 节　整数可达判定、错项极值与强边维数门槛
// =========================================================================

= 整数可达判定、错项极值与强边维数门槛

== $+3$ 错项空缺与强边维数的精确门槛

基于定理 5 的方块结构，在单位权重下记 $n_i = |S_i| >= 1$、$e_i = n_i - 1 >= 0$ 及总命中数 $k = sum_(i=1)^R n_i$。因各块互不重叠且块外输出全为零：单标签方块（$n_i = 1$）在块内无错项；多标签方块（$n_i >= 2$）的 $n_i$ 个对角值均严格介于 $0$ 与 $1$ 之间、$n_i(n_i - 1)$ 个非对角交叉查询全为误报，共计 $n_i^2$ 个错项。加上漏掉的 $N - k$ 个正例，总错项数精确等于
$ E = N - k + sum_(i : n_i >= 2) n_i^2 = N - R + sum_(i=1)^R g(e_i), $
其中惩罚函数定义为
$ g(0) = 0, quad g(e) = e^2 + e + 1 = 3 e + (e - 1)^2 quad (e >= 1). $
由此立刻读出一个离散空缺：只要存在任意一个多标签方块（即 $E > N - R$），必有 $sum g(e_i) >= g(1) = 3$，故*在平方误差最优解中，错项数绝不可能仅比最小值多 $1$ 或 $2$ 项*；恰多 $3$ 项对应恰好一个二标签方块与其余 $R - 1$ 个单标签方块。

接下来确定实现上述最优解与分离现象所需的最小强边状态数 $l = |L|$。

#thm-env("定理", "6", title: "强边容量门槛")[
  设 $m >= 1$ 路非负网络（各路方向任选）每条强边有 $l$ 个状态，且达到全局最小平方误差 $F_*$，总命中正例数为 $k$。则必有
  $ m d^2 = R <= k <= m l^2. $
  从而达到 $F_*$ 必须满足 $l >= d$；一旦出现多标签方块（即 $k > R$，产生 $L_2 slash L_0$ 分离），则必须满足 $l >= d + 1$。
]

#proof[
  对任意一路（不妨设横向环）将输出按*强边*符号对 $(k', l') in L^2$ 重新交换求和次序：
  $ Y_"branch"(A, B, C, D) = sum_(k', l' in L) (sum_(i in I) A'(A, i, k') D'(D, l', i)) (sum_(j in I) C'(C, j, l') B'(B, k', j)). $
  固定每个 $(k', l')$ 得到一个非负乘积项，其切割方向与原弱边展开正好对调（变为 $A D | B C$）；纵向路同理变为 $A B | C D$。$m$ 路共产生 $m l^2$ 个对调方向的非负乘积项。

  断言：每个新项至多命中一个正例。否则若某新项同时在两个不同一致查询 $P_p, P_q$ 上非零，由引理 2.1 它在反向交叉查询 $X_(overline(h))(p, q)$ 上亦非零，进而由非负性该路总输出在 $X_(overline(h))(p, q)$ 上非零。但由定理 5，该路按原弱边展开的所有非零输出仅能落在原方向交叉格点 $X_h$ 上；根据引理 2.1，两种方向的交叉查询在 $p != q$ 时绝不相交，矛盾。因此全部 $k$ 个被命中的正例必须落入互异的新项中，立得 $R <= k <= m l^2$。当 $k = R = m d^2$ 时得 $l >= d$；当 $k > m d^2$ 时得 $l^2 > d^2$，即 $l >= d + 1$。
]

结合第 4.1 节针对 BAL 样本给出的 $34$ 状态与 $35$ 状态显式构造，定理 6 完整确立了表 1 中的精确相变阈值 $33 / 34 / 35$。

#leanref("ATG.Tight.error_count · ATG.Tight.address_bound · ATG.Mask.capacity · ATG.Survey.package_joint · ATG.Survey.separation_iff · ATG.Survey.package_first_two")

== 全部可达数对 $(k, E)$ 与固定命中数极值

#thm-env("定理", "7", title: "单位权重下可达数对的完整整数判定")[
  设目标为单位权重（允许任意局部筛选）且 $R <= N$，允许强边状态数 $|L|$ 取任意有限值。则存在平方误差达到 $N - R$、命中数为 $k$、错项数为 $E$ 的非负网络，当且仅当存在 $R$ 个非负整数 $e_1, dots, e_R$ 满足
  $ k = R + sum_(i=1)^R e_i <= N, quad E = N - R + sum_(i=1)^R g(e_i). $
  在充分性方向，每条强边取 $|L| = d^4$ 个状态足够，且可预先任意指定每一路的方向。
]

#proof[
  必要性由定理 5 与本节开头计数公式直接给出（当 $R = N$ 时迫使全部 $e_i = 0$）。充分性：用槽位索引 $z = (r, i, j)$ 表示第 $r$ 路的弱边对 $(i, j)$。从 $N$ 个有效正例中任取 $k$ 个，划分为两两不交的大小为 $n_z = e_z + 1$ 的集合 $S_z$，定义均匀振幅 $f_z (p) = 1 / sqrt(n_z)$（若 $p in S_z$）否则为 $0$。令每条强边传递完整标签 $p$ 或 $q in I^4$（共 $d^4$ 个状态）。在固定第 $r$ 路简记 $f_(i j) = f_(r, i, j)$，因每个标签至多在一个槽位非零，对横向路定义四张非负局部表：
  $ A'(A, i, p) &= bold(1)[A = A_p] bold(1)[exists j', f_(i j')(p) > 0], & B'(B, p, j) &= bold(1)[B = B_p] sum_(i') f_(i' j)(p), \
    C'(C, j, q) &= bold(1)[C = C_q] bold(1)[exists i', f_(i' j)(q) > 0], & D'(D, q, i) &= bold(1)[D = D_q] sum_(j') f_(i j')(q). $
  前两表相乘时，若 $A'$ 的存在性指示器为 $1$，则 $p$ 的唯一非零槽位必位于行 $i$，故 $B'$ 的求和恰抽取出 $f_(i j)(p)$；否则 $f_(i j)(p) = 0$。于是 $A' B' = bold(1)[A = A_p] bold(1)[B = B_p] f_(i j)(p)$，后两表同理。对强边 $(p, q)$ 求和精确还原每个方块上的 $f_z(p) f_z(q)$。纵向路交换 $B, D$ 对应核对即可。全部方块互不重叠且满足定理 5 的等号条件，故 $F = N - R$ 且计数恰为 $(k, E)$。
]

#thm-env("推论", "5.1", title: "固定命中数极值与全局最大错项数")[
  设 $0 < R <= k <= N$，记 $D = N - R$、$u = k - R$，带余除法写 $u = R a + b$（$0 <= b < R$），并记相邻差分 $delta(a) = g(a + 1) - g(a)$（$delta(0) = 3$，$delta(a) = 2 a + 2$ 对 $a >= 1$）。则在平方误差最优的非负网络中，给定 $k$ 时可达的最小与最大错项数分别为
  $ E_"min"(k) = D + R g(a) + b delta(a), quad E_"max"(k) = D + g(u). $
  若 $R < N$，全局最大错项数在 $k = N$ 处取得，恰好等于 $D + g(D) = (D + 1)^2$。
]

#proof[
  因 $delta(a)$ 严格递增，$g$ 满足离散凸切线界 $g(t) >= g(a) + (t - a) delta(a)$（等号在 $t in {a, a + 1}$ 成立）；对各槽求和即得 $E_"min"(k)$，取 $b$ 个 $a + 1$ 与 $R - b$ 个 $a$ 达到。另一方面，对任意正整数 $v, w$ 有 $g(v + w) - g(v) - g(w) = 2 v w - 1 > 0$，故反复合并使全部额外标签集中于单个槽位即得 $E_"max"(k) = D + g(u)$。由 $g$ 严格递增，全局最大在 $u = D$（即 $k = N$）处达到，值为 $D + D^2 + D + 1 = (D + 1)^2$。
]

代入 BAL 四图实测样本（$N = 1\,333\,922, R = 2\,312, D = 1\,331\,610$），要求全部真匹配均获得非零读数（$k = N$）时，$u = 2\,312 times 575 + 2\,210$：均分方案（$102$ 个大小 $576$ 的块与 $2\,210$ 个大小 $577$ 的块）给出最小错项数 *$769\,614\,242$*；全集中方案（$2\,311$ 个单标签块与 $1$ 个大小 $1\,331\,611$ 的巨块）给出全局最大错项数 *$1\,773\,187\,855\,321$*（通用实现使用 $|L| = 34^4 = 1\,336\,336$ 状态；在原模型 $|L| = 1\,156$ 下二者仍为严格界，可达性尚未判定）。

#leanref("ATG.Patch.allocate · ATG.Mask.realize_levels · ATG.Mask.level_iff · ATG.penalty_tangent · ATG.Mask.level_extremes · ATG.Survey.large_package_all_hits")

// =========================================================================
// 第 6 节　Lean 4 中形式化的有符号下界与严格 d+1 路定理
// =========================================================================

= Lean 4 中形式化的有符号下界与严格 $d + 1$ 路定理

除上述完整的非负理论外，本 Lean 4 仓库同时形式化了论文 I 中的两项核心任意域（允许正负抵消）结果：多项式零点闭包下的班次收缩误差下界，以及无筛选精确表示的严格 $d + 1$ 路下界（包括特征 $2$）。为便于在 Mathlib 现有基建下实现零 `sorry` 机器证明，此处采用了两条特别简洁的确定性代数证法。

== 多项式零点闭包下的班次收缩与确定性符号能量界

取 $I$ 为有限加法交换群（如 $ZZ / d ZZ$），与底域特征无关。对任意四阶张量 $Y$ 定义移位收缩矩阵
$ M_Y (x, z, t)_(B, D) = sum_(A, C) x_A z_C Y(A, B, C, sigma_t(D)), quad sigma_t(a, c, u) = (a, c, u + t). $
每个两切割乘积项收缩后秩至多为 $1$，故 $R$ 项之和满足 $"rank"(M_Y) <= R$。若被检验点的收缩矩阵秩为 $s > R$，取常数可逆阵 $V, W$ 使 $V M_Y W$ 左上 $s$ 阶块为单位阵；固定 $V, W$ 并将 $Y$ 视为变量取该块行列式，即构造出一个在全部秩 $<= R$ 点上恒为零、却在被检验点处取 $1$ 的多项式，从而将该点排除在多项式零点闭包之外。

#thm-env("定理", "8", title: "有符号模型及其闭包的误差与严格路数下界")[
  1. （*闭包错项与平方误差界*）在任意域上，容量为 $R$ 的两切割分解族及其多项式零点闭包对局部筛选后保留 $N$ 个正例（各班 $N_t$ 个）的目标至少产生 $sum_t max(0, N_t - R) >= max(0, N - d R)$ 个错项；在实数或复数域上（非零权重模长为 $1$），平方 Frobenius 误差亦满足同一下界（BAL 样本上为 $1\,255\,314$）。
  2. （*任意域无筛选精确严格下界*）设 $d >= 2$、无筛选且单位权重，在任意域 $K$（含 $FF_2$）上，精确实现目标 $Y_d$ 至少需要 $d + 1$ 路（即超过 $d^3$ 个两切割乘积项）。
]

#proof[
  *1 的证明要点.* 错项计数通过删除第 $t$ 班次受错项影响的至多 $E_t$ 行与列、保留秩至少 $N_t - E_t$ 的对角子阵立得。对实/复平方 Frobenius 误差，摒弃随机概率空间而采用确定性逐步选符号：由平行四边形恒等式 $norm(u + v)^2 + norm(u - v)^2 = 2(norm(u)^2 + norm(v)^2)$，逐一为 $A$ 坐标与 $C$ 坐标选取符号使残差平方能量不超过本班原能量；随后在活跃主子矩阵的核空间（维数至少 $max(0, N_t - R)$）上取标准正交基，因误差阵在核上等于模长 $1$ 对角目标，逐行应用 Bessel 不等式求和即证。

  *2 的证明要点.* 反设存在恰由 $n = d^3$ 个两切割乘积项构成的精确分解。为统一处理有限域，将等式嵌入有理函数域 $K(X)$（$X_A$ 彼此独立）。取 $t = 0, x = X$ 并将第 $(a, c, u)$ 行除以 $X_(u, c, u)$，目标按 $(a, c)$ 分块为 $M(z)_(a, c)[u, v] = (X_(v, c, u) / X_(u, c, u)) z_(a, v, u)$。取 $z_0(a, v, u) = bold(1)[u = v]$ 得单位阵。写出 $M(z) = L(z) R(z)$（均为 $n$ 阶方阵），其中横向列与纵向行与 $z$ 无关；令 $L_0 = L(z_0), R_0 = R(z_0)$，则 $R_0 L_0 = I$。

  令 $W$ 为被 $R_0$ 全部纵向行消去的子空间，所有横向列均在 $W$ 中，且对一切 $y in W$ 有 $M(z) y in W$。令 $z$ 仅在 $(a, v, u)$ 取 $1$ 得不变算子 $S_(u v)$；对 $v != u$，算子 $Q = S_(u v) S_(v u)$ 在切片 $a$ 的各块 $c$ 上分别乘以特征值 $lambda_c = (X_(v, c, u) X_(u, c, v)) / (X_(u, c, u) X_(v, c, v))$。这 $d$ 个有理函数非零且两两不同（清分母后将某分子首个变量置零、其余置一即得 $0 = 1$）。若 $W$ 中某向量的 $(a, c, u)$ 分量非零，先后作用 $S_(u u)$ 与 $product_(c' != c) (Q - lambda_(c') I)$ 即可孤立该坐标，再作用 $S_(b u)$ 覆盖整块全部基向量。由此证明*块分离性*：只要任一横向列触及某块，全部纵向行在该块上必为零。

  最后构造 $d^4 times d^4$ 矩阵分解：对每个列标签 $q in I^4$，若其所在块被横向列触及则读取 $X_H(p, q)$（纵向项消失），否则读取 $X_V(p, q)$（横向项消失）。两种读数均恰为 $bold(1)[p = q]$，从而 $d^4$ 阶单位阵经由 $n = d^3$ 维中间空间分解，与 $d >= 2$ 矛盾。每路含 $d^2$ 项，故至少需 $d + 1$ 路。
]

#leanref("ATG.closed_rank · ATG.border_hamming · ATG.kernel_energy · ATG.border_frobenius · ATG.generic_sep · ATG.isolate · ATG.block_separation · ATG.saturation_forces_full · ATG.strict_cost · ATG.strict_ring · ATG.binary34")

// =========================================================================
// 第 7 节　实测数据内核验证与形式化审计边界
// =========================================================================

= 实测数据内核验证与形式化审计边界

== 从原始观测到内核重算

BAL 实测子集取自华盛顿大学 Ladybug 数据集 `problem-49-7776-pre.txt.bz2` 的 $9, 12, 14, 15$ 号相机（从零起算），经 `audit_bal.py` 穷举全部 $211\,876$ 组四元组选出（严格三图共视组大小分别为 $95, 34, 36, 109$），各组取前 $34$ 条轨迹共 $408$ 组像点。`make_survey.py` 按精确十进制有理数将坐标平移 $500$ 后放大 $10^8$ 倍，生成整数表 `ATG/Coordinates.lean` 并核验 SHA-256。

在 Lean 内核内部，从上述 $408$ 个整数坐标对出发，以整数行列式 $|det(Q - P, R - P)| < 2 times 5 times (10^8)^2$ 判别面积严格小于 $5" px"^2$ 的退化三角形（等号保留），通过 `decide +kernel` 直接重算全部 $4 times 34^3 = 157\,216$ 次局部面积判定，并证明去重计数无漏无重，如表 2 所示。

#figure(
  booktable(
    columns: (1.3fr, 1.85fr, 1.35fr),
    align: (left, left, left),
    ([内核验证对象], [精确结果], [Lean 入口]),
    [四台相机局部排除表], [分别排除 $15, 10, 30, 17$ 个三元组], [`ATG/Cameras.lean`],
    [合并去重排除标签], [共排除 $2\,414$ 个不同四元组], [`ATG/Tally.lean`],
    [有效真匹配总数], [$34^4 - 2\,414 = 1\,333\,922$（非预设前提）], [`ATG.Survey.count`],
    [非负精确表示路数], [筛选后 $1\,154$ 路，未筛选 $1\,156$ 路], [`ATG.Survey.nonneg_exact`],
  ),
  caption: [Lean 4 内核对 BAL 实测样本的重算结果],
)

== 机器审计记录与范围界线

整个 Lean 4 形式化库（位于 `lean/` 目录）于 2026 年 12 月 22 日在固定工具链下完成了端到端独立复核（完整记录见 `lean/logs/verification.json` 与 `lean/THEOREMS.md`）：
- *工具链与体量*：Lean 4.36.0（`611c117`）、Mathlib 4（`fc4f59e`），共 $70$ 个模块、$5\,955$ 行代码、$336$ 条具名定理，全部以 `-DwarningAsError=true` 零警告编译通过；
- *公理与占位符审计*：全库 $0$ 个 `sorry`、$0$ 个 `admit`、$0$ 个 `native_decide`、$0$ 个自定义 `axiom`；全部 $336$ 条定理及导出证明对象仅依赖三个标准逻辑公理（`propext`、`Classical.choice`、`Quot.sound`）；
- *独立检查器重放*：导出的 $197" MB"$ 证明对象通过 `leanchecker` 与 `leanchecker-paranoid` 离线重放，并经独立类型检查器 Lean4Lean（`d0d21c1`）逐模块核验 $958$ 个声明全部通过。

*形式化范围边界.*　下载、解压、选相机与 CSV 解析属于 Lean 外部的 Python 核对步骤。更重要的是，本形式化库*未包含*论文 I 中的四项高阶内容：一般二分图与赋值环的严格边界分割秩（论文 I 定理 2 闭包版；本库对闭包仅形式化至 $d$ 路，对精确表示形式化至 $d + 1$ 路）、欧氏与 CAT(0) 渐近谱极值及多份联合编码（论文 I 定理 3–5）、以及双误差子式法的核空间改进（论文 I 定理 6）。本库不将 OpenAI 两篇预印本 [1, 2] 中的任何命题作为公理假设。

// =========================================================================
// 参考文献
// =========================================================================

#v(1.2em)
#block(breakable: false, sticky: true, below: 0.65em)[
  #set par(first-line-indent: 0pt)
  #text(font: sans-head, size: 12.5pt, weight: "bold", fill: ink)[参考文献]
]

#let bib-item(num, body) = block(below: 0.5em, breakable: false)[
  #set par(first-line-indent: 0pt, leading: 0.78em)
  #set text(size: 9.5pt)
  #grid(
    columns: (2.2em, 1fr),
    align: (left, left),
    [[#num]], body,
  )
]

#bib-item("1")[OpenAI, #link("https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf")[_Euclidean geometry in the asymptotic spectrum of tensors_], Preprint, Nov. 24, 2026. （研究背景；本 Lean 4 形式化库未将其任何结论设为公理。）]
#bib-item("2")[OpenAI, #link("https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf")[_Arithmetic tensor geometry_], Preprint, Dec. 11, 2026. （研究背景；本 Lean 4 形式化库未将其任何结论设为公理。）]
#bib-item("3")[S. Agarwal, N. Snavely, S. M. Seitz, and R. Szeliski, #link("https://grail.cs.washington.edu/projects/bal/")[_Bundle Adjustment in the Large_], ECCV 2010. （Ladybug 数据集 `problem-49-7776-pre.txt.bz2`。）]
#bib-item("4")[M. Carneiro et al., #link("https://github.com/digama0/lean4lean")[_Lean4Lean: Towards a Verified Typechecker for Lean, in Lean_], commit `d0d21c1`.]
