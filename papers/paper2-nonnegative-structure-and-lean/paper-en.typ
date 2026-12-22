// =========================================================================
// Paper II (English): Optimal Nonnegative Approximation, Block Structure,
// and Lean 4 Formalization for Four-View Consistency Tensors
// Classic AMS-style academic typography (New Computer Modern, monochrome)
// =========================================================================

#let ink = rgb("#141414")
#let muted = rgb("#555555")
#let rule-color = rgb("#b8b8b8")
#let accent-bar = rgb("#2b2b2b")
#let subtle-bg = rgb("#f6f6f7")

#let body-font = "New Computer Modern"
#let math-font = "New Computer Modern Math"
#let mono-font = "Consolas"

#set document(
  title: "Optimal Nonnegative Approximation, Block Structure, and Lean 4 Formalization for Four-View Consistency Tensors",
  date: datetime(year: 2026, month: 12, day: 22),
)

#set page(
  paper: "a4",
  margin: (left: 25mm, right: 25mm, top: 24mm, bottom: 24mm),
  header: context {
    if counter(page).get().first() > 1 {
      set text(font: body-font, size: 8.5pt, fill: muted)
      stack(
        dir: ttb,
        spacing: 4pt,
        [_Optimal Nonnegative Approximation, Block Structure, and Lean 4 Formalization_ #h(1fr) #counter(page).display()],
        line(length: 100%, stroke: 0.4pt + rule-color),
      )
    }
  },
  footer: context {
    if counter(page).get().first() == 1 {
      align(center, text(font: body-font, size: 8.5pt, fill: muted)[— 1 —])
    }
  },
)

#set text(
  font: body-font,
  lang: "en",
  size: 10.5pt,
  fill: ink,
)

#show math.equation: set text(font: math-font, size: 10.5pt)
#show math.equation.where(block: true): set block(above: 0.72em, below: 0.72em)

#set par(
  justify: true,
  leading: 0.65em,
  spacing: 0.65em,
  first-line-indent: (amount: 1.5em, all: true),
)

#show link: set text(fill: rgb("#1f3a5f"))
#show figure: set block(above: 0.9em, below: 1.15em)
#show figure.caption: it => block(above: 0.35em, below: 0.55em, text(font: body-font, size: 9pt, fill: rgb("#333333"), it))

#set heading(numbering: "1.1")

#show heading.where(level: 1): it => {
  v(1.25em, weak: true)
  block(breakable: false, sticky: true, below: 0.65em)[
    #set par(first-line-indent: 0pt)
    #set text(font: body-font, size: 12.5pt, weight: "bold", fill: ink)
    #if it.numbering != none {
      counter(heading).display(it.numbering)
      h(0.6em)
    }
    #it.body
  ]
}

#show heading.where(level: 2): it => {
  v(0.9em, weak: true)
  block(breakable: false, sticky: true, below: 0.45em)[
    #set par(first-line-indent: 0pt)
    #set text(font: body-font, size: 10.8pt, weight: "bold", fill: ink)
    #if it.numbering != none {
      counter(heading).display(it.numbering)
      h(0.5em)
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
    #set par(first-line-indent: 0pt, leading: 0.65em, spacing: 0.5em)
    #text(weight: "bold")[#kind #num]#if title != none [#text(weight: "bold")[ (#title)]]#text(weight: "bold")[.]#h(0.45em)#emph(body)
  ]
  v(0.65em, weak: true)
}

#let proof(title: "Proof", body) = {
  v(0.35em, weak: true)
  [#h(-1.5em)#emph[#title.]#h(0.45em)#body #h(1fr) $square$]
  v(0.65em, weak: true)
}

#let remark(title: "Remark", body) = {
  v(0.35em, weak: true)
  [#h(-1.5em)#text(weight: "bold")[#title.]#h(0.45em)#body]
  v(0.5em, weak: true)
}

#let leanref(s) = {
  v(0.25em, weak: true)
  block(breakable: false, inset: (left: 6pt, top: 2pt, bottom: 2pt), stroke: (left: 1pt + rule-color))[
    #set par(first-line-indent: 0pt, leading: 0.6em)
    #text(size: 8.2pt, weight: "bold", fill: muted)[Lean 4]#h(0.5em)#text(font: mono-font, size: 8.1pt, fill: rgb("#333333"), s)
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
      ..header.map(h => text(size: 9.3pt, weight: "bold", h)),
      table.hline(stroke: 0.45pt + ink),
    ),
    ..rows,
    table.hline(stroke: 0.9pt + ink),
  )
  v(0.5em, weak: true)
}

// =========================================================================
// Title & Abstract
// =========================================================================

#align(center)[
  #set par(first-line-indent: 0pt, leading: 0.6em)
  #text(size: 15.5pt, weight: "bold", fill: ink)[
    Optimal Nonnegative Approximation, Block Structure, and\ Lean 4 Formalization for Four-View Consistency Tensors
  ]
  #v(7pt)
  #text(size: 9.5pt, fill: muted)[
    Research Report & Formalization · December 22, 2026 · Machine-checked in Lean 4.36.0 (70 modules, 0 sorry)
  ]
]

#v(8pt)
#line(length: 100%, stroke: 0.5pt + rule-color)
#v(6pt)

#block(inset: (x: 10pt))[
  #set par(first-line-indent: 0pt, leading: 0.62em)
  #set text(size: 9.3pt)
  *Abstract.* #h(0.4em)
  We develop a complete exact theory for nonnegative four-view cyclic tensor-ring networks under both entrywise mismatch count ($L_0$ loss $E$) and unnormalized squared Frobenius error ($L_2$ loss $F$), fully formalized in Lean 4.36.0 with zero `sorry`, zero custom axioms, and independent verification via `leanchecker-paranoid` and Lean4Lean ($70$ modules, $5\,955$ lines, $336$ named theorems, $958$ Lean4Lean-checked declarations). For any nonnegative weighted target with support size $N$ and network capacity $R = m d^2$ ($r = min(N, R)$), we prove that networks with any prescribed branch orientations simultaneously achieve $min E = N - r$ and $min F = sum_(k = r + 1)^N w_k^2$, and that there are exactly $binom(N, r)$ Hamming-optimal valid outputs. When $0 < R < N$ with cutoff weights $a >= b > 0$, we establish the sharp stability inequality $F(Y) - F(Z) >= (1 - b/a) norm(Y - Z)_F^2$ and show that the Frobenius-optimal output is unique if and only if $a > b$. We further prove a complete block-decomposition characterization of all Frobenius-optimal nonnegative decompositions: term supports are pairwise disjoint, and every multi-label block lies entirely within the critical weight-$tau$ tie layer with off-diagonal entries equal to geometric means of diagonal entries. For unit weights, this yields an exact integer characterization of all attainable pairs $(k, E)$ at minimum squared error: $k = R + sum e_i <= N$ and $E = N - R + sum g(e_i)$ with $g(0) = 0$ and $g(e) = e^2 + e + 1$ ($e >= 1$), proving an exact $+3$ jump above minimum mismatches, closed-form extremes at fixed $k$ and globally, and a sharp strong-bond threshold ($<= 33$ unreachable, $= 34$ forces simultaneous optimality, $>= 35$ permits $L_2 slash L_0$ separation on the BAL four-camera instance). Finally, the Lean library also formalizes signed shift-contraction bounds over arbitrary fields (including polynomial zero-set closures), the strict $d + 1$ exact branch lower bound over arbitrary fields, and kernel-level verification of all $1\,333\,922$ valid matches from the $408$ integer BAL observations.

  #v(5pt)
  *Keywords:* Nonnegative tensor rings; Squared Frobenius error; Sharp stability; Block decomposition; Lean 4 formalization; Partition rank.
]

#v(6pt)
#line(length: 100%, stroke: 0.5pt + rule-color)
#v(6pt)

// =========================================================================
// Section 1: Model and Overview
// =========================================================================

= Model and Overview

This paper is the companion study and Lean 4 formalization to Paper I. Whereas Paper I investigates signed border partition ranks, Euclidean/CAT(0) spectral extrema, and asymptotic multi-copy conversion, the present work establishes a complete exact theory for *nonnegative* four-view cyclic tensor rings and formalizes every theorem below—together with the signed exact $d + 1$ bound and kernel-checked BAL instance—inside the `lean/` directory using only the three standard Lean/Mathlib axioms (`propext`, `Classical.choice`, `Quot.sound`).

== Four-View Target and Nonnegative Tensor-Ring Networks

Let $I$ be a finite label set of cardinality $d$ and write $p = (a, b, c, j) in I^4$. Define the four local observations by
$ A_p = (b, c, j), quad B_p = (a, c, j), quad C_p = (a, b, j), quad D_p = (a, c, b), $
and denote the consistent query quadruple by $P_p = (A_p, B_p, C_p, D_p)$ (swapping the last two coordinates of $D$ relative to Paper I is purely a local relabeling). Given nonnegative real weights $w_p >= 0$, define the target tensor $T$ by $T(P_p) = w_p$ and $0$ on all inconsistent queries. Let $U = {p in I^4 : w_p > 0}$ be its positive support of size $N = |U|$, ordered as $w_1 >= w_2 >= dots.c >= w_N > 0$.

A single horizontal nonnegative tensor ring with weak-bond alphabet $I$ and arbitrary finite strong-bond alphabet $L$ evaluates four nonnegative local factor tables $A', B', C', D'$ as
$ Y(A, B, C, D) = sum_(i, j in I) sum_(k, l in L) A'(A, i, k) B'(B, k, j) C'(C, j, l) D'(D, l, i). $
A vertical ring swaps the attachments at $B$ and $D$. Summing $m$ branches of arbitrary (or prescribed) orientations produces a network output. Fixing each weak-bond pair $(i, j) in I^2$ and summing over $(k, l) in L^2$ yields one nonnegative rank-$1$ product term across either $A B | C D$ (horizontal) or $A D | B C$ (vertical), for a total budget of $R = m d^2$ terms. All lower bounds below hold for arbitrary finite $L$.

*Local masking reduction.* When each of the four sites independently rejects a subset of local triples and only queries passing all four checks are valid, zeroing out the local tables on rejected inputs zeroes the network precisely on invalid queries (doing likewise for $T$). Global error then equals valid-domain error identically. This reduction requires factorized local masks and does not apply to arbitrary joint filtering.

== Main Results

#thm-env("Theorem", "1", title: "Exact Minimum Losses for Nonnegative Tensor Rings")[
  Set $r = min(N, R)$. For any prescribed sequence of branch orientations, there exists a nonnegative tensor-ring network (with $|L| = d^2$) simultaneously attaining
  $ min E = N - r, quad min F = sum_(k = r + 1)^N w_k^2, $
  where $E$ is the number of exact entrywise mismatches and $F = norm(T - Y)_F^2$. Retaining any $r$ largest-weight positive entries achieves both minima simultaneously.
]

Although every Hamming-optimal ($L_0$) output for unit weights is automatically Frobenius-optimal ($L_2$), the converse fails whenever ties occur. On the BAL four-camera benchmark (cameras $9, 12, 14, 15$, $d = 34$, area threshold $5" px"^2$), Lean's kernel computes $N = 1\,333\,922$ unit-weight valid matches directly from the $408$ integer observations. Fixing the standard horizontal-plus-vertical package ($m = 2$, $R = 2\,312$), both global minima equal $1\,331\,610$, and the separation between $F$-optimality and $E$-optimality exhibits an exact phase transition in the strong-bond size $|L|$ (Table 1).

#figure(
  booktable(
    columns: (1.25fr, 3.15fr),
    align: (left, left),
    ([Strong-bond size $|L|$], [Exact behavior when enforcing global $F = 1\,331\,610$]),
    [$|L| <= 33$], [Unreachable: no nonnegative network achieves $F = 1\,331\,610$.],
    [$|L| = 34$], [Attainable, and *every* minimizer must simultaneously satisfy $E = 1\,331\,610$.],
    [$|L| >= 35$], [Both simultaneous optimality and separation occur; the first strictly larger mismatch count is exactly $E = 1\,331\,613$ ($+3$; $+1$ and $+2$ are impossible).],
    [Standard $|L| = 1\,156$], [Both levels are attainable; for every $0 < x < 1$, there exists a second-level solution outputting $x$ at the designated match $(0, 0, 0, 0)$.],
  ),
  caption: [Exact strong-bond phase transition on the BAL instance ($N = 1\,333\,922$, $R = 2\,312$, prescribed $H ⊕ V$).],
)

#leanref("ATG.optimal_nonnegative · ATG.Survey.package_winners · ATG.Survey.package_first_two · ATG.Survey.standard_package")

// =========================================================================
// Section 2: Cross Queries and Hamming-Optimal Classification
// =========================================================================

= Cross Queries and Classification of Hamming-Optimal Outputs

== Explicit $0$-$1$ Packing Construction

Given any subset $S subset.eq U$ with $|S| <= R$, map $S$ injectively into the $R$ weak-bond slots $(r, i, j)$ and let both strong edges carry the full weak-bond pair $(i, j)$ ($|L| = d^2$). For a horizontal branch, sites $A, B$ verify the first and second coordinates against their incident weak edges while $C, D$ verify in reverse order, forcing both strong edges to carry $(i, j)$. Unassigned slots output $0$; assigned slots output the standard basis vectors of $P_p$ with weight $w_p$ absorbed at site $A$. For a prescribed vertical branch, site $D$ checks the second coordinate of the first strong edge and $B$ checks the first coordinate of the second strong edge. The resulting network evaluates precisely to the truncated tensor $T_S$.

== Uniqueness of Cross Queries and the Collision Bound

Each product term $V$ carries an orientation $h in {H, V}$. For any ordered pair $(p, q) in I^4 times I^4$, define the *cross queries*
$ X_H (p, q) = (A_p, B_p, C_q, D_q), quad X_V (p, q) = (A_p, B_q, C_q, D_p). $

#thm-env("Lemma", "2.1", title: "Cross-Query Identification and Product Identity")[
  If $X_h (p, q) = X_(h') (u, v)$, then $p = u$ and $q = v$ (even when $h != h'$). In particular, $X_h (p, q)$ is inconsistent—and hence has target value $0$—whenever $p != q$. Moreover, every product term $V$ of orientation $h$ satisfies
  $ V(P_p) V(P_q) = V(X_h (p, q)) V(X_h (q, p)). $
]

#proof[
  When $h = h'$, any pair of adjacent local readings recovers all four label coordinates uniquely. When $h = H$ and $h' = V$, equating $A_p = A_u$ and $D_q = D_u$ forces $p, q$ to agree in $(b, c)$, while $B_p = B_v$ and $C_q = C_v$ forces agreement in $(a, j)$; hence $p = q = u = v$. The product identity is immediate from the two-factor structure of $V$.
]

#thm-env("Theorem", "2", title: "Excess-Hit Collision Bound and Hamming Optimality")[
  Let $Y = sum_(i=1)^R V_i$ satisfy the no-cancellation property (whenever $V_i$ is nonzero at a query, $Y$ is nonzero there; automatic for nonnegative decompositions). Let $k$ be the number of labels in $U$ where $Y(P_p) != 0$ and let $B$ be the number of queries where $Y != 0$ yet $Y != T$, so $E = N - k + B$. Then
  $ B >= 2 max(0, k - R), quad E >= N - r + abs(k - r), quad B <= 2 (E - (N - r)). $
  Consequently, $E = N - r$ if and only if $k = r$ and $B = 0$, i.e., $Y = T_S$ for some $S subset.eq U$ of size $r$. When $|L| >= d^2$, there are exactly $binom(N, r)$ Hamming-optimal valid outputs.
]

#proof[
  Assign each hit label $p in U$ to a term $V_i$ with $V_i(P_p) != 0$, group hits by term, and pick one representative per nonempty group (at most $R$ representatives). For each non-representative $p$ and its group representative $q != p$, Lemma 2.1 forces both $X_h (p, q)$ and $X_h (q, p)$ to be nonzero in $V_i$ and hence false positives in $Y$. Because representatives and non-representatives are disjoint and Lemma 2.1 guarantees injectivity of ordered pairs into queries, all $2 max(0, k - R)$ false positives are distinct, giving $B >= 2 max(0, k - R)$.

  If $k <= r$, then $E - (N - r) = r - k + B >= abs(k - r)$ and $B <= E - (N - r)$. If $k > r$, then necessarily $r = R$ and $B >= 2(k - r)$, so $E - (N - r) = B - (k - r) >= B / 2 >= k - r$. Equality forces $k = r$ and $B = 0$, i.e., $Y = T_S$. Distinct subsets $S$ differ on their symmetric difference, yielding exactly $binom(N, r)$ outputs ($binom(1\,333\,922, 2\,312)$, a $7\,385$-digit integer, on the BAL sample).
]

#leanref("ATG.packing · ATG.cross_identifies · ATG.collision_bound · ATG.hamming_stability · ATG.hamming_optimal_iff · ATG.Mask.winners_iff · ATG.Mask.fixedWinners_eq")

// =========================================================================
// Section 3: Weighted Frobenius Lower Bound and Sharp Stability
// =========================================================================

= Weighted Squared Frobenius Lower Bound and Sharp Stability

== Diagonal Scaling Test and Exact Lower Bound

Let each $V_i$ be entrywise nonnegative, $Y = sum_(i=1)^R V_i$, and $y_p = Y(P_p)$ for all $p in I^4$. For any scaling weights $0 <= s_p <= 1$, let $D_s$ multiply each consistent query $P_p$ by $s_p$ and leave all other queries unchanged. Define
$ ell_s (V) = sum_p s_p V(P_p), quad C_s (V) = norm(D_s V)_F^2. $

#thm-env("Theorem", "3", title: "Exact Weighted Squared Frobenius Lower Bound")[
  For every nonnegative weight vector $w$, every threshold $tau >= 0$, and every capacity-$R$ nonnegative network output $Y$ (with arbitrary finite $L$),
  $ F = norm(T - Y)_F^2 >= sum_(p in I^4) min(w_p^2, tau^2) - R tau^2. $
  Choosing $w_(R+1) <= tau <= w_R$ when $0 < R < N$ (and $tau = 0$ for $R >= N$, $tau >= w_1$ for $R = 0$) yields $F >= sum_(k = r + 1)^N w_k^2$, which is attained by $T_S$.
]

#proof[
  For a single term $V$ of orientation $h$, expanding $ell_s (V)^2$ gives the diagonal consistent-query part of $C_s (V)$ plus cross terms bounded via $0 <= s_p, s_q <= 1$ and Lemma 2.1 by
  $ 2 s_p s_q V(P_p) V(P_q) <= 2 V(X_h (p, q)) V(X_h (q, p)) <= V(X_h (p, q))^2 + V(X_h (q, p))^2. $
  As these off-diagonal queries are pairwise distinct with scaling $1$, we obtain $ell_s (V)^2 <= C_s (V)$. Nonnegativity implies $sum_(i=1)^R C_s (V_i) <= C_s (Y)$, and summing $(ell_s (V_i) - tau)^2 >= 0$ over $i = 1, dots, R$ yields $2 tau ell_s (Y) <= R tau^2 + C_s (Y)$.

  Now choose $s_p in [0, 1]$ so that $s_p y_p = min(y_p, tau)$ (taking $s_p = 1$ if $y_p = 0$). Writing $w = w_p, y = y_p, v = min(y, tau)$, elementary case analysis ($y >= tau$, or $y <= tau$ with $w <= tau$ vs. $w >= tau$) verifies
  $ min(w^2, tau^2) + v^2 <= (w - y)^2 + 2 tau v. $
  Summing over all $p in I^4$ and adding the squared output of $Y$ on all inconsistent queries (where $T = 0$) to both sides gives $sum_p min(w_p^2, tau^2) + C_s (Y) <= F + 2 tau ell_s (Y)$. Combining with $2 tau ell_s (Y) <= R tau^2 + C_s (Y)$ eliminates $C_s (Y)$.
]

#leanref("ATG.score_term · ATG.score_budget · ATG.clip_test · ATG.threshold_bound · ATG.Top.certificate · ATG.Top.attain · ATG.optimal_nonnegative")

== Sharp Stability and Uniqueness

Assume $0 < R < N$, let $S$ be a set of $R$ largest-weight labels, set $Z = T_S$, and denote the cutoff weights by $a = w_R >= b = w_(R+1) > 0$. For any feasible nonnegative network output $Y$, write $Delta = norm(T - Y)_F^2 - norm(T - Z)_F^2$ and $D = norm(Z - Y)_F^2$.

#thm-env("Theorem", "4", title: "Sharp Stability and Uniqueness Criterion")[
  Every feasible nonnegative network output $Y$ satisfies
  $ Delta >= (1 - b / a) D, $
  and the constant $1 - b/a$ is sharp. Consequently, the Frobenius-optimal output tensor is unique if and only if $a > b$.
]

#proof[
  Set $k = a / b >= 1$ and form the inflated target $W = Z + k(T - Z)$. Every weight in $S$ is at least $a$ while every weight outside $S$ is at most $k b = a$, so $S$ remains a top-$R$ set for $W$. By Theorem 3, $norm(W - Y)_F^2 - norm(W - Z)_F^2 >= 0$. Setting $e = Z - Y$ and $v = T - Z$ entrywise, the identity
  $ (e + k v)^2 - (k v)^2 = k ((e + v)^2 - v^2) - (k - 1) e^2 $
  sums to $k Delta - (k - 1) D >= 0$; dividing by $k > 0$ proves the bound (if $b = 0$, $Z = T$ and $Delta = D$ directly).

  For sharpness, pick $p in S$ with $w_p = a$ and $q in.not S$ with $w_q = b$, and transfer the output amplitude $a$ from $p$ to $q$. The resulting tensor is still realizable by a pure horizontal $R$-slot nonnegative network and yields $D = 2 a^2$, $Delta = a^2 + (a - b)^2 - b^2 = 2 a(a - b)$, achieving $Delta / D = 1 - b/a$. When $a = b$, $D > 0$ with $Delta = 0$ proves non-uniqueness; when $a > b$, $Delta = 0$ forces $D = 0$.
]

#remark[
  On the hand-checkable example $d = 2, m = 1, R = 4$ with weights $9, 7, 5, 4, 2, 1$ (minimum $F = 5$), shifting the fourth output $4$ onto the fifth label raises the loss to $21$, giving $Delta = 16, D = 32$, and $Delta / D = 1/2 = 1 - 2/4$.
]

#leanref("ATG.exists_cutoff · ATG.interpolate_energy · ATG.Cutoff.stability · ATG.Cutoff.sharp · ATG.Cutoff.constant_iff · ATG.Cutoff.unique_iff")

// =========================================================================
// Section 4: Continuous Counterexamples and Block-Decomposition Theorem
// =========================================================================

= Continuous Counterexamples and Block-Decomposition Structure

== A Continuous Family of Frobenius-Optimal Outputs at $+3$ Mismatches

For unit weights with $0 < R < N$, pick a retained match $p$ and an omitted match $q$. Replacing the $2 times 2$ horizontal block on $(P_p, P_q, X_H(p, q), X_H(q, p))$ from $mat(1, 0; 0, 0)$ to the rank-$1$ nonnegative outer product
$ mat(s^2, s t; s t, t^2) = mat(x, sqrt(x(1-x)); sqrt(x(1-x)), 1-x), quad s = sqrt(x), space t = sqrt(1-x), space 0 < x < 1, $
keeps all four queries valid (every local input comes from $p$ or $q$) and preserves the block squared error $(1 - x)^2 + x^2 + 2 x(1 - x) = 1$, while flipping $P_p, X_H(p, q), X_H(q, p)$ from exact matches to mismatches ($+3$ net errors).

This modification requires only *one* spare strong-bond state beyond the regular states, activated solely on $p$'s weak-bond pair. On the BAL sample, the four local exclusion tables accept every $(a, c)$ whenever $b = 0$ and $j in {0, 1, 2}$. Mapping $(u, v) |-> (v, 0, u, 0)$ on the horizontal branch and $(v, 0, u, 1)$ on the vertical branch needs only $34$ regular strong-bond states to achieve $F = E = 1\,331\,610$; adding one spare state at $p = (0, 0, 0, 0)$ mixed with $q = (0, 0, 0, 2)$ yields the full continuous curve at $|L| = 35$ with $F = 1\,331\,610$ and $E = 1\,331\,613$ (e.g., $s = 3/5, t = 4/5$ produces $9/25, 16/25, 12/25, 12/25$).

#leanref("ATG.Blend.mix_errors · ATG.Blend.mix_energy · ATG.Blend.directed_eval · ATG.Blend.panel_curve_in · ATG.Survey.tiles_clear · ATG.Survey.package_curve")

== Exact Characterization of Frobenius-Optimal Decompositions

#thm-env("Theorem", "5", title: "Block-Decomposition Theorem for Frobenius-Optimal Solutions")[
  Assume $0 < R < N$ and set $tau = w_R > 0$. A capacity-$R$ nonnegative decomposition $Y = sum_(i=1)^R V_i$ achieves the global minimum $F_* = sum_p min(w_p^2, tau^2) - R tau^2$ if and only if, writing $S_i = {p in I^4 : V_i(P_p) > 0}$, all of the following hold:
  1. The sets $S_1, dots, S_R$ are nonempty and pairwise disjoint, and each $V_i$ is supported precisely on its cross-query grid ${X_(h_i)(p, q) : p, q in S_i}$;
  2. Every label with $w_p > tau$ forms a singleton block with $y_p = w_p$, and every label with $w_p < tau$ satisfies $y_p = 0$;
  3. Every singleton block $S_i = {p}$ satisfies $y_p = w_p$, while every multi-label block ($|S_i| >= 2$) lies entirely in the tie layer ${p : w_p = tau}$ and obeys
  $ sum_(p in S_i) y_p = tau, quad Y(X_(h_i)(p, q)) = sqrt(y_p y_q) quad (forall p, q in S_i). $
]

#proof[
  Fix strictly positive target-determined scalings $s_p = tau / w_p$ for $w_p > tau$ and $s_p = 1$ for $w_p <= tau$, and set $m_(i p) = s_p V_i(P_p)$. Subtracting $F_*$ from $F$ decomposes the excess loss into four nonnegative sums:
  $ F - F_* = sum_p phi_p(y_p) + sum_(i=1)^R (ell_s (V_i) - tau)^2 + sum_(i=1)^R (C_s (V_i) - ell_s (V_i)^2) + (C_s (Y) - sum_(i=1)^R C_s (V_i)), $
  where $phi_p(y) = (1 - (tau / w_p)^2)(w_p - y)^2$ for $w_p > tau$ and $2(tau - w_p) y$ for $w_p <= tau$.

  Vanishing of $F - F_*$ forces all four sums to vanish simultaneously. The first sum forces $y_p = w_p$ for $w_p > tau$ and $y_p = 0$ for $w_p < tau$. The fourth sum (since $s_p > 0$ and terms are nonnegative) vanishes iff distinct $V_i$ have disjoint supports, making the $S_i$ pairwise disjoint. The second sum forces $ell_s (V_i) = sum_(p in S_i) m_(i p) = tau > 0$, so every $S_i$ is nonempty (and any heavy label $w_p > tau$ already contributes full mass $m_(i p) = tau$, forcing a singleton block). The third sum forces equality throughout Theorem 3's term bound: $V_i$ vanishes outside $X_(h_i)(S_i times S_i)$, and for distinct $p, q in S_i$ the chain $2 m_(i p) m_(i q) <= 2 u v <= u^2 + v^2$ forces $u = v = sqrt(y_p y_q)$ with $w_p = w_q = tau$. Conversely, conditions 1–3 zero all four sums.
]

#leanref("ATG.split_gap · ATG.score_eq_iff_grid · ATG.exclusive_iff · ATG.Top.equality_iff · ATG.Tight.support · ATG.Tight.single · ATG.Tight.split · ATG.Tight.patch")

// =========================================================================
// Section 5: Integer Reachability, Extremes, and Strong-Bond Thresholds
// =========================================================================

= Integer Reachability, Error Extremes, and Strong-Bond Thresholds

== The $+3$ Error Gap and Exact Strong-Bond Threshold

Under unit weights, set $n_i = |S_i| >= 1$, $e_i = n_i - 1 >= 0$, and $k = sum_(i=1)^R n_i$. By Theorem 5, singleton blocks incur $0$ mismatches while each block of size $n_i >= 2$ incurs $n_i^2$ mismatches ($n_i$ diagonal values strictly in $(0, 1)$ plus $n_i(n_i - 1)$ off-diagonal false positives). Including the $N - k$ missed positive entries gives
$ E = N - k + sum_(i : n_i >= 2) n_i^2 = N - R + sum_(i=1)^R g(e_i), $
where
$ g(0) = 0, quad g(e) = e^2 + e + 1 = 3 e + (e - 1)^2 quad (e >= 1). $
Thus any Frobenius-optimal solution that fails to minimize $E$ must incur at least $g(1) = 3$ extra mismatches; $+1$ and $+2$ are impossible, and $+3$ arises uniquely from one size-$2$ block and $R - 1$ singletons.

#thm-env("Theorem", "6", title: "Exact Strong-Bond Capacity Threshold")[
  Suppose an $m$-branch nonnegative network ($m >= 1$, arbitrary orientations) with $l = |L|$ states per strong edge attains the global minimum squared error $F_*$ with $k$ nonzero positive hits. Then
  $ m d^2 = R <= k <= m l^2. $
  Hence $F_*$ requires $l >= d$, and any $L_2 slash L_0$ separation ($k > R$) requires $l >= d + 1$.
]

#proof[
  Re-indexing the sum of each branch by its *strong-bond* pair $(k', l') in L^2$ yields $l^2$ nonnegative product terms per branch with *swapped* cut orientation: e.g., for a horizontal branch,
  $ (sum_(i in I) A'(A, i, k') D'(D, l', i)) (sum_(j in I) C'(C, j, l') B'(B, k', j)), $
  which splits across $A D | B C$ instead of $A B | C D$. Suppose one such re-indexed term were nonzero at two distinct consistent queries $P_p, P_q$. By Lemma 2.1 and nonnegativity, the branch would be nonzero at the swapped-orientation cross query $X_(overline(h))(p, q)$. Yet by Theorem 5, every nonzero query of that branch lies on its original-orientation cross-query grid $X_h$, contradicting Lemma 2.1's disjointness of $X_h$ and $X_(overline(h))$ for $p != q$. Thus each of the $m l^2$ re-indexed terms hits at most one positive entry, giving $R <= k <= m l^2$.
]

Combined with Section 4.1's $34$-state and $35$-state constructions on the BAL dataset, Theorem 6 establishes the exact $33 / 34 / 35$ threshold of Table 1.

#leanref("ATG.Tight.error_count · ATG.Tight.address_bound · ATG.Mask.capacity · ATG.Survey.package_joint · ATG.Survey.separation_iff · ATG.Survey.package_first_two")

== Complete Integer Reachability and Exact Extremes

#thm-env("Theorem", "7", title: "Complete Characterization of Attainable (k, E) Pairs")[
  For unit weights with arbitrary local masking and $R <= N$, there exists a nonnegative network (with arbitrary finite strong-bond set $L$) achieving $F = N - R$, $k$ hits, and $E$ mismatches if and only if there exist nonnegative integers $e_1, dots, e_R$ such that
  $ k = R + sum_(i=1)^R e_i <= N, quad E = N - R + sum_(i=1)^R g(e_i). $
  For sufficiency, $|L| = d^4$ states per strong edge suffice under any prescribed branch orientations.
]

#proof[
  Necessity follows from Theorem 5 and the error-count formula above. For sufficiency, index slots by $z = (r, i, j)$, pick $k$ valid positive entries partitioned into disjoint sets $S_z$ of sizes $n_z = e_z + 1$, and set $f_z (p) = 1 / sqrt(n_z)$ for $p in S_z$ and $0$ otherwise. Let each strong edge transmit a full label $p, q in I^4$ ($d^4$ states). Writing $f_(i j) = f_(r, i, j)$ on a fixed horizontal branch $r$, define
  $ A'(A, i, p) &= bold(1)[A = A_p] bold(1)[exists j', f_(i j')(p) > 0], & B'(B, p, j) &= bold(1)[B = B_p] sum_(i') f_(i' j)(p), \
    C'(C, j, q) &= bold(1)[C = C_q] bold(1)[exists i', f_(i' j)(q) > 0], & D'(D, q, i) &= bold(1)[D = D_q] sum_(j') f_(i j')(q). $
  Because each label $p$ is supported in at most one slot, $A' B'$ collapses identically to $bold(1)[A = A_p] bold(1)[B = B_p] f_(i j)(p)$, and $C' D'$ collapses symmetrically. Summing over strong-bond states $(p, q)$ realizes every block $f_z (p) f_z (q)$ cleanly (with $B$ and $D$ swapped on vertical branches), satisfying all equality conditions of Theorem 5.
]

#thm-env("Corollary", "5.1", title: "Extremes at Fixed k and Global Maximum Mismatches")[
  Let $0 < R <= k <= N$, set $D = N - R$ and $u = k - R = R a + b$ ($0 <= b < R$), and let $delta(a) = g(a + 1) - g(a)$ ($delta(0) = 3$, $delta(a) = 2 a + 2$ for $a >= 1$). Among Frobenius-optimal nonnegative networks with $k$ hits, the exact minimum and maximum attainable mismatch counts are
  $ E_"min"(k) = D + R g(a) + b delta(a), quad E_"max"(k) = D + g(u). $
  When $R < N$, the global maximum mismatch count is attained at $k = N$ and equals $D + g(D) = (D + 1)^2$.
]

#proof[
  Strict increase of $delta(a)$ yields the discrete supporting tangent $g(t) >= g(a) + (t - a) delta(a)$ (with equality at $t in {a, a + 1}$), giving $E_"min"(k)$ by balancing extras evenly across slots. Superadditivity $g(v + w) - g(v) - g(w) = 2 v w - 1 > 0$ for $v, w >= 1$ gives $E_"max"(k) = D + g(u)$ by concentrating all extras into one slot. Monotonicity of $g$ places the global maximum at $u = D$, yielding $D + D^2 + D + 1 = (D + 1)^2$.
]

On the BAL instance ($N = 1\,333\,922, R = 2\,312, D = 1\,331\,610$), requiring every true match to receive a nonzero reading ($k = N$) gives minimum mismatch count *$769\,614\,242$* ($102$ blocks of size $576$ and $2\,210$ blocks of size $577$) and global maximum mismatch count *$1\,773\,187\,855\,321$* ($2\,311$ singletons and one block of size $1\,331\,611$), both realized at $|L| = 34^4 = 1\,336\,336$ and remaining valid bounds at $|L| = 1\,156$.

#leanref("ATG.Patch.allocate · ATG.Mask.realize_levels · ATG.Mask.level_iff · ATG.penalty_tangent · ATG.Mask.level_extremes · ATG.Survey.large_package_all_hits")

// =========================================================================
// Section 6: Formalized Signed Lower Bounds and Strict d+1 Bound
// =========================================================================

= Formalized Signed Lower Bounds and Exact Strict $d + 1$ Theorem

The Lean 4 library also formalizes the signed arbitrary-field lower bounds from Paper I—polynomial zero-set closure shift bounds and the exact unfiltered $d + 1$ branch bound—using clean deterministic proofs tailored to Mathlib.

#thm-env("Theorem", "8", title: "Formalized Signed Bounds Over Arbitrary Fields")[
  1. (*Polynomial zero-set closure bounds*) Over any field, any tensor in the polynomial zero-set closure of sums of $R$ two-cut product terms incurs at least $sum_t max(0, N_t - R) >= max(0, N - d R)$ exact mismatches; over $RR$ or $CC$ (unit-modulus weights), the squared Frobenius error obeys the same bound ($>= 1\,255\,314$ on BAL).
  2. (*Strict exact $d + 1$ bound*) For $d >= 2$, unfiltered unit weights, and any field $K$ (including $FF_2$), exact representation of $Y_d$ requires strictly more than $d^3$ two-cut product terms, hence at least $d + 1$ ring branches.
]

#proof[
  *Part 1.* For any $Y$ with contracted rank $s > R$ under shift $t$, choose constant invertible $V, W$ making the top-left $s times s$ block of $V M_Y W$ the identity; taking the determinant of that block as a polynomial in $Y$'s entries vanishes on all rank-$<= R$ points and evaluates to $1$ at $Y$, excluding $Y$ from the polynomial zero-set closure. For the Frobenius bound without probability spaces, apply the parallelogram law $norm(u + v)^2 + norm(u - v)^2 = 2(norm(u)^2 + norm(v)^2)$ sequentially over $A$- and $C$-coordinates to choose deterministic $plus.minus 1$ signs without increasing shift residual energy, then apply Bessel's inequality rowwise to an orthonormal basis of the approximation's kernel (dimension $>= max(0, N_t - R)$) on the active principal submatrix.

  *Part 2.* Suppose for contradiction that $n = d^3$ terms suffice over $K$. Embed into the rational function field $K(X)$ with independent indeterminates $X_A$ (handling finite fields uniformly). Taking $t = 0, x = X$ and dividing row $(a, c, u)$ by $X_(u, c, u)$ yields block matrices $M(z)_(a, c)[u, v] = (X_(v, c, u) / X_(u, c, u)) z_(a, v, u)$, equal to $I_n$ at $z_0(a, v, u) = bold(1)[u = v]$. Factoring $M(z) = L(z) R(z)$ into $n times n$ matrices, the horizontal columns of $L$ and vertical rows of $R$ are independent of $z$. Letting $W$ be the kernel of all vertical rows of $R(z_0)$, every horizontal column lies in $W$ and $M(z) W subset.eq W$ for all $z$. Taking $z = e_(a, v, u)$ gives operators $S_(u v)$ whose composition $Q = S_(u v) S_(v u)$ ($v != u$) multiplies block $c$ in slice $a$ by $lambda_c = (X_(v, c, u) X_(u, c, v)) / (X_(u, c, u) X_(v, c, v))$, which are nonzero and pairwise distinct (clearing denominators and setting one leading variable to $0$ and others to $1$ gives $0 = 1$). Applying $S_(u u)$, $product_(c' != c) (Q - lambda_(c') I)$, and $S_(b u)$ isolates every basis vector of any block touched by $W$, proving *block separation*: if any horizontal column touches a block, every vertical row vanishes on that block. Finally, indexing rows and columns by all $d^4$ labels $p, q in I^4$ and selecting $X_H(p, q)$ when $q$'s block is touched by horizontal columns and $X_V(p, q)$ otherwise factors the $d^4 times d^4$ identity matrix through the $n = d^3$ term index, contradicting $d >= 2$.
]

#leanref("ATG.closed_rank · ATG.border_hamming · ATG.kernel_energy · ATG.border_frobenius · ATG.generic_sep · ATG.isolate · ATG.block_separation · ATG.saturation_forces_full · ATG.strict_cost · ATG.strict_ring · ATG.binary34")

// =========================================================================
// Section 7: BAL Kernel Verification and Audit Boundary
// =========================================================================

= BAL Kernel Verification and Formalization Boundary

From the Washington BAL Ladybug file `problem-49-7776-pre.txt.bz2`, `audit_bal.py` enumerates all $211\,876$ four-camera tuples, selecting cameras $9, 12, 14, 15$ (strictly three-view group sizes $95, 34, 36, 109$), and `make_survey.py` converts the first $34$ tracks per group ($408$ pixel observations) via exact decimal shifting ($+500$, scaled by $10^8$) into `ATG/Coordinates.lean`. Inside Lean's kernel, `decide +kernel` directly recomputes all $4 times 34^3 = 157\,216$ integer determinant area tests $|det(Q - P, R - P)| < 2 times 5 times (10^8)^2$ (retaining equality) and proves deduplicated union counts without external assumptions (Table 2).

#figure(
  booktable(
    columns: (1.4fr, 1.8fr, 1.35fr),
    align: (left, left, left),
    ([Kernel-checked quantity], [Exact result], [Lean module / theorem]),
    [Per-camera rejected triples], [$15, 10, 30, 17$ triples respectively], [`ATG/Cameras.lean`],
    [Deduplicated union excluded], [$2\,414$ distinct quadruples], [`ATG/Tally.lean`],
    [Surviving valid true matches], [$34^4 - 2\,414 = 1\,333\,922$], [`ATG.Survey.count`],
    [Exact nonnegative branches], [$1\,154$ masked, $1\,156$ unmasked], [`ATG.Survey.nonneg_exact`],
  ),
  caption: [Summary of kernel-checked BAL dataset quantities in Lean 4.],
)

*Audit summary and scope boundary.* On December 22, 2026, the full library (`lean/`) passed end-to-end verification under Lean 4.36.0 (`611c117`) and Mathlib 4 (`fc4f59e`): $70$ modules, $5\,955$ lines, $336$ named theorems compiled with `-DwarningAsError=true`; $0$ occurrences of `sorry`, `admit`, `native_decide`, or custom `axiom`; only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`); offline replay of the $197" MB"$ proof export through `leanchecker` and `leanchecker-paranoid`; and module-by-module verification of $958$ declarations by Lean4Lean (`d0d21c1`) (full logs in `lean/logs/verification.json` and theorem index in `lean/THEOREMS.md`).

File downloading, BAL parsing, and CSV conversion remain outside Lean and are checked by Python SHA-256 scripts. Furthermore, the Lean library does *not* formalize Paper I's valuation-ring border partition rank for general bipartite graphs (only the exact $d + 1$ bound and closure $d$ bound are formalized here), the Euclidean/CAT(0) spectral extrema and asymptotic joint conversion (Paper I Theorems 3–5), or the dual-error kernel-budget refinement (Paper I Theorem 6), nor does it assume any result from OpenAI preprints [1, 2] as an axiom.

// =========================================================================
// References
// =========================================================================

#v(1.2em)
#block(breakable: false, sticky: true, below: 0.65em)[
  #set par(first-line-indent: 0pt)
  #text(size: 12pt, weight: "bold", fill: ink)[References]
]

#let bib-item(num, body) = block(below: 0.5em, breakable: false)[
  #set par(first-line-indent: 0pt, leading: 0.62em)
  #set text(size: 9.2pt)
  #grid(
    columns: (2.2em, 1fr),
    align: (left, left),
    [[#num]], body,
  )
]

#bib-item("1")[OpenAI, #link("https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf")[_Euclidean geometry in the asymptotic spectrum of tensors_], Preprint, Nov. 24, 2026. (Research background; no theorem from this preprint is axiomatized in the Lean 4 library.)]
#bib-item("2")[OpenAI, #link("https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf")[_Arithmetic tensor geometry_], Preprint, Dec. 11, 2026. (Research background; no theorem from this preprint is axiomatized in the Lean 4 library.)]
#bib-item("3")[S. Agarwal, N. Snavely, S. M. Seitz, and R. Szeliski, #link("https://grail.cs.washington.edu/projects/bal/")[_Bundle Adjustment in the Large_], ECCV 2010. (Ladybug dataset `problem-49-7776-pre.txt.bz2`.)]
#bib-item("4")[M. Carneiro et al., #link("https://github.com/digama0/lean4lean")[_Lean4Lean: Towards a Verified Typechecker for Lean, in Lean_], commit `d0d21c1`.]
