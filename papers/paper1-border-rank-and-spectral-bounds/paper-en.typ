// =========================================================================
// Paper I (English): Two-Cut Border Partition Rank, Spectral Bounds, and
// Asymptotic Joint Conversion for Four-View Consistency Tensors
// Classic AMS-style academic typography (New Computer Modern, monochrome)
// =========================================================================

#let ink = rgb("#141414")
#let muted = rgb("#555555")
#let rule-color = rgb("#b8b8b8")
#let accent-bar = rgb("#2b2b2b")
#let subtle-bg = rgb("#f6f6f7")

#let body-font = "New Computer Modern"
#let math-font = "New Computer Modern Math"

#set document(
  title: "Two-Cut Border Partition Rank, Spectral Bounds, and Asymptotic Joint Conversion for Four-View Consistency Tensors",
  date: datetime(year: 2026, month: 12, day: 20),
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
        [_Two-Cut Border Partition Rank, Spectral Bounds, and Asymptotic Joint Conversion_ #h(1fr) #counter(page).display()],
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
#show math.equation.where(block: true): set block(above: 0.75em, below: 0.75em)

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
    Two-Cut Border Partition Rank, Spectral Bounds, and\ Asymptotic Joint Conversion for Four-View Consistency Tensors
  ]
  #v(7pt)
  #text(size: 9.5pt, fill: muted)[
    Research Preprint · December 20, 2026 · Accompanying code and verification scripts available in repository
  ]
]

#v(8pt)
#line(length: 100%, stroke: 0.5pt + rule-color)
#v(6pt)

#block(inset: (x: 10pt))[
  #set par(first-line-indent: 0pt, leading: 0.62em)
  #set text(size: 9.3pt)
  *Abstract.* #h(0.4em)
  We study single-copy obstructions and asymptotic multi-copy conversion for the four-view consistency tensor $Y_d$ relative to asymmetric tensor-ring direct-sum resources $S_d = H_d ⊕ V_d$. Although the sum of two complementary asymmetric rings satisfies all seven standard bipartition flattening-rank budgets, its single-copy and asymptotic expressive powers exhibit a sharp separation. On the single-copy side, we first introduce a shift-indexed diagonal contraction that simultaneously controls both cuts $A B | C D$ and $A D | B C$, yielding exact error-count and squared Frobenius lower bounds under arbitrary local masking. We then generalize $Y_d$ to a family of block tensors $T_G$ indexed by arbitrary nonempty finite simple bipartite graphs $G$ and prove, via valuation-ring lifts, subspace invariance, and a separation-of-variables rigidity lemma, that the two-cut border partition rank satisfies $underline(rho)(T_G) > q |G|$ over any field (including characteristic $2$); in particular, unfiltered $Y_d$ requires at least $d + 1$ branches even in the Zariski closure ($35$ branches for $d = 34$). On the asymptotic side, we compute the exact supremum of the ratio $Phi(Y_d)/Phi(S_d)$ over all Euclidean mean-width spectral points in arbitrary dimension, obtaining $max{d^(sqrt(2)-1)/2, d^2/(d^2+1)}$: the unit square is optimal for $d >= 5$, whereas a degenerate placement of two coinciding pairs is strictly stronger for $d in {2, 3, 4}$. Using the CAT(0) curvature of general spectral spaces and Strassen's strict spectral comparison theorem, we extend the upper bound to all ordinary spectral points as $max{d^(6sqrt(2)-8)/2, d^2/(d^2+1)}$. Consequently, at $d = 4$, a single package cannot produce $Y_4$ even by border degeneration ($S_4 succ.eq.not Y_4$), yet $S_4^(⊗ n) succ.eq Y_4^(⊗ n)$ holds exactly for all sufficiently large $n$; at $d = 34$, $1$ or $2$ packages fail at every tensor power, whereas $3$ packages succeed for all sufficiently large powers. Finally, we tighten the dual-error minor bound of arithmetic tensor geometry by accounting for the Frobenius budget consumed on the kernel space, and establish a sharp single-block border-rank bound in the appendix.

  #v(5pt)
  *Keywords:* Partition rank; Border rank; Tensor rings; Strassen's asymptotic spectrum; CAT(0) spaces; Arithmetic tensor geometry.
]

#v(6pt)
#line(length: 100%, stroke: 0.5pt + rule-color)
#v(6pt)

// =========================================================================
// Section 1: Introduction and Main Results
// =========================================================================

= Introduction and Main Results

A recurring question in multiview geometry and tensor-network complexity is whether higher-order shared constraints among multiple sites can be represented losslessly by low-dimensional pairwise links and their finite direct sums. The standard obstruction test checks matrix flattening ranks across every bipartition of the sites (cut ranks). However, when a model sums tensor networks of complementary orientations, different branches can compensate for each other's weak cuts so that every individual bipartition budget is satisfied, masking a genuine global bottleneck.

Recent preprints by OpenAI [1, 2] develop Euclidean mean-width spectral points and arithmetic dual-error minor estimates within Strassen's asymptotic spectrum framework. Taking the four-view tie-point consistency tensor $Y_d$ as a concrete testbed, we examine how tight these spectral tools are on fixed-topology tensor-ring resources and compare them against elementary contractions and algebraic-geometric border-rank arguments. Rather than revealing a mere looseness in the spectral estimates, the wide gap between our single-copy lower bound and the spectral upper bound exposes a genuine separation between *single-copy* (even border) restriction and *multi-copy joint conversion*.

== Model and Notation

Arrange four sites $A, B, C, D$ cyclically and fix an alphabet size $d >= 2$, writing $[d] = {0, 1, dots, d-1}$. Consider four independent label variables $a, b, c, j in [d]$, absent at $A, B, C, D$ respectively and required to agree across the remaining three sites. Using standard basis vectors $e$, the four-view consistency tensor is
$ Y_d = sum_(a, b, c, j in [d]) e_(b c j) ⊗ e_(a c j) ⊗ e_(a b j) ⊗ e_(a b c). $

As our network resource, consider four-edge cyclic tensor rings whose edges carry identity channels between adjacent sites. Ordering edges as $A B, B C, C D, D A$, define the *horizontal ring* $H_d = (d^2, d, d^2, d)$ and the *vertical ring* $V_d = (d, d^2, d, d^2)$. Incident indices at each site are grouped into a single local vector space, and arbitrary local linear maps are permitted at the four sites. We write $X succ.eq Y$ if $Y$ is a *restriction* of $X$, i.e., obtainable from $X$ by a tensor product of four local linear maps.

Let $S_d = H_d ⊕ V_d$ denote one *resource package* consisting of one horizontal and one vertical branch, and write $k S_d$ for the direct sum of $k$ packages. Mapping the direct-sum summands into a common output space corresponds precisely to summing the outputs of individual branches. Tensor powers $X^(⊗ n)$ merge indices sitewise, allowing joint linear operations across all $n$ copies at each site.

== Summary of Results

Table 1 summarizes our main results across single-copy obstructions, spectral extrema, asymptotic joint conversion, and dual-error arithmetic bounds.

#figure(
  booktable(
    columns: (1.25fr, 3.15fr),
    align: (left, left),
    ([Topic], [Main Result]),
    [Single-copy border rank\ #text(size: 8.8pt, fill: muted)[(Theorem 2)]],
    [Unfiltered $Y_d$ requires at least $d + 1$ branches over any field, even in the Zariski closure over the algebraic closure ($>= 35$ branches for $d = 34$). This follows from the general bipartite-graph block tensor bound $underline(rho)(T_G) > q |G|$.],
    [Local masking & errors\ #text(size: 8.8pt, fill: muted)[(Theorem 1)]],
    [After arbitrary local masking leaving $N$ positive entries, any model with two-cut border rank budget $R$ makes at least $max(0, N - d R)$ exact mismatches on the valid domain; over $RR$ or $CC$, the squared Frobenius error obeys the same bound. For the $d = 34$ BAL instance ($N = 1\,333\,922$), two branches incur at least $1\,255\,314$ errors.],
    [Nonnegative tables\ #text(size: 8.8pt, fill: muted)[(Proposition 2.1)]],
    [When local factor tables are restricted to be nonnegative, the exact minimum branch count is $d^2$ unfiltered ($1\,156$ for $d = 34$) and $ceil(N / d^2)$ with local masking.],
    [Euclidean spectrum\ #text(size: 8.8pt, fill: muted)[(Theorem 3)]],
    [Over all Euclidean dimensions and placements, $sup Phi(Y_d)/Phi(S_d) = max{d^(sqrt(2)-1)/2, d^2/(d^2+1)}$. The square is optimal for $d >= 5$, whereas two coinciding pairs dominate for $d in {2, 3, 4}$.],
    [All spectral points &\ joint coding #text(size: 8.8pt, fill: muted)[(Thms. 4–5)]],
    [For every ordinary spectral point over any field, $Phi(Y_d)/Phi(S_d) <= max{d^(6sqrt(2)-8)/2, d^2/(d^2+1)}$. Hence at $d = 4$, $S_4 succ.eq.not Y_4$ even in the limit, yet $S_4^(⊗ n) succ.eq Y_4^(⊗ n)$ holds for all large $n$; at $d = 34$, $1$ or $2$ packages fail at every power while $3$ packages succeed for all large powers.],
    [Dual-error refinement\ #text(size: 8.8pt, fill: muted)[(Theorem 6)]],
    [Accounting for the Frobenius budget spent on the kernel tightens Theorem 2.1 of [2]. At $d = 34, b = 1, q = 8, epsilon = 1/2$, the branch lower bound improves from $21$ to $23$.],
  ),
  caption: [Overview of main results.],
)

*Dependency structure and organization.* We separate self-contained proofs from results conditional on external preprints. Sections 2, 3, 6, and Appendix A are completely self-contained and do not rely on [1, 2]. Sections 4 and 5 build upon the Euclidean spectrum, CAT(0) curvature theorem, and Strassen strict spectral comparison stated in [1], as well as the asymptotic arithmetic corollary in [2]. Section 7 documents the computational verification scope and open problems. This manuscript is a research preprint awaiting peer review and full Lean formalization (the companion Lean 4 repository in this project formalizes the exact single-copy bounds and develops a complete nonnegative optimization theory).

// =========================================================================
// Section 2: Shift Contraction and Two-Cut Error Bounds
// =========================================================================

= Shift Contraction and Two-Cut Error Bounds

== Two-Cut Partition Rank and the Failure of Seven Flattening Checks

For a four-order tensor $T$, define its *two-cut partition rank* $rho(T)$ as the minimum sum $r + s$ over decompositions $T = P + Q$ with $"rank"_(A B | C D)(P) <= r$ and $"rank"_(A D | B C)(Q) <= s$:
$ rho(T) = min { "rank"_(A B | C D)(P) + "rank"_(A D | B C)(Q) : T = P + Q }. $
Its *two-cut border partition rank* $underline(rho)(T)$ is the smallest integer $R$ such that $T$ lies in the Zariski closure of ${P + Q : "rank"_(A B | C D)(P) + "rank"_(A D | B C)(Q) <= R}$ over an algebraic closure of the base field.

Across the cut $A B | C D$, a horizontal ring $H_d = (d^2, d, d^2, d)$ severs only its two weak edges $B C$ and $D A$, so its flattening rank is at most $d^2$. Symmetrically, $V_d$ has $A D | B C$ flattening rank at most $d^2$. Since local linear maps never increase flattening ranks, any sum $Z$ of $m$ branches (horizontal or vertical in any mixture) satisfies $rho(Z) <= m d^2$. Applying local masks at the four sites corresponds to multiplying by local diagonal matrices and preserves this bound.

Checking the seven nontrivial bipartition flattenings individually misses the obstruction altogether. For unfiltered $Y_d$, all four $1:3$ cuts have flattening rank $d^3$ and all three $2:2$ cuts have flattening rank $d^4$. For the two-branch package $S_d = H_d ⊕ V_d$, every $1:3$ cut has capacity $d^3 + d^3 = 2 d^3 >= d^3$; the contiguous $2:2$ cuts $A B | C D$ and $A D | B C$ have capacities $d^2 + d^4$ and $d^4 + d^2$, both exceeding $d^4$; and the diagonal cut $A C | B D$ has capacity $2 d^6 >= d^4$. Every single cut-rank check passes.

== Simultaneous Contraction Across Both Cuts

To control both cuts at once, contract the opposite sites $A$ and $C$ with test vectors $x$ and $z$, yielding a matrix $M_T(x, z)$ with rows indexed by $B$ and columns by $D$. Any rank-$1$ term $P_(A B) ⊗ Q_(C D)$ contracts to an outer product of a $B$-vector and a $D$-vector (rank $<= 1$); similarly, any $A D | B C$ rank-$1$ term contracts to a matrix of rank $<= 1$. By subadditivity of matrix rank,
$ "rank"(M_T(x, z)) <= rho(T) $
for all $x, z$. Because $"rank" <= R$ is cut out by the vanishing of $(R + 1) times (R + 1)$ minors, the same inequality holds on the Zariski closure: $"rank"(M_T(x, z)) <= underline(rho)(T)$.

Identify $[d]$ with $ZZ / d ZZ$ (purely as an index set, independent of field characteristic). For each shift $t in [d]$, choose
$ x_(b c j)^((t)) = bold(1)[b - j equiv t mod d], quad z_(a b j) = 1. $
On unfiltered $Y_d$, the contracted $d^3 times d^3$ matrix pairs column $(a, b, c)$ uniquely with row $(a, c, b - t mod d)$, forming a full-rank permutation matrix. Under arbitrary local masks at the four sites (where the *valid domain* is the Cartesian product of the four locally accepted input sets, without assuming label consistency), shift $t$ produces a partial permutation matrix of rank $N_t$, the number of surviving consistent entries in shift $t$. Since the $A$-index $(b, c, j)$ uniquely determines $t = (b - j) mod d$, the shifts partition the $A$-coordinates into disjoint slices and $sum_(t in [d]) N_t = N$.

#thm-env("Theorem", "1", title: "Shift-Contraction Error Lower Bounds")[
  Let the target tensor be obtained from $Y_d$ by arbitrary local masking at the four sites, retaining $N$ positive entries ($N_t$ in shift $t$). Let $Z$ satisfy $underline(rho)(Z) <= R$. Then the number $E$ of exact mismatches between $Z$ and the target on the valid domain satisfies
  $ E >= sum_(t in [d]) max(0, N_t - R) >= N - d R. $
  Moreover, over $RR$ or $CC$, the squared Frobenius norm of the valid-domain error tensor $E_"err"$ satisfies the identical lower bound:
  $ norm(E_"err")_F^2 >= sum_(t in [d]) max(0, N_t - R) >= N - d R. $
]

#proof[
  Zero out all invalid local inputs at the four sites; this preserves the border-rank budget $R$ and leaves valid-domain errors unchanged. For the mismatch count, each valid-domain error has a unique $A$-coordinate $(b, c, j)$ and therefore enters at most one shift $t = (b - j) mod d$. Letting $E_t$ denote the number of errors in shift $t$, the contracted error matrix in shift $t$ is a sum of at most $E_t$ nonzero entries and hence has rank at most $E_t$. Since the target matrix has rank $N_t$ and the contracted model has rank at most $R$, subadditivity of matrix rank gives $E_t >= max(0, N_t - R)$. Summing over $t in [d]$ yields the first bound.

  For the Frobenius bound, multiply each nonzero entry of $x^((t))$ and $z$ by independent uniform Rademacher signs $plus.minus 1$. The contracted target becomes a signed partial permutation matrix whose $N_t$ nonzero singular values all remain equal to $1$. By the Eckart–Young theorem, any matrix of rank at most $R$ has squared Frobenius distance at least $max(0, N_t - R)$ from this target. Taking the expectation over the independent signs, cross-terms between any two error entries differing in their $A$- or $C$-coordinates vanish, distinct $(B, D)$ pairs already occupy separate matrix entries, and distinct shifts $t$ cover disjoint $A$-coordinates. Hence
  $ norm(E_"err")_F^2 = EE [ sum_(t in [d]) norm(M_(E_"err")^((t)))_F^2 ] >= sum_(t in [d]) max(0, N_t - R) >= N - d R. $
]

For unfiltered $Y_d$ ($N = d^4$), two branches ($R = 2 d^2$) incur at least $d^4 - 2 d^3$ errors. On the BAL four-camera instance (cameras $9, 12, 14, 15$, $d = 34$, triangle area threshold $5" px"^2$, $N = 1\,333\,922$), Theorem 1 yields $E >= 1\,255\,314$ (counting both false positives and false negatives), improving the earlier spectral bound of $89\,286$ by more than $14 times$. For exact unfiltered representation ($E = 0$, $R = m d^2$), Theorem 1 immediately forces $m >= d$ ($34$ branches for $d = 34$). Section 3 strictly rules out equality $m = d$.

== Nonnegative Local Tables and the $d^2$-Branch Upper Bound

Before turning to signed border-rank obstructions, we record the exact answer for nonnegative local tables together with an explicit $0$-$1$ upper-bound construction.

#thm-env("Proposition", "2.1", title: "General Upper Bound and Exact Nonnegative Branch Count")[
  Over any field and for every $d >= 2$, any locally masked target with $N$ surviving consistent entries can be realized exactly by $ceil(N / d^2)$ horizontal branches $H_d$ using only $0$-$1$ local maps; in particular, unfiltered $Y_d$ admits an exact $d^2$-branch representation. Conversely, if all local tables are restricted to be nonnegative over $RR$, then exact representation requires at least $ceil(N / d^2)$ branches (with $0$ branches representing the zero tensor), and exactly $d^2$ branches in the unfiltered case.
]

#proof[
  *Upper bound.* Partition the $N$ surviving entries arbitrarily into $ceil(N / d^2)$ batches of size at most $d^2$ (and exactly $d^2$ batches of size $d^2$ when unfiltered). Assign one horizontal ring $H_d = (d^2, d, d^2, d)$ to each batch and index its entries injectively by ordered pairs $(u, v) in [d]^2$. Let the weak edges $B C, D A$ carry $u$ and $v$ respectively, and let both strong edges $A B, C D$ carry the ordered pair $(u, v)$. Each site checks agreement between its incident weak-edge coordinate and the corresponding component of its incident strong-edge pair ($A$ checks $v_(D A) = v_(A B)$, $B$ checks $u_(A B) = u_(B C)$, $C$ checks $u_(B C) = u_(C D)$, $D$ checks $v_(C D) = v_(D A)$) and outputs the corresponding standard basis vector for entry $(u, v)$ whenever the pair is active in the batch. Together the four local checks force both strong edges to carry the same pair $(u, v)$, producing precisely the batch entries with zero cross-terms and purely $0$-$1$ local matrices.

  *Nonnegative lower bound.* If every local table is nonnegative, every branch produces a nonnegative tensor, so its support must be contained in the $N$ positive entries of the target. Under the branch's weak cut ($A B | C D$ for $H_d$, $A D | B C$ for $V_d$), all four labels $a, b, c, j$ cross the cut, so the target flattening is a partial permutation matrix (every positive entry occupies a distinct row and column). Any matrix supported inside a partial permutation matrix has rank equal to its number of nonzero entries. Since each branch has flattening rank at most $d^2$ across its weak cut, it covers at most $d^2$ positive entries, forcing at least $ceil(N / d^2)$ branches.
]

#remark[
  For $d = 34$, unfiltered nonnegative exact representation requires precisely $34^2 = 1\,156$ branches. For general signed representations, combining Proposition 2.1 with Theorem 2 below brackets the minimum branch count within $[d + 1, d^2]$.
]

// =========================================================================
// Section 3: Strict Border Partition Rank for Bipartite Block Tensors
// =========================================================================

= Strict Border Partition Rank for Bipartite Block Tensors

We now prove that the inequality $underline(rho)(Y_d) >= d^3$ from Theorem 1 is *strict* over every field, even in the Zariski closure, raising the single-copy lower bound from $d$ to $d + 1$ branches. We establish this in the broader setting of block tensors associated with arbitrary finite simple bipartite graphs.

== Bipartite-Graph Block Tensors and Main Theorem

Let $G subset.eq I times J$ be a nonempty finite simple bipartite graph and let $q >= 2$ be an integer. Assign an independent $q times q$ matrix of indeterminates $X_i$ to each $i in I$ and $Z_j$ to each $j in J$. Define a four-order tensor $T_G$ whose $(A, C)$-contraction is the $n times n$ block-diagonal matrix
$ M(X, Z) = ⨁_((i, j) in G) (X_i compose Z_j), quad n = q |G|, $
where $compose$ denotes entrywise (Hadamard) multiplication, and the matrix rows and columns index sites $B$ and $D$. Taking $I = J = [d]$, $G = I times J$, and $q = d$, with blocks indexed by $(c, a)$, intra-block coordinates $(j, b)$, and $X_c[j, b] = x_(b c j)$, $Z_a[j, b] = z_(a b j)$, recovers the unfiltered four-view tensor $Y_d$ (with $n = d^3$). Throughout this section, $j$ denotes a vertex of $J$.

#thm-env("Theorem", "2", title: "Strict Two-Cut Border Partition Rank")[
  Over any field, for every nonempty finite simple bipartite graph $G$ and every integer $q >= 2$, the two-cut border partition rank of $T_G$ satisfies
  $ underline(rho)(T_G) > n = q |G|. $
  Precisely, over an algebraic closure $k$ of the base field, $T_G$ does not lie in the Zariski closure of sums of two terms with $A B | C D$ rank at most $r$ and $A D | B C$ rank at most $s$ whenever $r + s <= n$. In particular, unfiltered $Y_d$ requires at least $d + 1$ branches ($35$ for $d = 34$), even in the limit.
]

== Valuation-Ring Lift and Proof Strategy

The chief subtlety in border-rank proofs is that two summands may diverge individually while their sum converges to $T_G$. To avoid assuming finite limits for individual factors, we lift the degeneration to a valuation ring and track linear subspaces over the function field before reducing modulo the maximal ideal.

Suppose for contradiction that $T_G$ lies in the Zariski closure of sums with $r + s <= n$ over an algebraically closed field $k$. Because $M(X, Z)$ is generically invertible, the contraction bound of Section 2.2 gives $r + s >= n$, hence $r + s = n$. If $r = 0$ or $s = 0$, then $T_G$ would have single-cut flattening rank at most $n$; yet in both $A B | C D$ and $A D | B C$ flattenings, all $q^2 |G|$ nonzero entries of $T_G$ occupy distinct rows and columns, giving flattening rank $q^2 |G| > q |G| = n$ (since $q >= 2$). As there are finitely many splits $(r, s)$ and Zariski closure commutes with finite unions, we may fix integers $r, s > 0$ with $r + s = n$.

Parameterizing all coefficients of the rank-$r$ and rank-$s$ factors defines a polynomial map from an affine space to tensor space whose image closure is irreducible. Its coordinate ring embeds into the parameter polynomial ring; let $K$ be the parameter function field. By the existence of a valuation ring dominating a local ring ([3, Tag 00IA]), there is a valuation ring $cal(O) subset.eq K$ dominating the local ring of the closure at $T_G$, with residue field $L supset.eq k$. Thus the generic tensor has entries in $cal(O)$ reducing to $T_G$, while individual factor matrices need not be integral.

Extend the valuation on $K$ to the rational function field $K(X, Z)$ via the Gauss valuation: the valuation of a polynomial is the minimum valuation of its nonzero coefficients, and the valuation of a fraction is the difference. Because the product of nonzero reduced polynomials in $L[X, Z]$ is nonzero, this defines a valuation on $K(X, Z)$ with the same value group as $K$ and residue field $L(X, Z)$. Denote reduction to the residue field by an overline.

Write the lifted contraction matrix as
$ M' = U(X) W(Z) + V(Z) T(X) = mat(U(X), V(Z)) mat(W(Z); T(X)), $
where $U(X)$ is $n times r$, $V(Z)$ is $n times s$, $W(Z)$ is $r times n$, and $T(X)$ is $s times n$, each linear in its displayed variables. Since $overline(M') = M$ is invertible over $L(X, Z)$, both $M'$ and $(M')^(-1)$ are integral over $cal(O)_(K(X,Z))$, and both $n times n$ block matrices on the right are invertible over $K(X, Z)$. Define the four subspaces over $K(X, Z)$:
$ R_X = ker T(X), quad P_X = "im" U(X), quad R_Z = ker W(Z), quad P_Z = "im" V(Z). $
Then $dim R_X = dim P_X = r$, $dim R_Z = dim P_Z = s$, and since $M' v = U(X) W(Z) v$ for $v in ker T(X)$ with $M'$ invertible, we have $M' R_X = P_X$ and $M' R_Z = P_Z$.

The proof proceeds in three steps: Lemma 3.1 forces the reductions of all four subspaces to be direct sums of whole diagonal blocks; Lemma 3.2 uses determinant unique factorization to force both families to converge to the *same* set of blocks $H = J_0$; and Lemma 3.3 extracts the leading term of their relative graph maps to reach a contradiction.

== Subspace Reduction and Whole-Block Invariance

#thm-env("Lemma", "3.1", title: "Subspace Reduction and Block Invariance")[
  Each of $R_X, P_X, R_Z, P_Z$ has a well-defined reduction to $L(X, Z)^n$ of unchanged dimension, depending solely on its subscript variable family. Moreover, there exist block subsets $H, J_0 subset.eq G$ such that
  $ overline(R_X) = overline(P_X) = H, quad overline(R_Z) = overline(P_Z) = J_0, $
  identifying each block subset with the direct sum of its coordinate subspaces.
]

#proof[
  Given any $d_0$-dimensional subspace $W subset.eq K(X, Z)^n$, form a column-basis matrix, select a nonzero $d_0 times d_0$ minor of minimal valuation, and right-multiply by its inverse so that those $d_0$ rows form the identity matrix. By Cramer's rule, all entries of this basis are integral, and its reduction remains linearly independent of dimension $d_0$. Every integral vector in $W$ is an integral linear combination of these columns (read off from the identity rows), so the reduction $overline(W)$ is canonical. If $W$ is defined over $K(X)$ (such as $R_X, P_X$), the basis lies in $K(X)^n$ and its reduction depends only on $X$; symmetrically for $R_Z, P_Z$. Since $M'$ and $(M')^(-1)$ are integral, we obtain
  $ M overline(R_X) = overline(P_X), quad M overline(R_Z) = overline(P_Z). $

  Fix generic $X$. Setting every $Z_j = I_q$ produces an invertible diagonal matrix $M_0$. Since $M(X, Z) overline(R_X) = overline(P_X)$ holds identically in $Z$, we have $M_0 overline(R_X) = overline(P_X)$ and thus
  $ M_0^(-1) M(X, Z) overline(R_X) subset.eq overline(R_X) $
  for all $Z$. For fixed $j in J$ and $u, v in [q]$, setting only $Z_j[u, v] = 1$ yields the invariant operator acting as $(X_i[u, v] / X_i[u, u]) E_(u v)$ on every incident block $(i, j) in G$ and zero elsewhere.

  Since $q >= 2$, picking $u != v$ and composing the $(u, v)$ and $(v, u)$ operators yields the operator acting as $lambda_i E_(u u)$ on all blocks $(i, j) in G$, where
  $ lambda_i = (X_i[u, v] X_i[v, u]) / (X_i[u, u] X_i[v, v]). $
  Because $G$ is simple, the neighbors $i$ of $j$ are distinct, and algebraic independence of the matrices $X_i$ ensures that the $lambda_i$ are nonzero and pairwise distinct in $L(X)$. Taking powers $1$ through $op("deg")_G(j)$ and performing Vandermonde elimination isolates the individual block projection $E_(u u)$ for each $(i, j) in G$; multiplying on the left by the $(v, u)$ operator recovers every matrix unit $E_(v u)$ within every individual block. By simplicity of full matrix algebras, $overline(R_X)$ is a direct sum of whole blocks $H subset.eq G$. Since $M_0$ is invertible diagonal, $overline(P_X) = M_0 H = H$. Interchanging $X$ and $Z$ yields $overline(R_Z) = overline(P_Z) = J_0$.
]

== Determinant Factorization and Coincidence of Limits

#thm-env("Lemma", "3.2", title: "Determinant Factorization Forces Coincidence")[
  Let $D(X, Z) = det mat(W(Z); T(X))$, normalized by a scalar coefficient of minimal valuation, and denote its reduction by $D_0 in L[X, Z] without {0}$. For each edge $e = (i, j) in G$, set $p_e = det(X_i compose Z_j)$. Then there exist nonzero rational functions $f(X) in L(X)$ and $g(Z) in L(Z)$ such that
  $ D_0 = f(X) product_(e in H) p_e = g(Z) product_(e in J_0) p_e. $
  Consequently, $H = J_0$ and $r = s$.
]

#proof[
  Since $overline(R_X) = H$, pick an integral basis matrix $B_X$ of $R_X$ (depending only on $X$) whose $H$-rows form $I_r$, and extend it to an invertible matrix $[B_X, C_X]$ over $K(X)$. Right-multiplying $mat(W; T)$ and using $T B_X = 0$ gives
  $ D(X, Z) dot det[B_X, C_X] = det(W(Z) B_X) dot det(T(X) C_X). $
  Meanwhile, $M' B_X = U(X) W(Z) B_X$, so restricting to the $H$-rows gives
  $ det((M' B_X)_H) = det(U_H) dot det(W(Z) B_X). $
  The left-hand side reduces to $det(M_H) = product_(e in H) p_e != 0$, so it has Gauss valuation $0$ and both factors on the right are nonzero over $K(X, Z)$. Eliminating $det(W B_X)$ shows that $D(X, Z)$ and $det((M' B_X)_H)$ differ by a rational factor depending solely on $X$. After normalizing $D$ by a minimal-valuation scalar, this $X$-factor has valuation $0$ and reduces to a nonzero $f(X) in L(X)$, giving $D_0 = f(X) product_(e in H) p_e$. Swapping the two row blocks and fixing $Z$ (absorbing any sign into $g$) yields $D_0 = g(Z) product_(e in J_0) p_e$.

  We claim each $p_e = det(X_i compose Z_j)$ is irreducible in the UFD $L[X, Z]$. Over $L(X)$, $p_e$ is the generic $q times q$ determinant up to nonzero entrywise scaling by $X_i$. Since the generic determinant is multilinear of degree $1$ in every row and column, any nontrivial factorization would split rows and columns into two nonempty subsets whose variables lie in complementary subrectangles—contradicting the presence of every matrix position in the determinant. Viewed as a polynomial in $Z$ over $L[X]$, each permutation term carries a monomial in $X_i$ touching one entry per row and column; since $q >= 2$, every single entry $X_i[u, v]$ is avoided by some permutation, so the content in $L[X]$ is $1$. By Gauss's lemma, $p_e$ is irreducible in $L[X, Z]$.

  Distinct edges involve distinct variable pairs, so the polynomials $p_e$ are pairwise non-associate and none divides a polynomial in $X$ or $Z$ alone. Clearing denominators of $f(X)$ and $g(Z)$ and comparing unique factorizations in $L[X, Z]$ forces $H = J_0$, hence $r = dim H = dim J_0 = s$.
]

#remark[
  For an *exact* decomposition (without taking limits), the trivial valuation on the base field already gives a contradiction here: $R_X = H$ and $R_Z = J_0$ must be complementary, yet Lemma 3.2 forces $H = J_0 != {0}$. Section 3.5 eliminates the possibility that the two subspaces collide only in the limit.
]

== Separation-of-Variables Rigidity and Completion of Theorem 2

#thm-env("Lemma", "3.3", title: "Separation-of-Variables Rigidity")[
  Let $q >= 2$, let $L$ be any field (of arbitrary characteristic), and let $(i, j) != (k, t)$ be two distinct blocks. If $q times q$ rational function matrices $F(X), P(X) in L(X)^(q times q)$ and $G(Z), Q(Z) in L(Z)^(q times q)$ satisfy
  $ (X_i compose Z_j)(F(X) - G(Z)) = (P(X) - Q(Z))(X_k compose Z_t), $
  then $F(X) - G(Z) = 0$ and $P(X) - Q(Z) = 0$.
]

#proof[
  Assume first that $j != t$. Rearranging puts $X$-dependent and $Z$-dependent factors on opposite sides:
  $ (X_i compose Z_j) F(X) - P(X)(X_k compose Z_t) = (X_i compose Z_j) G(Z) - Q(Z)(X_k compose Z_t). $
  Denote the common matrix by $N(X, Z)$. The left-hand side lies in $L(X)[Z]$ and is homogeneous linear in $Z$; the right-hand side lies in $L(Z)[X]$ and is homogeneous linear in $X$. Because denominators in $L[X]$ and $L[Z]$ are coprime in $L[X, Z]$, $N(X, Z)$ has no denominator and every entry is a bilinear polynomial in $(X, Z)$.

  Since $j != t$, the variable $Z_j[u, v]$ does not occur in $X_k compose Z_t$. Reading its coefficient in the $(u, w)$-entry of $N(X, Z)$ gives $X_i[u, v] F_(v w)(X)$, which must be a linear polynomial in $X$. Fixing $v, w$ and varying $u$ (at least two choices since $q >= 2$) yields coprime variables $X_i[u_1, v]$ and $X_i[u_2, v]$, forcing $F_(v w)(X)$ to have constant denominator and hence degree $0$, i.e., $F$ is constant. Symmetrically, reading the coefficient of $Z_t[v, w]$ as $-P_(u v)(X) X_k[v, w]$ and varying $w$ shows that $P$ is constant.

  Thus $R(Z) = F - G$ and $S(Z) = P - Q$ depend only on $Z$, and $(X_i compose Z_j) R(Z) = S(Z)(X_k compose Z_t)$. If $i != k$, the $X$-variables on the two sides are independent, immediately forcing $R = S = 0$. If $i = k$, comparing coefficients of $X_i[u, v]$ yields
  $ Z_j[u, v] E_(u v) R(Z) = Z_t[u, v] S(Z) E_(u v). $
  The left-hand side is supported in row $u$ and the right-hand side in column $v$, so $R(Z)$ and $S(Z)$ are diagonal matrices satisfying $Z_j[u, v] R_(v v) = Z_t[u, v] S_(u u)$ for all $u, v in [q]$. If any diagonal entry is nonzero, all are nonzero and the entrywise ratio matrix $(Z_j[u, v] / Z_t[u, v])_(u, v)$ has rank $1$, contradicting the nonvanishing of its leading $2 times 2$ minor ($q >= 2$). Hence $R = S = 0$.

  Finally, if $j = t$, then $i != k$; swapping the roles of $X$ and $Z$ and negating both differences reduces to the previous case.
]

#proof(title: "Completion of the proof of Theorem 2")[
  By Lemmas 3.1 and 3.2, all four subspaces reduce to the same nontrivial block sum $H$ ($0 < dim H < n$). Decomposing coordinates as $H ⊕ H^c$, represent the four lifted subspaces as graphs of maps from $H$ to $H^c$, denoted $F(X), P(X), G(Z), Q(Z)$; all four are integral and reduce to $0$. Because $R_X$ and $R_Z$ are complementary over $K(X, Z)$, we have $R_X inter R_Z = {0}$, so $F(X) - G(Z) != 0$.

  Partition $M' = mat(A', B'; C', D')$ along $H ⊕ H^c$. The graph conditions $C' + D' F = P(A' + B' F)$ and $C' + D' G = Q(A' + B' G)$ subtract to give the exact identity
  $ (D' - P B')(F - G) = (P - Q)(A' + B' G), $
  where the outer factors $D' - P B'$ and $A' + B' G$ reduce to the invertible block-diagonal matrices $M_(H^c)$ and $M_H$.

  Choose a scalar $lambda in K$ achieving the minimum Gauss valuation among all nonzero entries of $F - G$ and $P - Q$ (possible because the Gauss valuation shares the value group of $K$). Dividing both differences by $lambda$ yields integral matrices $(F - G)/lambda$ and $(P - Q)/lambda$, at least one of which reduces to nonzero.

  To preserve separation of variables under reduction, take any entry $u(X) - v(Z)$ of these normalized differences (which is integral). Scale the numerator and denominator of $u(X) = p(X)/q(X)$ so that $q(X)$ has Gauss valuation $0$, hence $overline(q)(X) in L[X]$ is nonzero. Since the algebraically closed field $k$ is infinite, we may pick a constant tuple $X_0 in k^N$ avoiding the zero locus of $overline(q)(X)$, ensuring that $q(X_0)$ still has valuation $0$. Substituting $X = X_0$ into the integral function $u(X) - v(Z)$ preserves integrality, so $u(X_0) - v(Z)$ is integral, and hence $u(X) - u(X_0) = (u(X) - v(Z)) - (u(X_0) - v(Z))$ is integral as well. Writing $u(X) - v(Z) = [u(X) - u(X_0)] - [v(Z) - u(X_0)]$ allows us to reduce the two terms separately into $L(X)$ and $L(Z)$.

  Dividing the matrix identity by $lambda$, reducing to $L(X, Z)$, and extracting a block pair $(l, h) in H^c times H$ (hence $l = (i, j) != (k, t) = h$) where at least one reduced difference is nonzero yields
  $ (X_i compose Z_j)(tilde(F)(X) - tilde(G)(Z)) = (tilde(P)(X) - tilde(Q)(Z))(X_k compose Z_t), $
  contradicting Lemma 3.3.
]

#remark[
  When $q = 1$ and $|G| = 1$, $T_G$ is a single rank-$1$ tensor and the strict inequality fails; thus $q >= 2$ is necessary.
]

// =========================================================================
// Section 4: Euclidean Mean-Width and General CAT(0) Spectral Bounds
// =========================================================================

= Euclidean Mean-Width and General CAT(0) Spectral Bounds

We now compare the single-copy bound of Section 3 against Strassen's asymptotic spectrum, first determining the exact supremum over all Euclidean placements in arbitrary dimension and then extending the upper bound to all ordinary spectral points via CAT(0) curvature.

== Spectral Ratio and Endpoint Lemma

Let $Phi$ be an *ordinary spectral point* on the four-party tensor semiring: additive on direct sums, multiplicative on tensor products, monotone under local restrictions, and mapping the size-$m$ four-party unit diagonal tensor to $m$. Call $log_2 Phi$ of a binary (alphabet size $2$) shared label its *price*. Denote pairwise channel prices by $d_(u v)$ (distinct from the alphabet size $d$) and the sum of the four three-party label prices by $w$. Set
$ P = d_(A B) + d_(C D), quad Q = d_(B C) + d_(D A), quad D = d_(A C) + d_(B D). $
By multiplicativity and monotonicity applied to $2^(floor(n log_2 d)) <= d^n < 2^(floor(n log_2 d) + 1)$, taking logs, dividing by $n$, and sending $n -> infinity$ shows that a size-$d$ shared label has spectral value $d$ raised to its binary price. Consequently $Phi(Y_d) = d^w$, $Phi(H_d) = d^(2 P + Q)$, $Phi(V_d) = d^(P + 2 Q)$, and
$ R(Phi) = (Phi(Y_d)) / (Phi(S_d)) = (d^(w - P - Q)) / (d^P + d^Q). $

#thm-env("Lemma", "4.1", title: "Endpoint Lemma")[
  Let $d >= 2$ be an integer, let $a > 1$, and set $b = a^2 - 1 >= 1$. Then the function
  $ f(t) = a sqrt(b + t^2) - log_d (d^t + d^(-t)), quad t in [0, 1], $
  attains its maximum at an endpoint $t in {0, 1}$. In particular, this holds for $(a, b) = (sqrt(2), 1)$ and $(a, b) = (3, 8)$.
]

#proof[
  Differentiating gives $f'(t) = a t / sqrt(b + t^2) - tanh(t ln d)$. Since $b = a^2 - 1$, we have $g(t) = a t / sqrt(b + t^2) in (0, 1)$ for all $t in (0, 1)$, so $f'(t)$ has the same sign as $op("artanh")(g(t)) / t - ln d$. Differentiating the numerator gives
  $ (op("d"))/(op("d") t) op("artanh")(g(t)) = (g'(t)) / (1 - g(t)^2) = a / ((1 - t^2) sqrt(b + t^2)). $
  The denominator $(1 - t^2) sqrt(b + t^2)$ has derivative $t (1 - 2 b - 3 t^2) / sqrt(b + t^2) < 0$ on $(0, 1)$ whenever $b >= 1$. Hence $op("artanh")(g(t))$ is strictly convex on $(0, 1)$ and vanishes at $0$, so $op("artanh")(g(t)) / t$ is strictly increasing. Thus $f'(t)$ changes sign at most once, from negative to positive, and $f$ cannot have an interior maximum.
]

== Exact Euclidean Supremum

By Theorems 1.1 and 5.3 of [1], placing the four sites in any Euclidean space yields a spectral point via normalized mean width $W$ (length for segments, half-perimeter for planar convex polygons). Rescaling so that $W(op("conv"){A, B, C, D}) = 1$, each three-party label has price equal to the half-perimeter of its triangle; summing over all four triangles counts every edge and diagonal twice, giving $w = P + Q + D$.

#thm-env("Theorem", "3", title: "Exact Euclidean Supremum")[
  Over all Euclidean dimensions and all four-point placements inducing mean-width spectral points $Phi$,
  $ sup_(Phi_"Euclidean") R(Phi) = max { (d^(sqrt(2) - 1)) / 2, quad d^2 / (d^2 + 1) }. $
  The first term is achieved by a planar square and the second by two coinciding pairs of adjacent vertices (or as a limit if distinct points are required). Thus the square is strictly optimal for $d >= 5$, whereas the degenerate configuration is strictly stronger for $d in {2, 3, 4}$.
]

#proof[
  Set $u = A - C$, $v = B - D$, $p = norm(u - v)$, and $q = norm(u + v)$. The triangle inequality gives $p = norm((A - B) + (D - C)) <= P$ and $q = norm((B - C) + (A - D)) <= Q$. The difference body $(K - K)/2$ of $K = op("conv"){A, B, C, D}$ has the same width as $K$ in every direction, hence mean width $1$. It contains the four points $plus.minus u/2, plus.minus v/2$, whose planar convex hull has half-perimeter $(p + q)/2$; monotonicity of mean width gives $(p + q)/2 <= 1$.

  By the parallelogram law and AM–QM, $D = norm(u) + norm(v) <= sqrt(2(norm(u)^2 + norm(v)^2)) = sqrt(p^2 + q^2)$. Since $R = d^D / (d^P + d^Q)$ decreases in $P$ and $Q$, setting $s = (p + q)/2$ and $t = abs(p - q)/2$ (with $0 <= t <= s <= 1$) yields
  $ R(Phi) <= (d^(sqrt(2 s^2 + 2 t^2) - s)) / (d^t + d^(-t)) <= (d^(sqrt(2 + 2 t^2) - 1)) / (d^t + d^(-t)), $
  because $sqrt(2 s^2 + 2 t^2) - s$ is nondecreasing in $s$ for $s >= t$. Applying Lemma 4.1 with $(a, b) = (sqrt(2), 1)$ gives the two endpoint values $d^(sqrt(2)-1)/2$ (at $t = 0$, achieved by the square) and $d^2/(d^2 + 1)$ (at $t = 1$, achieved by $A = B, C = D$). Comparing $d^(sqrt(2)-1)$ against $2 d^2 / (d^2 + 1)$ via exact rational bounds verifies that the second term dominates for $d in {2, 3, 4}$ and the first dominates for $d >= 5$ (already exceeding $1$ for $d >= 6$).
]

#remark[
  Theorem 3 delineates the exact boundary of Euclidean mean-width criteria: at $d = 34$, the square already attains the global optimum across all Euclidean dimensions, yielding at most $ceil(34^(sqrt(2)-1)) = 5$ branches and never approaching the $35$-branch border-rank bound of Theorem 2.
]

== Universal Bound Over All Ordinary Spectral Points

#thm-env("Theorem", "4", title: "Universal CAT(0) Spectral Upper Bound")[
  Let $alpha = 6 sqrt(2) - 8 approx 0.48528$. Over any field and for every ordinary spectral point $Phi$ on the four-party tensor semiring,
  $ R(Phi) <= max { d^alpha / 2, quad d^2 / (d^2 + 1) }. $
  For $d in {2, 3}$, the second term is strictly larger and the bound is exact, attained by the $A B | C D$ flattening-rank spectral point.
]

#proof[
  *Step 1: CAT(0) diagonal bound.* By Section 2 and Theorem 4.3 of [1], quotienting out zero-distance pairs embeds the four-point price metric isometrically into a CAT(0) geodesic space. Denote the four cycle edge lengths by $a, b, c, l$ and diagonals $A C, B D$ by $e, f$. Applying inequality (4.4) of [1],
  $ d(z, [x, y]_t)^2 <= (1 - t) d(z, x)^2 + t d(z, y)^2 - t(1 - t) d(x, y)^2, $
  successively to points $[A, C]_t$ and $[B, D]_s$ on the two diagonals and using $d([A, C]_t, [B, D]_s)^2 >= 0$ yields
  $ t(1 - t) e^2 + s(1 - s) f^2 <= (1 - t)(1 - s) a^2 + t(1 - s) b^2 + t s c^2 + (1 - t) s l^2 $
  for all $s, t in (0, 1)$. Taking $s = t = 1/2$ gives $e^2 + f^2 <= a^2 + b^2 + c^2 + l^2$. Setting $x = t/(1-t)$ and $y = s/(1-s)$, dividing by $sqrt(t(1-t) s(1-s))$, and applying AM–GM on the left yields
  $ 2 e f <= a^2 / sqrt(x y) + b^2 sqrt(x / y) + c^2 sqrt(x y) + l^2 sqrt(y / x). $
  Since $sqrt(x y)$ and $sqrt(x / y)$ vary independently over $(0, +infinity)$, taking the infimum yields the CAT(0) Ptolemy inequality $e f <= a c + b l$ (including zero edges). Adding the two bounds gives $D^2 = (e + f)^2 <= (a + c)^2 + (b + l)^2 = P^2 + Q^2$.

  *Step 2: Price optimization.* Dropping one site from a four-party unit diagonal shows every three-party label has price at most $1$, so $w <= 4$. Meanwhile, the triangle bound at the end of Section 5.1 of [1] gives $w <= P + Q + D$. Hence $w <= min(4, P + Q + D)$. Setting $s = (P + Q)/2$ and $t = abs(P - Q)/2$, each pairwise edge has price at most $1$, so $P, Q in [0, 2]$, giving $0 <= t <= 1$ and $s >= t$. Thus
  $ R(Phi) <= (d^(min(4 - 3 s, space sqrt(2 s^2 + 2 t^2) - s))) / (d^t + d^(-t)). $
  For $s >= t$, the function $4 - 3 s$ decreases while $sqrt(2 s^2 + 2 t^2) - s$ increases, intersecting uniquely at $s_* = 4 - sqrt(8 + t^2) >= t$ (since $t <= 1$). Substituting $s_*$ yields the exponent $3 sqrt(8 + t^2) - 8$. Applying Lemma 4.1 with $(a, b) = (3, 8)$ yields the two endpoint values $d^(6 sqrt(2) - 8)/2$ and $d^2 / (d^2 + 1)$.

  For $d in {2, 3}$, exact integer powers verify $d^alpha / 2 < d^2 / (d^2 + 1)$; the $A B | C D$ flattening-rank spectral point satisfies $Phi(Y_d) = d^4$ and $Phi(S_d) = d^2 + d^4$, achieving $d^2 / (d^2 + 1)$.
]

// =========================================================================
// Section 5: Separation Between Single-Copy and Asymptotic Joint Conversion
// =========================================================================

= Separation Between Single-Copy and Asymptotic Joint Conversion

Combining the single-copy border-rank obstruction (Section 3) with the universal spectral bound (Section 4) reveals a striking separation between single-copy and multi-copy conversion.

== Joint Conversion Thresholds

For an integer $k >= 1$, set $U = k S_d$ ($k$ horizontal and $k$ vertical branches per copy). Call the conversion *asymptotically feasible* if there exists $n_0$ such that $U^(⊗ n) succ.eq Y_d^(⊗ n)$ holds exactly for all $n >= n_0$, and *infeasible* if $U^(⊗ n) succ.eq.not Y_d^(⊗ n)$ for every $n >= 1$.

#thm-env("Theorem", "5", title: "Asymptotic Joint Conversion Classification")[
  Over any field, the asymptotic convertibility of $k S_d$ to $Y_d$ is governed by Table 2. In particular:
  1. At $d = 4, k = 1$, single-copy conversion fails even under Zariski border degeneration ($underline(rho)(Y_4) > 64 > 32 >= underline(rho)(S_4)$), yet $S_4^(⊗ n) succ.eq Y_4^(⊗ n)$ holds exactly for all sufficiently large $n$.
  2. At $d = 34$, $k = 1$ and $k = 2$ fail at every positive power, whereas $k = 3$ succeeds for all sufficiently large $n$ (even though $3$ packages, i.e., $6$ branches, fall far short of the $35$-branch single-copy requirement).
]

#figure(
  booktable(
    columns: (0.85fr, 0.8fr, 2.95fr),
    align: (left, left, left),
    ([Alphabet $d$], [Packages $k$], [Joint Conversion Status and Criterion]),
    [$d = 2, 3, 4$], [$k = 1$], [*Feasible:* $alpha = 6sqrt(2) - 8 < 1/2$, so Theorem 4 is uniformly $< 1$.],
    [$d = 5$], [$k = 1$], [*Undecided:* Theorem 3 is $< 1$, while Theorem 4's upper bound is $> 1$.],
    [$d >= 6$], [$k = 1$], [*Infeasible:* square spectral point gives $d^(sqrt(2)-1)/2 > 1$.],
    [$d = 34$], [$k = 2$], [*Infeasible:* square spectral point gives $34^(sqrt(2)-1)/4 > 1$.],
    [$d = 34$], [$k = 3$], [*Feasible:* $34^alpha < sqrt(34) < 6$, so Theorem 4 is uniformly $< 3$.],
  ),
  caption: [Joint conversion thresholds for $k S_d$ to $Y_d$.],
)

#proof[
  *Infeasibility.* Whenever the square spectral point $Phi$ satisfies $Phi(Y_d) / Phi(S_d) > k$, additivity and multiplicativity give $Phi(Y_d^(⊗ n)) = Phi(Y_d)^n > (k Phi(S_d))^n = Phi((k S_d)^(⊗ n))$ for every $n >= 1$, contradicting restriction monotonicity.

  *Feasibility.* Let $U = k S_d$. In each feasible row of Table 2, Theorem 4 yields a uniform constant $eta < 1$ such that $Phi(Y_d) / Phi(U) <= eta < 1$ for all ordinary spectral points (for instance, $eta = 99/100$ works for both $d = 4, k = 1$ and $d = 34, k = 3$). Since $Phi(Y_d) <= d^4$, pick an integer $h$ with $eta^h d^4 < 1$ (e.g., $h = 600$ for $d = 4, k = 1$ and $h = 1500$ for $d = 34, k = 3$). Then for every ordinary spectral point $Phi$,
  $ (Phi(Y_d^(⊗ (h + 1)))) / (Phi(U^(⊗ h))) = (Phi(Y_d) / Phi(U))^h Phi(Y_d) <= eta^h d^4 < 1. $
  Applying Lemma 2.2 of [1] (Strassen's strict spectral comparison) to $Y_d^(⊗ (h + 1))$ and $U^(⊗ h)$ yields a fixed integer $K >= 1$ such that $K U^(⊗ h m) succ.eq Y_d^(⊗ (h + 1) m)$ for all $m >= 1$.

  Because $U$ is a direct sum of at least two nonzero blocks (each restricting to scalar $1$), $U$ restricts to the size-$2$ four-party diagonal tensor. Choosing $c$ with $2^c >= K$ gives $U^(⊗ c) succ.eq K$, hence
  $ U^(⊗ (c + h m)) = U^(⊗ c) ⊗ U^(⊗ h m) succ.eq K U^(⊗ h m) succ.eq Y_d^(⊗ (h + 1) m). $
  For every integer $n >= (h + 1)(c + h)$, set $m = floor((n - c) / h)$; then $c + h m <= n$ and $(h + 1) m > (h + 1)((n - c)/h - 1) = n + (n - (h + 1)(c + h))/h >= n$. Restricting surplus tensor factors to scalar $1$ gives $U^(⊗ n) succ.eq Y_d^(⊗ n)$ with asymptotic rate at least $1 + 1/h$ and no external catalyst.
]

#remark[
  Feasibility in Theorem 5 is purely existential: the witness $h$ only triggers Strassen's strict comparison and does not yield an explicit first feasible power $n_0$ or explicit cross-copy encoding matrices.
]

== Catalytic Conversion, Spectral Limitations, and Asymptotic Arithmetic Obstructions

#thm-env("Corollary", "5.1", title: "Returnable Catalytic Tensor")[
  Whenever $U^(⊗ n) succ.eq Y_d^(⊗ n)$ for some $n >= 1$, setting $C = ⨁_(i = 0)^(n - 1) U^(⊗ (n - 1 - i)) ⊗ Y_d^(⊗ i)$ (with $0$-th power equal to scalar $1$) gives $U ⊗ C succ.eq Y_d ⊗ C$. When single-copy conversion fails, $C$ acts as a returnable catalyst.
]

#proof[
  Expanding both sides leaves the $n - 1$ intermediate summands identical while converting the leading summand $U^(⊗ n)$ on the left into the trailing summand $Y_d^(⊗ n)$ on the right.
]

#remark(title: "Why ordinary spectral points miss the single-copy obstruction")[
  At $d = 34$, no ordinary spectral point can rule out a single-copy $3$-package ($6$-branch) realization by comparing $Phi(3 S_(34))$ and $Phi(Y_(34))$, even though Theorem 2 proves $34$ branches are insufficient. The existence of joint conversion explains why: expanding $(H_d ⊕ V_d)^(⊗ n)$ creates balanced cross-terms $H_d^(⊗ r) ⊗ V_d^(⊗ (n - r))$ ($r approx n/2$) in which thick and thin edges cancel out into uniform rings, removing the single-copy contraction bottleneck. Because ordinary spectral points are multiplicative on tensor powers, they are intrinsically blind to obstructions that vanish under cross-copy coding.
]

#remark(title: "Asymptotic dual-error arithmetic obstruction")[
  For the infeasible case $d = 34, k = 2$, the strict square price gap $4 d^3 < d^(2 + sqrt(2))$ also rules out approximate asymptotic conversions in the sense of [2, Corollary 1.2] (over $CC$ with dyadic lattices): even allowing subexponentially many extra direct-sum blocks, dyadic denominator precision $b_n / q_n -> 0$, vanishing relative squared Frobenius error, and arbitrary integer perturbations divisible by $2^(q_n)$, the normalized planar price of $Y_(34)$ must be asymptotically preserved, contradicting $4 d^3 < d^(2 + sqrt(2))$.
]

// =========================================================================
// Section 6: Kernel-Budget Refinement of Dual-Error Minor Bounds
// =========================================================================

= Kernel-Budget Refinement of Dual-Error Minor Bounds

For purely modular arithmetic (integer local tables with outputs required to agree only modulo $2$), Theorems 1 and 2 apply directly over $FF_2$ with no need for price theory. When *continuous real error* and *discrete divisibility error* coexist, however, reducing modulo $2$ is impossible, and the dual-error minor method of [2, Theorem 2.1] applies.

We observe a sharpening inside the proof of [2, Theorem 2.1]: to reduce $I_N$ to a matrix $B = I_N - E'$ of rank $s$, the error matrix $E'$ must act as the identity on the $(N - s)$-dimensional kernel $ker(B)$, consuming $N - s$ units of squared Frobenius norm budget before acting on $ker(B)^perp$. Subtracting this spent budget tightens the remaining minor upper bound strictly.

#thm-env("Theorem", "6", title: "Kernel-Budget Dual-Error Lower Bound")[
  Assume that on the valid domain $Y = Z + G + E$, where $Z$ is a sum of $m$ asymmetric ring branches with entries in $2^(-b) ZZ$, $G$ has entries in $2^q ZZ$ ($b >= 0, q >= 1$ integers), and all terms vanish outside the valid domain. Let $N > 0$ be the number of positive entries and suppose $norm(E)_F^2 <= epsilon^2 N$ with $0 <= epsilon < 1$. Setting $a = 1 - epsilon^2$, we have
  $ ((q + b) m d^3) / N >= min_(a <= u <= 1) u (q - log_2 (1 + sqrt((u - a) / u))) >= q a - 9 / (16 q). $
]

#proof[
  Form the $d$ shift contractions with independent Rademacher signs as in Section 2.2, restrict each shift matrix to its active rows and columns, and left-multiply by signed permutation matrices to turn each target block into an identity matrix. Every operation uses $0, plus.minus 1$ entries, preserving both lattices $2^(-b) ZZ$ and $2^q ZZ$, and each contracted branch matrix has rank at most $m d^2$. Because the expected total squared error across shifts is at most $epsilon^2 N$, we may fix a deterministic choice of signs meeting this budget. Taking the block-diagonal direct sum over all $d$ shifts produces
  $ I_N = Z' + G' + E', quad R = "rank"(Z') <= m d^3, quad norm(E')_F^2 <= epsilon^2 N, $
  with $Z'$ in $2^(-b) ZZ$ and $G'$ in $2^q ZZ$.

  Set $B = I_N - E' = Z' + G'$ and let $s = "rank"(B)$. Since $E' v = v$ for all $v in ker(B)$, choosing an orthonormal basis of $ker(B)$ extended to $ker(B)^perp$ yields
  $ norm(E')_F^2 = (N - s) + norm(E'|_(ker(B)^perp))_F^2 <= epsilon^2 N. $
  This simultaneously forces $s >= (1 - epsilon^2) N = a N$ and $norm(E'|_(ker(B)^perp))_F^2 <= s - a N$. Since $B$ vanishes on $ker(B)$ and equals $I - E'$ on $ker(B)^perp$, the triangle inequality gives
  $ norm(B)_F = norm(B|_(ker(B)^perp))_F <= sqrt(s) + sqrt(s - a N). $

  Pick a nonzero $s times s$ minor $D$ of $B = Z' + G'$. Expanding multilinearly by rows, any term using more than $R$ rows from $Z'$ vanishes, while every surviving term uses at most $R$ rows from $2^(-b) ZZ$ and at least $s - R$ rows from $2^q ZZ$; hence $D$ is a nonzero integer multiple of $2^(q s - (q + b) R)$. On the other hand, the AM–GM inequality on singular values yields
  $ 2^(q s - (q + b) R) <= abs(D) <= (norm(B)_F / sqrt(s))^s <= (1 + sqrt((s - a N) / s))^s. $
  Taking $log_2$, dividing by $N$, and setting $u = s / N in [a, 1]$ with $R <= m d^3$ proves the middle inequality. Finally, the midpoint bound on $integral_1^2 (1/x) op("d")x$ gives $ln 2 > 2/3$, so $u log_2(1 + sqrt((u - a)/u)) <= (3/2) sqrt(u(u - a)) <= (3/2) sqrt(u - a)$; completing the square in $sqrt(u - a)$ gives $q a - 9 / (16 q)$.
]

#remark[
  Theorem 2.1 of [2] gives the lower bound $a (q - log_2(1 + epsilon / sqrt(a)))$. Whenever this expression is nonnegative, the middle minimum in Theorem 6 is strictly sharper because $sqrt((u - a)/u) <= epsilon < epsilon / sqrt(a)$ and $u >= a$ throughout $[a, 1]$ (with the logarithmic penalty vanishing completely at $u = a$). At $d = 34, N = d^4, b = 1, q = 8, epsilon = 1/2$ ($a = 3/4$), applying the same shift reduction gives $m >= 21$ from [2] versus $m >= 4301 / 192 approx 22.40$, i.e., *$m >= 23$*, from Theorem 6.
]

// =========================================================================
// Section 7: Verification Scope, Attribution, and Open Problems
// =========================================================================

= Verification Scope, Attribution, and Open Problems

== Independent Computational Checks

Two offline verification scripts (`scripts/verify.py` using only the Python standard library and `scripts/symbolic.py` using SymPy; full output recorded in `scripts/checks.txt`) independently verify:
- *Exact rational numerical certificates:* Using $239/169 < sqrt(2) < 577/408$ and exact integer powers (zero floating-point rounding), all spectral thresholds for $d in {2, 3, 4, 5, 6, 34}$, conversion rate witnesses ($h = 600, 1500$, $eta = 99/100$), and the dual-error improvement $21 -> 23$.
- *Symbolic algebra and combinatorics:* Noncommutative graph-map identities, irreducibility and primitivity of Hadamard determinants for $q = 2, 3$, CAT(0) square identities, Endpoint Lemma derivatives, square completion, and $66\,196$ finite Ferrers diagrams.
- *Finite-field exhaustion and sampling:* Exhaustive enumeration of all $65\,536$ factor pairs over $FF_2$ for Theorem 7 (Appendix A), exact linear-algebra rigidity checks over $FF_(101)$ and $FF_(16)$, and independent verification of the BAL filtered count $N = 1\,333\,922$ and error bound $1\,255\,314$.

== Attribution and Open Problems

Background on restricted partition rank comes from Karam [4] and Peng [5]; valuation-ring domination from [3]; Euclidean spectra, CAT(0) curvature, triangle price upper bounds, and Strassen comparison from [1]; and the dual-error minor framework from [2]. The shift contraction and Frobenius bound (Theorem 1), bipartite strict border partition rank proof (Theorem 2), Euclidean and CAT(0) optimization and joint conversion analysis (Theorems 3–5), kernel-budget dual-error refinement (Theorem 6), and sharp single-block bound (Theorem 7) are derived here without claiming exhaustive priority across the literature.

Three clean open problems remain:
1. *Exact signed branch count:* Narrow the interval $[d + 1, d^2]$ for unfiltered signed representations of $Y_d$.
2. *The single-package $d = 5$ case:* Resolve the sole undecided integer case where Theorem 3 gives $5^(sqrt(2)-1)/2 approx 0.974 < 1$ while Theorem 4 yields $5^(6sqrt(2)-8)/2 approx 1.092 > 1$.
3. *Explicit joint conversion:* Determine the smallest feasible power $n_0$ and construct explicit cross-copy encoding matrices for $S_4^(⊗ n) succ.eq Y_4^(⊗ n)$ and $(3 S_(34))^(⊗ n) succ.eq Y_(34)^(⊗ n)$.

// =========================================================================
// Appendix A: Sharp Single-Block Border Rank Bound
// =========================================================================

#pagebreak()
#counter(heading).update(0)
#set heading(numbering: "A.1")

= Appendix: Sharp Single-Block Border Partition Rank

Restricting Section 3's bipartite block tensor $T_G$ to a single edge gives
$ Y = sum_(u, v in [q]) e_(u v) ⊗ e_u ⊗ e_(u v) ⊗ e_v, $
with dimensions $q^2$ at sites $A, C$ and $q$ at sites $B, D$.

#thm-env("Theorem", "7", title: "Sharp Single-Block Border-Rank Bound")[
  If $Y$ lies in the Zariski closure of sums of one term of $A B | C D$ rank at most $1$ and one term of $A D | B C$ rank at most $s$, then $s >= q^2 - 1$. Equality is attained by removing a single basis term; the symmetric statement holds with the two cuts swapped. In particular, for $q = 2$, both the exact and border two-cut partition ranks of $Y$ equal $4$ over every field.
]

#proof[
  Lift to the valuation ring of Section 3.2 as $Y' = P + Q$, where $P = U_(A B) ⊗ W_(C D)$ and $"rank"_(A D | B C)(Q) <= s$. If $P = 0$, then $s >= q^2$ directly; assume $P != 0$. Apply independent integral invertible row and column operations to $U_(A B)$ (on $A, B$) and $W_(C D)$ (on $C, D$)—selecting a minimal-valuation pivot at each step—to bring both to rectangular diagonal form with nondecreasing nonzero pivot valuations $alpha_1 <= alpha_2 <= dots$ and $beta_1 <= beta_2 <= dots$. All four local basis changes remain invertible upon reduction.

  In the $A D | B C$ flattening, the nonzero entries of $P$ lie in distinct rows and distinct columns indexed by pivot pairs $(i, j)$, with valuations $alpha_i + beta_j$. Let $S$ (size $l$) and $T$ (size $t$) be the sets of pivot pairs of negative and zero valuation, respectively, touching $a$ pivots of $U$ and $b$ pivots of $W$. Because $alpha_i, beta_j$ are nondecreasing, $S union T = {(i, j) : alpha_i + beta_j <= 0}$ is a Ferrers diagram. Whenever nonempty, it contains the entire first row (length $b$) and first column (height $a$), so $l + t >= a + b - 1$ (also trivially true when empty).

  In $Q = Y' - P$, scale each of the $l$ rows corresponding to $S$ by the reciprocal of its pivot product (positive valuation). The resulting matrix is integral and reduces on those $l$ rows to $-1$ in $l$ distinct columns. Eliminating and deleting these $l$ rows and columns leaves $Y_0 - P_0$, where $Y_0$ is the remaining submatrix of the transformed target $Y$ and $P_0$ has rank $t$ supported on $T$. Hence
  $ s >= l + "rank"(Y_0 - P_0). $

  Let $C$ and $R$ be the column and row spaces of transformed $Y$, let $I_S, I_T$ be the row coordinate subspaces for $S, T$, and let $J_S, J_T$ be the corresponding column coordinate subspaces. Set $i = dim(C inter I_S)$ and $j = dim(R inter J_S)$. Projecting away $I_S$ and $J_S$ drops rank by at most $i$ and $j$, so $"rank"(Y_0) >= q^2 - i - j$.

  In original coordinates, $C = ⨁_(v in [q]) A_v ⊗ e_v$ where $A_v = "span"{e_(u v) : u in [q]}$ are linearly independent subspaces of $A$. For any $a$-dimensional subspace $U_0 subset.eq A$, $dim(C inter (U_0 ⊗ D)) = sum_v dim(A_v inter U_0) <= a$, a property invariant under independent local basis changes. Since $I_S + I_T subset.eq U_0 ⊗ D$ for the span $U_0$ of the $a$ active $A$-pivots, we have $dim(C inter (I_S + I_T)) <= a$; symmetrically $dim(R inter (J_S + J_T)) <= b$. Projecting away $I_S$ reduces the intersection with $I_T$ to $dim(C inter (I_S + I_T)) - i <= a - i$, and deleting columns only shrinks the column space; thus the column spaces of $Y_0$ and $P_0$ intersect in dimension at most $a - i$, and their row spaces in dimension at most $b - j$.

  Finally, for any two matrices $M_1, M_2$ of the same shape, the map $x |-> (M_1 x, M_2 x)$ has image dimension $"rank"(M_1) + "rank"(M_2) - dim("im" M_1^T inter "im" M_2^T)$, and composing with $(y_1, y_2) |-> y_1 - y_2$ kills a subspace of dimension at most $dim("im" M_1 inter "im" M_2)$, giving
  $ "rank"(M_1 - M_2) >= "rank"(M_1) + "rank"(M_2) - dim("im" M_1 inter "im" M_2) - dim("im" M_1^T inter "im" M_2^T). $
  Applying this to $Y_0 - P_0$ yields
  $ s >= l + (q^2 - i - j) + t - (a - i) - (b - j) = q^2 + (l + t - a - b) >= q^2 - 1. $

  Swapping $B, D$ and transposing the double indices at $A, C$ fixes $Y$, giving the symmetric bound. For $q = 2$, any two-cut border sum $<= 3$ has one side $<= 1$: if $0$, the other side needs $4$; if $1$, the other side needs $>= 3$, forcing total $>= 4$. The four standard basis terms attain $4$.
]

== Finite-Field Verification Details

The script `scripts/verify.py` performs two finite-field sanity checks:
1. *Exhaustive $FF_2$ enumeration ($q = 2$):* Writing $Y$ as an $8 times 8$ binary matrix and iterating over all $2^8 times 2^8 = 65\,536$ factor pairs $(U, W)$ yields the residual $A D | B C$ rank histogram in Table 3, confirming minimum residual rank $3 = q^2 - 1$.
2. *Finite-field rigidity test (Lemma 3.3):* Over $FF_(101)$ and $FF_(16) = FF_2[x] slash (x^4 + x + 1)$, sampling $10$ random inputs per side on $40$ unknown $2 times 2$ matrices ($160$ scalars) gives nullity $8$ for all three distinct-block patterns (matching the $4 + 4$ trivial constant-shift degrees of freedom) and nullity $27$ for the same-block control.

#figure(
  booktable(
    columns: (2.1fr, 1fr, 1fr, 1fr, 1fr, 1fr, 1fr),
    align: (left, right, right, right, right, right, right),
    ([Residual second-cut rank], [$3$], [$4$], [$5$], [$6$], [$7$], [$8$]),
    [Factor-pair count], [$48$], [$2\,925$], [$17\,941$], [$29\,790$], [$13\,536$], [$1\,296$],
  ),
  caption: [Residual $A D | B C$ rank distribution across all $65\,536$ factor pairs over $FF_2$ ($q = 2$).],
)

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

#bib-item("1")[OpenAI, #link("https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf")[_Euclidean geometry in the asymptotic spectrum of tensors_], Preprint, Nov. 24, 2026. (Cited for Lemma 2.2, Theorem 4.3, Section 5.1 triangle price bound, and Theorem 5.3.)]
#bib-item("2")[OpenAI, #link("https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf")[_Arithmetic tensor geometry_], Preprint, Dec. 11, 2026. (Cited for Theorem 1.1, Theorem 2.1, and Corollary 1.2.)]
#bib-item("3")[The Stacks Project Authors, #link("https://stacks.math.columbia.edu/tag/00IA")[_Stacks Project_], Lemma 10.50.2 (Tag 00IA): Existence of a valuation ring dominating a given local ring.]
#bib-item("4")[T. Karam, #link("https://arxiv.org/abs/2310.11356")[_The interplay between bounded ranks of tensors arising from partitions_], arXiv:2310.11356, 2023.]
#bib-item("5")[X. Peng, #link("https://hexagonmath.org/pdf/2611.01470v1")[_Restricted partition rank of products of diagonal tensors_], Preprint, 2026. (Studies linear and superlinear bounds for general partition families; the present work fixes two cuts and establishes strict Zariski-closure lower bounds for bipartite-graph block tensors.)]
