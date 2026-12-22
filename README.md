# Four-View Consistency Tensors: Two-Cut Border Partition Rank, Spectral Bounds, Nonnegative Structure, and Lean 4 Formalization

English | [简体中文](README.zh-CN.md)

This repository contains two companion mathematical preprints (in both English and Chinese), independent Python/SymPy verification scripts, and a zero-`sorry`, zero-custom-axiom **Lean 4.36.0** formalization (**70 modules**, **5,955 LOC**, **336 named theorems**, audited with `leanchecker-paranoid` and **Lean4Lean**) studying single-copy vs. asymptotic expressive limits of asymmetric tensor-ring direct sums on the four-view consistency tensor $Y_d$.

---

## Papers

| Paper | Scope | English PDF | Chinese PDF |
| :--- | :--- | :---: | :---: |
| **Paper I** | Two-cut border partition rank ($\underline{\rho}(T_G) > q|G|$ for finite simple bipartite graphs via valuation rings & rigidity), exact Euclidean mean-width supremum across all dimensions, universal CAT(0) spectral upper bound, single-copy vs. asymptotic multi-copy joint conversion separation ($d=4$ and $d=34$), kernel-budget refinement of dual-error minor bounds, and sharp single-block border rank. | [paper-en.pdf](papers/paper1-border-rank-and-spectral-bounds/paper-en.pdf) | [paper-zh.pdf](papers/paper1-border-rank-and-spectral-bounds/paper-zh.pdf) |
| **Paper II** | Exact $L_0 / L_2$ nonnegative approximation theory, sharp stability $\Delta \ge (1 - b/a)D$ & uniqueness iff $a > b$, complete block-decomposition structure of Frobenius-optimal solutions, exact integer reachability $(k, E)$ via $g(e) = e^2 + e + 1$ ($+3$ gap & strong-bond threshold $33/34/35$), formalized signed bounds & exact $d+1$ theorem, and kernel-checked BAL benchmark. | [paper-en.pdf](papers/paper2-nonnegative-structure-and-lean/paper-en.pdf) | [paper-zh.pdf](papers/paper2-nonnegative-structure-and-lean/paper-zh.pdf) |

---

## Key Results at a Glance

Consider the four-view consistency tensor

```math
Y_d = \sum_{a,b,c,j \in [d]} e_{bcj} \otimes e_{acj} \otimes e_{abj} \otimes e_{abc}
```
and asymmetric four-edge tensor-ring branches $H_d = (d^2, d, d^2, d)$ and $V_d = (d, d^2, d, d^2)$, with one resource package $S_d = H_d \oplus V_d$. Although $S_d$ passes all seven individual bipartition flattening-rank checks for $Y_d$:

1. **Strict single-copy border partition rank (Paper I, Thm. 2):** For any nonempty finite simple bipartite graph $G$ and $q \ge 2$, the two-cut border partition rank of the block tensor $T_G$ satisfies $\underline{\rho}(T_G) > q|G|$ over every field (including characteristic $2$). Hence unfiltered $Y_d$ requires at least $d + 1$ branches even in the Zariski closure ($\ge 35$ branches for $d = 34$).
2. **Exact Euclidean & CAT(0) spectral bounds (Paper I, Thms. 3–4):**

   ```math
   \sup_{\Phi_{\mathrm{Euclidean}}} \frac{\Phi(Y_d)}{\Phi(S_d)} = \max\left\{\frac{d^{\sqrt{2}-1}}{2},\; \frac{d^2}{d^2+1}\right\}, \qquad \sup_{\Phi_{\mathrm{ordinary}}} \frac{\Phi(Y_d)}{\Phi(S_d)} \le \max\left\{\frac{d^{6\sqrt{2}-8}}{2},\; \frac{d^2}{d^2+1}\right\}.
   ```

   The unit square is optimal in arbitrary Euclidean dimension for $d \ge 5$, whereas two coinciding pairs dominate for $d \in \lbrace 2, 3, 4 \rbrace$.
3. **Single-copy vs. asymptotic joint conversion separation (Paper I, Thm. 5):**
   - At $d = 4$: $S_4 \not\succeq Y_4$ even by border degeneration, yet $S_4^{\otimes n} \succeq Y_4^{\otimes n}$ holds **exactly** for all sufficiently large $n$ (conditional on OpenAI [1]).
   - At $d = 34$: $1$ or $2$ packages fail at every tensor power, whereas $3$ packages succeed for all sufficiently large powers (despite $34$ branches failing at $n = 1$).
4. **Dual-error minor refinement (Paper I, Thm. 6):** Accounting for the Frobenius norm budget consumed on $\ker(I_N - E')$ strictly tightens Theorem 2.1 of [2] (improving $m \ge 21$ to $m \ge 23$ at $d = 34, b = 1, q = 8, \varepsilon = 1/2$).
5. **Complete nonnegative optimization structure & Lean 4 formalization (Paper II, Thms. 1–8):**
   - For arbitrary nonnegative weights ($N$ positive entries, capacity $R = m d^2$, $r = \min(N, R)$), $\min E = N - r$, $\min F = \sum_{k > r} w_k^2$, Hamming-optimal outputs number exactly $\binom{N}{r}$, and sharp stability $\Delta \ge (1 - b/a) D$ holds.
   - For unit weights ($R \le N$), all attainable $(k, E)$ pairs at global minimum $F = N - R$ are characterized by $k = R + \sum_{i=1}^R e_i \le N$ and $E = N - R + \sum_{i=1}^R g(e_i)$ with $g(0) = 0$, $g(e) = e^2 + e + 1$ ($e \ge 1$), forcing an exact $+3$ mismatch jump and strong-bond threshold $l \le 33$ (unreachable) / $l = 34$ (forced joint optimum) / $l \ge 35$ (separation) on the BAL four-camera instance ($N = 1{,}333{,}922$, $R = 2{,}312$, $F_* = E_* = 1{,}331{,}610$).

---

## Repository Structure

```text
.
├── papers/
│   ├── paper1-border-rank-and-spectral-bounds/   # Paper I (EN + ZH Typst sources & PDFs)
│   └── paper2-nonnegative-structure-and-lean/    # Paper II (EN + ZH Typst sources & PDFs)
├── lean/                                         # Complete Lean 4.36.0 formalization
│   ├── ATG/                                      # 70 Lean modules (5,955 LOC, 0 sorry)
│   ├── ATG.lean & Audit.lean                     # Root import & axiom audit entrypoint
│   ├── THEOREMS.md                               # Index of all 336 named theorems
│   ├── logs/                                     # verification.json, Audit.txt, Lean4Lean logs
│   └── *.py                                      # Offline integer/rational & BAL audit scripts
└── scripts/                                      # Paper I Python & SymPy verification scripts
    ├── verify.py                                 # Exact rational certificates & F_2/F_16/F_101 checks
    ├── symbolic.py                               # SymPy algebraic & Ferrers diagram checks
    ├── checks.txt                                # Recorded verification output
    └── tracks.csv                                # 408 BAL observations (cameras 9, 12, 14, 15)
```

---

## Reproducing the Verification

### 1. Paper I Python & SymPy checks (no Lean required)

```bash
cd scripts
python verify.py       # Python 3.10+ standard library only
python symbolic.py     # Requires SymPy
```

### 2. Paper II integer/rational & BAL checks (no Lean required)

```bash
cd lean
python make_survey.py      # Verifies tracks.csv against ATG/Coordinates.lean
python audit_examples.py   # Independently verifies exact rational examples & BAL counts
```

### 3. Rebuilding the Lean 4.36.0 formalization from source

Toolchain pinned in [`lean/lean-toolchain`](lean/lean-toolchain) (`leanprover/lean4:v4.36.0`) and [`lean/lakefile.toml`](lean/lakefile.toml) (`mathlib4` commit `fc4f59e`).

```bash
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

**Formal verification audit summary** (full logs in [`lean/logs/verification.json`](lean/logs/verification.json)):
- **70 modules**, **5,955 lines**, **336 named theorems**, compiled with `-DwarningAsError=true`.
- **0** `sorry`, **0** `admit`, **0** `native_decide`, **0** custom axioms.
- **Axioms used:** strictly the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Independent checking:** `leanchecker`, `leanchecker-paranoid`, and **Lean4Lean** (`d0d21c1`, **958** declarations verified module-by-module).

---

## Scope, Dependencies & Transparency

- **Self-contained vs. conditional results:** Paper I Sections 2, 3, 6, Appendix A, and the entire Lean 4 library (`lean/`) are completely self-contained and do not axiomatize any external preprint. Paper I Sections 4–5 (Euclidean/CAT(0) spectral bounds and asymptotic joint conversion) depend on the Euclidean spectrum, CAT(0) curvature theorem, and Strassen strict comparison in OpenAI [1], and the asymptotic arithmetic obstruction depends on OpenAI [2].
- **Not yet formalized in Lean:** Paper I's valuation-ring border partition rank for general bipartite graphs (the Lean library formalizes exact $m \ge d + 1$ and polynomial-closure $m \ge d$), Euclidean/CAT(0) spectral extrema, multi-copy joint conversion, and the dual-error kernel-budget refinement.
- **Data provenance:** The concrete $d = 34$ benchmark uses cameras 9, 12, 14, 15 from the Washington [BAL Ladybug](https://grail.cs.washington.edu/projects/bal/) dataset (`problem-49-7776-pre.txt.bz2`).
- **AI-assisted research note:** The derivations, verification code, Lean 4 formalization, and manuscript polishing in this repository were developed with AI assistance and audited via independent verification scripts and Lean's kernel/Lean4Lean. No claim of exhaustive global literature priority is made.

## References

1. OpenAI, [*Euclidean geometry in the asymptotic spectrum of tensors*](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), Preprint, Nov. 24, 2026.
2. OpenAI, [*Arithmetic tensor geometry*](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), Preprint, Dec. 11, 2026.
3. The Stacks Project Authors, [*Stacks Project, Tag 00IA*](https://stacks.math.columbia.edu/tag/00IA) (Lemma 10.50.2).
4. T. Karam, [*The interplay between bounded ranks of tensors arising from partitions*](https://arxiv.org/abs/2310.11356), arXiv:2310.11356, 2023.
5. X. Peng, [*Restricted partition rank of products of diagonal tensors*](https://hexagonmath.org/pdf/2611.01470v1), Preprint, 2026.
6. S. Agarwal, N. Snavely, S. M. Seitz, and R. Szeliski, [*Bundle Adjustment in the Large*](https://grail.cs.washington.edu/projects/bal/), ECCV 2010.

## License

Released under the [MIT License](LICENSE). Third-party dependency notices are recorded in [`lean/NOTICE.md`](lean/NOTICE.md) and [`lean/licenses/`](lean/licenses/).
