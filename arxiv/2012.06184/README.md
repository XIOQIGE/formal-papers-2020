# Pseudo-Hyperbolic Distance and $n$-Best Rational Approximation in $\mathbb{H}^2$ Space (`arXiv:2012.06184v1`)

Complete, `sorry`-free formalization in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms of:

> Yan-Bo Wang and Tao Qian, *Pseudo-hyperbolic distance and $n$-best rational approximation in
> $\mathbb{H}^2$ space*, `arXiv:2012.06184v1` (`main.tex`; published in *Mathematical Methods in the Applied Sciences*, 2021, DOI: `10.1002/mma.7267`).

## Mathematical Foundations & Dependencies

- **Mathlib**: `Polynomial ℂ`, `AnalyticOnNhd`, `DiffContOnCl`, `Lp ℂ 2`, `Lp ℂ ∞`,
  `Submodule.starProjection`, `IsCompact.tendsto_subseq`, complex maximum modulus principle.
- **TauCeti**: `TauCeti.HardySpace`, `TauCeti.hardyBasis`, `TauCeti.hardyShift`,
  `TauCeti.HardySpace.reproducingKernel`, `TauCeti.hardyMultiplierAlgebra`, `TauCeti.toeplitz`,
  `TauCeti.IsInnerMultiplier`, `TauCeti.pseudoHyperbolicExpr` (with Schwarz–Pick theorem).
- **PaperLib (`PaperLib.Analysis.Fourier.TakenakaMalmquist`)**:
  scalar/finite Blaschke products `blaschkeFactorDisk`, `blaschkeFactorLp`, `finiteBlaschkeDisk`,
  `finiteBlaschkeLp`, Szegő boundary multipliers `invOneSubConjMulLp`, Blaschke zero removal,
  the Takenaka–Malmquist orthonormal system `takenakaMalmquist` (including repeated poles),
  continuity `continuous_takenakaMalmquist`, model spaces `takenakaMalmquistSpan`, Beurling-type
  orthogonal complement `(takenakaMalmquistSpan a)ᗮ = (toeplitz (finiteBlaschkeLp a)).range`,
  canonical quotient factorization, and Szegő projection scaling.

## Module Structure (`Papers/arxiv-2012.06184.lean`)

| Module | Contents & Corresponding Source Statements |
|:--- |:--- |
| `Papers.arxiv_2012_06184` | Top-level umbrella re-exporting all 3 paper modules |
| `Defs` | `DiffContOnCl` Hardy lifting (`circleOfDiffContOnCl`, `multiplierOfDiffContOnCl`, `hardyOfDiffContOnCl`), TM projection/Pythagoras/step-up/continuity API (`Eq. (4)`, Section 1 lines 178–188, 215–227), `IsBlaschkeForm`, `IsNondegenBlaschkeForm`, `IsBestBlaschkeApprox`, `polyHardy` + density (`exists_polyHardy_norm_sub_lt`), `IsAdmissibleRationalPair`, `rationalHardy`, `IsBestRationalApprox` (`Eq. (1)`), positive/negative/non-vacuity witnesses |
| `BoundEstimates` | Schwarz–Pick on `ball 0 1 → closedBall 0 1` (`Eqs. (6)–(7)`), Blaschke quotient analytic continuation (`exists_analyticOnNhd_quotient_of_mul_finiteBlaschkeDisk`), **Lemma 1** `3 ^ k * M` remainder & quotient bounds (`exists_analyticOnNhd_starProjection_orthogonal_and_quotient`, `norm_diskFunction_starProjection_orthogonal_le`, `norm_quotient_diskFunction_le`), Schwarz–Pick coefficient identity/bound (Section 2.2 Schwarz–Pick coefficient displays), $1$-best & uniform $n$-best BVC (`Eq. (11)`), and witnesses |
| `BestApproximation` | Explicit sum optimality (`norm_sub_starProjection_takenakaMalmquistSpan_le_sum`) & span zero-residual iff (Section 1 lines 180–183), `backwardShift` + Pythagorean splitting, bidirectional Blaschke ↔ rational correspondence (Section 1 lines 189–191), `exists_bestBlaschkeApprox` (`_one`, `_two`, general `n`), **Theorem 1** (`exists_nonDegenerate_bestBlaschkeApprox`), **`Eq. (1)`** (`exists_bestRationalApprox`, generalized to all `n : ℕ`), transcendental `hardyExp` witness (`theorem1_witness_hardyExp`), and compiling formalization notes witnesses |

## Formalization Notes

Authors: Yan-Bo Wang and Tao Qian.
Title: *Pseudo-hyperbolic distance and $n$-best rational approximation in $\mathbb{H}^2$ space*.
Source: `arXiv:2012.06184v1` (`main.tex`).

No extra hypothesis was added to any main theorem of `main.tex`
(Theorem 1 holds exactly as stated and `Eq. (1)` strictly generalizes from $0 < n$ to
all $n \in \mathbb{N}$). Below we document minor algebraic omissions, notation/indexing conventions,
and typographical details in the source LaTeX together with their compiling Lean 4 witnesses and
faithful formalizations.

---

### Note 1 — Missing $\overline{B_{\mathbf{a}}(b)}$ Factor in the Orthogonal Szegő Projection Formula

1. **Exact source location**:
   `main.tex`, Section 1, line 226:
   $$E_{a_1, a_2, \dots, a_k} = Q_{a_1, a_2, \dots, a_{k-1}}(e_{a_k}).$$
2. **Mathematical explanation & witness**:
   Projecting the normalized Szegő kernel $e_b$ onto the orthogonal complement
   $M_{\mathbf{a}}^\perp$ of $\mathrm{span}\{E_{\mathbf{a}, j}\}$ scales the next Takenaka–Malmquist
   vector by the conjugate Blaschke value $\overline{B_{\mathbf{a}}(b)}$:
   $$Q_{\mathbf{a}}(e_b) = \overline{B_{\mathbf{a}}(b)}\,E_{\mathbf{a}, b}.$$
   Whenever $b$ is not among the poles $\mathbf{a}$ and $k \ge 2$, $|B_{\mathbf{a}}(b)| < 1$, so
   $Q_{\mathbf{a}}(e_b)$ has strictly smaller norm than $E_{\mathbf{a}, b}$ (and can differ by a
   non-unit phase). Concretely, for $\mathbf{a} = (0)$ and $b = 1/2$, we have $B_{(0)}(1/2) = 1/2$
   and $Q_0(e_{1/2}) = \frac{1}{2} E_{0, 1/2} \ne E_{0, 1/2}$ (since $\|E_{0, 1/2}\|_2 = 1$). Note
   that Section 2.2 (lines 289–290) contains commented-out formulas dividing by
   $\|Q_{a_1^{(l)}}(e_{a_2^{(l)}})\|$.
3. **Compiling Lean witness**:
   `TauCeti.starProjection_orthogonal_normalize_reproducingKernel_half_ne` (with exact value
   `TauCeti.starProjection_orthogonal_normalize_reproducingKernel_half_eq`) in
   `PaperLib/Analysis/Fourier/TakenakaMalmquist.lean`.
4. **Sharp amended theorem**:
   `TauCeti.starProjection_orthogonal_normalize_reproducingKernel_eq` in
   `PaperLib/Analysis/Fourier/TakenakaMalmquist.lean`:
   `(takenakaMalmquistSpan a)ᗮ.starProjection (NormedSpace.normalize (HardySpace.reproducingKernel b)) = starRingEnd ℂ (finiteBlaschkeDisk a b) • takenakaMalmquist (Fin.snoc a b) (Fin.last n)`.

---

### Note 2 — Literal `f - c₀` Reduction to the `n`-Blaschke Problem Without Backward Shift

1. **Exact source location**:
   `main.tex`, Section 1, line 191:
   "In fact, to get an $n$-best rational approximation to $f$ one can, instead, solve the
   $n$-Blaschke form problem for $f - c_0,$ where $c_0$ is the $0$-th Fourier coefficient of $f.$"
2. **Mathematical explanation & witness**:
   An $n$-admissible rational function $p(z)/q(z)$ decomposes as $c_0 + z\,h(z)$ (an $(n + 1)$-Blaschke
   form with at least one pole at $0$), where $c_0 = p(0)/q(0)$ and $h \in M_{\mathbf{b}}$ is an
   $n$-Blaschke form. Because multiplication by $z$ (the forward shift $S$) is present, minimizing
   $\|f - (c_0 + S h)\|_2$ requires solving the $n$-Blaschke form problem for the **backward shift**
   $S^*(f) = (f - f(0))/z$, not for $f - c_0$ directly.
   Concretely, take $f(z) = z^2$ (`hardyBasis 2`, so $c_0 = f(0) = 0$ and $f - c_0 = f$) and $n = 1$:
   - Every $1$-Blaschke form $g = c e_a$ satisfies
     $\|z^2 - g\|_2^2 \ge 1 - |\langle e_a, z^2 \rangle|^2 = 1 - (1 - |a|^2)|a|^4 \ge 1 - 4/27 = 23/27$.
   - Meanwhile, $p(z) = \frac{3}{8} z$ and $q(z) = 1 - \frac{1}{2} z$ form a $1$-admissible
     rational pair (equal to $S(P_{\{1/2\}} S^*(z^2))$) achieving
     $\|z^2 - p/q\|_2^2 = \|z - P_{\{1/2\}}(z)\|_2^2 = 1 - \frac{3}{16} = \frac{13}{16} < \frac{23}{27}$.
3. **Compiling Lean witness**:
   `Papers.arxiv_2012_06184.erratum_literal_minus_c0_not_best_rational` in
   `Papers/arxiv-2012.06184/BestApproximation.lean`.
4. **Sharp amended theorems**:
   `Papers.arxiv_2012_06184.backwardShift`,
   `Papers.arxiv_2012_06184.norm_sq_sub_smul_hardyBasis_zero_add_hardyShift`,
   `Papers.arxiv_2012_06184.exists_mem_takenakaMalmquistSpan_eq_sub_hardyShift_of_isAdmissibleRationalPair`, and
   `Papers.arxiv_2012_06184.exists_bestRationalApprox` in `Papers/arxiv-2012.06184/BestApproximation.lean`.

---

### Note 3 — Omitted Squares on Projection Norms in `Eq. (12)` and `Eq. (13)`

1. **Exact source location**:
   `main.tex`, Section 2.3, `Eq. (12)` (line 318) and `Eq. (13)` (line 321):
   $$\lim_{l\to\infty} \|P_{a_1^{(l)},\dots,a_n^{(l)}} f\| = \sup\left\{\sum_{k=1}^n |\langle f, E_{b_1,\dots,b_k}\rangle|^2\right\}, \qquad \|P_{a_1,\dots,a_n} f\| = \sup\left\{\sum_{k=1}^n |\langle f, E_{b_1,\dots,b_k}\rangle|^2\right\}.$$
   (Line 330 also has a minor subscript typo $B_{a_1^{(l)}, a_2, \dots, a_{n-1}^{(l)}}$ missing the
   superscript $(l)$ on $a_2$.)
2. **Mathematical explanation & witness**:
   By the Pythagorean identity (Section 1, lines 217–222), $\sum_{k=1}^n |\langle f, E_{b_1,\dots,b_k}\rangle|^2$
   equals $\|P_{b_1,\dots,b_n} f\|^2$, not $\|P_{b_1,\dots,b_n} f\|$. On $f = 2 e_0$ and
   $\mathbf{a} = (0)$, $\|P_0 f\| = 2 \ne 4 = \|P_0 f\|^2 = |\langle E_{(0),0}, f \rangle|^2$.
3. **Compiling Lean witness**:
   `Papers.arxiv_2012_06184.erratum_projection_norm_missing_square` in
   `Papers/arxiv-2012.06184/BestApproximation.lean`.
4. **Sharp amended theorems**:
   `Papers.arxiv_2012_06184.norm_sq_starProjection_takenakaMalmquistSpan`,
   `Papers.arxiv_2012_06184.isBestBlaschkeApprox_iff_sum_norm_sq` (`Papers/arxiv-2012.06184/Defs.lean`), and
   `Papers.arxiv_2012.06184.exists_bestBlaschkeApprox` (`Papers/arxiv-2012.06184/BestApproximation.lean`).

---

### Note 4 — Strict Exterior `1 < |z|` Requirement for Admissible Rational Denominators

1. **Exact source location**:
   `main.tex`, Section 1, line 156: "the zeros of $q$ are in the
   exterior of $\mathbb{D}$".
2. **Mathematical explanation & boundary witness**:
   In complex analysis, "the exterior of $\mathbb{D}$" means the topological exterior
   $(\overline{\mathbb{D}})^c = \{z \in \mathbb{C} : |z| > 1\}$ (not $\mathbb{D}^c = \{|z| \ge 1\}$).
   Allowing a root on $\partial\mathbb{D}$, such as $q(z) = 1 - z$ with $p(z) = 1$, yields
   $(1 - e^{2\pi i t})^{-1} \notin L^2(\mathbb{T})$, because $\|k_r\|_2^2 = (1 - r^2)^{-1} \le 2 \|(1 - e^{2\pi i t})^{-1}\|_{L^2(\mathbb{T})}^2$
   would otherwise be uniformly bounded as $r \to 1^-$.
3. **Compiling Lean witnesses**:
   - `Papers.arxiv_2012_06184.boundary_pole_not_memLp_two` (`Papers/arxiv-2012.06184/BestApproximation.lean`).
   - `Papers.arxiv_2012_06184.not_isAdmissibleRationalPair_boundary_root` (`Papers/arxiv-2012.06184/Defs.lean`).
4. **Faithful Lean specification**:
   `Papers.arxiv_2012_06184.IsAdmissibleRationalPair` enforces `∀ z : ℂ, q.IsRoot z → 1 < ‖z‖` (`Defs.lean`), giving
   well-defined embeddings `Papers.arxiv_2012_06184.rationalHardy` into `TauCeti.HardySpace`.

---

### Index & Inner-Product Convention Notes (`main.tex` lines 152 & 155)

* **Starting index of $\mathbb{H}^2(\mathbb{D})$ (`main.tex` line 152 vs. lines 162, 165, 191)**:
  Line 152 prints $f = \sum_{k=1}^\infty c_k z^k$, whereas line 162 ($k_a(z) = (1 - \bar{a} z)^{-1}$),
  line 165 ($e_a$), and line 191 ("where $c_0$ is the $0$-th Fourier coefficient of $f$") all
  include the $k = 0$ constant mode. The formalization uses canonical `TauCeti.HardySpace`
  ($k \ge 0$), verified by `Papers.arxiv_2012_06184.polyHardy_one` (`Defs.lean`) and
  `Papers.arxiv_2012_06184.hardyShift_backwardShift_add` (`BestApproximation.lean`).
* **Sesquilinearity convention (`main.tex` line 155)**:
  The paper defines $\langle f, g \rangle$ to be linear in the first argument and conjugate-linear
  in the second, whereas Mathlib and `TauCeti.HardySpace` use `⟪f, g⟫_ℂ` conjugate-linear in the
  first argument and linear in the second (`Papers.arxiv_2012_06184.inner_product_conjugate_convention` in
  `BestApproximation.lean`). All expansions and reproducing identities accordingly write
  `⟪E_k, f⟫_ℂ` and `⟪k_a, f⟫_ℂ = f.diskFunction a`.

## Source & Attribution

- **Source paper**: Yan-Bo Wang and Tao Qian, *Pseudo-hyperbolic distance and $n$-best rational approximation in $\mathbb{H}^2$ space*, `arXiv:2012.06184v1` (submitted 2020-12-11). Published in *Mathematical Methods in the Applied Sciences* (2021), DOI: `10.1002/mma.7267`.
- **Source license**: `CC0-1.0` ([Creative Commons Zero v1.0 Universal legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Disclaimer of warranties (CC0-1.0 Section 4(b))**: The source work and this formalization are provided "as-is" without warranties of any kind, express or implied, including without limitation warranties of merchantability, fitness for a particular purpose, non-infringement, or accuracy.
- **AI-adaptation & non-endorsement notice**: This Lean 4 formalization was autonomously generated and adapted from the source manuscript. The original authors have not been contacted and have not reviewed or endorsed this formalization.

## Verification

```bash
lake build PaperLib.Analysis.Fourier.TakenakaMalmquist
lake exe runLinter --no-build PaperLib.Analysis.Fourier.TakenakaMalmquist
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2012_06184
lake exe axioms --module PaperLib.Analysis.Fourier.TakenakaMalmquist
```
