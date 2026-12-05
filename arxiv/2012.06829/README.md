# Bohr Radius for Certain Close-to-Convex Harmonic Mappings (`arXiv:2012.06829v1`)

Lean 4 formalization of Molla Basir Ahamed, Vasudevarao Allu, and Himadri Halder,
*Bohr radius for certain close-to-convex harmonic mappings* (`arXiv:2012.06829v1`,
submitted 2020-12-12).

## Scope & Verification Status

All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries of
`Ahamed-Vasu-Himadri-p1_-12-12-2020.tex` are formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and no additional axioms or external megatheorems:

- The Li–Ponnusamy close-to-convex harmonic mapping class $\mathcal{P}_{\mathcal{H}}^0(\alpha)$
  ($0 \le \alpha < 1$), its canonical harmonic decomposition $f = h + \overline{g}$,
  sense-preservation, univalence, Carathéodory auxiliary functions, derivative/Jacobian bounds,
  coefficient estimates (Lemma 1.12), growth bounds (Lemma 1.13), boundary-distance lower bound
  `(6.3)` and extremal equality `(6.8)`, and planar Lebesgue subdisk area $S_r$ with Parseval
  expansion and sharp upper bound.
- All eleven main harmonic results of Sections 2–5: Theorems 2.1, 2.4, 2.7, 2.10, 3.6, 3.12,
  4.2, 4.5, 4.8, and 5.1, plus Corollary 3.9, together with unique-root existence on $(0, 1)$
  and full sharpness proofs on the extremal mapping $f_\alpha$.
- All cited analytic Bohr background theorems stated in the paper: Theorem 1.5
  (Kayumov–Ponnusamy Bohr–Rogosinski inequalities, removing the stray undefined `+|b_n|`
  typographical slip on the analytic function in printed Eq. `(1.7)`), Theorems 3.1 and 3.4
  (Kayumov–Ponnusamy area-functional and quadratic-coefficient improvements, also restated
  unlabelled as Theorem 1.8 in Section 1), and Theorem 4.1 (Ponnusamy–Vijayakumar–Wirths refined Bohr
  inequalities).
- Five mathematical discrepancies in the printed statements of Theorems 2.4, 2.10, 3.12, 4.8,
  and Corollary 3.9 are documented in `## Formalization Notes`, each accompanied by
  a formal Lean counterexample and a sharp amended theorem.

Illustrative numerical root tables (Tables 1–8) and figure plots (Figures 1–9, rendered in the
21 `.jpg` curve-plot assets in the source archive) are non-theorem numerical
visualizations of the root equations outside the scope of the Lean formalization.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2012_06829.lean` | Root export module importing all six modules below |
| `Papers/arxiv_2012_06829/ClassPH0.lean` | `harmonicMap`, `IsInClassPH0`, canonical decomposition uniqueness, harmonicity, sense-preservation, univalence (`injOn_ball`), Carathéodory auxiliary family, derivative/Jacobian bounds, Lemma 1.12 |
| `Papers/arxiv_2012_06829/GrowthAndExtremal.lean` | Logarithmic tail series, `distLowerBound`, unique-root criterion on $(0, 1)$, Lemma 1.13 growth bounds, extremal mapping `extremalAnalytic` ($f_\alpha$), non-analytic harmonic witness |
| `Papers/arxiv_2012_06829/Geometry.lean` | `boundaryDist`, openness and nonempty frontier of $f(\mathbb{D})$, Koebe-type lower bound `(6.3)` and sharpness `(6.8)`, planar Lebesgue subdisk area `harmonicSubdiskArea`, Parseval series, and sharp upper bound |
| `Papers/arxiv_2012_06829/BohrRogosinski.lean` | Section 2: Theorems 2.1, 2.4 (+ printed Eq. `(2.6)` counterexample), 2.7, and 2.10 (+ printed Eqs. `(2.11)`–`(2.12)` counterexample and adjusted formulation) |
| `Papers/arxiv_2012_06829/ImprovedBohr.lean` | Sections 3 & 5: cited Theorems 3.1 and 3.4, Theorem 3.6, Corollary 3.9 (+ sharpness counterexample and adjusted formulation), Theorem 3.12 (+ sharpness counterexample and adjusted formulation), and Theorem 5.1 |
| `Papers/arxiv_2012_06829/RefinedBohr.lean` | Section 4 & cited background: Theorems 4.2, 4.5, and 4.8 (+ printed Eq. `(4.10)` no-root counterexample and adjusted formulation), cited Theorems 1.5 and 4.1 |

## Theorem Correspondence

All declarations live in `namespace Papers.arxiv_2012_06829`.

| Paper item | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Theorem 1.5 (`him-thm-1.5`) | `existsUnique_root_bohrRogosinski_one`, `cited_bohr_rogosinski_one`, `cited_bohr_rogosinski_one_sharp`, `existsUnique_root_bohrRogosinski_two`, `cited_bohr_rogosinski_two`, `cited_bohr_rogosinski_two_sharp` | Proved (stray `+\|b_n\|` typo in `(1.7)` removed) |
| Theorem 1.8 (Sec. 1) & Thm. 3.1 (`him-thm-3.1`) | `cited_kayumov_ponnusamy_area_one`, `cited_kayumov_ponnusamy_area_two` | Proved |
| Lemma 1.12 (`lem-1.8`) | `IsInClassPH0.norm_taylorCoeff_add_le`, `abs_norm_taylorCoeff_sub_le`, `norm_taylorCoeff_h_le`, `norm_taylorCoeffAtZero_extremalAnalytic_ge_two`, `lemma_1_8_sharp` | Proved (with sharpness) |
| Lemma 1.13 (`lem-1.9`) | `IsInClassPH0.tsum_le_norm_harmonicMap`, `norm_harmonicMap_le_tsum`, `lower_bound_le_norm_harmonicMap`, `norm_harmonicMap_le`, `norm_extremalAnalytic_ofReal`, `norm_extremalAnalytic_neg_ofReal`, `lemma_1_9_sharp` | Proved (with sharpness) |
| Theorem 2.1 (`th-2.1`) | `bohrRogosinskiEq1`, `existsUnique_root_bohrRogosinskiEq1`, `theorem_2_1`, `theorem_2_1_sharp` | Proved |
| Theorem 2.4 (`th-2.4`) | `bohrRogosinskiEq2`, `existsUnique_root_bohrRogosinskiEq2`, `theorem_2_4`, `theorem_2_4_sharp`, `theorem_2_4_printed_root_lt` | Repaired + counterexample (see `## Formalization Notes`) |
| Theorem 2.7 (`th-2.7`) | `bohrRogosinskiEq3`, `existsUnique_root_bohrRogosinskiEq3`, `theorem_2_7`, `theorem_2_7_sharp` | Proved |
| Theorem 2.10 (`th-2.28`) | `bohrRogosinskiEq4`, `existsUnique_root_bohrRogosinskiEq4`, `theorem_2_28`, `theorem_2_28_real`, `theorem_2_28_sharp`, `theorem_2_28_printed_false` | Repaired + counterexample (see `## Formalization Notes`) |
| Theorem 3.4 (`him-thm-3.4`) | `cited_kayumov_ponnusamy_quad` | Proved |
| Theorem 3.6 (`th-2.13`) | `polyP`, `improvedBohrEq5`, `existsUnique_root_improvedBohrEq5`, `theorem_2_13`, `theorem_2_13_sharp` | Proved |
| Corollary 3.9 (`cor-3.4`) | `corollary_3_4`, `corollary_3_4_sharp`, `corollary_3_4_printed_valid`, `corollary_3_4_printed_not_sharp` | Repaired + counterexample (see `## Formalization Notes`) |
| Theorem 3.12 (`th-2.16`) | `improvedBohrEq6`, `existsUnique_root_improvedBohrEq6`, `theorem_2_16`, `theorem_2_16_sharp`, `theorem_2_16_printed_valid`, `theorem_2_16_printed_not_sharp` | Repaired + counterexample (see `## Formalization Notes`) |
| Theorem 4.1 (`him-thm-4.1`) | `cited_refined_bohr_one`, `cited_refined_bohr_one_sharp`, `cited_refined_bohr_two`, `cited_refined_bohr_two_sharp` | Proved |
| Theorem 4.2 (`th-2.19`) | `refinedBohrEq7`, `existsUnique_root_refinedBohrEq7`, `theorem_2_19`, `theorem_2_19_sharp` | Proved |
| Theorem 4.5 (`th-2.22`) | `refinedBohrQ`, `refinedBohrEq8`, `existsUnique_root_refinedBohrEq8`, `theorem_2_22`, `theorem_2_22_sharp` | Proved |
| Theorem 4.8 (`th-2.25`) | `refinedBohrR`, `refinedBohrEq9`, `existsUnique_root_refinedBohrEq9`, `theorem_2_25`, `theorem_2_25_sharp`, `theorem_2_25_printed_no_root` | Repaired + counterexample (see `## Formalization Notes`) |
| Theorem 5.1 (`th-2.31`) | `bohrTypeEq10`, `existsUnique_root_bohrTypeEq10`, `theorem_2_31`, `theorem_2_31_sharp` | Proved |

## Canonical Carriers

- Unit disk $\mathbb{D}$: `Metric.ball (0 : ℂ) 1`
- Maclaurin coefficients: `Complex.taylorCoeffAtZero`
- Harmonicity, Wirtinger derivatives, complex Jacobian, sense-preservation:
  `InnerProductSpace.HarmonicOnNhd`, `Complex.planarWirtingerDeriv`,
  `Complex.planarWirtingerDerivBar`, `Complex.complexJacobian`, `Complex.IsSensePreservingOn`
- Carathéodory class: `Complex.IsNormalizedCaratheodory`
- Boundary distance: `Metric.infDist (harmonicMap h g 0) (frontier (harmonicMap h g '' Metric.ball (0 : ℂ) 1))`
- Subdisk area: `(MeasureTheory.volume (harmonicMap h g '' Metric.ball (0 : ℂ) r)).toReal`
- Dilogarithm $\mathrm{Li}_2$: `TauCeti.Polylog.polylog 2`

## Formalization Notes

Compiled source checked:
`Ahamed-Vasu-Himadri-p1_-12-12-2020.tex` (`arXiv:2012.06829v1`,
submitted 2020-12-12, by Molla Basir Ahamed, Vasudevarao Allu, and Himadri Halder).

Every entry below records a discrepancy in a compiled theorem or corollary statement that
fails under the paper's standing assumptions (`0 ≤ α < 1`, $f = h + \overline{g} \in
\mathcal{P}_{\mathcal{H}}^0(\alpha)$), together with a compiling formal counterexample on
genuine carriers and the sharp amended theorem in `namespace Papers.arxiv_2012_06829`.

---

### 1. Theorem 2.4 (`th-2.4`, Eq. `(2.6)`, lines 397–407)

- **Printed statement**: Eq. `(2.6)` (line 404) defines the radius $r_N(\alpha) \in (0, 1)$ as
  the smallest root of
  $$\bigl(r - 2(1 - \alpha)(r + \ln(1 - r))\bigr)^2 - 2(1 - \alpha)\!\left(\ln(2 - 2r) - 1 + \sum_{n=2}^{N-1} \frac{r^n}{n}\right) - 1 = 0$$
  and claims that $r_N(\alpha)$ is best possible for Eq. `(2.5)`.
- **Note**: The finite sum in printed Eq. `(2.6)` begins at $n = 2$ instead of $n = 1$,
  omitting the $n = 1$ term $r$ that appears in the proof's characteristic function $H_2(r)$
  (line 821, Eq. `(6.11)` on line 825) and in the numerical values of Table 2 (lines 421–423).
  Since $H_2^{\text{printed}}(r) = H_2(r) + 2(1 - \alpha) r > H_2(r)$ for all $r \in (0, 1)$,
  the unique root $r_{\text{printed}}$ of printed Eq. `(2.6)` is strictly smaller than the
  unique root $r_0$ of $H_2(r) = 0$. Inequality `(2.5)` remains valid on $[0, r_0]$ for every
  $f \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ and is strict at $r_{\text{printed}}$ even for
  the extremal mapping $f_\alpha$, so $r_{\text{printed}}$ is not best possible for any
  $\alpha \in [0, 1)$ and $N \ge 2$.
- **Formal counterexample**: `Papers.arxiv_2012_06829.theorem_2_4_printed_root_lt`
  (with `existsUnique_root_bohrRogosinskiEq2Printed`, `existsUnique_root_bohrRogosinskiEq2`,
  and `isInClassPH0_extremalAnalytic`) in `Papers/arxiv_2012_06829/BohrRogosinski.lean`.
- **Formalization**: Starting the sum at $n = 1$ (`bohrRogosinskiEq2`, matching $H_2$) yields a
  valid and sharp Bohr–Rogosinski radius (`theorem_2_4`, `theorem_2_4_sharp`).

---

### 2. Theorem 2.10 (`th-2.28`, Eqs. `(2.11)`–`(2.12)`, lines 525–535; proof Eq. `(6.16)`, line 881)

- **Printed statement**: Eq. `(2.11)` (line 528) asserts
  $$r + |h(r)|^p + \sum_{n=2}^{\infty} (|a_n| + |b_n|) r^n \le d(f(0), \partial f(\mathbb{D}))$$
  for $r \le r_p(\alpha)$, where $r_p(\alpha) \in (0, 1)$ is the smallest root of Eq. `(2.12)`
  (line 532):
  $$r^p + r - 1 - 2(1 - \alpha)\bigl(r - 1 + \ln(2 - 2r)\bigr) = 0.$$
- **Note**: In Eq. `(6.16)` (line 881) of the proof, $|h(r)|^p$ is replaced by $r^p$.
  However, for the extremal function $f_\alpha(z) = h_\alpha(z) = z - 2(1 - \alpha)(z + \log(1 - z)) \in \mathcal{P}_{\mathcal{H}}^0(\alpha)$ (Eq. `(6.7)`),
  $$|h_\alpha(r)| = r - 2(1 - \alpha)(r + \ln(1 - r)) > r \qquad \text{for every } r \in (0, 1),$$
  so $|h_\alpha(r)|^p > r^p$ for every $p > 0$. Evaluating Eq. `(2.11)` at $f = f_\alpha$ and
  $r = r_p^{\text{printed}}(\alpha)$ strictly exceeds $d(f_\alpha(0), \partial f_\alpha(\mathbb{D})) = 1 + 2(1 - \alpha)(\ln 2 - 1)$ for all $\alpha \in [0, 1)$ and $p > 0$.
- **Formal counterexample**: `Papers.arxiv_2012_06829.theorem_2_28_printed_false`
  (with `isInClassPH0_extremalAnalytic` and `existsUnique_root_bohrRogosinskiEq4Printed`) in
  `Papers/arxiv_2012_06829/BohrRogosinski.lean`.
- **Formalization**: Replacing $r^p$ in Eq. `(2.12)` by the sharp upper bound
  $\bigl(r - 2(1 - \alpha)(r + \ln(1 - r))\bigr)^p$ (`bohrRogosinskiEq4`) restores a valid and
  sharp theorem (`existsUnique_root_bohrRogosinskiEq4`, `theorem_2_28`, `theorem_2_28_real`,
  `theorem_2_28_sharp`).

---

### 3. Corollary 3.9 (`cor-3.4`, Eq. `(3.11)`, lines 618–628)

- **Printed statement**: Specializing Theorem 3.6 to $N = 1$ ($P(w) = w$), Eq. `(3.11)`
  (line 625) defines $r_\alpha \in (0, 1)$ as the smallest root of
  $$r^2 + r - 1 - 2(1 - \alpha)(3 - 2\alpha)\bigl(r + \ln(1 - r)\bigr) - 2(1 - \alpha)(\ln 2 - 1) = 0$$
  and claims that $r_\alpha$ is best possible for Eq. `(3.10)`.
- **Note**: Setting $N = 1$ in Eq. `(3.8)` of Theorem 3.6 produces
  $$r^2 + r - 1 - 2(1 - \alpha)(r + \ln(1 - r)) - 4(1 - \alpha)^2\bigl(r^2 + \ln(1 - r^2)\bigr) - 2(1 - \alpha)(\ln 2 - 1) = 0.$$
  Printed Eq. `(3.11)` replaces $r^2 + \ln(1 - r^2)$ by $r + \ln(1 - r)$ and combines the two
  logarithmic terms into $-2(1 - \alpha)(3 - 2\alpha)(r + \ln(1 - r))$. Because
  $-(r^2 + \ln(1 - r^2)) < -(r + \ln(1 - r))$ on $(0, 1)$, the printed root $r_p$ is strictly
  smaller than the true sharp $N = 1$ root $r_1$ for every $\alpha \in [0, 1)$ (in fact Table 8
  lists values smaller than the $N = 2$ roots of Table 7). Inequality `(3.10)` still holds on
  $[0, r_p]$ (`corollary_3_4_printed_valid`), but continues to hold throughout $(r_p, r_1]$, so
  the printed root $r_p$ is not best possible.
- **Formal counterexample**: `Papers.arxiv_2012_06829.corollary_3_4_printed_not_sharp`
  (with `existsUnique_root_corollary34PrintedEq` and `existsUnique_root_improvedBohrEq5`) in
  `Papers/arxiv_2012_06829/ImprovedBohr.lean`.
- **Formalization**: Specializing `improvedBohrEq5` to $N = 1$ yields the sharp corollary
  (`corollary_3_4`, `corollary_3_4_sharp`).

---

### 4. Theorem 3.12 (`th-2.16`, Eq. `(3.14)`, lines 653–662)

- **Printed statement**: Eq. `(3.14)` (line 660) defines $r_\alpha \in (0, 1)$ as the smallest
  root of
  $$r - 1 - 2(1 - \alpha)\bigl(r - 1 + \ln(2 - 2r)\bigr) + 4(1 - \alpha^2)\bigl(\mathrm{Li}_2(r) - r\bigr) = 0$$
  and claims that $r_\alpha$ is best possible for Eq. `(3.13)`.
- **Note**: Printed Eq. `(3.14)` has coefficient $4(1 - \alpha^2)$ in place of the
  coefficient $4(1 - \alpha)^2$ derived in the proof's function $H_6(r)$ (line 953 and
  Eq. `(6.25)` on line 956). For every $\alpha \in (0, 1)$ and $r \in (0, 1)$,
  $$4(1 - \alpha^2) - 4(1 - \alpha)^2 = 8\alpha(1 - \alpha) > 0 \quad \text{and} \quad \mathrm{Li}_2(r) - r > 0,$$
  so the printed root $r_p$ is strictly smaller than the true sharp root $r_0$ of $H_6(r) = 0$.
  Inequality `(3.13)` still holds on $[0, r_p]$ (`theorem_2_16_printed_valid`), but continues to
  hold throughout $(r_p, r_0]$, giving a counterexample to the sharpness claim for every $\alpha \in (0, 1)$.
- **Formal counterexample**: `Papers.arxiv_2012_06829.theorem_2_16_printed_not_sharp`
  (with `existsUnique_root_improvedBohrEq6Printed` and `existsUnique_root_improvedBohrEq6`) in
  `Papers/arxiv_2012_06829/ImprovedBohr.lean`.
- **Formalization**: Replacing $4(1 - \alpha^2)$ by $4(1 - \alpha)^2$ (`improvedBohrEq6`,
  matching $H_6$) gives the valid and sharp theorem (`theorem_2_16`, `theorem_2_16_sharp`).

---

### 5. Theorem 4.8 (`th-2.25`, Eq. `(4.10)`, lines 726–736)

- **Printed statement**: Eq. `(4.10)` (line 733) defines $r_\alpha \in (0, 1)$ as the smallest
  root in $(0, 1)$ of
  $$r - \frac{\bigl(1 - (|a_2| + |b_2|)^2\bigr) r}{1 - (|a_2| + |b_2|) r} - 2(1 - \alpha)\!\left(r + \frac{r^2}{2} - 1 + \ln(2 - 2r)\right) = 0.$$
- **Note**: Compared with the proof's function $H_9(r)$ (line 1042, Eq. `(6.34)` on
  line 1046), printed Eq. `(4.10)` omits the constant term $-1$, flips the sign before the
  rational term, and replaces the numerator factor $1 - (1 + c - c^2) = c^2 - c$ (where
  $c = |a_2| + |b_2|$) by $1 - c^2$. For $\alpha = 0$ and the extremal function
  $f_0 \in \mathcal{P}_{\mathcal{H}}^0(0)$ (which satisfies $c = |a_2| + |b_2| = 1$), the
  rational term vanishes and the printed left-hand side simplifies to
  $$2(1 - \ln 2) + r + 2\!\left(-\left(r + \frac{r^2}{2} + \ln(1 - r)\right)\right) > 0 \qquad \text{for all } r \in (0, 1),$$
  so printed Eq. `(4.10)` has no root in $(0, 1)$.
- **Formal counterexample**: `Papers.arxiv_2012_06829.theorem_2_25_printed_no_root` in
  `Papers/arxiv_2012_06829/RefinedBohr.lean`.
- **Formalization**: Using the proof's defining equation $H_9(r) = 0$ (`refinedBohrEq9`) yields
  a unique root in $(0, 1)$ for every $0 \le \alpha < 1$ and $0 \le c \le 1 - \alpha$
  (`existsUnique_root_refinedBohrEq9`) and restores the valid, sharp theorem (`theorem_2_25`,
  `theorem_2_25_sharp`).

## Source & Attribution

- **Title**: *Bohr radius for certain close-to-convex harmonic mappings*
- **Author(s)**: Molla Basir Ahamed, Vasudevarao Allu, Himadri Halder
- **Copyright**: Copyright © 2020 Molla Basir Ahamed, Vasudevarao Allu, Himadri Halder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.06829 (`arXiv:2012.06829v1`); arXiv math.CV
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
