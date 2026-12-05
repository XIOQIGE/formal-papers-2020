# A Problem of Erdős Concerning Lattice Cubes (`arXiv:2011.15010`)

Lean 4 formalization of Chengcheng Yang's preprint *A Problem of Erdős Concerning Lattice Cubes* (`arXiv:2011.15010v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: Chengcheng Yang, *A Problem of Erdős Concerning Lattice Cubes*, `arXiv:2011.15010` (`arXiv:2011.15010v1`, submitted 2020-11-30).

During the Lean 4 formalization of `arXiv:2011.15010v1`, two statement discrepancies were identified in the compiled LaTeX source. In each case, the module suite includes a verified counterexample to the literal statement on the paper's canonical objects together with a proof of the sharp amended theorem.

---

### 1. Exact Order and Uniqueness for the $4 \times 4 \times 4$ Lattice Cube

- **Source location**: `partone.tex`, Subsection 2.3, Theorem 2.8 (lines 383–386) and Table 1 (line 409); also summarized in `abstract.tex` (line 2) and `conclusion.tex` (line 4) of `arXiv:2011.15010v1`.
- **Source statement**: Theorem 2.8 states that the order of a $4 \times 4 \times 4$ lattice grid is $47$ (equivalently, at least $17$ vertices must be removed to hit all eight-corner axis-aligned rectangular boxes) and that optimal configurations are not unique up to symmetry, exhibiting two non-equivalent $17$-removal configurations in Figures 24 and 26.
- **Explanation**: In the proof of Theorem 2.8, every pair of Z-layers must have at least $\alpha(2, 4) = 7$ removed vertices in their combined side diagram. Table 1 (`partone.tex`, lines 405–410) enumerates the lower-bound profiles `(a, b, c, d)` for the numbers of removed vertices across the four Z-layers:
  - `(0, 7, 7, 7)` with total `21`,
  - `(1, 6, 6, 6)` with total `19`,
  - `(2, 5, 5, 5)` with total `17`,
  - `(3, 4, 4, 4)` recorded on line 409 with total `19` rather than `3 + 4 + 4 + 4 = 15`.

  Because `3 + 4 + 4 + 4 = 15 < 17`, the layer profile `(3, 4, 4, 4)` achieves a strictly smaller hitting set: `hitting4Canonical` realizes the `(3, 4, 4, 4)` layer profile along each axis, with four pairwise layer unions of cardinality $7$ and two disjoint size-$4$ layer unions of cardinality $8$ (for example, $Z = 0 \cup Z = 1$ and $Z = 0 \cup Z = 2$), and every pairwise layer union hits every $2 \times 2$ rectangle.
- **Counterexample in Lean** (`Papers/arxiv_2011_15010/SmallCubes.lean`, inside `namespace Papers.arxiv_2011_15010`):
  - `hitting4Canonical : Finset (CubeVertex 4)` — explicit $15$-vertex subset of the $4 \times 4 \times 4$ lattice cube (`card_hitting4Canonical : #hitting4Canonical = 15`) hitting every axis-aligned rectangular box (`hitsAllBoxes3D_hitting4Canonical : HitsAllBoxes3D hitting4Canonical`).
  - `config4Canonical : Finset (CubeVertex 4)` — its $49$-vertex complement (`card_config4Canonical : #config4Canonical = 49`), which contains no axis-aligned rectangular box (`isBoxFree3D_config4Canonical : IsBoxFree3D config4Canonical`).
  - `minBoxHittingCard_four_ne_17 : minBoxHittingCard 4 ≠ 17` and `cubeOrder_four_ne_47 : cubeOrder 4 ≠ 47`.
- **Amended theorems in Lean** (`Papers/arxiv_2011_15010/SmallCubes.lean`):
  - **Global optimum and uniqueness**: `minBoxHittingCard_four : minBoxHittingCard 4 = 15`, `cubeOrder_four : cubeOrder 4 = 49`, `hittingEquiv_hitting4Canonical_of_card_eq_15`, and `configEquiv_of_isConfiguration3D_four` (proving that every $49$-vertex box-free configuration in `CubeVertex 4` is equivalent to `config4Canonical` under `cubeSymmGroup 4`).
  - **Sub-regime analyzed in Figures 24–26**: When at least one parallel layer contains at most $2$ removed vertices (rows 1–3 of Table 1), `seventeen_le_card_of_hitsAllBoxes3D_of_layer_le_two` proves `17 ≤ #M`, and `hitting4_17_edge` and `hitting4_17_diag` formalize the two $17$-vertex inclusion-minimal hitting sets (`isMinimalBoxHitting3D_hitting4_17_edge`, `isMinimalBoxHitting3D_hitting4_17_diag`) together with their non-equivalence under `cubeSymmGroup 4` (`not_hittingEquiv_hitting4_17_edge_diag`, `not_configEquiv_compl_hitting4_17_edge_diag`).

---

### 2. Asymptotic Remainder of $\alpha(k, 2k + 1)$ as $k \to \infty$

- **Source location**: `part2.tex`, Subsection 3.2, Theorem 3.6 (lines 492–498, specifically line 497, and proof line 547); also summarized in `abstract.tex` (line 2) and `conclusion.tex` (line 39) of `arXiv:2011.15010v1`.
- **Source statement**: After proving that for every positive integer $a$ and every positive integer $k$, $\alpha(k, 2k + 1) \le ((3a + 1)k + C) / a$ where $C$ depends on the congruence class of $k$ modulo $a$, line 497 concludes: *"In particular, $\alpha(k, 2k + 1)$ converges to $3k$ (plus a constant) as $k$ goes to infinity."*
- **Explanation**: For each fixed $a \ge 1$, the path-block construction establishes a linear upper bound $\alpha(k, 2k + 1) \le (3 + 1 / a) k + C_a(k \bmod a) / a$, whose leading slope $(3a + 1) / a$ converges to $3$ as $a \to \infty$ (as noted on `part2.tex`, line 490). However, the additive term $C_a(k \bmod a) / a$ grows on the order of $a$ as $a$ increases, so optimizing over $a$ yields an $O(\sqrt{k})$ additive remainder rather than a bounded constant. On the lower-bound side, partitioning rows by weight, taking the maximal weight-$2$ row closure (`OneStepReach`), decomposing into connected column-sharing components (`K0`/`K1`), and applying finite component averaging shows that any $(2k + 1) \times (2k + 1)$ $\{0, 1\}$-matrix avoiding $k \times k$ all-zero minors and having at most $3k + C$ ones must satisfy $k \le 4C^2 + 8C$; hence $\alpha(k, 2k + 1) - 3k \ge \Omega(\sqrt{k}) \to +\infty$.
- **Counterexample / disproof of literal additive convergence in Lean** (`Papers/arxiv_2011_15010/OddMiddleLowerBound.lean`, inside `namespace Papers.arxiv_2011_15010`):
  - `four_add_three_mul_le_alpha_odd_mid`: for all $k \ge 1$, $3k + 4 \le \alpha(k, 2k + 1)$.
  - `surplus_sq_lower_bound_of_hasNoZeroMinor`: for any $k \ge 1$ and any $(2k + 1) \times (2k + 1)$ $\{0, 1\}$-matrix $A$ with `HasNoZeroMinor k A` and `onesCount A ≤ 3 * k + C`, one has `k ≤ 4 * C ^ 2 + 8 * C`.
  - `tendsto_alpha_odd_mid_sub_three_mul_atTop`: `Filter.Tendsto (fun k : ℕ ↦ (alpha k (2 * k + 1) : ℤ) - 3 * (k : ℤ)) Filter.atTop Filter.atTop`.
  - `not_exists_add_bound_alpha_odd_mid`: `¬ ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → alpha k (2 * k + 1) ≤ 3 * k + C`.
  - `not_exists_tendsto_alpha_odd_mid_sub_three_mul`: `¬ ∃ c : ℝ, Filter.Tendsto (fun k : ℕ ↦ (alpha k (2 * k + 1) : ℝ) - 3 * (k : ℝ)) Filter.atTop (nhds c)`.
- **Amended theorems in Lean** (`Papers/arxiv_2011_15010/OddMiddleAsymptotics.lean`):
  - **General-$a$ congruence-class upper bound**: `alpha_odd_mid_le_general_trial` and `alpha_odd_mid_cast_le_general_trial` prove that for every $a \ge 1$ and $k \ge 1$, $\alpha(k, 2k + 1) \le ((3a + 1)k + C_a(k \bmod a)) / a$, where `trialGenConst a r` depends only on $a$ and $r = k \bmod a$.
  - **Asymptotic slope**: combining `alpha_odd_mid_cast_le_general_trial` with the lower bound `three_mul_add_one_le_alpha_odd_mid` ($3k + 1 \le \alpha(k, 2k + 1)$ for $k \ge 2$) yields `tendsto_alpha_odd_mid_div_atTop`:
    $$\lim_{k \to \infty} \frac{\alpha(k, 2k + 1)}{k} = 3.$$

## Source & Attribution

- **Title**: *A Problem of Erdős Concerning Lattice Cubes*
- **Author(s)**: Chengcheng Yang
- **Copyright**: Copyright © 2020 Chengcheng Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.15010 (`arXiv:2011.15010`, version `arXiv:2011.15010v1`, submitted 2020-11-30); arXiv math.CO (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems across Sections 1–4 of `arXiv:2011.15010v1` are formalized under standard Lean axioms inside `namespace Papers.arxiv_2011_15010`, with zero external axioms or unproven hypotheses:

1. **Cauchy–Schwarz upper bounds for 2D grids and 3D lattice cubes** (Section 1):
   - Maximum rectangle-free subset of an $N \times N$ grid has size $< \sqrt{2}\, N^{3/2}$, hence $O(N^{3/2})$ (`gridOrder2D_lt_sqrt_two_mul_rpow`, `gridOrder2D_isBigO`).
   - Maximum box-free subset of an $N \times N \times N$ lattice cube has size $< 2\, N^{11/4}$, hence $O(N^{11/4})$ (`cubeOrder_lt_two_mul_rpow`, `cubeOrder_isBigO`).
2. **Symmetries and box-preserving bijections** (Subsection 2.1):
   - Exact $N = 2$ order $\mathrm{cubeOrder}(2) = 7$ with $8$ symmetry-equivalent configurations (`cubeOrder_two`, `card_configurations_two`, `configEquiv_of_isConfiguration3D_two`).
   - Counts of parallel layers ($3N$), rotational symmetries ($24$), and reflectional symmetries ($10$) for $N \ge 2$, and invariance of box-free configurations under the wreath-product symmetry group $G = S_N \wr S_3$ (`cubeSymmGroup`).
   - Full classification of the group $H$ of box-preserving bijections (`boxPreservingGroup`): $G < H = S_8$ for $N = 2$ (`cubeSymmGroup_lt_boxPreservingGroup_two`) and $H = G$ for all $N \ge 3$ (`boxPreservingGroup_eq_cubeSymmGroup`), together with the two-dimensional classification (`rectPreservingGroup2D_eq_gridSymmGroup2D`).
3. **Side diagrams and discrete cases $N = 3, 4$** (Subsections 2.2–2.3):
   - Equivalence between hitting all 3D boxes and hitting all 2D rectangles in every pair of parallel layers (`hitsAllBoxes3D_iff_pairSideDiagram_of_axis`), plus the 2D grid–matrix equivalence $\mathrm{gridOrder2D}(N) = N^2 - \alpha(2, N)$ (`gridOrder2D_eq_sq_sub_alpha_two`).
   - Exact $N = 3$ order $\mathrm{cubeOrder}(3) = 22$ ($5$ removed vertices) and uniqueness up to cube symmetry (`cubeOrder_three`, `configEquiv_of_isConfiguration3D_three`).
   - Exact $N = 4$ order $\mathrm{cubeOrder}(4) = 49$ ($15$ removed vertices) and uniqueness up to cube symmetry (`cubeOrder_four`, `configEquiv_of_isConfiguration3D_four`), alongside the restricted $17$-removal lower bound and two non-equivalent $17$-vertex inclusion-minimal hitting sets (`seventeen_le_card_of_hitsAllBoxes3D_of_layer_le_two`, `not_hittingEquiv_hitting4_17_edge_diag`; see `## Formalization Notes` §1).
4. **Extremal $\{0, 1\}$-matrices avoiding $k \times k$ all-zero minors** (Sections 3, 3.1, 3.2, and 4):
   - Base values $\alpha(1, n) = n^2$, $\alpha(n, n) = 1$, and $\alpha(n - 1, n) = 3$ (`alpha_one`, `alpha_self`, `alpha_sub_one`).
   - Large-$k$ regime $n / 2 < k \le n$: $\alpha(k, n) = 2(n - k) + 1$ with uniqueness up to row and column permutations (`alpha_eq_two_mul_sub_add_one`, `rowColEquiv_diagOnesMatrix_of_onesCount_eq`).
   - Even middle point $n = 2k$ ($k \ge 2$): $\alpha(k, 2k) = 3k + 1$ with uniqueness up to row and column permutations (`alpha_even_mid`, `rowColEquiv_evenMidMatrix_of_onesCount_eq`).
   - Odd middle point $n = 2k + 1$: exact small-$k$ values $\alpha(2, 5) = 13$, $\alpha(3, 7) = 16$, $\alpha(4, 9) = 20$, and $\alpha(5, 11) = 23$ (`alpha_two_five`, `alpha_three_seven`, `alpha_four_nine`, `alpha_five_eleven`), uniqueness up to row and column permutations at $(3, 7)$ (`rowColEquiv_trial2OddMatrix_three_of_onesCount_eq`), non-uniqueness of extremal matrices at $(2, 5)$ and $(4, 9)$ (`exists_non_rowColEquiv_two_five`, `exists_non_rowColEquiv_four_nine`, `exists_non_rowColEquiv_four_nine_twenty`), Trial 1 bound $\alpha(k, 2k + 1) \le 4k + 5$ (`alpha_odd_mid_le_four_mul_add_five`), Trial 2 parity bounds $(7k + 11) / 2$ and $(7k + 12) / 2$ (`alpha_odd_mid_le_trial2`), Trial 3 modulo-$3$ bounds $(10k + C_{k \bmod 3}) / 3$ and specializations at $k = 19, 20, 21$ (`alpha_odd_mid_le_trial3_mod3`, `alpha_19_39_le`, `alpha_20_41_le`, `alpha_21_43_le`), general-$a$ congruence-class bound $\alpha(k, 2k + 1) \le ((3a + 1)k + C_a(k \bmod a)) / a$ (`alpha_odd_mid_le_general_trial`), asymptotic slope $\lim_{k \to \infty} \alpha(k, 2k + 1) / k = 3$ (`tendsto_alpha_odd_mid_div_atTop`), divergence of the additive surplus $\alpha(k, 2k + 1) - 3k \to +\infty$ (`tendsto_alpha_odd_mid_sub_three_mul_atTop`; see `## Formalization Notes` §2), and the complementary 2D bound $n^2 - \alpha(2, n) = O(n^{3/2})$ (`sq_sub_alpha_two_isBigO`).

## Module Map

| Source section | Lean module | Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2011_15010.lean` | Public re-export of all paper modules |
| §1, §2.1, §2.2 (`partone.tex`) | `Papers/arxiv_2011_15010/LatticeCubeDefs.lean` | 2D/3D lattice carriers, $N = 2$ exact order, Cauchy–Schwarz $O(N^{3/2})$ and $O(N^{11/4})$ bounds (Lemma 1.1), parallel layers, rotations, reflections (Lemmas 2.1–2.3), wreath-product symmetry group $G$, and side diagrams (Lemma 2.7) |
| §2.1 (`partone.tex`) | `Papers/arxiv_2011_15010/SymmetryTheorem.lean` | Classification of 3D box-preserving bijections ($G < H$ at $N = 2$; $H = G$ for $N \ge 3$) and 2D rectangle-preserving bijections (Theorem 2.4) |
| §2.2, §2.3 (`partone.tex`) | `Papers/arxiv_2011_15010/SmallCubes.lean` | 2D grid–matrix bridge, rectangle dot-count lemma (Lemma 2.6), $N = 3$ order $22$ and uniqueness (Theorem 2.5), $N = 4$ order $49$ and uniqueness, and $17$-vertex inclusion-minimal hitting sets (Theorem 2.8) |
| §3, §3.1 (`part0.tex`, `part1.tex`) | `Papers/arxiv_2011_15010/MinorDefs.lean` | $\{0, 1\}$-matrix minor definitions, row/column equivalence, $\alpha(1, n) = n^2$, $\alpha(n, n) = 1$, and $\alpha(k, 2k) = 3k + 1$ (Theorem 3.2) |
| §3.1 (`part1.tex`) | `Papers/arxiv_2011_15010/ExactAlphas.lean` | Uniqueness of `evenMidMatrix k` up to row and column permutations for $n = 2k$, $k \ge 2$ (Theorem 3.2) |
| §3 (`part0.tex`) | `Papers/arxiv_2011_15010/LargeKAlphas.lean` | Exact value $\alpha(k, n) = 2(n - k) + 1$ and uniqueness for $n / 2 < k \le n$ (Lemma 3.1), plus $\alpha(n - 1, n) = 3$ |
| §3.2 (`part2.tex`) | `Papers/arxiv_2011_15010/OddMiddleTrials.lean` | Trial 1 bound $\alpha(k, 2k + 1) \le 4k + 5$ (Lemma 3.3), exact value $\alpha(2, 5) = 13$, Trial 2 parity bounds (Lemma 3.4), and $\alpha(3, 7) \le 16$, $\alpha(4, 9) \le 20$ |
| §3.2, §4 (`part2.tex`, `conclusion.tex`) | `Papers/arxiv_2011_15010/OddMiddleAsymptotics.lean` | Path block $Q_a$, Trial 3 modulo-$3$ bounds (Lemma 3.5) and $k = 19, 20, 21$ specializations, general-$a$ congruence-class bound, and $\lim_{k \to \infty} \alpha(k, 2k + 1) / k = 3$ (Theorem 3.6) |
| §3.2 (`part2.tex`) | `Papers/arxiv_2011_15010/OddMiddleLowerBound.lean` | Quantitative lower bounds $3k + 4 \le \alpha(k, 2k + 1)$, $16 \le \alpha(3, 7)$, $20 \le \alpha(4, 9)$, $23 \le \alpha(5, 11)$, $(3, 7)$ canonical block reduction, and $k \le 4C^2 + 8C$, proving $\alpha(k, 2k + 1) - 3k \to +\infty$ |
| §3.2, §4 (`part2.tex`, `conclusion.tex`) | `Papers/arxiv_2011_15010/SmallExamples.lean` | Exact values $\alpha(3, 7) = 16$ (with uniqueness), $\alpha(4, 9) = 20$, and $\alpha(5, 11) = 23$, non-equivalent extremal matrices at $(k, n) = (2, 5)$ and $(4, 9)$, and complementary 2D bound $n^2 - \alpha(2, n) = O(n^{3/2})$ |
