# Khovanskii's Theorem and Effective Results on Sumset Structure (`arXiv:2009.02140`)

Lean 4 formalization of **Michael J. Curran and Leo Goldmakher**, *Khovanskii's Theorem and Effective Results on Sumset Structure*, `arXiv:2009.02140` (*Discrete Analysis* 2021:27, DOI `10.19086/da.28814`).

## Formalization Notes

All main theorems of Michael J. Curran and Leo Goldmakher, *Khovanskii's Theorem and Effective Results on Sumset Structure* (`arXiv:2009.02140`, *Discrete Analysis* 2021:27, DOI `10.19086/da.28814`) — Theorem 1.1, Theorem 1.2, Theorem 1.3, Theorem 1.4, and Theorem 5.1 — hold as stated and are proved under standard Lean axioms. Two minor statement discrepancies in intermediate results of `CurranGoldmakher.tex` are recorded below together with compiling counterexamples and amended statements.

1. **Lemma 3.2 (`CurranGoldmakher.tex` lines 479–489, `arXiv:2009.02140`)**:
   - *Source statement*: Under the standing assumptions of Section 3 ($A \subset \mathbb{Z}^d$ finite such that $A - A$ generates $\mathbb{Z}^d$ additively and $\Delta_A$ is a $d$-dimensional simplex, and $\bm{\pi} \in \Pi$), if the minimal elements of $\mathcal{S}_{\bm{\pi}}$ are $(\bm{g}_1, H_1), \dots, (\bm{g}_n, H_n)$, then $\mathcal{S}_{\bm{\pi}}(t) = P(t) / (1 - t)^{d+1}$ for some $P \in \mathbb{Q}[t]$ with $\deg P \le (d + 1) \cdot \max_i (H_i) - d$.
   - *Discrepancy*: On the origin residue class $\bm{\pi} = \bm{0} \in \Pi$ (which the proof sets aside on line 497 because $(\bm{0}, 0)$ is the unique minimal element of $\mathcal{S}_{\bm{0}}$), one has $\max_i H_i = 0$ and $\mathcal{S}_{\bm{0}}(t) = 1 / (1 - t)^{d+1}$, so $P(t) = 1$ has $\deg P = 0$, whereas $(d + 1) \cdot 0 - d = -d < 0$ for every $d \ge 1$.
   - *Counterexample*: `Papers.arxiv_2009_02140.residueGenSeries_origin_counterexample` (`Papers/arxiv_2009_02140/EffectiveSimplex.lean`) on $A = \{0, 1\} \subset \mathbb{Z}^1$ ($d = 1$) at $\bm{\pi} = (0, 0) \in \Pi$.
   - *Amended statements*: `Papers.arxiv_2009_02140.residueGenSeries_degBound_of_notMem_vertexLattice` proves $\deg P \le (d + 1) \max_i H_i - d$ for every non-origin class $\bm{\pi} \notin \Lambda$, and `Papers.arxiv_2009_02140.residueGenSeries_degBound` proves $\deg P \le \max((d + 1) \max_i H_i - d, 0)$ across all residue classes. Theorem 1.4 (`Papers.arxiv_2009_02140.effectiveKhovanskii_simplex`) is unaffected.

2. **Proposition 5.5 (`CurranGoldmakher.tex` lines 1035–1038, `arXiv:2009.02140`)**:
   - *Source statement*: Under the standing assumptions of Section 5 ($A \subset \mathbb{Z}$ finite with $\min A = 0$, $\max A = b$, and $\gcd A = 1$), for $0 \le a < b$ with virtual generator $(g_a, h_a) \in \mathbb{N}^2$ of $A$ and virtual generator $(g'_r, h'_r) \in \mathbb{N}^2$ of $b - A$, the statement writes $h_a = h'_{b - a}$ and $g'_{b - a} = g_a - b h_a$.
   - *Discrepancy*: At $a = 0$, $b - a = b$ lies outside $\{0, \dots, b - 1\}$ and reduces modulo $b$ to $(b - a) \bmod b = 0$. For $1 \le a < b$, because $b - A \subseteq \mathbb{N}$ has virtual generators in $\mathbb{N}^2$ (whereas the proof on line 1046 works in the cone over $A - b = -(b - A)$), the virtual generator of $b - A$ satisfies $g'_{(b - a) \bmod b} = b h_a - g_a$ rather than $g_a - b h_a$ (so $-g'_{(b - a) \bmod b} = g_a - b h_a$, matching the exponent used in the proof of Theorem 5.1 on line 1063).
   - *Counterexample*: `Papers.arxiv_2009_02140.prop_vgsym_paper_sign_discrepancy` (`Papers/arxiv_2009_02140/VirtualGenerators.lean`) on $A = \{0, 2, 5\}$ ($b = 5$, $\min A = 0$, $\max A = 5$, $\gcd A = 1$) at $a = 4$, where $(g_4, h_4) = (4, 2)$ and $(g'_1, h'_1) = (6, 2)$ for $5 - A = \{0, 3, 5\}$, so $g'_1 = 6 \ne -6 = g_4 - 5 h_4$.
   - *Amended statement*: `Papers.arxiv_2009_02140.virtualGenerator_reflect` (`Papers/arxiv_2009_02140/VirtualGenerators.lean`) proves $h'_{(b - a) \bmod b} = h_a$ and $g'_{(b - a) \bmod b} = b h_a - g_a$ for all $0 \le a < b$.

## Source & Attribution

- **Title**: *Khovanskii's Theorem and Effective Results on Sumset Structure*
- **Author(s)**: Michael J. Curran, Leo Goldmakher
- **Copyright**: Copyright © 2020–2021 Michael J. Curran, Leo Goldmakher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2009.02140 (`arXiv:2009.02140`, updated 22 December 2021); published in *Discrete Analysis* 2021:27, DOI `10.19086/da.28814` (23 December 2021; initial arXiv posting `arXiv math.NT`, 4 September 2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, corollaries, main theorems, remarks, and worked examples in the compiled TeX source (`CurranGoldmakher.tex`, corresponding to the *Discrete Analysis* 2021:27 publication) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero unproved conjecture hypotheses.

- All five main theorems — **Theorem 1.1**, **Theorem 1.2**, **Theorem 1.3**, **Theorem 1.4**, and **Theorem 5.1** — hold verbatim as stated in the paper.
- Two minor statement discrepancies in intermediate results — the origin residue class $\bm{\pi} = \bm{0}$ in **Lemma 3.2** and the sign of $g'_{(b - a) \bmod b}$ for $b - A \subseteq \mathbb{N}$ in **Proposition 5.5** — are documented in `## Formalization Notes` with compiling counterexamples and sharp amended statements.
- Section 7 discusses informal open questions on higher-dimensional Brion formulas and sharper phase-transition thresholds (Eq. (28)) that are not assumed by any result in the paper; both concrete planar trivariate generating-series identities (Eq. (29) and Eq. (30)) in Section 7 are proved in full in `PlanarExamples.lean`.

## Module Map

### Reusable Additive Combinatorics Prerequisites (`PaperLib`)

- `PaperLib/Combinatorics/Additive/SumsetPolynomial.lean`: Nathanson–Ruzsa polynomiality theorem (`Finset.khovanskiiPoly`) for iterated sumsets $hA$ in arbitrary commutative monoids via Dickson's lemma on lexicographically minimal representations, inclusion–exclusion over weight simplices, and `Polynomial.preHilbertPoly`.
- `PaperLib/Combinatorics/Additive/Khovanskii.lean`: Khovanskii's sumset polynomial growth, degree, and leading-coefficient volume theorem for finite subsets $A \subseteq \mathbb{Z}^d$ (`Finset.khovanskii_sumset_polynomial_growth`, `Finset.leadingCoeff_khovanskiiPoly_eq_volume_of_closure_sub_eq_top`) via Ehrhart upper bounds and barycentric floor-rounding absorption.

### Paper Formalization (`Papers/arxiv_2009_02140/` under `namespace Papers.arxiv_2009_02140`)

- `Papers/arxiv_2009_02140/LiftedCone.lean`: convex hull $\Delta_A$, extreme-point vertex finset `simplexVertices`, difference-set lattice generation `GeneratesIntLattice`, normalized lattice volume integrality `normalizedVolumeNat`, lifted cone $\mathcal{C}_A$ (`coneOver`), cardinality generating series $\mathcal{C}_A(t)$ (`cardGenSeries`, Definition 1 / Eq. (4)), translations, and cone-shearing automorphisms.
- `Papers/arxiv_2009_02140/VertexLattice.lean`: lifted vertex lattice $\Lambda$ (`vertexLattice`), nonnegative vertex cone $\Lambda^+$ (`vertexCone`), half-open fundamental parallelepiped $\Pi$ (`fundamentalParallelepiped`), coset bijection $\Pi \simeq (\mathbb{Z}^d \times \mathbb{Z}) / \Lambda$, and index-volume identity $[(\mathbb{Z}^d \times \mathbb{Z}) : \Lambda] = \mathrm{vol}(\Delta_A) \cdot d!$.
- `Papers/arxiv_2009_02140/ResidueMinimal.lean`: residue classes $\mathcal{S}_{\bm{\pi}}$ (`residueClass`), minimal elements (`IsMinimalInResidue`), poset characterization, minimal-element height bound $M \le \mathrm{vol}(\Delta_A) \cdot d! - 1$ (**Lemma 3.1**), finiteness of minimal elements, residue generating series $\mathcal{S}_{\bm{\pi}}(t)$, and shifted-cone intersection bounds.
- `Papers/arxiv_2009_02140/EffectiveSimplex.lean`: rational generating series $\mathcal{S}_{\bm{\pi}}(t) = P(t)/(1 - t)^{d+1}$ and numerator degree bounds (**Lemma 3.2**, plus origin counterexample `residueGenSeries_origin_counterexample`), and **Theorem 1.4** (`effectiveKhovanskii_simplex`).
- `Papers/arxiv_2009_02140/WarmupExamples.lean`: simplicial $(d + 2)$-element proof of Theorem 1.2 (Section 2), coprime three-element sets $\{0, a, b\}$ (`threeElementExample`, exact quadratic-to-linear transition at $b - 2$), and the four-element example $\{0, 1, 7, 8\}$ (`fourElementExample`, Figure 1).
- `Papers/arxiv_2009_02140/SimplexStructure.lean`: explicit minimal-element sumset decomposition for all $h \in \mathbb{N}$ (**Proposition 4.1**, `explicit_sumsets_simplex`), vertex tangent cones $T_{\bm{v}}(A)$ (`tangentCone`, Definition 2 and Eq. (7)), minimal-element shearing bijection (**Lemma 4.2**, `minimalInResidueShearEquiv`), $\{0, 1, 3, 4\}$ vs. $\{0, 1, 2, 3, 4\}$ example (Figure 2), and **Theorem 1.3** (`simplex_sumset_structure`, Eq. (2)).
- `Papers/arxiv_2009_02140/VirtualGenerators.lean`: one-dimensional residue classes $\mathcal{S}_a$, unique virtual generators $(g_a, h_a)$ and finite extraneous sets $E_a$ (**Proposition 5.2**, `existsUnique_virtualGenerator`), height bounds $h_a \le b - 1$ (Eq. (18)) and $h \le 2b - 5$ (**Corollary 5.3**, `height_le_two_mul_sub_five_of_mem_extraneousSet`), tangent-cone coset decomposition (**Proposition 5.4**, `tangentConeInt_zero_eq_iUnion_virtualGenerator`), reflection symmetry (**Proposition 5.5**, `virtualGenerator_reflect`, plus `prop_vgsym_paper_sign_discrepancy`), and worked example $\{0, 1, 7, 8\}$ at $a = 4$.
- `Papers/arxiv_2009_02140/BrionFormula.lean`: rational generating functions $\sigma_S(x) \in \mathbb{Q}(x)$ (Eqs. (13)–(14)), formal Laurent expansions of $T_0(A)$ and $T_b(A)$, bivariate cone series $\mathcal{C}_A(x, t)$ and rational decomposition (Eqs. (17) and (19)), **Theorem 5.1** (`sumset_brion_formula`, Eq. (15)), and closed forms for $A = \{0, 2, 5\}$ for all $h \ge 3$ (`finsetRatFunc_nsmul_zero_two_five`).
- `Papers/arxiv_2009_02140/TruncatedCones.lean`: basis extraction for $(d + 2)$-element lattice-generating sets, basis cone $\Gamma$, truncated cones $C_k$ and shifted cones $A_{j, h}$ (Eq. (20)), quotient order $N$, intersection generator $\bm{w}$, threshold $H$, lifted infinite cones $\widetilde{A}_j$ (Eqs. (24)–(26)), **Lemma 6.1** (`inf'_shiftedTruncatedCone_eq_inter_min'_max'`), and **Lemma 6.2** (`shiftedTruncatedCone_inter_add_mul`, Eq. (27)).
- `Papers/arxiv_2009_02140/SmallSumsets.lean`: **Theorem 1.1** (`khovanskii_theorem`), alternating-sum cancellation over intervals (Eqs. (21)–(23)), identification $H = \mathrm{vol}(\Delta_A) \cdot d!$ (`phaseTransitionH_eq_normalizedVolumeNat`), **Theorem 1.2** in full generality (`dplus2_sumset_cardinality`), unique representation below $H$ (`existsUnique_sum_rep_of_card_eq_add_two_lt`), and general $(1 - X)^{d+2}\mathcal{C}_A(X) = 1 - X^D$.
- `Papers/arxiv_2009_02140/PlanarExamples.lean`: character-weighted cone generating series `mul_weightedConeGenSeries_insert`, the Section 7 non-simplicial quadrilateral $A = \{(0, 0), (-1, 1), (1, 2), (4, 0)\}$ (`planarConeGenSeries_sec7QuadExample`, Eq. (29)), the non-unimodular $2$-simplex $B = \{(0, 0), (1, 2), (2, 1), (3, 1)\}$ (`planarConeGenSeries_sec7SimplexExample`, Eq. (30)), and joint instantiation of Theorems 1.1–1.4 (`sec7SimplexExample_joint_theorems`).

## Main Results Correspondence

| Paper Result | Lean Declaration (`Papers.arxiv_2009_02140`) | Module |
|:--- |:--- |:--- |
| Theorem 1.1 | `khovanskii_theorem`, `khovanskii_theorem_degree` | `SmallSumsets.lean` |
| Theorem 1.2 | `dplus2_sumset_cardinality`, `card_nsmul_of_card_eq_add_two_lt_general`, `card_nsmul_of_card_eq_add_two_ge_general` | `SmallSumsets.lean` |
| Theorem 1.3 | `simplex_sumset_structure`, `simplex_sumset_structure_indexed` | `SimplexStructure.lean` |
| Theorem 1.4 | `effectiveKhovanskii_simplex`, `effectiveKhovanskii_simplex_natDegree_le` | `EffectiveSimplex.lean` |
| Lemma 3.1 | `minHeightBound`, `finite_isMinimalInResidue` | `ResidueMinimal.lean` |
| Lemma 3.2 | `residueGenSeries_degBound_of_notMem_vertexLattice`, `residueGenSeries_degBound` | `EffectiveSimplex.lean` |
| Proposition 4.1 | `explicit_sumsets_simplex`, `explicit_sumsets_simplex_indexed` | `SimplexStructure.lean` |
| Lemma 4.2 | `minimalInResidueShearEquiv`, `ncard_minimalInResidue_sub_liftPoint` | `SimplexStructure.lean` |
| Theorem 5.1 | `sumset_brion_formula` | `BrionFormula.lean` |
| Proposition 5.2 | `existsUnique_virtualGenerator`, `finite_extraneousSet` | `VirtualGenerators.lean` |
| Corollary 5.3 (`h ≤ 2b - 5`) | `height_le_two_mul_sub_five_of_mem_extraneousSet` | `VirtualGenerators.lean` |
| Proposition 5.4 | `tangentConeInt_zero_eq_iUnion_virtualGenerator` | `VirtualGenerators.lean` |
| Proposition 5.5 | `virtualGenerator_reflect` | `VirtualGenerators.lean` |
| Lemma 6.1 | `inf'_shiftedTruncatedCone_eq_inter_min'_max'` | `TruncatedCones.lean` |
| Lemma 6.2 | `shiftedTruncatedCone_inter_add_mul` | `TruncatedCones.lean` |
