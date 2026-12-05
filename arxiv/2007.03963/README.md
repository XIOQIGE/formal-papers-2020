# Additive Conjucyclic Codes over $\mathbb{F}_{q^2}$

## Source & Attribution

- **Title**: *Additive Conjucyclic Codes over $\mathbb{F}_{q^2}$: Trace Correspondence and Applications to Quantum Codes* (compiled LaTeX manuscript title: *Additive Conjucyclic Codes over $\mathbb{F}_{q^2}$: A Trace Correspondence and Quantum Error-Correction*)
- **Author(s)**: Jingjie Lv, Xian Lian, Ruihu Li, Hanxu Hou
- **Copyright**: Copyright © 2026 Jingjie Lv, Xian Lian, Ruihu Li, Hanxu Hou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.03963 (`arXiv:2007.03963v3`, submitted 2026-03-28, updated 2026-03-31; `Template-AIMS_Mathematics.tex`); arXiv cs.IT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, remarks, and worked examples of `arXiv:2007.03963v3` (`Template-AIMS_Mathematics.tex`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry` placeholders.

All declarations reside in `namespace Papers.arxiv_2007_03963`, building on canonical coding-theory and finite-field carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`TauCeti.LinearCode`, `TauCeti.IsCyclicCode`, `TauCeti.cyclicCodeOfGenPoly`, `TauCeti.card_cyclicCodes`, `TauCeti.LinearCode.IsGeneratorMatrix`, `TauCeti.symplecticForm`, `TauCeti.symplecticDual`, `TauCeti.symplecticHull`, `TauCeti.symplecticWeight`, `TauCeti.eaqeccEbits`, `TauCeti.eaqeccLogicalDim`, and `Set.hammingMinDist`).

## Module Map

- [`Papers/arxiv_2007_03963/Defs.lean`](Papers/arxiv_2007_03963/Defs.lean):
  - Frobenius conjugation `conj` ($\bar{\alpha} = \alpha^q$), primitive-element non-degeneracy lemmas, right conjucyclic shift `conjucyclicShift` ($T$), and **Definition 2.2** (`IsConjucyclicCode`).
  - **Definition 3.8** (`isAdditiveGeneratorMatrix`): $\mathbb{F}_q$-basis generator matrix of an additive code over $\mathbb{F}_{q^2}$.
  - **Proposition 4.1 & Equation (4.1)** (`alternatingInner`, `algebraMap_alternatingInner`, `alternatingInner_add_left`, `alternatingInner_smul_left`, `alternatingInner_add_right`, `alternatingInner_smul_right`, `alternatingInner_skew`, `alternatingInner_self`, `alternatingInner_nondegenerate`): nondegenerate alternating inner product $\langle u, v \rangle_{a,\beta}$.
  - **Remark 4.2** (`alternatingInner_eq_trace_of_card_two`): $q = 2$ specialization $\langle u, v \rangle_{a,\beta} = \mathrm{Tr}(\sum_i u_i \bar{v}_i)$.
  - **Definition 4.4** (`alternatingDual`): alternating dual code $\mathscr{C}^{\perp_{a,\beta}}$.
  - **Remark 4.11** (`traceEuclideanDual`): trace-Euclidean dual code $\mathscr{C}^{\mathrm{Tr}}$.
- [`Papers/arxiv_2007_03963/TraceIsomorphism.lean`](Papers/arxiv_2007_03963/TraceIsomorphism.lean):
  - **Proposition 3.1** (`traceCoordEquiv`): $\mathbb{F}_q$-linear isomorphism $\varphi_\beta : \mathbb{F}_{q^2} \simeqₗ[\mathbb{F}_q] \mathbb{F}_q \times \mathbb{F}_q$, $\varphi_\beta(\alpha) = (\mathrm{Tr}(\beta\alpha), \mathrm{Tr}(\bar{\beta}\alpha))$.
  - **Remark 3.2 / Equation (3.3)** (`traceCoordEquiv_symm_formula`, `traceCoordEquiv_symm_apply`): explicit inverse formula for $\varphi_\beta$.
  - **Equation (3.4)** (`traceInterleaveEquiv`, `traceFlatEquiv`): $\mathbb{F}_q$-linear isomorphism $\Psi_\beta = \varsigma \circ \Phi : \mathbb{F}_{q^2}^n \simeqₗ[\mathbb{F}_q] \mathbb{F}_q^{2n}$.
  - **Proposition 3.4** (`traceFlatEquiv_conjucyclicShift`, `traceFlatEquiv_iterate_conjucyclicShift`, `traceFlatEquiv_symm_iterate_cyclicShift`): $\Psi_\beta(T^i(\vec{\alpha})) = \sigma^i(\Psi_\beta(\vec{\alpha}))$ for all $i \ge 0$.
  - **Theorem 3.5** (`isConjucyclicCode_iff_isCyclicCode`, `symplecticWeight_traceInterleaveEquiv`, `hammingMinDist_eq_symplecticMinWeight`): bijective correspondence between $q^2$-ary additive conjucyclic codes of length $n$ and $q$-ary linear cyclic codes of length $2n$, together with $w_h(\mathscr{C}) = w_s(\Psi_\beta(\mathscr{C}))$.
- [`Papers/arxiv_2007_03963/DualityAndQuantum.lean`](Papers/arxiv_2007_03963/DualityAndQuantum.lean):
  - **Proposition 4.3** (`symplecticForm_traceInterleaveEquiv`, `symplecticForm_traceInterleaveEquiv_swap`, `symplecticForm_traceInterleaveEquiv_eq_zero_iff`, `symplecticInnerFlat_traceFlatEquiv`): symplectic–alternating compatibility $\langle \Psi_\beta(\vec{u}), \Psi_\beta(\vec{v}) \rangle_s = -\langle \vec{u}, \vec{v} \rangle_{a,\beta}$ and orthogonality preservation.
  - **Theorem 4.5** (`alternatingDual_eq_comap_symplecticDual`, `map_alternatingDual_eq_symplecticDual`, `alternatingDual_le_iff_symplecticDual_le`): $\mathscr{C}^{\perp_{a,\beta}} = \Psi_\beta^{-1}(\mathscr{D}^{\perp_s})$ and $\mathscr{C}^{\perp_{a,\beta}} \subseteq \mathscr{C} \iff \mathscr{D}^{\perp_s} \subseteq \mathscr{D}$.
  - **Lemma 4.12 & Theorem 4.13** (`stabilizerCode_of_symplecticDual_le`, `stabilizerCode_of_alternatingDual_le`): construction of pure $[[n, k - n, \ge w_h(\mathscr{C})]]_q$ nonbinary quantum stabilizer codes from alternating dual-containing additive conjucyclic codes.
- [`Papers/arxiv_2007_03963/EnumerationAndMatrices.lean`](Papers/arxiv_2007_03963/EnumerationAndMatrices.lean):
  - **Equation (3.5) & Theorem 3.7** (`X_pow_two_mul_sub_one_eq_prod`, `card_conjucyclicCodes_eq_pow_factors`, `fintypeCard_conjucyclicCodes_eq_pow_factors`): exact enumeration $(p^\ell + 1)^t$ of $\mathbb{F}_q$-linear additive conjucyclic codes of length $n$ over $\mathbb{F}_{q^2}$ when $2n = p^\ell n_0$, $\gcd(n_0, p) = 1$, and $x^{n_0} - 1 = \prod_{i=1}^t g_i(x)$.
  - **Theorem 3.9** (`conjucyclicGenMatrix`, `isAdditiveGeneratorMatrix_conjucyclicGenMatrix`): additive generator matrix $\widehat{G}$ with rows $T^i(\Psi_\beta^{-1}(\pmb{g}))$ ($0 \le i < 2n - k$).
  - **Lemma 4.6** (`cyclicSymplecticDualGenMatrix`, `isGeneratorMatrix_symplecticDual_of_cyclic`): generator matrix $H_s$ of $\mathscr{D}^{\perp_s}$ with rows $\tau(\sigma^i(\pmb{h^*}))$ ($0 \le i < k$).
  - **Theorem 4.7 & Remark 4.8** (`conjucyclicParityCheckMatrix`, `isAdditiveGeneratorMatrix_alternatingDual`, `mem_iff_alternatingInner_rows_eq_zero`): additive generator matrix $\widehat{H}_a$ of $\mathscr{C}^{\perp_{a,\beta}}$ and parity-check characterization of $\mathscr{C}$.
  - **Corollary 4.9 & Corollary 4.10** (`conjucyclicParityCheckMatrix_row_eq_charTwo`, `isConjucyclicCode_alternatingDual_of_char_two`): conjucyclic shift representation of $\widehat{H}_a$ and conjucyclicity of $\mathscr{C}^{\perp_{a,\beta}}$ when $\mathrm{char}(\mathbb{F}_{q^2}) = 2$.
  - **Remark 4.11** (`traceEuclideanDual_eq_frobenius_alternatingDual`, `isConjucyclicCode_traceEuclideanDual_of_card_two`): $\mathscr{C}^{\mathrm{Tr}} = (\mathscr{C}^{\perp_{a,\beta}})^2$ over $\mathbb{F}_4$.
- [`Papers/arxiv_2007_03963/Examples.lean`](Papers/arxiv_2007_03963/Examples.lean): Worked **Examples 3.3, 3.10, and 4.14** (including the explicit $\mathbb{F}_9 / \mathbb{F}_3$ trace correspondence, the $(11, 4^{12})_{16}$ alternating dual-containing additive conjucyclic code, and its $[[11, 1, \ge d]]_4$ pure quantum stabilizer code), together with supplementary worked examples retained from an earlier preprint draft.
- **Supplementary Extensions (earlier preprint draft, omitted in `v3`)**:
  - `largestSubfieldCyclicSubcode` (`Defs.lean`) and `embeddedSubfieldCyclicSubcode*` / `repeatHalfSubmodule` (`DualityAndQuantum.lean`): characterization of $\Psi_\beta(\mathcal{H}(\mathscr{C}))$ as the subcode of $\mathscr{D} = \Psi_\beta(\mathscr{C})$ with equal halves.
  - `example316*`, `example317*`, `example318*`, and `example49*` (`Examples.lean`): worked subfield-subcode examples and the $(11, 3^{12})_9$ length-$11$ conjucyclic code.

## Formalization Notes

- **Proposition 4.3 (odd-characteristic sign)**: Under Equations (2.3), (3.4), and (4.1), direct expansion gives
  $$\langle \Psi_\beta(\vec{u}), \Psi_\beta(\vec{v}) \rangle_s = (\beta^2 - \bar{\beta}^2)\sum_{i=0}^{n-1}(u_i\bar{v}_i - \bar{u}_i v_i) = -\langle \vec{u}, \vec{v} \rangle_{a,\beta},$$
  proved in `symplecticForm_traceInterleaveEquiv` and `symplecticInnerFlat_traceFlatEquiv`. Proposition 4.3 in the source text states $+\langle \vec{u}, \vec{v} \rangle_{a,\beta}$ due to reversed terms when expanding the trace product; both expressions agree in characteristic $2$ and induce the exact same orthogonality and dual codes in all characteristics (`symplecticForm_traceInterleaveEquiv_eq_zero_iff`). The positive-sign version with swapped arguments is also recorded in `symplecticForm_traceInterleaveEquiv_swap`.
- **Proposition 4.1 (odd-characteristic proof detail)**: The statement of Proposition 4.1 holds verbatim and all five properties (1)–(5) are proved in `Defs.lean`. As a minor point in the source proof of item (1), neither $\gamma = \bar{\beta}^2 - \beta^2$ nor $u_i\bar{v}_i - \bar{u}_i v_i$ lies in $\mathbb{F}_q$ individually in odd characteristic (both are negated by $x \mapsto x^q$), whereas their product is Frobenius-invariant (`alternatingInner_aux`).
- **Remark 4.2 ($q = 2$ specialization)**: Remark 4.2 writes "$\beta = 1$" for $q = 2$; since $1$ is not primitive in $\mathbb{F}_4$, `alternatingInner_eq_trace_of_card_two` takes any primitive element $\beta \in \mathbb{F}_4$ ($\beta^2 + \beta + 1 = 0$), which satisfies $\bar{\beta}^2 - \beta^2 = \beta + \beta^2 = 1$ and gives $\langle \vec{u}, \vec{v} \rangle_{a,\beta} = \mathrm{Tr}(\sum_i u_i \bar{v}_i)$.
- **Lemma 4.12 & Theorem 4.13 (symplectic stabilizer framework)**: `stabilizerCode_of_symplecticDual_le` and `stabilizerCode_of_alternatingDual_le` model the quantum stabilizer code parameters via the canonical `TauCeti` symplectic stabilizer carriers (`TauCeti.symplecticDual`, `TauCeti.symplecticHull`, `stabilizerMinDist`) rather than constructing a concrete subspace of $\mathbb{C}^{q^n}$, and include the routine strict-inclusion guard $S < S^{\perp_s}$ so that the minimum-distance set (`sInf`) is nonempty.
- **Example 3.10 (generator vector typo)**: On line 464 of `Template-AIMS_Mathematics.tex`, the printed coefficient vector $\pmb{g}$ of the degree-$10$ polynomial $g(x)$ ends with `1` in its last coordinate instead of `0`. The formalization uses exact $g(x)$ (`example410GenPoly`, giving $g_{21} = 0$), matching $\mathbf{w} = \Psi_\beta^{-1}(\pmb{g})$ and Example 4.14.
