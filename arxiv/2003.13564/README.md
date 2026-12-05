# Hypergraph Simplification: Linking the Path-sum Approach to the ZH-calculus

Lean 4 (`v4.36.0`) formalization of Louis Lemonnier, John van de Wetering, and Aleks Kissinger,
*"Hypergraph Simplification: Linking the Path-sum Approach to the ZH-calculus"* (`arXiv:2003.13564`,
QPL 2020, EPTCS 340.10), verified unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Hypergraph Simplification: Linking the Path-sum Approach to the ZH-calculus*
- **Author(s)**: Louis Lemonnier, John van de Wetering, Aleks Kissinger
- **Copyright**: Copyright © 2020 Louis Lemonnier, John van de Wetering, Aleks Kissinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.13564 (`arXiv:2003.13564`); DOI: https://doi.org/10.4204/EPTCS.340.10
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

This formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers
without duplicating them:

- **`Cslib.Foundations.Data.BitString`**: `Cslib.BitString`, `Cslib.BooleanFunction`
- **`CslibFrontier.Computability.Circuit.Quantum.Basic` & `GateMatrix`**:
  `Cslib.Quantum.Circuit`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.ket`,
  `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.not`, `Cslib.Quantum.Gate.cnot`,
  `Cslib.Quantum.Gate.toffoli`
- **`Mathlib`**: `Hypergraph` (`Mathlib.Combinatorics.Hypergraph.Basic`),
  `SimpleGraph` (`Mathlib.Combinatorics.SimpleGraph.Basic`),
  `MvPolynomial` (`Mathlib.Algebra.MvPolynomial.Basic`), `Matrix` (`Mathlib.Data.Matrix.Basic`)

## Module Structure

All declarations live in `namespace Papers.arxiv_2003_13564` and are re-exported by
`Papers/arxiv_2003_13564.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2003_13564/BoolPoly.lean` | Boolean polynomial syntax/semantics, `MvPolynomial` lifting (`eq:lifting-Q`), Möbius multilinear expansion (`remark:monomials`), and Appendix C binomial sum |
| `Papers/arxiv_2003_13564/ZHDiagram.lean` | §2 ZH-calculus generators, open wire-network diagrams, all 11 Figure 2 BK18 rewrite rules, Proposition 2.1 (`prop:fourier-transform`), and Lemma 2.5 (`lem:sv`) |
| `Papers/arxiv_2003_13564/HypergraphNormalForm.lean` | Definition 2.3 (`IsHypergraphLike`), `ComplexHypergraphZHData`, Eq. `eq:path-sum-eval`, and Definition 2.4 (`IsSimpleHypergraph` / `SimpleGraph` bijection) |
| `Papers/arxiv_2003_13564/HypergraphReduction.lean` | Lemma 2.6 (`lem:zh-to-hypergraph`): linear-size semantics-preserving reduction of any ZH-diagram to hypergraph-like normal form |
| `Papers/arxiv_2003_13564/PathSum.lean` | §3 path-sums, pure path-sums (Definition 3.2), `eq:dummy-vars`, Examples 3.1 & 3.4, all 4 Figure 1 rewrite rules (`[Elim]`, `[ω]`, `[HH]`, `[Case]`), and generalized `[Case]` |
| `Papers/arxiv_2003_13564/Bijection.lean` | §4 Definition 4.1 (`HypergraphZHData`), strict bijection with `CanonicalPurePathSum`, and Example 4.2 (`eq:CNOT-path-sum-ZH`) |
| `Papers/arxiv_2003_13564/GraphOps.lean` | Definitions 4.3 & 4.8 (`localComp`, `pivot`), Propositions 4.4, 4.9, 4.10 (`(HL)`, `(RHP)`, pivoting, self-loop removal), and derivations of `(HS1)`, `(BA1)`, `(BA2)` |
| `Papers/arxiv_2003_13564/HyperPivot.lean` | Lemma A.1 (`lem:fhp-helper`), Theorem 4.7 (`thm:fhp`, exponential & nonzero complex), Lemma C.1 (`lem:case-helper`), and Theorem 4.13 (`s:case`, exponential & nonzero complex) |
| `Papers/arxiv_2003_13564/ToffoliExample.lean` | Appendix B (`sec:example-hpivot`) 4-qubit Toffoli–CNOT circuit and ZH simplification example, plus joint non-degenerate non-vacuity witness |

## Source-to-Lean Correspondence

Every compiled definition, lemma, proposition, theorem, example, remark, figure rule, and appendix
in `main.tex` (`arXiv:2003.13564`) is formalized as follows:

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2003_13564` |
| :--- | :--- |
| §2 Generators & derived generators (`main.tex:295-377`) | `zSpiderMatrix`, `hBoxMatrix`, `xSpiderMatrix`, `notMatrix`, `expHBoxMatrix`, `phaseZSpiderMatrix`, `phaseXSpiderMatrix`, `disconnectBoxMatrix`, `hBoxMatrix_neg_one_eq_sqrt_two_smul_hadamard`, `ZHNode`, `ZHDiagram`, `ZHDiagram.eval`, `ZHDiagram.comp`, `ZHDiagram.tens`, `ZHDiagram.eval_comp`, `ZHDiagram.eval_tens` |
| Figure 2 BK18 ZH-calculus rules (`fig:ZH-rules`, `main.tex:1046-1061`) | `ZHDiagram.zh_rule_ZS1`, `ZHDiagram.zh_rule_ZS2`, `ZHDiagram.zh_rule_HS1`, `ZHDiagram.zh_rule_HS2`, `ZHDiagram.zh_rule_BA1`, `ZHDiagram.zh_rule_BA2`, `ZHDiagram.zh_rule_M`, `ZHDiagram.zh_rule_U`, `ZHDiagram.zh_rule_I_one`, `ZHDiagram.zh_rule_I_zero`, `ZHDiagram.zh_rule_A`, `ZHDiagram.zh_rule_O` |
| Proposition 2.1 (`prop:fourier-transform`, `main.tex:379-389`) | `ZHDiagram.chiExp`, `ZHDiagram.chiComplex`, `ZHDiagram.fourierLHS`, `ZHDiagram.fourierRHS`, `ZHDiagram.prop_fourier_transform_exp`, `ZHDiagram.prop_fourier_transform_complex`, `ZHDiagram.fourier_transform_two_eval`, `ZHDiagram.fourier_transform_three_eval` |
| Definition 2.3 (Hypergraph-like ZH-diagram, `main.tex:393-402`) & Eq. `eq:path-sum-eval` | `ZHDiagram.IsHypergraphLike`, `ComplexHypergraphZHData`, `ComplexHypergraphZHData.toZHDiagram`, `ComplexHypergraphZHData.toZHDiagram_isHypergraphLike`, `ComplexHypergraphZHData.eval_toZHDiagram` |
| Definition 2.4 (Hypergraph / simple hypergraph, `main.tex:405-408`) | `ComplexHypergraphZHData.underlyingHypergraph`, `ComplexHypergraphZHData.IsSimpleHypergraph`, `ComplexHypergraphZHData.simpleGraphToHypergraph`, `ComplexHypergraphZHData.hypergraphToSimpleGraph`, `ComplexHypergraphZHData.hypergraphToSimpleGraph_simpleGraphToHypergraph`, `ComplexHypergraphZHData.simpleGraphToHypergraph_hypergraphToSimpleGraph`, `ComplexHypergraphZHData.isSimpleHypergraph_underlyingHypergraph_iff` |
| Lemma 2.5 (`lem:sv`, `eq:sv`, `main.tex:411-419`) | `ZHDiagram.parallelEdgesDiag`, `ZHDiagram.lem_sv` |
| Lemma 2.6 (`lem:ZH-to-hypergraph`, `main.tex:421-426`) | `ZHDiagram.toHypergraphData`, `ZHDiagram.toHypergraphLike`, `ZHDiagram.lem_zh_to_hypergraph` |
| §3 Path-sums & Example 3.1 (`ex:path-sum-CNOT`, `main.tex:433-447`) | `PathSum`, `PathSum.eval`, `cnotPathSum`, `eval_cnotPathSum` |
| Definition 3.2 (Pure path-sum, `main.tex:453-462`) & Eq. `eq:dummy-vars` (`main.tex:469-478`) | `PurePathSum`, `PurePathSum.phaseEval`, `PurePathSum.eval`, `ScaledPurePathSum`, `CanonicalPurePathSum`, `PurePathSum.normalize`, `PurePathSum.eval_normalize`, `PathSum.toPurePathSum`, `PathSum.eval_toPurePathSum` |
| Remark 3.3 (`remark:monomials`, `main.tex:481-485`) | `BoolPoly`, `BoolPoly.lift`, `BoolPoly.eval_lift`, `mobiusCoeff`, `semiBoolean_eq_sum_mobiusCoeff`, `multilinear_coeff_unique`, `booleanFunction_eq_sum_mobiusCoeffInt` |
| Example 3.4 (`eq:cnot-path-sum`, `main.tex:487-502`) & Z-spider pure path-sum (`main.tex:506-510`) | `cnotExamplePure`, `eval_cnotExamplePure`, `eval_cnotExamplePure_half_ne_cnot`, `eval_cnotExamplePure_quarter`, `cnotZHPurePathSum`, `eval_cnotZHPurePathSum`, `zSpider21PurePathSum`, `eval_zSpider21PurePathSum` |
| Figure 1 Pure path-sum rules (`fig:rewrite`, `main.tex:522-541`) | `pps_rule_elim` (`[Elim]`), `pps_rule_omega` (`[ω]`), `pps_rule_hh` (`[HH]`), `pps_rule_case` (`[Case]`), `pps_rule_case_general_pointwise` |
| Definition 4.1 (`def:zh-data`, `main.tex:651-660`) & §4 Bijection (`main.tex:662-710`) | `HypergraphZHData`, `HypergraphZHData.toComplex`, `HypergraphZHData.toZHDiagram`, `HypergraphZHData.Iso`, `zhToPps`, `ppsToZh`, `zhToPps_eval`, `zhToPps_ppsToZh`, `ppsToZh_zhToPps_iso`, `ppsToZh_eval` |
| Example 4.2 (`eq:CNOT-path-sum-ZH`, `main.tex:713-723`) | `cnotZHDiag`, `eval_cnotZHDiag`, `cnotHypergraphData`, `zhToPps_cnotHypergraphData_eval` |
| Definition 4.3 (Local complementation, `main.tex:769-771`) | `localComp`, `localComp_adj_iff`, `localComp_involutive` |
| Proposition 4.4 (`prop:hlocal-comp`, `eq:hlocal-comp`, `main.tex:780-788`) | `hlocalCompLHS`, `hlocalCompRHS`, `hlocal_comp_core_identity`, `prop_hlocal_comp`, `eq_local_comp`, `hlocal_comp_corresponds_omega` |
| Eq. `eq:lifting-Q` (`main.tex:840-852`) | `xor_monomials_lift_eval_powerset`, `xor_monomials_lift_eval_bitStrings`, `bitToInt_boolXorFin_eq_sum_bitStrings` |
| Theorem 4.7 (`thm:fhp`, `main.tex:881-886` & Appendix A `main.tex:1100-1141`) | `fhpLHS`, `fhpRHS`, `thm_fourier_hyper_pivot`, `thm_fourier_hyper_pivot_complex`, `fhp_corresponds_hh` |
| Definition 4.8 (Pivoting, `main.tex:912-914`) | `pivot`, `pivot_adj_of_ne`, `pivot_adj_uv`, `pivot_adj_u`, `pivot_adj_v`, `pivot_symm`, `pivot_involutive` |
| Proposition 4.9 (`prop:pivot`, `main.tex:919-922`) & Proposition 4.10 (`prop:hyper-pivot`, `eq:regular-hyper-pivot`, `main.tex:928-933`) | `rhpLHS`, `rhpRHS`, `prop_hyper_pivot`, `prop_pivot`, `self_loop_removal` |
| Remark (`main.tex:949-951`: `(RHP)` derives `(HS1)`, `(BA1)`, `(BA2)`) | `rhp_derives_HS1_unlabeled`, `rhp_derives_BA1`, `rhp_derives_BA2` |
| Theorem 4.13 (`s:case`, `main.tex:1006-1008` & Appendix C `main.tex:1192-1310`) | `case_hyper_pivot_binomial_sum`, `case_step5_not_decompose`, `caseHyperPivotLHS`, `caseHyperPivotRHS`, `thm_case_hyper_pivot`, `thm_case_hyper_pivot_complex` |
| Lemma A.1 (`lem:fhp-helper`, `eq:fhp-helper`, `main.tex:1143-1167`) | `fhp_helper_single_bit`, `fhpHelperLHS`, `fhpHelperRHS`, `lem_fhp_helper` |
| Appendix B (`sec:example-hpivot`, `main.tex:1170-1189`) | `toffoliCnotCircuit`, `toffoliCnotZHDiag`, `toffoli_cnot_zh_reduces_to_id`, `toffoliCnotCircuit_run_eq_ket`, `nonvacuity_witness_hyper_pivot` |
| Lemma C.1 (`lem:case-helper`, `main.tex:1244-1251`) | `caseHelperLHS`, `caseHelperRHS`, `case_helper_cancel_identity`, `lem_case_helper` |

## Representation Conventions

- **Canonical phase interval in `HypergraphZHData` (Definition 4.1, `main.tex:656`)**: To obtain an exact
  bijection (`zhToPps_ppsToZh` and `ppsToZh_zhToPps_iso`) between hypergraph-like ZH-diagrams and
  canonical pure path-sums without redundant `1`-labelled H-boxes (eliminated by rule `(U)`,
  `ZHDiagram.zh_rule_U`), `HypergraphZHData` restricts H-box phases to `(0, 2π)` paired with
  multilinear coefficients in `[0, 1)` in `CanonicalPurePathSum`; arbitrary `PurePathSum`
  expressions normalize modulo `1` via `PurePathSum.normalize` with exact semantics preservation
  (`PurePathSum.eval_normalize`), and `ComplexHypergraphZHData` supports arbitrary complex labels
  (including `1` and `0`).
- **Nonzero complex labels in Appendix A & C**: As noted in `main.tex:388`, the complex
  generalizations `ZHDiagram.prop_fourier_transform_complex`, `thm_fourier_hyper_pivot_complex`,
  and `thm_case_hyper_pivot_complex` assume nonzero H-box labels $\lambda_j \neq 0$ because
  $\chi(\lambda_j, \mathbf{b}) = \lambda_j^{(-2)^{|\mathbf{b}| - 1}}$ involves negative integer
  exponents; the exponentiated versions `ZHDiagram.prop_fourier_transform_exp`,
  `thm_fourier_hyper_pivot`, and `thm_case_hyper_pivot` hold unconditionally for all real phases.
- **Diagrammatic rules**: Because the staged arXiv source contains `main.tex` without separate
  `.tikz` figure files, every diagrammatic identity in `main.tex` is represented as an explicit
  wire-network `ZHDiagram` whose matrix semantics (`ZHDiagram.eval`) encodes the exact tensor
  contraction of the corresponding figure.

## Formalization Notes

- **Scalar normalization in Example 3.4 (`eq:cnot-path-sum`, `main.tex:489-492`) and Example 4.2
  (`eq:CNOT-path-sum-ZH`, `main.tex:719`) (`arXiv:2003.13564`)**:
  In Example 3.4, applying `eq:dummy-vars` with two dummy variables `(y_1, y_2)` introduces a
  prefactor of `1/4` (`main.tex:489`), whereas the displayed simplified form (`eq:cnot-path-sum`,
  `main.tex:492`) writes `1/2`, which evaluates to `2 • CNOT` rather than `CNOT`. Similarly,
  `eq:CNOT-path-sum-ZH` (`main.tex:719`) omits the `1/2` scalar arising from `(XS)` in the
  ZH-calculus translation of CNOT, also evaluating to `2 • CNOT`.
  - Disproof of the printed `1/2` prefactor (under standard Lean axioms):
    `Papers.arxiv_2003_13564.eval_cnotExamplePure_half_ne_cnot` proves
    `(cnotExamplePure (1 / 2)).eval ≠ (Cslib.Quantum.Gate.cnot : Matrix (BitString 2) (BitString 2) ℂ)`.
  - Sharp repair and exact evaluation formulas:
    `Papers.arxiv_2003_13564.eval_cnotExamplePure_quarter` proves
    `(cnotExamplePure (1 / 4)).eval = (Cslib.Quantum.Gate.cnot : Matrix (BitString 2) (BitString 2) ℂ)`,
    and `Papers.arxiv_2003_13564.eval_cnotZHPurePathSum` /
    `Papers.arxiv_2003_13564.eval_cnotZHDiag` /
    `Papers.arxiv_2003_13564.zhToPps_cnotHypergraphData_eval` establish the exact factor-of-`2`
    relation between the unscaled ZH CNOT diagram and `Cslib.Quantum.Gate.cnot`.
