# Controllability of LTI Networked Systems with Heterogeneous Dynamics (`arXiv:2012.10665v2`)

* **Title**: *Controllability of LTI Networked Systems with Heterogeneous Dynamics*
  (rendered in the LaTeX source `main.tex` as *Controllability of Networked System with Heterogeneous Dynamics*)
* **Authors**: Abhijith Ajayakumar, Raju K. George
* **Source**: `arXiv:2012.10665v2` (submitted `2020-12-19`, updated `2021-10-03`,
  DOI `10.1007/s00498-022-00340-3`)
* **Umbrella module**: `Papers.arxiv_2012_10665` ([`Papers/arxiv_2012_10665.lean`](Papers/arxiv_2012_10665/))

## Formalization Notes

The notes below record verified statement and proof discrepancies in the source preprint
`main.tex` (`arXiv:2012.10665v2`, DOI `10.1007/s00498-022-00340-3`). Each item cites the exact
location in `main.tex`, describes the mathematical discrepancy, gives a verified Lean
counterexample, and records the corresponding proved theorem.

---

### 1. Example 1 left eigenvector and Jordan-block annihilation condition (`main.tex:227-230, 234-244`)

* **Source location**: `main.tex`, Example 1, lines `227-230` and `234-244` (`arXiv:2012.10665v2`).
* **Note**: For `A_2 = [[1, 1, 0], [0, 1, 1], [-1, 0, 1]]` and `H = [[0, 0, 1], [0, 0, 0],
  [1, 0, 0]]`, their sum is upper triangular:
  `A_2 + H = [[1, 1, 1], [0, 1, 1], [0, 0, 1]]`.
  The source asserts that `ξ_2^1 = [0, 1, 0]` is the unique left eigenvector of `A_2 + H`,
  satisfies `ξ_2^1 H = 0` (triggering the Jordan-block annihilation condition on the order-2
  block of `J`), and yields `e_2 T D ⊗ ξ_2^1 B = [0, 1, 0]`.
  In fact:
  1. `[0, 1, 0] (A_2 + H) = [0, 1, 1] ≠ μ [0, 1, 0]` for every scalar `μ ∈ ℝ`, so `[0, 1, 0]` is not
     a left eigenvector of `A_2 + H`.
  2. Every left eigenvector `ξ = [ξ_0, ξ_1, ξ_2]` of `A_2 + H` over `ℝ` or `ℂ` is a nonzero
     multiple of `[0, 0, 1]` (corresponding to eigenvalue `1`), and `[0, 0, 1] H = [1, 0, 0] ≠ 0`.
     Hence no left eigenvector `ξ` of `A_2 + H` satisfies `ξ H = 0`, so the Jordan-block annihilation
     hypothesis fails on Example 1.
* **Lean counterexample**: `Papers.arxiv_2012_10665.example1_erratum_not_annih` in
  [`Examples.lean`](Papers/arxiv_2012_10665/Examples.lean) proves both `∀ μ: ℝ, ¬ IsLeftEigenpair (ex1StateMatrices ℝ 1 +
  ex1H ℝ) μ ![0, 1, 0]` and that every real or complex left eigenvector `ξ` of `A_2 + H` satisfies
  `ξ ᵥ* H ≠ 0`.
* **Amended statement / verified result**: `Papers.arxiv_2012_10665.example1_common_eigenvalue`
  records the true left eigenpair `(1, ![0, 0, 1])` of `A_2 + H`, while
  `Papers.arxiv_2012_10665.example1_isControllable` independently verifies that the 9-state
  composite system `(F, G)` of Example 1 is indeed controllable over any `CharZero` field (and in
  particular over `ℝ`) via a `9 × 9` integer controllability column certificate with determinant
  `21`. Theorems 4.1 and 4.2 remain true under their stated Jordan-block annihilation hypothesis
  (`Papers.arxiv_2012_10665.isLeftEigenpair_networkStateMatrix_iff`,
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_real`).

---

### 2. Example 4 common eigenvalue and controllability claim (`main.tex:377-379`)

* **Source location**: `main.tex`, Example 4, lines `377-379` (`arXiv:2012.10665v2`).
* **Note**: For `A_0 = [[1, 1], [0, 1]]`, `H = [[1, 0], [0, 0]]`, `B = [[0], [1]]`, `C =
  [[0, 1], [1, 0]]` (eigenvalues `λ_1 = -1`, `λ_2 = 1` with `T = [[-1, 1], [1, 1]]`), and
  `D = [[1, 0], [0, 0]]`, the source claims that `A_1 - H` and `A_2 + H` have no common eigenvalue
  and hence the homogeneous 2-node system is controllable.
  In fact:
  1. `A_0 - H = [[0, 1], [0, 1]]` (eigenvalues `0, 1`) and `A_0 + H = [[2, 1], [0, 1]]` (eigenvalues
     `2, 1`) share the common eigenvalue `σ = 1` with shared left eigenvector `ξ = [0, 1]`.
  2. The resulting vectors `(e_1 T D) ⊗ (ξ B) = [-1, 0]` and `(e_2 T D) ⊗ (ξ B) = [1, 0]` sum to
     `[0, 0]`, so they are linearly dependent and fail condition (3) of Theorem 4.3.
  3. Consequently, the composite 4-state system `(F, G)` is uncontrollable: `Pi.single (1, 1) 1`
     (`= [0, 0, 0, 1]`) is a left eigenvector of `F` with eigenvalue `1` annihilated by `G`.
* **Lean counterexample**:
  `Papers.arxiv_2012_10665.example4_erratum_common_eigenvalue_and_uncontrollable` in
  [`Examples.lean`](Papers/arxiv_2012_10665/Examples.lean) proves the common left eigenpairs at `σ = 1`, the vanishing
  Kronecker sum `∑ i, kroneckerVec ((ex4T ℝ).row i ᵥ* ex4D ℝ) (![0, 1] ᵥ* ex4B ℝ) = 0`, and
  `¬ IsControllable F G`.
* **Amended statement / verified result**: Theorem 4.3
  (`Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_real`) itself is valid as
  stated; applied to Example 4, its condition (3) fails and accurately detects uncontrollability.

---

### 3. Equivalence step in the proof of Corollary 2 (`main.tex:391-399`)

* **Source location**: `main.tex`, proof of Corollary 2 (`Hao et al.`),
  lines `391-399` (`arXiv:2012.10665v2`).
* **Note**: When `C` is diagonalizable via `T C T⁻¹ = diag(λ_1, ..., λ_N)`, the proof asserts
  that `(C, D)` is controllable if and only if `e_i T D ≠ 0` for all `i = 1, ..., N`.
  While controllability of `(C, D)` does imply `e_i T D ≠ 0` for all `i` (because each row `e_i T`
  is a left eigenvector of `C`), the converse fails whenever `C` has an eigenvalue of geometric
  multiplicity `≥ 2`: linear combinations of the left eigenvectors `e_i T` within a degenerate
  eigenspace can lie in the left kernel of `D` even though every individual row `e_i T` satisfies
  `e_i T D ≠ 0`. For instance, taking `C = I_2`, `T = [[1, 1], [1, -1]]`, `D = diag(1, 0)` gives
  `T C T⁻¹ = I_2` and `e_i T D = [1, 0] ≠ 0` for `i = 1, 2`, yet `(C, D)` is uncontrollable
  (left eigenvector `[0, 1]` of `C` satisfies `[0, 1] D = 0`).
* **Lean counterexample**: `Papers.arxiv_2012_10665.hao_corollary_diag_equivalence_counterexample`
  in [`Examples.lean`](Papers/arxiv_2012_10665/Examples.lean) constructs `C, T, D : Matrix (Fin 2) (Fin 2) ℝ` satisfying
  `IsUnit T`, `T * C * T⁻¹ = Matrix.diagonal (fun _ ↦ 1)`, and `∀ i, T.row i ᵥ* D ≠ 0`, while
  proving `¬ IsControllable C D`.
* **Amended proof and valid theorem**: Corollary 2 itself (`main.tex:382-389`) remains true and is
  proved directly without relying on single-eigenvector necessity:
  `Papers.arxiv_2012_10665.isControllable_of_isControllable_networkStateMatrix_const`
  (in [`GeneralTopology.lean`](Papers/arxiv_2012_10665/GeneralTopology.lean)) deduces `IsControllable C D` directly from
  controllability of the homogeneous network `(I ⊗ A_0 + C ⊗ H, D ⊗ B)` via a tensor left
  eigenvector `u ⊗ ξ`, establishing the full equivalence in
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_hao_of_isAlgClosed` and
  `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_hao_real`.

## Source & Attribution

- **Title**: *Controllability of LTI Networked Systems with Heterogeneous Dynamics*
- **Author(s)**: Abhijith Ajayakumar, Raju K. George
- **Copyright**: Copyright © 2020 Abhijith Ajayakumar, Raju K. George (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.10665v2 (`arXiv:2012.10665v2`); DOI: https://doi.org/10.1007/s00498-022-00340-3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems across Sections 2, 3, 4.1, and 4.2 (as well as all worked Examples 1–5
and counterexamples to source discrepancies) are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms. Theorems
in Sections 4.1 and 4.2 are proved both over arbitrary algebraically closed fields `K` and over `ℝ`
(via complexification to `ℂ`, clarifying the paper's implicit complex-spectrum convention for real
systems).

## Section-to-Module Mapping

| Paper Section | Source Location | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (Preliminaries, Lemmas 2.1–2.3) | `main.tex:79-95` | `Preliminaries.lean` | `Papers.arxiv_2012_10665.IsLeftEigenpair`, `Papers.arxiv_2012_10665.isControllable_iff_forall_isLeftEigenpair`, `Papers.arxiv_2012_10665.isControllable_real_iff_forall_isLeftEigenpair`, `Papers.arxiv_2012_10665.prodBlockDiagonal`, `Papers.arxiv_2012_10665.IsUpperJordanForm`, `Papers.arxiv_2012_10665.exists_upperJordanForm_similar` |
| Section 3 (Model formulation, Eqs. (3.1)–(3.4)) | `main.tex:96-113` | `Model.lean` | `Papers.arxiv_2012_10665.networkStateMatrix`, `Papers.arxiv_2012_10665.networkInputMatrix`, `Papers.arxiv_2012_10665.hasDerivAt_network_diagonal_ode_iff`, `Papers.arxiv_2012_10665.isControllable_network_iff_posDef_weightedControllabilityGramian`, `Papers.arxiv_2012_10665.isControllable_map_of_int_certificate` |
| Section 4.1 (Theorem 4.1) | `main.tex:117-161` | `GeneralTopology.lean` | `Papers.arxiv_2012_10665.spectrum_networkStateMatrix_eq_iUnion`, `Papers.arxiv_2012_10665.isLeftEigenpair_kroneckerVec_row_networkStateMatrix`, `Papers.arxiv_2012_10665.isLeftEigenpair_networkStateMatrix_iff` |
| Section 4.1 (Theorem 4.2) | `main.tex:163-190` | `GeneralTopology.lean` | `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_of_isAlgClosed`, `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_real`, `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_iff_of_isDiag_real` |
| Section 4.1 (Corollary 1, Theorem 4.3, Corollary 2, Remark 4.1) | `main.tex:299-403` | `GeneralTopology.lean` | `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_row_vecMul_eq_zero_real`, `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_real`, `Papers.arxiv_2012_10665.isControllable_of_isControllable_networkStateMatrix_const`, `Papers.arxiv_2012_10665.isControllable_networkStateMatrix_const_iff_hao_real`, `Papers.arxiv_2012_10665.commute_kronecker_one_prodBlockDiagonal_remark` |
| Section 4.2 (Theorems 4.4–4.5, Remark 4.2, Example 5) | `main.tex:404-477` | `SpecialTopologies.lean` | `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_row_eq_zero`, `Papers.arxiv_2012_10665.example5_isControllable`, `Papers.arxiv_2012_10665.exists_isControllable_network_of_outgoing_zero_not_isControllable`, `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_col_eq_zero_of_isAlgClosed`, `Papers.arxiv_2012_10665.not_isControllable_networkStateMatrix_of_col_eq_zero_real` |
| Examples 1–4 & Formalization Notes Counterexamples | `main.tex:192-399` | `Examples.lean` | `Papers.arxiv_2012_10665.example1_isControllable`, `Papers.arxiv_2012_10665.example1_erratum_not_annih`, `Papers.arxiv_2012_10665.example2_isControllable`, `Papers.arxiv_2012_10665.example3_not_isControllable`, `Papers.arxiv_2012_10665.example4_erratum_common_eigenvalue_and_uncontrollable`, `Papers.arxiv_2012_10665.hao_corollary_diag_equivalence_counterexample` |

## Verification

Build, lint, module-system, and axiom checks run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2012_10665
```
