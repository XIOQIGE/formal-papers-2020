# Sherman–Morrison–Woodbury Identity for Tensors (`arXiv:2007.01816v1`)

Lean 4 formalization of Shih Yu Chang, *Sherman-Morrison-Woodbury Identity for Tensors*
(`arXiv:2007.01816v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no external axioms or unproven conjecture assumptions. All declarations reside
in `namespace Papers.arxiv_2007_01816`.

## Formalization Notes

The notes below record statement discrepancies and minor typographic slips observed while formalizing
Shih Yu Chang, *Sherman-Morrison-Woodbury Identity for Tensors* (`arXiv:2007.01816v1`, compiled
source `TensorSheMorWoodbury_v1.tex`). Each substantive item is
accompanied in `namespace Papers.arxiv_2007_01816` by a compiling counterexample on intended-domain
complex tensors and an amended theorem statement proved under standard Lean axioms.

---

### 1. Section 4.1, Eq. (4.3) (lines 379–391): Complex Conjugation in Row-Space Orthogonality

- **Source statement**: For $\mathcal{A} \in \mathbb{C}^{I_1 \times \cdots \times I_M \times J_1 \times \cdots \times J_N}$, Eq. (4.2) defines the row space $\mathfrak{R}(\mathcal{A})$ as the $\mathbb{C}$-linear span of the unconjugated row slices $\mathbf{a}_{i_1,\dots,i_M}$, and Eq. (4.3) argues that for $\mathbf{y} = \sum \mathbf{a}_{i_1,\dots,i_M} x_{i_1,\dots,i_M} \in \mathfrak{R}(\mathcal{A})$ and $\mathbf{z} \in \mathfrak{N}_R(\mathcal{A})$ ($\mathcal{A} \star_N \mathbf{z} = \mathcal{O}$),
  $$\mathbf{y}^H \mathbf{z} = \Big(\sum \mathbf{a}_{i_1,\dots,i_M} x_{i_1,\dots,i_M}\Big)^H \mathbf{z} = \Big(\sum x_{i_1,\dots,i_M} \mathbf{a}_{i_1,\dots,i_M}^H\Big)\mathbf{z} = \mathcal{O}.$$
- **Note**: Over $\mathbb{C}$, the Hermitian transpose conjugates both the scalar coefficients $x_{i_1,\dots,i_M}$ and the entries of $\mathbf{a}_{i_1,\dots,i_M}$; moreover, $\mathcal{A} \star_N \mathbf{z} = \mathcal{O}$ means the *unconjugated* contraction $\sum_j a_{i,j} z_j = 0$, which equals $(\overline{\mathbf{a}}_i)^H \mathbf{z}$ rather than $\mathbf{a}_i^H \mathbf{z}$. Taking the $1 \times 2$ complex tensor $\mathcal{A} = [1, i]$, both $\mathbf{y} = [1, i] \in \mathfrak{R}(\mathcal{A})$ and $\mathbf{z} = [1, i] \in \mathfrak{N}_R(\mathcal{A})$ satisfy $\mathcal{A} \star_1 \mathbf{z} = 1 + i^2 = 0$, whereas $\mathbf{y}^H \mathbf{z} = 1\cdot 1 + (-i)\cdot i = 2 \neq 0$. (In Eq. (4.6), lines 419–420 also have a minor typographic slip $x_{i_1,\dots,i_M}(\mathbf{z}^T \mathbf{a}_{j_1,\dots,j_N})$ on the final intermediate expression, while its conclusion $\mathbf{z}^H \mathbf{y} = \mathcal{O}$ holds as stated over $\mathbb{C}$.) Neither point affects Theorem 4.1 or Corollaries 4.2–4.4, which are formulated exclusively in terms of $\mathfrak{C}(\mathcal{A})$ and $\mathfrak{C}(\mathcal{A}^H)$.
- **Lean declarations (`MoorePenroseWoodbury.lean`)**:
  - Counterexample over $\mathbb{C}$: `exists_rowSpace_not_orthogonal_rightNullSpace_complex`
  - Verbatim identity under trivial involution (e.g., $\mathbb{R}$): `rowSpace_orthogonal_rightNullSpace_of_trivialStar`
  - Conjugate-row orthogonality over arbitrary star-rings (including $\mathbb{C}$): `colSpace_conjTranspose_orthogonal_rightNullSpace`
  - Left-null / column-space orthogonality (Eq. (4.6)): `leftNullSpace_orthogonal_colSpace`

---

### 2. Section 4.2, Eq. (4.25) (lines 701–703): Unconjugated Transpose vs. Conjugate Transpose in the Kronecker Contraction Identity

- **Source statement**: In Section 4.2, Eq. (4.25), the two-sided Einstein contraction identity is written as
  $$\mathcal{A} \star_N \mathcal{Z} \star_M \mathcal{B} = (\mathcal{A} \otimes \mathcal{B}^H) \star_{(N+M)} \mathcal{Z}.$$
- **Note**: Over $\mathbb{R}$ (including Examples 1 and 2 in Section 4.2), $\mathcal{B}^H = \mathcal{B}^T$ and the formula holds verbatim. Over $\mathbb{C}$, however, the left-hand side is $\mathbb{C}$-linear in $\mathcal{B}$ whereas $\mathcal{A} \otimes \mathcal{B}^H$ is conjugate-linear in $\mathcal{B}$: for order-4 complex tensors $\mathcal{A} = \mathcal{Z} = \mathcal{I}$ and $\mathcal{B} = i\mathcal{I}$ in $\mathbb{C}^{2 \times 2 \times 2 \times 2}$, $\mathcal{A} \star_2 \mathcal{Z} \star_2 \mathcal{B} = i\mathcal{I}$ while $(\mathcal{A} \otimes \mathcal{B}^H) \star_4 \mathcal{Z} = -i\mathcal{I}$. Replacing $\mathcal{B}^H$ with the unconjugated bipartite transpose $\mathcal{B}^T$ (`tensorTranspose B`) yields an identity valid over every commutative semiring. (Separately, in the symbolic index display Eq. (4.26) on line 721, the $(4, 3)$ entry label `a_{11,22}` is a minor typographic slip for `a_{21,22}`.)
- **Lean declarations (`Examples.lean`)**:
  - Counterexample with `conjTranspose` over $\mathbb{C}$: `exists_not_einsteinProd_kronecker_conjTranspose_complex`
  - Repaired general identity with `tensorTranspose`: `vecEinsteinEquiv_einsteinProd_einsteinProd`, `einsteinProd_einsteinProd_eq_kronecker_tensorTranspose`
  - Verbatim `conjTranspose` identity over `[TrivialStar R]` / $\mathbb{R}$: `vecEinsteinEquiv_einsteinProd_einsteinProd_conjTranspose`, `vecEinsteinEquiv_einsteinProd_einsteinProd_real`

---

### 3. Section 5.1, Theorem 5.4 (lines 1360–1450): Hypotheses and Core-Inverse Term in Sensitivity Analysis

In Theorem 5.4, four statement adjustments are needed for the relative perturbation bound Eq. (5.11) (lines 1390–1393) to hold:

1. **Right-hand side perturbation bound (`‖δD‖ ≤ ε_D ‖D‖` vs. printed `‖δD‖ ≤ ε_D ‖B‖`)**:
   - Line 1388 prints $\Vert \delta\mathcal{D} \Vert \leq \epsilon_D \Vert \mathcal{B} \Vert$, whereas line 1436 of the proof explicitly uses $\Vert \delta\mathcal{D} \Vert \leq \epsilon_D \Vert \mathcal{D} \Vert$ to factor out $\Vert \mathcal{D} \Vert \leq \Vert \mathcal{A} \Vert \Vert \mathcal{X} \Vert$. When $\Vert \mathcal{B} \Vert \gg \Vert \mathcal{D} \Vert$ (even with $\delta\mathcal{A} = \mathcal{O}$ by taking $\mathcal{U} = \mathcal{V} = \mathcal{O}$), $\Vert \delta\mathcal{D} \Vert \leq \epsilon_D \Vert \mathcal{B} \Vert$ allows arbitrarily large relative perturbations $\Vert \mathcal{Y} - \mathcal{X} \Vert / \Vert \mathcal{X} \Vert$.
   - Counterexample (`SensitivityCounterexamples.lean`): `exists_sensitivity_counterexample_printed_deltaD_bound`.

2. **Minimum-Frobenius-norm solution selection**:
   - The theorem statement quantifies over arbitrary solutions $\mathcal{X}$ of $\mathcal{A} \star_M \mathcal{X} = \mathcal{D}$ and $\mathcal{Y}$ of $(\mathcal{A} + \delta\mathcal{A}) \star_M \mathcal{Y} = \mathcal{D} + \delta\mathcal{D}$, while lines 1411–1414 of the proof set the free null-space parameter tensor $\mathcal{U} = \mathcal{O}$, selecting the unique minimum-Frobenius-norm solutions $\mathcal{X} = \mathcal{A}^\dagger \star_P \mathcal{D}$ and $\mathcal{Y} = (\mathcal{A} + \delta\mathcal{A})^\dagger \star_P (\mathcal{D} + \delta\mathcal{D})$. When $\mathcal{A}$ has non-trivial right null space, adding a non-zero homogeneous component violates the bound even for $\delta\mathcal{A} = \mathcal{O}$, $\delta\mathcal{D} = \mathcal{O}$, and $\epsilon_A = \epsilon_D = 0$.
   - Counterexamples (`SensitivityCounterexamples.lean`): `exists_sensitivity_counterexample_non_minimal_solution` (for $\mathcal{Y}$) and `exists_sensitivity_counterexample_non_minimal_unperturbed_solution` (for $\mathcal{X}$ even when $\mathcal{Y}$ is minimum-norm).

3. **Mixed Moore–Penrose Woodbury cancellation conditions**:
   - Step $\stackrel{1}{=}$ on line 1416 expands $(\mathcal{A} + \delta\mathcal{A})^\dagger$ via Theorem 4.1, which requires the six mixed cancellation equations (items 3(1)–3(3) and 4(1)–4(3) of Theorem 4.1, or their sufficient invertible-Gram conditions in Corollary 4.2), omitted from the statement of Theorem 5.4.
   - Counterexample (`SensitivityCounterexamples.lean`): `exists_sensitivity_counterexample_without_woodbury_cond`.

4. **Explicit $\Vert \mathcal{B}^\dagger \Vert$ dependence vs. $\Vert \mathcal{B}^\dagger \Vert \leq \epsilon_A \Vert \mathcal{A} \Vert$**:
   - Between Eq. (5.15) (lines 1427–1432) and Eq. (5.16) (lines 1439–1441, where line 1439 also prints $=$ in place of $\leq$), the products $\Vert \mathcal{E}_2 \Vert \Vert \mathcal{B}^\dagger \Vert \Vert \mathcal{E}_1^H \Vert \Vert \mathcal{D} \Vert$ and $\Vert \mathcal{E}_2 \Vert \Vert \mathcal{B}^\dagger \Vert \Vert \mathcal{E}_1^H \Vert \Vert \delta\mathcal{D} \Vert$ are bounded by $\epsilon_A^3 \Vert \mathcal{A} \Vert^3 \Vert \mathcal{D} \Vert$ and $\epsilon_A^3 \Vert \mathcal{A} \Vert^3 \epsilon_D \Vert \mathcal{D} \Vert$, which requires $\Vert \mathcal{B}^\dagger \Vert \leq \epsilon_A \Vert \mathcal{A} \Vert$. Without a bound on $\Vert \mathcal{B}^\dagger \Vert$, a nearly singular diagonal entry in $\mathcal{B}$ makes $\Vert \mathcal{B}^\dagger \Vert$ and $\Vert \mathcal{Y} - \mathcal{X} \Vert / \Vert \mathcal{X} \Vert$ arbitrarily large even when all six Theorem 4.1 cancellation conditions and invertible-Gram hypotheses hold.
   - Counterexample (`SensitivityWitnesses.lean`): `exists_sensitivity_counterexample_without_mpInvB_bound`.
   - Amended theorems (`Sensitivity.lean`) and joint witness (`SensitivityWitnesses.lean`):
     - General sharp bound keeping $\epsilon_A^2 \Vert \mathcal{B}^\dagger \Vert$ explicit (no hypothesis on $\Vert \mathcal{B}^\dagger \Vert$): `sensitivity_bound_general`, `sensitivity_bound_general_complex`, `sensitivity_bound_general_of_isInvertible`.
     - Polynomial bound matching the printed right-hand side under $\Vert \mathcal{B}^\dagger \Vert \leq \epsilon_A \Vert \mathcal{A} \Vert$: `sensitivity_bound`, `sensitivity_bound_complex`, `sensitivity_bound_of_isInvertible`, inhabited on a non-degenerate rank-deficient order-4 complex system by `exists_nondegenerate_sensitivity_witness_complex`.

---

### 4. Section 5.2, Captions of Figs. 1–2 (lines 1502–1503 and 1514–1515): Squared Frobenius Norm vs. Frobenius Norm of $\mathcal{D}$

- **Source statement**: For the benchmark tensor $\mathcal{D} = \begin{bmatrix} 1 & 2 \\ 1 & 1 \end{bmatrix}$ in Eq. (5.20) (lines 1487–1494), the captions of Figs. 1 and 2 state that "the tensor norm $\Vert \mathcal{D} \Vert$ is $7$."
- **Note**: The sum of squared entries is $1^2 + 2^2 + 1^2 + 1^2 = 7$, so $\Vert \mathcal{D} \Vert^2 = 7$ and $\Vert \mathcal{D} \Vert = \sqrt{7} \neq 7$. Note that the plotted normalized upper bound (`normalizedSensitivityBound`) depends only on $\Vert \mathcal{A} \Vert$, $\Vert \mathcal{A}^\dagger \Vert$, $\epsilon_A$, and $\epsilon_D$, and is independent of $\Vert \mathcal{D} \Vert$.
- **Lean declarations (`Sensitivity.lean`)**: `frobeniusNorm_numEvalD_sq`, `frobeniusNorm_numEvalD`, `frobeniusNorm_numEvalD_ne_seven`.

## Source & Attribution

- **Title**: *Sherman-Morrison-Woodbury Identity for Tensors*
- **Author(s)**: Shih Yu Chang (Department of Applied Data Science, San Jose State University)
- **Copyright**: Copyright © 2020 Shih Yu Chang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2007.01816 (`arXiv:2007.01816v1`, submitted 2020-07-03); arXiv math.NA (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2007.01816v1`. Mathematical definitions, statements, and proofs have been translated and verified in Lean 4, with statement discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, lemma, theorem, corollary, illustrative example, and benchmark
computation in `arXiv:2007.01816v1` (Sections 2–5) is formalized under standard Lean axioms:

1. **Einstein-product tensor algebra and matrix unfolding (Section 2, `Preliminaries.lean`)**:
   - Bipartite multiway tensors `EinsteinTensor I J R` over arbitrary mode-dimension tuples
     `I : Fin M → ℕ` and `J : Fin N → ℕ`, linked to flat order-`(M + N)` arrays via
     `orderArrayEquiv` and to one-mode matrices via `matrixOneModeEquiv`.
   - Einstein contraction `einsteinProd`, Kronecker-delta identity tensor `identityTensor`,
     conjugate transpose `conjTranspose`, and `IsHermitianTensor`.
   - Mixed-radix column-major unfolding equivalence `unfold` / `fold` (`unfoldLinearEquiv`) built
     on `Matrix.colMajorEquiv`, preserving ring/star/module operations, `unfoldingRank` (bridged to
     `Matrix.rank`), two-sided inverse `tensorInv`, and Lemma 2.7
     (`isInvertibleTensor_iff_unfoldingRank_eq`).
   - Four-equation Moore–Penrose tensor inverse `IsMoorePenroseTensor` and `mpInv` over `RCLike`
     scalars (`ℝ` and `ℂ`), bridged to `Matrix.IsMoorePenroseInverse` and `Matrix.pinv`, together
     with `tensorTrace`, `tensorInner`, and `frobeniusNorm` (bridged to Mathlib's matrix Frobenius
     norm, including Lemmas 5.1 and 5.2).

2. **Invertible Sherman–Morrison–Woodbury identity and multilinear systems (Sections 3 & 5.1, `InvertibleAndSystems.lean`)**:
   - Theorem 3.1 (`tensorInv_add_einsteinProd_woodbury`, `isInvertibleTensor_add_einsteinProd_iff`)
     for `(A + U ⋆ B ⋆ V)⁻¹` over any associative unital ring `R` with independent mode-dimension
     tuples `I : Fin M → ℕ` and `L : Fin K → ℕ`, plus complex specialization and order-4 witness
     `exists_invertible_woodbury_order_four_complex_witness`.
   - Multi-factor Frobenius submultiplicativity (`frobeniusNorm_einsteinProd3_le` through
     `frobeniusNorm_einsteinProd6_le`), finite-sum triangle inequality (`frobeniusNorm_sum_le`), and
     Theorem 5.3 (`exists_einsteinProd_eq_iff`, `einsteinProd_eq_iff_exists_param`,
     `eq_mpInv_einsteinProd_of_frobeniusNorm_le`, `einsteinProd_eq_iff_of_isInvertibleTensor`), plus
     a rank-deficient order-4 complex witness `exists_multilinear_system_order_four_complex_witness`.

3. **Moore–Penrose Sherman–Morrison–Woodbury identity (Section 4.1, `MoorePenroseWoodbury.lean`)**:
   - Tensor row/column slices and the four fundamental submodules `rightNullSpace`, `rowSpace`,
     `leftNullSpace`, and `colSpace`, with subspace orthogonality relations (and complex
     conjugation analysis for Eq. (4.3)).
   - Orthogonal column-space projection decomposition (`ColsInColSpace`, `ColsOrthogonalToColSpace`,
     `colSpaceProj`, `colSpaceOrth`, `existsUnique_colSpace_decomp`) and auxiliary factor
     `auxTensorE Y = Y ⋆ (Yᴴ ⋆ Y)†`.
   - Theorem 4.1 (`mpInv_add_einsteinProd_woodbury`), Corollary 4.2
     (`mpInv_add_einsteinProd_woodbury_of_isInvertible`,
     `mpInv_add_einsteinProd_woodbury_tensorInv_of_isInvertible`), Corollary 4.3
     (`mpInv_add_einsteinProd_woodbury_of_orthogonal`), and Corollary 4.4
     (`mpInv_add_einsteinProd_woodbury_of_isHermitian`), over general `RCLike` scalars and `ℂ`,
     together with a non-degenerate complex witness `exists_nondegenerate_mpWoodbury_witness_complex`.

4. **Kronecker contraction identity and illustrative examples (Section 4.2, `Examples.lean`)**:
   - Bipartite transpose `tensorTranspose`, Kronecker product `tensorKronecker`, multi-mode
     vectorization `vecEinsteinEquiv`, and the two-sided contraction identity
     `vecEinsteinEquiv_einsteinProd_einsteinProd` (`A ⋆ Z ⋆ B` via `A ⊗ Bᵀ` over commutative
     semirings, and via `A ⊗ Bᴴ` when `[TrivialStar R]`).
   - Partitioned `4 × 4` block-matrix display equivalence `blockDisplay4x4` and complete algebraic
     verification of Examples 1 and 2 (`mpInv_example1S_woodbury`, `mpInv_example1S`,
     `tensorInv_example1S`, `mpInv_example2S_woodbury`, `mpInv_example2S`, `tensorInv_example2S`).

5. **Sensitivity analysis and numerical benchmark properties (Sections 5.1–5.2, `Sensitivity.lean`, `SensitivityCounterexamples.lean`, `SensitivityWitnesses.lean`)**:
   - General sharp Theorem 5.4 (`sensitivity_bound_general`, keeping `ε_A^2 ‖B†‖` explicit) and
     polynomial-RHS Theorem 5.4 (`sensitivity_bound`, adding `‖B†‖ ≤ ε_A ‖A‖`), together with
     invertible-Gram specializations (`sensitivity_bound_general_of_isInvertible`,
     `sensitivity_bound_of_isInvertible`).
   - Five compiling hypothesis-sharpness counterexamples on `EinsteinTensor ![2, 2] ![2, 2] ℂ` and
     a joint non-vacuity witness (`exists_nondegenerate_sensitivity_witness_complex`).
   - Section 5.2 normalized upper-bound function `normalizedSensitivityBound`, benchmark tensors
     `numEvalA`, `numEvalAMpInv`, and `numEvalD`, exact Frobenius norms, nonzero-scaling invariance
     (`frobeniusNorm_smul_mul_mpInv`), and monotonicity / strict monotonicity in `ε_A` and `ε_D`.

## Module Map

| File | Paper section(s) | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv-2007.01816.lean` | Umbrella | Re-exports all seven formalization modules |
| `Papers/arxiv-2007.01816/Preliminaries.lean` | Section 2; Lemmas 5.1–5.2 | `EinsteinTensor`, `einsteinProd`, unfolding isomorphism, rank, Lemma 2.7, `mpInv`, `frobeniusNorm` |
| `Papers/arxiv-2007.01816/InvertibleAndSystems.lean` | Section 3; Theorem 5.3 | Theorem 3.1 invertible Woodbury identity, multi-factor norm bounds, Theorem 5.3 multilinear systems |
| `Papers/arxiv-2007.01816/MoorePenroseWoodbury.lean` | Section 4.1 | Fundamental subspaces, `auxTensorE`, Theorem 4.1, Corollaries 4.2–4.4 |
| `Papers/arxiv-2007.01816/Examples.lean` | Section 4.2 | Tensor Kronecker contraction identity, `blockDisplay4x4`, Examples 1 and 2 |
| `Papers/arxiv-2007.01816/Sensitivity.lean` | Sections 5.1–5.2 | Theorem 5.4 sensitivity bounds, Section 5.2 benchmark tensors, scaling invariance, monotonicity |
| `Papers/arxiv-2007.01816/SensitivityCounterexamples.lean` | Section 5.1 | Four hypothesis-sharpness counterexamples for Theorem 5.4 on order-4 complex tensors |
| `Papers/arxiv-2007.01816/SensitivityWitnesses.lean` | Section 5.1 | `‖B†‖`-bound counterexample and joint non-vacuity witness on order-4 complex tensors |
