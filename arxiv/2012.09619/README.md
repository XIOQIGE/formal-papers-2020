# Formalization of Komatsu, Konno, and Sato (`arXiv:2012.09619v1`)

Lean 4 formalization of:

- **Title:** *A Characteristic Polynomial for The Transition Probability Matrix of A Correlated Random Walk on A Graph*
- **Authors:** Takashi Komatsu, Norio Konno, Iwao Sato
- **Source:** [`arXiv:2012.09619v1`](https://arxiv.org/abs/2012.09619) (`math.PR`, 2020)
- **Root Module:** [`Papers/arxiv_2012_09619.lean`](Papers/arxiv_2012_09619/) (`Papers.arxiv_2012_09619`)

## Source & Attribution

- **Title:** A Characteristic Polynomial for The Transition Probability Matrix of A Correlated Random Walk on A Graph
- **Authors:** Takashi Komatsu, Norio Konno, Iwao Sato
- **Source Identifier:** [`arXiv:2012.09619v1`](https://arxiv.org/abs/2012.09619) (`https://arxiv.org/abs/2012.09619`)
- **Upstream License:** CC0 1.0 Universal (Public Domain Dedication) — [summary](https://creativecommons.org/publicdomain/zero/1.0/) and [legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Warranty Disclaimer (CC0 §5):** The source work and this Lean 4 formalization are provided "as-is" without warranties of any kind, either express or implied, including without limitation warranties of merchantability, fitness for a particular purpose, or non-infringement.
- **Adaptation Notice:** This directory is an AI-generated Lean 4 formalization adapted from `main.tex` under the terms of CC0 1.0 and distributed under Apache-2.0 (`formalization.yaml`). Modifications consist of translating definitions, theorems, proofs, and repaired statements into Lean 4. No endorsement by the original authors is implied.

## Architecture & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2012_09619` and reuse canonical carriers and spectra from `Mathlib` and `PaperLib`:

- **Mathlib:** `SimpleGraph`, `SimpleGraph.Dart`, `SimpleGraph.adjMatrix`, `SimpleGraph.IsRegularOfDegree`, `SimpleGraph.IsBipartiteWith`, `SimpleGraph.cycleGraph`, `completeBipartiteGraph`, `Matrix.fromBlocks`, `Matrix.IsHadamard`.
- **PaperLib:**
  - `PaperLib.Combinatorics.SpectralGraph.HashimotoMatrix` (`SimpleGraph.hashimotoMatrix`, `SimpleGraph.bass_det_identity_of_isUnit`, `SimpleGraph.PrimeReducedCycleClass`)
  - `PaperLib.Combinatorics.SpectralGraph.IharaZeta` (`SimpleGraph.hasProd_one_sub_primeReducedCycleClass`, `SimpleGraph.hasProd_inv_one_sub_primeReducedCycleClass`, `SimpleGraph.iharaZetaSeries_mul_det_one_sub_X_smul`)
  - `PaperLib.Combinatorics.SpectralGraph.GroverWalk` (`SimpleGraph.groverRealMatrix`, `SimpleGraph.groverMatrix`, `SimpleGraph.dartReversal`, `SimpleGraph.symNormAdjMatrix`)
  - `PaperLib.Combinatorics.SpectralGraph.GroverSpectrum`
  - `PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra`
  - `PaperLib.LinearAlgebra.Matrix.BlockDeterminant` (`Matrix.det_fromBlocks_of_commute_bottom`, `Matrix.det_fromBlocks₂₂`)
  - `PaperLib.LinearAlgebra.Matrix.CirculantSpectral` (`Matrix.rowCirculant`, `Matrix.det_rowCirculant_eq_prod_eval`)

### Modules

| Module | Sections (`main.tex`) | Scope |
| :--- | :--- | :--- |
| `Papers.arxiv_2012_09619.WeightedZeta` | Section 2 | Dart walks, `B - J₀`, generalized weighted zeta matrices, Theorem 2, and finite-graph Theorem 1 |
| `Papers.arxiv_2012_09619.IharaEulerProduct` | Section 2.1 | Infinite Euler product, formal power series, and unrestricted `zpow`/field Bass formulas (Theorem 1) |
| `Papers.arxiv_2012_09619.GroverCRW` | Sections 3–4 | `T(G)`, Konno–Sato (Theorem 3), EHSW (Corollary 1), Grover CRW matrix `P = R J₀`, and Theorem 4 |
| `Papers.arxiv_2012_09619.RegularCRW` | Section 5 | Regular-graph CRW determinant, spectral mapping, spectrum, `d = 4` SRW, local vs global Hadamard (Theorem 5, Corollaries 2–3) |
| `Papers.arxiv_2012_09619.SemiregularCRW` | Section 6 | Semiregular bipartite CRW determinant, charpoly, and spectrum (Theorem 6, Corollaries 4–5) |
| `Papers.arxiv_2012_09619.CycleAndRegularSecondCRW` | Section 7 | Second-type CRW on `C_n` and uniform CRW on regular graphs (Theorems 7–8, Corollaries 6–8) |
| `Papers.arxiv_2012_09619.CounterexamplesAndWitnesses` | Sections 3–7 | Section 7 stochasticity lemmas, Case-1 discrepancy counterexamples, and non-vacuity witnesses |
| `Papers.arxiv_2012_09619` | All | Root re-export of all 7 submodules |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2012_09619.*`) |
| :--- | :--- |
| Sec. 2.1 (`134–193`): Cycles, Ihara zeta, `B`, `J₀`, `B - J₀` | `DartWalk`, `IsReducedCycle`, `IsPrimeCycle`, `PrimeReducedCycleClass`, `edgeAdjMatrix`, `edgeMatrix` |
| Theorem 1 (`196–205`): Hashimoto; Bass | `thm_ihara_euler_product`, `thm_ihara_euler_product_reciprocal`, `thm_ihara_bass_det`, `thm_ihara_bass_det_cleared`, `thm_ihara_bass_zpow`, `thm_ihara_bass_field`, `thm_ihara_euler_product_bass`, `thm_ihara_power_series` |
| Sec. 2.2 (`220–257`): `M(θ)`, `A_G(θ)`, `D_G(θ)` | `weightedZetaKernel`, `weightedZetaMatrix`, `weightedZetaAdjMatrix`, `weightedZetaDegMatrix` |
| Theorem 2 (`263–272`): Ide–Ishikawa–Morita–Sato–Segawa | `thm_weightedZeta_det`, `thm_weightedZeta_det_cleared` |
| Sec. 3 (`282–307`): Grover matrix `U`, SRW `T(G)` | `SimpleGraph.groverMatrix`, `srwMatrix`, `sum_srwMatrix_row`, `srwMatrix_complex_eigenvalue_real_and_abs_le_one` |
| Theorem 3 (`310–320`): Konno and Sato | `thm_konno_sato_cleared`, `thm_konno_sato`, `thm_konno_sato_zpow` |
| Corollary 1 (`329–337`): Emms–Hancock–Severini–Wilson | `cor_emms_hancock_severini_wilson_roots`, `cor_emms_hancock_severini_wilson_spec` |
| Sec. 4 (`346–376`): Grover CRW `P`, `R`, `P = R J₀` | `groverCRWMatrix`, `groverCRWMatrix_eq_normSq_groverMatrix`, `sum_groverCRWMatrix_col`, `groverCRWReflectMatrix`, `groverCRWMatrix_eq_reflect_mul_dartReversal` |
| Theorem 4 (`382–409`): CRW determinant formula | `crwAdjMatrix`, `crwDegMatrix`, `thm_groverCRW_det`, `thm_groverCRW_det_cleared` |
| Theorem 5 (`471–478`): Regular CRW determinant | `thm_regular_crw_det`, `thm_regular_crw_det_of_ne` |
| Corollary 2 (`523–536`): Regular CRW charpoly & spectral mapping | `cor_regular_crw_charpoly_det`, `cor_regular_crw_spectral_mapping` |
| Corollary 3 (`545–553`): Regular CRW spectrum | `cor_regular_crw_charpoly_roots`, `cor_regular_crw_charpoly_roots_real`, `cor_regular_crw_spec` |
| Sec. 5 (`577–583`): `d = 4` SRW & Hadamard coin | `groverCRWMatrix_four_regular_eq_transpose_uniform`, `localGroverCoin`, `IsNormalizedHadamard`, `localGroverCoin_isNormalizedHadamard_iff_of_two_le`, `not_isNormalizedHadamard_groverMatrix_top_fin_five` |
| Sec. 6 (`594–601`): `(r, s)`-semiregular bipartite, reduced 2-steps | `IsSemiregularBipartite`, `IsSemiregularBipartite.card_reduced_two_step_left`, `IsSemiregularBipartite.card_reduced_two_step_right` |
| Theorem 6 (`604–619`): Semiregular bipartite CRW determinant | `thm_semiregular_crw_det`, `thm_semiregular_crw_det_cleared`, `thm_semiregular_crw_det_zpow` |
| Corollary 4 (`892–907`): Semiregular bipartite CRW charpoly | `cor_semiregular_crw_charpoly_det`, `cor_semiregular_crw_charpoly_det_zpow` |
| Corollary 5 (`915–939`): Semiregular bipartite CRW spectrum | `cor_semiregular_crw_charpoly_roots`, `cor_semiregular_crw_spec` |
| Sec. 7 (`970–1035`): `P`, `U`, `W(C_n)` on `C_n` | `twoStateCRWMatrix`, `cycleShiftMatrix`, `cycleSecondCRWMatrix`, `cycleSecondCRWMatrix_nonneg`, `sum_cycleSecondCRWMatrix_col`, `cycleWeightMatrix` |
| Theorem 7 (`1041–1048`): Second-type CRW on `C_n` | `thm_cycle_secondCRW_charpoly` |
| Corollary 6 (`1213–1220`): Second-type CRW `C_n` roots | `cor_cycle_secondCRW_charpoly_roots`, `cor_cycle_secondCRW_spec` |
| Corollary 7 (`1251–1260`): Unbiased `a=b=c=d=1/2` on `C_n` | `cycleWeightMatrix_unbiased`, `cor_cycle_secondCRW_unbiased_spec` |
| Theorem 8 (`1302–1310`): Uniform CRW on regular graphs | `regularUniformCRWMatrix`, `sum_regularUniformCRWMatrix_row`, `sum_regularUniformCRWMatrix_col`, `thm_regular_uniformCRW_charpoly` |
| Corollary 8 (`1316–1325`): Uniform CRW spectrum | `cor_regular_uniformCRW_charpoly_roots`, `cor_regular_uniformCRW_spec` |

## Formalization Notes

The following minor, repairable discrepancies in `main.tex` (`arXiv:2012.09619v1`) were identified during formalization; each has a concrete compiled counterexample and a repaired formal statement in `Papers/arxiv_2012_09619/`:

1. **Section 4 factor order (`main.tex:375`, `arXiv:2012.09619v1`):** The text prints `P = J₀ R`, reversing the multiplication order. The true identity is `P = R J₀` (`Papers.arxiv_2012_09619.groverCRWMatrix_eq_reflect_mul_dartReversal`), with explicit counterexamples to `P = J₀ R` on `K₃` (`counterexample_groverCRW_eq_dartReversal_mul_reflect_top_fin3`) and the irregular path `P₃` (`counterexample_groverCRW_eq_dartReversal_mul_reflect_path3`).
2. **Section 5 parenthesization & discriminant square root (`main.tex:532, 549`, `arXiv:2012.09619v1`):** Corollary 2 (`main.tex:532`) prints an unmatched parenthesis `((λ + (4/d - 1)) 1/λ)` in place of `λ + (4/d - 1)/λ` (`cor_regular_crw_spectral_mapping`). In Corollary 3 (`main.tex:549`), the discriminant `4 λ_A² - d³(4 - d)` can be negative (for instance when `d = 2` and `λ_A = 0`), so the eigenvalues are formulated with `Complex.sqrt` (`cor_regular_crw_charpoly_roots`).
3. **Section 5 Hadamard property (`main.tex:583`, `arXiv:2012.09619v1`):** The global `2m × 2m` Grover matrix `U(G)` of any `d`-regular simple graph with `m ≥ 1` edges always contains zero entries and is never a normalized Hadamard matrix (`groverMatrix_not_isNormalizedHadamard`, `counterexample_groverMatrix_not_hadamard_K5` on `K₅`). The Hadamard characterization holds instead for the `d × d` local Grover coin `C_d` (`2 ≤ d`), which is normalized Hadamard if and only if `d = 4` (`localGroverCoin_isNormalizedHadamard_iff_of_two_le`). Additionally, for `d = 4` (`main.tex:577–581`), row- vs. column-stochastic convention relates the Grover CRW matrix and uniform CRW matrix by transposition: `groverCRWMatrix G K = (regularUniformCRWMatrix G 4 K)ᵀ` (`groverCRWMatrix_four_regular_eq_transpose_uniform`).
4. **Section 6 Theorem 6 sign typos (`main.tex:614–617`, `arXiv:2012.09619v1`):** The statement of Theorem 6 prints minus signs in `(1 - u²(4/r - 1))` and `(1 - u²(4/s - 1))`, contradicting its own proof (`main.tex:878–881`) and Corollaries 4–5 (`main.tex:902–905, 944`), which all use `+` signs. Concrete counterexamples on `K₂,₂` (`semiregular_crw_printed_minus_sign_counterexample`) and `C₄` at `u = 1/2` (`counterexample_thm6_minus_sign_cycle4`, `225/256 ≠ -63/256`) falsify the printed `-` signs while `thm_semiregular_crw_det` proves the `+`-sign identity. In addition, the two-step graph `G^{[i]}` at `main.tex:596–601` is in general a multigraph rather than a simple graph, so its `(q₁ + 1)q₂` / `(q₂ + 1)q₁` regularity is formalized directly via reduced two-step dart-pair cardinalities (`IsSemiregularBipartite.card_reduced_two_step_left`, `IsSemiregularBipartite.card_reduced_two_step_right`).
5. **Section 3 Corollary 1 & Section 6 Corollary 5 tree boundary (`main.tex:336, 934`, `arXiv:2012.09619v1`):** The `ℕ`-valued multiplicity formulas `2(m - n)` in Corollary 1 and `2(ε - ν)` in Corollary 5 require `|V| ≤ |E(G)|`; trees have `|E| = |V| - 1` (`counterexample_cor1_tree_K2` on `K₂`, `counterexample_cor5_tree_K12` on `K₁,₂`). Unrestricted integer-exponent `zpow` determinant identities (`thm_ihara_bass_field`, `thm_konno_sato_zpow`, `thm_semiregular_crw_det_zpow`, `cor_semiregular_crw_charpoly_det_zpow`) cover all finite simple graphs including trees, while the `ℕ`-power forms require `Fintype.card V ≤ G.edgeFinset.card`.
6. **Section 7 Corollary 8 multiplicity & proof typos (`main.tex:989, 1150, 1173, 1177, 1225, 1324`, `arXiv:2012.09619v1`):** Corollary 8 (`main.tex:1324`) prints `2(m - n)` rather than `2m - n` for the multiplicity of eigenvalue `0` (counterexample on `C₃`: `counterexample_cor8_mult_cycle3`, where `2(m - n) = 0 ≠ 3 = 2m - n`). Minor typographical slips in Section 7 (`modulo m` for `modulo n` at `main.tex:989`; `(a - c)(d - b)` for `(b - a)(c - d)` at `main.tex:1150`; `c + bd - 2ad` and `ab + cd - 2ad` for `ac + bd - 2ad` at `main.tex:1173, 1177`; and `det(I_{2n} - uU)` for `det(λ I_{2n} - U)` at `main.tex:1225`) are witnessed in `counterexample_sec7_proof_algebra_typos` and do not affect Theorem 7 or Corollaries 6–8 (`thm_cycle_secondCRW_charpoly`, `cor_cycle_secondCRW_charpoly_roots`, `cor_cycle_secondCRW_unbiased_spec`, `thm_regular_uniformCRW_charpoly`, `cor_regular_uniformCRW_charpoly_roots`).
