# The SDP Value for Random Two-Eigenvalue CSPs

Lean 4 formalization of *The SDP Value for Random Two-Eigenvalue CSPs* by Sidhanth Mohanty, Ryan O'Donnell, and Pedro Paredes (LIPIcs STACS 2020, Vol. 154, pp. 50:1–50:48, DOI: https://doi.org/10.4230/LIPIcs.STACS.2020.50).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms, inside `namespace Papers.lipics_stacs_2020_50` and exported via `Papers/lipics_stacs_2020_50.lean`.

## Source & Attribution

- **Title**: *The SDP Value for Random Two-Eigenvalue CSPs*
- **Author(s)**: Sidhanth Mohanty, Ryan O'Donnell, and Pedro Paredes
- **Copyright**: Copyright © Sidhanth Mohanty, Ryan O'Donnell, and Pedro Paredes (retained under CC BY 3.0).
- **Source**: `lipics-stacs-2020-50`; DOI: https://doi.org/10.4230/LIPIcs.STACS.2020.50; LIPIcs STACS 2020
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Mathlib`**: finite-dimensional and Hilbert-space spectral theory, `Matrix.PosSemidef`, `Matrix.IsHermitian`, `SimpleGraph`, `PMF`, `Polynomial`, `Filter.Tendsto`, and real/complex calculus.
- **`TauCeti`**: `TauCeti.Analysis.InnerProductSpace.Adjoint`, `TauCeti.Analysis.Calculus.FDeriv.Det.Basic`, `TauCeti.Analysis.Matrix.Normed`.
- **`Cslib` & `CslibFrontier`**: `Cslib.Probability.PMF`, `CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace`, `CslibFrontier.Computability.PCP.TwoProverGame.Tsirelson`, `CslibFrontier.Foundations.Quantum.Pauli`, `CslibFrontier.Foundations.Quantum.POVM`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/lipics_stacs_2020_50.lean` | Umbrella module re-exporting all 23 submodules. |
| `Defs.lean` | 2XOR instances, `optVal`, `sdpVal`, `sdpMatVal`, `eigVal`, `IsTwoEigenvalueAtom`, `IsPmOneMatrix`, `ConstraintLift`, `SignAssignment`, `instanceAdjMatrix`, `nomadicMatrix`, `absBaseNomadicMatrix`, `randomLiftPMF`, `IsEdgeUniformNegationLaw`, `randomSignedLiftPMF`, `variableNegationLaw`, `bipartiteConstraintNegationLaw`. |
| `OperatorTheory.lean` | `IsApproxEigenvalue`, `opLambdaMin`, `opLambdaMax`, Rayleigh variational characterizations, isolated-spectrum eigenvector theorem, and Gelfand's spectral-radius formula. |
| `QuantumAndExamples.lean` | `Nonlocal2XORGame`, `classicalValue`, `quantumValue`, inductive Clifford algebra (`pauliY`, `cliffordOp`), Tsirelson's equivalence `quantumValue_eq_sdpVal`, CHSH, `walshHadamard`, `forrelationAtom`, `sort4Atom`, `completeAtom`, `negCompleteAtom`, and `nae3SatPred`. |
| `IharaBass.lean` | Additive-product parameters `alphaGr`, `rX`, deformed Laplacian `deformedLaplacian`, signed-graph Ihara–Bass identities (`ihara_bass_poly`, `ihara_bass_real`, `ihara_bass_zpow`), nomadic walk polynomials, and the trace identity `simpleCircuits_eq_trace_formula`. |
| `SpectralTransfer.lean` | Transfer from `ρ(B_I) ≤ √α_G + ε` to sharp bounds on `λ_max(A_I)` and `λ_min(A_I)` (`exists_nomadic_eigenvalue_of_adj_gt`, `exists_nomadic_eigenvalue_of_adj_lt`, `nomadic_eigenvalue_gap_upper`, `nomadic_eigenvalue_gap_lower`). |
| `AlonHooryLinial.lean` | Non-backtracking walks (`NBWalk`), cycle extraction, forest walk uniqueness, Alon–Hoory–Linial irregular Moore bound (`alon_hoory_linial_moore_bound`), and logarithmic average-degree corollary (`sum_degree_le_of_no_short_cycles`). |
| `TangleFreeGraph.lean` | `IsVertexTangleFree`, `IsTangleFree`, `IsAtMostUnicyclic`, excess-degree bound `card_degree_ge_three_of_tangleFree`, and unicyclic non-backtracking walk bound `card_nbWalk_le_two_of_unicyclic`. |
| `AdditiveProduct.lean` | Infinite additive product `TreeVertex`, spheres `treeSphere`, `TreeL2`, bounded self-adjoint atom and adjacency operators `treeAtomOp`, `treeAdjOp`. |
| `AdditiveProductSpectrum.lean` | Infinite nomadic operator `treeNomadicOp`, `spectralRadius_treeNomadicOp_le`, deformed-operator transfer, and `spectrum_treeAdjOp_subset` (`Spec(A_X) ⊆ [λ₁ + λ₂ - r_X, λ₁ + λ₂ + r_X]`). |
| `AdditiveProductWitness.lean` | Truncated radial witnesses `truncatedWitnessVec` and boundary spectrum membership (`add_rX_mem_spectrum_treeAdjOp`, `sub_rX_mem_spectrum_treeAdjOp`). |
| `CoveringSignings.lean` | Balanced signings (`IsBalancedSigning`, `signedAdjMatrix_eq_conj_of_balanced`), covering maps (`coverMap`, `coverSign`), `IsLBad`, and local ball isomorphism `coverMap_injOn_treeBall_of_not_isLBad`. |
| `SDPConstruction.lean` | Local witness vectors `localWitnessVec`, unit-diagonal PSD Gram matrix `sdpWitnessMatrix`, and deterministic trace approximation `abs_trace_instanceAdjMatrix_mul_sdpWitnessMatrix_sub_le`. |
| `RandomLiftMatching.lean` | Subgraph inclusion probabilities in random `n`-lifts (`randomLiftPMF_containsEdgeSet`, `randomLiftPMF_containsEdgeSet_le_exp`) and BFS tree/cycle extraction on local balls. |
| `RandomLifts.lean` | High-probability bounds on `L`-bad vertices (`prob_card_isLBad_ge_le`), tangle-freeness (`tangleFreeKappa`, `prob_not_isTangleFree_le`), and high-probability SDP witness existence (`exists_sdp_witness_whp`). |
| `TraceMethodLinkages.lean` | `matrixSpectralRadius`, `Linkage`, validity, external/internal tangle-freeness, singleton-freeness, and basic graph/trace inequalities. |
| `TraceMethodExpansion.lean` | Selective tangle-free nomadic operator `tangleFreeNomadic`, `selectiveTrace`, nonnegativity, and expansion `selectiveTrace_eq_sum_linkages`. |
| `TraceMethodSetup.lean` | Zero expectation for singletons (`expected_weight_eq_zero_of_not_singletonFree`), Markov reduction (`prob_spectralRadius_gt_of_expected_le`), and vertex-count bounds for valid singleton-free linkages. |
| `TraceMethodEncode.lean` | Fresh/boundary/stale step classification (`StepKind`), canonical relabeling (`Linkage.canonicalize`), and canonicalization fiber bound `card_fiber_canonicalize_le`. |
| `TraceMethodGelfand.lean` | Base-graph non-backtracking walk count (`deltaCount`, `card_baseNBWalk_le`) via Gelfand's formula for `|B_1|`. |
| `TraceMethodBlocks.lean` | Prefix tangle-free unicyclic stale-walk indexing (`staleWalkIndex_lt_two`), block starts (`Linkage.isBlockStart`), and `LinkageSkeleton` counting (`card_linkageSkeleton_le`). |
| `TraceMethodCount.lean` | Bordenave-style linkage counting bound `card_linkages_le` (Lemma 83). |
| `TraceMethodMain.lean` | High-probability nomadic spectral-radius bounds `prob_nomadicSpectralRadius_ge_le`, `prob_nomadicSpectralRadius_ge_tendsto_zero`, `prob_nomadicSpectralRadius_twoEig_ge_le`, and `prob_nomadicSpectralRadius_twoEig_ge_tendsto_zero`. |
| `MainResults.lean` | Main theorems (Theorems 1, 2, 23, 25, 46, 88), joint non-vacuity witnesses, and compiling counterexamples for the formalization notes below. |

## Theorem Map

All declarations live in `namespace Papers.lipics_stacs_2020_50` (line numbers refer to `paper.md`).

| Source Item (`paper.md`) | Lean Declaration(s) |
| :--- | :--- |
| Theorem 1 (L53) | `sort4_sdp_threshold_unsat`, `sort4_sdp_threshold_sat`, `sort4_sdp_c_eq_one` (`MainResults.lean`) |
| Theorem 2 (L59) | `forrelation_sdp_eig_whp` (`MainResults.lean`) |
| Definitions 3–6 (L120–139) | `TwoXORInstance`, `adjMatrix`, `optVal`, `eigVal`, `sdpVal`, `sdpMatVal`, `sdpVal_eq_sdpMatVal`, `optVal_le_sdpVal`, `sdpVal_le_eigVal` (`Defs.lean`) |
| Definition 7, Prop. 8, Facts 9–10 (L165–176) | `IsTwoEigenvalueAtom`, `IsTwoEigenvalueAtom.quad_eq_zero`, `sum_sq_eq`, `sum_mul_eq_of_ne` (`Defs.lean`) |
| Definitions 11–12, 15, 17 (L184–198) | `ConstraintLift`, `ConstraintLift.bipartiteGraph`, `SignAssignment`, `instanceAdjMatrix`, `instanceTwoXOR`, `randomLiftPMF`, `IsEdgeUniformNegationLaw`, `randomSignedLiftPMF` (`Defs.lean`) |
| Definition 16 (L192) | `TreeVertex`, `treeAdjOp` (`AdditiveProduct.lean`) |
| Definitions 19–20 (L203–209) | `InstanceDart`, `nomadicMatrix`, `absBaseNomadicMatrix` (`Defs.lean`) |
| Theorem 21 (L221) & Theorem 38 (L428) | `deformedLaplacian`, `ihara_bass_poly`, `ihara_bass_real`, `ihara_bass_zpow`, `ihara_bass_exponent₁_eq`, `ihara_bass_exponent₂_eq` (`IharaBass.lean`) |
| Theorem 22 (L233) | `prob_nomadicSpectralRadius_twoEig_ge_le`, `prob_nomadicSpectralRadius_twoEig_ge_tendsto_zero` (`TraceMethodMain.lean`) |
| Theorem 23 (L242) & Theorem 46 (L709) | `prob_maxEigenvalue_ge_le`, `prob_minEigenvalue_le_le`, `instanceAdjMatrix_spectrum_whp` (`MainResults.lean`) |
| Theorem 24 (L252) & Theorem 48 (L730) | `sdpWitnessMatrix`, `abs_trace_instanceAdjMatrix_mul_sdpWitnessMatrix_sub_le` (`SDPConstruction.lean`), `exists_sdp_witness_whp` (`RandomLifts.lean`) |
| Theorem 25 (L264) | `sdpVal_and_eigVal_concentrate_whp` (`MainResults.lean`) |
| Definition 26, Theorem 27, Example 28 (L373–378) | `Nonlocal2XORGame`, `classicalValue_eq_optVal`, `quantumValue_eq_sdpVal`, `chshGame`, `optVal_chsh`, `sdpVal_chsh`, `quantumValue_chsh`, `chsh_eq_sort4_sub_half` (`QuantumAndExamples.lean`) |
| Definitions 29–30, 35–36; Theorems 31–32; Cor. 33; Facts 34, 37 (L407–422) | `IsApproxEigenvalue`, `isApproxEigenvalue_of_mem_spectrum`, `exists_eigenvector_of_isolated_mem_spectrum`, `opLambdaMin`, `opLambdaMax`, `opLambdaMax_eq_sSup_rayleigh`, `opLambdaMin_eq_sInf_rayleigh`, `tendsto_norm_pow_rpow_spectralRadius` (`OperatorTheory.lean`) |
| Claim 39, Prop. 40, Cor. 41, Lemma 42, Cor. 43, Def. 44, Cor. 45 (L460–643) | `nomadicPoly_aeval_eq_walkMatrix`, `hasDerivAt_log_det`, `neg_mul_deriv_log_det_one_sub_smul`, `deformedLaplacian_mul_nomadicGenFun`, `simpleCircuits_eq_trace_formula` (`IharaBass.lean`) |
| Theorem 47 (L725), Lemmas 49–53 (L742–878) | `sum_treePathWeight_sq_sphere`, `card_treeNeighbors_eq` (`AdditiveProduct.lean`), `spectralRadius_treeNomadicOp_le`, `isApproxEigenvalue_treeNomadicOp_of_deformed`, `spectrum_treeAdjOp_subset` (`AdditiveProductSpectrum.lean`), `add_rX_mem_spectrum_treeAdjOp`, `sub_rX_mem_spectrum_treeAdjOp` (`AdditiveProductWitness.lean`) |
| Def. 54, Lemmas 55–56, Def. 57 (L1018–1037) | `IsBalancedSigning`, `signedAdjMatrix_eq_conj_of_balanced`, `coverMap`, `coverSign`, `IsLBad`, `coverMap_injOn_treeBall_of_not_isLBad` (`CoveringSignings.lean`) |
| Lemma 59 (L1042) & Prop. 64 (L1112) | `prob_card_isLBad_ge_le`, `tangleFreeKappa`, `prob_not_isTangleFree_le` (`RandomLifts.lean`) |
| Theorem 60 (L1088) & Theorem 79 (L1296) | `prob_nomadicSpectralRadius_ge_le`, `prob_nomadicSpectralRadius_ge_tendsto_zero` (`TraceMethodMain.lean`) |
| Defs. 63, 65–67, 71–74; Lemma 68, Claim 69, Lemma 70, Lemmas 75–77, Cor. 78 (L1108–1286) | `IsTangleFree`, `card_degree_ge_three_of_tangleFree` (`TangleFreeGraph.lean`), `Linkage`, `selectiveTrace_nonneg`, `selectiveTrace_eq_trace_of_isTangleFree`, `selectiveTrace_eq_sum_linkages` (`TraceMethodExpansion.lean`), `expected_weight_eq_zero_of_not_singletonFree`, `prob_spectralRadius_gt_of_expected_le`, `card_vertSet_le_of_valid_singletonFree` (`TraceMethodSetup.lean`) |
| Defs. 80, 82, 84–85; Fact 81; Lemma 83; Prop. 86 (L1306–1328) | `StepKind`, `Linkage.card_fresh_eq`, `Linkage.canonicalize`, `card_fiber_canonicalize_le` (`TraceMethodEncode.lean`), `card_baseNBWalk_le` (`TraceMethodGelfand.lean`), `card_linkageSkeleton_le` (`TraceMethodBlocks.lean`), `card_linkages_le` (`TraceMethodCount.lean`) |
| Fact 87 (L1421) & Theorem 88 (L1442) | `sdp_trace_le_card_mul_maxEigenvalue`, `card_mul_minEigenvalue_le_sdp_trace` (`Defs.lean`), `sdp_trace_bounds_whp` (`MainResults.lean`) |

### Joint Non-Vacuity Witnesses

The following unconditional witnesses in `MainResults.lean` verify that the hypotheses of the main theorems are jointly satisfied on concrete non-degenerate instances:

- `Papers.lipics_stacs_2020_50.witness_sort4_c7_bipartiteNegation`: `Sort_4` (`Forrelation_1`, `r = 4, λ₁ = √2, λ₂ = -√2`) at `c = 7` with `bipartiteConstraintNegationLaw`.
- `Papers.lipics_stacs_2020_50.witness_sort4_c2_variableNegation`: `Sort_4` at `c = 2` with `variableNegationLaw`.
- `Papers.lipics_stacs_2020_50.witness_nae3sat_c3_joint`: NAE-3SAT (`-K_3`, `r = 3, λ₁ = 1, λ₂ = -2`) at `c = 3` with `variableNegationLaw`, satisfying both sharp multiplicity thresholds.

## Formalization Notes

During formalization, five subtle details in the statements of `paper.md` (LIPIcs STACS 2020) required explicit sharpening; each is accompanied by a compiling counterexample theorem in `MainResults.lean` proved under standard Lean axioms.

1. **Parenthesization of exponents in the Ihara–Bass prefactor (Theorems 21 and 38, `paper.md:221, 428`)**:
   In the printed identity for $\det(\mathbb{1} - t B)$, the exponents on $(1 + \lambda_1 t)$ and $(1 + \lambda_2 t)$ appear without outer parentheses around $(c m_i - n)$, where $m_i$ is the multiplicity of $\lambda_i$ in each atom and $n$ is the lift size (total vertex count $r n$). On $K_2$ at $c = 2, n = 1$ ($\lambda_1 = 1, \lambda_2 = -1, m_1 = m_2 = 1$), `Papers.lipics_stacs_2020_50.counterexample_ihara_bass_unparenthesized_exponent` shows that evaluating the unparenthesized exponents yields a strictly smaller value than the actual determinant. The repaired formulas `ihara_bass_poly`, `ihara_bass_real`, and `ihara_bass_zpow` (`IharaBass.lean`) use the exact parenthesized exponents $n (c m_1 - r)$ and $n (c m_2 - r)$ (equivalently $c n m_i - |V|$).

2. **Sharp eigenvalue multiplicity thresholds for spectral bounds (Theorems 23, 25, 46, and 88, `paper.md:242, 264, 709, 1442`)**:
   Passing from the nomadic spectral radius bound $\rho(B) \le \sqrt{\alpha_{\mathrm{gr}}} + \varepsilon$ to the upper bound $\lambda_{\max}(A_{\mathcal{I}_n}) \le \lambda_1 + \lambda_2 + r_X + \varepsilon$ via the Ihara–Bass deformed Laplacian requires $(c - 1)\lambda_1 \ge -\lambda_2$ (otherwise the isolated trivial eigenvalue $c \lambda_1$ lies strictly above $\lambda_1 + \lambda_2 + r_X$); symmetrically, the lower bound $\lambda_{\min}(A_{\mathcal{I}_n}) \ge \lambda_1 + \lambda_2 - r_X - \varepsilon$ requires $(c - 1)(-\lambda_2) \ge \lambda_1$. For the asymmetric two-eigenvalue atoms $-K_3$ ($\lambda_1 = 1, \lambda_2 = -2$) and $K_3$ ($\lambda_1 = 2, \lambda_2 = -1$) at $c = 2$, `Papers.lipics_stacs_2020_50.counterexample_negComplete3_c2_upper_threshold` and `Papers.lipics_stacs_2020_50.counterexample_complete3_c2_lower_threshold` prove that **every** $n$-lift ($n \ge 1$) and **every** signing deterministically violates the printed spectral edge bound. Our main theorems include these exact sharp threshold hypotheses (`-lam₂ ≤ (c - 1) * lam₁` and `lam₁ ≤ (c - 1) * (-lam₂)`), which hold automatically for every bipartite/symmetric-spectrum atom (`Forrelation_k`, `Sort_4`) at all $c \ge 2$ and for NAE-3SAT (`-K_3`) at all $c \ge 3$.

3. **Vertex-count scaling factor in SDP trace bounds (Theorems 24, 48, and 88, `paper.md:252, 730, 1442`)**:
   An $n$-lift of $r$-vertex atoms has $|V(\mathcal{I}_n)| = r n$ vertices, so the SDP trace of a unit-diagonal PSD matrix scales with $|V(\mathcal{I}_n)| = r n$ rather than $n$. On $K_2$ at $c = 2, n = 1$, `Papers.lipics_stacs_2020_50.counterexample_vertex_count_factor` witnesses a unit-diagonal PSD matrix achieving trace $(\lambda_1 + \lambda_2 + r_X) \cdot (r n) = 4 > (\lambda_1 + \lambda_2 + r_X + \tfrac{1}{2}) \cdot n = 2.5$. Our formalizations (`abs_trace_instanceAdjMatrix_mul_sdpWitnessMatrix_sub_le`, `exists_sdp_witness_whp`, `sdp_trace_bounds_whp`) state the exact scaling factor `((r * n : ℕ) : ℝ)`.

4. **Edge-level vs. vertex-level 1-wise uniform negations (Definition 17, `paper.md:198`)**:
   Literal 1-wise uniformity of individual vertex signs $\xi^{(f)}_i$ per constraint $f$ permits perfectly correlated vertex signs $\xi^{(f)}_0 = \xi^{(f)}_1 = \sigma_f \sim \mathrm{Unif}(\{\pm 1\})$, under which every induced edge sign $\xi^{(f)}_0 \xi^{(f)}_1 = \sigma_f^2 = +1$ is deterministically $+1$. On $K_2$ at $c = 3$, `Papers.lipics_stacs_2020_50.counterexample_correlated_vertex_signs_def17` proves that every $n$-lift under this correlated law deterministically has $\lambda_{\max}(A_{\mathcal{I}_n}) \ge 3 > 2\sqrt{2} = \lambda_1 + \lambda_2 + r_X$. The repaired condition `IsEdgeUniformNegationLaw` (`Defs.lean`) requires each nonzero edge $(u, v)$ of every atom to receive a uniformly random product sign $\xi^{(f)}_u \xi^{(f)}_v \in \{\pm 1\}$; both standard models in the paper—independent variable negations (`variableNegationLaw`) and bipartite constraint-side negations (`bipartiteConstraintNegationLaw`)—are proved to satisfy `IsEdgeUniformNegationLaw`.

5. **Finite-dimensional Gram-matrix realization of the SDP witness (Theorem 48 / Section E, `paper.md:730`)**:
   Section E.3 of the paper writes the SDP witness as $\sum_v \tilde{g}_v \tilde{g}_v^\dagger$ (i.e., $G^\mathsf{T} G$ where the columns of $G$ are the truncated wave vectors $\tilde{g}_v$), which need not have unit diagonal at $L$-bad vertices where the local neighborhood fails to be a tree. Instead, `SDPConstruction.lean` defines `sdpWitnessMatrix` directly as $G G^\mathsf{T}$ (rather than Section E.3's $G^\mathsf{T} G$) using the unit-norm local wave vectors `localWitnessVec` in $\mathbb{R}^{V(\mathcal{I}_n)}$ (avoiding any auxiliary Gaussian process), so that positive semidefiniteness and the unit-diagonal property hold unconditionally—including at $L$-bad vertices—alongside the trace-approximation bound.
