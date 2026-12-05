# A Refined Laser Method and Faster Matrix Multiplication (`arXiv:2010.05846`)

Lean 4 formalization of **Josh Alman and Virginia Vassilevska Williams**, *"A Refined Laser Method and Faster Matrix Multiplication"*, `arXiv:2010.05846` (published in *TheoretiCS*, Volume 3, 2024, `DOI: 10.46298/theoretics.24.21`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Scope

This package formalizes the analytical definitions, lemmas, theorems, optimization properties, and Coppersmith–Winograd tensor constructions across **Sections 2–6.4** and **Appendices A–B** of `arXiv:2010.05846`, together with bidirectional bridges to `PaperLib` and `CslibFrontier`:

1. **Preliminaries & Algebraic Tensor Framework (Section 2)**:
   - Coordinate trilinear tensors (`PaperLib.PiTensorProduct.TriTensor` on `⨂[R]^3`), restrictions, Kronecker products, tensor powers, direct sums, asymptotic rank `asymptoticTriRank`, and the matrix multiplication exponent `matMulExp` over arbitrary fields `F` (`PaperLib/LinearAlgebra/PiTensorProduct/{CoordinateTriTensor,AsymptoticRank,MatrixMultiplication}.lean`).
   - Equivalence with upstream `Cslib.Tensor` restrictions/rank and `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega F ≤ matMulExp F` (`CoppersmithWinogradRank.lean`).
   - **Theorem 2.1 (`thm:schonhage`, `schonhage_asymptotic_sum`)**: Schönhage's asymptotic sum inequality over arbitrary fields.
   - **Sections 2.5–2.7 (`TensorValue.lean`)**: 6-fold symmetrization `symTensor` and randomized asymptotic `τ`-value `tauValue` (`V_τ(T)`), super-multiplicativity (`tauValue_triKron_ge`), power invariance (`tauValue_triTensorPow`), symmetry invariance (`tauValue_symTensor_eq`), direct-sum super-additivity (`tauValue_triDirectSum_ge`, `tauValue_triCopySum_ge`, `tauValue_triSigmaDirectSum_ge`), exact rectangular evaluation `tauValue_matMulTensor` (`V_τ(⟨a, b, c⟩) = (abc)^τ` for `τ ≥ 2/3`), and exponent bridge `matMulExp_le_three_mul_of_lt_tauValue`.
   - **Section 2.8 (`CoppersmithWinogradRank.lean`)**: Coppersmith–Winograd tensor `cwTensor F q` (`CW_q`), polynomial border-rank identity over `Polynomial F`, Lagrange-interpolated asymptotic rank upper bound over arbitrary (including small finite) fields via finite-field extensions `FiniteField.Extension`, matricization lower bound `q + 2 ≤ triRank (cwTensor F q)`, and exact equality `asymptoticTriRank_cwTensor F q = q + 2`.
   - **Section 2.9 (`thm:SS`, `exists_threeAPFree_zmod_exp_sqrt_log`)**: Salem–Spencer (3-AP-free) subsets of `ZMod M` of size `≥ M · exp(-C √(log M))` derived from Mathlib's integer Roth–Behrend bound (`rothNumberNat`).
   - **Section 2.1 (`LaserAppendix.lean`)**: Stirling-free multinomial entropy bounds `multinomial_le_prod_entTerm_pow` and `prod_entTerm_pow_div_le_multinomial`.

2. **Subtensor Diagonalization & Optimality (Section 3, `Diagonalization.lean`, `LaserBlocks.lean`)**:
   - **Theorem 3.1 (`thm:newidea`, `diagonalize_subtensors`, `diagonalize_subtensors_of_map`, `exists_diagonal_subset`)**: probabilistic zeroing-out diagonalization of a partitioned tensor with `n` diagonal subtensors `T_{iii}` and `mn` off-diagonal subtensors `T_{ijk}` (`i, j, k` distinct, `m ≥ 1`), yielding a subset `I ⊆ [n]` of size `|I| ≥ 2n / (3 √(3m))` whose zeroing out leaves `∑_{i ∈ I} T_{iii}` (with `LaserBlocks.exists_diagonal_subset_unrestricted` removing `m ≥ 1` via 3-copy lifting).
   - **Theorem 3.2 (`thm:opt1`, `general_diagonalization_optimality` & `general_tensor_diagonalization_optimality`)**: greedy hitting-set optimality construction for `n ≥ m` (with `n` sufficiently large), producing `|S| = mn` distinct triples that intersect every `I ⊆ [n]` of size `n log n / √m`, together with the corresponding `TriTensor` diagonalization optimality.
   - **Theorem 3.3 (`thm:opt2`, `free_diagonalization_optimality` & `free_tensor_diagonalization_optimality`)**: probabilistic free-hypergraph optimality construction for `log^2 n ≤ m ≤ √(n/6)` (with `n` sufficiently large), producing `|S| ≤ 2mn` triples with pairwise intersections `≤ 1` that intersect every `I ⊆ [n]` of size `n log n / √m`, together with its realization on free `TriTensor` families (`IsFreeTensor`).

3. **The Refined Laser Method & Appendices A–B (Section 4 & Appendices A–B, `LaserAppendix.lean`, `LaserBlocks.lean`, `LaserMethod.lean`)**:
   - **Appendix A (`Lemma A.1`, `exists_grid_rounding` & `tendsto_{alphaN,alphaB,alphaV,maxBetaN}_of_approx`)**: rounding distributions to `1/n`-grid distributions while preserving zero coordinates and continuity of `α_N`, `α_B`, `α_V`, and `max_{β ∈ D_α} β_N` (via affine convex-combination witnesses matching exact marginal shifts).
   - **Appendix B (`lem:apppowermean`, `exists_ratio_rpow_ge_of_sum_le`)**: probabilistic existence of an outcome achieving `(a(ω))^{3/2} / (b(ω))^{1/2} ≥ (E[a])^{3/2} / (E[b])^{1/2}` via Hölder's inequality (`p = 3/2, q = 3`).
   - **Theorem 4.1 (`thm:main`, `refined_laser_method`)**: for every `P`-partitioned tensor `T` over any field `F`, any distribution `α` on `P.support`, and any `τ : ℝ`,
     `α_V · α_B · √(α_N / max_{β ∈ D_α} β_N) ≤ V_τ(T)`.

4. **Marginal Optimization & Heuristics (Section 5, `LaserOptimization.lean`)**:
   - Decomposition `laserObj_eq_marginal_decomp` into marginal entropy `α_B`, Problem 1 (`α_V · √(α_N)`), and Problem 2 (`√(max_{β ∈ D_α} β_N)`).
   - Strict concavity `strictConcaveOn_logAlphaN` and **unique attainment** of Problem 2 (`existsUnique_max_problem2`) and Problem 1 (`existsUnique_max_problem1`) on every nonempty fixed-marginal polytope `D_γ`.
   - Section 5.2 Heuristics 2 and 4 (`laserObj_eq_unrefined_of_subsingleton_sameMarginals`, `sqrt_alphaN_div_maxBetaN_eq_one_iff`, `sqrt_alphaN_div_maxBetaN_lt_one_iff`).

5. **Powers of the Coppersmith–Winograd Tensor & Unconditional `< 5/2` Bound (Sections 6.1–6.4, `CoppersmithWinograd.lean`)**:
   - **Section 6.1 (`cwPartitioned`)**: `5`-partition of `CW_q`, subtensor isomorphisms, singleton fixed-marginal polytope `D_α = {α}` (`cwPartitioned_sameMarginals_subsingleton`), closed-form lower bound `tauValue_cwTensor_ge_of_symDist`, and unconditional analytical bounds `matMulExp F ≤ 27 / 11 < 5 / 2` (`matMulExp_le_twenty_seven_elevenths`, `matMulExp_lt_five_halves`) and `Cslib.Circuits.Arithmetic.MatrixMultiplication.omega F < 5 / 2` (`cslib_omega_lt_five_halves`) over **every** field `F` (including finite fields of arbitrary characteristic).
   - **Sections 6.2–6.4 (`cwPowerPartitioned`, `cwSubtensorSplit`)**: `(2t + 3)`-partition of `CW_q^⊗t`, recursive Kronecker splitting `triIso_cwSubtensorSplit_subtensor` of `T^{2s}_{IJK}`, exact merging isomorphisms `triIso_cwPower_subtensor_IJ0` / `_0IJ` / `_J0I`, `tauValue_cwPower_subtensor_IJ0`, exact fiber-cardinality formula `card_cwPowerPart_fiber`, and non-degenerate strict-penalty witness `cwSquare_exists_dist_alphaN_lt_maxBetaN` (`α_N = 3 < 6 ≤ max_{β ∈ D_α} β_N` on `CW_q^⊗2`).
   - *Numerical solver scope note (Section 6.5)*: Section 6.5 reports numerical floating-point convex-optimization certificates computed in Maple/CVX on `CW_5^⊗32` (`ω < 2.3728596`); those external numerical solver runs are outside analytical proof scope, while the complete analytical framework of Sections 2–6.4 + Appendices A–B and the unconditional closed-form bound `ω ≤ 27/11 < 5/2` over every field are proved in full.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2010_05846/Diagonalization.lean` | §3 probabilistic zeroing-out diagonalization (`thm:newidea`, Theorem 3.1) and `n log n / √m` optimality for general and free tensors (`thm:opt1`, `thm:opt2`, Theorems 3.2 & 3.3) |
| `Papers/arxiv_2010_05846/TensorValue.lean` | §§2.5–2.7 `symTensor`, randomized asymptotic `τ`-value `tauValue`, super-multiplicativity, super-additivity |
| `Papers/arxiv_2010_05846/CoppersmithWinogradRank.lean` | §2.4 Theorem 2.1 (`thm:schonhage`), `CslibFrontier` bridges, §2.8 `cwTensor` & `R̃(CW_q) = q + 2`, §2.9 Behrend `ZMod M` bound (`thm:SS`) |
| `Papers/arxiv_2010_05846/LaserAppendix.lean` | §2.1 multinomial entropy bounds, §4 `PPartitionedTensor`, Appendix A (`Lemma A.1`), Appendix B (`lem:apppowermean`) |
| `Papers/arxiv_2010_05846/LaserBlocks.lean` | §3 tensor-level `thm:opt1`, §4 block Kronecker decomposition, free property, projection fibers, `ZMod M` independence, pruning |
| `Papers/arxiv_2010_05846/LaserMethod.lean` | §4 fixed-`n` hashing grid step and **Theorem 4.1 (`refined_laser_method`, `thm:main`)** |
| `Papers/arxiv_2010_05846/LaserOptimization.lean` | §5 `marginalPolytope`, Problem 1 / Problem 2 uniqueness (`existsUnique_max_problem1`, `existsUnique_max_problem2`), §5.2 Heuristics 2 & 4 |
| `Papers/arxiv_2010_05846/CoppersmithWinograd.lean` | §§6.1–6.4 `CW_q` & `CW_q^⊗t` partitions, splitting, merging, `matMulExp F ≤ 27/11 < 5/2`, non-vacuity & formalization-note theorems |
| `Papers/arxiv_2010_05846.lean` | Top-level public umbrella re-exporting all modules |

## Formalization Notes

Two clerical typographical slips in Section 6.4 (`main.tex`, `arXiv:2010.05846`) are recorded below alongside their compiling counterexample theorems and sharp repairs (all proved strictly under standard Lean axioms):

1. **Value of `T^2_{220}` (`main.tex:602–605`, `arXiv:2010.05846`)**:
   When illustrating subtensor merging on `CW_q^⊗2`, `main.tex:602–605` decomposes `T^2_{220}` into `T^1_{200} ⊗ T^1_{020} ≡ ⟨1, 1, 1⟩`, `T^1_{020} ⊗ T^1_{200} ≡ ⟨1, 1, 1⟩`, and `T_{110} ⊗ T_{110}` written with a single sum (giving inner dimension `q` instead of `q^2` for `T^1_{110} ⊗ T^1_{110} ≡ ⟨1, q^2, 1⟩`), thus writing the merged inner dimension as `q + 1 + 1 = q + 2` and concluding `V_τ(T^2_{220}) = (q + 2)^τ` instead of `(q^2 + 2)^τ`.
   - **Counterexample theorem**: `Papers.arxiv_2010_05846.cwSquare_subtensor_220_tauValue_gt_claim` proves that for every field `F`, every `q ≥ 2`, and every `τ ≥ 2/3`, `((q + 2 : ℕ) : ℝ) ^ τ < tauValue F ((cwPowerPartitioned F q 2).subtensor 2 2 0) τ` (hence `≠`).
   - **Sharp repair**: `Papers.arxiv_2010_05846.tauValue_cwSquare_subtensor_220` and `Papers.arxiv_2010_05846.card_cwSquare_part_two` prove `|X_2^2| = q^2 + 2` and `V_τ(T^2_{220}) = (q^2 + 2)^τ` for all `q ≥ 1` and `τ ≥ 2/3`.

2. **Index-sum constraint and top multinomial index in the general `T^t_{I, J, 0}` formula (`main.tex:607`, `arXiv:2010.05846`)**:
   In the general merging formula for `T^t_{I, J, 0}` (`main.tex:607`), the display writes `I + J = t` and top multinomial index `t/2` (`\binom{t/2}{b, (J-b)/2, (I-b)/2}`). Because `CW_q^⊗t` has `t` tensor factors and every nonzero entry of `CW_q` has 0-indexed part sum `2`, every nonzero subtensor `T^t_{I, J, K}` satisfies `I + J + K = 2t` (`main.tex:575`); at `K = 0` this requires `I + J = 2t`, and the three part counts `(J - b)/2 + b + (I - b)/2 = (I + J)/2 = t` partition the `t` coordinate positions (so the top multinomial index is `t`, matching `q^2 + 2` at `t = 2, I = J = 2`).
   - **Counterexample & non-vacuity theorems**: `Papers.arxiv_2010_05846.cwPower_subtensor_IJ0_sum_t_eq_zero` proves that for every `t ≥ 1` and `I + J = t`, `T^t_{I, J, 0} = 0` and `V_τ(T^t_{I, J, 0}) = 0`; `Papers.arxiv_2010_05846.cwPower_exists_IJ_sum_t_and_sum_two_t` witnesses that both `I + J = t` (vanishing) and `I' + J' = 2t` (nonvanishing) are inhabited for all `q ≥ 1, t ≥ 1`.
   - **Sharp repair**: `Papers.arxiv_2010_05846.triIso_cwPower_subtensor_IJ0` (and rotational twins `triIso_cwPower_subtensor_J0I`, `triIso_cwPower_subtensor_0IJ`), `Papers.arxiv_2010_05846.tauValue_cwPower_subtensor_IJ0`, and `Papers.arxiv_2010_05846.card_cwPowerPart_fiber` prove `T^t_{I, J, 0} ≡ ⟨1, |X_I^t|, 1⟩`, `T^t_{J, 0, I} ≡ ⟨|X_I^t|, 1, 1⟩`, `V_τ(T^t_{I, J, 0}) = |X_I^t|^τ`, and `|X_I^t| = ∑_{b ≤ min(I, J), b ≡ J (mod 2)} C(t, b) · C(t - b, (J - b)/2) · q^b` for all `I + J = 2t`.

## Source & Attribution

- **Title**: *A Refined Laser Method and Faster Matrix Multiplication*
- **Author(s)**: Josh Alman, Virginia Vassilevska Williams
- **Copyright**: Copyright © 2020 Josh Alman, Virginia Vassilevska Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2010.05846 (`arXiv:2010.05846`); DOI: https://doi.org/10.46298/theoretics.24.21; TheoretiCS, Volume 3 (September 4, 2024) theoretics:11261
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
