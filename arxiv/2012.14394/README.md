# Cache-aided General Linear Function Retrieval (`arXiv:2012.14394v1`)

Lean 4 formalization of the system model, linear-algebraic elimination lemmas, modular user-grouping protocols, comparative bounds, worked example, and main achievability theorem from Kai Wan, Hua Sun, Mingyue Ji, Daniela Tuninetti, and Giuseppe Caire, *Cache-aided General Linear Function Retrieval* (`arXiv:2012.14394v1`).

## Formalization Notes

Source paper: Kai Wan, Hua Sun, Mingyue Ji, Daniela Tuninetti, Giuseppe Caire, *Cache-aided General Linear Function Retrieval*, `arXiv:2012.14394v1` (2020), DOI `10.3390/e23010025`.

None.

The formalized statements and proofs in `Papers/arxiv_2012_14394/` agree with the mathematical claims of the compiled preprint under the standard conventions noted in `Papers/arxiv_2012_14394/README.md` (specifically: in Remark 6, the lower bound `groupedScalarAttemptLoad ≥ normalizedBaselineLoad` holds for `0 ≤ t ≤ g - 2`, matching `t ∈ [g - 2]` when `g ≥ 3`; in Appendix A/Theorem 1, non-integer block lengths `(α/g)F`, `((1-α)/(g+1))F`, `λF` are handled in full generality via rational approximation under asymptotic normalized achievability, while rational parameters admit exact finite-length achievability).

## Source & Attribution

- **Title**: *Cache-aided General Linear Function Retrieval*
- **Author(s)**: Kai Wan, Hua Sun, Mingyue Ji, Daniela Tuninetti, Giuseppe Caire
- **Copyright**: Copyright © 2020 Kai Wan, Hua Sun, Mingyue Ji, Daniela Tuninetti, Giuseppe Caire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.14394 (`arXiv:2012.14394v1`); DOI: https://doi.org/10.3390/e23010025; arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

In the $(K, F, L, q)$ shared-link cache-aided general linear function retrieval problem, a server holds a library vector $\mathbf{w} \in \mathbb{F}_q^F$ and serves $K$ users over an error-free shared link. Each user $k \in \{1,\dots,K\}$ caches $M = \mu F$ symbols during the placement phase without knowing future demands, and requests $L = \lambda F$ general linear combinations $\mathbf{y}_k = \mathbf{D}_k \mathbf{w} \in \mathbb{F}_q^L$ during the delivery phase.

By combining modular user grouping across residue classes modulo $g$ and $g + 1$ (controlled by the division lemma) with invertible row transformations isolating linear combinations of the $(g+1)$-grouped subfiles, the proposed uncoded-placement schemes achieve normalized downlink loads strictly improving upon the uncoded baseline $\rho_{\mathrm{baseline}} = \min\{K\lambda, 1 - \mu\}$ across both memory regimes:
1. $\mu = \alpha \frac{g-1}{g} + (1 - \alpha)\frac{g}{g+1}$ for $g \in \{1,\dots,K-1\}$ and $\alpha \in [0, 1]$;
2. $\mu = \alpha \frac{K-1}{K} + (1 - \alpha)$ for $\alpha \in [0, 1]$.

## Module Structure

- [`Papers/arxiv_2012_14394.lean`](Papers/arxiv_2012_14394/): Root module importing and re-exporting the entire formalization under `Papers.arxiv_2012_14394`.
- [`Defs.lean`](Papers/arxiv_2012_14394/Defs.lean): System model (`LinearRetrievalCode`), uncoded placement (`IsUncoded`), worst-case decodability (`DecodesAll`), equivalence with zero conditional Shannon entropy $H(\mathbf{D}_k \mathbf{w} \mid \mathbf{D}, Z_k, X) = 0$ (`DecodesAll.uniform_condEntropy_eq_zero`), finite-length and normalized achievability predicates (`IsAchievable`, `IsUncodedAchievable`, `IsNormalizedAchievable`, `IsAsymptoticNormalizedAchievable`), positive-representative modulo (`modPos`), ceiling division (`ceilDiv`), and load definitions (`baselineLoad`, `normalizedBaselineLoad`, `rho1`, `rho2`, `rhoAchCase1`, `rhoAchCase2`).
- [`LinearElimination.lean`](Papers/arxiv_2012_14394/LinearElimination.lean): Matrix rank/dimension factorizations (`exists_matrix_factor_min`, `exists_matrix_factor_of_rank_le`), invertible row elimination zeroing the bottom $L - n_1$ rows of an $L \times n_1$ left block (`exists_invertible_elim_left_block`), minrank linear achievability (`minrank_scheme_achievable`, Remark 2), and uncoded baseline achievability (`baseline_achievable`, `normalized_baseline_achievable_rat`, `normalized_baseline_achievable`, Remark 3).
- [`GroupingAndDivision.lean`](Papers/arxiv_2012_14394/GroupingAndDivision.lean): Lemma 1 (`division_lemma`, Appendix B) and modular group bounds (`groupSize_le_ceilDiv`), achievability combinators (`isUncodedAchievable_mono_mem`, `isUncodedAchievable_add`), corner-point protocols (`corner_point_achievable`, `corner_point_rem_achievable`), and finite-length constructions for both memory regimes (`case1_ge_achievable`, `case1_rho1_achievable`, `case1_rho2_achievable`, `case2_achievable`, Appendix A).
- [`ComparisonsAndExample.lean`](Papers/arxiv_2012_14394/ComparisonsAndExample.lean): Scalar linear function retrieval embedding via Kronecker product demand matrices and YMA load (`scalarDemandMatrix`, `ymaScalarLoad`, Remark 1), comparison against the uncoded baseline (`rhoAchCase1_le_baseline`, `rhoAchCase2_le_baseline`, Remark 5), grouped scalar scheme lower bound (`groupedScalarAttemptLoad_ge_baseline`, Remark 6), and explicit finite-length `(6, 72, 6, 47, 15)` protocols achieving both $\rho_1 = 5/24$ and $\rho_2 = 5/24$ in Example 1 (`example1CodeRho1`, `example1CodeRho2`).
- [`MainTheorem.lean`](Papers/arxiv_2012_14394/MainTheorem.lean): Exact rational Theorem 1 (`main_achievable_case1_rat`, `main_achievable_case2_rat`, `main_achievable_scheme_rat`), asymptotic real Theorem 1 (`main_achievable_case1`, `main_achievable_case2`, `main_achievable_scheme`), and joint non-vacuity verification over `ZMod 2` (`joint_nonvacuity_example1_zmod2`).
- `## Formalization Notes`: Formalization notes on compiled source conventions.

## Source Correspondence

| Source Item | Location (`arxiv_revised_manuscript_entropy_cachefunction_v5.tex`) | Lean Declaration(s) |
|:--- |:--- |:--- |
| System model & achievability | Section II (`sec:system`, eqs. `(1)`–`(14)`) | `LinearRetrievalCode`, `IsUncoded`, `DecodesAll`, `DecodesAll.uniform_condEntropy_eq_zero`, `IsAchievable`, `IsNormalizedAchievable`, `IsAsymptoticNormalizedAchievable` |
| Remark 1 (Scalar function retrieval) | Section II (`rem:cover scalar function retrieval`, eqs. `(15)`–`(16)`) | `scalarDemandMatrix`, `scalarDemandMatrix_eq_kronecker`, `LinearRetrievalCode.DecodesAll.decodes_scalarDemands`, `ymaScalarLoad` |
| Remark 2 (Minrank solution) | Section II (`rem:minrank`, eq. `(16)`) | `minrankStackedMatrix`, `minrank_scheme_achievable`, `minrank_scheme_achievable_exists` |
| Remark 3 (Baseline scheme) | Section II (`rem:baseline`, eq. `(17)`) | `baselineLoad`, `normalizedBaselineLoad`, `baseline_achievable`, `normalized_baseline_achievable_rat`, `normalized_baseline_achievable` |
| Theorem 1 (Main achievable scheme) | Section III (`thm:main achievable scheme`, eqs. `(18)`–`(21)`) | `rho1`, `rho2`, `rhoAchCase1`, `rhoAchCase2`, `main_achievable_scheme_rat`, `main_achievable_scheme` |
| Corner-point schemes | Section III (eqs. `(27)`, `(30)`) | `corner_point_achievable`, `corner_point_rem_achievable` |
| Remark 5 (Baseline comparison) | Section III (`rem:better than baseline`, eqs. `(33)`–`(34)`) | `rhoAchCase1_le_baseline`, `rhoAchCase2_le_baseline` |
| Remark 6 (Grouped scalar comparison) | Section III (`rem:cover scalar function retrieval`, eqs. `(35)`–`(38)`) | `groupedScalarAttemptLoad`, `groupedScalarAttemptLoad_ge_baseline` |
| Example 1 (`K = 6, μ = 47/72, λ = 1/12`) | Section III (`ex:example alpha>0`, eqs. `(39)`–`(56)`) | `example1_mu_eq`, `example1_rhoAchCase1_lt_baseline`, `example1CodeRho1`, `example1CodeRho2`, `joint_nonvacuity_example1_zmod2` |
| Finite-length regime constructions | Appendix A (`app:achieve`, lines 1109–1461) | `case1_ge_achievable`, `case1_rho1_achievable`, `case1_rho2_achievable`, `case2_achievable` |
| Lemma 1 (Division lemma) | Appendix B (`lemma:division lemma`, lines 1405–1495) | `division_lemma`, `block_modPos_ne`, `div_eq_imp_mod_ne`, `groupSize_le_ceilDiv` |

## Scope

- All formalized statements and proofs compile cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms.
- For Theorem 1 (`thm:main achievable scheme`), rational parameter pairs `(μ, λ)` are proved achievable at exact finite library lengths (`main_achievable_scheme_rat`), while arbitrary real parameter pairs `(μ, λ)` are proved asymptotically normalized-achievable within any $\varepsilon > 0$ (`main_achievable_scheme`).
- In Remark 6, the lower bound `groupedScalarAttemptLoad ≥ normalizedBaselineLoad` is proved for all $0 \le t \le g - 2$, matching $t \in \{1,\dots,g-2\}$ whenever $g \ge 3$.
- Section IV (`sec:numerical`) presents empirical numerical simulation curves (`fig:num`, `fig:num2`) and Remark 4 (`rem:up`) provides qualitative motivation for neglecting uplink demand-upload cost; neither contains formal theorem statements.
