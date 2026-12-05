# Analytical Factors for Describing the Control Ability of Linear Discrete-time Systems (`arXiv:2004.07982v1`)

Lean 4 formalization of Mingwang Zhao, *"Analytical Factors for Describing the Control Ability of Linear Discrete-time Systems"* (`arXiv:2004.07982v1`, compiled source `paper04.tex`).

All definitions, intermediate lemmas, main theorems, analytical control-ability factor estimates, and formalization notes counterexamples live inside `namespace Papers.arxiv_2004_07982` and are verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems and zero open-conjecture axioms. Minor compiled-source formula discrepancies (normalizations `2^n`, left/right diagonalizer coupling, absolute-value bars, the Theorem 1 `R^d` vs. `R^c` typo, the Toeplitz intertwiner entry typo, all-negative cancellation in Eq. (42), and the Section 4 Jordan factor-product identity) are amended in the main theorems and substantiated by explicit genuine-carrier counterexamples in [`Errata.lean`](Papers/arxiv_2004_07982/Errata.lean) and [Formalization Notes](#formalization-notes). Section 5 is concluding prose with no new mathematical claims, and the concrete numerical systems illustrating Figures 1–3 (`fig:as01`–`fig:as03`) are verified in the module witness theorems.

## Formalization Notes

All entries below document concrete formula or notation discrepancies found in the compiled source `paper04.tex` of Mingwang Zhao, *"Analytical Factors for Describing the Control Ability of Linear Discrete-time Systems"* (`arXiv:2004.07982v1`). Every item is paired with a public, `sorry`-free counterexample theorem verified under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2004_07982/Errata.lean) alongside the amended theorems in the main development.

1. **Missing `2^n` normalization and uncoupled diagonalizer scaling in Eq. (10) (`eq:as17`, `paper04.tex:251-256`) and Section 2.5 (`paper04.tex:338`)**
   - *Source text*: Section 2.1 (`paper04.tex:215-223`) defines the reachability region $R^d_N$ under the symmetric unit-input constraint $\|u_k\| \le 1$ (coefficients in $[-1, 1]$, formalized as `symmZonotopeInf`), whereas Eq. (10) evaluates the $[0, 1]$-zonotope volume (`zonotopeInf`) without the factor $2^n$ (Section 2.5, `paper04.tex:338`, similarly identifies $\prod_{i=1}^n F_{2,i}$ with the volume of the hypercube of side lengths $2 F_{2,i}$). In addition, Eq. (10) states $\det(P)$ for a right-eigenvector diagonalizer $P^{-1} A P = \mathrm{diag}(\lambda_i)$ alongside independently normalized unit left eigenvectors $q_i$ ($\|q_i\| = 1$), so rescaling the columns of $P$ scales $|\det(P)|$ while leaving $q_i b$ invariant. (The same coupling requirement $P_J = Q^{-1}$ applies to Eq. (37) `paper04.tex:589-592` and Eq. (40) , `paper04.tex:614-620`, where `paper04.tex:590` also writes $(q_n b_n)^n$ in place of $(q_n b)^n$.)
   - *Counterexamples*: `Papers.arxiv_2004_07982.erratum_eq10_normalization_missing_two_pow`, `Papers.arxiv_2004_07982.erratum_eq10_arbitrary_diagonalizer_scaling`, `Papers.arxiv_2004_07982.erratum_eq10_arbitrary_diagonalizer_scaling_fin_two` (1D and non-degenerate 2D witnesses showing literal Eq. (10) gives `1` or `3` against `[0, 1]` volume `1` and `[-1, 1]` volume `2` or `4`).
   - *Repair*: `volume_zonotopeInf_distinct` (`[0, 1]`), `volume_symmZonotopeInf_distinct` (`[-1, 1]` with `2^n`), and left-eigenvector forms `volume_zonotopeInf_distinct_leftEig` / `volume_symmZonotopeInf_distinct_leftEig` coupling `P = Q⁻¹`.

2. **Missing absolute-value bars and `2^n` scaling in Theorem 4 (`c3bt01`, Eq. (21) `eq:e3d019`, `paper04.tex:445`) and Theorem 5 (`c3bt02`, Eq. (39) `eq:e3d0192`, `paper04.tex:610`)**
   - *Source text*: Eq. (21) writes $b_n^n$ without absolute-value bars (yielding negative values when $n$ is odd and $b_n < 0$, despite taking $|\cdot|$ during the proof at `paper04.tex:568`), and both Eq. (21) and Eq. (39) omit the $2^n$ scaling for the symmetric $[-1, 1]$-zonotope. (Line `461` also cites `\textbf{Theorem \ref{c3bt01}}` where Theorem 3  is meant.)
   - *Counterexample*: `Papers.arxiv_2004_07982.erratum_eq21_missing_abs` (`n = 1`, `λ = 0`, `b = ![-1]` gives literal RHS `-1 < 0`, while the `[0, 1]` and `[-1, 1]` volumes are `1` and `2`).
   - *Repair*: `volume_zonotopeInf_upperJordanBlock`, `volume_symmZonotopeInf_upperJordanBlock`, `volume_zonotopeInf_jordanNormalMatrix`, and `volume_symmZonotopeInf_jordanNormalMatrix`.

3. **Reachability vs. null-controllability region typo in Theorem 1 (`la:ab02`, `paper04.tex:236`)**
   - *Source text*: Theorem 1 assumes $R^c_{i,1} \subseteq R^c_{i,2}$ for $i \le N$ (`paper04.tex:233-235`, Eq. (9), written $R^c_{i,1}(i)$) and considers stabilizing $x_0$ to the origin, writing $x_0 \in R^d_{N,1} \cap R^c_{N,2}$ (`paper04.tex:236`) rather than $x_0 \in R^c_{N,1}$. States in $R^d_{N,1} \cap R^c_{N,2}$ need not belong to $R^c_{k,1}$ for any $k \ge 0$ when $\Sigma_1$ is unstable.
   - *Counterexample*: `Papers.arxiv_2004_07982.erratum_theorem1_reach_vs_null_typo` (`A₁ = !![2]`, `B₁ = !![1]`, `A₂ = !![1]`, `B₂ = !![2]`, `x₀ = ![1]`).
   - *Repair*: `theorem1_nullControlTime_le` takes `x₀ ∈ nullControlRegion A₁ B₁ N` (and `theorem1_reachTime_le` gives the parallel reachability-region version).

4. **Superdiagonal index typo in the Toeplitz annihilator matrix (Eq. (17), `paper04.tex:391-399`, Theorem 3 )**
   - *Source text*: The matrix `P` displayed in Eq. (17) at `paper04.tex:391-399` puts `-b_1 / b_{1n}` in the top-right entry and repeats `-b_{n-1} / b_n` along the entire first superdiagonal (and `-b_{n-2} / b_n` on the second superdiagonal) rather than the backward-recursive Toeplitz coefficients solving $(P b)_j = 0$ for $j < n$. For general $n \ge 3$, literal `P` does not annihilate earlier entries of `b`. (Line `379` also writes `b_{n-i}` instead of `b_{n-i+1}`, and lines `411-420` introduce an extra transform `Q` under `λ ≠ 0` that is unnecessary because $\det P = 1$ already establishes Theorem 3 for all $\lambda \in \mathbb{R}$, including $\lambda = 0$.)
   - *Counterexample*: `Papers.arxiv_2004_07982.erratum_eq17_annihilator_matrix` (`n = 3`, `b = ![0, 1, 1]` yields `(P *ᵥ b) 0 = -1 ≠ 0`, while `toeplitzAnnihilator 3 b *ᵥ b = ![0, 0, 1]`).
   - *Repair*: `toeplitzCoeff`, `toeplitzAnnihilator`, and `volume_zonotopeInf_jordan_eq_blockLastOnly` proving Theorem 3 for arbitrary real eigenvalues.

5. **All-negative same-sign cancellation in Section 4 Eq. (42) (`eq:64`, `paper04.tex:636-647`)**
   - *Source text*: Eq. (42) defines $F_{2,i,j} = |q_{i,j} b + F_{i,j+1}| / (1 - \lambda_i)$ for $j < m_i$ (writing $F_{i,j+1}$ for $F_{2,i,j+1}$) under the standing note `"where all q_{i,j} b are assumed as with the same sign"` (`paper04.tex:647`). Because $F_{2,i,j+1} \ge 0$, when all $q_{i,j} b$ share a negative sign, $q_{i,j} b$ and $F_{2,i,j+1}$ have opposite signs and can cancel instead of adding.
   - *Counterexample*: `Papers.arxiv_2004_07982.erratum_eq42_same_negative_sign` (`2 × 2` Jordan block at `λ = 0`, `b = ![-1, -1]` gives `circumscribedSideJordanPaper = 0`, whereas `![-2, -1]` lies in `symmZonotopeInf` and `reachRegion` with coordinate magnitude `2`).
   - *Repair*: `circumscribedSideJordan` replaces $q_{i,j} b$ by $|q_{i,j} b|$ in the recurrence (`circumscribedSideJordan_step`), matching exact extremal width whenever all entries share either sign (`circumscribedSideJordan_mem_symmZonotopeInf_of_sameSign`).

6. **Factor-product volume identity in Section 4 (`paper04.tex:683`)**
   - *Source text*: Line `683` states that the Jordan-block zonotope volume equals the product of the shape factor $F_1$ (`shapeFactorJordan`, Eq. (41) ) and $\prod F_{2,i,j}$ (`circumscribedSideJordan`, Eq. (42) ). Whenever any Jordan block has size $m_i \ge 2$, $F_1$ incorporates $(1 - \lambda_i^2)^{-m_i(m_i-1)/2}$ while $F_{2,i,j}$ for $j < m_i$ depends on non-last coordinates $b_{i,j}$ to which the volume is invariant (`Theorem 3`), so the factor product differs from both the `[0, 1]` and `[-1, 1]` volumes.
   - *Counterexample*: `Papers.arxiv_2004_07982.erratum_sec4_factor_product_ne_volume` (`2 × 2` block at `λ = 1 / 2`, `b = ![0, 1]` gives `F₁ * ∏ F₂ = 32 / 3`, while the `[0, 1]` and `[-1, 1]` volumes are `16 / 3` and `64 / 3`).
   - *Repair*: `volume_zonotopeInf_jordanNormalMatrix_eq_factors` expresses the exact volume via `shapeFactorJordan` and `modalControllabilityJordan` $\prod_{i=1}^q |b_{i,m_i}|^{m_i} / (1 - \lambda_i)^{m_i}$.

## Source & Attribution

- **Title**: *Analytical Factors for Describing the Control Ability of Linear Discrete-time Systems*
- **Author(s)**: Mingwang Zhao
- **Copyright**: Copyright © 2020 Mingwang Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2004.07982 (`arXiv:2004.07982v1`); arXiv eess.SY / cs.SY / math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`../arxiv-2004.07982.lean`](Papers/arxiv_2004_07982/) | Public umbrella re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2004_07982/Defs.lean) | §2.1 control/reachability regions (`nullControlRegion`, `reachRegion`), `[-1, 1]` symmetric zonotopes (`symmUnitZonotope`), `2^n` scaling, §2.1 transformation (`paper04.tex:224`), §2.3 & §4 factors |
| [`VolumeBridge.lean`](Papers/arxiv_2004_07982/VolumeBridge.lean) | Finite/infinite matrix-pair zonotopes (`zonotopeFin`, `symmZonotopeFin`, `zonotopeInf`, `symmZonotopeInf`), intertwiner covariance, `volume_closure_eq_of_convex`, monotone-limit and minor-determinant `tsum` bridges |
| [`ControlAbilityAndDistinct.lean`](Papers/arxiv_2004_07982/ControlAbilityAndDistinct.lean) | Theorem 1 (`theorem1_nullControlTime_le`, `theorem1_reachTime_le`), Littlewood–Zhao generalized Vandermonde series identity (`tsum_genVandermonde_det`), Theorem 2 (`volume_zonotopeInf_distinct`, `_leftEig`, `volume_symmZonotopeInf_distinct`), §2.3–2.5 bounds and Fig. 1–2 witness |
| [`JordanInvariance.lean`](Papers/arxiv_2004_07982/JordanInvariance.lean) | Theorem 3 (`volume_zonotopeInf_jordan_eq_blockLastOnly` and finite/symmetric/single-block variants) via unitriangular Toeplitz intertwiners (`toeplitzAnnihilator`, `blockToeplitzAnnihilator`) for all real eigenvalues |
| [`JordanPerturbation.lean`](Papers/arxiv_2004_07982/JordanPerturbation.lean) | Confluence perturbation (`perturbedBlock`, `perturbedDiagP`, `perturbedBeta`), Tannery dominated convergence, Theorem 4 (`volume_zonotopeInf_upperJordanBlock`, similarity & left-eigenvector variants, `theorem4_witness_fin_two`) |
| [`JordanVolume.lean`](Papers/arxiv_2004_07982/JordanVolume.lean) | Theorem 5 (`volume_zonotopeInf_jordanNormalMatrix`, `_eq_factors`, `_general`, `_leftEig`, symmetric variants, repeated-block vanishing), §4 `shapeFactorJordan` and `circumscribedSideJordan` bounds, Fig. 3 & multi-block `jordanVolume_witness` |
| [`Errata.lean`](Papers/arxiv_2004_07982/Errata.lean) | Genuine-carrier counterexamples for all verified compiled-source discrepancies |
| [Formalization Notes](#formalization-notes) | Detailed source discrepancy log referencing `paper04.tex` lines and Lean witnesses |

## Theorem & Equation Coverage

| Source (`paper04.tex`) | Formalization | Notes |
|:--- |:--- |:--- |
| §2.1, Eqs. (1)–(8) (`paper04.tex:190-224`) | `nullControlRegion`, `reachRegion`, `minNullControlTime`, `reachRegion_eq_symmUnitZonotope`, `nullControlRegion_eq_inv_image_reachRegion` | Built on `Matrix.controlTrajectory`, `Convex.zonotope`, and `ConvexBody.symmZonotope` |
| §2.2, Theorem 1 (`la:ab02`, Eq. (9) `eq:abc01`, `paper04.tex:230-246`) | `theorem1_nullControlTime_le`, `theorem1_reachTime_le`, `theorem1_nonvacuity_witness` | Generalized to omit redundant global controllability; `R^d` vs. `R^c` typo logged in `## Formalization Notes` |
| §2.2, Theorem 2 (`t30`, Eq. (10) `eq:as17`, `paper04.tex:251-256`) | `tsum_genVandermonde_det`, `volume_zonotopeInf_distinct`, `volume_zonotopeInf_distinct_leftEig`, `volume_symmZonotopeInf_distinct` | Extended to all `lam i ∈ [0, 1)`; clarifies `2^n` and `Q = P⁻¹` normalization (`## Formalization Notes`) |
| §2.3–2.5, Eqs. (11)–(13), Figs. 1–2 (`paper04.tex:261-340`) | `shapeFactorDistinct_*`, `circumscribedSideDistinct_*`, `abs_coord_le_circumscribedSideDistinct`, `circumscribedSideDistinct_mem_symmZonotopeInf`, `volume_symmZonotopeInf_diagonal_le_box`, `theorem2_witness_fin_two` | Exact `2 F_{2,i}` box width attainment and hypercube upper bound |
| §3.1, Theorem 3 (`th3201`, `paper04.tex:351-435`) | `volume_{zonotopeFin,symmZonotopeFin,zonotopeInf,symmZonotopeInf}_jordan_eq_{blockLastOnly,of_last_eq}`, single-block forms, `jordanInvariance_witness` | Direct proof for all `μ : Fin q → ℝ` (including `0`) fixing the superdiagonal Toeplitz typo in Eq. (17) |
| §3.2, Theorem 4 (`c3bt01`, Eq. (21) `eq:e3d019`, `paper04.tex:443-592`) | `tendsto_toReal_volume_zonotopeInf_perturbedJordanMatrix`, `volume_{zonotopeInf,symmZonotopeInf}_{upperJordanBlock,similar_upperJordanBlock,_leftEig}`, `theorem4_witness_fin_two` | Uniform Tannery convergence as `Δ → 0⁺`, absolute values `\|b_n\|^n`, and `2^n` symmetric scaling |
| §3.3, Theorem 5 (`c3bt02`, Eqs. (39)–(40) `eq:e3d0192`, `eq:e3d01921`, `paper04.tex:594-623`) | `volume_{zonotopeInf,symmZonotopeInf}_jordanNormalMatrix`, `volume_zonotopeInf_jordanNormalMatrix_eq_factors`, `volume_zonotopeInf_jordan_{general,leftEig}`, `volume_zonotopeInf_jordanNormalMatrix_eq_zero_of_not_injOn` | Handles both distinct and repeated block eigenvalues simultaneously |
| §4, Eqs. (41)–(43), Fig. 3 (`paper04.tex:627-687`) | `shapeFactorJordan_*`, `circumscribedSideJordan_*`, `abs_coord_le_circumscribedSideJordan`, `circumscribedSideJordan_mem_symmZonotopeInf_of_sameSign`, `volume_symmZonotopeInf_upperJordanBlock_le_box`, `jordanVolume_witness` | Corrects all-negative cancellation in Eq. (42) and refutes factor-product volume equality for blocks of size `≥ 2` |

## Shared Carriers & Dependencies

This formalization reuses shared carriers and upstream results from `Mathlib`, `TauCeti`, and `PaperLib`:

- Discrete-time control trajectories & controllability: `PaperLib.Optimization.Control.Controllability.Basic` (`Matrix.controlTrajectory`, `Matrix.IsControllable`)
- Convex zonotopes, symmetric zonotopes & Lebesgue volumes: `PaperLib.Geometry.Convex.Zonotope`, `PaperLib.Geometry.Convex.ZonotopeVolume`, `PaperLib.Geometry.Convex.Zonoid.Basic` (`Convex.zonotope`, `Convex.volume_zonotope`, `ConvexBody.symmZonotope`)
- Generalized Vandermonde & Jordan normal form matrices: `PaperLib.LinearAlgebra.Determinant.GeneralizedVandermonde`, `PaperLib.LinearAlgebra.Determinant.PositiveGeneralizedVandermonde`, `PaperLib.LinearAlgebra.JordanNormalForm.Basic`, `PaperLib.LinearAlgebra.ShiftMatrix.Basic`
- Basis Haar measure normalization: `TauCeti.MeasureTheory.Measure.Haar.OfBasis` (`Module.Basis.addHaar_basisFun`)

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2004_07982'
lake exe axioms --module 'Papers.arxiv_2004_07982'
```
