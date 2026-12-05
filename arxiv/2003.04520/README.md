# `arXiv:2003.04520v2` — Extensions of Some Matrix Inequalities Related to Trace and Partial Traces

Formalization in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, `0` `sorry`) of:

> **Yongtao Li**, *Extensions of some matrix inequalities related to trace and partial traces*,
> *Linear Algebra and its Applications* **639** (2022), 205–224 (`arXiv:2003.04520v2`, April 2022 post-publication revision `arXiv:2003.04520v2`, updating the March 2020 manuscript `arXiv:2003.04520v1`).

## Formalization Notes

Source file: `main.tex` (Yongtao Li, *Extensions of some matrix inequalities related to trace and partial traces*, *Linear Algebra and its Applications* **639** (2022), 205–224, `arXiv:2003.04520v2` / April 2022 revision `arXiv:2003.04520v2`).

---

### Note 1: Dimension Threshold ($n \ge 2$) in the Second Inequality of Lemma 

1. **Source location and verbatim quote (`main.tex`, Section 2, Lemma , lines 322–327)**:
   > `\begin{lemma}` `{\cite[p. 510]{HJ13}}` 
   > Let $X$ be an $n$-square complex matrix. Then
   > `\lambda_i(\Re X) \le \sigma_i(X), \quad i = 1, 2, \ldots, n.`
   > Moreover, if $\Re X$ is positive definite, then
   > `\det \Re X + |\det \Im X| \le |\det X|.`
   > `\end{lemma}`

2. **Mathematical explanation of the statement discrepancy**:
   - The first inequality $\lambda_i(\Re X) \le \sigma_i(X)$ and the single-term Ostrowski–Taussky determinant inequality $\det(\Re X) \le |\det X|$ (when $\Re X > 0$) hold for every $n \ge 1$ (and trivially for $n = 0$).
   - However, the strengthened two-term inequality $\det(\Re X) + |\det(\Im X)| \le |\det X|$ requires **$n \ge 2$** (cf. Horn and Johnson, *Matrix Analysis*, 2nd ed., 2013, p. 510, where this bound is formulated for $n \ge 2$ after reducing $\Re X + i \Im X$ to $I_n + i B$). For $n = 1$, taking $X = [1 + i] \in \mathbb{M}_1(\mathbb{C})$ gives $\Re X = [1] > 0$ and $\Im X = [1]$, so
     $$\det(\Re X) + |\det(\Im X)| = 1 + 1 = 2 > \sqrt{2} = |1 + i| = |\det X|.$$
     (At degenerate order $n = 0$, empty determinants evaluate to $1$, yielding $1 + 1 = 2 > 1$.)
   - **Downstream effect in proof exposition**: In the proofs of Theorem  (lines 575–579), Theorem  (lines 677, 680), and Theorem  (lines 1089–1104), the paper cites Lemma  to compare $\det(\Re Y)$ against $|\det Y|$. At $k = 1$ (or $m = 1$), the intermediate inequality $\det(\Re Y) \le |\det Y| - |\det(\Im Y)|$ written in line 578 fails (e.g., for $H = (1 + i) I_n \in \mathbb{M}_n(\mathbb{M}_1)$, $\mathrm{tr}_1 H = [n(1+i)] \in \mathbb{M}_1(\mathbb{C})$ gives $n > n(\sqrt{2} - 1)$), whereas the single-term Ostrowski–Taussky bound $\det(\Re Y) \le |\det Y|$ holds for all sizes $k \ge 1$ and suffices for the statements of Theorems , , and  themselves.

3. **Compiling Lean counterexample (`Papers/arxiv_2003_04520/SectorMatrices.lean`)**:
   - `Papers.arxiv_2003_04520.not_det_hermitianPart_add_norm_det_skewHermitianPart_le_fin_one`: for `X : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1 + Complex.I`, proves `X.hermitianPart.PosDef` and `‖X.det‖ < X.hermitianPart.det.re + ‖X.skewHermitianPart.det‖`.

4. **Sharp amended statements (`Papers/arxiv_2003_04520/SectorMatrices.lean`)**:
   - `Papers.arxiv_2003_04520.det_hermitianPart_le_norm_det`: for every finite index type `n` and `X : Matrix n n ℂ` with `X.hermitianPart.PosDef`, proves `X.hermitianPart.det.re ≤ ‖X.det‖`.
   - `Papers.arxiv_2003_04520.det_hermitianPart_add_norm_det_skewHermitianPart_le_norm_det`: under the sharp order condition `2 ≤ Fintype.card n` and `X.hermitianPart.PosDef`, proves `X.hermitianPart.det.re + ‖X.skewHermitianPart.det‖ ≤ ‖X.det‖`.

## Source & Attribution

- **Title**: *Extensions of some matrix inequalities related to trace and partial traces*
- **Author(s)**: Yongtao Li
- **Copyright**: Copyright © 2022 Yongtao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.04520 (`arXiv:2003.04520v2` / `arXiv:2003.04520v2`); DOI: https://doi.org/10.1016/j.laa.2022.01.006; *Linear Algebra and its Applications* **639** (2022), 205–224
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, remark, and numbered display inequality across Sections 1–5 of `main.tex` (up to `\end{document}`, excluding only the uncompiled `\iffalse ... \fi` block at lines 1250–1267) is proved in Lean 4 under standard Lean axioms inside `namespace Papers.arxiv_2003_04520`, stated on canonical `Matrix`, `Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.partialTraceLeft`/`Matrix.partialTraceRight`, `Matrix.kronecker`, `Matrix.kroneckerPower`, `Matrix.numericalRange`, `Matrix.hermitianPart`/`Matrix.skewHermitianPart`, `Matrix.schattenNorm`, `Matrix.compoundMatrix`, `CFC.abs`, and `Multiset.esymm`/`Multiset.hsymm` carriers.

The statement discrepancy in the second inequality of Lemma  at order $n = 1$ is documented with a compiling counterexample and sharp $n \ge 2$ and Ostrowski–Taussky amended statements in `## Formalization Notes`.

## Module Architecture (`10` Leaf Modules + Re-Export Umbrella)

- Umbrella: `Papers/arxiv_2003_04520.lean`
1. `PartialTraceTranspose.lean` (`Section 1`): block extraction `blockMatrix`, coordinate swap `blockSwap` and unitary equivalence, Hilbert–Schmidt adjoint characterizations, `partialTranspose`, positive partial transpose (`IsPPT`), the bipartite counterexample with exact characteristic polynomials, the modified $A_{1,1} = I_2$ counterexample, and concrete non-diagonal `Fin 2 × Fin 2` PPT witnesses.
2. `SectorMatrices.lean` (`Section 2`): complex sector `sectorSet`, `IsSectorMatrix`, Hermitian-part positivity, Lin's determinant bound, Hermitian-part vs. singular-value and Ostrowski–Taussky/Taussky determinant inequalities ( + $n = 1$ counterexample), Fischer's block inequality, partial-trace sector closure, and a non-Hermitian `Fin 2 × Fin 2` witness at $\alpha = \pi/4$.
3. `FiedlerMarkham.lean` (`Section 3a`): complex Minkowski and Fan–Ky determinant inequalities, strengthened Fiedler–Markham and Lin bounds, generalized Pauli matrices `pauliShift`/`pauliClock` and quantum averaging, and sector-matrix partial-trace bounds.
4. `PartialDeterminants.lean` (`Section 3b`): partial determinants `partialDetLeft`/`partialDetRight` ($\mathrm{det}_1, \mathrm{det}_2$), Choi's inequalities, entrywise modulus `entryAbs` and sector-matrix extensions, and Section 3 concrete witnesses.
5. `AudenaertSchatten.lean` (`Section 4`, ): Audenaert's Schatten-$q$ norm inequality (`1 ≤ q`) for bipartite positive semidefinite matrices, $0 < q < 1$ sharpness on `pptCounterexample`, and strict witnesses.
6. `PartialTransposeMaps.lean` (`Section 4a`): $m$-positive, completely positive, $m$-copositive, completely copositive, and completely PPT maps (including `traceMat`, `detMat`, and $2$-copositivity of `tr(X)I ± X`), Choi's partial-transpose inequalities, Choi–Li maps $\Phi_1^\pm, \Phi_2^\pm$ and commutation Proposition, Ando's inequality, Li–Liu–Huang, and  incomparability.
7. `LinDeterminantInequalities.lean` (`Section 4b`): rank-one determinant update, PSD adjugate monotonicity, determinant supermodularity, Lin's four-matrix lemma, Lin's partial-trace determinant inequality, Proposition , and strict non-diagonal witnesses.
8. `SectorAndoDeterminants.lean` (`Section 4c`): quantitative Ando-type partial-trace determinant inequalities, modulus `CFC.abs` trace/determinant bridges, Yang–Lu–Chen's inequality (lines 1051–1054), and sector-matrix extensions.
9. `BlockTraceInequalities.lean` (`Section 5a`): Kittaneh–Lin $2 \times 2$ block trace inequalities, Kronecker-power trace inequalities, and elementary symmetric eigenvalue functions `eigenEsymm` with compound-matrix block inequalities.
10. `SymmetricPowerTraces.lean` (`Section 5b`): complete homogeneous symmetric eigenvalue functions `eigenCompleteSymm`, orthonormal symmetric-orbit tensor power matrices `symmPowerMatrix`, trace identification via Schur triangularization, and complete-symmetric block trace inequalities.

## Source Correspondence Table (`main.tex`)

All declarations listed below are in `namespace Papers.arxiv_2003_04520`:

| Source item (`main.tex`) | Lines | Lean declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| ,  (Partial traces) | `162–182` | `trace_conjTranspose_one_kronecker_mul`, `trace_conjTranspose_kronecker_one_mul`, `partialTraceLeft_eq_sum_blockMatrix`, `partialTraceRight_apply_eq_trace_blockMatrix` | `PartialTraceTranspose.lean` |
| Partial transpose, PPT, , alt example | `191–245` | `partialTranspose`, `IsPPT`, `pptCounterexample`, `not_isPPT_pptCounterexample`, `pptCounterexample_charpoly`, `pptCounterexample_partialTranspose_charpoly`, `pptCounterexampleAlt`, `not_isPPT_pptCounterexampleAlt`, `isPPT_pptWitness` | `PartialTraceTranspose.lean` |
| Sector $S_\alpha$, sector matrices | `286–306` | `sectorSet`, `mem_sectorSet_iff_exists_polar`, `IsSectorMatrix`, `IsSectorMatrix.posDef_hermitianPart` | `SectorMatrices.lean` |
|  | `314–318` | `IsSectorMatrix.norm_det_le`, `IsSectorMatrix.cos_pow_mul_norm_det_le` | `SectorMatrices.lean` |
|  | `322–327` | `eigenvalues₀_hermitianPart_le_singularValues`, `det_hermitianPart_le_norm_det`, `det_hermitianPart_add_norm_det_skewHermitianPart_le_norm_det`, `not_det_hermitianPart_add_norm_det_skewHermitianPart_le_fin_one` | `SectorMatrices.lean` |
|  (Fischer) | `337–340` | `det_le_prod_blockMatrix`, `re_det_le_prod_blockMatrix` | `SectorMatrices.lean` |
|  | `344–349` | `IsSectorMatrix.partialTraceLeft`, `IsSectorMatrix.partialTraceRight` | `SectorMatrices.lean` |
|  (Fan–Ky) | `451–457` | `det_rpow_add_det_rpow_le_complex`, `prod_det_le_det_mean_pow`, `card_pow_mul_prod_det_le_det_sum_pow` | `FiedlerMarkham.lean` |
| , ,  | `417–475` | `fiedler_markham`, `lin_partialTraceLeft_det`, `det_le_det_partialTraceLeft_div_pow`, `det_le_det_partialTraceRight_div_pow` | `FiedlerMarkham.lean` |
| ,  | `490–499` | `IsSectorMatrix.kuai_partialTraceRight_det_bound`, `IsSectorMatrix.kuai_partialTraceLeft_det_bound` | `FiedlerMarkham.lean` |
|  | `514–522` | `pauliShift`, `pauliClock`, `pauliShift_mulVec_single`, `pauliClock_mulVec_single`, `average_pauli_conj_partialTraceLeft` | `FiedlerMarkham.lean` |
|  | `535–541` | `IsSectorMatrix.cos_pow_mul_norm_det_le_partialTraceLeft` | `FiedlerMarkham.lean` |
| Block swap, $\mathrm{det}_1, \mathrm{det}_2$,  | `598–643` | `blockSwap`, `partialDetLeft`, `partialDetRight`, `posSemidef_partialDetLeft`, `posSemidef_partialDetRight`, `trace_partialDetRight_le_det_partialTraceLeft`, `det_le_trace_partialDetLeft_div_pow`, `det_le_trace_partialDetRight_div_pow` | `PartialTraceTranspose.lean`, `PartialDeterminants.lean` |
|  | `653–665` | `entryAbs`, `IsSectorMatrix.cos_pow_mul_norm_det_le_trace_entryAbs_partialDetLeft_div_pow`, `IsSectorMatrix.cos_pow_mul_norm_det_le_trace_entryAbs_partialDetRight_div_pow` | `PartialDeterminants.lean` |
|  (Audenaert) | `716–723` | `audenaert_schattenNorm_partialTrace_le`, `not_audenaert_schattenNorm_of_lt_one` | `AudenaertSchatten.lean` |
| , ,  | `732–756` | `ando_partialTrace_le`, `ando_partialTrace_sub_le`, `pptCounterexample_incomparable` | `PartialTransposeMaps.lean` |
|  | `761–770` | `li_liu_huang_sub`, `li_liu_huang_add` | `PartialTransposeMaps.lean` |
| CP / co-CP / PPT maps | `774–808` | `IsPosMatrixMap`, `IsMPositive`, `IsCompletelyPositive`, `IsMCopositive`, `IsCompletelyCopositive`, `IsCompletelyPPT`, `isCompletelyPositive_traceMat`, `isCompletelyPositive_detMat`, `isMCopositive_two_traceSmulOneSub`, `isMCopositive_two_traceSmulOneAdd` | `PartialTransposeMaps.lean` |
|  | `821–830` | `partialTranspose_le_partialTraceRight_kronecker_one`, `neg_partialTranspose_le_partialTraceRight_kronecker_one`, `partialTranspose_le_one_kronecker_partialTraceLeft`, `neg_partialTranspose_le_one_kronecker_partialTraceLeft` | `PartialTransposeMaps.lean` |
| $\Phi_1^\pm, \Phi_2^\pm$ & commutation prop. | `841–915` | `phiLeftSub`, `phiRightSub`, `phiLeftAdd`, `phiRightAdd`, `isPosMatrixMap_phiLeftSub`, `phiLeftSub_phiRightSub` | `PartialTransposeMaps.lean` |
| , ,  | `925–971` | `det_partialTrace_pow_add_le_trace_pow_add_det`, `det_add_add_le_det_add_add_add`, `det_add_le_det_add_of_le`, `det_add_partialTraceRight_pow_le`, `det_add_partialTraceLeft_pow_le` | `LinDeterminantInequalities.lean` |
|  | `1000–1006` | `trace_pow_add_det_partialTraceLeft_pow_ge`, `trace_pow_add_det_partialTraceRight_pow_ge` | `SectorAndoDeterminants.lean` |
| Modulus `\|A\|`, Yang–Lu–Chen,  | `1043–1073` | `det_re_abs_eq_norm_det`, `trace_hermitianPart_le_trace_abs`, `IsSectorMatrix.cos_pow_mul_norm_det_partialTrace_add_le`, `IsSectorMatrix.abs_trace_pow_add_norm_det_partialTraceLeft_ge`, `IsSectorMatrix.abs_trace_pow_add_norm_det_partialTraceRight_ge` | `SectorAndoDeterminants.lean` |
|  | `1123–1133` | `posSemidef_fromBlocks_norm_trace_mul_sub_le`, `posSemidef_fromBlocks_trace_mul_add_le` | `BlockTraceInequalities.lean` |
|  | `1146–1154` | `posSemidef_fromBlocks_norm_trace_mul_pow_sub_le`, `posSemidef_fromBlocks_trace_mul_pow_add_le` | `BlockTraceInequalities.lean` |
| $e_t(X)$ &  | `1184–1199` | `eigenEsymm`, `trace_compoundMatrix_eq_eigenEsymm`, `posSemidef_fromBlocks_norm_eigenEsymm_mul_sub_le`, `posSemidef_fromBlocks_eigenEsymm_mul_add_le` | `BlockTraceInequalities.lean` |
| $s_t(X)$ &  | `1218–1233` | `eigenCompleteSymm`, `symmPowerMatrix`, `trace_symmPowerMatrix_eq_eigenCompleteSymm`, `posSemidef_fromBlocks_norm_eigenCompleteSymm_mul_sub_le`, `posSemidef_fromBlocks_eigenCompleteSymm_mul_add_le` | `SymmetricPowerTraces.lean` |
