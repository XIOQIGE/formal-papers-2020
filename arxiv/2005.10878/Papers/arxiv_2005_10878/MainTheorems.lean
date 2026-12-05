module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamideh Sadat Fazael Ardakani, Sajad Daei,
   Farzan Haddadi, "Multi-weight Nuclear Norm Minimization for Low-rank Matrix Recovery in
   Presence of Subspace Prior Information", arXiv:2005.10878 (v2),
   https://arxiv.org/abs/2005.10878, DOI: https://doi.org/10.1109/TSP.2022.3169896. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_10878.Counterexamples
public import Papers.arxiv_2005_10878.Theorem1Eftekhari
public import Papers.arxiv_2005_10878.WeightOrderingAnalysis

/-!
# Main Recovery Theorems and Remark 2 & 4 Specializations

This module assembles the top-level Theorem 2 (Eqs. (13)–(19)), Remark 2 unweighted and uniform
specializations, and Remark 4 strict non-uniform domination for Hamideh Sadat Fazael Ardakani,
Sajad Daei, and Farzan Haddadi, *Multi-weight Nuclear Norm Minimization for Low-rank Matrix
Recovery in Presence of Subspace Prior Information* (`arXiv:2005.10878v2`), under standard Lean
axioms. (Repaired Theorem 1 lives in `Theorem1Eftekhari.lean`; Remark 3 weight-ordering analysis
and counterexamples live in `WeightOrderingAnalysis.lean`; the `Fin 4` joint non-vacuity witness
lives in `JointWitness.lean`.)

1. **Theorem 2 (Eqs. (13)–(19))**: multi-weight nuclear-norm recovery bounds in general
   `(r, r', \hat{r}, \tilde{r})` form (`2 r' \le \hat{r}`, `2 r + \hat{r} \le \tilde{r}`), noisy
   measurement model form `y = \mathcal{A}(X + E)`, `r' \ge r` specialization `\hat{r} = 30 r'`,
   exact `r' = r` specialization (`\hat{r} = 30 r`, `\tilde{r} = 32 r`), existential subspace-only
   form via Lemma 1, noiseless exact low-rank recovery (`X.rank = r` and super-subspace
   `X.rank \le r`), and Remark 2 unweighted/uniform specializations.
2. **Remark 4 strict separation**: strict domination of non-uniform multi-weight RIP thresholds
   over all uniform `(c_1, c_2) \in [0, 1]^2` and unweighted `(1, 1)` thresholds (`r = 1, r' = 2`),
   both at zero angles and nonzero angles `\theta = ![\pi / 6]` and in both `ripRatio`
   (`\hat{r} = 30 r`) and `ripRatioGeneral 1 2 60` (`\hat{r} = 30 r'`) forms.

## Main declarations

- `Papers.arxiv_2005_10878.alignedRipRatio`
- `Papers.arxiv_2005_10878.alignedRipRatio_def`
- `Papers.arxiv_2005_10878.theorem2_multiWeight_recovery_general` (Eqs. (54)–(56))
- `Papers.arxiv_2005_10878.theorem2_multiWeight_recovery_noisy_model`
- `Papers.arxiv_2005_10878.theorem2_multiWeight_recovery_thirty_mul`
- `Papers.arxiv_2005_10878.theorem2_multiWeight_recovery_eq_rank` (Theorem 2)
- `Papers.arxiv_2005_10878.theorem2_multiWeight_recovery_of_subspaces`
- `Papers.arxiv_2005_10878.theorem2_exact_lowRank_recovery`
- `Papers.arxiv_2005_10878.theorem2_exact_lowRank_recovery_of_rank_le`
- `Papers.arxiv_2005_10878.remark2_program_reduction`
- `Papers.arxiv_2005_10878.theorem2_unweighted_special_case_sharp`
- `Papers.arxiv_2005_10878.theorem2_unweighted_special_case` (Remark 2)
- `Papers.arxiv_2005_10878.remark2_uniform_weight_recovery`
- `Papers.arxiv_2005_10878.remark2_exact_uniform_weight_recovery`
- `Papers.arxiv_2005_10878.remark4_nonuniform_strictly_dominates_all_uniform` (Remark 4)
- `Papers.arxiv_2005_10878.remark4_nonuniform_nonzero_angle_strict_lt_unweighted`

## Source correspondence

- `multiweight_main.tex` (`arXiv:2005.10878v2`):
  - Section III (Theorem 2, Eqs. (13)–(19), L330–359; Remarks 2 and 4, L363–372) and
    Appendices B–C (Eqs. (45)–(73), L815–1146).

## Formalization notes

- See `README.md#formalization-notes`, `Counterexamples.lean`, `Theorem1Eftekhari.lean`, and
  `WeightOrderingAnalysis.lean` for statement discrepancies, compiling counterexamples, and
  repairs.
-/

public section

noncomputable section

namespace Papers.arxiv_2005_10878

open Matrix Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Theorem 2: Multi-Weight Nuclear-Norm Recovery (Section III, Eqs. (13)–(19)) -/

section Theorem2MultiWeight

private lemma alpha3_nonneg {r : ℕ} (θ_u θ_v lam1 gam1 : Fin r → ℝ) :
    0 ≤ alpha3 θ_u θ_v lam1 gam1 := by
  rw [alpha3_def]
  exact add_nonneg (finMaxNonneg_nonneg _) (finMaxNonneg_nonneg _)

private lemma alpha4_nonneg {r k : ℕ} (θ_u θ_v lam1 gam1 : Fin r → ℝ) (lam2 gam2 : Fin k → ℝ) :
    0 ≤ alpha4 θ_u θ_v lam1 gam1 lam2 gam2 := by
  rw [alpha4_def]
  exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma truncatedSVD_eq_self_of_rank_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} {r : ℕ} (hA : A.rank ≤ r) :
    A.truncatedSVD r = A := by
  have h0 : ‖A - A.truncatedSVD r‖ = 0 := by
    rw [A.l2_opNorm_sub_truncatedSVD r, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin]
    exact hA
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- Principal-angle `(\alpha_3, \alpha_4)` RIP ratio `\rho_{\mathrm{gen}}(r, r', \hat{r})` for
subspaces `(U, V)`, priors `(U_tilde, V_tilde)`, rank bound `hr : r \le r'`, and weights
`(lam, gam)` (Eqs. (13)–(17), (54), `multiweight_main.tex`, L338–349, L875–877). -/
def alignedRipRatio {n r r' : ℕ} (r_hat : ℕ)
    (U V U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hr : r ≤ r') (lam gam : Fin r' → ℝ) : ℝ :=
  let θ_u : Fin r → ℝ := fun i ↦ U.principalAngles U_tilde i.1
  let θ_v : Fin r → ℝ := fun i ↦ V.principalAngles V_tilde i.1
  let α₃ := alpha3 θ_u θ_v (splitWeights1 hr lam) (splitWeights1 hr gam)
  let α₄ := alpha4 θ_u θ_v (splitWeights1 hr lam) (splitWeights1 hr gam)
    (splitWeights2 r lam) (splitWeights2 r gam)
  ripRatioGeneral r r' r_hat α₃ α₄

theorem alignedRipRatio_def {n r r' : ℕ} (r_hat : ℕ)
    (U V U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hr : r ≤ r') (lam gam : Fin r' → ℝ) :
    alignedRipRatio r_hat U V U_tilde V_tilde hr lam gam =
      let θ_u : Fin r → ℝ := fun i ↦ U.principalAngles U_tilde i.1
      let θ_v : Fin r → ℝ := fun i ↦ V.principalAngles V_tilde i.1
      let α₃ := alpha3 θ_u θ_v (splitWeights1 hr lam) (splitWeights1 hr gam)
      let α₄ := alpha4 θ_u θ_v (splitWeights1 hr lam) (splitWeights1 hr gam)
        (splitWeights2 r lam) (splitWeights2 r gam)
      ripRatioGeneral r r' r_hat α₃ α₄ := by rfl

private lemma theorem2_multiWeight_recovery_core {n r r' r_hat r_tilde : ℕ}
    (hrr' : r + r' ≤ n) (hr_hat : 0 < r_hat) (hr'_hat : 2 * r' ≤ r_hat)
    (hr_tilde : 2 * r + r_hat ≤ r_tilde)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    (hAlignedU : IsPrincipalAlignedBasis r (colSubspace (X.truncatedSVD r)) U_tilde U_prior)
    (hAlignedV : IsPrincipalAlignedBasis r (rowSubspace (X.truncatedSVD r)) V_tilde V_prior)
    {lam gam : Fin r' → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 r_tilde δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X) (hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat)
    (hopt_nuc : nuclearNorm
        (multiWeightMatrix U_prior lam * X_hat * multiWeightMatrix V_prior gam) ≤
      nuclearNorm (multiWeightMatrix U_prior lam * X * multiWeightMatrix V_prior gam)) :
    let X_r := X.truncatedSVD r
    let hr : r ≤ r' :=
      ((isPrincipalAlignedBasis_def r (colSubspace X_r) U_tilde U_prior).mp hAlignedU).1
    let ρ := alignedRipRatio r_hat (colSubspace X_r) (rowSubspace X_r)
      U_tilde V_tilde hr lam gam
    δ < multiWeightRIPBound ρ →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0General r_hat δ ρ * nuclearNorm (truncatedSVDResidual X r) +
        recoveryC1 δ ρ * e := by
  intro X_r hr ρ hδ
  obtain ⟨Z_aux, htr_aux, hrank_aux, hNSP⟩ :=
    weighted_nsp_exists_tilde hrr' hAlignedU hAlignedV hlam hgam hopt_nuc
  have hU_dim : Module.finrank ℝ (colSubspace X_r) ≤ r := by
    rw [finrank_colSubspace]
    exact Matrix.rank_truncatedSVD_le X r
  have hV_dim : Module.finrank ℝ (rowSubspace X_r) ≤ r := by
    rw [finrank_rowSubspace]
    exact Matrix.rank_truncatedSVD_le X r
  exact frobenius_error_le_of_weighted_nsp hU_dim hV_dim hr_hat hr'_hat hr_tilde
    hRIP hX hX_hat htr_aux hrank_aux (alpha3_nonneg _ _ _ _) (alpha4_nonneg _ _ _ _ _ _) hNSP hδ

/-- **Theorem 2 (General `(r, r', \hat{r}, \tilde{r})` form, Appendix B, Eqs. (54)–(56))**
(`multiweight_main.tex`, L330–359, L815–891): given aligned prior bases `U_prior, V_prior` of
dimension `r' \ge r` with `r + r' \le n`, block size `0 < \hat{r}` satisfying `2 r' \le \hat{r}`,
RIP rank `2 r + \hat{r} \le \tilde{r}`, weights in `[0, 1]`, feasible ground truth `X`, minimizer
`\widehat{X}` of Eq. (3), and `\delta < \mathrm{multiWeightRIPBound}(\rho_{\mathrm{gen}})`, the
Frobenius recovery error satisfies `\|\widehat{X} - X\|_F \le C_0 \|X_{r^+}\|_* + C_1 e`. -/
theorem theorem2_multiWeight_recovery_general {n r r' r_hat r_tilde : ℕ}
    (hrr' : r + r' ≤ n) (hr_hat : 0 < r_hat) (hr'_hat : 2 * r' ≤ r_hat)
    (hr_tilde : 2 * r + r_hat ≤ r_tilde)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    (hAlignedU : IsPrincipalAlignedBasis r (colSubspace (X.truncatedSVD r)) U_tilde U_prior)
    (hAlignedV : IsPrincipalAlignedBasis r (rowSubspace (X.truncatedSVD r)) V_tilde V_prior)
    {lam gam : Fin r' → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 r_tilde δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X)
    (hopt : IsMultiWeightMinSolution 𝒜 y e U_prior V_prior lam gam X_hat) :
    let X_r := X.truncatedSVD r
    let hr : r ≤ r' := ((isPrincipalAlignedBasis_def r (colSubspace X_r) U_tilde U_prior).mp
      hAlignedU).1
    let θ_u : Fin r → ℝ := fun i ↦ (colSubspace X_r).principalAngles U_tilde i.1
    let θ_v : Fin r → ℝ := fun i ↦ (rowSubspace X_r).principalAngles V_tilde i.1
    let α₃ := alpha3 θ_u θ_v (splitWeights1 hr lam) (splitWeights1 hr gam)
    let α₄ := alpha4 θ_u θ_v (splitWeights1 hr lam) (splitWeights1 hr gam)
      (splitWeights2 r lam) (splitWeights2 r gam)
    let ρ := ripRatioGeneral r r' r_hat α₃ α₄
    δ < multiWeightRIPBound ρ →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0General r_hat δ ρ * nuclearNorm (truncatedSVDResidual X r) +
        recoveryC1 δ ρ * e := by
  have hopt_def := (isMultiWeightMinSolution_def 𝒜 y e U_prior V_prior lam gam X_hat).mp hopt
  exact theorem2_multiWeight_recovery_core hrr' hr_hat hr'_hat hr_tilde hAlignedU hAlignedV
    hlam hgam hRIP hX hopt_def.1 (hopt_def.2 X hX)

/-- **Theorem 2 (Noisy additive measurement form)**: specializing `y = \mathcal{A}(X + E)` with
`\|\mathcal{A}(E)\| \le e` (Eqs. (1), (3), `multiweight_main.tex`, L136, L152, L328). -/
theorem theorem2_multiWeight_recovery_noisy_model {n r r' r_hat r_tilde : ℕ}
    (hrr' : r + r' ≤ n) (hr_hat : 0 < r_hat) (hr'_hat : 2 * r' ≤ r_hat)
    (hr_tilde : 2 * r + r_hat ≤ r_tilde)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {e δ : ℝ}
    {X E_mat X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    (hAlignedU : IsPrincipalAlignedBasis r (colSubspace (X.truncatedSVD r)) U_tilde U_prior)
    (hAlignedV : IsPrincipalAlignedBasis r (rowSubspace (X.truncatedSVD r)) V_tilde V_prior)
    {lam gam : Fin r' → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 r_tilde δ)
    (hE : ‖𝒜 E_mat‖ ≤ e)
    (hopt : IsMultiWeightMinSolution 𝒜 (𝒜 (X + E_mat)) e U_prior V_prior lam gam X_hat) :
    let X_r := X.truncatedSVD r
    let hr : r ≤ r' :=
      ((isPrincipalAlignedBasis_def r (colSubspace X_r) U_tilde U_prior).mp hAlignedU).1
    let ρ := alignedRipRatio r_hat (colSubspace X_r) (rowSubspace X_r)
      U_tilde V_tilde hr lam gam
    δ < multiWeightRIPBound ρ →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0General r_hat δ ρ * nuclearNorm (truncatedSVDResidual X r) +
        recoveryC1 δ ρ * e := by
  have hX : IsFeasibleMeasurement 𝒜 (𝒜 (X + E_mat)) e X := by
    rw [isFeasibleMeasurement_iff, ← map_sub, add_sub_cancel_left]
    exact hE
  exact theorem2_multiWeight_recovery_general hrr' hr_hat hr'_hat hr_tilde hAlignedU hAlignedV
    hlam hgam hRIP hX hopt

/-- **Theorem 2 (`r' \ge r` with `\hat{r} = 30 r'`)**: repairs the `r' > r` hypothesis of
Theorem 2 (`multiweight_main.tex`, L330–359, L891) by scaling `\hat{r} = 30 r'` (`0 < r'`) so that
`2 r' \le \hat{r}` and `2 r + 30 r' \le \tilde{r}` hold
(`not_unadjusted_theorem2_when_prior_dim_large` shows `32 r` fails when `r' > r`). -/
theorem theorem2_multiWeight_recovery_thirty_mul {n r r' r_tilde : ℕ}
    (hr' : 0 < r') (hrr' : r + r' ≤ n) (hr_tilde : 2 * r + 30 * r' ≤ r_tilde)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    (hAlignedU : IsPrincipalAlignedBasis r (colSubspace (X.truncatedSVD r)) U_tilde U_prior)
    (hAlignedV : IsPrincipalAlignedBasis r (rowSubspace (X.truncatedSVD r)) V_tilde V_prior)
    {lam gam : Fin r' → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 r_tilde δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X)
    (hopt : IsMultiWeightMinSolution 𝒜 y e U_prior V_prior lam gam X_hat) :
    let X_r := X.truncatedSVD r
    let hr : r ≤ r' :=
      ((isPrincipalAlignedBasis_def r (colSubspace X_r) U_tilde U_prior).mp hAlignedU).1
    let ρ := alignedRipRatio (30 * r') (colSubspace X_r) (rowSubspace X_r)
      U_tilde V_tilde hr lam gam
    δ < multiWeightRIPBound ρ →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0General (30 * r') δ ρ * nuclearNorm (truncatedSVDResidual X r) +
        recoveryC1 δ ρ * e :=
  theorem2_multiWeight_recovery_general hrr' (by omega) (by omega) hr_tilde hAlignedU hAlignedV
    hlam hgam hRIP hX hopt

/-- **Theorem 2 (Exact `r' = r` form)**: when `r' = r`, `0 < r`, and `2 r \le n`, choosing
`\hat{r} = 30 r` and `\tilde{r} = 32 r` yields the exact RIP condition
`\delta_{32 r}(\mathcal{A}) < (1 - \rho)/(1 + \rho)` (Eq. (13)) and exact constants `C_0, C_1`
(Eq. (19), `multiweight_main.tex`, L330–359, L891). -/
theorem theorem2_multiWeight_recovery_eq_rank {n r : ℕ}
    (hr : 0 < r) (h2r : 2 * r ≤ n)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    {U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {U_prior V_prior : Matrix (Fin n) (Fin r) ℝ}
    (hAlignedU : IsPrincipalAlignedBasis r (colSubspace (X.truncatedSVD r)) U_tilde U_prior)
    (hAlignedV : IsPrincipalAlignedBasis r (rowSubspace (X.truncatedSVD r)) V_tilde V_prior)
    {lam gam : Fin r → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X)
    (hopt : IsMultiWeightMinSolution 𝒜 y e U_prior V_prior lam gam X_hat) :
    let X_r := X.truncatedSVD r
    let θ_u : Fin r → ℝ := fun i ↦ (colSubspace X_r).principalAngles U_tilde i.1
    let θ_v : Fin r → ℝ := fun i ↦ (rowSubspace X_r).principalAngles V_tilde i.1
    let α₃ := alpha3 θ_u θ_v (splitWeights1 le_rfl lam) (splitWeights1 le_rfl gam)
    let α₄ := alpha4 θ_u θ_v (splitWeights1 le_rfl lam) (splitWeights1 le_rfl gam)
      (splitWeights2 r lam) (splitWeights2 r gam)
    let ρ := ripRatio α₃ α₄
    δ < multiWeightRIPBound ρ →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ ρ * nuclearNorm (truncatedSVDResidual X r) + recoveryC1 δ ρ * e := by
  intro X_r θ_u θ_v α₃ α₄ ρ hδ
  have hratio : ripRatioGeneral r r (30 * r) α₃ α₄ = ρ := ripRatioGeneral_self hr α₃ α₄
  have hgen := theorem2_multiWeight_recovery_general (n := n) (r := r) (r' := r)
    (r_hat := 30 * r) (r_tilde := 32 * r) (by omega) (by omega) (by omega) (by omega)
    hAlignedU hAlignedV hlam hgam hRIP hX hopt
  dsimp only at hgen
  rw [hratio, recoveryC0General_thirty_mul] at hgen
  exact hgen hδ

/-- **Theorem 2 (Subspace-only existence form)**: given `r`-rank truncated SVD `X_r` and
`r'`-dimensional prior subspaces `\widetilde{\mathcal{U}}_{r'}, \widetilde{\mathcal{V}}_{r'}`
with `r \le r'` and `r + r' \le n`, Lemma 1 produces principal-aligned prior bases `(U_prior,
V_prior)` for which any multi-weight minimizer `\widehat{X}` satisfies the recovery guarantee
(`multiweight_main.tex`, L330–359). -/
theorem theorem2_multiWeight_recovery_of_subspaces {n r r' r_hat r_tilde : ℕ}
    (hr : r ≤ r') (hrr' : r + r' ≤ n) (hr_hat : 0 < r_hat) (hr'_hat : 2 * r' ≤ r_hat)
    (hr_tilde : 2 * r + r_hat ≤ r_tilde)
    (X : Matrix (Fin n) (Fin n) ℝ) (hXr : (X.truncatedSVD r).rank = r)
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hUt : Module.finrank ℝ U_tilde = r') (hVt : Module.finrank ℝ V_tilde = r') :
    ∃ U_prior V_prior : Matrix (Fin n) (Fin r') ℝ,
      IsPrincipalAlignedBasis r (colSubspace (X.truncatedSVD r)) U_tilde U_prior ∧
      IsPrincipalAlignedBasis r (rowSubspace (X.truncatedSVD r)) V_tilde V_prior ∧
      ∀ {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
        (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E) (e δ : ℝ)
        (X_hat : Matrix (Fin n) (Fin n) ℝ) (lam gam : Fin r' → ℝ),
        (∀ j, lam j ∈ Set.Icc 0 1) → (∀ j, gam j ∈ Set.Icc 0 1) →
        HasUnsquaredRankRIP 𝒜 r_tilde δ →
        IsFeasibleMeasurement 𝒜 y e X →
        IsMultiWeightMinSolution 𝒜 y e U_prior V_prior lam gam X_hat →
        let θ_u : Fin r → ℝ := fun i ↦ (colSubspace (X.truncatedSVD r)).principalAngles U_tilde i.1
        let θ_v : Fin r → ℝ := fun i ↦ (rowSubspace (X.truncatedSVD r)).principalAngles V_tilde i.1
        let α₃ := alpha3 θ_u θ_v (splitWeights1 hr lam) (splitWeights1 hr gam)
        let α₄ := alpha4 θ_u θ_v (splitWeights1 hr lam) (splitWeights1 hr gam)
          (splitWeights2 r lam) (splitWeights2 r gam)
        let ρ := ripRatioGeneral r r' r_hat α₃ α₄
        δ < multiWeightRIPBound ρ →
        matrixFrobNorm (X_hat - X) ≤
          recoveryC0General r_hat δ ρ * nuclearNorm (truncatedSVDResidual X r) +
            recoveryC1 δ ρ * e := by
  have hcol : Module.finrank ℝ (colSubspace (X.truncatedSVD r)) = r := by
    rw [finrank_colSubspace, hXr]
  have hrow : Module.finrank ℝ (rowSubspace (X.truncatedSVD r)) = r := by
    rw [finrank_rowSubspace, hXr]
  obtain ⟨U_prior, hAU⟩ := exists_isPrincipalAlignedBasis _ U_tilde hcol hUt hr
  obtain ⟨V_prior, hAV⟩ := exists_isPrincipalAlignedBasis _ V_tilde hrow hVt hr
  refine ⟨U_prior, V_prior, hAU, hAV, fun 𝒜 y e δ X_hat lam gam hlam hgam hRIP hX hopt hδ ↦ ?_⟩
  exact theorem2_multiWeight_recovery_general hrr' hr_hat hr'_hat hr_tilde hAU hAV hlam hgam
    hRIP hX hopt hδ

/-- **Theorem 2 (Noiseless exact low-rank recovery)**: when `X.rank = r`, `e = 0`, and
`\delta < \mathrm{multiWeightRIPBound}(\rho_{\mathrm{gen}})`, exact noiseless minimization
recovers `\widehat{X} = X` (`multiweight_main.tex`, L328). -/
theorem theorem2_exact_lowRank_recovery {n r r' r_hat r_tilde : ℕ}
    (hrr' : r + r' ≤ n) (hr_hat : 0 < r_hat) (hr'_hat : 2 * r' ≤ r_hat)
    (hr_tilde : 2 * r + r_hat ≤ r_tilde)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ} (hX_rank : X.rank = r)
    {U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    (hAlignedU : IsPrincipalAlignedBasis r (colSubspace (X.truncatedSVD r)) U_tilde U_prior)
    (hAlignedV : IsPrincipalAlignedBasis r (rowSubspace (X.truncatedSVD r)) V_tilde V_prior)
    {lam gam : Fin r' → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 r_tilde δ)
    (hopt : IsMultiWeightMinSolution 𝒜 (𝒜 X) 0 U_prior V_prior lam gam X_hat) :
    let X_r := X.truncatedSVD r
    let hr : r ≤ r' :=
      ((isPrincipalAlignedBasis_def r (colSubspace X_r) U_tilde U_prior).mp hAlignedU).1
    δ < multiWeightRIPBound
      (alignedRipRatio r_hat (colSubspace X_r) (rowSubspace X_r) U_tilde V_tilde hr lam gam) →
    X_hat = X := by
  intro X_r hr hδ
  have hX : IsFeasibleMeasurement 𝒜 (𝒜 X) 0 X := by
    rw [isFeasibleMeasurement_iff, sub_self, norm_zero]
  have hres : truncatedSVDResidual X r = 0 := by
    rw [truncatedSVDResidual_def, truncatedSVD_eq_self_of_rank_le hX_rank.le, sub_self]
  have hbound := theorem2_multiWeight_recovery_general hrr' hr_hat hr'_hat hr_tilde
    hAlignedU hAlignedV hlam hgam hRIP hX hopt hδ
  rw [hres, Matrix.nuclearNorm_zero, mul_zero, mul_zero, add_zero] at hbound
  have hf0 : matrixFrobNorm (X_hat - X) = 0 :=
    le_antisymm hbound (Matrix.matrixFrobNorm_nonneg _)
  exact sub_eq_zero.mp (Matrix.matrixFrobNorm_eq_zero_iff.mp hf0)

/-- **Theorem 2 (Noiseless exact low-rank recovery, `X.rank \le r`)**: given `r`-dimensional
subspaces `U_true \supseteq \mathrm{col}(X)` and `V_true \supseteq \mathrm{row}(X)` aligned to
`(U_prior, V_prior)`, noiseless recovery `\widehat{X} = X` holds for all `X.rank \le r`
(including `X = 0`, without vacuity) (`multiweight_main.tex`, L328). -/
theorem theorem2_exact_lowRank_recovery_of_rank_le {n r r' r_hat r_tilde : ℕ}
    (hrr' : r + r' ≤ n) (hr_hat : 0 < r_hat) (hr'_hat : 2 * r' ≤ r_hat)
    (hr_tilde : 2 * r + r_hat ≤ r_tilde)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ} (hX_rank : X.rank ≤ r)
    {U_true V_true U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hUt_le : colSubspace X ≤ U_true) (hVt_le : rowSubspace X ≤ V_true)
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    (hAlignedU : IsPrincipalAlignedBasis r U_true U_tilde U_prior)
    (hAlignedV : IsPrincipalAlignedBasis r V_true V_tilde V_prior)
    {lam gam : Fin r' → ℝ}
    (hlam : ∀ j, lam j ∈ Set.Icc 0 1) (hgam : ∀ j, gam j ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 r_tilde δ)
    (hopt : IsMultiWeightMinSolution 𝒜 (𝒜 X) 0 U_prior V_prior lam gam X_hat) :
    let hr : r ≤ r' :=
      ((isPrincipalAlignedBasis_def r U_true U_tilde U_prior).mp hAlignedU).1
    δ < multiWeightRIPBound (alignedRipRatio r_hat U_true V_true U_tilde V_tilde hr lam gam) →
    X_hat = X := by
  intro hr hδ
  have hsvd : X.truncatedSVD r = X := truncatedSVD_eq_self_of_rank_le hX_rank
  have hU_le : colSubspace (X.truncatedSVD r) ≤ U_true := by rwa [hsvd]
  have hV_le : rowSubspace (X.truncatedSVD r) ≤ V_true := by rwa [hsvd]
  have hX : IsFeasibleMeasurement 𝒜 (𝒜 X) 0 X := by
    rw [isFeasibleMeasurement_iff, sub_self, norm_zero]
  have hopt_def := (isMultiWeightMinSolution_def 𝒜 (𝒜 X) 0 U_prior V_prior lam gam X_hat).mp hopt
  have hX_hat : IsFeasibleMeasurement 𝒜 (𝒜 X) 0 X_hat := hopt_def.1
  obtain ⟨Z_aux, htr_aux, hrank_aux, hNSP⟩ := weighted_nsp_exists_tilde_super hrr' hU_le hV_le
    hAlignedU hAlignedV hlam hgam (hopt_def.2 X hX)
  have hres : truncatedSVDResidual X r = 0 := by
    rw [truncatedSVDResidual_def, hsvd, sub_self]
  rw [hres, Matrix.nuclearNorm_zero, mul_zero, add_zero] at hNSP
  rcases ((isPrincipalAlignedBasis_def r U_true U_tilde U_prior).mp hAlignedU).2.2.2 with
    ⟨U_m, _, hUm, _⟩
  rcases ((isPrincipalAlignedBasis_def r V_true V_tilde V_prior).mp hAlignedV).2.2.2 with
    ⟨V_m, _, hVm, _⟩
  have hU_dim : Module.finrank ℝ U_true ≤ r := by
    rw [← hUm, colSubspace_def]
    exact (LinearMap.finrank_range_le U_m.toEuclideanLin).trans_eq (by simp)
  have hV_dim : Module.finrank ℝ V_true ≤ r := by
    rw [← hVm, colSubspace_def]
    exact (LinearMap.finrank_range_le V_m.toEuclideanLin).trans_eq (by simp)
  rw [alignedRipRatio_def] at hδ
  exact eq_of_weighted_nsp_zero hU_dim hV_dim hr_hat hr'_hat hr_tilde hRIP hX hX_hat htr_aux
    hrank_aux (alpha3_nonneg _ _ _ _) (alpha4_nonneg _ _ _ _ _ _) hNSP hδ

/-- **Remark 2 (Program reduction)** (`multiweight_main.tex`, L363–365): on orthonormal prior
bases, `\Lambda = \Gamma = I_{r'}` collapses `multiWeightMatrix` to `I_n` and Eq. (3) to standard
nuclear-norm minimization Eq. (2), while uniform weights `\Lambda = c_1 I` and `\Gamma = c_2 I`
reduce Eq. (3) to the noisy and exact single-weight programs Eq. (6). -/
theorem remark2_program_reduction {n r' : ℕ}
    {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E) (y : E) (e : ℝ)
    {U_prior V_prior : Matrix (Fin n) (Fin r') ℝ}
    (hU : U_prior.IsOrthonormalCols) (hV : V_prior.IsOrthonormalCols)
    (c₁ c₂ : ℝ) (X_hat : Matrix (Fin n) (Fin n) ℝ) :
    multiWeightMatrix U_prior (fun _ ↦ (1 : ℝ)) = 1 ∧
    multiWeightMatrix V_prior (fun _ ↦ (1 : ℝ)) = 1 ∧
    (IsMultiWeightMinSolution 𝒜 y e U_prior V_prior (fun _ ↦ 1) (fun _ ↦ 1) X_hat ↔
      IsUnweightedNuclearMinSolution 𝒜 y e X_hat) ∧
    (IsMultiWeightMinSolution 𝒜 y e U_prior V_prior (fun _ ↦ c₁) (fun _ ↦ c₂) X_hat ↔
      IsUniformWeightedMinSolution 𝒜 y e (colSubspace U_prior) (colSubspace V_prior)
        c₁ c₂ X_hat) ∧
    (IsMultiWeightMinSolution 𝒜 y 0 U_prior V_prior (fun _ ↦ c₁) (fun _ ↦ c₂) X_hat ↔
      IsExactUniformWeightedMinSolution 𝒜 y (colSubspace U_prior) (colSubspace V_prior)
        c₁ c₂ X_hat) := by
  refine ⟨multiWeightMatrix_one hU, multiWeightMatrix_one hV,
    isMultiWeightMinSolution_one_iff hU hV X_hat,
    isMultiWeightMinSolution_const_iff hU hV c₁ c₂ X_hat, ?_⟩
  have h0 : ∀ Z : Matrix (Fin n) (Fin n) ℝ, ‖y - 𝒜 Z‖ ≤ 0 ↔ 𝒜 Z = y := fun Z ↦ by
    rw [norm_le_zero_iff, sub_eq_zero, eq_comm]
  simp only [isMultiWeightMinSolution_def, isExactUniformWeightedMinSolution_def,
    isFeasibleMeasurement_iff, h0, multiWeightMatrix_const hU, multiWeightMatrix_const hV]

/-- **Remark 2 (Sharp unweighted recovery `\rho = 1/\sqrt{15}`)**: for any `0 < r` and any `n`
(no `2 r \le n`, prior subspaces, or rank equality assumptions), unweighted nuclear-norm
minimization Eq. (2) achieves the scaled Frobenius recovery guarantee under
`\delta_{32 r}(\mathcal{A}) < \mathrm{multiWeightRIPBound}(\mathrm{ripRatio}(1, 0)) \approx
0.58957` (`multiweight_main.tex`, L363–365). -/
theorem theorem2_unweighted_special_case_sharp {n r : ℕ} (hr : 0 < r)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X)
    (hopt : IsUnweightedNuclearMinSolution 𝒜 y e X_hat) :
    δ < multiWeightRIPBound (ripRatio 1 0) →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ (ripRatio 1 0) * nuclearNorm (truncatedSVDResidual X r) +
        recoveryC1 δ (ripRatio 1 0) * e := by
  intro hδ
  have hopt_def := (isUnweightedNuclearMinSolution_def 𝒜 y e X_hat).mp hopt
  have hX_hat := hopt_def.1
  set X_r := X.truncatedSVD r
  have hU_dim : Module.finrank ℝ (colSubspace X_r) ≤ r := by
    rw [finrank_colSubspace]; exact Matrix.rank_truncatedSVD_le X r
  have hV_dim : Module.finrank ℝ (rowSubspace X_r) ≤ r := by
    rw [finrank_rowSubspace]; exact Matrix.rank_truncatedSVD_le X r
  have hnsp0 : nuclearNorm (supportOrthProj (colSubspace X_r) (rowSubspace X_r) (X_hat - X)) ≤
      1 * nuclearNorm (supportProj (colSubspace X_r) (rowSubspace X_r) (X_hat - X)) +
        0 * nuclearNorm (0 : Matrix (Fin n) (Fin n) ℝ) +
        2 * nuclearNorm (truncatedSVDResidual X r) := by
    simpa only [one_mul, zero_mul, add_zero] using unweighted_nsp r (hopt_def.2 X hX)
  exact frobenius_error_le_of_weighted_nsp_thirtyTwo hr hU_dim hV_dim hRIP hX hX_hat
    (by simp) (by simp) zero_le_one le_rfl hnsp0 hδ

/-- **Remark 2 (Unweighted nuclear-norm specialization `\alpha_3 = 2, \alpha_4 = 0`)**:
specializing `\Lambda = \Gamma = I` (`\alpha_3 = 2, \alpha_4 = 0`, `\rho = 2/\sqrt{15}`) in
Theorem 2 covers standard unweighted nuclear-norm minimization Eq. (2) directly for all `0 < r` and
all `n` without extra basis binders (`multiweight_main.tex`, L363–365). -/
theorem theorem2_unweighted_special_case {n r : ℕ} (hr : 0 < r)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X)
    (hopt : IsUnweightedNuclearMinSolution 𝒜 y e X_hat) :
    δ < multiWeightRIPBound (ripRatio 2 0) →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ (ripRatio 2 0) * nuclearNorm (truncatedSVDResidual X r) +
        recoveryC1 δ (ripRatio 2 0) * e := by
  intro hδ
  have hρ_le : ripRatio 1 0 ≤ ripRatio 2 0 := by
    rw [ripRatio_def, ripRatio_def]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hρ1_nn : 0 ≤ ripRatio 1 0 := by rw [ripRatio_def]; positivity
  have hδ1 : δ < multiWeightRIPBound (ripRatio 1 0) :=
    hδ.trans_le (multiWeightRIPBound_anti hρ1_nn hρ_le)
  have hsharp := theorem2_unweighted_special_case_sharp hr hRIP hX hopt hδ1
  have hδ_pos : 0 ≤ δ := hRIP.delta_pos.le
  have hρ2_nn : 0 ≤ ripRatio 2 0 := by rw [ripRatio_def]; positivity
  have hδ_lt_one : δ < 1 := by
    have hm : multiWeightRIPBound (ripRatio 2 0) ≤ 1 := by
      rw [multiWeightRIPBound_def, div_le_one (by linarith)]; linarith
    exact hδ.trans_le hm
  have hden2 : ((1 + δ) / (1 - δ)) * ripRatio 2 0 < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (sub_pos.mpr hδ_lt_one)]
    exact (lt_multiWeightRIPBound_iff (by linarith)).mp hδ
  have hc0 := recoveryC0_mono r hδ_pos hδ_lt_one hρ_le hden2
  have hc1 := recoveryC1_mono hδ_pos hδ_lt_one hρ1_nn hρ_le hden2
  have he_nn : 0 ≤ e := (norm_nonneg _).trans (isFeasibleMeasurement_iff.mp hX)
  have h1 := mul_le_mul_of_nonneg_right hc0 (Matrix.nuclearNorm_nonneg (truncatedSVDResidual X r))
  have h2 := mul_le_mul_of_nonneg_right hc1 he_nn
  linarith

private lemma recovery_of_lt_two_mul_r2 {n r : ℕ} (hr : 0 < r) (hn : n < 2 * r)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ ρ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X) (hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat)
    (hδ1 : δ < 1) (hρ : 0 ≤ ρ) (hcond : (1 + δ) / (1 - δ) * ρ < 1) :
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ ρ * nuclearNorm (truncatedSVDResidual X r) + recoveryC1 δ ρ * e := by
  have hrank : (X_hat - X).rank ≤ 32 * r := by
    have h1 := Matrix.rank_le_card_height (X_hat - X); rw [Fintype.card_fin] at h1; omega
  have hlow := hRIP.lower_bound hrank
  have hmeas := norm_measurement_sub_le_two_mul hX hX_hat
  have h1mδ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hfrob : matrixFrobNorm (X_hat - X) ≤ 2 / (1 - δ) * e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1mδ_pos]; linarith
  have he_nn : 0 ≤ e := (norm_nonneg _).trans (isFeasibleMeasurement_iff.mp hX)
  have hδ0 : 0 ≤ δ := hRIP.delta_pos.le
  have hden_pos : 0 < 1 - (1 + δ) / (1 - δ) * ρ := sub_pos.mpr hcond
  have hden_le : 1 - (1 + δ) / (1 - δ) * ρ ≤ 1 := sub_le_self 1 (by positivity)
  have hc0_nn : 0 ≤ recoveryC0 r δ ρ := by
    rw [recoveryC0_def]
    have : 0 < Real.sqrt (30 * (r : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hc1_ge : 2 / (1 - δ) ≤ recoveryC1 δ ρ := by
    rw [recoveryC1_def]
    exact (le_mul_of_one_le_right (by positivity) (by linarith)).trans
      (le_div_self (by positivity) hden_pos hden_le)
  linarith [mul_nonneg hc0_nn (Matrix.nuclearNorm_nonneg (truncatedSVDResidual X r)),
    mul_le_mul_of_nonneg_right hc1_ge he_nn]

private lemma remark2_uniform_weight_core {n r : ℕ} (hr : 0 < r)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hUt : Module.finrank ℝ U_tilde = r) (hVt : Module.finrank ℝ V_tilde = r)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X) (hX_hat : IsFeasibleMeasurement 𝒜 y e X_hat)
    (hopt_nuc :
      nuclearNorm (uniformWeightMatrix U_tilde c₁ * X_hat * uniformWeightMatrix V_tilde c₂) ≤
        nuclearNorm (uniformWeightMatrix U_tilde c₁ * X * uniformWeightMatrix V_tilde c₂))
    {θ_u θ_v : Fin r → ℝ}
    (hθu : θ_u = fun i ↦ (colSubspace (X.truncatedSVD r)).principalAngles U_tilde i.1)
    (hθv : θ_v = fun i ↦ (rowSubspace (X.truncatedSVD r)).principalAngles V_tilde i.1) :
    let α₃ := alpha3 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂)
    let α₄ := alpha4 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂)
      (fun _ : Fin (r - r) ↦ c₁) (fun _ : Fin (r - r) ↦ c₂)
    let ρ := ripRatio α₃ α₄
    δ < multiWeightRIPBound ρ →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ ρ * nuclearNorm (truncatedSVDResidual X r) + recoveryC1 δ ρ * e := by
  intro α₃ α₄ ρ hδ
  set X_r := X.truncatedSVD r
  by_cases h2rn : 2 * r ≤ n
  · have hU_dim : Module.finrank ℝ (colSubspace X_r) ≤ r := by
      rw [finrank_colSubspace]; exact Matrix.rank_truncatedSVD_le X r
    have hV_dim : Module.finrank ℝ (rowSubspace X_r) ≤ r := by
      rw [finrank_rowSubspace]; exact Matrix.rank_truncatedSVD_le X r
    obtain ⟨U', hU_le, hU'_dim, hU'_ang⟩ :=
      exists_superSubspace_finrank_eq_of_le (colSubspace X_r) U_tilde hU_dim hUt
    obtain ⟨V', hV_le, hV'_dim, hV'_ang⟩ :=
      exists_superSubspace_finrank_eq_of_le (rowSubspace X_r) V_tilde hV_dim hVt
    obtain ⟨U_prior, hAU⟩ := exists_isPrincipalAlignedBasis U' U_tilde hU'_dim hUt le_rfl
    obtain ⟨V_prior, hAV⟩ := exists_isPrincipalAlignedBasis V' V_tilde hV'_dim hVt le_rfl
    have hU_orth : U_prior.IsOrthonormalCols :=
      ((isPrincipalAlignedBasis_def r U' U_tilde U_prior).mp hAU).2.1
    have hV_orth : V_prior.IsOrthonormalCols :=
      ((isPrincipalAlignedBasis_def r V' V_tilde V_prior).mp hAV).2.1
    have hU_span : colSubspace U_prior = U_tilde :=
      ((isPrincipalAlignedBasis_def r U' U_tilde U_prior).mp hAU).2.2.1
    have hV_span : colSubspace V_prior = V_tilde :=
      ((isPrincipalAlignedBasis_def r V' V_tilde V_prior).mp hAV).2.2.1
    have hopt_mw : nuclearNorm (multiWeightMatrix U_prior (fun _ ↦ c₁) * X_hat *
          multiWeightMatrix V_prior (fun _ ↦ c₂)) ≤
        nuclearNorm (multiWeightMatrix U_prior (fun _ ↦ c₁) * X *
          multiWeightMatrix V_prior (fun _ ↦ c₂)) := by
      rw [multiWeightMatrix_const hU_orth, multiWeightMatrix_const hV_orth, hU_span, hV_span]
      exact hopt_nuc
    obtain ⟨Z_aux, htr_aux, hrank_aux, hNSP⟩ := weighted_nsp_exists_tilde_super
      (by omega : r + r ≤ n) hU_le hV_le hAU hAV (fun _ ↦ hc₁) (fun _ ↦ hc₂) hopt_mw
    have hlam1 : splitWeights1 (le_refl r) (fun _ : Fin r ↦ c₁) = fun _ ↦ c₁ :=
      funext fun i ↦ splitWeights1_apply (le_refl r) _ i
    have hgam1 : splitWeights1 (le_refl r) (fun _ : Fin r ↦ c₂) = fun _ ↦ c₂ :=
      funext fun i ↦ splitWeights1_apply (le_refl r) _ i
    have hlam2 : splitWeights2 r (fun _ : Fin r ↦ c₁) = fun _ ↦ c₁ :=
      funext fun k ↦ False.elim (Nat.not_lt_zero k.1 (Nat.sub_self r ▸ k.2))
    have hgam2 : splitWeights2 r (fun _ : Fin r ↦ c₂) = fun _ ↦ c₂ :=
      funext fun k ↦ False.elim (Nat.not_lt_zero k.1 (Nat.sub_self r ▸ k.2))
    have hθu' : (fun i : Fin r ↦ U'.principalAngles U_tilde i.1) = θ_u := by
      rw [hθu]; ext i; exact congrArg (fun p ↦ p i.1) hU'_ang
    have hθv' : (fun i : Fin r ↦ V'.principalAngles V_tilde i.1) = θ_v := by
      rw [hθv]; ext i; exact congrArg (fun p ↦ p i.1) hV'_ang
    rw [hlam1, hgam1, hlam2, hgam2, hθu', hθv'] at hNSP
    exact frobenius_error_le_of_weighted_nsp_thirtyTwo hr hU'_dim.le hV'_dim.le hRIP hX hX_hat
      htr_aux hrank_aux (alpha3_nonneg _ _ _ _) (alpha4_nonneg _ _ _ _ _ _) hNSP hδ
  · push Not at h2rn
    have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; rw [ripRatio_def]; positivity
    have hδ1 : δ < 1 :=
      hδ.trans_le (by rw [multiWeightRIPBound_def, div_le_one (by linarith)]; linarith)
    have hcond : (1 + δ) / (1 - δ) * ρ < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (sub_pos.mpr hδ1)]
      exact (lt_multiWeightRIPBound_iff (by linarith)).mp hδ
    exact recovery_of_lt_two_mul_r2 hr h2rn hRIP hX hX_hat hδ1 hρ_nn hcond

/-- **Remark 2 (Uniform-weight Theorem 2 specialization `\Lambda = c_1 I_r, \Gamma = c_2 I_r`)**:
for all `0 < r` (`r \le n` follows from `\dim U_tilde = r`), without `2 r \le n` or
`\mathrm{rank}(X_r) = r` assumptions, `r`-dimensional prior subspaces `U_tilde, V_tilde`, and
weights `c_1, c_2 \in [0, 1]`, any minimizer `\widehat{X}` of `IsUniformWeightedMinSolution`
satisfies Theorem 2's Frobenius bound with `(\alpha_3, \alpha_4)` (`multiweight_main.tex`,
L364–365). -/
theorem remark2_uniform_weight_recovery {n r : ℕ} (hr : 0 < r)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {y : E} {e δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hUt : Module.finrank ℝ U_tilde = r) (hVt : Module.finrank ℝ V_tilde = r)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hX : IsFeasibleMeasurement 𝒜 y e X)
    (hopt : IsUniformWeightedMinSolution 𝒜 y e U_tilde V_tilde c₁ c₂ X_hat) :
    let X_r := X.truncatedSVD r
    let θ_u : Fin r → ℝ := fun i ↦ (colSubspace X_r).principalAngles U_tilde i.1
    let θ_v : Fin r → ℝ := fun i ↦ (rowSubspace X_r).principalAngles V_tilde i.1
    let α₃ := alpha3 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂)
    let α₄ := alpha4 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂)
      (fun _ : Fin (r - r) ↦ c₁) (fun _ : Fin (r - r) ↦ c₂)
    let ρ := ripRatio α₃ α₄
    δ < multiWeightRIPBound ρ →
    matrixFrobNorm (X_hat - X) ≤
      recoveryC0 r δ ρ * nuclearNorm (truncatedSVDResidual X r) + recoveryC1 δ ρ * e := by
  have hopt_def := (isUniformWeightedMinSolution_def 𝒜 y e U_tilde V_tilde c₁ c₂ X_hat).mp hopt
  exact remark2_uniform_weight_core hr U_tilde V_tilde hUt hVt hc₁ hc₂ hRIP hX hopt_def.1
    (hopt_def.2 X hX) rfl rfl

/-- **Remark 2 (Exact single-weight specialization, Eq. (6))**: specialization of
`remark2_uniform_weight_recovery` to noiseless equality-constrained minimization (`e = 0`,
`y = \mathcal{A}(X)`) (`multiweight_main.tex`, L242–245, L364–365). -/
theorem remark2_exact_uniform_weight_recovery {n r : ℕ} (hr : 0 < r)
    {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {𝒜 : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] E} {δ : ℝ}
    {X X_hat : Matrix (Fin n) (Fin n) ℝ}
    (U_tilde V_tilde : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hUt : Module.finrank ℝ U_tilde = r) (hVt : Module.finrank ℝ V_tilde = r)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc 0 1) (hc₂ : c₂ ∈ Set.Icc 0 1)
    (hRIP : HasUnsquaredRankRIP 𝒜 (32 * r) δ)
    (hopt : IsExactUniformWeightedMinSolution 𝒜 (𝒜 X) U_tilde V_tilde c₁ c₂ X_hat) :
    let X_r := X.truncatedSVD r
    let θ_u : Fin r → ℝ := fun i ↦ (colSubspace X_r).principalAngles U_tilde i.1
    let θ_v : Fin r → ℝ := fun i ↦ (rowSubspace X_r).principalAngles V_tilde i.1
    let α₃ := alpha3 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂)
    let α₄ := alpha4 θ_u θ_v (fun _ ↦ c₁) (fun _ ↦ c₂)
      (fun _ : Fin (r - r) ↦ c₁) (fun _ : Fin (r - r) ↦ c₂)
    let ρ := ripRatio α₃ α₄
    δ < multiWeightRIPBound ρ →
    matrixFrobNorm (X_hat - X) ≤ recoveryC0 r δ ρ * nuclearNorm (truncatedSVDResidual X r) := by
  intro X_r θ_u θ_v α₃ α₄ ρ hδ
  rw [isExactUniformWeightedMinSolution_def] at hopt
  have hX : IsFeasibleMeasurement 𝒜 (𝒜 X) 0 X := by
    rw [isFeasibleMeasurement_iff, sub_self, norm_zero]
  have hX_hat : IsFeasibleMeasurement 𝒜 (𝒜 X) 0 X_hat := by
    rw [isFeasibleMeasurement_iff, hopt.1, sub_self, norm_zero]
  have hres := remark2_uniform_weight_core hr U_tilde V_tilde hUt hVt hc₁ hc₂ hRIP hX hX_hat
    (hopt.2 X rfl) rfl rfl hδ
  simpa only [mul_zero, add_zero] using hres

end Theorem2MultiWeight

/-! ### 2. Remark 4: Strict Non-Uniform RIP Domination -/

section Remark4StrictSeparation

private lemma finMaxNonneg_fin_one (f : Fin 1 → ℝ) (hf : 0 ≤ f 0) :
    finMaxNonneg f = f 0 := by
  refine le_antisymm ?_ (le_finMaxNonneg f 0)
  rw [finMaxNonneg_le_iff]
  exact ⟨hf, fun i ↦ by fin_cases i; exact le_rfl⟩

private lemma multiWeightRIPBound_strictAnti {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hlt : ρ₁ < ρ₂) :
    multiWeightRIPBound ρ₂ < multiWeightRIPBound ρ₁ := by
  rw [multiWeightRIPBound_def, multiWeightRIPBound_def,
    div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma d2_fin_one (c : ℝ) : d2 (fun _ : Fin 1 ↦ c) = (c - 1) ^ 2 := by
  rw [d2_def, finMaxNonneg_fin_one _ (sq_nonneg _)]

/-- **Remark 4 (strict domination over all uniform and unweighted scenarios)**
(`multiweight_main.tex`, L370–372): for `r = 1, r' = 2` and exact prior direction
`\theta_u = \theta_v = ![0]`, the non-uniform weights `\lambda = \gamma = ![1/4, 1]`
(`0 < \lambda(0) < \lambda(1)`) yield a `multiWeightRIPBound` strictly larger (weaker) than that
of **every** uniform weight `(c_1, c_2) \in [0, 1]^2`, the unweighted baseline `c_1 = c_2 = 1`, and
Eftekhari's `eftekhariRIPBound 2 0`, under both `ripRatio` (`\hat{r} = 30 r`) and
`ripRatioGeneral 1 2 60` (`\hat{r} = 30 r'`). -/
theorem remark4_nonuniform_strictly_dominates_all_uniform :
    let θ : Fin 1 → ℝ := fun _ ↦ 0
    let lam_nu : Fin 2 → ℝ := ![1 / 4, 1]
    let lam1_nu : Fin 1 → ℝ := splitWeights1 (by omega : 1 ≤ 2) lam_nu
    let lam2_nu : Fin (2 - 1) → ℝ := splitWeights2 1 lam_nu
    let α₃_nu := alpha3 θ θ lam1_nu lam1_nu
    let α₄_nu := alpha4 θ θ lam1_nu lam1_nu lam2_nu lam2_nu
    let ρ_nu := ripRatio α₃_nu α₄_nu
    let ρ_gen_nu := ripRatioGeneral 1 2 60 α₃_nu α₄_nu
    (∀ j, lam_nu j ∈ Set.Icc 0 1) ∧ lam_nu 0 < lam_nu 1 ∧
      α₃_nu = 1 / 2 ∧ α₄_nu = 0 ∧
      ρ_nu = Real.sqrt (1 / 60) ∧ ρ_gen_nu = Real.sqrt (1 / 120) ∧
      eftekhariRIPBound 2 0 < multiWeightRIPBound ρ_nu ∧
      multiWeightRIPBound (ripRatio 2 0) < multiWeightRIPBound ρ_nu ∧
      eftekhariRIPBound 2 0 < multiWeightRIPBound ρ_gen_nu ∧
      multiWeightRIPBound (ripRatio 2 0) < multiWeightRIPBound ρ_gen_nu ∧
      multiWeightRIPBound (ripRatioGeneral 1 2 60 2 0) < multiWeightRIPBound ρ_gen_nu ∧
      ∀ c₁ c₂ : ℝ, c₁ ∈ Set.Icc 0 1 → c₂ ∈ Set.Icc 0 1 →
        let u1 : Fin 1 → ℝ := fun _ ↦ c₁
        let v1 : Fin 1 → ℝ := fun _ ↦ c₂
        let u2 : Fin (2 - 1) → ℝ := fun _ ↦ c₁
        let v2 : Fin (2 - 1) → ℝ := fun _ ↦ c₂
        multiWeightRIPBound (ripRatio (alpha3 θ θ u1 v1) (alpha4 θ θ u1 v1 u2 v2)) <
          multiWeightRIPBound ρ_nu ∧
        multiWeightRIPBound
            (ripRatioGeneral 1 2 60 (alpha3 θ θ u1 v1) (alpha4 θ θ u1 v1 u2 v2)) <
          multiWeightRIPBound ρ_gen_nu := by
  intro θ lam_nu lam1_nu lam2_nu α₃_nu α₄_nu ρ_nu ρ_gen_nu
  have hmem : ∀ j : Fin 2, lam_nu j ∈ Set.Icc 0 1 := fun j ↦ by
    fin_cases j <;> simp [lam_nu]; norm_num
  have hlt_lam : lam_nu 0 < lam_nu 1 := by simp [lam_nu]; norm_num
  have hlam1_val : ∀ i : Fin 1, lam1_nu i = 1 / 4 := fun i ↦ by
    fin_cases i; simp [lam1_nu, splitWeights1_apply, lam_nu]
  have hlam2_val : ∀ k : Fin (2 - 1), lam2_nu k = 1 := fun k ↦ by
    fin_cases k; simp [lam2_nu, splitWeights2_apply, lam_nu]
  have hα3 : α₃_nu = 1 / 2 := by
    dsimp [α₃_nu]
    rw [alpha3_def]
    simp only [hlam1_val, show ∀ i : Fin 1, θ i = 0 from fun _ ↦ rfl,
      alpha3Term_zero_angle (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    rw [finMaxNonneg_fin_one _ (by norm_num)]
    norm_num
  have hα4 : α₄_nu = 0 := by
    dsimp [α₄_nu]
    rw [alpha4_def, dMax_def, d1_def]
    simp only [hlam1_val, show ∀ i : Fin 1, θ i = 0 from fun _ ↦ rfl,
      d1Term_zero_angle (by norm_num : (0 : ℝ) ≤ 1 / 4),
      finMaxNonneg_fin_one (fun _ : Fin 1 ↦ (0 : ℝ)) le_rfl]
    have hd2 : d2 lam2_nu = 0 := by
      rw [d2_def, finMaxNonneg_fin_one _ (sq_nonneg _), hlam2_val]
      norm_num
    rw [hd2]
    norm_num
  have hρ : ρ_nu = Real.sqrt (1 / 60) := by
    dsimp [ρ_nu]
    rw [ripRatio_def, hα3, hα4]
    norm_num
  have hρ_gen : ρ_gen_nu = Real.sqrt (1 / 120) := by
    dsimp [ρ_gen_nu]
    rw [ripRatioGeneral_def, hα3, hα4]
    norm_num
  have hρ_nn : 0 ≤ ρ_nu := by rw [hρ]; positivity
  have hρ_gen_nn : 0 ≤ ρ_gen_nu := by rw [hρ_gen]; positivity
  have hρ_lt_eft : ρ_nu < 1 / 7 := by
    rw [hρ, Real.sqrt_lt' (by norm_num)]
    norm_num
  have h_eft : eftekhariRIPBound 2 0 < multiWeightRIPBound ρ_nu := by
    have h1 := eftekhariRIPBound_one_one_gt.2
    have h2 : (43 : ℝ) / 100 < multiWeightRIPBound (1 / 7) := by
      rw [multiWeightRIPBound_def]; norm_num
    have h3 : multiWeightRIPBound (1 / 7) < multiWeightRIPBound ρ_nu :=
      multiWeightRIPBound_strictAnti hρ_nn hρ_lt_eft
    linarith
  have h_unw : multiWeightRIPBound (ripRatio 2 0) < multiWeightRIPBound ρ_nu := by
    refine multiWeightRIPBound_strictAnti hρ_nn ?_
    rw [hρ, ripRatio_def]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hgen_lt_rho : ρ_gen_nu < ρ_nu := by
    rw [hρ_gen, hρ]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h_rho_lt_gen := multiWeightRIPBound_strictAnti hρ_gen_nn hgen_lt_rho
  have h_eft_gen : eftekhariRIPBound 2 0 < multiWeightRIPBound ρ_gen_nu :=
    h_eft.trans h_rho_lt_gen
  have h_unw_gen : multiWeightRIPBound (ripRatio 2 0) < multiWeightRIPBound ρ_gen_nu :=
    h_unw.trans h_rho_lt_gen
  have h_unw_gen60 :
      multiWeightRIPBound (ripRatioGeneral 1 2 60 2 0) < multiWeightRIPBound ρ_gen_nu := by
    refine multiWeightRIPBound_strictAnti hρ_gen_nn ?_
    rw [hρ_gen, ripRatioGeneral_def]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨hmem, hlt_lam, hα3, hα4, hρ, hρ_gen, h_eft, h_unw, h_eft_gen, h_unw_gen, h_unw_gen60,
    ?_⟩
  intro c₁ c₂ hc₁ hc₂
  dsimp only
  have hα3_u : alpha3 θ θ (fun _ ↦ c₁) (fun _ ↦ c₂) = c₁ + c₂ := by
    rw [alpha3_def]
    simp only [show ∀ i : Fin 1, θ i = 0 from fun _ ↦ rfl,
      alpha3Term_zero_angle hc₁.1, alpha3Term_zero_angle hc₂.1]
    rw [finMaxNonneg_fin_one _ hc₁.1, finMaxNonneg_fin_one _ hc₂.1]
  have hα4_u : alpha4 θ θ (fun _ ↦ c₁) (fun _ ↦ c₂)
      (fun _ : Fin (2 - 1) ↦ c₁) (fun _ : Fin (2 - 1) ↦ c₂) =
      (1 - c₁) + (1 - c₂) := by
    rw [alpha4_def, dMax_def, dMax_def, d1_def, d1_def]
    simp only [show ∀ i : Fin 1, θ i = 0 from fun _ ↦ rfl,
      d1Term_zero_angle hc₁.1, d1Term_zero_angle hc₂.1,
      finMaxNonneg_fin_one (fun _ : Fin 1 ↦ (0 : ℝ)) le_rfl, d2_fin_one,
      max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hc₁.2), abs_of_nonpos (sub_nonpos.mpr hc₂.2), neg_sub]
  refine ⟨multiWeightRIPBound_strictAnti hρ_nn ?_, multiWeightRIPBound_strictAnti hρ_gen_nn ?_⟩
  · rw [hρ, ripRatio_def, hα3_u, hα4_u]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have hsq : (0 : ℝ) ≤ 2 * (c₁ + c₂ - 1) ^ 2 := by positivity
    linarith
  · rw [hρ_gen, ripRatioGeneral_def, hα3_u, hα4_u]
    refine Real.sqrt_lt_sqrt (by norm_num) ?_
    have hsq_gen : (0 : ℝ) ≤ 6 * (c₁ + c₂ - 4 / 3) ^ 2 := by positivity
    push_cast
    linarith

private lemma cos_sq_pi_div_six : Real.cos (Real.pi / 6) ^ 2 = 3 / 4 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Real.cos_pi_div_six, div_pow]
  linarith

private lemma sin_sq_pi_div_six : Real.sin (Real.pi / 6) ^ 2 = 1 / 4 := by
  rw [Real.sin_pi_div_six]
  norm_num

private lemma alpha3Term_three_quarters_pi_div_six :
    alpha3Term (3 / 4) (Real.pi / 6) ^ 2 = 499 / 688 := by
  rw [alpha3Term_def, cos_sq_pi_div_six, sin_sq_pi_div_six]
  have hd : (3 / 4 : ℝ) ^ 2 * (3 / 4) + 1 / 4 ≠ 0 := by norm_num
  simp only [hd, ↓reduceIte]
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private lemma d1Term_three_quarters_pi_div_six_lt :
    d1Term (3 / 4) (Real.pi / 6) < 1 / 16 := by
  rw [d1Term_def, cos_sq_pi_div_six, sin_sq_pi_div_six]
  have hd : (3 / 4 : ℝ) ^ 2 * (3 / 4) + 1 / 4 ≠ 0 := by norm_num
  simp only [hd, ↓reduceIte]
  have hden : (3 / 4 : ℝ) ^ 2 * (3 / 4) + 1 / 4 = 43 / 64 := by norm_num
  have hsq64 : Real.sqrt (43 / 64) = Real.sqrt 43 / 8 := by
    rw [Real.sqrt_div (by norm_num),
      show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hden, hsq64]
  have hsqrt_pos : 0 < Real.sqrt 43 := by positivity
  have hsqrt_lt : Real.sqrt 43 < 656 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinv_gt : (100 : ℝ) / 656 < 1 / Real.sqrt 43 := by
    have h := one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt
    linarith
  have h12 : (1200 : ℝ) / 656 < 12 / Real.sqrt 43 := by
    have hmul := mul_lt_mul_of_pos_left hinv_gt (by norm_num : (0 : ℝ) < 12)
    rw [show (12 : ℝ) * (1 / Real.sqrt 43) = 12 / Real.sqrt 43 by ring] at hmul
    linarith
  have h43 : Real.sqrt 43 ^ 2 = 43 := Real.sq_sqrt (by norm_num)
  have hexp : ((3 / 4 : ℝ) / (Real.sqrt 43 / 8) - 1) ^ 2 +
      (1 - (3 / 4 : ℝ) ^ 2) ^ 2 * (3 / 4) * (1 / 4) / (43 / 64) =
      5203 / 2752 - 12 / Real.sqrt 43 := by
    field_simp [hsqrt_pos.ne']
    nlinarith [h43]
  rw [hexp]
  linarith

/-- **Remark 4 (nonzero principal angles)** (`multiweight_main.tex`, L370–372): at `r = 1, r' = 2`
and nonzero angles `\theta_u = \theta_v = ![\pi / 6]`, the non-uniform weights
`\lambda = \gamma = ![3/4, 1]` (`0 < \lambda(0) < \lambda(1)`) yield a `multiWeightRIPBound`
strictly larger (weaker) than the uniform weight baseline `c_1 = c_2 = 3/4` and the unweighted
baseline `c_1 = c_2 = 1`, under both `ripRatio` (`\hat{r} = 30 r`) and `ripRatioGeneral 1 2 60`
(`\hat{r} = 30 r'`). -/
theorem remark4_nonuniform_nonzero_angle_strict_lt_unweighted :
    let θ : Fin 1 → ℝ := fun _ ↦ Real.pi / 6
    let lam_nu : Fin 2 → ℝ := ![3 / 4, 1]
    let lam1_nu : Fin 1 → ℝ := splitWeights1 (by omega : 1 ≤ 2) lam_nu
    let lam2_nu : Fin (2 - 1) → ℝ := splitWeights2 1 lam_nu
    let α₃_nu := alpha3 θ θ lam1_nu lam1_nu
    let α₄_nu := alpha4 θ θ lam1_nu lam1_nu lam2_nu lam2_nu
    let ρ_nu := ripRatio α₃_nu α₄_nu
    let ρ_gen_nu := ripRatioGeneral 1 2 60 α₃_nu α₄_nu
    let u1 : Fin 1 → ℝ := fun _ ↦ 3 / 4
    let u2 : Fin (2 - 1) → ℝ := fun _ ↦ 3 / 4
    let α₃_unif := alpha3 θ θ u1 u1
    let α₄_unif := alpha4 θ θ u1 u1 u2 u2
    let ρ_unif := ripRatio α₃_unif α₄_unif
    let ρ_gen_unif := ripRatioGeneral 1 2 60 α₃_unif α₄_unif
    (∀ j, lam_nu j ∈ Set.Icc 0 1) ∧ lam_nu 0 < lam_nu 1 ∧
      multiWeightRIPBound ρ_unif < multiWeightRIPBound ρ_nu ∧
      multiWeightRIPBound (ripRatio 2 0) < multiWeightRIPBound ρ_nu ∧
      multiWeightRIPBound ρ_gen_unif < multiWeightRIPBound ρ_gen_nu ∧
      multiWeightRIPBound (ripRatioGeneral 1 2 60 2 0) < multiWeightRIPBound ρ_gen_nu ∧
      multiWeightRIPBound (ripRatio 2 0) < multiWeightRIPBound ρ_gen_nu := by
  intro θ lam_nu lam1_nu lam2_nu α₃_nu α₄_nu ρ_nu ρ_gen_nu u1 u2 α₃_unif α₄_unif ρ_unif ρ_gen_unif
  have hmem : ∀ j : Fin 2, lam_nu j ∈ Set.Icc 0 1 := fun j ↦ by
    fin_cases j <;> simp [lam_nu]; norm_num
  have hlt_lam : lam_nu 0 < lam_nu 1 := by simp [lam_nu]; norm_num
  have hlam1_eq : lam1_nu = u1 := by
    ext i; fin_cases i; simp [lam1_nu, splitWeights1_apply, lam_nu, u1]
  have hlam2_val : ∀ k : Fin (2 - 1), lam2_nu k = 1 := fun k ↦ by
    fin_cases k; simp [lam2_nu, splitWeights2_apply, lam_nu]
  have hd1_val : d1 θ u1 = d1Term (3 / 4) (Real.pi / 6) := by
    rw [d1_def]
    exact finMaxNonneg_fin_one _ (d1Term_nonneg _ _)
  have hd1_lt : d1 θ u1 < 1 / 16 := by rw [hd1_val]; exact d1Term_three_quarters_pi_div_six_lt
  have hd2_nu : d2 lam2_nu = 0 := by
    rw [d2_def, finMaxNonneg_fin_one _ (sq_nonneg _), hlam2_val]
    norm_num
  have hd2_unif : d2 u2 = 1 / 16 := by
    rw [d2_def, finMaxNonneg_fin_one _ (sq_nonneg _)]
    norm_num [u2]
  have hα4_nu : α₄_nu = 2 * Real.sqrt (d1 θ u1) := by
    have hd1_nn : 0 ≤ d1 θ u1 := by rw [d1_def]; exact finMaxNonneg_nonneg _
    dsimp [α₄_nu]
    rw [alpha4_def, hlam1_eq, dMax_def, hd2_nu, max_eq_left hd1_nn]
    ring
  have hs16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one,
      show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hα4_unif : α₄_unif = 1 / 2 := by
    dsimp [α₄_unif]
    rw [alpha4_def, dMax_def, hd2_unif, max_eq_right hd1_lt.le, hs16]
    norm_num
  have hα4_nu_lt : α₄_nu < 1 / 2 := by
    rw [hα4_nu]
    have hd1_nn : 0 ≤ d1 θ u1 := by rw [d1_def]; exact finMaxNonneg_nonneg _
    have hsq : Real.sqrt (d1 θ u1) < Real.sqrt (1 / 16) := Real.sqrt_lt_sqrt hd1_nn hd1_lt
    linarith [hs16]
  have hα4_nu_nn : 0 ≤ α₄_nu := alpha4_nonneg _ _ _ _ _ _
  have hα3_eq : α₃_unif = 2 * alpha3Term (3 / 4) (Real.pi / 6) := by
    dsimp [α₃_unif]
    rw [alpha3_def]
    have hfin : finMaxNonneg (fun i : Fin 1 ↦ alpha3Term (u1 i) (θ i)) =
        alpha3Term (3 / 4) (Real.pi / 6) :=
      finMaxNonneg_fin_one _ (alpha3Term_nonneg _ _)
    rw [hfin]
    ring
  have hα3_nu_eq : α₃_nu = α₃_unif := by dsimp [α₃_nu, α₃_unif]; rw [hlam1_eq]
  have hα3_sq : α₃_unif ^ 2 = 499 / 172 := by
    rw [hα3_eq, mul_pow, alpha3Term_three_quarters_pi_div_six]
    norm_num
  have hα4_nu_sq : α₄_nu ^ 2 < 1 / 4 := by
    have hpow := pow_lt_pow_left₀ hα4_nu_lt hα4_nu_nn two_ne_zero
    linarith
  have hρ_nu_nn : 0 ≤ ρ_nu := by dsimp [ρ_nu]; rw [ripRatio_def]; exact Real.sqrt_nonneg _
  have hρ_gen_nu_nn : 0 ≤ ρ_gen_nu := by
    dsimp [ρ_gen_nu]; rw [ripRatioGeneral_def]; exact Real.sqrt_nonneg _
  have hlt_unif : multiWeightRIPBound ρ_unif < multiWeightRIPBound ρ_nu := by
    refine multiWeightRIPBound_strictAnti hρ_nu_nn ?_
    dsimp [ρ_nu, ρ_unif]
    rw [ripRatio_def, ripRatio_def, hα3_nu_eq, hα4_unif]
    refine Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right ?_ (by norm_num))
    linarith
  have hlt_unw : multiWeightRIPBound (ripRatio 2 0) < multiWeightRIPBound ρ_nu := by
    refine multiWeightRIPBound_strictAnti hρ_nu_nn ?_
    dsimp [ρ_nu]
    rw [ripRatio_def, ripRatio_def, hα3_nu_eq]
    refine Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right ?_ (by norm_num))
    linarith [hα3_sq]
  have hlt_gen_unif : multiWeightRIPBound ρ_gen_unif < multiWeightRIPBound ρ_gen_nu := by
    refine multiWeightRIPBound_strictAnti hρ_gen_nu_nn ?_
    dsimp [ρ_gen_nu, ρ_gen_unif]
    rw [ripRatioGeneral_def, ripRatioGeneral_def, hα3_nu_eq, hα4_unif]
    refine Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right ?_ (by norm_num))
    push_cast
    linarith
  have hlt_gen_unw60 :
      multiWeightRIPBound (ripRatioGeneral 1 2 60 2 0) < multiWeightRIPBound ρ_gen_nu := by
    refine multiWeightRIPBound_strictAnti hρ_gen_nu_nn ?_
    dsimp [ρ_gen_nu]
    rw [ripRatioGeneral_def, ripRatioGeneral_def, hα3_nu_eq]
    refine Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right ?_ (by norm_num))
    push_cast
    linarith [hα3_sq]
  have hlt_gen_unw : multiWeightRIPBound (ripRatio 2 0) < multiWeightRIPBound ρ_gen_nu := by
    refine multiWeightRIPBound_strictAnti hρ_gen_nu_nn ?_
    dsimp [ρ_gen_nu]
    rw [ripRatioGeneral_def, ripRatio_def]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [hα3_nu_eq]
    push_cast
    linarith [hα3_sq]
  exact ⟨hmem, hlt_lam, hlt_unif, hlt_unw, hlt_gen_unif, hlt_gen_unw60, hlt_gen_unw⟩

end Remark4StrictSeparation

end Papers.arxiv_2005_10878

end
