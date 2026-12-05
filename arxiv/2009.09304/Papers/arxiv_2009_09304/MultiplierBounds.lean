module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import Papers.arxiv_2009_09304.EstimatorDefs

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Bounds on the Multiplier Term (Independent, Bounded, and Sub-Gaussian Noise)

This module formalizes the population covariate second-moment matrix, effective dimension,
operator-convex Jensen bound for empirical leverage sums, and the distributional upper bounds on the
expected leverage-weighted noise multiplier term from Section 2.4 (Examples 2.4–2.7) of Vaškevičius
and Zhivotovskiy, *Suboptimality of constrained least squares and improvements via non-linear
predictors* (`arXiv:2009.09304v2`, *Bernoulli* 29(1), 2023) in Lean 4 under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_09304.popSecondMoment`,
  `Papers.arxiv_2009_09304.inner_toEuclideanLin_popSecondMoment`,
  `Papers.arxiv_2009_09304.posSemidef_popSecondMoment`,
  `Papers.arxiv_2009_09304.posDef_popSecondMoment_iff_isUnit`: population covariate second-moment
  matrix $\Sigma = \mathbb{E}[X X^{\mathsf{T}}]$, quadratic-form identity, positive
  semidefiniteness, and equivalence between positive definiteness and full rank (`IsUnit`).
- `Papers.arxiv_2009_09304.effectiveDim`,
  `Papers.arxiv_2009_09304.effectiveDim_nonneg`,
  `Papers.arxiv_2009_09304.effectiveDim_le_dim`,
  `Papers.arxiv_2009_09304.integral_sum_empiricalLeverage_le_effectiveDim`: population effective
  dimension $\mathrm{Tr}((\Sigma + (\lambda / n) I_d)^{-1} \Sigma) \in [0, d]$ and operator-convex
  Jensen upper bound $\mathbb{E}[\mathrm{Tr}(\widehat{\Sigma}_\lambda^{-1} \widehat{\Sigma}_0)] \le
  \mathrm{Tr}((\Sigma + (\lambda / n) I_d)^{-1} \Sigma)$.
- `Papers.arxiv_2009_09304.multiplierTerm_eq_of_indepFun_noise`,
  `Papers.arxiv_2009_09304.multiplierTerm_le_effectiveDim_of_indepFun_noise`,
  `Papers.arxiv_2009_09304.multiplierTerm_le_dim_mul_risk_of_indepFun_noise`: exact factorization
  and effective-dimension bound under covariate-independent noise $\xi \perp X$.
- `Papers.arxiv_2009_09304.multiplierTerm_le_eLpNorm_top_mul_trace`,
  `Papers.arxiv_2009_09304.multiplierTerm_le_eLpNorm_top_mul_effectiveDim`,
  `Papers.arxiv_2009_09304.multiplierTerm_le_dim_mul_eLpNorm_top`: $L_\infty$-bounded noise
  multiplier bounds via $\|\xi\|_{L_\infty}^2$ and effective dimension.
- `Papers.arxiv_2009_09304.multiplierTerm_le_dim_mul_expect_max_noise_sq`: expected maximum
  squared noise bound $d \, \mathbb{E}[\max_i \xi_i^2] / n$.
- `Papers.arxiv_2009_09304.subgaussianPsi2Norm_eq_orliczPsiNorm`,
  `Papers.arxiv_2009_09304.expect_iSup_sq_le_orliczPsiNorm_two`,
  `Papers.arxiv_2009_09304.multiplierTerm_le_of_subgaussian_noise_log_two_mul`,
  `Papers.arxiv_2009_09304.multiplierTerm_le_of_subgaussian_noise`,
  `Papers.arxiv_2009_09304.not_subgaussian_multiplier_log_at_one`: exact identity between
  `ProbabilityTheory.orliczPsiNorm 2` and $\inf \{c > 0 : \mathbb{E}\exp(Z^2 / c^2) \le 2\}$,
  Pisier's sub-Gaussian maximum bound, sub-Gaussian multiplier bounds with $\log(2 n)$ for all
  $n \ge 1$ and $\log n$ for $n \ge 2$, and sharpness witness at $n = 1$.

## Source correspondence

- Section 2.4:
  - Example 2.4: `popSecondMoment`, `effectiveDim`,
    `integral_sum_empiricalLeverage_le_effectiveDim`, `multiplierTerm_eq_of_indepFun_noise`,
    `multiplierTerm_le_effectiveDim_of_indepFun_noise`,
    `multiplierTerm_le_dim_mul_risk_of_indepFun_noise`.
  - Example 2.5: `multiplierTerm_le_ae_bound_mul_trace`,
    `multiplierTerm_le_eLpNorm_top_mul_trace`,
    `multiplierTerm_le_eLpNorm_top_mul_effectiveDim`,
    `multiplierTerm_le_dim_mul_eLpNorm_top`.
  - Example 2.6 (Equation (15)): `iSup_fin_eq_sup'`,
    `multiplierTerm_le_dim_mul_expect_max_noise_sq`.
  - Example 2.7: `subgaussianPsi2Norm_eq_orliczPsiNorm`,
    `expect_iSup_sq_le_orliczPsiNorm_two`,
    `multiplierTerm_le_of_subgaussian_noise_log_two_mul`,
    `multiplierTerm_le_of_subgaussian_noise`, `not_subgaussian_multiplier_log_at_one`.

## Formalization notes

- In `arXiv:2009.09304v2`, Section 2.4, Example 2.7, the sub-Gaussian multiplier bound is written
  as $\lesssim d R(\omega^*_b) \log n / n$ without restricting to $n \ge 2$. At $n = 1$,
  $\log 1 = 0$, whereas a Rademacher response law on $\mathbb{R}^1 \times \mathbb{R}$ satisfies all
  hypotheses with `multiplierTerm = 1 / 2 > 0` (`not_subgaussian_multiplier_log_at_one`). Using
  $\log(2 n)$ holds for all $n \ge 1$ (`multiplierTerm_le_of_subgaussian_noise_log_two_mul`), and
  $\log n$ holds for all $n \ge 2$ (`multiplierTerm_le_of_subgaussian_noise`); see `README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2009_09304

/-! ### 1. Population Second Moment, Effective Dimension, and Matrix-Inverse Jensen Bound -/

/-- Population covariate second-moment matrix `Σ = 𝔼[X Xᵀ]` on `EuclideanSpace ℝ (Fin d)` with
entries `(popSecondMoment P) j k = ∫ z, z.1 j * z.1 k ∂P`. -/
def popSecondMoment {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k ↦ ∫ z, z.1.ofLp j * z.1.ofLp k ∂P

/-- Definitional expansion of `popSecondMoment`. -/
theorem popSecondMoment_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    popSecondMoment P = Matrix.of fun j k ↦ ∫ z, z.1.ofLp j * z.1.ofLp k ∂P := rfl

/-- Entrywise evaluation of `popSecondMoment`. -/
@[simp, grind =]
theorem popSecondMoment_apply {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (j k : Fin d) :
    popSecondMoment P j k = ∫ z, z.1.ofLp j * z.1.ofLp k ∂P := rfl

/-- Symmetry of `popSecondMoment P`. -/
theorem isSymm_popSecondMoment {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    (popSecondMoment P).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, popSecondMoment_apply]
  exact integral_congr_ae (ae_of_all _ fun z ↦ mul_comm (z.1.ofLp k) (z.1.ofLp j))

/-- Hermitian symmetry of `popSecondMoment P`. -/
theorem isHermitian_popSecondMoment {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    (popSecondMoment P).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_popSecondMoment P)

private lemma integrable_coord_mul_of_memLp {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P) (j k : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1.ofLp j * z.1.ofLp k) P := by
  have hproj : ∀ l : Fin d, MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.1.ofLp l) 2 P :=
    fun l ↦ (EuclideanSpace.proj (𝕜 := ℝ) l).comp_memLp' hX
  exact (hproj j).integrable_mul (hproj k)

/-- Quadratic-form identity `⟪v, (popSecondMoment P) v⟫ = ∫ ⟪z.1, v⟫^2 dP` under
`MemLp Prod.fst 2 P`. -/
theorem inner_toEuclideanLin_popSecondMoment {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (popSecondMoment P).toEuclideanLin v⟫_ℝ = ∫ z, ⟪z.1, v⟫_ℝ ^ 2 ∂P := by
  have hexp : ∀ z : EuclideanSpace ℝ (Fin d) × ℝ,
      ⟪z.1, v⟫_ℝ ^ 2 = ∑ j : Fin d, ∑ k : Fin d, v.ofLp j * v.ofLp k * (z.1.ofLp j * z.1.ofLp k) :=
    fun z ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_coord_mul_of_memLp hX j k).const_mul _]
  have hinner : ⟪v, (popSecondMoment P).toEuclideanLin v⟫_ℝ =
      ∑ j : Fin d, ∑ k : Fin d, v.ofLp j * v.ofLp k * popSecondMoment P j k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hinner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_coord_mul_of_memLp hX j k).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) :
    star x ⬝ᵥ (M *ᵥ x) = ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Positive semidefiniteness of `popSecondMoment P` under `MemLp Prod.fst 2 P`. -/
theorem posSemidef_popSecondMoment {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) : (popSecondMoment P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_popSecondMoment P) fun x ↦ ?_
  rw [dotProduct_mulVec_eq_inner_toEuclideanLin, inner_toEuclideanLin_popSecondMoment hX]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Under `MemLp Prod.fst 2 P`, `popSecondMoment P` is positive definite if and only if it is
invertible (`IsUnit`, i.e., of full rank). -/
theorem posDef_popSecondMoment_iff_isUnit {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) :
    (popSecondMoment P).PosDef ↔ IsUnit (popSecondMoment P) := by
  refine ⟨Matrix.PosDef.isUnit, fun hu ↦ ?_⟩
  rw [(posSemidef_popSecondMoment hX).posDef_iff_mulVec_injective]
  exact Matrix.mulVec_injective_of_isUnit hu

/-- Population effective dimension `Tr((Σ + (λ / n) I_d)⁻¹ Σ)` associated with `P`, sample size
`n`, and ridge parameter `lam`. -/
def effectiveDim {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (n : ℕ) (lam : ℝ) : ℝ :=
  ((popSecondMoment P + (lam / (n : ℝ)) • 1)⁻¹ * popSecondMoment P).trace

/-- Definitional expansion of `effectiveDim`. -/
theorem effectiveDim_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (n : ℕ) (lam : ℝ) :
    effectiveDim P n lam =
      ((popSecondMoment P + (lam / (n : ℝ)) • 1)⁻¹ * popSecondMoment P).trace := rfl

private lemma effectiveDim_eq_dim_sub_trace_inv {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam)
    (hX : MemLp Prod.fst 2 P) :
    effectiveDim P n lam =
      (d : ℝ) - lam * ((lam • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (n : ℝ) • popSecondMoment P)⁻¹).trace := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set Mbar : Matrix (Fin d) (Fin d) ℝ :=
    lam • (1 : Matrix (Fin d) (Fin d) ℝ) + (n : ℝ) • popSecondMoment P
  have hMbar_pd : Mbar.PosDef :=
    (Matrix.PosDef.one.smul hlam).add_posSemidef
      ((posSemidef_popSecondMoment hX).smul hn_pos.le)
  have hMbar_det : IsUnit Mbar.det := (isUnit_iff_isUnit_det _).mp hMbar_pd.isUnit
  have hscale : popSecondMoment P + (lam / (n : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (n : ℝ)⁻¹ • Mbar := by
    dsimp only [Mbar]
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hn_ne, one_smul, add_comm, div_eq_inv_mul]
  have hinv_scale : ((n : ℝ)⁻¹ • Mbar)⁻¹ = (n : ℝ) • Mbar⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hn_ne, one_smul, Matrix.nonsing_inv_mul _ hMbar_det]
  have hprod : ((n : ℝ) • Mbar⁻¹) * popSecondMoment P = 1 - lam • Mbar⁻¹ := by
    have hnsig : (n : ℝ) • popSecondMoment P = Mbar - lam • 1 := by
      dsimp only [Mbar]; abel
    calc ((n : ℝ) • Mbar⁻¹) * popSecondMoment P
        = Mbar⁻¹ * ((n : ℝ) • popSecondMoment P) := by rw [smul_mul_assoc, mul_smul_comm]
      _ = Mbar⁻¹ * (Mbar - lam • 1) := by rw [hnsig]
      _ = 1 - lam • Mbar⁻¹ := by
          rw [Matrix.mul_sub, Matrix.nonsing_inv_mul _ hMbar_det, Matrix.mul_smul, Matrix.mul_one]
  rw [effectiveDim_def, hscale, hinv_scale, hprod, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, Matrix.trace_smul, smul_eq_mul]

/-- The population effective dimension `effectiveDim P n lam` is bounded above by `d` whenever
`0 < n`, `0 < lam`, and `MemLp Prod.fst 2 P`. -/
theorem effectiveDim_le_dim {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam) (hX : MemLp Prod.fst 2 P) :
    effectiveDim P n lam ≤ d := by
  rw [effectiveDim_eq_dim_sub_trace_inv hn hlam hX]
  have hpd : (lam • (1 : Matrix (Fin d) (Fin d) ℝ) + (n : ℝ) • popSecondMoment P).PosDef :=
    (Matrix.PosDef.one.smul hlam).add_posSemidef
      ((posSemidef_popSecondMoment hX).smul (Nat.cast_nonneg n))
  have htr : 0 ≤ ((lam • (1 : Matrix (Fin d) (Fin d) ℝ) +
      (n : ℝ) • popSecondMoment P)⁻¹).trace := hpd.inv.posSemidef.trace_nonneg
  nlinarith

/-- Nonnegativity of `effectiveDim P n lam` whenever `0 < n`, `0 < lam`, and
`MemLp Prod.fst 2 P`. -/
theorem effectiveDim_nonneg {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam) (hX : MemLp Prod.fst 2 P) :
    0 ≤ effectiveDim P n lam := by
  rw [effectiveDim_eq_dim_sub_trace_inv hn hlam hX]
  set Mbar : Matrix (Fin d) (Fin d) ℝ :=
    lam • (1 : Matrix (Fin d) (Fin d) ℝ) + (n : ℝ) • popSecondMoment P
  have hle : lam • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ Mbar := by
    rw [Matrix.le_iff]; dsimp only [Mbar]; rw [add_sub_cancel_left]
    exact (posSemidef_popSecondMoment hX).smul (Nat.cast_nonneg n)
  have hinv_le := inv_le_inv_of_posDef_le (Matrix.PosDef.one.smul hlam) hle
  have hinv_one : (lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
      lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hlam.ne', one_smul, Matrix.mul_one]
  have htr_diff : 0 ≤ ((lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ - Mbar⁻¹).trace :=
    (Matrix.le_iff.mp hinv_le).trace_nonneg
  rw [Matrix.trace_sub, hinv_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul] at htr_diff
  have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp htr_diff) hlam.le
  rwa [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul, ← sub_nonneg] at hmul

private lemma two_inner_sub_quad_le_inv_quad {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x y : EuclideanSpace ℝ (Fin d)) :
    2 * ⟪x, y⟫_ℝ - ⟪x, A.toEuclideanLin x⟫_ℝ ≤ ⟪y, A⁻¹.toEuclideanLin y⟫_ℝ := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det _).mp hA.isUnit
  let w : EuclideanSpace ℝ (Fin d) := A.toEuclideanLin x - y
  have hnn : 0 ≤ ⟪w, A⁻¹.toEuclideanLin w⟫_ℝ := by
    have heq := dotProduct_mulVec_eq_inner_toEuclideanLin A⁻¹ w.ofLp
    rw [WithLp.toLp_ofLp] at heq
    exact heq ▸ hA.inv.posSemidef.dotProduct_mulVec_nonneg w.ofLp
  have hinv_Ax : A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdet,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hA_invy : A.toEuclideanLin (A⁻¹.toEuclideanLin y) = y := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hdet,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hcross : ⟪A.toEuclideanLin x, A⁻¹.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hA.isHermitian.eq, hA_invy]
  have hsymm_x : ⟪A.toEuclideanLin x, x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ := by
    rw [real_inner_comm]
  dsimp only [w] at hnn
  rw [map_sub, hinv_Ax, inner_sub_left, inner_sub_right, inner_sub_right, hsymm_x, hcross,
    real_inner_comm y x] at hnn
  linarith [real_inner_comm x y]

private lemma trace_eq_sum_inner_single {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    B.trace = ∑ j : Fin d,
      ⟪EuclideanSpace.single j (1 : ℝ), B.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.diag, EuclideanSpace.inner_single_left, Matrix.toLpLin_apply]

private lemma measurable_inv_unnormRegGram_X {d n : ℕ} (lam : ℝ) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (unnormRegGram X lam)⁻¹) := by
  have hgram : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ unnormRegGram X lam) := by
    refine Measurable.of_eval_matrix _ fun a b ↦ ?_
    have hfun : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ unnormRegGram X lam a b) =
        fun X ↦ (if a = b then lam else 0) + ∑ k : Fin n, (X k).ofLp a * (X k).ofLp b := by
      ext X
      rw [unnormRegGram_def]
      simp [Matrix.one_apply, Matrix.sum_apply, outerProd_apply]
    rw [hfun]
    refine Measurable.const_add (Finset.measurable_sum Finset.univ fun k _ ↦ ?_) _
    have hof : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (X k).ofLp) :=
      (WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp (measurable_pi_apply k)
    exact ((measurable_pi_apply a).comp hof).mul ((measurable_pi_apply b).comp hof)
  have hinv : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M⁻¹) := by
    have hinv_eq : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M⁻¹) =
        fun M ↦ (M.det)⁻¹ • M.adjugate := by
      ext M a b; simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [hinv_eq]
    exact (continuous_id.matrix_det).measurable.inv.smul
      (continuous_id.matrix_adjugate).measurable
  exact hinv.comp hgram

private lemma measurable_inv_unnormRegGram_sample {d n : ℕ} (lam : ℝ) :
    Measurable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (unnormRegGram (fun k ↦ (s k).1) lam)⁻¹) :=
  (measurable_inv_unnormRegGram_X lam).comp
    (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k))

private lemma measurable_empiricalLeverage_X {d n : ℕ} (lam : ℝ) (i : Fin n) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ empiricalLeverage X lam i) := by
  have hM := measurable_inv_unnormRegGram_X (d := d) (n := n) lam
  have heq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ empiricalLeverage X lam i) =
      fun X ↦ ∑ j : Fin d, ∑ k : Fin d,
        (X i).ofLp j * ((unnormRegGram X lam)⁻¹ j k) * (X i).ofLp k := by
    ext X
    rw [empiricalLeverage_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦
    Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hcoord : ∀ a : Fin d,
      Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ (X i).ofLp a) := fun a ↦
    (measurable_pi_apply a).comp
      ((WithLp.measurable_ofLp 2 (Fin d → ℝ)).comp (measurable_pi_apply i))
  exact ((hcoord j).mul hM.eval_matrix).mul (hcoord k)

private lemma integrable_sum_empiricalLeverage {d n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∑ i : Fin n, empiricalLeverage (fun k ↦ (s k).1) lam i)
      (Measure.pi fun _ : Fin n ↦ P) := by
  have hmeas : Measurable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∑ i : Fin n, empiricalLeverage (fun k ↦ (s k).1) lam i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_empiricalLeverage_X lam i).comp
        (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (d : ℝ) (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ empiricalLeverage_nonneg _ hlam.le i)]
  exact sum_empiricalLeverage_le _ hlam

/-- **Expected Sample Effective Dimension Bound (Jensen's Inequality)**: for
`[IsProbabilityMeasure P]`, `0 < n`, `0 < lam`, and `MemLp Prod.fst 2 P`, the expected sum of
empirical leverage scores `𝔼[∑ i, X_iᵀ (n Σ̂_λ)⁻¹ X_i] = 𝔼[Tr(Σ̂_λ⁻¹ Σ̂_0)]` is at most
`effectiveDim P n lam`. -/
theorem integral_sum_empiricalLeverage_le_effectiveDim {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam) (hX : MemLp Prod.fst 2 P) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        ∑ i : Fin n, empiricalLeverage (fun k ↦ (s k).1) lam i
        ∂(Measure.pi fun _ : Fin n ↦ P)) ≤ effectiveDim P n lam := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  let M : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun s ↦ unnormRegGram (fun k ↦ (s k).1) lam
  set Mbar : Matrix (Fin d) (Fin d) ℝ :=
    lam • (1 : Matrix (Fin d) (Fin d) ℝ) + (n : ℝ) • popSecondMoment P
  have hMbar_pd : Mbar.PosDef :=
    (Matrix.PosDef.one.smul hlam).add_posSemidef
      ((posSemidef_popSecondMoment hX).smul (Nat.cast_nonneg n))
  have hMbar_det : IsUnit Mbar.det := (isUnit_iff_isUnit_det _).mp hMbar_pd.isUnit
  have hMinv_meas : Measurable (fun s ↦ (M s)⁻¹) := measurable_inv_unnormRegGram_sample lam
  have hint_inv_quad : ∀ y : EuclideanSpace ℝ (Fin d),
      Integrable (fun s ↦ ⟪y, (M s)⁻¹.toEuclideanLin y⟫_ℝ) μn := fun y ↦ by
    have hmeas_y : Measurable (fun s ↦ ⟪y, (M s)⁻¹.toEuclideanLin y⟫_ℝ) := by
      have heq : (fun s ↦ ⟪y, (M s)⁻¹.toEuclideanLin y⟫_ℝ) =
          fun s ↦ ∑ j : Fin d, ∑ k : Fin d, y.ofLp j * ((M s)⁻¹ j k) * y.ofLp k := by
        ext s
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum Finset.univ fun k _ ↦
          (measurable_const.mul hMinv_meas.eval_matrix).mul measurable_const
    refine Integrable.of_bound hmeas_y.aestronglyMeasurable (lam⁻¹ * ‖y‖ ^ 2)
      (Eventually.of_forall fun s ↦ ?_)
    have hnn : 0 ≤ ⟪y, (M s)⁻¹.toEuclideanLin y⟫_ℝ := by
      have heq := dotProduct_mulVec_eq_inner_toEuclideanLin (M s)⁻¹ y.ofLp
      rw [WithLp.toLp_ofLp] at heq
      exact heq ▸ (posDef_unnormRegGram _ hlam).inv.posSemidef.dotProduct_mulVec_nonneg y.ofLp
    have hle := inner_inv_le_of_posDef_le (Matrix.PosDef.one.smul hlam)
      (smul_one_le_unnormRegGram (fun k ↦ (s k).1) lam) y
    have hinv_one : (lam • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
        lam⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      refine Matrix.inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hlam.ne', one_smul, Matrix.mul_one]
    rw [hinv_one, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    rw [Real.norm_of_nonneg hnn]
    exact hle
  have hint_M_quad : ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun s ↦ ⟪x, (M s).toEuclideanLin x⟫_ℝ) μn ∧
        (∫ s, ⟪x, (M s).toEuclideanLin x⟫_ℝ ∂μn) = ⟪x, Mbar.toEuclideanLin x⟫_ℝ := fun x ↦ by
    have hexp : (fun s ↦ ⟪x, (M s).toEuclideanLin x⟫_ℝ) =
        fun s ↦ lam * ‖x‖ ^ 2 + ∑ i : Fin n, ⟪x, (s i).1⟫_ℝ ^ 2 := by
      ext s
      rw [inner_toEuclideanLin_unnormRegGram]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]
    have hint_i : ∀ i : Fin n, Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        ⟪x, (s i).1⟫_ℝ ^ 2) μn := fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable
        (integrable_inner_fst_sq hX x)
    have hval_i : ∀ i : Fin n, (∫ s, ⟪x, (s i).1⟫_ℝ ^ 2 ∂μn) =
        ⟪x, (popSecondMoment P).toEuclideanLin x⟫_ℝ := fun i ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i
      have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪x, z.1⟫_ℝ ^ 2) := by
        fun_prop
      have him := MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        hcont.measurable.aestronglyMeasurable (μ := μn)
      rw [hmp.map_eq] at him
      rw [← him, inner_toEuclideanLin_popSecondMoment hX x]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [real_inner_comm x z.1])
    have hint_all : Integrable (fun s ↦ ⟪x, (M s).toEuclideanLin x⟫_ℝ) μn := by
      rw [hexp]
      exact (integrable_const _).add (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
    refine ⟨hint_all, ?_⟩
    rw [hexp, integral_add (integrable_const _)
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i),
      integral_const, probReal_univ, one_smul,
      integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    simp_rw [hval_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [Mbar]
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hquad_jensen : ∀ y : EuclideanSpace ℝ (Fin d),
      ⟪y, Mbar⁻¹.toEuclideanLin y⟫_ℝ ≤ ∫ s, ⟪y, (M s)⁻¹.toEuclideanLin y⟫_ℝ ∂μn := fun y ↦ by
    let x : EuclideanSpace ℝ (Fin d) := Mbar⁻¹.toEuclideanLin y
    have hMx : Mbar.toEuclideanLin x = y := by
      dsimp only [x]
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hMbar_det,
        Matrix.toLpLin_one, LinearMap.id_apply]
    have hpt : ∀ s, 2 * ⟪x, y⟫_ℝ - ⟪x, (M s).toEuclideanLin x⟫_ℝ ≤
        ⟪y, (M s)⁻¹.toEuclideanLin y⟫_ℝ := fun s ↦
      two_inner_sub_quad_le_inv_quad (posDef_unnormRegGram _ hlam) x y
    have hint_lhs : Integrable (fun s ↦ 2 * ⟪x, y⟫_ℝ - ⟪x, (M s).toEuclideanLin x⟫_ℝ) μn :=
      (integrable_const _).sub (hint_M_quad x).1
    have hle := integral_mono hint_lhs (hint_inv_quad y) hpt
    rw [integral_sub (integrable_const _) (hint_M_quad x).1, integral_const, probReal_univ,
      one_smul, (hint_M_quad x).2, hMx] at hle
    have hxy : ⟪x, y⟫_ℝ = ⟪y, Mbar⁻¹.toEuclideanLin y⟫_ℝ := by
      dsimp only [x]; rw [real_inner_comm]
    linarith
  have hint_tr : Integrable (fun s ↦ ((M s)⁻¹).trace) μn := by
    simp_rw [trace_eq_sum_inner_single]
    exact integrable_finsetSum Finset.univ fun j _ ↦ hint_inv_quad _
  have htr_jensen : Mbar⁻¹.trace ≤ ∫ s, ((M s)⁻¹).trace ∂μn := by
    rw [trace_eq_sum_inner_single Mbar⁻¹]
    have hfun : (fun s ↦ ((M s)⁻¹).trace) = fun s ↦ ∑ j : Fin d,
        ⟪EuclideanSpace.single j (1 : ℝ),
          (M s)⁻¹.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
      ext s; exact trace_eq_sum_inner_single (M s)⁻¹
    rw [hfun, integral_finsetSum Finset.univ fun j _ ↦ hint_inv_quad _]
    exact Finset.sum_le_sum fun j _ ↦ hquad_jensen _
  have hlev_eq : ∀ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      ∑ i : Fin n, empiricalLeverage (fun k ↦ (s k).1) lam i =
        (d : ℝ) - lam * ((M s)⁻¹).trace := fun s ↦ by
    simp_rw [empiricalLeverage_def, sum_inner_inv_unnormRegGram_eq_trace]
    have hdet_s : IsUnit (M s).det :=
      (isUnit_iff_isUnit_det _).mp (isUnit_unnormRegGram _ hlam)
    have h0 : unnormRegGram (fun k ↦ (s k).1) 0 = M s - lam • 1 := by
      dsimp only [M]; rw [unnormRegGram_zero, unnormRegGram_def, add_sub_cancel_left]
    rw [h0, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hdet_s, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul, smul_eq_mul]
  rw [effectiveDim_eq_dim_sub_trace_inv hn hlam hX]
  have hlhs : (∫ s, ∑ i : Fin n, empiricalLeverage (fun k ↦ (s k).1) lam i ∂μn) =
      (d : ℝ) - lam * ∫ s, ((M s)⁻¹).trace ∂μn := by
    simp_rw [hlev_eq]
    rw [integral_sub (integrable_const _) (hint_tr.const_mul lam), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  rw [hlhs]
  nlinarith

/-- Normalized sample-moment trace formulation of `integral_sum_empiricalLeverage_le_effectiveDim`:
`𝔼[Tr(Σ̂_λ⁻¹ Σ̂_0)] ≤ effectiveDim P n lam`. -/
theorem integral_trace_inv_regSampleMoment_le_effectiveDim {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam) (hX : MemLp Prod.fst 2 P) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        ((regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ *
          regSampleMoment (fun k ↦ (s k).1) 0).trace
        ∂(Measure.pi fun _ : Fin n ↦ P)) ≤ effectiveDim P n lam := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpt : ∀ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      ((regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ *
        regSampleMoment (fun k ↦ (s k).1) 0).trace =
        ∑ i : Fin n, empiricalLeverage (fun k ↦ (s k).1) lam i := fun s ↦ by
    rw [inv_regSampleMoment hn, regSampleMoment_def, smul_mul_smul_comm, mul_inv_cancel₀ hn',
      one_smul, ← sum_inner_inv_unnormRegGram_eq_trace]
    rfl
  simp_rw [hpt]
  exact integral_sum_empiricalLeverage_le_effectiveDim hn hlam hX

/-! ### 2. Independent-Noise Multiplier Identity and Effective-Dimension Bound -/

private lemma measurable_noiseFunc {d : ℕ} (ωStar : EuclideanSpace ℝ (Fin d)) :
    Measurable (noiseFunc ωStar) := by
  have hcont : Continuous (noiseFunc ωStar) := by
    change Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ z.2 - ⟪ωStar, z.1⟫_ℝ)
    fun_prop
  exact hcont.measurable

private lemma indepFun_sample_noise_covariates {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {ωStar : EuclideanSpace ℝ (Fin d)} (hIndep : IndepFun (noiseFunc ωStar) Prod.fst P) :
    IndepFun (fun (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (k : Fin n) ↦ noiseFunc ωStar (s k))
      (fun (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (k : Fin n) ↦ (s k).1)
      (Measure.pi fun _ : Fin n ↦ P) := by
  let ψ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ × EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (noiseFunc ωStar z, z.1)
  have hnoise_meas : Measurable (noiseFunc ωStar) := measurable_noiseFunc ωStar
  have hψ_meas : Measurable ψ := Measurable.prodMk hnoise_meas measurable_fst
  have hψ_mp : MeasurePreserving ψ P ((P.map (noiseFunc ωStar)).prod (P.map Prod.fst)) :=
    ⟨hψ_meas, (indepFun_iff_map_prod_eq_prod_map_map hnoise_meas.aemeasurable
      measurable_fst.aemeasurable).mp hIndep⟩
  have hpi_mp : MeasurePreserving (fun (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (k : Fin n) ↦
      ψ (s k)) (Measure.pi fun _ : Fin n ↦ P)
      (Measure.pi fun _ : Fin n ↦ (P.map (noiseFunc ωStar)).prod (P.map Prod.fst)) :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ P)
      (fun _ : Fin n ↦ (P.map (noiseFunc ωStar)).prod (P.map Prod.fst)) (fun _ ↦ hψ_mp)
  have harrow_mp := MeasureTheory.measurePreserving_arrowProdEquivProdArrow
    ℝ (EuclideanSpace ℝ (Fin d)) (Fin n)
    (fun _ ↦ P.map (noiseFunc ωStar)) (fun _ ↦ P.map Prod.fst)
  have hcomp_mp := harrow_mp.comp hpi_mp
  have hX_map : (Measure.pi fun _ : Fin n ↦ P).map
      (fun (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (k : Fin n) ↦ (s k).1) =
      Measure.pi fun _ : Fin n ↦ P.map Prod.fst :=
    MeasureTheory.Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable
  have hξ_map : (Measure.pi fun _ : Fin n ↦ P).map
      (fun (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (k : Fin n) ↦ noiseFunc ωStar (s k)) =
      Measure.pi fun _ : Fin n ↦ P.map (noiseFunc ωStar) :=
    MeasureTheory.Measure.pi_map_pi fun _ ↦ hnoise_meas.aemeasurable
  have hm1 : Measurable
      (fun (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (k : Fin n) ↦ noiseFunc ωStar (s k)) :=
    measurable_pi_iff.mpr fun k ↦ hnoise_meas.comp (measurable_pi_apply k)
  have hm2 : Measurable
      (fun (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (k : Fin n) ↦ (s k).1) :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable, hξ_map, hX_map]
  exact hcomp_mp.map_eq

/-- **Independent-Noise Multiplier Factorization**: when `noiseFunc ωStar` is independent of the
covariate projection `Prod.fst` under `P` (without requiring zero-mean noise),
`multiplierTerm (n := n) P lam ωStar` factors into `(risk P ωStar / n)` times the expected trace
`𝔼[Tr(Σ̂_λ⁻¹ Σ̂_0)]`. -/
theorem multiplierTerm_eq_of_indepFun_noise {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam) {ωStar : EuclideanSpace ℝ (Fin d)}
    (hIndep : IndepFun (noiseFunc ωStar) Prod.fst P)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) :
    multiplierTerm (n := n) P lam ωStar =
      (risk P ωStar / (n : ℝ)) *
        ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          ((regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ *
            regSampleMoment (fun k ↦ (s k).1) 0).trace
          ∂(Measure.pi fun _ : Fin n ↦ P) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hInd_vec := indepFun_sample_noise_covariates (n := n) hIndep
  have hnoise_meas : Measurable (noiseFunc ωStar) := measurable_noiseFunc ωStar
  have hterm_eq : ∀ i : Fin n,
      (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun j ↦ (s j).1) lam i ∂μn) =
        risk P ωStar *
          ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
            empiricalLeverage (fun j ↦ (s j).1) lam i ∂μn := fun i ↦ by
    have hf1 : Measurable (fun ξ : Fin n → ℝ ↦ (ξ i) ^ 2) :=
      (continuous_pow 2).measurable.comp (measurable_pi_apply i)
    have hind_i : IndepFun
        (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ (noiseFunc ωStar (s i)) ^ 2)
        (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          empiricalLeverage (fun j ↦ (s j).1) lam i) μn :=
      hInd_vec.comp hf1 (measurable_empiricalLeverage_X lam i)
    have hm1 : AEStronglyMeasurable
        (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ (noiseFunc ωStar (s i)) ^ 2) μn :=
      ((continuous_pow 2).measurable.comp
        (hnoise_meas.comp (measurable_pi_apply i))).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable
        (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
          empiricalLeverage (fun j ↦ (s j).1) lam i) μn :=
      ((measurable_empiricalLeverage_X lam i).comp (measurable_pi_iff.mpr fun j ↦
        measurable_fst.comp (measurable_pi_apply j))).aestronglyMeasurable
    have hmul := hind_i.integral_fun_mul_eq_mul_integral hm1 hm2
    have hrisk_i : (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        (noiseFunc ωStar (s i)) ^ 2 ∂μn) = risk P ωStar := by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i
      have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (noiseFunc ωStar z) ^ 2) := by
        change Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (z.2 - ⟪ωStar, z.1⟫_ℝ) ^ 2)
        fun_prop
      have him := MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
        hcont.measurable.aestronglyMeasurable (μ := μn)
      rw [hmp.map_eq] at him
      exact him.symm.trans (integral_noiseFunc_sq_eq_risk P ωStar)
    rw [← hrisk_i]
    exact hmul
  have hint_lev : ∀ i : Fin n, Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      empiricalLeverage (fun j ↦ (s j).1) lam i) μn := fun i ↦ by
    have hm2 : Measurable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        empiricalLeverage (fun j ↦ (s j).1) lam i) :=
      (measurable_empiricalLeverage_X lam i).comp
        (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j))
    refine Integrable.of_bound hm2.aestronglyMeasurable 1 (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (empiricalLeverage_nonneg _ hlam.le i)]
    exact empiricalLeverage_le_one _ hlam i
  have htr_pt : ∀ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      ((regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ *
        regSampleMoment (fun k ↦ (s k).1) 0).trace =
        ∑ i : Fin n, empiricalLeverage (fun j ↦ (s j).1) lam i := fun s ↦ by
    rw [inv_regSampleMoment hn, regSampleMoment_def, smul_mul_smul_comm, mul_inv_cancel₀ hn',
      one_smul, ← sum_inner_inv_unnormRegGram_eq_trace]
    rfl
  rw [multiplierTerm_def, integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_noiseFunc_sq_mul_empiricalLeverage hX hY hlam ωStar i,
    Finset.sum_congr rfl fun i _ ↦ hterm_eq i, ← Finset.mul_sum,
    ← integral_finsetSum Finset.univ fun i _ ↦ hint_lev i]
  have htr_int : (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      ∑ i : Fin n, empiricalLeverage (fun j ↦ (s j).1) lam i ∂μn) =
      ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        ((regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ *
          regSampleMoment (fun k ↦ (s k).1) 0).trace ∂μn :=
    integral_congr_ae (ae_of_all _ fun s ↦ (htr_pt s).symm)
  rw [htr_int]; ring

/-- **Independent-Noise Effective-Dimension Bound**: under `IndepFun (noiseFunc ωStar) Prod.fst P`,
`multiplierTerm (n := n) P lam ωStar ≤ risk P ωStar * effectiveDim P n lam / n`. -/
theorem multiplierTerm_le_effectiveDim_of_indepFun_noise {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam) {ωStar : EuclideanSpace ℝ (Fin d)}
    (hIndep : IndepFun (noiseFunc ωStar) Prod.fst P)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) :
    multiplierTerm (n := n) P lam ωStar ≤ risk P ωStar * effectiveDim P n lam / (n : ℝ) := by
  rw [multiplierTerm_eq_of_indepFun_noise hn hlam hIndep hX hY]
  have hle := integral_trace_inv_regSampleMoment_le_effectiveDim hn hlam hX
  have hfac : 0 ≤ risk P ωStar / (n : ℝ) :=
    div_nonneg (risk_nonneg P ωStar) (Nat.cast_nonneg n)
  calc (risk P ωStar / (n : ℝ)) *
        ∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          ((regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ *
            regSampleMoment (fun k ↦ (s k).1) 0).trace
          ∂(Measure.pi fun _ : Fin n ↦ P)
      ≤ (risk P ωStar / (n : ℝ)) * effectiveDim P n lam :=
        mul_le_mul_of_nonneg_left hle hfac
    _ = risk P ωStar * effectiveDim P n lam / (n : ℝ) := by ring

/-- **Independent-Noise Dimension Bound**: under `IndepFun (noiseFunc ωStar) Prod.fst P`,
`multiplierTerm (n := n) P lam ωStar ≤ d * risk P ωStar / n`. -/
theorem multiplierTerm_le_dim_mul_risk_of_indepFun_noise {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    {lam : ℝ} (hlam : 0 < lam) {ωStar : EuclideanSpace ℝ (Fin d)}
    (hIndep : IndepFun (noiseFunc ωStar) Prod.fst P)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) :
    multiplierTerm (n := n) P lam ωStar ≤ (d : ℝ) * risk P ωStar / (n : ℝ) := by
  refine (multiplierTerm_le_effectiveDim_of_indepFun_noise hn hlam hIndep hX hY).trans ?_
  have hle := effectiveDim_le_dim hn hlam hX
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr_nn : 0 ≤ risk P ωStar := risk_nonneg P ωStar
  calc risk P ωStar * effectiveDim P n lam / (n : ℝ)
      ≤ risk P ωStar * (d : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hr_nn) hn_nn
    _ = (d : ℝ) * risk P ωStar / (n : ℝ) := by ring

/-! ### 3. `L_∞`-Bounded Noise Multiplier Bounds -/

/-- Under an almost-sure uniform noise bound `|noiseFunc ωStar z| ≤ M_ξ`,
`multiplierTerm (n := n) P lam ωStar` is bounded by `M_ξ^2 * 𝔼[Tr(Σ̂_λ⁻¹ Σ̂_0)] / n`. -/
theorem multiplierTerm_le_ae_bound_mul_trace {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) {lam M_ξ : ℝ}
    (hlam : 0 < lam) {ωStar : EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ᵐ z ∂P, |noiseFunc ωStar z| ≤ M_ξ) :
    multiplierTerm (n := n) P lam ωStar ≤
      M_ξ ^ 2 * (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        ((regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ *
          regSampleMoment (fun k ↦ (s k).1) 0).trace
        ∂(Measure.pi fun _ : Fin n ↦ P)) / (n : ℝ) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hint_lhs : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i) μn :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_noiseFunc_sq_mul_empiricalLeverage hX hY hlam ωStar i).const_mul _
  have hint_sum := integrable_sum_empiricalLeverage P hlam (n := n)
  have hint_rhs : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (n : ℝ)⁻¹ * (M_ξ ^ 2 * ∑ i : Fin n, empiricalLeverage (fun k ↦ (s k).1) lam i)) μn :=
    (hint_sum.const_mul (M_ξ ^ 2)).const_mul _
  have hae : ∀ᵐ s ∂μn,
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ≤
      (n : ℝ)⁻¹ * (M_ξ ^ 2 * ∑ i : Fin n, empiricalLeverage (fun k ↦ (s k).1) lam i) := by
    have hall : ∀ i : Fin n, ∀ᵐ s ∂μn, |noiseFunc ωStar (s i)| ≤ M_ξ := fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hξ
    rw [← eventually_all] at hall
    filter_upwards [hall] with s hs
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : (noiseFunc ωStar (s i)) ^ 2 ≤ M_ξ ^ 2 :=
      sq_le_sq.mpr ((hs i).trans (le_abs_self M_ξ))
    exact mul_le_mul_of_nonneg_right hsq (empiricalLeverage_nonneg _ hlam.le i)
  have htr_pt : ∀ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      ((regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ *
        regSampleMoment (fun k ↦ (s k).1) 0).trace =
        ∑ i : Fin n, empiricalLeverage (fun j ↦ (s j).1) lam i := fun s ↦ by
    rw [inv_regSampleMoment hn, regSampleMoment_def, smul_mul_smul_comm, mul_inv_cancel₀ hn',
      one_smul, ← sum_inner_inv_unnormRegGram_eq_trace]
    rfl
  rw [multiplierTerm_def]
  calc ∫ s, (n : ℝ)⁻¹ * ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ∂μn
      ≤ ∫ s, (n : ℝ)⁻¹ * (M_ξ ^ 2 * ∑ i : Fin n, empiricalLeverage (fun k ↦ (s k).1) lam i) ∂μn :=
        integral_mono_ae hint_lhs hint_rhs hae
    _ = M_ξ ^ 2 * (∫ s, ((regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ *
          regSampleMoment (fun k ↦ (s k).1) 0).trace ∂μn) / (n : ℝ) := by
        simp_rw [htr_pt, integral_const_mul]; ring

/-- **`L_∞`-Noise Multiplier Trace Bound**: when `eLpNorm (noiseFunc ωStar) ⊤ P ≠ ⊤`,
`multiplierTerm (n := n) P lam ωStar ≤ ‖ξ‖_{L_∞(P)}^2 * 𝔼[Tr(Σ̂_λ⁻¹ Σ̂_0)] / n`. -/
theorem multiplierTerm_le_eLpNorm_top_mul_trace {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) {lam : ℝ} (hlam : 0 < lam)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hξ_top : eLpNorm (noiseFunc ωStar) ⊤ P ≠ ⊤) :
    multiplierTerm (n := n) P lam ωStar ≤
      (eLpNorm (noiseFunc ωStar) ⊤ P).toReal ^ 2 *
        (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          ((regSampleMoment (fun k ↦ (s k).1) lam)⁻¹ *
            regSampleMoment (fun k ↦ (s k).1) 0).trace
          ∂(Measure.pi fun _ : Fin n ↦ P)) / (n : ℝ) := by
  have hae : ∀ᵐ z ∂P, |noiseFunc ωStar z| ≤ (eLpNorm (noiseFunc ωStar) ⊤ P).toReal := by
    have hae_enorm := ae_le_eLpNormEssSup (f := noiseFunc ωStar) (μ := P)
    rw [← eLpNorm_exponent_top] at hae_enorm
    · filter_upwards [hae_enorm] with z hz
      have h1 := ENNReal.toReal_mono hξ_top hz
      simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h1
    · exact (measurable_noiseFunc ωStar).aestronglyMeasurable
  exact multiplierTerm_le_ae_bound_mul_trace hn hX hY hlam hae

/-- **`L_∞`-Noise Effective-Dimension Bound**: when `eLpNorm (noiseFunc ωStar) ⊤ P ≠ ⊤`,
`multiplierTerm (n := n) P lam ωStar ≤ ‖ξ‖_{L_∞(P)}^2 * effectiveDim P n lam / n`. -/
theorem multiplierTerm_le_eLpNorm_top_mul_effectiveDim {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) {lam : ℝ} (hlam : 0 < lam)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hξ_top : eLpNorm (noiseFunc ωStar) ⊤ P ≠ ⊤) :
    multiplierTerm (n := n) P lam ωStar ≤
      (eLpNorm (noiseFunc ωStar) ⊤ P).toReal ^ 2 * effectiveDim P n lam / (n : ℝ) := by
  refine (multiplierTerm_le_eLpNorm_top_mul_trace hn hX hY hlam hξ_top).trans ?_
  have hle := integral_trace_inv_regSampleMoment_le_effectiveDim hn hlam hX
  have hsq : 0 ≤ (eLpNorm (noiseFunc ωStar) ⊤ P).toReal ^ 2 := sq_nonneg _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hsq) (Nat.cast_nonneg n)

/-- **`L_∞`-Noise Dimension Bound**: when `eLpNorm (noiseFunc ωStar) ⊤ P ≠ ⊤`,
`multiplierTerm (n := n) P lam ωStar ≤ d * ‖ξ‖_{L_∞(P)}^2 / n`. -/
theorem multiplierTerm_le_dim_mul_eLpNorm_top {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) {lam : ℝ} (hlam : 0 < lam)
    {ωStar : EuclideanSpace ℝ (Fin d)} (hξ_top : eLpNorm (noiseFunc ωStar) ⊤ P ≠ ⊤) :
    multiplierTerm (n := n) P lam ωStar ≤
      (d : ℝ) * (eLpNorm (noiseFunc ωStar) ⊤ P).toReal ^ 2 / (n : ℝ) := by
  refine (multiplierTerm_le_eLpNorm_top_mul_effectiveDim hn hX hY hlam hξ_top).trans ?_
  have hle := effectiveDim_le_dim hn hlam hX
  have hsq : 0 ≤ (eLpNorm (noiseFunc ωStar) ⊤ P).toReal ^ 2 := sq_nonneg _
  calc (eLpNorm (noiseFunc ωStar) ⊤ P).toReal ^ 2 * effectiveDim P n lam / (n : ℝ)
      ≤ (eLpNorm (noiseFunc ωStar) ⊤ P).toReal ^ 2 * (d : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hsq) (Nat.cast_nonneg n)
    _ = (d : ℝ) * (eLpNorm (noiseFunc ωStar) ⊤ P).toReal ^ 2 / (n : ℝ) := by ring

/-! ### 4. Expected Maximum Squared Noise Bound -/

/-- On a nonempty finite index set `0 < n`, `⨆ i : Fin n, f i` agrees with the finite supremum
`Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f`. -/
theorem iSup_fin_eq_sup' {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    (⨆ i : Fin n, f i) = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ Finset.le_sup' f (Finset.mem_univ i)
  · exact Finset.sup'_le _ _ fun i _ ↦ le_ciSup (Finite.bddAbove_range f) i

private lemma continuous_finset_sup' {α β : Type*} [TopologicalSpace α]
    {s : Finset β} (hs : s.Nonempty) {f : β → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hcont_a : Continuous (f a) := hf a (Finset.mem_insert_self a t)
      have hcont_t : Continuous (fun x ↦ t.sup' ht (fun i ↦ f i x)) :=
        ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by
        ext x; exact Finset.sup'_insert (H := ht) (f := fun i ↦ f i x)
      rw [heq]
      exact hcont_a.max hcont_t

private lemma measurable_finset_sup' {α β : Type*} [MeasurableSpace α]
    {s : Finset β} (hs : s.Nonempty) {f : β → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_singleton_self a)
    · have hma : Measurable (f a) := hf a (Finset.mem_insert_self a t)
      have hmt : Measurable (fun x ↦ t.sup' ht (fun i ↦ f i x)) :=
        ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by
        ext x; exact Finset.sup'_insert (H := ht) (f := fun i ↦ f i x)
      rw [heq]
      exact hma.max hmt

private lemma integrable_sup'_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : ℕ} (hn : 0 < n) {f : Fin n → α → ℝ}
    (hint : ∀ i : Fin n, Integrable (fun x ↦ (f i x) ^ 2) μ) :
    Integrable (fun x ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (f i x) ^ 2)) μ := by
  have hmk : ∀ i : Fin n, Measurable ((hint i).aestronglyMeasurable.mk (fun x ↦ (f i x) ^ 2)) :=
    fun i ↦ (hint i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : (fun x ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (f i x) ^ 2)) =ᵐ[μ]
      fun x ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ (hint i).aestronglyMeasurable.mk (fun x ↦ (f i x) ^ 2) x) := by
    have hall : ∀ᵐ x ∂μ, ∀ i : Fin n,
        (f i x) ^ 2 = (hint i).aestronglyMeasurable.mk (fun x ↦ (f i x) ^ 2) x :=
      ae_all_iff.mpr fun i ↦ (hint i).aestronglyMeasurable.ae_eq_mk
    filter_upwards [hall] with x hx
    exact Finset.sup'_congr _ rfl fun i _ ↦ hx i
  have hae_meas : AEStronglyMeasurable
      (fun x ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (f i x) ^ 2)) μ :=
    (measurable_finset_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i _ ↦ hmk i)).aestronglyMeasurable.congr hae.symm
  refine (integrable_finsetSum Finset.univ fun i _ ↦ hint i).mono' hae_meas
    (Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (f i x) ^ 2) :=
    le_trans (sq_nonneg _)
      (Finset.le_sup' (fun i : Fin n ↦ (f i x) ^ 2) (Finset.mem_univ ⟨0, hn⟩))
  rw [Real.norm_of_nonneg hnn]
  exact Finset.sup'_le _ _ fun i _ ↦
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j x)) (Finset.mem_univ i)

/-- **Expected Maximum Squared Noise Bound**: for any `[IsProbabilityMeasure P]`, `0 < n`,
`0 < lam`, `MemLp Prod.fst 2 P`, and `HasSquareIntegrableResponse P`,
`multiplierTerm (n := n) P lam ωStar ≤ d * 𝔼[max_i (noiseFunc ωStar (s i))^2] / n`. -/
theorem multiplierTerm_le_dim_mul_expect_max_noise_sq {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) {lam : ℝ} (hlam : 0 < lam)
    (ωStar : EuclideanSpace ℝ (Fin d)) :
    multiplierTerm (n := n) P lam ωStar ≤
      (d : ℝ) * (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        (⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ P)) / (n : ℝ) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  let M_sq : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun s ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ (noiseFunc ωStar (s i)) ^ 2)
  have hMi_int : ∀ i : Fin n, Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (noiseFunc ωStar (s i)) ^ 2) μn := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable
      (integrable_sq_sub_inner_of_memLp hX hY ωStar)
  have hM_int : Integrable M_sq μn := integrable_sup'_sq hn hMi_int
  have hM_eq : (fun s ↦ ⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2) = M_sq := by
    ext s; exact iSup_fin_eq_sup' hn fun i ↦ (noiseFunc ωStar (s i)) ^ 2
  rw [hM_eq]
  have hint_lhs : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i) μn :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_noiseFunc_sq_mul_empiricalLeverage hX hY hlam ωStar i).const_mul _
  have hint_rhs : Integrable (fun s ↦ (n : ℝ)⁻¹ * ((d : ℝ) * M_sq s)) μn :=
    (hM_int.const_mul (d : ℝ)).const_mul (n : ℝ)⁻¹
  have hpt : ∀ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ≤
      (n : ℝ)⁻¹ * ((d : ℝ) * M_sq s) := fun s ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hM_nn : 0 ≤ M_sq s := le_trans (sq_nonneg _)
      (Finset.le_sup' (fun i : Fin n ↦ (noiseFunc ωStar (s i)) ^ 2) (Finset.mem_univ ⟨0, hn⟩))
    have hsum1 : ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ≤
        ∑ i : Fin n, M_sq s * empiricalLeverage (fun k ↦ (s k).1) lam i :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j : Fin n ↦ (noiseFunc ωStar (s j)) ^ 2)
          (Finset.mem_univ i)) (empiricalLeverage_nonneg _ hlam.le i)
    rw [← Finset.mul_sum] at hsum1
    have hsum2 : M_sq s * ∑ i : Fin n, empiricalLeverage (fun k ↦ (s k).1) lam i ≤
        M_sq s * (d : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_empiricalLeverage_le _ hlam) hM_nn
    linarith
  rw [multiplierTerm_def]
  calc ∫ s, (n : ℝ)⁻¹ * ∑ i : Fin n,
        (noiseFunc ωStar (s i)) ^ 2 * empiricalLeverage (fun k ↦ (s k).1) lam i ∂μn
      ≤ ∫ s, (n : ℝ)⁻¹ * ((d : ℝ) * M_sq s) ∂μn := integral_mono hint_lhs hint_rhs hpt
    _ = (d : ℝ) * (∫ s, M_sq s ∂μn) / (n : ℝ) := by
        rw [integral_const_mul, integral_const_mul]; ring

/-! ### 5. Sub-Gaussian Orlicz `ψ_2` Norm, Maximum Inequality, and Multiplier Bounds -/

/-- On a probability space, `ProbabilityTheory.orliczPsiNorm 2 Z μ` coincides with the standard
sub-Gaussian norm `sInf {c : ℝ | 0 < c ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp ((Z ω / c) ^ 2)) ∂μ ≤ 2}`.
-/
theorem subgaussianPsi2Norm_eq_orliczPsiNorm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Z : Ω → ℝ) :
    ProbabilityTheory.orliczPsiNorm 2 Z μ =
      sInf {c : ℝ | 0 < c ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp ((Z ω / c) ^ 2)) ∂μ ≤ 2} := by
  rw [ProbabilityTheory.orliczPsiNorm_eq_sInf]
  congr 1
  ext c
  simp only [Set.mem_ofPred_eq, Real.rpow_two, Real.norm_eq_abs]
  refine and_congr_right fun _ ↦ ?_
  have h1 : ∀ ω, ENNReal.ofReal (Real.exp ((Z ω / c) ^ 2)) =
      ENNReal.ofReal (Real.exp ((Z ω / c) ^ 2) - 1) + (1 : ℝ≥0∞) := fun ω ↦ by
    have hsub : 0 ≤ Real.exp ((Z ω / c) ^ 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (sq_nonneg _))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hsub zero_le_one, sub_add_cancel]
  have hlint : (∫⁻ ω, ENNReal.ofReal (Real.exp ((Z ω / c) ^ 2)) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (Real.exp ((Z ω / c) ^ 2) - 1) ∂μ) + 1 := by
    simp_rw [h1]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul]
  have habs_sq : ∀ ω, (|Z ω| / c) ^ 2 = (Z ω / c) ^ 2 := fun ω ↦ by
    rw [div_pow, div_pow, sq_abs]
  simp_rw [habs_sq]
  rw [hlint]
  constructor
  · intro h
    calc (∫⁻ ω, ENNReal.ofReal (Real.exp ((Z ω / c) ^ 2) - 1) ∂μ) + 1
        ≤ 1 + 1 := add_le_add h le_rfl
      _ = 2 := one_add_one_eq_two
  · intro h
    rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num] at h
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp h

private lemma integral_min_sq_div_le_log_two_mul {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    (ωStar : EuclideanSpace ℝ (Fin d)) {c : ℝ}
    (hc_int : ∫⁻ z, ENNReal.ofReal (Real.exp ((noiseFunc ωStar z / c) ^ 2)) ∂P ≤ 2)
    {T : ℝ} (hT : 0 ≤ T) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        min (⨆ i : Fin n, (noiseFunc ωStar (s i) / c) ^ 2) T
        ∂(Measure.pi fun _ : Fin n ↦ P)) ≤ Real.log (2 * (n : ℝ)) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  let f_T : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun s ↦ min (⨆ i : Fin n, (noiseFunc ωStar (s i) / c) ^ 2) T
  have hnoise_meas : Measurable (noiseFunc ωStar) := measurable_noiseFunc ωStar
  have hsup_eq : ∀ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      (⨆ i : Fin n, (noiseFunc ωStar (s i) / c) ^ 2) =
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ (noiseFunc ωStar (s i) / c) ^ 2) := fun s ↦
    iSup_fin_eq_sup' hn fun i ↦ (noiseFunc ωStar (s i) / c) ^ 2
  have hf_meas : Measurable f_T := by
    have hcont : Continuous f_T := by
      have heq : f_T = fun s ↦ min (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ (noiseFunc ωStar (s i) / c) ^ 2)) T := by
        ext s; simp only [f_T, hsup_eq s]
      rw [heq]
      refine Continuous.min ?_ continuous_const
      refine continuous_finset_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
      change Continuous (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        (((s i).2 - ⟪ωStar, (s i).1⟫_ℝ) / c) ^ 2)
      fun_prop
    exact hcont.measurable
  have hf_nn : ∀ s, 0 ≤ f_T s := fun s ↦ by
    dsimp only [f_T]
    refine le_min ?_ hT
    rw [hsup_eq s]
    exact le_trans (sq_nonneg _)
      (Finset.le_sup' (fun i : Fin n ↦ (noiseFunc ωStar (s i) / c) ^ 2) (Finset.mem_univ ⟨0, hn⟩))
  have hf_le_T : ∀ s, f_T s ≤ T := fun s ↦ min_le_right _ _
  have hf_int : Integrable f_T μn :=
    Integrable.of_bound hf_meas.aestronglyMeasurable T
      (Eventually.of_forall fun s ↦ by rw [Real.norm_of_nonneg (hf_nn s)]; exact hf_le_T s)
  have hexp_int : Integrable (fun s ↦ Real.exp (f_T s)) μn :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp hf_meas).aestronglyMeasurable
      (Real.exp T) (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (hf_le_T s))
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) hf_int hexp_int
  have hexp_pt : ∀ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      Real.exp (f_T s) ≤
        ∑ i : Fin n, Real.exp (min ((noiseFunc ωStar (s i) / c) ^ 2) T) := fun s ↦ by
    have hmem : ∃ i₀ : Fin n,
        (⨆ i : Fin n, (noiseFunc ωStar (s i) / c) ^ 2) = (noiseFunc ωStar (s i₀) / c) ^ 2 := by
      rw [hsup_eq s]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ (noiseFunc ωStar (s i) / c) ^ 2)
      exact ⟨i₀, hi₀⟩
    obtain ⟨i₀, hi₀⟩ := hmem
    calc Real.exp (f_T s)
        = Real.exp (min ((noiseFunc ωStar (s i₀) / c) ^ 2) T) := by
          simp only [f_T, hi₀]
      _ ≤ ∑ i : Fin n, Real.exp (min ((noiseFunc ωStar (s i) / c) ^ 2) T) :=
          Finset.single_le_sum
            (f := fun j : Fin n ↦ Real.exp (min ((noiseFunc ωStar (s j) / c) ^ 2) T))
            (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hexp_term_int : ∀ i : Fin n, Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      Real.exp (min ((noiseFunc ωStar (s i) / c) ^ 2) T)) μn := fun i ↦ by
    have hm : Measurable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.exp (min ((noiseFunc ωStar (s i) / c) ^ 2) T)) :=
      Real.continuous_exp.measurable.comp
        ((((hnoise_meas.comp (measurable_pi_apply i)).div_const c).pow_const 2).min
          measurable_const)
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp T)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (min_le_right _ _)
  have hterm_le2 : ∀ i : Fin n,
      (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          Real.exp (min ((noiseFunc ωStar (s i) / c) ^ 2) T) ∂μn) ≤ 2 := fun i ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.exp (min ((noiseFunc ωStar z / c) ^ 2) T)) := by
      change Continuous (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.exp (min (((z.2 - ⟪ωStar, z.1⟫_ℝ) / c) ^ 2) T))
      fun_prop
    have him := MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
      hcont.measurable.aestronglyMeasurable (μ := μn)
    rw [hmp.map_eq] at him
    have hle_lint : ∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
        Real.exp (min ((noiseFunc ωStar z / c) ^ 2) T) ∂P ≤ 2 := by
      have hint_P : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          Real.exp (min ((noiseFunc ωStar z / c) ^ 2) T)) P :=
        Integrable.of_bound hcont.measurable.aestronglyMeasurable (Real.exp T)
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (min_le_right _ _))
      have hof : ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
          Real.exp (min ((noiseFunc ωStar z / c) ^ 2) T) ∂P) ≤ (2 : ℝ≥0∞) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_P
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        refine (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.mpr (min_le_left _ _))).trans hc_int
      have hof2 : ENNReal.ofReal (∫ z : EuclideanSpace ℝ (Fin d) × ℝ,
          Real.exp (min ((noiseFunc ωStar z / c) ^ 2) T) ∂P) ≤ ENNReal.ofReal 2 := by
        simpa only [ENNReal.ofReal_ofNat] using hof
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hof2
    linarith
  have hexp_sum_int : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ∑ i : Fin n, Real.exp (min ((noiseFunc ωStar (s i) / c) ^ 2) T)) μn :=
    integrable_finsetSum Finset.univ fun i _ ↦ hexp_term_int i
  have hsum_le : ∫ s, Real.exp (f_T s) ∂μn ≤ 2 * (n : ℝ) := by
    calc ∫ s, Real.exp (f_T s) ∂μn
        ≤ ∫ s, ∑ i : Fin n, Real.exp (min ((noiseFunc ωStar (s i) / c) ^ 2) T) ∂μn :=
          integral_mono hexp_int hexp_sum_int hexp_pt
      _ = ∑ i : Fin n, ∫ s, Real.exp (min ((noiseFunc ωStar (s i) / c) ^ 2) T) ∂μn :=
          integral_finsetSum Finset.univ fun i _ ↦ hexp_term_int i
      _ ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm_le2 i
      _ = 2 * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hexp_bd : Real.exp (∫ s, f_T s ∂μn) ≤ 2 * (n : ℝ) := hjensen.trans hsum_le
  exact (Real.log_exp (∫ s, f_T s ∂μn)).symm ▸ Real.log_le_log (Real.exp_pos _) hexp_bd

/-- **Pisier's Sub-Gaussian Maximum Inequality**: for `[IsProbabilityMeasure P]`, `0 < n`,
`MemLp Prod.fst 2 P`, `HasSquareIntegrableResponse P`, and sub-Gaussian noise satisfying
`eLuxemburgNorm (expPowerYoung 2) (noiseFunc ωStar) P ≠ ⊤`,
`𝔼[max_{i < n} (noiseFunc ωStar (s i))^2] ≤ ‖ξ‖_{ψ_2}^2 * Real.log (2 * n)`. -/
theorem expect_iSup_sq_le_orliczPsiNorm_two {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    (ωStar : EuclideanSpace ℝ (Fin d))
    (hpsi_top : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (noiseFunc ωStar) P ≠ ⊤) :
    (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        (⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2)
        ∂(Measure.pi fun _ : Fin n ↦ P)) ≤
      (ProbabilityTheory.orliczPsiNorm 2 (noiseFunc ωStar) P) ^ 2 * Real.log (2 * (n : ℝ)) := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hMi_int : ∀ i : Fin n, Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      (noiseFunc ωStar (s i)) ^ 2) μn := fun i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable
      (integrable_sq_sub_inner_of_memLp hX hY ωStar)
  have hsup_eq : (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2) =
      fun s ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i ↦ (noiseFunc ωStar (s i)) ^ 2) := by
    ext s; exact iSup_fin_eq_sup' hn fun i ↦ (noiseFunc ωStar (s i)) ^ 2
  have hsup_int : Integrable (fun s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      ⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2) μn := by
    rw [hsup_eq]; exact integrable_sup'_sq hn hMi_int
  have hstep_c : ∀ {c : ℝ}, 0 < c →
      (∫⁻ z, ENNReal.ofReal (Real.exp ((noiseFunc ωStar z / c) ^ 2)) ∂P ≤ 2) →
      (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          (⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2) ∂μn) ≤
        c ^ 2 * Real.log (2 * (n : ℝ)) := by
    intro c hc_pos hc_int
    let M : (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
      fun s ↦ ⨆ i : Fin n, (noiseFunc ωStar (s i) / c) ^ 2
    have hM_eq : ∀ s, (⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2) = c ^ 2 * M s := fun s ↦ by
      rw [iSup_fin_eq_sup' hn, show M s = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ (noiseFunc ωStar (s i) / c) ^ 2) from
        iSup_fin_eq_sup' hn fun i ↦ (noiseFunc ωStar (s i) / c) ^ 2]
      have hdiv : ∀ i : Fin n, (noiseFunc ωStar (s i)) ^ 2 =
          c ^ 2 * (noiseFunc ωStar (s i) / c) ^ 2 := fun i ↦ by
        field_simp [hc_pos.ne']
      simp_rw [hdiv]
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j : Fin n ↦
            (noiseFunc ωStar (s j) / c) ^ 2) (Finset.mem_univ i)) (sq_nonneg c)
      · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ (noiseFunc ωStar (s i) / c) ^ 2)
        rw [hi₀]
        exact Finset.le_sup' (fun i : Fin n ↦ c ^ 2 * (noiseFunc ωStar (s i) / c) ^ 2)
          (Finset.mem_univ i₀)
    have hM_int : Integrable M μn := by
      have hM_eq2 : M = fun s ↦ (c ^ 2)⁻¹ * (⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2) := by
        ext s; rw [hM_eq s]; field_simp [hc_pos.ne']
      rw [hM_eq2]
      exact hsup_int.const_mul _
    have hM_nn : ∀ s, 0 ≤ M s := fun s ↦ by
      rw [show M s = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun i ↦ (noiseFunc ωStar (s i) / c) ^ 2) from
        iSup_fin_eq_sup' hn fun i ↦ (noiseFunc ωStar (s i) / c) ^ 2]
      exact le_trans (sq_nonneg _)
        (Finset.le_sup' (fun i : Fin n ↦ (noiseFunc ωStar (s i) / c) ^ 2)
          (Finset.mem_univ ⟨0, hn⟩))
    have hM_trunc : ∀ k : ℕ,
        (∫ s, min (M s) (k : ℝ) ∂μn) ≤ Real.log (2 * (n : ℝ)) := fun k ↦
      integral_min_sq_div_le_log_two_mul hn ωStar hc_int (Nat.cast_nonneg k)
    have htend_pt : ∀ s, Tendsto (fun k : ℕ ↦ min (M s) (k : ℝ)) atTop (𝓝 (M s)) := fun s ↦ by
      have hev : ∀ᶠ k : ℕ in atTop, min (M s) (k : ℝ) = M s := by
        obtain ⟨N, hN⟩ := exists_nat_ge (M s)
        exact Filter.eventually_atTop.mpr ⟨N, fun k hk ↦
          min_eq_left (hN.trans (by exact_mod_cast hk))⟩
      exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
    have hmin_meas : ∀ k : ℕ, AEStronglyMeasurable (fun s ↦ min (M s) (k : ℝ)) μn := fun k ↦
      (hM_int.aestronglyMeasurable.inf aestronglyMeasurable_const)
    have htend_int : Tendsto (fun k : ℕ ↦ ∫ s, min (M s) (k : ℝ) ∂μn) atTop
        (𝓝 (∫ s, M s ∂μn)) := by
      refine tendsto_integral_of_dominated_convergence M hmin_meas hM_int ?_
        (Eventually.of_forall htend_pt)
      intro k
      refine Eventually.of_forall fun s ↦ ?_
      rw [Real.norm_of_nonneg (le_min (hM_nn s) (Nat.cast_nonneg k))]
      exact min_le_left _ _
    have hM_le : ∫ s, M s ∂μn ≤ Real.log (2 * (n : ℝ)) :=
      le_of_tendsto htend_int (Eventually.of_forall hM_trunc)
    calc ∫ s, ⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2 ∂μn
        = ∫ s, c ^ 2 * M s ∂μn := integral_congr_ae (ae_of_all _ hM_eq)
      _ = c ^ 2 * ∫ s, M s ∂μn := integral_const_mul _ _
      _ ≤ c ^ 2 * Real.log (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hM_le (sq_nonneg c)
  let S : Set ℝ :=
    {c : ℝ | 0 < c ∧ ∫⁻ z, ENNReal.ofReal (Real.exp ((noiseFunc ωStar z / c) ^ 2)) ∂P ≤ 2}
  have hS_eq : ProbabilityTheory.orliczPsiNorm 2 (noiseFunc ωStar) P = sInf S :=
    subgaussianPsi2Norm_eq_orliczPsiNorm (noiseFunc ωStar)
  have hS_ne : S.Nonempty := by
    let r₀ : ℝ≥0 := Real.toNNReal ((MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
      (noiseFunc ωStar) P).toReal + 1)
    have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by
      have : 0 < (MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
          (noiseFunc ωStar) P).toReal + 1 := by
        linarith [ENNReal.toReal_nonneg (a := MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
          (noiseFunc ωStar) P)]
      rw [Real.coe_toNNReal _ this.le]
      exact this
    have hr₀_gt : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (noiseFunc ωStar) P ≤
        (r₀ : ℝ≥0∞) := by
      have h1 : (MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (noiseFunc ωStar) P).toReal ≤
          (r₀ : ℝ) := by
        have : 0 ≤ (MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
            (noiseFunc ωStar) P).toReal + 1 := by
          linarith [ENNReal.toReal_nonneg (a := MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
            (noiseFunc ωStar) P)]
        rw [Real.coe_toNNReal _ this]
        linarith
      rw [← ENNReal.ofReal_toReal hpsi_top, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal h1
    have hint_y : ∫⁻ z, expPowerYoung 2 (‖noiseFunc ωStar z‖₊ / r₀) ∂P ≤ 1 :=
      (MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung (by norm_num))
        (measurable_noiseFunc ωStar).aestronglyMeasurable
        (Real.toNNReal_pos.mpr (by linarith [ENNReal.toReal_nonneg (a :=
          MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (noiseFunc ωStar) P)]))).mp hr₀_gt
    have h1 : ∀ z, ENNReal.ofReal (Real.exp ((noiseFunc ωStar z / (r₀ : ℝ)) ^ 2)) =
        expPowerYoung 2 (‖noiseFunc ωStar z‖₊ / r₀) + 1 := fun z ↦ by
      simp only [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        Real.rpow_two, div_pow, sq_abs]
      have hsub : 0 ≤ Real.exp ((noiseFunc ωStar z) ^ 2 / (r₀ : ℝ) ^ 2) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (div_nonneg (sq_nonneg _) (sq_nonneg _)))
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hsub zero_le_one, sub_add_cancel]
    have h2 : ∫⁻ z, ENNReal.ofReal (Real.exp ((noiseFunc ωStar z / (r₀ : ℝ)) ^ 2)) ∂P ≤ 2 := by
      simp_rw [h1]
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, one_mul]
      calc (∫⁻ z, expPowerYoung 2 (‖noiseFunc ωStar z‖₊ / r₀) ∂P) + 1
          ≤ 1 + 1 := add_le_add hint_y le_rfl
        _ = 2 := one_add_one_eq_two
    exact ⟨(r₀ : ℝ), hr₀_pos, h2⟩
  by_cases hlog0 : Real.log (2 * (n : ℝ)) = 0
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨c, hc⟩ := hS_ne
    have hle1 := hstep_c hc.1 hc.2
    rw [hlog0, mul_zero] at hle1 ⊢
    linarith
  · have hlog_pos : 0 < Real.log (2 * (n : ℝ)) := lt_of_le_of_ne hlog_nn (Ne.symm hlog0)
    have hle_all : ∀ c ∈ S,
        Real.sqrt ((∫ s, ⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2 ∂μn) /
          Real.log (2 * (n : ℝ))) ≤ c := fun c hc ↦ by
      have h1 := hstep_c hc.1 hc.2
      have hdiv : (∫ s, ⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2 ∂μn) /
          Real.log (2 * (n : ℝ)) ≤ c ^ 2 :=
        (div_le_iff₀ hlog_pos).mpr h1
      calc Real.sqrt ((∫ s, ⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2 ∂μn) /
            Real.log (2 * (n : ℝ)))
          ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hdiv
        _ = c := Real.sqrt_sq hc.1.le
    have hsqrt_le : Real.sqrt ((∫ s, ⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2 ∂μn) /
        Real.log (2 * (n : ℝ))) ≤
        ProbabilityTheory.orliczPsiNorm 2 (noiseFunc ωStar) P := by
      rw [hS_eq]
      exact le_csInf hS_ne hle_all
    have hsq_le := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have harg_nn : 0 ≤ (∫ s, ⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2 ∂μn) /
        Real.log (2 * (n : ℝ)) := by
      refine div_nonneg (integral_nonneg fun s ↦ ?_) hlog_nn
      rw [iSup_fin_eq_sup' hn]
      exact le_trans (sq_nonneg _)
        (Finset.le_sup' (fun i : Fin n ↦ (noiseFunc ωStar (s i)) ^ 2)
          (Finset.mem_univ ⟨0, hn⟩))
    rw [Real.sq_sqrt harg_nn] at hsq_le
    exact (div_le_iff₀ hlog_pos).mp hsq_le

/-- **Sub-Gaussian Noise Multiplier Bound (all `0 < n`)**: under `[IsProbabilityMeasure P]`,
`0 < n`, `0 < lam`, `MemLp Prod.fst 2 P`, `HasSquareIntegrableResponse P`, and
`‖ξ‖_{ψ_2} ≤ K * √(R(ωStar))`, `multiplierTerm (n := n) P lam ωStar` is bounded by
`K^2 * (d * R(ωStar) * log (2 * n) / n)`. -/
theorem multiplierTerm_le_of_subgaussian_noise_log_two_mul {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 0 < n)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) {lam K : ℝ}
    (hlam : 0 < lam) (ωStar : EuclideanSpace ℝ (Fin d))
    (hpsi_top : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (noiseFunc ωStar) P ≠ ⊤)
    (hpsi : ProbabilityTheory.orliczPsiNorm 2 (noiseFunc ωStar) P ≤
      K * Real.sqrt (risk P ωStar)) :
    multiplierTerm (n := n) P lam ωStar ≤
      K ^ 2 * ((d : ℝ) * risk P ωStar * Real.log (2 * (n : ℝ)) / (n : ℝ)) := by
  have h1 := multiplierTerm_le_dim_mul_expect_max_noise_sq hn hX hY hlam ωStar
  have h2 := expect_iSup_sq_le_orliczPsiNorm_two hn hX hY ωStar hpsi_top
  have hpsi_nn : 0 ≤ ProbabilityTheory.orliczPsiNorm 2 (noiseFunc ωStar) P :=
    ProbabilityTheory.orliczPsiNorm_nonneg 2 (noiseFunc ωStar) P
  have hpsi_sq : (ProbabilityTheory.orliczPsiNorm 2 (noiseFunc ωStar) P) ^ 2 ≤
      K ^ 2 * risk P ωStar := by
    calc (ProbabilityTheory.orliczPsiNorm 2 (noiseFunc ωStar) P) ^ 2
        ≤ (K * Real.sqrt (risk P ωStar)) ^ 2 := pow_le_pow_left₀ hpsi_nn hpsi 2
      _ = K ^ 2 * (Real.sqrt (risk P ωStar)) ^ 2 := mul_pow _ _ _
      _ = K ^ 2 * risk P ωStar := by rw [Real.sq_sqrt (risk_nonneg P ωStar)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hmax_le : (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      ⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P)) ≤
      K ^ 2 * risk P ωStar * Real.log (2 * (n : ℝ)) :=
    h2.trans (mul_le_mul_of_nonneg_right hpsi_sq hlog_nn)
  refine h1.trans ?_
  calc (d : ℝ) * (∫ s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        ⨆ i : Fin n, (noiseFunc ωStar (s i)) ^ 2 ∂(Measure.pi fun _ : Fin n ↦ P)) / (n : ℝ)
      ≤ (d : ℝ) * (K ^ 2 * risk P ωStar * Real.log (2 * (n : ℝ))) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg d))
          (Nat.cast_nonneg n)
    _ = K ^ 2 * ((d : ℝ) * risk P ωStar * Real.log (2 * (n : ℝ)) / (n : ℝ)) := by ring

/-- **Sub-Gaussian Noise Multiplier Bound (`2 ≤ n` form)**: for `2 ≤ n`, using
`log (2 * n) ≤ 2 * log n`, `multiplierTerm (n := n) P lam ωStar` is bounded by
`2 * K^2 * (d * R(ωStar) * log n / n)`. -/
theorem multiplierTerm_le_of_subgaussian_noise {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] (hn : 2 ≤ n)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) {lam K : ℝ}
    (hlam : 0 < lam) (ωStar : EuclideanSpace ℝ (Fin d))
    (hpsi_top : MeasureTheory.eLuxemburgNorm (expPowerYoung 2) (noiseFunc ωStar) P ≠ ⊤)
    (hpsi : ProbabilityTheory.orliczPsiNorm 2 (noiseFunc ωStar) P ≤
      K * Real.sqrt (risk P ωStar)) :
    multiplierTerm (n := n) P lam ωStar ≤
      2 * K ^ 2 * ((d : ℝ) * risk P ωStar * Real.log (n : ℝ) / (n : ℝ)) := by
  have hn_pos : 0 < n := by omega
  have h1 := multiplierTerm_le_of_subgaussian_noise_log_two_mul hn_pos hX hY hlam ωStar
    hpsi_top hpsi
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
    have hle : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc Real.log (2 * (n : ℝ))
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
  have hfac : 0 ≤ K ^ 2 * (d : ℝ) * risk P ωStar :=
    mul_nonneg (mul_nonneg (sq_nonneg K) (Nat.cast_nonneg d)) (risk_nonneg P ωStar)
  refine h1.trans ?_
  calc K ^ 2 * ((d : ℝ) * risk P ωStar * Real.log (2 * (n : ℝ)) / (n : ℝ))
      = (K ^ 2 * (d : ℝ) * risk P ωStar) * Real.log (2 * (n : ℝ)) / (n : ℝ) := by ring
    _ ≤ (K ^ 2 * (d : ℝ) * risk P ωStar) * (2 * Real.log (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hfac) (Nat.cast_nonneg n)
    _ = 2 * K ^ 2 * ((d : ℝ) * risk P ωStar * Real.log (n : ℝ) / (n : ℝ)) := by ring

/-- **Sharpness of `2 ≤ n` for the unadjusted `log n` sub-Gaussian multiplier bound**:
at `d = 1`, `n = 1`, `b = 1`, `r = 1`, `m = 1`, `lam = 1`, taking `X = e_0` a.s. and `Y = ±1`
equally likely gives `IsBoundedRegressionLaw P 1 1`, `IsOptimalPredictor P 1 0`,
`risk P 0 = 1`, `orliczPsiNorm 2 (noiseFunc 0) P ≤ 2 * √(risk P 0)`, and
`multiplierTerm (n := 1) P 1 0 = 1 / 2 > C * (1 * risk P 0 * Real.log 1 / 1)` for every `C : ℝ`.
-/
theorem not_subgaussian_multiplier_log_at_one :
    ∃ (P : Measure (EuclideanSpace ℝ (Fin 1) × ℝ)),
      IsProbabilityMeasure P ∧
      IsBoundedRegressionLaw P 1 1 ∧
      IsOptimalPredictor P 1 (0 : EuclideanSpace ℝ (Fin 1)) ∧
      MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
        (noiseFunc (0 : EuclideanSpace ℝ (Fin 1))) P ≠ ⊤ ∧
      ProbabilityTheory.orliczPsiNorm 2 (noiseFunc (0 : EuclideanSpace ℝ (Fin 1))) P ≤
        2 * Real.sqrt (risk P (0 : EuclideanSpace ℝ (Fin 1))) ∧
      ∀ C : ℝ,
        C * ((1 : ℝ) * risk P (0 : EuclideanSpace ℝ (Fin 1)) * Real.log (1 : ℝ) / (1 : ℝ)) <
          multiplierTerm (n := 1) P 1 (0 : EuclideanSpace ℝ (Fin 1)) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let zPos : EuclideanSpace ℝ (Fin 1) × ℝ := (e0, 1)
  let zNeg : EuclideanSpace ℝ (Fin 1) × ℝ := (e0, -1)
  let P : Measure (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac zPos + (2⁻¹ : ℝ≥0∞) • Measure.dirac zNeg
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem,
      Set.mem_univ, mul_one, ENNReal.inv_two_add_inv_two]
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have he0_norm : ‖e0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
  have hbdd : IsBoundedRegressionLaw P 1 1 := by
    refine ⟨⟨zero_le_one, ae_iff.mpr ?_⟩, ⟨zero_le_one, ae_iff.mpr ?_⟩⟩
    · have hsub : {z : EuclideanSpace ℝ (Fin 1) × ℝ | ¬‖z.1‖ ≤ 1} ⊆ ({zPos, zNeg}ᶜ : Set _) := by
        intro z hz hmem
        rcases hmem with rfl | rfl
        · exact hz (by simp [zPos, he0_norm])
        · exact hz (by simp [zNeg, he0_norm])
      refine measure_mono_null hsub ?_
      simp only [P, add_apply, smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
      simp [zPos, zNeg]
    · have hsub : {z : EuclideanSpace ℝ (Fin 1) × ℝ | ¬|z.2| ≤ 1} ⊆ ({zPos, zNeg}ᶜ : Set _) := by
        intro z hz hmem
        rcases hmem with rfl | rfl
        · exact hz (by norm_num [zPos])
        · exact hz (by norm_num [zNeg])
      refine measure_mono_null hsub ?_
      simp only [P, add_apply, smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
      simp [zPos, zNeg]
  have hint_fn : ∀ f : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ,
      ∫ z, f z ∂P = 2⁻¹ * f zPos + 2⁻¹ * f zNeg := fun f ↦ by
    have htop : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hi1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac zPos) :=
      (integrable_dirac (by simp)).smul_measure htop
    have hi2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac zNeg) :=
      (integrable_dirac (by simp)).smul_measure htop
    simp only [P]
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv]
  have hrisk_formula : ∀ ω : EuclideanSpace ℝ (Fin 1), risk P ω = 1 + ⟪ω, e0⟫_ℝ ^ 2 := fun ω ↦ by
    rw [risk_def, hint_fn]
    dsimp only [zPos, zNeg]
    ring
  have hopt : IsOptimalPredictor P 1 (0 : EuclideanSpace ℝ (Fin 1)) := by
    refine ⟨zero_mem_ballConstraint zero_le_one, fun ω _ ↦ ?_⟩
    rw [hrisk_formula 0, hrisk_formula ω, inner_zero_left, zero_pow two_ne_zero, add_zero]
    nlinarith [sq_nonneg ⟪ω, e0⟫_ℝ]
  have hrisk0 : risk P (0 : EuclideanSpace ℝ (Fin 1)) = 1 := by
    rw [hrisk_formula 0, inner_zero_left, zero_pow two_ne_zero, add_zero]
  have hae_noise : ∀ᵐ z ∂P, ‖noiseFunc (0 : EuclideanSpace ℝ (Fin 1)) z‖ ≤ 1 := by
    filter_upwards [hbdd.2.2] with z hz
    simpa [noiseFunc_apply, Real.norm_eq_abs] using hz
  have hlux_le2 : MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
      (noiseFunc (0 : EuclideanSpace ℝ (Fin 1))) P ≤ (2 : ℝ≥0) := by
    rw [MeasureTheory.eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowerYoung (by norm_num))
      (measurable_noiseFunc 0).aestronglyMeasurable (by norm_num)]
    have hae_y : ∀ᵐ z ∂P, expPowerYoung 2 (‖noiseFunc (0 : EuclideanSpace ℝ (Fin 1)) z‖₊ / 2) ≤
        (1 : ℝ≥0∞) := by
      filter_upwards [hae_noise] with z hz
      simp only [expPowerYoung_apply, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, Real.rpow_two]
      have hdiv : (‖noiseFunc (0 : EuclideanSpace ℝ (Fin 1)) z‖ / 2) ^ 2 ≤ 1 / 4 := by
        have h1 : ‖noiseFunc (0 : EuclideanSpace ℝ (Fin 1)) z‖ / 2 ≤ 1 / 2 := by linarith
        nlinarith [norm_nonneg (noiseFunc (0 : EuclideanSpace ℝ (Fin 1)) z)]
      have hexp_le : Real.exp ((‖noiseFunc (0 : EuclideanSpace ℝ (Fin 1)) z‖ / 2) ^ 2) - 1 ≤
          1 := by
        have hexp1 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
          have := Real.exp_bound (x := (1 / 4 : ℝ)) (n := 2) (by norm_num) (by norm_num)
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith [abs_le.mp this]
        linarith [Real.exp_le_exp.mpr hdiv]
      exact (ENNReal.ofReal_le_ofReal hexp_le).trans_eq ENNReal.ofReal_one
    calc ∫⁻ z, expPowerYoung 2 (‖noiseFunc (0 : EuclideanSpace ℝ (Fin 1)) z‖₊ / 2) ∂P
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P := lintegral_mono_ae hae_y
      _ = 1 := by simp
  have hpsi_top : MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
      (noiseFunc (0 : EuclideanSpace ℝ (Fin 1))) P ≠ ⊤ :=
    (hlux_le2.trans_lt ENNReal.coe_lt_top).ne
  have hpsi_le : ProbabilityTheory.orliczPsiNorm 2
      (noiseFunc (0 : EuclideanSpace ℝ (Fin 1))) P ≤ 2 * Real.sqrt (risk P 0) := by
    rw [hrisk0, Real.sqrt_one, mul_one, ProbabilityTheory.orliczPsiNorm_def]
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hlux_le2).trans_eq (by norm_num)
  have hmult_val : multiplierTerm (n := 1) P 1 (0 : EuclideanSpace ℝ (Fin 1)) = 1 / 2 := by
    have hmp := MeasureTheory.measurePreserving_funUnique P (Fin 1)
    have hlev_e0 : empiricalLeverage (fun _ : Fin 1 ↦ e0) 1 0 = 1 / 2 := by
      rw [empiricalLeverage_def, unnormRegGram_def, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      have hgram : ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) + outerProd e0) =
          (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        fin_cases i; fin_cases j
        simp [e0, outerProd_apply]
        norm_num
      have hinv2 : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
          (2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        refine Matrix.inv_eq_left_inv ?_
        rw [smul_mul_smul_comm, inv_mul_cancel₀ two_ne_zero, one_smul, Matrix.mul_one]
      rw [hgram, hinv2, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq, he0_norm, one_pow, mul_one]
      norm_num
    have hpt : ∀ s : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ,
        ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1,
          (noiseFunc (0 : EuclideanSpace ℝ (Fin 1)) (s i)) ^ 2 *
            empiricalLeverage (fun j ↦ (s j).1) 1 i =
          (s 0).2 ^ 2 * empiricalLeverage (fun _ : Fin 1 ↦ (s 0).1) 1 0 := fun s ↦ by
      simp only [Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, noiseFunc_apply, inner_zero_left, sub_zero]
      have hfun : (fun j : Fin 1 ↦ (s j).1) = fun _ : Fin 1 ↦ (s 0).1 := by
        ext j; rw [Fin.eq_zero j]
      rw [hfun]
    rw [multiplierTerm_def]
    simp_rw [hpt]
    have hmap_eq : (∫ s : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ,
        (s 0).2 ^ 2 * empiricalLeverage (fun _ : Fin 1 ↦ (s 0).1) 1 0
        ∂(Measure.pi fun _ : Fin 1 ↦ P)) =
        ∫ z : EuclideanSpace ℝ (Fin 1) × ℝ,
          z.2 ^ 2 * empiricalLeverage (fun _ : Fin 1 ↦ z.1) 1 0 ∂P := by
      let g : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ :=
        fun z ↦ z.2 ^ 2 * empiricalLeverage (fun _ : Fin 1 ↦ z.1) 1 0
      have him := hmp.integral_comp' g
      have hcongr : (fun s : Fin 1 → EuclideanSpace ℝ (Fin 1) × ℝ ↦
          g (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin 1) × ℝ) s)) =
          fun s ↦ (s 0).2 ^ 2 * empiricalLeverage (fun _ : Fin 1 ↦ (s 0).1) 1 0 := by
        ext s; simp [g, MeasurableEquiv.funUnique_apply]
      rwa [hcongr] at him
    rw [hmap_eq, hint_fn]
    dsimp only [zPos, zNeg]
    rw [hlev_e0]
    norm_num
  refine ⟨P, hP_prob, hbdd, hopt, hpsi_top, hpsi_le, fun C ↦ ?_⟩
  rw [Real.log_one, mul_zero, zero_div, mul_zero, hmult_val]
  norm_num

end Papers.arxiv_2009_09304
