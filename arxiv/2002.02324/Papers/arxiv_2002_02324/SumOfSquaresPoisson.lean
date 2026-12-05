module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, Gilad Reti, "Poisson summation
   formulas involving the sum-of-squares function", arXiv:2002.02324 (v2),
   https://arxiv.org/abs/2002.02324. Original paper copyright (c) 2020-2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02324.GeneralPoisson

import PaperLib.Analysis.Distribution.TemperedSupport
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries

/-!
# Poisson Summation Formulas Involving the Sum-of-Squares Function

One-dimensional Poisson summation formulas with square-root nodes $\pm\sqrt{n}$ and
sum-of-$k$-squares weights $r_k(n)$, distributional formulations in $\mathcal{S}'(\mathbb{R},
\mathbb{C})$, $(\eta, \xi) \to (0, 0)$ limits, and intended-domain witnesses from Nir Lev and
Gilad Reti, *Poisson summation formulas involving the sum-of-squares function*
(`arXiv:2002.02324v2`, `main.tex`, Sections 1, 2.1–2.3, 2.6, and 5.4).

## Main declarations

* `Papers.arxiv_2002_02324.intDiracComb`, `Papers.arxiv_2002_02324.tsum_int_eq_tsum_fourier`,
  `Papers.arxiv_2002_02324.fourier_intDiracComb`.
* `Papers.arxiv_2002_02324.sumOfSquaresNodeSet`,
  `Papers.arxiv_2002_02324.isLocallyFiniteSet_sumOfSquaresNodeSet`,
  `Papers.arxiv_2002_02324.sum_Icc_sumOfSquaresCount_div_sqrt_le_three_pow_mul_rpow`,
  `Papers.arxiv_2002_02324.exists_sum_Icc_sumOfSquaresCount_div_sqrt_le_rpow`.
* `Papers.arxiv_2002_02324.sumOfSquaresSigmaDist`,
  `Papers.arxiv_2002_02324.radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero`,
  `Papers.arxiv_2002_02324.isOddTempered_sumOfSquaresSigmaDist`,
  `Papers.arxiv_2002_02324.dsupport_sumOfSquaresSigmaDist_subset`.
* `Papers.arxiv_2002_02324.sumOfSquaresDualDist`,
  `Papers.arxiv_2002_02324.fourier_sumOfSquaresSigmaDist`,
  `Papers.arxiv_2002_02324.fiveSquaresDualDist`,
  `Papers.arxiv_2002_02324.fourier_sumOfSquaresSigmaDist_five`,
  `Papers.arxiv_2002_02324.fourier_sumOfSquaresSigmaDist_three`,
  `Papers.arxiv_2002_02324.fourier_sumOfSquaresSigmaDist_ne_neg_I_smul`.
* `Papers.arxiv_2002_02324.deriv_zero_add_tsum_sumOfSquaresCount_odd`,
  `Papers.arxiv_2002_02324.deriv_zero_add_tsum_sumOfSquaresCount_five_odd`,
  `Papers.arxiv_2002_02324.deriv_zero_add_tsum_sumOfSquaresCount_three_odd`,
  `Papers.arxiv_2002_02324.two_mul_deriv_zero_add_tsum_sumOfSquaresCount`,
  `Papers.arxiv_2002_02324.IsOddTempered.eq_iff_forall_odd`,
  `Papers.arxiv_2002_02324.fourier_eq_sumOfSquaresDualDist_iff_forall_odd`.
* `Papers.arxiv_2002_02324.neBot_nhdsWithin_compl_intLatticeRange_prod`,
  `Papers.arxiv_2002_02324.tendsto_nhdsWithin_radialSigma_modulatedShiftedComb_zero_zero`,
  `Papers.arxiv_2002_02324.tendsto_nhdsWithin_fourier_radialSigma_modulatedShiftedComb_zero_zero`,
  `Papers.arxiv_2002_02324.oddGaussianSchwartz`,
  `Papers.arxiv_2002_02324.sumOfSquaresSigmaDist_ne_zero`,
  `Papers.arxiv_2002_02324.sumOfSquaresDualDist_ne_zero`,
  `Papers.arxiv_2002_02324.fiveSquaresDualDist_ne_zero`.

## Source correspondence

* `main.tex` (`arXiv:2002.02324v2`):
  * Eq. (1.1): `Papers.arxiv_2002_02324.intDiracComb`,
    `Papers.arxiv_2002_02324.summable_int_schwartz`,
    `Papers.arxiv_2002_02324.tsum_int_eq_tsum_fourier`,
    `Papers.arxiv_2002_02324.fourier_intDiracComb`.
  * Section 1.2 & Section 2.1: `Papers.arxiv_2002_02324.sumOfSquaresNodeSet`,
    `Papers.arxiv_2002_02324.isLocallyFiniteSet_sumOfSquaresNodeSet`,
    `Papers.arxiv_2002_02324.isClosed_sumOfSquaresNodeSet`,
    `Papers.arxiv_2002_02324.sum_Icc_sumOfSquaresCount_div_sqrt_le_three_pow_mul_rpow`,
    `Papers.arxiv_2002_02324.exists_sum_Icc_sumOfSquaresCount_div_sqrt_le_rpow`.
  * Eqs. (2.1), (1.4): `Papers.arxiv_2002_02324.sumOfSquaresSigmaDist`,
    `Papers.arxiv_2002_02324.radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero`,
    `Papers.arxiv_2002_02324.isOddTempered_sumOfSquaresSigmaDist`,
    `Papers.arxiv_2002_02324.dsupport_sumOfSquaresSigmaDist_subset`,
    `Papers.arxiv_2002_02324.isLocallyFiniteSet_dsupport_sumOfSquaresSigmaDist`.
  * Theorem 5.2, Eqs. (5.10), (2.5), (2.3), (1.4):
    `Papers.arxiv_2002_02324.sumOfSquaresDualDist`,
    `Papers.arxiv_2002_02324.fourier_sumOfSquaresSigmaDist`,
    `Papers.arxiv_2002_02324.fiveSquaresDualDist`,
    `Papers.arxiv_2002_02324.fourier_sumOfSquaresSigmaDist_five`,
    `Papers.arxiv_2002_02324.fourier_sumOfSquaresSigmaDist_three`,
    `Papers.arxiv_2002_02324.fourier_sumOfSquaresSigmaDist_ne_neg_I_smul`.
  * Theorem 2.2, Theorem 2.1, Eqs. (2.2), (1.2):
    `Papers.arxiv_2002_02324.deriv_zero_add_tsum_sumOfSquaresCount_odd`,
    `Papers.arxiv_2002_02324.deriv_zero_add_tsum_sumOfSquaresCount_five_odd`,
    `Papers.arxiv_2002_02324.deriv_zero_add_tsum_sumOfSquaresCount_three_odd`,
    `Papers.arxiv_2002_02324.two_mul_deriv_zero_add_tsum_sumOfSquaresCount`,
    `Papers.arxiv_2002_02324.two_mul_deriv_zero_add_tsum_sumOfSquaresCount_three`,
    `Papers.arxiv_2002_02324.IsOddTempered.eq_iff_forall_odd`,
    `Papers.arxiv_2002_02324.fourier_eq_sumOfSquaresDualDist_iff_forall_odd`.
  * Section 2.6: `Papers.arxiv_2002_02324.neBot_nhdsWithin_compl_intLatticeRange_prod`,
    `Papers.arxiv_2002_02324.tendsto_radialSigma_modulatedShiftedComb_zero_zero`,
    `Papers.arxiv_2002_02324.tendsto_nhdsWithin_radialSigma_modulatedShiftedComb_zero_zero`,
    `Papers.arxiv_2002_02324.tendsto_fourier_radialSigma_modulatedShiftedComb_zero_zero`,
    `Papers.arxiv_2002_02324.tendsto_nhdsWithin_fourier_radialSigma_modulatedShiftedComb_zero_zero`,
    `Papers.arxiv_2002_02324.tendsto_fourier_radialSigma_modulatedShiftedComb_five_zero_zero`,
    `Papers.arxiv_2002_02324.tendsto_fourier_radialSigma_modulatedShiftedComb_three_zero_zero`.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2002_02324

private lemma summable_inv_add_one_sq : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
  have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := Real.summable_nat_pow_inv.mpr (by omega)
  exact ((summable_nat_add_iff 1).mpr hbase).congr fun _ ↦ by push_cast; ring

/-! ### 1. Classical One-Dimensional Poisson Summation -/

section ClassicalPoisson1D

private lemma summable_one_add_abs_int_sq_inv :
    Summable fun n : ℤ ↦ ((1 + ‖(n : ℝ)‖) ^ 2)⁻¹ :=
  summable_int_iff_summable_nat_and_neg.mpr
    ⟨summable_inv_add_one_sq.congr fun m ↦ by simp [add_comm],
     summable_inv_add_one_sq.congr fun m ↦ by simp [add_comm]⟩

private lemma norm_apply_int_le_seminorm (φ : 𝓢(ℝ, ℂ)) (n : ℤ) :
    ‖φ n‖ ≤ (4 * ((Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ) *
      ((1 + ‖(n : ℝ)‖) ^ 2)⁻¹ := by
  set P : ℝ := ((Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ
  have hfam : schwartzSeminormFamily ℂ ℝ ℂ = fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℂ m.1 m.2 :=
    funext fun ⟨a, b⟩ ↦ SchwartzMap.schwartzSeminormFamily_apply _ _ _ a b
  have hdecay : (1 + ‖(n : ℝ)‖) ^ 2 * ‖φ n‖ ≤ 2 ^ 2 * P := by
    simpa [P, hfam] using
      φ.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2, 0)) (k := 2) (n := 0) le_rfl le_rfl n
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < (1 + ‖(n : ℝ)‖) ^ 2)]
  linarith

/-- Rapid decay of a one-dimensional Schwartz function guarantees absolute summability over `ℤ`. -/
theorem summable_norm_int_schwartz (φ : 𝓢(ℝ, ℂ)) : Summable fun n : ℤ ↦ ‖φ n‖ :=
  (summable_one_add_abs_int_sq_inv.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_apply_int_le_seminorm φ)

/-- Every one-dimensional complex Schwartz function is summable over `ℤ`. -/
theorem summable_int_schwartz (φ : 𝓢(ℝ, ℂ)) : Summable fun n : ℤ ↦ φ n :=
  (summable_norm_int_schwartz φ).of_norm

/-- The classical one-dimensional Dirac comb `∑_{n ∈ ℤ} δ_n` in `𝓢'(ℝ, ℂ)`. -/
def intDiracComb : 𝓢'(ℝ, ℂ) :=
  let Φ : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun φ := ∑' n : ℤ, φ n
      map_add' φ ψ := by
        rw [← (summable_int_schwartz φ).tsum_add (summable_int_schwartz ψ)]
        exact tsum_congr fun _ ↦ rfl
      map_smul' c φ := by
        simp only [RingHom.id_apply, smul_apply, smul_eq_mul]; exact tsum_mul_left }
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
    { toLinearMap := Φ
      cont := by
        let S₀ : ℝ := ∑' n : ℤ, ((1 + ‖(n : ℝ)‖) ^ 2)⁻¹
        have hC : 0 ≤ 4 * S₀ := mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)
        refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ ℝ ℂ)
          (norm_withSeminorms ℂ ℂ) Φ (fun _ ↦ ⟨Finset.Iic (2, 0), ⟨4 * S₀, hC⟩, fun φ ↦ ?_⟩)
        change ‖Φ φ‖ ≤ (4 * S₀) * ((Finset.Iic (2, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ
        refine (norm_tsum_le_tsum_norm (summable_norm_int_schwartz φ)).trans
          (((summable_norm_int_schwartz φ).tsum_le_tsum (norm_apply_int_le_seminorm φ)
            (summable_one_add_abs_int_sq_inv.mul_left _)).trans_eq ?_)
        rw [tsum_mul_left]; dsimp only [S₀]; ring }

@[simp, grind =]
theorem intDiracComb_apply (φ : 𝓢(ℝ, ℂ)) : intDiracComb φ = ∑' n : ℤ, φ n := by
  rw [intDiracComb]; rfl

/-- Function-level characterization of `Papers.arxiv_2002_02324.intDiracComb`. -/
theorem intDiracComb_def : ⇑intDiracComb = fun φ : 𝓢(ℝ, ℂ) ↦ ∑' n : ℤ, φ n :=
  funext intDiracComb_apply

/-- Classical one-dimensional Poisson summation formula for Schwartz functions:
`∑_{n ∈ ℤ} f(n) = ∑_{n ∈ ℤ} (𝓕 f)(n)`. -/
theorem tsum_int_eq_tsum_fourier (f : 𝓢(ℝ, ℂ)) : (∑' n : ℤ, f n) = ∑' n : ℤ, (𝓕 f) n := by
  simpa [SchwartzMap.fourier_coe] using SchwartzMap.tsum_eq_tsum_fourier f 0

/-- Distributional form of classical one-dimensional Poisson summation: `𝓕 intDiracComb` equals
`intDiracComb`. -/
@[simp]
theorem fourier_intDiracComb : 𝓕 intDiracComb = intDiracComb := by
  ext f
  rw [TemperedDistribution.fourier_apply, intDiracComb_apply, intDiracComb_apply,
    ← tsum_int_eq_tsum_fourier]

end ClassicalPoisson1D

/-! ### 2. Square-Root Node Set and Polynomial Weighted Shell Growth -/

section NodeSetAndGrowth

/-- The signed square-root node set `{±√n : n ∈ ℕ}` in `ℝ`. -/
def sumOfSquaresNodeSet : Set ℝ := {t : ℝ | ∃ n : ℕ, t = Real.sqrt n ∨ t = -Real.sqrt n}

/-- Definitional unfolding of `Papers.arxiv_2002_02324.sumOfSquaresNodeSet`. -/
theorem sumOfSquaresNodeSet_def :
    sumOfSquaresNodeSet = {t : ℝ | ∃ n : ℕ, t = Real.sqrt n ∨ t = -Real.sqrt n} := by
  rw [sumOfSquaresNodeSet]

@[simp, grind =]
theorem mem_sumOfSquaresNodeSet {t : ℝ} :
    t ∈ sumOfSquaresNodeSet ↔ ∃ n : ℕ, t = Real.sqrt n ∨ t = -Real.sqrt n := by
  rw [sumOfSquaresNodeSet_def]; rfl

/-- Zero belongs to `sumOfSquaresNodeSet` as `√0`. -/
@[grind .]
theorem zero_mem_sumOfSquaresNodeSet : (0 : ℝ) ∈ sumOfSquaresNodeSet := ⟨0, Or.inl (by simp)⟩

/-- Every nonnegative square root `√n` belongs to `sumOfSquaresNodeSet`. -/
@[grind .]
theorem sqrt_mem_sumOfSquaresNodeSet (n : ℕ) : Real.sqrt n ∈ sumOfSquaresNodeSet := ⟨n, Or.inl rfl⟩

/-- Every nonpositive square root `-√n` belongs to `sumOfSquaresNodeSet`. -/
@[grind .]
theorem neg_sqrt_mem_sumOfSquaresNodeSet (n : ℕ) : -Real.sqrt n ∈ sumOfSquaresNodeSet :=
  ⟨n, Or.inr rfl⟩

/-- `sumOfSquaresNodeSet` is symmetric under negation on `ℝ`. -/
@[grind =]
theorem neg_mem_sumOfSquaresNodeSet_iff {t : ℝ} :
    -t ∈ sumOfSquaresNodeSet ↔ t ∈ sumOfSquaresNodeSet := by
  simp only [mem_sumOfSquaresNodeSet]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩, fun ⟨n, hn⟩ ↦ ⟨n, ?_⟩⟩
  · exact hn.elim (fun h ↦ Or.inr (neg_eq_iff_eq_neg.mp h)) (fun h ↦ Or.inl (neg_inj.mp h))
  · exact hn.elim (fun h ↦ Or.inr (by rw [h])) (fun h ↦ Or.inl (by rw [h, neg_neg]))

/-- The signed square-root node set `{±√n : n ∈ ℕ}` is locally finite in `ℝ`. -/
theorem isLocallyFiniteSet_sumOfSquaresNodeSet : IsLocallyFiniteSet sumOfSquaresNodeSet := by
  rw [isLocallyFiniteSet_iff_inter_closedBall_finite]
  intro R
  let M : ℕ := ⌈max 0 R⌉₊ ^ 2
  refine (((Finset.range (M + 1)).image fun n : ℕ ↦ Real.sqrt n) ∪
    ((Finset.range (M + 1)).image fun n : ℕ ↦ -Real.sqrt n)).finite_toSet.subset ?_
  rintro t ⟨⟨n, rfl | rfl⟩, htR⟩ <;> rw [Metric.mem_closedBall, dist_zero_right] at htR
  · have hle : Real.sqrt n ≤ (⌈max 0 R⌉₊ : ℝ) :=
      (by simpa [Real.norm_of_nonneg (Real.sqrt_nonneg n)] using htR : Real.sqrt n ≤ R).trans
        ((le_max_right 0 R).trans (Nat.le_ceil _))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg n) hle 2
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    have hn_le : n ≤ M := by exact_mod_cast hsq
    exact Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))
  · have hle : Real.sqrt n ≤ (⌈max 0 R⌉₊ : ℝ) :=
      (by simpa [norm_neg, Real.norm_of_nonneg (Real.sqrt_nonneg n)] using htR :
        Real.sqrt n ≤ R).trans ((le_max_right 0 R).trans (Nat.le_ceil _))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg n) hle 2
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    have hn_le : n ≤ M := by exact_mod_cast hsq
    exact Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))

/-- The signed square-root node set `{±√n : n ∈ ℕ}` is closed in `ℝ`. -/
theorem isClosed_sumOfSquaresNodeSet : IsClosed sumOfSquaresNodeSet :=
  isLocallyFiniteSet_sumOfSquaresNodeSet.isClosed

/-- Explicit polynomial upper bound for the inverse-square-root weighted shell sum: for `1 ≤ N`,
`∑_{n=1}^N r_k(n) / √n ≤ 3^k N^{k/2}`. -/
theorem sum_Icc_sumOfSquaresCount_div_sqrt_le_three_pow_mul_rpow (k : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (sumOfSquaresCount k n : ℝ) / Real.sqrt n) ≤
      (3 : ℝ) ^ k * (N : ℝ) ^ ((k : ℝ) / 2) := by
  refine (Finset.sum_le_sum fun n hn ↦ div_le_self (Nat.cast_nonneg _) ?_).trans
    (sum_Icc_sumOfSquaresCount_le_three_pow_mul_rpow k hN)
  exact Real.one_le_sqrt.mpr (by exact_mod_cast (Finset.mem_Icc.mp hn).1)

/-- Polynomial growth bound for `∑_{n=1}^N r_k(n) n^{-1/2}`: there exists `C > 0` such that
`∑_{n=1}^N r_k(n) / √n ≤ C N^{k/2}` for every `N ≥ 1`. -/
theorem exists_sum_Icc_sumOfSquaresCount_div_sqrt_le_rpow (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, (sumOfSquaresCount k n : ℝ) / Real.sqrt n) ≤
        C * (N : ℝ) ^ ((k : ℝ) / 2) :=
  ⟨(3 : ℝ) ^ k, by positivity,
    fun _ hN ↦ sum_Icc_sumOfSquaresCount_div_sqrt_le_three_pow_mul_rpow k hN⟩

end NodeSetAndGrowth

/-! ### 3. Concrete Sum-of-$k$-Squares Distribution $\sigma_k$ -/

section TemperedShellSeries

private lemma shell_iteratedDeriv_le_sup_seminorm (k : ℕ) {J j : ℕ} (hj : j ≤ J) (s : ℝ)
    (n : ℕ) (φ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : |x| = Real.sqrt (n + 1)) :
    (sumOfSquaresCount k (n + 1) : ℝ) * (((n : ℝ) + 1) ^ s) * ‖iteratedDeriv j (φ : ℝ → ℂ) x‖ ≤
      ((3 : ℝ) ^ k * (1 / ((n : ℝ) + 1) ^ 2)) *
        ((Finset.Iic (2 * (k + ⌈max s 0⌉₊ + 2), J)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
  let M : ℕ := ⌈max s 0⌉₊
  let d : ℕ := k + M + 2
  set t : ℝ := (n : ℝ) + 1
  set P : ℝ := ((Finset.Iic (2 * d, J)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ
  have hcnt : (sumOfSquaresCount k (n + 1) : ℝ) ≤ (3 : ℝ) ^ k * t ^ k := by
    have hnat : sumOfSquaresCount k (n + 1) ≤ (3 * (n + 1)) ^ k :=
      (sumOfSquaresCount_le_pow_two_mul_sqrt_add_one k (n + 1)).trans
        (Nat.pow_le_pow_left (by have := Nat.sqrt_le_self (n + 1); omega) k)
    exact (show (sumOfSquaresCount k (n + 1) : ℝ) ≤ ((3 * (n + 1) : ℕ) : ℝ) ^ k by
      exact_mod_cast hnat).trans_eq (by rw [show ((3 * (n + 1) : ℕ) : ℝ) = 3 * t by simp [t],
        mul_pow])
  have hrpow : t ^ s ≤ t ^ M :=
    (Real.rpow_le_rpow_of_exponent_le (by simp [t])
      ((le_max_left s 0).trans (Nat.le_ceil _))).trans_eq (Real.rpow_natCast t M)
  have hschwartz : t ^ d * ‖iteratedDeriv j (φ : ℝ → ℂ) x‖ ≤ P := by
    have hpow : |x| ^ (2 * d) = t ^ d := by rw [hx, pow_mul, Real.sq_sqrt (by positivity)]
    have hmem : (2 * d, j) ∈ Finset.Iic (2 * d, J) := Finset.mem_Iic.mpr ⟨le_rfl, hj⟩
    have hsem : SchwartzMap.seminorm ℂ (2 * d) j φ ≤ P := by
      have hsup := Seminorm.le_def.mp
        (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) hmem) φ
      rwa [SchwartzMap.schwartzSeminormFamily_apply] at hsup
    rw [← hpow]; exact (φ.le_seminorm' ℂ (2 * d) j x).trans hsem
  rw [show (3 : ℝ) ^ k * (1 / t ^ 2) * P = ((3 : ℝ) ^ k * P) / t ^ 2 by ring,
    le_div_iff₀ (by positivity : 0 < t ^ 2)]
  calc (sumOfSquaresCount k (n + 1) : ℝ) * t ^ s * ‖iteratedDeriv j (φ : ℝ → ℂ) x‖ * t ^ 2
      ≤ ((3 : ℝ) ^ k * t ^ k) * t ^ M * ‖iteratedDeriv j (φ : ℝ → ℂ) x‖ * t ^ 2 := by gcongr
    _ = (3 : ℝ) ^ k * (t ^ d * ‖iteratedDeriv j (φ : ℝ → ℂ) x‖) := by
        have htd : t ^ d = t ^ k * t ^ M * t ^ 2 := by dsimp only [d]; rw [pow_add, pow_add]
        rw [htd]; ring
    _ ≤ (3 : ℝ) ^ k * P := by gcongr

private lemma shell_pair_le_sup_seminorm (k : ℕ) {J j : ℕ} (hj : j ≤ J) (s : ℝ)
    (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    (sumOfSquaresCount k (n + 1) : ℝ) * (((n : ℝ) + 1) ^ s) *
        (‖iteratedDeriv j (φ : ℝ → ℂ) (Real.sqrt (n + 1))‖ +
          ‖iteratedDeriv j (φ : ℝ → ℂ) (-Real.sqrt (n + 1))‖) ≤
      (2 * (3 : ℝ) ^ k * (1 / ((n : ℝ) + 1) ^ 2)) *
        ((Finset.Iic (2 * (k + ⌈max s 0⌉₊ + 2), J)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
  have hp := shell_iteratedDeriv_le_sup_seminorm k hj s n φ
    (x := Real.sqrt (n + 1)) (abs_of_nonneg (Real.sqrt_nonneg _))
  have hn := shell_iteratedDeriv_le_sup_seminorm k hj s n φ
    (x := -Real.sqrt (n + 1)) (by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)])
  linarith

private def seriesTemperedDist (T : ℕ → 𝓢'(ℝ, ℂ)) (s : Finset (ℕ × ℕ)) (u : ℕ → ℝ)
    (hu_nn : ∀ n : ℕ, 0 ≤ u n) (hu : Summable u)
    (hbound : ∀ (n : ℕ) (φ : 𝓢(ℝ, ℂ)),
      ‖T n φ‖ ≤ u n * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ) : 𝓢'(ℝ, ℂ) :=
  have hsum_norm : ∀ φ : 𝓢(ℝ, ℂ), Summable fun n : ℕ ↦ ‖T n φ‖ := fun φ ↦
    (hu.mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hbound n φ)
  let Φ : 𝓢(ℝ, ℂ) →ₗ[ℂ] ℂ :=
    { toFun φ := ∑' n : ℕ, T n φ
      map_add' φ ψ := by
        simp only [map_add]; exact (hsum_norm φ).of_norm.tsum_add (hsum_norm ψ).of_norm
      map_smul' c φ := by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]; exact tsum_mul_left }
  ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _
    { toLinearMap := Φ
      cont := by
        let C : ℝ := ∑' n : ℕ, u n
        refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ ℝ ℂ)
          (norm_withSeminorms ℂ ℂ) Φ (fun _ ↦ ⟨s, ⟨C, tsum_nonneg hu_nn⟩, fun φ ↦ ?_⟩)
        change ‖Φ φ‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ
        refine (norm_tsum_le_tsum_norm (hsum_norm φ)).trans
          (((hsum_norm φ).tsum_le_tsum (fun n ↦ hbound n φ) (hu.mul_right _)).trans_eq ?_)
        rw [tsum_mul_right] }

private lemma seriesTemperedDist_apply (T : ℕ → 𝓢'(ℝ, ℂ)) (s : Finset (ℕ × ℕ)) (u : ℕ → ℝ)
    (hu_nn : ∀ n : ℕ, 0 ≤ u n) (hu : Summable u)
    (hbound : ∀ (n : ℕ) (φ : 𝓢(ℝ, ℂ)),
      ‖T n φ‖ ≤ u n * (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ) (φ : 𝓢(ℝ, ℂ)) :
    seriesTemperedDist T s u hu_nn hu hbound φ = ∑' n : ℕ, T n φ := by
  rw [seriesTemperedDist]; rfl

private lemma tsupport_iteratedDeriv_complex_subset (j : ℕ) (f : ℝ → ℂ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j generalizing f with
  | zero => rw [iteratedDeriv_zero]
  | succ j ih => rw [iteratedDeriv_succ']; exact (ih (deriv f)).trans tsupport_deriv_subset

private lemma temperedDeltaDeriv_eq_zero_of_notMem_tsupport {a : ℝ} (j : ℕ) {φ : 𝓢(ℝ, ℂ)}
    (ha : a ∉ tsupport (φ : ℝ → ℂ)) : temperedDeltaDeriv a j φ = 0 := by
  rw [temperedDeltaDeriv_apply, image_eq_zero_of_notMem_tsupport
    (fun hm ↦ ha (tsupport_iteratedDeriv_complex_subset j (φ : ℝ → ℂ) hm)), mul_zero]

private lemma dsupport_subset_sumOfSquaresNodeSet_of_vanishing {u : 𝓢'(ℝ, ℂ)}
    (hvan : ∀ φ : 𝓢(ℝ, ℂ), tsupport (φ : ℝ → ℂ) ⊆ sumOfSquaresNodeSetᶜ → u φ = 0) :
    Distribution.dsupport u ⊆ sumOfSquaresNodeSet :=
  Set.disjoint_compl_left_iff_subset.mp <|
    (TemperedDistribution.isVanishingOn_iff_disjoint_dsupport u
      isClosed_sumOfSquaresNodeSet.isOpen_compl).mp hvan

end TemperedShellSeries

section SumOfSquaresSigma

private def sigmaShellTermDist (k n : ℕ) : 𝓢'(ℝ, ℂ) :=
  ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) •
    (temperedDeltaDeriv (Real.sqrt (n + 1)) 0 - temperedDeltaDeriv (-Real.sqrt (n + 1)) 0)

private lemma norm_sigmaShellTermDist_le (k n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    ‖sigmaShellTermDist k n φ‖ ≤
      (2 * (3 : ℝ) ^ k * (1 / ((n : ℝ) + 1) ^ 2)) *
        ((Finset.Iic (2 * (k + ⌈max (-(1 / 2 : ℝ)) 0⌉₊ + 2), 0)).sup
          (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
  have hsqrt : (sumOfSquaresCount k (n + 1) : ℝ) / Real.sqrt (n + 1) =
      (sumOfSquaresCount k (n + 1) : ℝ) * (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) := by
    rw [div_eq_mul_inv (sumOfSquaresCount k (n + 1) : ℝ),
      Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1), Real.sqrt_eq_rpow]
  have hb := shell_pair_le_sup_seminorm k (J := 0) (j := 0) le_rfl (-(1 / 2 : ℝ)) n φ
  rw [iteratedDeriv_zero] at hb
  dsimp only [sigmaShellTermDist]
  rw [smul_apply, sub_apply, smul_eq_mul, temperedDeltaDeriv_apply, temperedDeltaDeriv_apply,
    iteratedDeriv_zero, pow_zero, one_mul, one_mul, norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), hsqrt]
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans hb

/-- The sum-of-`k`-squares tempered distribution
`σ_k = -2 δ'_0 + ∑_{n=1}^∞ (r_k(n) / √n) (δ_{√n} - δ_{-√n})` in `𝓢'(ℝ, ℂ)`. -/
def sumOfSquaresSigmaDist (k : ℕ) : 𝓢'(ℝ, ℂ) :=
  (-2 : ℂ) • temperedDeltaDeriv 0 1 +
    seriesTemperedDist (sigmaShellTermDist k)
      (Finset.Iic (2 * (k + ⌈max (-(1 / 2 : ℝ)) 0⌉₊ + 2), 0))
      (fun n ↦ 2 * (3 : ℝ) ^ k * (1 / ((n : ℝ) + 1) ^ 2))
      (fun _ ↦ by positivity) (summable_inv_add_one_sq.mul_left _) (norm_sigmaShellTermDist_le k)

/-- Summability of `n ↦ (r_k(n+1) / √(n+1)) * φ(√(n+1))` for any `φ ∈ 𝓢(ℝ, ℂ)`. -/
theorem summable_sumOfSquaresCount_div_sqrt_mul_apply (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℕ ↦
      ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) * φ (Real.sqrt (n + 1)) := by
  refine Summable.of_norm ((summable_sumOfSquaresCount_mul_rpow_mul_norm_iteratedDeriv_sqrt k 0
    (-(1 / 2 : ℝ)) φ).congr fun n ↦ ?_)
  rw [iteratedDeriv_zero, norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv (sumOfSquaresCount k (n + 1) : ℝ),
    Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1), Real.sqrt_eq_rpow]

/-- Summability of `n ↦ (r_k(n+1) / √(n+1)) * (φ(√(n+1)) - φ(-√(n+1)))` for any `φ ∈ 𝓢(ℝ, ℂ)`. -/
theorem summable_sumOfSquaresSigma_term (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℕ ↦ ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
      (φ (Real.sqrt (n + 1)) - φ (-Real.sqrt (n + 1))) := by
  have hpos := summable_sumOfSquaresCount_div_sqrt_mul_apply k φ
  have hneg : Summable fun n : ℕ ↦
      ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) * φ (-Real.sqrt (n + 1)) := by
    simpa using summable_sumOfSquaresCount_div_sqrt_mul_apply k (reflectSchwartzCLE ℝ φ)
  exact (hpos.sub hneg).congr fun _ ↦ by ring

/-- Evaluation of `sumOfSquaresSigmaDist k` in terms of `temperedDeltaDeriv` at `0` and
`±√(n+1)`. -/
theorem sumOfSquaresSigmaDist_apply_temperedDeltaDeriv (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    sumOfSquaresSigmaDist k φ = -2 * temperedDeltaDeriv 0 1 φ +
      ∑' n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
        (temperedDeltaDeriv (Real.sqrt (n + 1)) 0 φ -
          temperedDeltaDeriv (-Real.sqrt (n + 1)) 0 φ) := by
  rw [sumOfSquaresSigmaDist, add_apply, smul_apply, smul_eq_mul, seriesTemperedDist_apply]; rfl

@[simp, grind =]
theorem sumOfSquaresSigmaDist_apply (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    sumOfSquaresSigmaDist k φ = 2 * deriv (φ : ℝ → ℂ) 0 +
      ∑' n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
        (φ (Real.sqrt (n + 1)) - φ (-Real.sqrt (n + 1))) := by
  rw [sumOfSquaresSigmaDist_apply_temperedDeltaDeriv, temperedDeltaDeriv_apply, pow_one,
    iteratedDeriv_one]
  exact congrArg₂ (· + ·) (by ring) (tsum_congr fun _ ↦ by simp)

/-- Function-level characterization of `Papers.arxiv_2002_02324.sumOfSquaresSigmaDist`. -/
theorem sumOfSquaresSigmaDist_def (k : ℕ) :
    ⇑(sumOfSquaresSigmaDist k) = fun φ : 𝓢(ℝ, ℂ) ↦ 2 * deriv (φ : ℝ → ℂ) 0 +
      ∑' n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
        (φ (Real.sqrt (n + 1)) - φ (-Real.sqrt (n + 1))) :=
  funext (sumOfSquaresSigmaDist_apply k)

/-- On an odd Schwartz function `φ`, `sumOfSquaresSigmaDist k φ` equals
`2 * (φ'(0) + ∑_{n=0}^∞ (r_k(n+1) / √(n+1)) φ(√(n+1)))`. -/
theorem sumOfSquaresSigmaDist_apply_of_odd (k : ℕ) {φ : 𝓢(ℝ, ℂ)} (hφ : ∀ t : ℝ, φ (-t) = -φ t) :
    sumOfSquaresSigmaDist k φ = 2 * (deriv (φ : ℝ → ℂ) 0 +
      ∑' n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
        φ (Real.sqrt (n + 1))) := by
  rw [sumOfSquaresSigmaDist_apply, mul_add, ← tsum_mul_left]
  exact congrArg _ (tsum_congr fun n ↦ by rw [hφ (Real.sqrt (n + 1))]; ring)

/-- Radial projection of the unshifted `k`-dimensional integer lattice comb
`modulatedShiftedComb 0 0` coincides with `sumOfSquaresSigmaDist k`. -/
theorem radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero (k : ℕ) :
    radialSigmaTemperedCLM k (modulatedShiftedComb 0 0) = sumOfSquaresSigmaDist k := by
  ext φ
  rw [radialSigmaTemperedCLM_apply, modulatedShiftedComb_apply, sumOfSquaresSigmaDist_apply]
  have hsum : Summable fun m : Fin k → ℤ ↦ oddPartRadialCLM k φ (MeasureTheory.intLatticePoint m) :=
    (summable_modulatedShiftedComb_term (0 : EuclideanSpace ℝ (Fin k)) 0
      (oddPartRadialCLM k φ)).congr fun _ ↦ by simp
  have heq : (∑' m : Fin k → ℤ,
      Complex.exp (2 * Real.pi * Complex.I *
        (⟪MeasureTheory.intLatticePoint m, (0 : EuclideanSpace ℝ (Fin k))⟫ : ℂ)) *
        oddPartRadialCLM k φ (MeasureTheory.intLatticePoint m + 0)) =
      ∑' m : Fin k → ℤ, oddPartRadialCLM k φ (MeasureTheory.intLatticePoint m) :=
    tsum_congr fun _ ↦ by simp
  rw [heq, tsum_eq_zero_add_tsum_sumOfSquaresCount_mul hsum
    (c := fun n ↦ (φ (Real.sqrt (n + 1)) - φ (-Real.sqrt (n + 1))) / (Real.sqrt (n + 1) : ℂ))]
  · rw [MeasureTheory.intLatticePoint_zero, oddPartRadialCLM_zero]
    exact congrArg _ (tsum_congr fun _ ↦ by ring)
  · intro n m hm
    have hnorm : ‖MeasureTheory.intLatticePoint m‖ = Real.sqrt (n + 1) := by
      simpa [Nat.cast_add_one] using norm_intLatticePoint_eq_sqrt hm
    have hx0 : MeasureTheory.intLatticePoint m ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnorm; exact (Real.sqrt_pos.mpr (by positivity)).ne hnorm
    rw [oddPartRadialCLM_apply_of_ne_zero k φ hx0, hnorm]

/-- For every `k : ℕ`, `sumOfSquaresSigmaDist k` is an odd tempered distribution. -/
theorem isOddTempered_sumOfSquaresSigmaDist (k : ℕ) : IsOddTempered (sumOfSquaresSigmaDist k) := by
  rw [← radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero k]
  exact isOddTempered_radialSigmaTemperedCLM k (modulatedShiftedComb 0 0)

/-- The distributional support of `sumOfSquaresSigmaDist k` is contained in
`sumOfSquaresNodeSet`. -/
theorem dsupport_sumOfSquaresSigmaDist_subset (k : ℕ) :
    Distribution.dsupport (sumOfSquaresSigmaDist k) ⊆ sumOfSquaresNodeSet := by
  refine dsupport_subset_sumOfSquaresNodeSet_of_vanishing fun φ hφ ↦ ?_
  rw [sumOfSquaresSigmaDist_apply_temperedDeltaDeriv,
    temperedDeltaDeriv_eq_zero_of_notMem_tsupport 1 (fun hm ↦ hφ hm zero_mem_sumOfSquaresNodeSet),
    mul_zero, zero_add]
  have hz : ∀ n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
      (temperedDeltaDeriv (Real.sqrt (n + 1)) 0 φ -
        temperedDeltaDeriv (-Real.sqrt (n + 1)) 0 φ) = 0 := fun n ↦ by
    have hp : Real.sqrt ((n : ℝ) + 1) ∉ tsupport (φ : ℝ → ℂ) := fun hm ↦
      hφ hm (by simpa [Nat.cast_add_one] using sqrt_mem_sumOfSquaresNodeSet (n + 1))
    have hn : -Real.sqrt ((n : ℝ) + 1) ∉ tsupport (φ : ℝ → ℂ) := fun hm ↦
      hφ hm (by simpa [Nat.cast_add_one] using neg_sqrt_mem_sumOfSquaresNodeSet (n + 1))
    rw [temperedDeltaDeriv_eq_zero_of_notMem_tsupport 0 hp,
      temperedDeltaDeriv_eq_zero_of_notMem_tsupport 0 hn, sub_zero, mul_zero]
  simp only [hz, tsum_zero]

/-- The distributional support of `sumOfSquaresSigmaDist k` is a locally finite subset of `ℝ`. -/
theorem isLocallyFiniteSet_dsupport_sumOfSquaresSigmaDist (k : ℕ) :
    IsLocallyFiniteSet (Distribution.dsupport (sumOfSquaresSigmaDist k)) :=
  isLocallyFiniteSet_sumOfSquaresNodeSet.mono (dsupport_sumOfSquaresSigmaDist_subset k)

end SumOfSquaresSigma

/-! ### 4. Concrete Dual Distribution and Odd-Dimensional Fourier Transform -/

section SumOfSquaresDual

private def dualShellTermDist (k n : ℕ) : 𝓢'(ℝ, ℂ) :=
  ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) •
    ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
      ((betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ)) •
        ((-1 : ℂ) ^ j • temperedDeltaDeriv (Real.sqrt (n + 1)) j -
          temperedDeltaDeriv (-Real.sqrt (n + 1)) j)

private lemma norm_dualShellTermDist_le (k n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    ‖dualShellTermDist k n φ‖ ≤
      ((∑ j ∈ Finset.range ((k - 3) / 2 + 1), 2 * |betaCoeff j k|) *
          (3 : ℝ) ^ k * (1 / ((n : ℝ) + 1) ^ 2)) *
        ((Finset.Iic (2 * (k + ⌈max ((((k - 3) / 2 : ℕ) : ℝ) + 1) 0⌉₊ + 2), (k - 3) / 2)).sup
          (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
  let J : ℕ := (k - 3) / 2
  let s : ℝ := (J : ℝ) + 1
  set P : ℝ := ((Finset.Iic (2 * (k + ⌈max s 0⌉₊ + 2), J)).sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ
  set t : ℝ := (n : ℝ) + 1
  have ht_pos : 0 < t := by positivity
  dsimp only [dualShellTermDist]
  rw [smul_apply, sum_apply, smul_eq_mul, norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum, show (∑ j ∈ Finset.range (J + 1), 2 * |betaCoeff j k|) *
      (3 : ℝ) ^ k * (1 / t ^ 2) * P =
      ∑ j ∈ Finset.range (J + 1), |betaCoeff j k| * (2 * (3 : ℝ) ^ k * (1 / t ^ 2) * P) by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hrpow : t ^ ((j : ℝ) / 2) / t ^ (((k : ℝ) - 2) / 2) ≤ t ^ s := by
    rw [← Real.rpow_sub ht_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by simp [t]) ?_
    have hj_le : (j : ℝ) ≤ (J : ℝ) := by exact_mod_cast hjJ
    dsimp only [s]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hb := shell_pair_le_sup_seminorm k hjJ s n φ
  rw [smul_apply, sub_apply, smul_apply, smul_eq_mul, smul_eq_mul, temperedDeltaDeriv_apply,
    temperedDeltaDeriv_apply, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
  set δ : ℝ :=
    ‖(-1 : ℂ) ^ j * ((-1 : ℂ) ^ j * iteratedDeriv j (φ : ℝ → ℂ) (Real.sqrt (n + 1))) -
      (-1 : ℂ) ^ j * iteratedDeriv j (φ : ℝ → ℂ) (-Real.sqrt (n + 1))‖
  have hdelta : δ ≤ ‖iteratedDeriv j (φ : ℝ → ℂ) (Real.sqrt (n + 1))‖ +
      ‖iteratedDeriv j (φ : ℝ → ℂ) (-Real.sqrt (n + 1))‖ :=
    (norm_sub_le _ _).trans (by simp)
  calc (sumOfSquaresCount k (n + 1) : ℝ) / t ^ (((k : ℝ) - 2) / 2) *
        (|betaCoeff j k| * t ^ ((j : ℝ) / 2) * δ)
      = |betaCoeff j k| * ((sumOfSquaresCount k (n + 1) : ℝ) *
          (t ^ ((j : ℝ) / 2) / t ^ (((k : ℝ) - 2) / 2)) * δ) := by ring
    _ ≤ |betaCoeff j k| * ((sumOfSquaresCount k (n + 1) : ℝ) * t ^ s *
          (‖iteratedDeriv j (φ : ℝ → ℂ) (Real.sqrt (n + 1))‖ +
            ‖iteratedDeriv j (φ : ℝ → ℂ) (-Real.sqrt (n + 1))‖)) := by gcongr
    _ ≤ |betaCoeff j k| * (2 * (3 : ℝ) ^ k * (1 / t ^ 2) * P) := by gcongr

/-- The dual tempered distribution
`2 i α_k δ_0^{(k-2)} - i ∑_{n=1}^∞ (r_k(n) / n^{(k-2)/2}) ∑_{j=0}^{(k-3)/2} β_{j,k} n^{j/2}
((-1)^j δ_{√n}^{(j)} - δ_{-√n}^{(j)})` in `𝓢'(ℝ, ℂ)`. -/
def sumOfSquaresDualDist (k : ℕ) : 𝓢'(ℝ, ℂ) :=
  (2 * Complex.I * (alphaCoeff k : ℂ)) • temperedDeltaDeriv 0 (k - 2) -
    Complex.I • seriesTemperedDist (dualShellTermDist k)
      (Finset.Iic (2 * (k + ⌈max ((((k - 3) / 2 : ℕ) : ℝ) + 1) 0⌉₊ + 2), (k - 3) / 2))
      (fun n ↦ (∑ j ∈ Finset.range ((k - 3) / 2 + 1), 2 * |betaCoeff j k|) *
        (3 : ℝ) ^ k * (1 / ((n : ℝ) + 1) ^ 2))
      (fun _ ↦ mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
        (by positivity))
      (summable_inv_add_one_sq.mul_left _) (norm_dualShellTermDist_le k)

/-- Summability of the shell series in `sumOfSquaresDualDist k` for any `φ ∈ 𝓢(ℝ, ℂ)`. -/
theorem summable_sumOfSquaresDual_term (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℕ ↦
      ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ j * temperedDeltaDeriv (Real.sqrt (n + 1)) j φ -
              temperedDeltaDeriv (-Real.sqrt (n + 1)) j φ) := by
  have hnorm : Summable fun n : ℕ ↦ ‖dualShellTermDist k n φ‖ :=
    ((summable_inv_add_one_sq.mul_left _).mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_dualShellTermDist_le k n φ)
  exact hnorm.of_norm.congr fun _ ↦ by
    dsimp only [dualShellTermDist]; simp only [smul_apply, sum_apply, sub_apply, smul_eq_mul]

/-- Summability of the positive-node shell series in the odd Schwartz summation formula. -/
theorem summable_sumOfSquaresDual_odd_term (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℕ ↦
      ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
            iteratedDeriv j (ψ : ℝ → ℂ) (Real.sqrt (n + 1)) := by
  refine (summable_sum fun j _ ↦ ?_).congr fun _ ↦ (Finset.mul_sum _ _ _).symm
  let s : ℝ := (j : ℝ) / 2 - ((k : ℝ) - 2) / 2
  refine Summable.of_norm (((summable_sumOfSquaresCount_mul_rpow_mul_norm_iteratedDeriv_sqrt k j
    s ψ).mul_left |betaCoeff j k|).congr fun n ↦ ?_)
  rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_natCast,
    Complex.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    show ((n : ℝ) + 1) ^ s = ((n : ℝ) + 1) ^ ((j : ℝ) / 2) / ((n : ℝ) + 1) ^ (((k : ℝ) - 2) / 2)
      from Real.rpow_sub (by positivity) _ _]
  ring

@[simp, grind =]
theorem sumOfSquaresDualDist_apply (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    sumOfSquaresDualDist k φ =
      2 * Complex.I * (alphaCoeff k : ℂ) * temperedDeltaDeriv 0 (k - 2) φ -
        Complex.I * ∑' n : ℕ,
          ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
            ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
              (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
                ((-1 : ℂ) ^ j * temperedDeltaDeriv (Real.sqrt (n + 1)) j φ -
                  temperedDeltaDeriv (-Real.sqrt (n + 1)) j φ) := by
  rw [sumOfSquaresDualDist, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    seriesTemperedDist_apply]
  exact congrArg (_ - Complex.I * ·) (tsum_congr fun _ ↦ by
    dsimp only [dualShellTermDist]; simp only [smul_apply, sum_apply, sub_apply, smul_eq_mul])

/-- Function-level characterization of `Papers.arxiv_2002_02324.sumOfSquaresDualDist`. -/
theorem sumOfSquaresDualDist_def (k : ℕ) :
    ⇑(sumOfSquaresDualDist k) = fun φ : 𝓢(ℝ, ℂ) ↦
      2 * Complex.I * (alphaCoeff k : ℂ) * temperedDeltaDeriv 0 (k - 2) φ -
        Complex.I * ∑' n : ℕ,
          ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
            ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
              (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
                ((-1 : ℂ) ^ j * temperedDeltaDeriv (Real.sqrt (n + 1)) j φ -
                  temperedDeltaDeriv (-Real.sqrt (n + 1)) j φ) :=
  funext (sumOfSquaresDualDist_apply k)

private lemma iteratedDeriv_neg_point_of_odd {ψ : ℝ → ℂ} (hψ : ∀ t : ℝ, ψ (-t) = -ψ t)
    (j : ℕ) (a : ℝ) : iteratedDeriv j ψ (-a) = -((-1 : ℂ) ^ j * iteratedDeriv j ψ a) := by
  have h := iteratedDeriv_comp_neg j ψ a
  rw [show (fun s : ℝ ↦ ψ (-s)) = -ψ from funext hψ, iteratedDeriv_neg, Complex.real_smul] at h
  push_cast at h
  have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc iteratedDeriv j ψ (-a)
      = (-1 : ℂ) ^ j * ((-1 : ℂ) ^ j * iteratedDeriv j ψ (-a)) := by rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℂ) ^ j * (-iteratedDeriv j ψ a) := by rw [← h]
    _ = -((-1 : ℂ) ^ j * iteratedDeriv j ψ a) := by ring

/-- Evaluation of `sumOfSquaresDualDist k` on an odd Schwartz function `ψ` for odd `k ≥ 3`. -/
theorem sumOfSquaresDualDist_apply_of_odd {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k) {ψ : 𝓢(ℝ, ℂ)}
    (hψ : ∀ t : ℝ, ψ (-t) = -ψ t) :
    sumOfSquaresDualDist k ψ =
      -2 * (Complex.I * (alphaCoeff k : ℂ) * iteratedDeriv (k - 2) (ψ : ℝ → ℂ) 0 +
        Complex.I * ∑' n : ℕ,
          ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
            ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
              (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
                iteratedDeriv j (ψ : ℝ → ℂ) (Real.sqrt (n + 1))) := by
  have hk2_odd : Odd (k - 2) := by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m - 1, by omega⟩
  rw [sumOfSquaresDualDist_apply, temperedDeltaDeriv_apply, hk2_odd.neg_one_pow]
  have htsum : (∑' n : ℕ,
      ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ j * temperedDeltaDeriv (Real.sqrt (n + 1)) j ψ -
              temperedDeltaDeriv (-Real.sqrt (n + 1)) j ψ)) =
      2 * ∑' n : ℕ,
        ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
          ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
            (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
              iteratedDeriv j (ψ : ℝ → ℂ) (Real.sqrt (n + 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hj_sum : ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
        (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ j * temperedDeltaDeriv (Real.sqrt (n + 1)) j ψ -
            temperedDeltaDeriv (-Real.sqrt (n + 1)) j ψ) =
        2 * ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
            iteratedDeriv j (ψ : ℝ → ℂ) (Real.sqrt (n + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq : (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [temperedDeltaDeriv_apply, temperedDeltaDeriv_apply,
        iteratedDeriv_neg_point_of_odd hψ j (Real.sqrt (n + 1))]
      linear_combination (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
        (2 * iteratedDeriv j (ψ : ℝ → ℂ) (Real.sqrt (n + 1))) * hsq
    rw [hj_sum]; ring
  rw [htsum]; ring

private lemma sqrt_pow_eq_rpow_div_two (n p : ℕ) :
    (Real.sqrt ((n : ℝ) + 1)) ^ p = ((n : ℝ) + 1) ^ ((p : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf

/-- One-dimensional distributional Fourier transform of `sumOfSquaresSigmaDist k` in odd
dimensions `k ≥ 3`: `𝓕 (sumOfSquaresSigmaDist k) = sumOfSquaresDualDist k`. -/
theorem fourier_sumOfSquaresSigmaDist {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k) :
    𝓕 (sumOfSquaresSigmaDist k) = sumOfSquaresDualDist k := by
  refine TemperedDistribution.toDistributionLM_injective ?_
  have hμ_hat : TemperedDistribution.toDistributionLM
      (𝓕 (modulatedShiftedComb (0 : EuclideanSpace ℝ (Fin k)) 0)) =
      atomicDistribution (modulatedShiftedWeight 0 0)
        (isLocallyFiniteSet_modulatedShiftedWeight 0 0) := by
    rw [fourier_modulatedShiftedComb_zero_zero, toDistributionLM_modulatedShiftedComb]
  rw [← radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero k,
    toDistributionLM_fourier_radialSigmaTemperedCLM hk_odd hk_ge
      (isLocallyFiniteSet_modulatedShiftedWeight 0 0) hμ_hat]
  ext φ
  rw [radialDualDist_modulatedShiftedWeight_apply, modulatedShiftedWeight_zero_left_apply_zero,
    TemperedDistribution.toDistributionLM_apply, sumOfSquaresDualDist_apply]
  let F : (Fin k → ℤ) → ℂ := fun m ↦
    if MeasureTheory.intLatticePoint m + (0 : EuclideanSpace ℝ (Fin k)) = 0 then (0 : ℂ)
    else (Complex.exp (2 * Real.pi * Complex.I *
        (⟪MeasureTheory.intLatticePoint m, (0 : EuclideanSpace ℝ (Fin k))⟫ : ℂ)) /
      (‖MeasureTheory.intLatticePoint m + 0‖ : ℂ) ^ (k - 2)) *
      ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
        (betaCoeff j k : ℂ) * (‖MeasureTheory.intLatticePoint m + 0‖ : ℂ) ^ j *
          ((-1 : ℂ) ^ j * complexDeltaDeriv ‖MeasureTheory.intLatticePoint m + 0‖ j φ -
            complexDeltaDeriv (-‖MeasureTheory.intLatticePoint m + 0‖) j φ)
  have hfin : (Function.support F).Finite :=
    ((finite_support_radialDualTerm k (isLocallyFiniteSet_modulatedShiftedWeight 0 0)
      φ).preimage MeasureTheory.intLatticePoint_injective.injOn).subset fun m hm ↦ by
      rw [Set.mem_preimage, Function.mem_support]; rw [Function.mem_support] at hm
      simpa [F, modulatedShiftedWeight_zero_zero_intLatticePoint] using hm
  have hsum : Summable F := summable_of_ne_finset_zero (s := hfin.toFinset) fun m hm ↦ by
    rwa [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hm
  have h0 : complexDeltaDeriv 0 (k - 2) φ =
      temperedDeltaDeriv 0 (k - 2) (TestFunction.toSchwartzCLM φ) := by
    rw [← toDistributionLM_temperedDeltaDeriv, TemperedDistribution.toDistributionLM_apply]
  change 2 * Complex.I * 1 * (alphaCoeff k : ℂ) * complexDeltaDeriv 0 (k - 2) φ -
    Complex.I * ∑' m : Fin k → ℤ, F m = _
  rw [h0, mul_one, tsum_eq_zero_add_tsum_sumOfSquaresCount_mul hsum
    (c := fun n ↦ (1 / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
      ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
        (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ j *
              temperedDeltaDeriv (Real.sqrt (n + 1)) j (TestFunction.toSchwartzCLM φ) -
            temperedDeltaDeriv (-Real.sqrt (n + 1)) j (TestFunction.toSchwartzCLM φ)))]
  · simp only [F, MeasureTheory.intLatticePoint_zero, add_zero, ↓reduceIte, zero_add]
    exact congrArg (_ - Complex.I * ·) (tsum_congr fun _ ↦ by ring)
  · intro n m hm
    have hnorm : ‖MeasureTheory.intLatticePoint m‖ = Real.sqrt ((n : ℝ) + 1) := by
      simpa [Nat.cast_add_one] using norm_intLatticePoint_eq_sqrt hm
    have hx0 : MeasureTheory.intLatticePoint m ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hnorm; exact (Real.sqrt_pos.mpr (by positivity)).ne hnorm
    have hpow_k : (‖MeasureTheory.intLatticePoint m‖ : ℂ) ^ (k - 2) =
        (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) := by
      rw [hnorm, ← Complex.ofReal_pow, sqrt_pow_eq_rpow_div_two n (k - 2),
        Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
    simp only [F, add_zero, hx0, ↓reduceIte, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, hpow_k]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hpow_j : (‖MeasureTheory.intLatticePoint m‖ : ℂ) ^ j =
        (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) := by
      rw [hnorm, ← Complex.ofReal_pow, sqrt_pow_eq_rpow_div_two n j]
    rw [hpow_j, hnorm, ← toDistributionLM_temperedDeltaDeriv, ← toDistributionLM_temperedDeltaDeriv,
      TemperedDistribution.toDistributionLM_apply, TemperedDistribution.toDistributionLM_apply]

/-- In odd dimensions `k ≥ 3`, `sumOfSquaresDualDist k` is an odd tempered distribution. -/
theorem isOddTempered_sumOfSquaresDualDist {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k) :
    IsOddTempered (sumOfSquaresDualDist k) := by
  rw [← fourier_sumOfSquaresSigmaDist hk_odd hk_ge]
  exact (isOddTempered_sumOfSquaresSigmaDist k).fourier

/-- For every `k : ℕ`, the distributional support of `sumOfSquaresDualDist k` is contained in
`sumOfSquaresNodeSet`. -/
theorem dsupport_sumOfSquaresDualDist_subset (k : ℕ) :
    Distribution.dsupport (sumOfSquaresDualDist k) ⊆ sumOfSquaresNodeSet := by
  refine dsupport_subset_sumOfSquaresNodeSet_of_vanishing fun φ hφ ↦ ?_
  rw [sumOfSquaresDualDist_apply, temperedDeltaDeriv_eq_zero_of_notMem_tsupport (k - 2)
    (fun hm ↦ hφ hm zero_mem_sumOfSquaresNodeSet), mul_zero, zero_sub]
  have hz : ∀ n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) /
      (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
      ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
        (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ j * temperedDeltaDeriv (Real.sqrt (n + 1)) j φ -
            temperedDeltaDeriv (-Real.sqrt (n + 1)) j φ) = 0 := fun n ↦ by
    have hp : Real.sqrt ((n : ℝ) + 1) ∉ tsupport (φ : ℝ → ℂ) := fun hm ↦
      hφ hm (by simpa [Nat.cast_add_one] using sqrt_mem_sumOfSquaresNodeSet (n + 1))
    have hn : -Real.sqrt ((n : ℝ) + 1) ∉ tsupport (φ : ℝ → ℂ) := fun hm ↦
      hφ hm (by simpa [Nat.cast_add_one] using neg_sqrt_mem_sumOfSquaresNodeSet (n + 1))
    rw [Finset.sum_eq_zero fun j _ ↦ by
      rw [temperedDeltaDeriv_eq_zero_of_notMem_tsupport j hp,
        temperedDeltaDeriv_eq_zero_of_notMem_tsupport j hn]; simp, mul_zero]
  simp only [hz, tsum_zero, mul_zero, neg_zero]

/-- In odd dimensions `k ≥ 3`, `dsupport (𝓕 (sumOfSquaresSigmaDist k)) ⊆ sumOfSquaresNodeSet`. -/
theorem dsupport_fourier_sumOfSquaresSigmaDist_subset {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k) :
    Distribution.dsupport (𝓕 (sumOfSquaresSigmaDist k) : 𝓢'(ℝ, ℂ)) ⊆ sumOfSquaresNodeSet := by
  rw [fourier_sumOfSquaresSigmaDist hk_odd hk_ge]
  exact dsupport_sumOfSquaresDualDist_subset k

/-- In odd dimensions `k ≥ 3`, `dsupport (𝓕 (sumOfSquaresSigmaDist k))` is locally finite in `ℝ`. -/
theorem isLocallyFiniteSet_dsupport_fourier_sumOfSquaresSigmaDist {k : ℕ} (hk_odd : Odd k)
    (hk_ge : 3 ≤ k) :
    IsLocallyFiniteSet (Distribution.dsupport (𝓕 (sumOfSquaresSigmaDist k) : 𝓢'(ℝ, ℂ))) :=
  isLocallyFiniteSet_sumOfSquaresNodeSet.mono
    (dsupport_fourier_sumOfSquaresSigmaDist_subset hk_odd hk_ge)

private lemma sum_range_two_betaCoeff_five (n : ℕ) (A : ℕ → ℂ) :
    ∑ j ∈ Finset.range 2,
        (betaCoeff j 5 : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) * A j =
      (1 / (2 * (Real.pi : ℂ))) * (A 0 - (Real.sqrt (n + 1) : ℂ) * A 1) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    betaCoeff_zero_five, betaCoeff_one_five, Nat.cast_zero, zero_div, Real.rpow_zero,
    Complex.ofReal_one, mul_one, Nat.cast_one]
  rw [← Real.sqrt_eq_rpow]; push_cast; field_simp [hpi]; ring

private def fiveShellTermDist (n : ℕ) : 𝓢'(ℝ, ℂ) :=
  ((sumOfSquaresCount 5 (n + 1) : ℂ) / (((n + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) •
    ((temperedDeltaDeriv (Real.sqrt (n + 1)) 0 - temperedDeltaDeriv (-Real.sqrt (n + 1)) 0) +
      (Real.sqrt (n + 1) : ℂ) •
        (temperedDeltaDeriv (Real.sqrt (n + 1)) 1 + temperedDeltaDeriv (-Real.sqrt (n + 1)) 1))

private lemma fiveShellTermDist_eq_mul_dual (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    fiveShellTermDist n φ = (2 * (Real.pi : ℂ)) * dualShellTermDist 5 n φ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h52 : (((5 : ℕ) : ℝ) - 2) / 2 = (3 : ℝ) / 2 := by norm_num
  dsimp only [fiveShellTermDist, dualShellTermDist]
  simp only [smul_apply, add_apply, sub_apply, sum_apply, smul_eq_mul,
    show (5 - 3) / 2 + 1 = 2 by omega, h52]
  rw [sum_range_two_betaCoeff_five n (fun j ↦
    (-1 : ℂ) ^ j * temperedDeltaDeriv (Real.sqrt (n + 1)) j φ -
      temperedDeltaDeriv (-Real.sqrt (n + 1)) j φ)]
  simp only [pow_zero, one_mul, pow_one]; field_simp [hpi]; ring

private lemma norm_fiveShellTermDist_le (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    ‖fiveShellTermDist n φ‖ ≤
      (2 * Real.pi * ((∑ j ∈ Finset.range 2, 2 * |betaCoeff j 5|) *
          (3 : ℝ) ^ 5 * (1 / ((n : ℝ) + 1) ^ 2))) *
        ((Finset.Iic (2 * (5 + ⌈max ((((5 - 3) / 2 : ℕ) : ℝ) + 1) 0⌉₊ + 2), (5 - 3) / 2)).sup
          (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
  rw [fiveShellTermDist_eq_mul_dual, norm_mul,
    show ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi by
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]]
  refine (mul_le_mul_of_nonneg_left (norm_dualShellTermDist_le 5 n φ)
    (mul_nonneg zero_le_two Real.pi_pos.le)).trans_eq ?_
  rw [show (5 - 3) / 2 + 1 = 2 by omega]; ring

/-- The explicit five-squares dual tempered distribution
`-(i / (3π)) δ'''_0 - (i / (2π)) ∑_{n=1}^∞ (r_5(n) / n^{3/2})
[(δ_{√n} - δ_{-√n}) + √n (δ'_{√n} + δ'_{-√n})]` in `𝓢'(ℝ, ℂ)`. -/
def fiveSquaresDualDist : 𝓢'(ℝ, ℂ) :=
  (-(Complex.I / (3 * Real.pi))) • temperedDeltaDeriv 0 3 -
    (Complex.I / (2 * Real.pi)) • seriesTemperedDist fiveShellTermDist
      (Finset.Iic (2 * (5 + ⌈max ((((5 - 3) / 2 : ℕ) : ℝ) + 1) 0⌉₊ + 2), (5 - 3) / 2))
      (fun n ↦ 2 * Real.pi * ((∑ j ∈ Finset.range 2, 2 * |betaCoeff j 5|) *
        (3 : ℝ) ^ 5 * (1 / ((n : ℝ) + 1) ^ 2)))
      (fun _ ↦ mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le)
        (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity))
          (by positivity)))
      (summable_inv_add_one_sq.mul_left _ |>.mul_left _) norm_fiveShellTermDist_le

/-- Summability of the shell series in `fiveSquaresDualDist` for any `φ ∈ 𝓢(ℝ, ℂ)`. -/
theorem summable_fiveSquaresDual_term (φ : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℕ ↦
      ((sumOfSquaresCount 5 (n + 1) : ℂ) / (((n + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
        ((temperedDeltaDeriv (Real.sqrt (n + 1)) 0 φ -
            temperedDeltaDeriv (-Real.sqrt (n + 1)) 0 φ) +
          (Real.sqrt (n + 1) : ℂ) *
            (temperedDeltaDeriv (Real.sqrt (n + 1)) 1 φ +
              temperedDeltaDeriv (-Real.sqrt (n + 1)) 1 φ)) := by
  have hnorm : Summable fun n : ℕ ↦ ‖fiveShellTermDist n φ‖ :=
    (((summable_inv_add_one_sq.mul_left _).mul_left _).mul_right _).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ norm_fiveShellTermDist_le n φ)
  exact hnorm.of_norm.congr fun _ ↦ by
    dsimp only [fiveShellTermDist]; simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]

@[simp, grind =]
theorem fiveSquaresDualDist_apply (φ : 𝓢(ℝ, ℂ)) :
    fiveSquaresDualDist φ =
      -(Complex.I / (3 * Real.pi)) * temperedDeltaDeriv 0 3 φ -
        (Complex.I / (2 * Real.pi)) * ∑' n : ℕ,
          ((sumOfSquaresCount 5 (n + 1) : ℂ) / (((n + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
            ((temperedDeltaDeriv (Real.sqrt (n + 1)) 0 φ -
                temperedDeltaDeriv (-Real.sqrt (n + 1)) 0 φ) +
              (Real.sqrt (n + 1) : ℂ) *
                (temperedDeltaDeriv (Real.sqrt (n + 1)) 1 φ +
                  temperedDeltaDeriv (-Real.sqrt (n + 1)) 1 φ)) := by
  rw [fiveSquaresDualDist, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    seriesTemperedDist_apply]
  exact congrArg (_ - (Complex.I / (2 * Real.pi)) * ·) (tsum_congr fun _ ↦ by
    dsimp only [fiveShellTermDist]; simp only [smul_apply, add_apply, sub_apply, smul_eq_mul])

/-- Function-level characterization of `Papers.arxiv_2002_02324.fiveSquaresDualDist`. -/
theorem fiveSquaresDualDist_def :
    ⇑fiveSquaresDualDist = fun φ : 𝓢(ℝ, ℂ) ↦
      -(Complex.I / (3 * Real.pi)) * temperedDeltaDeriv 0 3 φ -
        (Complex.I / (2 * Real.pi)) * ∑' n : ℕ,
          ((sumOfSquaresCount 5 (n + 1) : ℂ) / (((n + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
            ((temperedDeltaDeriv (Real.sqrt (n + 1)) 0 φ -
                temperedDeltaDeriv (-Real.sqrt (n + 1)) 0 φ) +
              (Real.sqrt (n + 1) : ℂ) *
                (temperedDeltaDeriv (Real.sqrt (n + 1)) 1 φ +
                  temperedDeltaDeriv (-Real.sqrt (n + 1)) 1 φ)) :=
  funext fiveSquaresDualDist_apply

/-- At `k = 5`, `sumOfSquaresDualDist 5` reduces to `fiveSquaresDualDist`. -/
theorem sumOfSquaresDualDist_five : sumOfSquaresDualDist 5 = fiveSquaresDualDist := by
  ext φ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [sumOfSquaresDualDist, fiveSquaresDualDist, sub_apply, sub_apply, smul_apply, smul_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    seriesTemperedDist_apply, seriesTemperedDist_apply, alphaCoeff_five, show 5 - 2 = 3 by omega]
  have hpull : (Complex.I / (2 * (Real.pi : ℂ))) * ∑' n : ℕ, fiveShellTermDist n φ =
      Complex.I * ∑' n : ℕ, dualShellTermDist 5 n φ := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by rw [fiveShellTermDist_eq_mul_dual]; field_simp [hpi]
  rw [hpull]; push_cast; field_simp [hpi]; ring

/-- Distributional Fourier transform of `σ_5`: `𝓕 (sumOfSquaresSigmaDist 5) = fiveSquaresDualDist`.
-/
theorem fourier_sumOfSquaresSigmaDist_five :
    𝓕 (sumOfSquaresSigmaDist 5) = fiveSquaresDualDist := by
  rw [fourier_sumOfSquaresSigmaDist ⟨2, by omega⟩ (by omega), sumOfSquaresDualDist_five]

/-- `dsupport (𝓕 (sumOfSquaresSigmaDist 5))` is contained in `sumOfSquaresNodeSet`. -/
theorem dsupport_fourier_sumOfSquaresSigmaDist_five_subset :
    Distribution.dsupport (𝓕 (sumOfSquaresSigmaDist 5) : 𝓢'(ℝ, ℂ)) ⊆ sumOfSquaresNodeSet :=
  dsupport_fourier_sumOfSquaresSigmaDist_subset ⟨2, by omega⟩ (by omega)

private lemma rpow_half_eq_sqrt (n : ℕ) :
    (((n + 1 : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = (Real.sqrt (n + 1) : ℂ) := by
  rw [← Real.sqrt_eq_rpow]

/-- At `k = 3`, `sumOfSquaresDualDist 3` equals `-i • sumOfSquaresSigmaDist 3`. -/
theorem sumOfSquaresDualDist_three :
    sumOfSquaresDualDist 3 = -Complex.I • sumOfSquaresSigmaDist 3 := by
  ext φ
  have h32 : (((3 : ℕ) : ℝ) - 2) / 2 = (1 : ℝ) / 2 := by norm_num
  rw [sumOfSquaresDualDist_apply, smul_apply, smul_eq_mul,
    sumOfSquaresSigmaDist_apply_temperedDeltaDeriv, alphaCoeff_three,
    show 3 - 2 = 1 by omega, show (3 - 3) / 2 + 1 = 1 by omega, h32, mul_add]
  have htsum : (∑' n : ℕ,
      ((sumOfSquaresCount 3 (n + 1) : ℂ) / (((n + 1 : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)) *
        ∑ j ∈ Finset.range 1, (betaCoeff j 3 : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ j * temperedDeltaDeriv (Real.sqrt (n + 1)) j φ -
            temperedDeltaDeriv (-Real.sqrt (n + 1)) j φ)) =
      ∑' n : ℕ, ((sumOfSquaresCount 3 (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
        (temperedDeltaDeriv (Real.sqrt (n + 1)) 0 φ -
          temperedDeltaDeriv (-Real.sqrt (n + 1)) 0 φ) :=
    tsum_congr fun n ↦ by rw [rpow_half_eq_sqrt]; simp
  rw [htsum]; simp only [Complex.ofReal_one, mul_one]; ring

/-- Guinand's distributional self-duality: `𝓕 (sumOfSquaresSigmaDist 3)` equals
`-i • sumOfSquaresSigmaDist 3`. -/
theorem fourier_sumOfSquaresSigmaDist_three :
    𝓕 (sumOfSquaresSigmaDist 3) = -Complex.I • sumOfSquaresSigmaDist 3 := by
  rw [fourier_sumOfSquaresSigmaDist ⟨1, by omega⟩ (by omega), sumOfSquaresDualDist_three]

/-- For every odd dimension `k > 3`, `𝓕 (sumOfSquaresSigmaDist k)` is strictly distinct from
`-i • sumOfSquaresSigmaDist k` due to higher-order Dirac derivatives at the origin. -/
theorem fourier_sumOfSquaresSigmaDist_ne_neg_I_smul {k : ℕ} (hk_odd : Odd k) (hk_gt : 3 < k) :
    𝓕 (sumOfSquaresSigmaDist k) ≠ -Complex.I • sumOfSquaresSigmaDist k := by
  have hk_ge5 : 5 ≤ k := by obtain ⟨m, rfl⟩ := hk_odd; omega
  obtain ⟨φ, hsupp, hderiv_m, hderiv_1⟩ :=
    exists_testFunction_tsupport_Ioo_iteratedDeriv_zero (m := k - 2) (by omega)
  intro heq
  let f : 𝓢(ℝ, ℂ) := TestFunction.toSchwartzCLM φ
  have hf_supp : tsupport (f : ℝ → ℂ) ⊆ Set.Ioo (-1 / 2 : ℝ) (1 / 2) :=
    (tsupport_comp_subset Complex.ofReal_zero (φ : ℝ → ℝ)).trans hsupp
  have hf_val := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u f) heq
  rw [fourier_sumOfSquaresSigmaDist hk_odd (by omega)] at hf_val
  have hshell : ∀ n j : ℕ, temperedDeltaDeriv (Real.sqrt (n + 1)) j f = 0 ∧
      temperedDeltaDeriv (-Real.sqrt (n + 1)) j f = 0 := fun n j ↦ by
    have hge1 : (1 : ℝ) ≤ Real.sqrt (n + 1) :=
      Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨temperedDeltaDeriv_eq_zero_of_notMem_tsupport j fun hm ↦
            by linarith [(Set.mem_Ioo.mp (hf_supp hm)).2],
           temperedDeltaDeriv_eq_zero_of_notMem_tsupport j fun hm ↦
            by linarith [(Set.mem_Ioo.mp (hf_supp hm)).1]⟩
  have h0_one : temperedDeltaDeriv 0 1 f = 0 := by
    rw [← TemperedDistribution.toDistributionLM_apply, toDistributionLM_temperedDeltaDeriv,
      complexDeltaDeriv_apply, iteratedDeriv_one, hderiv_1, Complex.ofReal_zero, mul_zero]
  have hrhs : (-Complex.I • sumOfSquaresSigmaDist k) f = 0 := by
    rw [smul_apply, smul_eq_mul, sumOfSquaresSigmaDist_apply_temperedDeltaDeriv, h0_one]
    have hz : ∀ n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
        (temperedDeltaDeriv (Real.sqrt (n + 1)) 0 f -
          temperedDeltaDeriv (-Real.sqrt (n + 1)) 0 f) = 0 := fun n ↦ by
      rw [(hshell n 0).1, (hshell n 0).2, sub_zero, mul_zero]
    simp only [hz, tsum_zero, mul_zero, add_zero]
  have hlhs : sumOfSquaresDualDist k f =
      2 * Complex.I * (alphaCoeff k : ℂ) * ((-1 : ℂ) ^ (k - 2) * ((k - 2).factorial : ℂ)) := by
    rw [sumOfSquaresDualDist_apply]
    have h0_m : temperedDeltaDeriv 0 (k - 2) f = (-1 : ℂ) ^ (k - 2) * ((k - 2).factorial : ℂ) := by
      rw [← TemperedDistribution.toDistributionLM_apply, toDistributionLM_temperedDeltaDeriv,
        complexDeltaDeriv_apply, hderiv_m, Complex.ofReal_natCast]
    have hz : ∀ n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) /
        (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
            ((-1 : ℂ) ^ j * temperedDeltaDeriv (Real.sqrt (n + 1)) j f -
              temperedDeltaDeriv (-Real.sqrt (n + 1)) j f) = 0 := fun n ↦ by
      rw [Finset.sum_eq_zero fun j _ ↦ by rw [(hshell n j).1, (hshell n j).2]; simp, mul_zero]
    rw [h0_m]; simp only [hz, tsum_zero, mul_zero, sub_zero]
  rw [hlhs, hrhs] at hf_val
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr (alphaCoeff_ne_zero k)))
    (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hf_val

end SumOfSquaresDual

/-! ### 5. Schwartz Summation Formulas and Odd-Distribution Equivalences -/

section SchwartzSummationFormulas

private lemma fourier_apply_fourier_of_odd (τ : 𝓢'(ℝ, ℂ)) {φ : 𝓢(ℝ, ℂ)}
    (hφ : ∀ t : ℝ, φ (-t) = -φ t) : (𝓕 τ) (𝓕 φ) = -τ φ := by
  rw [TemperedDistribution.fourier_apply, fourier_fourier_of_odd hφ, map_neg]

/-- General odd-dimensional Poisson summation formula involving `r_k(n)` for odd Schwartz functions
(`k ≥ 3` odd). -/
theorem deriv_zero_add_tsum_sumOfSquaresCount_odd {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    {φ : 𝓢(ℝ, ℂ)} (hφ : ∀ t : ℝ, φ (-t) = -φ t) :
    deriv (φ : ℝ → ℂ) 0 +
        ∑' n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
          φ (Real.sqrt (n + 1)) =
      Complex.I * (alphaCoeff k : ℂ) * iteratedDeriv (k - 2) ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 +
        Complex.I * ∑' n : ℕ,
          ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
            ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
              (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
                iteratedDeriv j ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (Real.sqrt (n + 1)) := by
  have h := fourier_apply_fourier_of_odd (sumOfSquaresSigmaDist k) hφ
  rw [fourier_sumOfSquaresSigmaDist hk_odd hk_ge,
    sumOfSquaresDualDist_apply_of_odd hk_odd hk_ge (fourier_odd_of_odd hφ),
    sumOfSquaresSigmaDist_apply_of_odd k hφ] at h
  exact mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0) (by linear_combination -h)

/-- Summability of the dual shell series in the five-squares Schwartz summation formula. -/
theorem summable_sumOfSquaresCount_five_div_rpow_mul_fourier (ψ : 𝓢(ℝ, ℂ)) :
    Summable fun n : ℕ ↦
      ((sumOfSquaresCount 5 (n + 1) : ℂ) / (((n + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
        (ψ (Real.sqrt (n + 1)) -
          (Real.sqrt (n + 1) : ℂ) * deriv (ψ : ℝ → ℂ) (Real.sqrt (n + 1))) := by
  have h52 : (((5 : ℕ) : ℝ) - 2) / 2 = (3 : ℝ) / 2 := by norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  refine ((summable_sumOfSquaresDual_odd_term 5 ψ).mul_left (2 * (Real.pi : ℂ))).congr fun n ↦ ?_
  rw [h52, show (5 - 3) / 2 + 1 = 2 by omega, sum_range_two_betaCoeff_five n
    (fun j ↦ iteratedDeriv j (ψ : ℝ → ℂ) (Real.sqrt (n + 1))), iteratedDeriv_zero,
    iteratedDeriv_one]
  field_simp [hpi]

/-- Five-squares Poisson summation formula for odd Schwartz functions on `ℝ`. -/
theorem deriv_zero_add_tsum_sumOfSquaresCount_five_odd {φ : 𝓢(ℝ, ℂ)}
    (hφ : ∀ t : ℝ, φ (-t) = -φ t) :
    deriv (φ : ℝ → ℂ) 0 +
        ∑' n : ℕ, ((sumOfSquaresCount 5 (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
          φ (Real.sqrt (n + 1)) =
      -(Complex.I / (6 * Real.pi)) * iteratedDeriv 3 ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 +
        (Complex.I / (2 * Real.pi)) * ∑' n : ℕ,
          ((sumOfSquaresCount 5 (n + 1) : ℂ) / (((n + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
            ((𝓕 φ : 𝓢(ℝ, ℂ)) (Real.sqrt (n + 1)) -
              (Real.sqrt (n + 1) : ℂ) * deriv ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (Real.sqrt (n + 1))) := by
  have h52 : (((5 : ℕ) : ℝ) - 2) / 2 = (3 : ℝ) / 2 := by norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [deriv_zero_add_tsum_sumOfSquaresCount_odd ⟨2, by omega⟩ (by omega) hφ, alphaCoeff_five,
    show 5 - 2 = 3 by omega, h52, show (5 - 3) / 2 + 1 = 2 by omega]
  have hpull : Complex.I * (∑' n : ℕ,
      ((sumOfSquaresCount 5 (n + 1) : ℂ) / (((n + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
        ∑ j ∈ Finset.range 2, (betaCoeff j 5 : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
          iteratedDeriv j ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (Real.sqrt (n + 1))) =
      (Complex.I / (2 * Real.pi)) * ∑' n : ℕ,
        ((sumOfSquaresCount 5 (n + 1) : ℂ) / (((n + 1 : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
          ((𝓕 φ : 𝓢(ℝ, ℂ)) (Real.sqrt (n + 1)) -
            (Real.sqrt (n + 1) : ℂ) * deriv ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (Real.sqrt (n + 1))) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [sum_range_two_betaCoeff_five n
      (fun j ↦ iteratedDeriv j ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (Real.sqrt (n + 1))),
      iteratedDeriv_zero, iteratedDeriv_one]
    field_simp [hpi]
  rw [hpull]; push_cast; field_simp [hpi]

/-- Guinand's summation formula involving `r_3(n)` for odd Schwartz functions on `ℝ`. -/
theorem deriv_zero_add_tsum_sumOfSquaresCount_three_odd {φ : 𝓢(ℝ, ℂ)}
    (hφ : ∀ t : ℝ, φ (-t) = -φ t) :
    deriv (φ : ℝ → ℂ) 0 +
        ∑' n : ℕ, ((sumOfSquaresCount 3 (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
          φ (Real.sqrt (n + 1)) =
      Complex.I * deriv ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 +
        Complex.I * ∑' n : ℕ, ((sumOfSquaresCount 3 (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
          (𝓕 φ) (Real.sqrt (n + 1)) := by
  have h32 : (((3 : ℕ) : ℝ) - 2) / 2 = (1 : ℝ) / 2 := by norm_num
  rw [deriv_zero_add_tsum_sumOfSquaresCount_odd ⟨1, by omega⟩ (by omega) hφ, alphaCoeff_three,
    show 3 - 2 = 1 by omega, h32, show (3 - 3) / 2 + 1 = 1 by omega, iteratedDeriv_one,
    Complex.ofReal_one, mul_one]
  exact congrArg (_ + Complex.I * ·) (tsum_congr fun _ ↦ by rw [rpow_half_eq_sqrt]; simp)

private lemma iteratedDeriv_sub_reflectSchwartzCLE (g : 𝓢(ℝ, ℂ)) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (((g - reflectSchwartzCLE ℝ g : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) t =
      iteratedDeriv j (g : ℝ → ℂ) t - (-1 : ℂ) ^ j * iteratedDeriv j (g : ℝ → ℂ) (-t) := by
  have hcoe : (((g - reflectSchwartzCLE ℝ g : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) =
      (g : ℝ → ℂ) - fun s : ℝ ↦ g (-s) := by ext s; simp
  have hdiff : ContDiff ℝ (j : ℕ) (fun s : ℝ ↦ g (-s)) :=
    (g.smooth ⊤).comp contDiff_neg |>.of_le (by exact_mod_cast le_top)
  rw [hcoe, iteratedDeriv_sub ((g.smooth ⊤).of_le (by exact_mod_cast le_top) |>.contDiffAt)
    hdiff.contDiffAt, iteratedDeriv_comp_neg j (g : ℝ → ℂ) t, Complex.real_smul]
  push_cast; rfl

/-- General (not necessarily odd) Schwartz summation formula for `r_k(n)` in odd dimensions `k ≥ 3`,
obtained by applying the odd formula to `φ(t) = f(t) - f(-t)`. -/
theorem two_mul_deriv_zero_add_tsum_sumOfSquaresCount {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    (f : 𝓢(ℝ, ℂ)) :
    2 * deriv (f : ℝ → ℂ) 0 +
        ∑' n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
          (f (Real.sqrt (n + 1)) - f (-Real.sqrt (n + 1))) =
      2 * Complex.I * (alphaCoeff k : ℂ) *
          iteratedDeriv (k - 2) ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 +
        Complex.I * ∑' n : ℕ,
          ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
            ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
              (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
                (iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (Real.sqrt (n + 1)) -
                  (-1 : ℂ) ^ j *
                    iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-Real.sqrt (n + 1))) := by
  let φ : 𝓢(ℝ, ℂ) := f - reflectSchwartzCLE ℝ f
  have hφ_odd : ∀ t : ℝ, φ (-t) = -φ t := fun t ↦ by simp [φ]
  have hFφ : 𝓕 φ = 𝓕 f - reflectSchwartzCLE ℝ (𝓕 f) := by
    dsimp only [φ]
    rw [sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      fourier_reflectSchwartzCLE, ← sub_eq_add_neg]
  have h := deriv_zero_add_tsum_sumOfSquaresCount_odd hk_odd hk_ge hφ_odd
  have hd0 : deriv (φ : ℝ → ℂ) 0 = 2 * deriv (f : ℝ → ℂ) 0 := by
    rw [← iteratedDeriv_one, iteratedDeriv_sub_reflectSchwartzCLE f 1 0, iteratedDeriv_one]
    simp; ring
  have hk2_odd : Odd (k - 2) := by obtain ⟨m, rfl⟩ := hk_odd; exact ⟨m - 1, by omega⟩
  have hd_F0 : iteratedDeriv (k - 2) ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 =
      2 * iteratedDeriv (k - 2) ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 := by
    rw [hFφ, iteratedDeriv_sub_reflectSchwartzCLE (𝓕 f) (k - 2) 0, hk2_odd.neg_one_pow, neg_zero]
    ring
  have hlhs : (∑' n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
      φ (Real.sqrt (n + 1))) =
      ∑' n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
        (f (Real.sqrt (n + 1)) - f (-Real.sqrt (n + 1))) :=
    tsum_congr fun _ ↦ by simp [φ]
  have hrhs : (∑' n : ℕ,
      ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
            iteratedDeriv j ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (Real.sqrt (n + 1))) =
      ∑' n : ℕ,
        ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
        ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
          (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
            (iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (Real.sqrt (n + 1)) -
              (-1 : ℂ) ^ j * iteratedDeriv j ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-Real.sqrt (n + 1))) :=
    tsum_congr fun n ↦ congrArg (_ * ·) (Finset.sum_congr rfl fun j _ ↦ by
      rw [hFφ, iteratedDeriv_sub_reflectSchwartzCLE (𝓕 f) j (Real.sqrt (n + 1))])
  rw [hd0, hd_F0, hlhs, hrhs] at h; linear_combination h

/-- General (not necessarily odd) Guinand summation formula for any `f ∈ 𝓢(ℝ, ℂ)`. -/
theorem two_mul_deriv_zero_add_tsum_sumOfSquaresCount_three (f : 𝓢(ℝ, ℂ)) :
    2 * deriv (f : ℝ → ℂ) 0 +
        ∑' n : ℕ, ((sumOfSquaresCount 3 (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
          (f (Real.sqrt (n + 1)) - f (-Real.sqrt (n + 1))) =
      2 * Complex.I * deriv ((𝓕 f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 +
        Complex.I * ∑' n : ℕ, ((sumOfSquaresCount 3 (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
          ((𝓕 f) (Real.sqrt (n + 1)) - (𝓕 f) (-Real.sqrt (n + 1))) := by
  have h32 : (((3 : ℕ) : ℝ) - 2) / 2 = (1 : ℝ) / 2 := by norm_num
  rw [two_mul_deriv_zero_add_tsum_sumOfSquaresCount ⟨1, by omega⟩ (by omega) f, alphaCoeff_three,
    show 3 - 2 = 1 by omega, h32, show (3 - 3) / 2 + 1 = 1 by omega, iteratedDeriv_one,
    Complex.ofReal_one, mul_one]
  exact congrArg (_ + Complex.I * ·) (tsum_congr fun _ ↦ by rw [rpow_half_eq_sqrt]; simp)

/-- Two odd tempered distributions agree if and only if they agree on every odd Schwartz function.
-/
theorem IsOddTempered.eq_iff_forall_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ₁ τ₂ : 𝓢'(E, ℂ)} (h₁ : IsOddTempered τ₁) (h₂ : IsOddTempered τ₂) :
    τ₁ = τ₂ ↔ ∀ φ : 𝓢(E, ℂ), (∀ x : E, φ (-x) = -φ x) → τ₁ φ = τ₂ φ := by
  refine ⟨fun h φ _ ↦ by rw [h], fun hodd ↦ ?_⟩
  ext f
  have hsplit : f = (1 / 2 : ℂ) • (f + reflectSchwartzCLE E f) +
      (1 / 2 : ℂ) • (f - reflectSchwartzCLE E f) := by
    ext x; simp only [add_apply, sub_apply, smul_apply, reflectSchwartzCLE_apply, smul_eq_mul]; ring
  have heven : ∀ x : E, (f + reflectSchwartzCLE E f) (-x) = (f + reflectSchwartzCLE E f) x :=
    fun x ↦ by simp [add_comm]
  have hodd_part : ∀ x : E, (f - reflectSchwartzCLE E f) (-x) = -(f - reflectSchwartzCLE E f) x :=
    fun x ↦ by simp
  calc τ₁ f
      = (1 / 2 : ℂ) * τ₁ (f + reflectSchwartzCLE E f) +
          (1 / 2 : ℂ) * τ₁ (f - reflectSchwartzCLE E f) := by
        conv_lhs => rw [hsplit]
        simp only [map_add, map_smul, smul_eq_mul]
    _ = (1 / 2 : ℂ) * τ₂ (f + reflectSchwartzCLE E f) +
          (1 / 2 : ℂ) * τ₂ (f - reflectSchwartzCLE E f) := by
        rw [isOddTempered_iff_forall_even_eq_zero.mp h₁ _ heven,
          isOddTempered_iff_forall_even_eq_zero.mp h₂ _ heven, hodd _ hodd_part]
    _ = τ₂ f := by
        conv_rhs => rw [hsplit]
        simp only [map_add, map_smul, smul_eq_mul]

/-- For any odd tempered distribution `τ ∈ 𝓢'(ℝ, ℂ)` and odd dimension `k ≥ 3`, the distributional
Fourier identity `𝓕 τ = sumOfSquaresDualDist k` is equivalent to the odd Schwartz summation
identity for `(1 / 2) * τ φ`. -/
theorem fourier_eq_sumOfSquaresDualDist_iff_forall_odd {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k)
    {τ : 𝓢'(ℝ, ℂ)} (hτ : IsOddTempered τ) :
    𝓕 τ = sumOfSquaresDualDist k ↔
      ∀ φ : 𝓢(ℝ, ℂ), (∀ t : ℝ, φ (-t) = -φ t) →
        (1 / 2 : ℂ) * τ φ =
          Complex.I * (alphaCoeff k : ℂ) * iteratedDeriv (k - 2) ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) 0 +
            Complex.I * ∑' n : ℕ,
              ((sumOfSquaresCount k (n + 1) : ℂ) / (((n + 1 : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) *
                ∑ j ∈ Finset.range ((k - 3) / 2 + 1),
                  (betaCoeff j k : ℂ) * (((n + 1 : ℝ) ^ ((j : ℝ) / 2) : ℝ) : ℂ) *
                    iteratedDeriv j ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (Real.sqrt (n + 1)) := by
  rw [hτ.fourier.eq_iff_forall_odd (isOddTempered_sumOfSquaresDualDist hk_odd hk_ge)]
  refine ⟨fun h φ hφ ↦ ?_, fun h ψ hψ ↦ ?_⟩
  · have hψ := h (𝓕 φ) (fourier_odd_of_odd hφ)
    rw [fourier_apply_fourier_of_odd τ hφ,
      sumOfSquaresDualDist_apply_of_odd hk_odd hk_ge (fourier_odd_of_odd hφ)] at hψ
    linear_combination -(1 / 2 : ℂ) * hψ
  · let φ : 𝓢(ℝ, ℂ) := -(𝓕 ψ)
    have hφ_odd : ∀ t : ℝ, φ (-t) = -φ t := fun t ↦ by simp [φ, fourier_odd_of_odd hψ t]
    have hFφ : 𝓕 φ = ψ := by
      dsimp only [φ]; rw [FourierTransform.fourier_neg, fourier_fourier_of_odd hψ, neg_neg]
    have hτφ : τ φ = -(𝓕 τ) ψ := by
      dsimp only [φ]; rw [map_neg, ← TemperedDistribution.fourier_apply]
    have hval := h φ hφ_odd
    rw [hFφ, hτφ] at hval
    rw [sumOfSquaresDualDist_apply_of_odd hk_odd hk_ge hψ]
    linear_combination (-2 : ℂ) * hval

end SchwartzSummationFormulas

/-! ### 6. Distributional Limits as `(η, ξ) → (0, 0)` -/

section DistributionalLimits

/-- In dimension `k ≥ 1`, the punctured off-lattice product neighborhood filter
`𝓝[(ℤ^k)ᶜ ×ˢ (ℤ^k)ᶜ] (0, 0)` is nontrivial (`NeBot`). -/
theorem neBot_nhdsWithin_compl_intLatticeRange_prod {k : ℕ} (hk : 1 ≤ k) :
    (𝓝[(intLatticeRange k)ᶜ ×ˢ (intLatticeRange k)ᶜ]
      ((0 : EuclideanSpace ℝ (Fin k)), (0 : EuclideanSpace ℝ (Fin k)))).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.mp ?_
  let v : ℕ → EuclideanSpace ℝ (Fin k) := fun n ↦ ((n + 1 : ℝ)⁻¹) • halfShiftVec k
  have hv_tendsto : Tendsto v atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [v] using hinv.smul_const (halfShiftVec k)
  have hv_mem : ∀ n : ℕ, v n ∉ intLatticeRange k := fun n hmem ↦ by
    obtain ⟨m, hm⟩ := mem_intLatticeRange.mp hmem
    let i₀ : Fin k := ⟨0, hk⟩
    have hcoord : (m i₀ : ℝ) = ((n + 1 : ℝ)⁻¹) * (1 / 2) := by
      simpa [v, halfShiftVec_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin k) ↦ x i₀) hm
    have hm_pos : 0 < m i₀ := by exact_mod_cast (by rw [hcoord]; positivity : (0 : ℝ) < m i₀)
    have hlt_real : (m i₀ : ℝ) < 1 := by
      rw [hcoord]
      have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have hm_lt1 : m i₀ < 1 := by exact_mod_cast hlt_real
    omega
  exact mem_closure_of_tendsto (hv_tendsto.prodMk_nhds hv_tendsto)
    (Eventually.of_forall fun n ↦ ⟨hv_mem n, hv_mem n⟩)

/-- Distributional limit `radialSigmaTemperedCLM k (modulatedShiftedComb η ξ) →
sumOfSquaresSigmaDist k` as `(η, ξ) → (0, 0)`. -/
theorem tendsto_radialSigma_modulatedShiftedComb_zero_zero (k : ℕ) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      radialSigmaTemperedCLM k (modulatedShiftedComb p.1 p.2))
      (𝓝 (0, 0)) (𝓝 (sumOfSquaresSigmaDist k)) := by
  rw [← radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero k]
  exact tendsto_radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero k

/-- Off-lattice punctured distributional limit of
`radialSigmaTemperedCLM k (modulatedShiftedComb η ξ)` to `sumOfSquaresSigmaDist k`. -/
theorem tendsto_nhdsWithin_radialSigma_modulatedShiftedComb_zero_zero (k : ℕ) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      radialSigmaTemperedCLM k (modulatedShiftedComb p.1 p.2))
      (𝓝[(intLatticeRange k)ᶜ ×ˢ (intLatticeRange k)ᶜ] (0, 0)) (𝓝 (sumOfSquaresSigmaDist k)) :=
  (tendsto_radialSigma_modulatedShiftedComb_zero_zero k).mono_left nhdsWithin_le_nhds

/-- In odd dimensions `k ≥ 3`, `𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb η ξ))` tends to
`sumOfSquaresDualDist k` as `(η, ξ) → (0, 0)`. -/
theorem tendsto_fourier_radialSigma_modulatedShiftedComb_zero_zero {k : ℕ} (hk_odd : Odd k)
    (hk_ge : 3 ≤ k) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb p.1 p.2)))
      (𝓝 (0, 0)) (𝓝 (sumOfSquaresDualDist k)) := by
  rw [← fourier_sumOfSquaresSigmaDist hk_odd hk_ge,
    ← radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero k]
  exact tendsto_fourier_radialSigmaTemperedCLM_modulatedShiftedComb_zero_zero k

/-- Off-lattice punctured distributional limit of
`𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb η ξ))` to `sumOfSquaresDualDist k` for odd
`k ≥ 3`. -/
theorem tendsto_nhdsWithin_fourier_radialSigma_modulatedShiftedComb_zero_zero {k : ℕ}
    (hk_odd : Odd k) (hk_ge : 3 ≤ k) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      𝓕 (radialSigmaTemperedCLM k (modulatedShiftedComb p.1 p.2)))
      (𝓝[(intLatticeRange k)ᶜ ×ˢ (intLatticeRange k)ᶜ] (0, 0)) (𝓝 (sumOfSquaresDualDist k)) :=
  (tendsto_fourier_radialSigma_modulatedShiftedComb_zero_zero hk_odd hk_ge).mono_left
    nhdsWithin_le_nhds

/-- Off-lattice punctured distributional limit at `k = 5` to `fiveSquaresDualDist`. -/
theorem tendsto_fourier_radialSigma_modulatedShiftedComb_five_zero_zero :
    Tendsto (fun p : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5) ↦
      𝓕 (radialSigmaTemperedCLM 5 (modulatedShiftedComb p.1 p.2)))
      (𝓝[(intLatticeRange 5)ᶜ ×ˢ (intLatticeRange 5)ᶜ] (0, 0)) (𝓝 fiveSquaresDualDist) := by
  rw [← sumOfSquaresDualDist_five]
  exact tendsto_nhdsWithin_fourier_radialSigma_modulatedShiftedComb_zero_zero ⟨2, by omega⟩
    (by omega)

/-- Off-lattice punctured distributional limit at `k = 3` to `-i • sumOfSquaresSigmaDist 3`. -/
theorem tendsto_fourier_radialSigma_modulatedShiftedComb_three_zero_zero :
    Tendsto (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      𝓕 (radialSigmaTemperedCLM 3 (modulatedShiftedComb p.1 p.2)))
      (𝓝[(intLatticeRange 3)ᶜ ×ˢ (intLatticeRange 3)ᶜ] (0, 0))
      (𝓝 (-Complex.I • sumOfSquaresSigmaDist 3)) := by
  rw [← sumOfSquaresDualDist_three]
  exact tendsto_nhdsWithin_fourier_radialSigma_modulatedShiftedComb_zero_zero ⟨1, by omega⟩
    (by omega)

end DistributionalLimits

/-! ### 7. Intended-Domain Joint Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete odd Schwartz function `t ↦ t exp(-π t^2)` in `𝓢(ℝ, ℂ)`. -/
def oddGaussianSchwartz : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ))
    (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simp [Real.pi_pos]))

/-- Definitional unfolding of `Papers.arxiv_2002_02324.oddGaussianSchwartz`. -/
theorem oddGaussianSchwartz_def :
    oddGaussianSchwartz = SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ (t : ℂ))
      (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simp [Real.pi_pos])) := by
  rw [oddGaussianSchwartz]

@[simp, grind =]
theorem oddGaussianSchwartz_apply (t : ℝ) :
    oddGaussianSchwartz t = (t : ℂ) * Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2) := by
  rw [oddGaussianSchwartz_def,
    SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal, smul_eq_mul,
    SchwartzMap.gaussian_apply]
  have hnorm_sq : (‖t‖ : ℂ) ^ 2 = (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  rw [hnorm_sq]

/-- `oddGaussianSchwartz` is an odd Schwartz function on `ℝ`. -/
theorem oddGaussianSchwartz_neg (t : ℝ) :
    oddGaussianSchwartz (-t) = -oddGaussianSchwartz t := by
  simp only [oddGaussianSchwartz_apply, Complex.ofReal_neg, even_two.neg_pow]; ring

/-- The derivative of `oddGaussianSchwartz` at the origin equals `1`. -/
theorem deriv_oddGaussianSchwartz_zero : deriv (oddGaussianSchwartz : ℝ → ℂ) 0 = 1 := by
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simp [Real.pi_pos])
  have hcoe : (oddGaussianSchwartz : ℝ → ℂ) = fun t : ℝ ↦ (t : ℂ) * g t := funext fun t ↦ by
    rw [oddGaussianSchwartz_def,
      SchwartzMap.smulLeftCLM_apply_apply Complex.hasTemperateGrowth_ofReal, smul_eq_mul]
  have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * g t)
      (Complex.ofRealCLM 1 * g 0 + Complex.ofRealCLM 0 * deriv (g : ℝ → ℂ) 0) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := 0)).mul (g.hasDerivAt 0)
  have hg0 : g 0 = 1 := by simp [g]
  rw [hcoe, hd.deriv, hg0]
  simp

/-- Evaluated on `oddGaussianSchwartz`, the sum-of-`k`-squares Schwartz series
`φ'(0) + ∑_{n=0}^∞ (r_k(n+1) / √(n+1)) φ(√(n+1))` is strictly nonzero for every `k : ℕ`. -/
theorem deriv_zero_add_tsum_sumOfSquaresCount_oddGaussianSchwartz_ne_zero (k : ℕ) :
    deriv (oddGaussianSchwartz : ℝ → ℂ) 0 +
      ∑' n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
        oddGaussianSchwartz (Real.sqrt (n + 1)) ≠ 0 := by
  intro h0
  have hsum := summable_sumOfSquaresCount_div_sqrt_mul_apply k oddGaussianSchwartz
  have htsum_re :
      (∑' n : ℕ, ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
        oddGaussianSchwartz (Real.sqrt (n + 1))).re =
      ∑' n : ℕ, (((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
        oddGaussianSchwartz (Real.sqrt (n + 1))).re :=
    Complex.reCLM.map_tsum hsum
  have hre := congrArg Complex.re h0
  rw [Complex.add_re, deriv_oddGaussianSchwartz_zero, Complex.one_re, Complex.zero_re,
    htsum_re] at hre
  have hnn : 0 ≤ ∑' n : ℕ, (((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
      oddGaussianSchwartz (Real.sqrt (n + 1))).re := by
    refine tsum_nonneg fun n ↦ ?_
    have hsqrt_ne : (Real.sqrt (n + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : (Real.sqrt (n + 1) : ℂ) ^ 2 = ((n + 1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    have hterm : ((sumOfSquaresCount k (n + 1) : ℂ) / (Real.sqrt (n + 1) : ℂ)) *
        oddGaussianSchwartz (Real.sqrt (n + 1)) =
        (((sumOfSquaresCount k (n + 1) : ℝ) * Real.exp (-Real.pi * (n + 1 : ℝ)) : ℝ) : ℂ) := by
      rw [oddGaussianSchwartz_apply, hsq, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_exp]
      field_simp [hsqrt_ne]; congr 2; push_cast; ring
    rw [hterm, Complex.ofReal_re]; positivity
  linarith

/-- For every `k : ℕ`, `sumOfSquaresSigmaDist k` is nonzero. -/
theorem sumOfSquaresSigmaDist_ne_zero (k : ℕ) : sumOfSquaresSigmaDist k ≠ 0 := by
  intro h0
  have hval := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u oddGaussianSchwartz) h0
  rw [zero_apply, sumOfSquaresSigmaDist_apply_of_odd k oddGaussianSchwartz_neg, mul_eq_zero] at hval
  exact deriv_zero_add_tsum_sumOfSquaresCount_oddGaussianSchwartz_ne_zero k
    (hval.resolve_left two_ne_zero)

/-- In odd dimensions `k ≥ 3`, `sumOfSquaresDualDist k` is nonzero. -/
theorem sumOfSquaresDualDist_ne_zero {k : ℕ} (hk_odd : Odd k) (hk_ge : 3 ≤ k) :
    sumOfSquaresDualDist k ≠ 0 := by
  intro h0
  rw [← fourier_sumOfSquaresSigmaDist hk_odd hk_ge] at h0
  have hinv := congrArg (𝓕⁻ · : 𝓢'(ℝ, ℂ) → 𝓢'(ℝ, ℂ)) h0
  rw [FourierTransform.fourierInv_fourier_eq, FourierTransform.fourierInv_zero] at hinv
  exact sumOfSquaresSigmaDist_ne_zero k hinv

/-- The explicit five-squares dual tempered distribution `fiveSquaresDualDist` is nonzero. -/
theorem fiveSquaresDualDist_ne_zero : fiveSquaresDualDist ≠ 0 := by
  rw [← sumOfSquaresDualDist_five]
  exact sumOfSquaresDualDist_ne_zero ⟨2, by omega⟩ (by omega)

end Witnesses

end Papers.arxiv_2002_02324

end
