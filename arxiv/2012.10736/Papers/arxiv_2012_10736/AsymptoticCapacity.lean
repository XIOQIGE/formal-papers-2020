module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongliang Zhang, Boya Di, Zhu Han, H.
   Vincent Poor, Lingyang Song, "Reconfigurable Intelligent Surface assisted Multi-user
   Communications: How Many Reflective Elements Do We Need?", arXiv:2012.10736 (v1),
   https://arxiv.org/abs/2012.10736. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2012_10736.SystemModel
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Independence.Integration

/-!
# Asymptotic Capacity Analysis of RIS-Assisted Multi-User Downlink MISO Systems

Formalizes Section III, Appendix A, and Appendix B of `arXiv:2012.10736v1`, establishing the
central limit theorem for
the normalized RIS-reflected channel sum, finite-$N$ moment invariance under arbitrary phase
shifts, Jensen's upper bound on dirty-paper coding (DPC) system capacity and its Wishart matrix
evaluation, the 3D radial aperture path-loss integral, and the infinite-RIS asymptotic capacity
ceiling.

## Main declarations
- `risNormalizedSum`: Normalized RIS-reflected channel sum
  $S_N = \frac{1}{\Gamma\sqrt{N}} \sum_{n=1}^N h_n \Gamma_n$.
- `proposition_central_moments`, `remark_phase_invariance`: Finite-$N$ zero mean, unit second
  absolute moment, and zero pseudo-variance of $S_N$ independent of the phase shifts $\theta_n$.
- `proposition_central_clt`: Convergence in distribution of $S_N$ to the scalar proper complex
  Gaussian law $\mathcal{CN}(0, 1)$ as $N \to \infty$ via the multivariate Lindeberg–Feller CLT.
- `proposition_capacity_upper_bound`, `expected_risChannel_diag_wishart`,
  `proposition_capacity_upper_bound_wishart`, `remark_equal_eigenvalues_achievability`:
  Jensen's upper bound on `dpcSystemCapacity`, evaluation
  $\mathbb{E}[[\mathbf{G}\mathbf{G}^H]_{k,k}] = \bar{\beta}^k \Gamma^2 M N$, and equality when
  diagonal entries are a.e. constant.
- `radialApertureIntegrand`, `proposition_channel_finite_disk_integral`,
  `proposition_channel_path_loss_integral`: Exact finite-disk and improper radial aperture
  integrals yielding $\beta_\infty^k = \frac{A z_0^3 \lambda^2}{5\pi^2(z_0 + z_k)^5}$.
- `proposition_system_capacity_limit_bound`: Infinite-RIS capacity ceiling
  $C \le \tilde{C}$ as $N \to \infty$.

## Source correspondence
- Section III, Proposition `\ref{pro_central}`, Eq. (9), and Remark 1:
  `risNormalizedSum`, `proposition_central_moments`, `remark_phase_invariance`,
  `proposition_central_clt`.
- Section III & Appendix A, Proposition
  `\ref{upperbound}`, Eqs. (24)–(26), and Remark 2: `proposition_capacity_upper_bound`,
  `expected_risChannel_diag_wishart`, `proposition_capacity_upper_bound_wishart`,
  `remark_equal_eigenvalues_achievability`.
- Section III & Appendix B, Proposition
  `\ref{pro_channel}` and Eqs. (27)–(29): `radialApertureIntegrand`,
  `proposition_channel_finite_disk_integral`, `proposition_channel_path_loss_integral`.
- Section III, Proposition `\ref{systembound}` and Eq. (10):
  `proposition_system_capacity_limit_bound`.

## Formalization Notes
- In Proposition `\ref{pro_central}` (line 115 and line 173), proper circularly-symmetric complex
  fading is written as $\mathbb{E}[(h_n^{km})^2] = 1$ rather than $\mathbb{E}[|h_n^{km}|^2] = 1$
  and $\mathbb{E}[(h_n^{km})^2] = 0$; `proposition_central_moments` and `proposition_central_clt`
  use the proper complex second-moment conditions.
- In Proposition `\ref{pro_channel}` (line 200) and Appendix B Eq. (29) (line 394), evaluating
  $\frac{A z_0^3 \lambda^2}{32\pi^2} \int_0^\infty \rho(\rho^2 + (z_0+z_k)^2/4)^{-7/2}\,d\rho$
  gives $\frac{A z_0^3 \lambda^2}{5\pi^2(z_0+z_k)^5}$ (`asymptoticChannelGainLimit`), rather than
  $\frac{2 A z_0^3 \lambda^2}{5\pi^2(z_0+z_k)^5}$.
-/

namespace Papers.arxiv_2012_10736

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix ComplexConjugate Topology Matrix.Norms.L2Operator

public section

/-! ### 1. Normalized RIS Sum, Finite-N Moments, Phase Invariance, and CLT -/

/-- Normalized RIS-reflected channel sum
$S_N(\omega) = \frac{1}{\Gamma\sqrt{N}}\sum_{n=0}^{N-1} h_n(\omega)\Gamma e^{-j\theta_n}$
across $N$ reflective elements (Proposition `\ref{pro_central}`, Eq. (9)). -/
noncomputable def risNormalizedSum {Ω : Type*} (Γ : ℝ) (θ : ℕ → ℝ) (h : ℕ → Ω → ℂ)
    (N : ℕ) (ω : Ω) : ℂ :=
  (∑ n ∈ Finset.range N, h n ω * risReflectionCoeff Γ (θ n)) /
    ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ)

/-- Definitional unfolding of `risNormalizedSum`. -/
theorem risNormalizedSum_def {Ω : Type*} (Γ : ℝ) (θ : ℕ → ℝ) (h : ℕ → Ω → ℂ)
    (N : ℕ) (ω : Ω) :
    risNormalizedSum Γ θ h N ω =
      (∑ n ∈ Finset.range N, h n ω * risReflectionCoeff Γ (θ n)) /
        ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) := by
  rw [risNormalizedSum]

private lemma memLp_risElementTerm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Γ θ : ℝ) {f : Ω → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun ω ↦ f ω * risReflectionCoeff Γ θ) 2 μ := by
  have hmul : (fun ω ↦ f ω * risReflectionCoeff Γ θ) =
      fun ω ↦ risReflectionCoeff Γ θ * f ω := by
    ext ω
    ring
  rw [hmul]
  exact hf.const_mul (risReflectionCoeff Γ θ)

private lemma integral_risElementTerm_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Γ θ : ℝ) {f : Ω → ℂ} (hmean : ∫ ω, f ω ∂μ = 0) :
    ∫ ω, f ω * risReflectionCoeff Γ θ ∂μ = 0 := by
  rw [integral_mul_const, hmean, zero_mul]

private lemma integral_risElementTerm_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Γ : ℝ} (hΓ : 0 ≤ Γ) (θ : ℝ) {f : Ω → ℂ} (hvar : ∫ ω, ‖f ω‖ ^ 2 ∂μ = 1) :
    ∫ ω, ‖f ω * risReflectionCoeff Γ θ‖ ^ 2 ∂μ = Γ ^ 2 := by
  have hpt : (fun ω ↦ ‖f ω * risReflectionCoeff Γ θ‖ ^ 2) =
      fun ω ↦ Γ ^ 2 * ‖f ω‖ ^ 2 := by
    ext ω
    rw [norm_mul, norm_risReflectionCoeff hΓ, mul_pow]
    ring
  rw [hpt, integral_const_mul, hvar, mul_one]

private lemma integral_risElementTerm_sq_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Γ θ : ℝ) {f : Ω → ℂ} (hpseudo : ∫ ω, (f ω) ^ 2 ∂μ = 0) :
    ∫ ω, (f ω * risReflectionCoeff Γ θ) ^ 2 ∂μ = 0 := by
  have hpt : (fun ω ↦ (f ω * risReflectionCoeff Γ θ) ^ 2) =
      fun ω ↦ (f ω) ^ 2 * (risReflectionCoeff Γ θ) ^ 2 := by
    ext ω
    ring
  rw [hpt, integral_mul_const, hpseudo, zero_mul]

private lemma integral_mul_eq_zero_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y : Ω → ℂ} (hind : IndepFun X Y μ)
    (hX : Integrable X μ) (hY : Integrable Y μ) (hX0 : ∫ ω, X ω ∂μ = 0) :
    ∫ ω, X ω * Y ω ∂μ = 0 := by
  have hmul : ∫ ω, (X * Y) ω ∂μ = (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ :=
    ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind
      hX.aestronglyMeasurable hY.aestronglyMeasurable
  simpa [Pi.mul_apply, hX0] using hmul

private lemma integral_risElementTerm_mul_star_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (Γ θ₁ θ₂ : ℝ) {f g : Ω → ℂ} (hind : IndepFun f g μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf_mean : ∫ ω, f ω ∂μ = 0) (_hg_mean : ∫ ω, g ω ∂μ = 0) :
    ∫ ω, (f ω * risReflectionCoeff Γ θ₁) * star (g ω * risReflectionCoeff Γ θ₂) ∂μ = 0 := by
  have hm1 : Measurable (fun z : ℂ ↦ z * risReflectionCoeff Γ θ₁) := measurable_id.mul_const _
  have hm2 : Measurable (fun z : ℂ ↦ star (z * risReflectionCoeff Γ θ₂)) := by fun_prop
  exact integral_mul_eq_zero_of_indepFun (hind.comp hm1 hm2)
    ((memLp_risElementTerm Γ θ₁ hf).integrable one_le_two)
    ((memLp_risElementTerm Γ θ₂ hg).star.integrable one_le_two)
    (integral_risElementTerm_eq_zero Γ θ₁ hf_mean)

private lemma integral_risElementTerm_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (Γ θ₁ θ₂ : ℝ) {f g : Ω → ℂ} (hind : IndepFun f g μ)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hf_mean : ∫ ω, f ω ∂μ = 0) :
    ∫ ω, (f ω * risReflectionCoeff Γ θ₁) * (g ω * risReflectionCoeff Γ θ₂) ∂μ = 0 := by
  have hm1 : Measurable (fun z : ℂ ↦ z * risReflectionCoeff Γ θ₁) := measurable_id.mul_const _
  have hm2 : Measurable (fun z : ℂ ↦ z * risReflectionCoeff Γ θ₂) := measurable_id.mul_const _
  exact integral_mul_eq_zero_of_indepFun (hind.comp hm1 hm2)
    ((memLp_risElementTerm Γ θ₁ hf).integrable one_le_two)
    ((memLp_risElementTerm Γ θ₂ hg).integrable one_le_two)
    (integral_risElementTerm_eq_zero Γ θ₁ hf_mean)

private lemma normSq_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ((‖∑ n ∈ s, f n‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ s, ∑ m ∈ s, f n * star (f m) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [Complex.star_def, map_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Proposition `\ref{pro_central}` (finite-$N$ second-order moments)**: for $1 \le N$,
$0 < \Gamma$, arbitrary phase shifts $\theta : \mathbb{N} \to \mathbb{R}$, and mutually
independent centered unit-variance proper complex fading variables $h_n \in L^2(\mu)$
($\mathbb{E}[h_n] = 0$, $\mathbb{E}[\|h_n\|^2] = 1$, $\mathbb{E}[h_n^2] = 0$), the normalized sum
$S_N = \mathrm{risNormalizedSum}\;\Gamma\;\theta\;h\;N$ satisfies $\mathbb{E}[S_N] = 0$,
$\mathbb{E}[\|S_N\|^2] = 1$, and $\mathbb{E}[S_N^2] = 0$ for every $N \ge 1$. -/
theorem proposition_central_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {Γ : ℝ} (hΓ : 0 < Γ) (θ : ℕ → ℝ)
    {h : ℕ → Ω → ℂ} (hindep : iIndepFun h μ) (hLp : ∀ n < N, MemLp (h n) 2 μ)
    (hmean : ∀ n < N, ∫ ω, h n ω ∂μ = 0) (hvar : ∀ n < N, ∫ ω, ‖h n ω‖ ^ 2 ∂μ = 1)
    (hpseudo : ∀ n < N, ∫ ω, (h n ω) ^ 2 ∂μ = 0) :
    (∫ ω, risNormalizedSum Γ θ h N ω ∂μ = 0) ∧
      (∫ ω, ‖risNormalizedSum Γ θ h N ω‖ ^ 2 ∂μ = 1) ∧
      (∫ ω, (risNormalizedSum Γ θ h N ω) ^ 2 ∂μ = 0) := by
  let X : ℕ → Ω → ℂ := fun n ω ↦ h n ω * risReflectionCoeff Γ (θ n)
  let c : ℝ := Γ * Real.sqrt (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
  have hc_pos : 0 < c := mul_pos hΓ (Real.sqrt_pos.mpr hN_pos)
  have hX_Lp : ∀ n ∈ Finset.range N, MemLp (X n) 2 μ := fun n hn ↦
    memLp_risElementTerm Γ (θ n) (hLp n (Finset.mem_range.mp hn))
  have hX_int : ∀ n ∈ Finset.range N, Integrable (X n) μ := fun n hn ↦
    (hX_Lp n hn).integrable one_le_two
  have hsum_mean : ∫ ω, ∑ n ∈ Finset.range N, X n ω ∂μ = 0 := by
    rw [integral_finsetSum (Finset.range N) hX_int]
    exact Finset.sum_eq_zero fun n hn ↦
      integral_risElementTerm_eq_zero Γ (θ n) (hmean n (Finset.mem_range.mp hn))
  have h1 : ∫ ω, risNormalizedSum Γ θ h N ω ∂μ = 0 := by
    simp_rw [risNormalizedSum_def]
    change ∫ ω, (∑ n ∈ Finset.range N, X n ω) / (c : ℂ) ∂μ = 0
    rw [integral_div, hsum_mean, zero_div]
  have hprod_int : ∀ n ∈ Finset.range N, ∀ m ∈ Finset.range N,
      Integrable (fun ω ↦ X n ω * star (X m ω)) μ := fun n hn m hm ↦
    (hX_Lp n hn).integrable_mul (hX_Lp m hm).star
  have hsum_norm_complex :
      ∫ ω, ((‖∑ n ∈ Finset.range N, X n ω‖ ^ 2 : ℝ) : ℂ) ∂μ =
        ((N : ℝ) * Γ ^ 2 : ℂ) := by
    have hpt : (fun ω ↦ ((‖∑ n ∈ Finset.range N, X n ω‖ ^ 2 : ℝ) : ℂ)) =
        fun ω ↦ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, X n ω * star (X m ω) :=
      funext fun ω ↦ normSq_finset_sum_complex (Finset.range N) (fun n ↦ X n ω)
    rw [hpt, integral_finsetSum (Finset.range N) fun n hn ↦
      integrable_finsetSum (Finset.range N) fun m hm ↦ hprod_int n hn m hm]
    have hinner : ∀ n ∈ Finset.range N,
        ∫ ω, ∑ m ∈ Finset.range N, X n ω * star (X m ω) ∂μ = (Γ ^ 2 : ℂ) := by
      intro n hn
      have hn' : n < N := Finset.mem_range.mp hn
      rw [integral_finsetSum (Finset.range N) fun m hm ↦ hprod_int n hn m hm,
        Finset.sum_eq_single n]
      · have hdiag : (fun ω ↦ X n ω * star (X n ω)) =
            fun ω ↦ ((‖X n ω‖ ^ 2 : ℝ) : ℂ) := by
          ext ω
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
        have hnorm_n_int : Integrable (fun ω ↦ ‖X n ω‖ ^ 2) μ := by
          simpa using (hX_Lp n hn).integrable_norm_rpow (by norm_num) (by norm_num)
        have hcomm := Complex.ofRealCLM.integral_comp_comm hnorm_n_int
        change ∫ ω, ((‖X n ω‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ ω, ‖X n ω‖ ^ 2 ∂μ : ℝ) : ℂ) at hcomm
        rw [hdiag, hcomm, integral_risElementTerm_norm_sq hΓ.le (θ n) (hvar n hn')]
        push_cast
        rfl
      · intro m hm hmn
        have hm' : m < N := Finset.mem_range.mp hm
        exact integral_risElementTerm_mul_star_eq_zero Γ (θ n) (θ m)
          (hindep.indepFun hmn.symm) (hLp n hn') (hLp m hm') (hmean n hn') (hmean m hm')
      · intro hnot
        exact absurd hn hnot
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  have hsum_norm_sq : ∫ ω, ‖∑ n ∈ Finset.range N, X n ω‖ ^ 2 ∂μ = (N : ℝ) * Γ ^ 2 := by
    have hsum_norm_int : Integrable (fun ω ↦ ‖∑ n ∈ Finset.range N, X n ω‖ ^ 2) μ := by
      have hprod_sum_int :
          Integrable (fun ω ↦ ((‖∑ n ∈ Finset.range N, X n ω‖ ^ 2 : ℝ) : ℂ)) μ := by
        have hpt : (fun ω ↦ ((‖∑ n ∈ Finset.range N, X n ω‖ ^ 2 : ℝ) : ℂ)) =
            fun ω ↦ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, X n ω * star (X m ω) :=
          funext fun ω ↦ normSq_finset_sum_complex (Finset.range N) (fun n ↦ X n ω)
        rw [hpt]
        exact integrable_finsetSum (Finset.range N) fun n hn ↦
          integrable_finsetSum (Finset.range N) fun m hm ↦ hprod_int n hn m hm
      exact Complex.reCLM.integrable_comp hprod_sum_int
    have hcomm := Complex.ofRealCLM.integral_comp_comm hsum_norm_int
    change ∫ ω, ((‖∑ n ∈ Finset.range N, X n ω‖ ^ 2 : ℝ) : ℂ) ∂μ =
      ((∫ ω, ‖∑ n ∈ Finset.range N, X n ω‖ ^ 2 ∂μ : ℝ) : ℂ) at hcomm
    have hre := congrArg Complex.re hsum_norm_complex
    rw [hcomm] at hre
    simpa [sq] using hre
  have h2 : ∫ ω, ‖risNormalizedSum Γ θ h N ω‖ ^ 2 ∂μ = 1 := by
    have hpt : (fun ω ↦ ‖risNormalizedSum Γ θ h N ω‖ ^ 2) =
        fun ω ↦ (1 / c ^ 2) * ‖∑ n ∈ Finset.range N, X n ω‖ ^ 2 := by
      ext ω
      rw [risNormalizedSum_def]
      change ‖(∑ n ∈ Finset.range N, X n ω) / (c : ℂ)‖ ^ 2 = _
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_pow]
      ring
    rw [hpt, integral_const_mul, hsum_norm_sq]
    have hcsq : c ^ 2 = (N : ℝ) * Γ ^ 2 := by
      dsimp only [c]
      rw [mul_pow, Real.sq_sqrt hN_pos.le]
      ring
    rw [hcsq]
    have hden_ne : (N : ℝ) * Γ ^ 2 ≠ 0 := by positivity
    field_simp [hden_ne]
  have hprod_sq_int : ∀ n ∈ Finset.range N, ∀ m ∈ Finset.range N,
      Integrable (fun ω ↦ X n ω * X m ω) μ := fun n hn m hm ↦
    (hX_Lp n hn).integrable_mul (hX_Lp m hm)
  have hsum_sq : ∫ ω, (∑ n ∈ Finset.range N, X n ω) ^ 2 ∂μ = 0 := by
    have hpt : (fun ω ↦ (∑ n ∈ Finset.range N, X n ω) ^ 2) =
        fun ω ↦ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, X n ω * X m ω := by
      ext ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hpt, integral_finsetSum (Finset.range N) fun n hn ↦
      integrable_finsetSum (Finset.range N) fun m hm ↦ hprod_sq_int n hn m hm]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn' : n < N := Finset.mem_range.mp hn
    rw [integral_finsetSum (Finset.range N) fun m hm ↦ hprod_sq_int n hn m hm,
      Finset.sum_eq_single n]
    · have hsq : (fun ω ↦ X n ω * X n ω) = fun ω ↦ (X n ω) ^ 2 := by
        ext ω
        ring
      rw [hsq]
      exact integral_risElementTerm_sq_eq_zero Γ (θ n) (hpseudo n hn')
    · intro m hm hmn
      have hm' : m < N := Finset.mem_range.mp hm
      exact integral_risElementTerm_mul_eq_zero Γ (θ n) (θ m)
        (hindep.indepFun hmn.symm) (hLp n hn') (hLp m hm') (hmean n hn')
    · intro hnot
      exact absurd hn hnot
  have h3 : ∫ ω, (risNormalizedSum Γ θ h N ω) ^ 2 ∂μ = 0 := by
    have hpt : (fun ω ↦ (risNormalizedSum Γ θ h N ω) ^ 2) =
        fun ω ↦ (∑ n ∈ Finset.range N, X n ω) ^ 2 / ((c : ℂ) ^ 2) := by
      ext ω
      rw [risNormalizedSum_def]
      change ((∑ n ∈ Finset.range N, X n ω) / (c : ℂ)) ^ 2 = _
      rw [div_pow]
    rw [hpt, integral_div, hsum_sq, zero_div]
  exact ⟨h1, h2, h3⟩

/-- **Remark 1 (phase-shift invariance of second-order moments)**: for any two RIS phase-shift
configurations $\theta_1, \theta_2 : \mathbb{N} \to \mathbb{R}$, the mean, second absolute moment,
and pseudo-variance of `risNormalizedSum` agree identically at every $N \ge 1$. -/
theorem remark_phase_invariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {Γ : ℝ} (hΓ : 0 < Γ) (θ₁ θ₂ : ℕ → ℝ)
    {h : ℕ → Ω → ℂ} (hindep : iIndepFun h μ) (hLp : ∀ n < N, MemLp (h n) 2 μ)
    (hmean : ∀ n < N, ∫ ω, h n ω ∂μ = 0) (hvar : ∀ n < N, ∫ ω, ‖h n ω‖ ^ 2 ∂μ = 1)
    (hpseudo : ∀ n < N, ∫ ω, (h n ω) ^ 2 ∂μ = 0) :
    (∫ ω, risNormalizedSum Γ θ₁ h N ω ∂μ = ∫ ω, risNormalizedSum Γ θ₂ h N ω ∂μ) ∧
      (∫ ω, ‖risNormalizedSum Γ θ₁ h N ω‖ ^ 2 ∂μ =
        ∫ ω, ‖risNormalizedSum Γ θ₂ h N ω‖ ^ 2 ∂μ) ∧
      (∫ ω, (risNormalizedSum Γ θ₁ h N ω) ^ 2 ∂μ =
        ∫ ω, (risNormalizedSum Γ θ₂ h N ω) ^ 2 ∂μ) := by
  obtain ⟨hm₁, hv₁, hp₁⟩ := proposition_central_moments hN hΓ θ₁ hindep hLp hmean hvar hpseudo
  obtain ⟨hm₂, hv₂, hp₂⟩ := proposition_central_moments hN hΓ θ₂ hindep hLp hmean hvar hpseudo
  exact ⟨hm₁.trans hm₂.symm, hv₁.trans hv₂.symm, hp₁.trans hp₂.symm⟩

private lemma rotatedFading_planar_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (θ : ℝ) {f : Ω → ℂ} (hf : MemLp f 2 μ)
    (hvar : ∫ ω, ‖f ω‖ ^ 2 ∂μ = 1) (hpseudo : ∫ ω, (f ω) ^ 2 ∂μ = 0) :
    let u : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
    (∫ ω, (InformationTheory.complexToR2 (f ω * u)) 0 *
        (InformationTheory.complexToR2 (f ω * u)) 0 ∂μ = 1 / 2) ∧
      (∫ ω, (InformationTheory.complexToR2 (f ω * u)) 1 *
        (InformationTheory.complexToR2 (f ω * u)) 1 ∂μ = 1 / 2) ∧
      (∫ ω, (InformationTheory.complexToR2 (f ω * u)) 0 *
        (InformationTheory.complexToR2 (f ω * u)) 1 ∂μ = 0) := by
  intro u
  have hu_norm : ‖u‖ = 1 := by
    have hexp : u = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [u]
      push_cast
      ring_nf
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hfu_Lp : MemLp (fun ω ↦ f ω * u) 2 μ := by
    have hmul : (fun ω ↦ f ω * u) = fun ω ↦ u * f ω := by
      ext ω
      ring
    rw [hmul]
    exact hf.const_mul u
  have hfu_sq_int : Integrable (fun ω ↦ (f ω * u) ^ 2) μ := by
    have hmul : (fun ω ↦ (f ω * u) ^ 2) = (fun ω ↦ f ω * u) * (fun ω ↦ f ω * u) := by
      ext ω
      simp [sq]
    rw [hmul]
    exact hfu_Lp.integrable_mul hfu_Lp
  have hre_Lp : MemLp (fun ω ↦ (f ω * u).re) 2 μ :=
    Complex.reCLM.comp_memLp' hfu_Lp
  have him_Lp : MemLp (fun ω ↦ (f ω * u).im) 2 μ :=
    Complex.imCLM.comp_memLp' hfu_Lp
  have hre_sq_int : Integrable (fun ω ↦ (f ω * u).re * (f ω * u).re) μ :=
    hre_Lp.integrable_mul hre_Lp
  have him_sq_int : Integrable (fun ω ↦ (f ω * u).im * (f ω * u).im) μ :=
    him_Lp.integrable_mul him_Lp
  have hre_im_int : Integrable (fun ω ↦ (f ω * u).re * (f ω * u).im) μ :=
    hre_Lp.integrable_mul him_Lp
  have hsum_sq :
      (∫ ω, (f ω * u).re * (f ω * u).re ∂μ) +
        (∫ ω, (f ω * u).im * (f ω * u).im ∂μ) = 1 := by
    rw [← integral_add hre_sq_int him_sq_int]
    have hpt : (fun ω ↦ (f ω * u).re * (f ω * u).re + (f ω * u).im * (f ω * u).im) =
        fun ω ↦ ‖f ω‖ ^ 2 := by
      ext ω
      have h1 : (f ω * u).re * (f ω * u).re + (f ω * u).im * (f ω * u).im =
          ‖f ω * u‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
      rw [h1, norm_mul, hu_norm, mul_one]
    rw [hpt, hvar]
  have hsq_zero : ∫ ω, (f ω * u) ^ 2 ∂μ = 0 := by
    have hpt : (fun ω ↦ (f ω * u) ^ 2) = fun ω ↦ (f ω) ^ 2 * u ^ 2 := by
      ext ω
      ring
    rw [hpt, integral_mul_const, hpseudo, zero_mul]
  have hdiff_sq :
      (∫ ω, (f ω * u).re * (f ω * u).re ∂μ) -
        (∫ ω, (f ω * u).im * (f ω * u).im ∂μ) = 0 := by
    have hre := Complex.reCLM.integral_comp_comm hfu_sq_int
    rw [hsq_zero, map_zero] at hre
    change ∫ ω, ((f ω * u) ^ 2).re ∂μ = 0 at hre
    have hpt : (fun ω ↦ ((f ω * u) ^ 2).re) =
        fun ω ↦ (f ω * u).re * (f ω * u).re - (f ω * u).im * (f ω * u).im := by
      ext ω
      simp [sq]
    rw [hpt, integral_sub hre_sq_int him_sq_int] at hre
    exact hre
  have hcross : ∫ ω, (f ω * u).re * (f ω * u).im ∂μ = 0 := by
    have him := Complex.imCLM.integral_comp_comm hfu_sq_int
    rw [hsq_zero, map_zero] at him
    change ∫ ω, ((f ω * u) ^ 2).im ∂μ = 0 at him
    have hpt : (fun ω ↦ ((f ω * u) ^ 2).im) =
        fun ω ↦ 2 * ((f ω * u).re * (f ω * u).im) := by
      ext ω
      simp [sq]
      ring
    rw [hpt, integral_const_mul] at him
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at him
    exact him
  have heval0 : ∀ ω, (InformationTheory.complexToR2 (f ω * u)) 0 = (f ω * u).re := fun _ ↦ rfl
  have heval1 : ∀ ω, (InformationTheory.complexToR2 (f ω * u)) 1 = (f ω * u).im := fun _ ↦ rfl
  simp_rw [heval0, heval1]
  refine ⟨?_, ?_, hcross⟩
  · linarith
  · linarith

/-- **Proposition `\ref{pro_central}` (asymptotic complex CLT)**: for $0 < \Gamma$, any phase
shifts $\theta : \mathbb{N} \to \mathbb{R}$, and i.i.d. proper complex fading coefficients
$h_n \in L^2(\mu)$ ($\mathbb{E}[h_0] = 0$, $\mathbb{E}[\|h_0\|^2] = 1$,
$\mathbb{E}[h_0^2] = 0$), the normalized RIS channel sum `risNormalizedSum Γ θ h N` converges in
distribution as $N \to \infty$ to `InformationTheory.complexGaussian1D 0 1`. -/
theorem proposition_central_clt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Γ : ℝ} (hΓ : 0 < Γ) (θ : ℕ → ℝ) {h : ℕ → Ω → ℂ}
    (hindep : iIndepFun h μ) (hident : ∀ n, IdentDistrib (h n) (h 0) μ μ)
    (hLp : MemLp (h 0) 2 μ) (hmean : ∫ ω, h 0 ω ∂μ = 0)
    (hvar : ∫ ω, ‖h 0 ω‖ ^ 2 ∂μ = 1) (hpseudo : ∫ ω, (h 0 ω) ^ 2 ∂μ = 0) :
    TendstoInDistribution (fun N ω ↦ risNormalizedSum Γ θ h N ω) atTop id (fun _ ↦ μ)
      (InformationTheory.complexGaussian1D 0 1) := by
  let X : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun N n ω ↦
    InformationTheory.complexToR2
      (h n ω * risReflectionCoeff Γ (θ n) / ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ))
  let S : Matrix (Fin 2) (Fin 2) ℝ := ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hS : S.PosSemidef := by
    have hdiag : S = Matrix.diagonal (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
      ext i j
      by_cases hij : i = j <;> simp [S, hij]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun _ ↦ by norm_num
  have hLp_n : ∀ n, MemLp (h n) 2 μ := fun n ↦ (hident n).memLp_iff.mpr hLp
  have hnorm0_sq_int : Integrable (fun ω ↦ ‖h 0 ω‖ ^ 2) μ := by
    simpa using hLp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hmean_n : ∀ n, ∫ ω, h n ω ∂μ = 0 := fun n ↦ (hident n).integral_eq.trans hmean
  have hvar_n : ∀ n, ∫ ω, ‖h n ω‖ ^ 2 ∂μ = 1 := fun n ↦ by
    have hnorm_meas : Measurable (fun z : ℂ ↦ ‖z‖ ^ 2) := (continuous_norm.pow 2).measurable
    have hid_norm : IdentDistrib (fun ω ↦ ‖h n ω‖ ^ 2) (fun ω ↦ ‖h 0 ω‖ ^ 2) μ μ :=
      (hident n).comp hnorm_meas
    exact hid_norm.integral_eq.trans hvar
  have hpseudo_n : ∀ n, ∫ ω, (h n ω) ^ 2 ∂μ = 0 := fun n ↦ by
    have hsq_meas : Measurable (fun z : ℂ ↦ z ^ 2) := (continuous_pow 2).measurable
    have hid_sq : IdentDistrib (fun ω ↦ (h n ω) ^ 2) (fun ω ↦ (h 0 ω) ^ 2) μ μ :=
      (hident n).comp hsq_meas
    exact hid_sq.integral_eq.trans hpseudo
  have hX_Lp : ∀ N, ∀ n < N, MemLp (X N n) 2 μ := by
    intro N n _
    have hscale : MemLp (fun ω ↦ h n ω * risReflectionCoeff Γ (θ n) /
        ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ)) 2 μ := by
      have hmul : (fun ω ↦ h n ω * risReflectionCoeff Γ (θ n) /
          ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ)) =
          fun ω ↦ (risReflectionCoeff Γ (θ n) / ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ)) * h n ω := by
        ext ω
        ring
      rw [hmul]
      exact (hLp_n n).const_mul _
    have haesm : AEStronglyMeasurable (X N n) μ :=
      (InformationTheory.complexToR2.measurable.comp_aemeasurable
        hscale.aemeasurable).aestronglyMeasurable
    have heq_norm : (fun ω ↦ ‖X N n ω‖) =
        fun ω ↦ ‖h n ω * risReflectionCoeff Γ (θ n) / ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ)‖ :=
      funext fun ω ↦ InformationTheory.norm_complexToR2 _
    change eLpNorm (X N n) 2 μ < ⊤
    rw [← eLpNorm_norm _ haesm, heq_norm, eLpNorm_norm _ hscale.aestronglyMeasurable]
    exact hscale.eLpNorm_lt_top
  have hX_indep : ∀ N, iIndepFun ((Finset.range N).restrict (X N)) μ := by
    intro N
    have hrest : iIndepFun ((Finset.range N).restrict h) μ :=
      iIndepFun.precomp (g := (Subtype.val : Finset.range N → ℕ)) Subtype.val_injective hindep
    let g : Finset.range N → ℂ → EuclideanSpace ℝ (Fin 2) := fun i z ↦
      InformationTheory.complexToR2
        (z * risReflectionCoeff Γ (θ i.1) / ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ))
    have hg_meas : ∀ i, Measurable (g i) := fun _ ↦
      InformationTheory.complexToR2.measurable.comp (by fun_prop)
    exact hrest.comp g hg_meas
  have hX_mean : ∀ N, ∀ n < N, ∫ ω, X N n ω ∂μ = 0 := by
    intro N n _
    let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := InformationTheory.complexToR2
        map_add' := InformationTheory.complexToR2_add
        map_smul' := fun r z ↦ by
          ext i
          fin_cases i <;> simp
        cont := by
          have hfun : (InformationTheory.complexToR2 : ℂ → EuclideanSpace ℝ (Fin 2)) =
              fun z ↦ WithLp.toLp 2 ![z.re, z.im] :=
            funext InformationTheory.complexToR2_apply
          rw [hfun]
          refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
          fin_cases i <;> dsimp only <;> fun_prop }
    have hL_eq : ∀ z : ℂ, InformationTheory.complexToR2 z = L z := fun _ ↦ rfl
    have hint_c : Integrable (fun ω ↦ h n ω * risReflectionCoeff Γ (θ n) /
        ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ)) μ := by
      have hmul : (fun ω ↦ h n ω * risReflectionCoeff Γ (θ n) /
          ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ)) =
          fun ω ↦ (risReflectionCoeff Γ (θ n) / ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ)) * h n ω := by
        ext ω
        ring
      rw [hmul]
      exact ((hLp_n n).integrable one_le_two).const_mul _
    simp_rw [X, hL_eq]
    rw [L.integral_comp_comm hint_c, integral_div, integral_mul_const, hmean_n n, zero_mul,
      zero_div, map_zero]
  have hX_norm : ∀ {N : ℕ}, 1 ≤ N → ∀ n ω, ‖X N n ω‖ = ‖h n ω‖ / Real.sqrt (N : ℝ) := by
    intro N hN n ω
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hden_pos : 0 < Γ * Real.sqrt (N : ℝ) := mul_pos hΓ hsqrt_pos
    dsimp only [X]
    rw [InformationTheory.norm_complexToR2, norm_div, norm_mul, norm_risReflectionCoeff hΓ.le,
      Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    field_simp [hΓ.ne', hsqrt_pos.ne']
  have hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N,
        ∫ ω in {ω | ε < ‖X N n ω‖}, ‖X N n ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    intro ε hε
    let F : ℕ → Ω → ℝ := fun N ω ↦
      if ε * Real.sqrt (N : ℝ) < ‖h 0 ω‖ then ‖h 0 ω‖ ^ 2 else 0
    have hsum_eq : ∀ᶠ N in atTop,
        (∑ n ∈ Finset.range N, ∫ ω in {ω | ε < ‖X N n ω‖}, ‖X N n ω‖ ^ 2 ∂μ) =
          ∫ ω, F N ω ∂μ := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
      have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      let s : Set ℂ := {z : ℂ | ε * Real.sqrt (N : ℝ) < ‖z‖}
      have hs_meas : MeasurableSet s := measurableSet_lt measurable_const continuous_norm.measurable
      have hterm : ∀ n ∈ Finset.range N,
          ∫ ω in {ω | ε < ‖X N n ω‖}, ‖X N n ω‖ ^ 2 ∂μ =
            (1 / (N : ℝ)) * ∫ ω, F N ω ∂μ := by
        intro n _
        have hset : {ω | ε < ‖X N n ω‖} = (h n) ⁻¹' s := by
          ext ω
          change ε < ‖X N n ω‖ ↔ ε * Real.sqrt (N : ℝ) < ‖h n ω‖
          rw [hX_norm hN n ω, lt_div_iff₀ hsqrt_pos]
        have hpt : (fun ω ↦ ‖X N n ω‖ ^ 2) = fun ω ↦ (1 / (N : ℝ)) * ‖h n ω‖ ^ 2 := by
          ext ω
          rw [hX_norm hN n ω, div_pow, Real.sq_sqrt hN_pos.le]
          ring
        have hmap_n : ∫ z in s, ‖z‖ ^ 2 ∂(μ.map (h n)) =
            ∫ ω in (h n) ⁻¹' s, ‖h n ω‖ ^ 2 ∂μ :=
          MeasureTheory.setIntegral_map hs_meas
            (continuous_norm.pow 2).aestronglyMeasurable (hLp_n n).aemeasurable
        have hind_0 : ∫ z in s, ‖z‖ ^ 2 ∂(μ.map (h 0)) = ∫ ω, F N ω ∂μ := by
          have hmap_0 := MeasureTheory.integral_map hLp.aemeasurable
            (((continuous_norm.pow 2).measurable.indicator hs_meas).aestronglyMeasurable)
          change ∫ y : ℂ, s.indicator (fun z : ℂ ↦ ‖z‖ ^ 2) y ∂(μ.map (h 0)) =
            ∫ ω, s.indicator (fun z : ℂ ↦ ‖z‖ ^ 2) (h 0 ω) ∂μ at hmap_0
          rw [← integral_indicator hs_meas, hmap_0]
          congr 1
        rw [hset, hpt, integral_const_mul, ← hmap_n, (hident n).map_eq, hind_0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hN_pos.ne']
    have hF_meas : ∀ N, AEStronglyMeasurable (F N) μ := fun N ↦ by
      let φ : ℂ → ℝ := fun z ↦ if ε * Real.sqrt (N : ℝ) < ‖z‖ then ‖z‖ ^ 2 else 0
      have hφ_meas : Measurable φ :=
        Measurable.ite (measurableSet_lt measurable_const continuous_norm.measurable)
          (continuous_norm.pow 2).measurable measurable_const
      exact (hφ_meas.comp_aemeasurable hLp.aemeasurable).aestronglyMeasurable
    have hF_bound : ∀ N, ∀ᵐ ω ∂μ, ‖F N ω‖ ≤ ‖h 0 ω‖ ^ 2 := fun N ↦
      ae_of_all _ fun ω ↦ by
        dsimp only [F]
        split_ifs <;> simp
    have hF_lim : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ F N ω) atTop (𝓝 0) :=
      ae_of_all _ fun ω ↦ by
        have hsqrt_top : Tendsto (fun N : ℕ ↦ ε * Real.sqrt (N : ℝ)) atTop atTop :=
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hsqrt_top.eventually (eventually_gt_atTop ‖h 0 ω‖)] with N hN_gt
        simp [F, not_lt.mpr hN_gt.le]
    have hdct : Tendsto (fun N ↦ ∫ ω, F N ω ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun ω ↦ ‖h 0 ω‖ ^ 2) hF_meas
        hnorm0_sq_int hF_bound hF_lim
    rw [integral_zero] at hdct
    exact hdct.congr' (hsum_eq.mono fun _ h ↦ h.symm)
  have hcov : ∀ a b : Fin 2,
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ∫ ω, X N n ω a * X N n ω b ∂μ) atTop (𝓝 (S a b)) := by
    intro a b
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN ↦ ?_
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN)
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hterm : ∀ n ∈ Finset.range N,
        ∫ ω, X N n ω a * X N n ω b ∂μ = (1 / (N : ℝ)) * S a b := by
      intro n _
      let u : ℂ := Complex.exp (-((θ n : ℂ) * Complex.I))
      have hcoord : ∀ c : Fin 2, ∀ ω,
          X N n ω c = (1 / Real.sqrt (N : ℝ)) *
            (InformationTheory.complexToR2 (h n ω * u)) c := by
        intro c ω
        have hscaled : h n ω * risReflectionCoeff Γ (θ n) / ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) =
            (1 / Real.sqrt (N : ℝ)) • (h n ω * u) := by
          rw [risReflectionCoeff_def, Complex.real_smul]
          dsimp only [u]
          push_cast
          have hΓ_ne : (Γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ.ne'
          have hs_ne : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
          field_simp [hΓ_ne, hs_ne]
        dsimp only [X]
        rw [hscaled, InformationTheory.complexToR2_smul]
        rfl
      have hpt : (fun ω ↦ X N n ω a * X N n ω b) =
          fun ω ↦ (1 / (N : ℝ)) *
            ((InformationTheory.complexToR2 (h n ω * u)) a *
              (InformationTheory.complexToR2 (h n ω * u)) b) := by
        ext ω
        rw [hcoord a ω, hcoord b ω]
        have hsq : (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) = 1 / (N : ℝ) := by
          rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hN_pos.le]
        calc
          (1 / Real.sqrt (N : ℝ)) * (InformationTheory.complexToR2 (h n ω * u)) a *
              ((1 / Real.sqrt (N : ℝ)) * (InformationTheory.complexToR2 (h n ω * u)) b)
            = ((1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ))) *
                ((InformationTheory.complexToR2 (h n ω * u)) a *
                  (InformationTheory.complexToR2 (h n ω * u)) b) := by ring
          _ = _ := by rw [hsq]
      rw [hpt, integral_const_mul]
      congr 1
      obtain ⟨hm0, hm1, hm01⟩ :=
        rotatedFading_planar_moments (θ n) (hLp_n n) (hvar_n n) (hpseudo_n n)
      have hm10 : ∫ ω, (InformationTheory.complexToR2 (h n ω * u)) 1 *
          (InformationTheory.complexToR2 (h n ω * u)) 0 ∂μ = 0 := by
        simp_rw [mul_comm]
        exact hm01
      fin_cases a <;> fin_cases b
      · simpa [S] using hm0
      · simpa [S] using hm01
      · simpa [S] using hm10
      · simpa [S] using hm1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc, mul_one_div, div_self hN_pos.ne', one_mul]
  have hZ : HasLaw InformationTheory.complexToR2 (multivariateGaussian 0 S)
      (InformationTheory.complexGaussian1D 0 1) := by
    refine ⟨InformationTheory.complexToR2.measurable.aemeasurable, ?_⟩
    rw [InformationTheory.map_complexToR2_complexGaussian1D 0 zero_le_one,
      InformationTheory.complexToR2_zero]
  have hclt := tendstoInDistribution_sum_multivariateGaussian_of_lindeberg hS hX_Lp hX_indep
    hX_mean hlind hcov hZ
  have hinv_cont : Continuous (InformationTheory.complexToR2.symm :
      EuclideanSpace ℝ (Fin 2) → ℂ) := by
    have hfun : (InformationTheory.complexToR2.symm : EuclideanSpace ℝ (Fin 2) → ℂ) =
        fun x ↦ (x.ofLp 0 : ℂ) + (x.ofLp 1 : ℂ) * Complex.I :=
      funext InformationTheory.complexToR2_symm_apply
    rw [hfun]
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
      (continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
    exact (Complex.continuous_ofReal.comp hc0).add
      ((Complex.continuous_ofReal.comp hc1).mul continuous_const)
  have hcomp := hclt.continuous_comp hinv_cont
  have hleft : (fun N ↦ InformationTheory.complexToR2.symm ∘
      fun ω ↦ ∑ n ∈ Finset.range N, X N n ω) =
      fun N ω ↦ risNormalizedSum Γ θ h N ω := by
    funext N ω
    dsimp only [Function.comp_apply, X]
    have hsum_r2 : ∑ n ∈ Finset.range N,
        InformationTheory.complexToR2
          (h n ω * risReflectionCoeff Γ (θ n) / ((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ)) =
        InformationTheory.complexToR2 (risNormalizedSum Γ θ h N ω) := by
      rw [risNormalizedSum_def, Finset.sum_div]
      induction Finset.range N using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, InformationTheory.complexToR2_add, ih]
    rw [hsum_r2, MeasurableEquiv.symm_apply_apply]
  have hright : (InformationTheory.complexToR2.symm ∘ InformationTheory.complexToR2) = id := by
    funext z
    exact InformationTheory.complexToR2.left_inv z
  rwa [hleft, hright] at hcomp

/-! ### 2. DPC System Capacity Upper Bound and Wishart Expectation -/

private lemma concaveOn_logb_two_one_add_mul {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ Real.logb 2 (1 + c * t)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hx' : 1 + c * x ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi]
    have : 0 ≤ c * x := mul_nonneg hc hx0
    linarith
  have hy' : 1 + c * y ∈ Set.Ioi (0 : ℝ) := by
    rw [Set.mem_Ioi]
    have : 0 ≤ c * y := mul_nonneg hc hy0
    linarith
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at hlog
  have haff : a * (1 + c * x) + b * (1 + c * y) = 1 + c * (a * x + b * y) := by
    calc
      a * (1 + c * x) + b * (1 + c * y) = (a + b) * 1 + c * (a * x + b * y) := by ring
      _ = 1 + c * (a * x + b * y) := by rw [hab, one_mul]
  rw [haff] at hlog
  simp only [smul_eq_mul, Real.logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc
    a * (Real.log (1 + c * x) / Real.log 2) + b * (Real.log (1 + c * y) / Real.log 2)
      = (a * Real.log (1 + c * x) + b * Real.log (1 + c * y)) / Real.log 2 := by ring
    _ ≤ Real.log (1 + c * (a * x + b * y)) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog hlog2_pos.le

private lemma matrix_mul_conjTranspose_diag_re_nonneg {K M : ℕ}
    (A : Matrix (Fin K) (Fin M) ℂ) (k : Fin K) :
    0 ≤ ((A * Aᴴ) k k).re := by
  have hentry : ((A * Aᴴ) k k).re = ∑ m : Fin M, ‖A k m‖ ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : A k m * star (A k m) = ((‖A k m‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]
    rw [hmul, Complex.ofReal_re]
  rw [hentry]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma continuous_logb_two_one_add_mul {c : ℝ} (hc : 0 ≤ c) :
    Continuous (fun t : ℝ ↦ Real.logb 2 (1 + c * max 0 t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hpos : 1 + c * max 0 t ≠ 0 := by
    have : 0 ≤ c * max 0 t := mul_nonneg hc (le_max_left 0 t)
    linarith
  have hlogb : ContinuousAt (fun u : ℝ ↦ Real.logb 2 u) (1 + c * max 0 t) :=
    Real.continuousAt_logb hpos
  have harg : Continuous (fun s : ℝ ↦ 1 + c * max 0 s) :=
    continuous_const.add (continuous_const.mul (continuous_const.max continuous_id))
  exact ContinuousAt.comp (g := fun u : ℝ ↦ Real.logb 2 u)
    (f := fun s : ℝ ↦ 1 + c * max 0 s) hlogb harg.continuousAt

private lemma integrable_logb_one_add_mul_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : ℝ} (hc : 0 ≤ c) {X : Ω → ℝ}
    (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X μ) :
    Integrable (fun ω ↦ Real.logb 2 (1 + c * X ω)) μ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmax : (fun ω ↦ Real.logb 2 (1 + c * X ω)) =
      fun ω ↦ Real.logb 2 (1 + c * max 0 (X ω)) := by
    ext ω
    rw [max_eq_right (hX_nn ω)]
  rw [hmax]
  refine (hX_int.const_mul (c / Real.log 2)).mono'
    ((continuous_logb_two_one_add_mul hc).comp_aestronglyMeasurable hX_int.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  rw [max_eq_right (hX_nn ω)]
  have hcx_nn : 0 ≤ c * X ω := mul_nonneg hc (hX_nn ω)
  have hlog_nn : 0 ≤ Real.logb 2 (1 + c * X ω) :=
    Real.logb_nonneg one_lt_two (by linarith)
  rw [Real.norm_of_nonneg hlog_nn, Real.logb]
  have hle : Real.log (1 + c * X ω) ≤ c * X ω := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + c * X ω)
    linarith
  calc
    Real.log (1 + c * X ω) / Real.log 2 ≤ (c * X ω) / Real.log 2 :=
      div_le_div_of_nonneg_right hle hlog2_pos.le
    _ = (c / Real.log 2) * X ω := by ring

/-- **Proposition `\ref{upperbound}` (Jensen's upper bound on DPC capacity, Appendix A Eq. (24))**:
for any random channel matrix $\mathbf{G}(\omega) \in \mathbb{C}^{K \times M}$ whose diagonal
Gram entries $[\mathbf{G}\mathbf{G}^H]_{k,k}$ are integrable, concavity of
$t \mapsto \log_2(1 + c_k t)$ on $[0, \infty)$ yields
$$C = \mathbb{E}\left[\sum_k \log_2\left(1 + \frac{P\Lambda_k}{K\sigma^2}
[\mathbf{G}\mathbf{G}^H]_{k,k}\right)\right] \le \sum_k \log_2\left(1 +
\frac{P\Lambda_k}{K\sigma^2} \mathbb{E}\left[[\mathbf{G}\mathbf{G}^H]_{k,k}\right]\right).$$ -/
theorem proposition_capacity_upper_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K M : ℕ} {P σSq : ℝ} (hP : 0 ≤ P) (hσ : 0 < σSq)
    {Λ : Fin K → ℝ} (hΛ : ∀ k, 0 ≤ Λ k) {G : Ω → Matrix (Fin K) (Fin M) ℂ}
    (hG_int : ∀ k, Integrable (fun ω ↦ ((G ω * (G ω)ᴴ) k k).re) μ) :
    dpcSystemCapacity μ P σSq Λ G ≤
      ∑ k : Fin K,
        Real.logb 2 (1 + (P * Λ k / ((K : ℝ) * σSq)) * ∫ ω, ((G ω * (G ω)ᴴ) k k).re ∂μ) := by
  rw [dpcSystemCapacity_def]
  have hterm_int : ∀ k ∈ Finset.univ,
      Integrable (fun ω ↦ Real.logb 2
        (1 + (P * Λ k / ((K : ℝ) * σSq)) * ((G ω * (G ω)ᴴ) k k).re)) μ := by
    intro k _
    have hc : 0 ≤ P * Λ k / ((K : ℝ) * σSq) := by
      have := hΛ k
      positivity
    exact integrable_logb_one_add_mul_of_nonneg hc
      (fun ω ↦ matrix_mul_conjTranspose_diag_re_nonneg (G ω) k) (hG_int k)
  rw [integral_finsetSum Finset.univ hterm_int]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  let c : ℝ := P * Λ k / ((K : ℝ) * σSq)
  have hc : 0 ≤ c := by
    have := hΛ k
    positivity
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ Real.logb 2 (1 + c * t)) :=
    concaveOn_logb_two_one_add_mul hc
  have hcont : ContinuousOn (fun t ↦ Real.logb 2 (1 + c * t)) (Set.Ici (0 : ℝ)) := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hpos : 1 + c * t ≠ 0 := by
      have : 0 ≤ c * t := mul_nonneg hc ht0
      linarith
    have hlogb : ContinuousAt (fun u : ℝ ↦ Real.logb 2 u) (1 + c * t) :=
      Real.continuousAt_logb hpos
    have harg : Continuous (fun s : ℝ ↦ 1 + c * s) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact (ContinuousAt.comp (g := fun u : ℝ ↦ Real.logb 2 u)
      (f := fun s : ℝ ↦ 1 + c * s) hlogb harg.continuousAt).continuousWithinAt
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t ↦ -Real.logb 2 (1 + c * t)) :=
    hconc.neg
  have hjensen := hconv.map_integral_le hcont.neg isClosed_Ici
    (ae_of_all _ fun ω ↦ matrix_mul_conjTranspose_diag_re_nonneg (G ω) k) (hG_int k)
    (hterm_int k (Finset.mem_univ k)).neg
  rw [integral_neg] at hjensen
  linarith

private noncomputable def matrixDiagReCLM (K : ℕ) (k : Fin K) :
    Matrix (Fin K) (Fin K) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (A k k).re
      map_add' := fun A B ↦ by simp
      map_smul' := fun r A ↦ by simp }

private lemma risChannel_wishart_diag_eq {K M : ℕ} {βbar : Fin K → ℝ}
    (hβ : ∀ k, 0 ≤ βbar k) (Γ : ℝ) (N : ℕ) (W : Matrix (Fin M) (Fin K) ℂ) (k : Fin K) :
    ((risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W) *
      (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W))ᴴ) k k).re =
      (βbar k * Γ ^ 2 * (N : ℝ)) * ((Wᴴ * W) k k).re := by
  let c : ℝ := Γ * Real.sqrt (N : ℝ)
  rw [risChannelMatrix_mul_conjTranspose_apply hβ ((c : ℂ) • W) k]
  have hgram : (((c : ℂ) • W)ᴴ * ((c : ℂ) • W)) k k =
      ((c ^ 2 : ℝ) : ℂ) * (Wᴴ * W) k k := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      star_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast
    ring
  rw [hgram]
  have hcsq : c ^ 2 = Γ ^ 2 * (N : ℝ) := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hmul : ((βbar k : ℝ) : ℂ) * (((c ^ 2 : ℝ) : ℂ) * (Wᴴ * W) k k) =
      ((βbar k * Γ ^ 2 * (N : ℝ) : ℝ) : ℂ) * (Wᴴ * W) k k := by
    rw [hcsq]
    push_cast
    ring
  rw [hmul, Complex.re_ofReal_mul]

/-- Integrability of the diagonal channel gain $[\mathbf{G}\mathbf{G}^H]_{k,k}$ under the
standard complex Gaussian matrix measure `ProbabilityTheory.stdComplexGaussianMatrix M K`. -/
theorem integrable_risChannel_diag_wishart {K M : ℕ} (βbar : Fin K → ℝ) (Γ : ℝ) (N : ℕ)
    (k : Fin K) :
    Integrable (fun W : Matrix (Fin M) (Fin K) ℂ ↦
      ((risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W) *
        (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W))ᴴ) k k).re)
      (ProbabilityTheory.stdComplexGaussianMatrix M K) := by
  have hint_mat : Integrable (fun W : Matrix (Fin M) (Fin K) ℂ ↦ Wᴴ * W)
      (ProbabilityTheory.stdComplexGaussianMatrix M K) :=
    ProbabilityTheory.integrable_conjTranspose_mul_complexGaussianMatrix M K 0 1
  have hint_entry : Integrable (fun W : Matrix (Fin M) (Fin K) ℂ ↦ ((Wᴴ * W) k k).re)
      (ProbabilityTheory.stdComplexGaussianMatrix M K) :=
    (matrixDiagReCLM K k).integrable_comp hint_mat
  have hpt : (fun W : Matrix (Fin M) (Fin K) ℂ ↦
      ((risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W) *
        (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W))ᴴ) k k).re) =
      fun W ↦ (max 0 (βbar k) * Γ ^ 2 * (N : ℝ)) * ((Wᴴ * W) k k).re := by
    ext W
    have hnonneg : ∀ j, 0 ≤ max 0 (βbar j) := fun _ ↦ le_max_left 0 _
    have hris : risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W) =
        risChannelMatrix (fun j ↦ max 0 (βbar j)) (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W) := by
      ext i m
      simp only [risChannelMatrix_apply]
      congr 2
      by_cases hi : 0 ≤ βbar i
      · rw [max_eq_right hi]
      · push Not at hi
        rw [max_eq_left hi.le, Real.sqrt_eq_zero_of_nonpos hi.le, Real.sqrt_zero]
    rw [hris, risChannel_wishart_diag_eq hnonneg Γ N W k]
  rw [hpt]
  exact hint_entry.const_mul _

/-- **Wishart diagonal expectation (Appendix A Eqs. (25)–(26))**: for
$\mathbf{G} = \mathbf{B}^{1/2}(\Gamma\sqrt{N}\mathbf{W})^T$ with $\mathbf{W} \sim
\mathcal{CN}(\mathbf{0}, \mathbf{I}_M \otimes \mathbf{I}_K)$,
$\mathbb{E}[[\mathbf{G}\mathbf{G}^H]_{k,k}] = \bar{\beta}^k \Gamma^2 M N$. -/
theorem expected_risChannel_diag_wishart {K M : ℕ} {βbar : Fin K → ℝ}
    (hβ : ∀ k, 0 ≤ βbar k) {Γ : ℝ} (_hΓ : 0 ≤ Γ) (N : ℕ) (k : Fin K) :
    ∫ W : Matrix (Fin M) (Fin K) ℂ,
      ((risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W) *
        (risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W))ᴴ) k k).re
      ∂(ProbabilityTheory.stdComplexGaussianMatrix M K) =
      βbar k * Γ ^ 2 * (M : ℝ) * (N : ℝ) := by
  have hint_mat : Integrable (fun W : Matrix (Fin M) (Fin K) ℂ ↦ Wᴴ * W)
      (ProbabilityTheory.stdComplexGaussianMatrix M K) :=
    ProbabilityTheory.integrable_conjTranspose_mul_complexGaussianMatrix M K 0 1
  have heval_wishart :
      ∫ W : Matrix (Fin M) (Fin K) ℂ, ((Wᴴ * W) k k).re
        ∂(ProbabilityTheory.stdComplexGaussianMatrix M K) = (M : ℝ) := by
    have hcomm := (matrixDiagReCLM K k).integral_comp_comm hint_mat
    rw [ProbabilityTheory.integral_conjTranspose_mul_stdComplexGaussianMatrix M K] at hcomm
    change ∫ W : Matrix (Fin M) (Fin K) ℂ, ((Wᴴ * W) k k).re
      ∂(ProbabilityTheory.stdComplexGaussianMatrix M K) =
      (((M : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) k k).re at hcomm
    simpa using hcomm
  simp_rw [risChannel_wishart_diag_eq hβ Γ N _ k]
  rw [integral_const_mul, heval_wishart]
  ring

/-- **Proposition `\ref{upperbound}` (Gaussian RIS channel capacity bound)**: under the
asymptotic Gaussian RIS model $\mathbf{H} = \Gamma\sqrt{N}\mathbf{W}$ with
$\mathbf{W} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M \otimes \mathbf{I}_K)$,
$$C \le \sum_k \log_2\left(1 + \frac{P\Lambda_k}{K\sigma^2}\bar{\beta}^k \Gamma^2 M N\right).$$ -/
theorem proposition_capacity_upper_bound_wishart {K M : ℕ} {P σSq Γ : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σSq) (hΓ : 0 ≤ Γ) {Λ βbar : Fin K → ℝ}
    (hΛ : ∀ k, 0 ≤ Λ k) (hβ : ∀ k, 0 ≤ βbar k) (N : ℕ) :
    dpcSystemCapacity (ProbabilityTheory.stdComplexGaussianMatrix M K) P σSq Λ
      (fun W ↦ risChannelMatrix βbar (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W)) ≤
      ∑ k : Fin K,
        Real.logb 2 (1 + (P * Λ k / ((K : ℝ) * σSq)) * (βbar k * Γ ^ 2 * (M : ℝ) * (N : ℝ))) := by
  have hub := proposition_capacity_upper_bound hP hσ hΛ
    (fun k ↦ integrable_risChannel_diag_wishart (M := M) βbar Γ N k)
  refine hub.trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [expected_risChannel_diag_wishart hβ hΓ N k]

/-- **Remark 2 (achievability when diagonal Gram entries are constant)**: whenever
$[\mathbf{G}(\omega)\mathbf{G}(\omega)^H]_{k,k}$ has almost-surely constant real part for each
user $k$ (in particular when the eigenvalues of $\mathbf{G}\mathbf{G}^H$ are equal), Jensen's
capacity upper bound holds with exact equality. -/
theorem remark_equal_eigenvalues_achievability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K M : ℕ} (P σSq : ℝ) (Λ : Fin K → ℝ)
    {G : Ω → Matrix (Fin K) (Fin M) ℂ} {d : Fin K → ℝ}
    (hconst : ∀ k, ∀ᵐ ω ∂μ, ((G ω * (G ω)ᴴ) k k).re = d k) :
    dpcSystemCapacity μ P σSq Λ G =
      ∑ k : Fin K,
        Real.logb 2 (1 + (P * Λ k / ((K : ℝ) * σSq)) * ∫ ω, ((G ω * (G ω)ᴴ) k k).re ∂μ) := by
  rw [dpcSystemCapacity_def]
  have hint_diag : ∀ k, ∫ ω, ((G ω * (G ω)ᴴ) k k).re ∂μ = d k := fun k ↦ by
    rw [integral_congr_ae (hconst k), integral_const, probReal_univ, one_smul]
  have hae_sum :
      (fun ω ↦ ∑ k : Fin K,
        Real.logb 2 (1 + (P * Λ k / ((K : ℝ) * σSq)) * ((G ω * (G ω)ᴴ) k k).re)) =ᵐ[μ]
      fun _ ↦ ∑ k : Fin K,
        Real.logb 2 (1 + (P * Λ k / ((K : ℝ) * σSq)) * ∫ ω, ((G ω * (G ω)ᴴ) k k).re ∂μ) := by
    have hall : ∀ᵐ ω ∂μ, ∀ k : Fin K, ((G ω * (G ω)ᴴ) k k).re = d k :=
      ae_all_iff.mpr hconst
    filter_upwards [hall] with ω hω
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hω k, hint_diag k]
  rw [integral_congr_ae hae_sum, integral_const, probReal_univ, one_smul]

/-- Specialization of `remark_equal_eigenvalues_achievability` when
$\mathbf{G}(\omega)\mathbf{G}(\omega)^H = c\mathbf{I}_K$ almost surely (all eigenvalues equal to
$c \in \mathbb{R}$). -/
theorem remark_scalar_gram_capacity_achievability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K M : ℕ} (P σSq : ℝ) (Λ : Fin K → ℝ)
    {G : Ω → Matrix (Fin K) (Fin M) ℂ} {c : ℝ}
    (heig : ∀ᵐ ω ∂μ, G ω * (G ω)ᴴ = ((c : ℝ) : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)) :
    dpcSystemCapacity μ P σSq Λ G =
      ∑ k : Fin K, Real.logb 2 (1 + (P * Λ k / ((K : ℝ) * σSq)) * c) := by
  have hconst : ∀ k : Fin K, ∀ᵐ ω ∂μ, ((G ω * (G ω)ᴴ) k k).re = c := fun k ↦ by
    filter_upwards [heig] with ω hω
    have hk := congrArg (fun M : Matrix (Fin K) (Fin K) ℂ ↦ (M k k).re) hω
    simpa using hk
  rw [remark_equal_eigenvalues_achievability P σSq Λ hconst]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_congr_ae (hconst k), integral_const, probReal_univ, one_smul]

/-! ### 3. Radial Aperture Path-Loss Integral and Infinite-RIS Capacity Ceiling -/

/-- Radial polar-coordinate aperture integrand
$\frac{A z_0^3 \lambda^2}{32\pi^2} \frac{\rho}{(\rho^2 + (z_0 + z_k)^2 / 4)^{7/2}}$
from Appendix B Eq. (29). -/
noncomputable def radialApertureIntegrand (A z₀ zₖ lam ρ : ℝ) : ℝ :=
  (A * z₀ ^ 3 * lam ^ 2 / (32 * Real.pi ^ 2)) *
    (ρ / (ρ ^ 2 + (z₀ + zₖ) ^ 2 / 4) ^ ((7 : ℝ) / 2))

/-- Definitional unfolding of `radialApertureIntegrand`. -/
theorem radialApertureIntegrand_def (A z₀ zₖ lam ρ : ℝ) :
    radialApertureIntegrand A z₀ zₖ lam ρ =
      (A * z₀ ^ 3 * lam ^ 2 / (32 * Real.pi ^ 2)) *
        (ρ / (ρ ^ 2 + (z₀ + zₖ) ^ 2 / 4) ^ ((7 : ℝ) / 2)) := by
  rw [radialApertureIntegrand]

private lemma hasDerivAt_radialKernel {d : ℝ} (hd : 0 < d) (ρ : ℝ) :
    HasDerivAt (fun r : ℝ ↦ -(1 / 5 : ℝ) * (r ^ 2 + d) ^ (-(5 : ℝ) / 2))
      (ρ / (ρ ^ 2 + d) ^ ((7 : ℝ) / 2)) ρ := by
  have hpos : 0 < ρ ^ 2 + d := by positivity
  have hinner : HasDerivAt (fun r : ℝ ↦ r ^ 2 + d) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ).add_const d
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ (-(5 : ℝ) / 2))
      ((-(5 : ℝ) / 2) * (ρ ^ 2 + d) ^ (-(5 : ℝ) / 2 - 1)) (ρ ^ 2 + d) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hcomp := (hpow.comp ρ hinner).const_mul (-(1 / 5 : ℝ))
  refine hcomp.congr_deriv ?_
  have hexp : -(5 : ℝ) / 2 - 1 = -((7 : ℝ) / 2) := by norm_num
  rw [hexp, Real.rpow_neg hpos.le]
  have hden_ne : (ρ ^ 2 + d) ^ ((7 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  field_simp [hden_ne]

private lemma radialKernel_eval_zero {z₀ zₖ : ℝ} (hz : 0 < z₀ + zₖ) :
    -(1 / 5 : ℝ) * ((0 : ℝ) ^ 2 + (z₀ + zₖ) ^ 2 / 4) ^ (-(5 : ℝ) / 2) =
      -(32 / (5 * (z₀ + zₖ) ^ 5)) := by
  have hhalf : 0 < (z₀ + zₖ) / 2 := half_pos hz
  have hbase : (0 : ℝ) ^ 2 + (z₀ + zₖ) ^ 2 / 4 = ((z₀ + zₖ) / 2) ^ (2 : ℝ) := by
    norm_num
    ring
  rw [hbase, ← Real.rpow_mul hhalf.le (2 : ℝ) (-(5 : ℝ) / 2)]
  have hexp : (2 : ℝ) * (-(5 : ℝ) / 2) = (-5 : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg hhalf.le, Real.rpow_ofNat]
  have hz_ne : z₀ + zₖ ≠ 0 := hz.ne'
  field_simp [hz_ne]
  ring

private lemma tendsto_radialKernel_atTop (d : ℝ) :
    Tendsto (fun r : ℝ ↦ -(1 / 5 : ℝ) * (r ^ 2 + d) ^ (-(5 : ℝ) / 2)) atTop (𝓝 0) := by
  have hquad : Tendsto (fun r : ℝ ↦ r ^ 2 + d) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
  have hrpow : Tendsto (fun r : ℝ ↦ (r ^ 2 + d) ^ (-((5 : ℝ) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (5 : ℝ) / 2)).comp hquad
  have heq : (fun r : ℝ ↦ -(1 / 5 : ℝ) * (r ^ 2 + d) ^ (-(5 : ℝ) / 2)) =
      fun r ↦ -(1 / 5 : ℝ) * (r ^ 2 + d) ^ (-((5 : ℝ) / 2)) := by
    ext r
    congr 2
    ring
  rw [heq]
  simpa using hrpow.const_mul (-(1 / 5 : ℝ))

/-- **Appendix B finite-disk aperture integral**: for $0 < z_0 + z_k$ and radius $R \in \mathbb{R}$,
$$\int_0^R \frac{A z_0^3 \lambda^2}{32\pi^2} \frac{\rho}{(\rho^2 + (z_0 + z_k)^2/4)^{7/2}}\,d\rho
= \frac{A z_0^3 \lambda^2}{5\pi^2(z_0 + z_k)^5} -
\frac{A z_0^3 \lambda^2}{160\pi^2(R^2 + (z_0 + z_k)^2/4)^{5/2}}.$$ -/
theorem proposition_channel_finite_disk_integral (A z₀ zₖ lam : ℝ) (hz : 0 < z₀ + zₖ) (R : ℝ) :
    ∫ ρ in (0 : ℝ)..R, radialApertureIntegrand A z₀ zₖ lam ρ =
      asymptoticChannelGainLimit A z₀ zₖ lam -
        A * z₀ ^ 3 * lam ^ 2 /
          (160 * Real.pi ^ 2 * (R ^ 2 + (z₀ + zₖ) ^ 2 / 4) ^ ((5 : ℝ) / 2)) := by
  let c : ℝ := A * z₀ ^ 3 * lam ^ 2 / (32 * Real.pi ^ 2)
  let d : ℝ := (z₀ + zₖ) ^ 2 / 4
  have hd : 0 < d := by positivity
  let F : ℝ → ℝ := fun r ↦ c * (-(1 / 5 : ℝ) * (r ^ 2 + d) ^ (-(5 : ℝ) / 2))
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt F (radialApertureIntegrand A z₀ zₖ lam r) r := fun r _ ↦
    (hasDerivAt_radialKernel hd r).const_mul c
  have hcont_int : Continuous (radialApertureIntegrand A z₀ zₖ lam) := by
    have hfun : radialApertureIntegrand A z₀ zₖ lam =
        fun r ↦ c * (r / (r ^ 2 + d) ^ ((7 : ℝ) / 2)) :=
      funext fun r ↦ radialApertureIntegrand_def A z₀ zₖ lam r
    rw [hfun]
    have hbase : Continuous (fun r : ℝ ↦ r ^ 2 + d) := (continuous_pow 2).add continuous_const
    have hden : Continuous (fun r : ℝ ↦ (r ^ 2 + d) ^ ((7 : ℝ) / 2)) :=
      hbase.rpow_const fun r ↦ Or.inl (by positivity)
    have hden_ne : ∀ r : ℝ, (r ^ 2 + d) ^ ((7 : ℝ) / 2) ≠ 0 :=
      fun r ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'
    exact continuous_const.mul (continuous_id.div hden hden_ne)
  have hint : IntervalIntegrable (radialApertureIntegrand A z₀ zₖ lam) volume 0 R :=
    hcont_int.intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [radialKernel_eval_zero hz]
  have hposR : 0 < R ^ 2 + d := by positivity
  have hnegR : (R ^ 2 + d) ^ (-(5 : ℝ) / 2) = ((R ^ 2 + d) ^ ((5 : ℝ) / 2))⁻¹ := by
    have hexp : -(5 : ℝ) / 2 = -((5 : ℝ) / 2) := by ring
    rw [hexp, Real.rpow_neg hposR.le]
  rw [hnegR, asymptoticChannelGainLimit_def]
  dsimp only [c, d]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hz_ne : z₀ + zₖ ≠ 0 := hz.ne'
  have hdenR : (R ^ 2 + (z₀ + zₖ) ^ 2 / 4) ^ ((5 : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hposR _).ne'
  field_simp [hpi, hz_ne, hdenR]
  ring

/-- Set-integral form of `proposition_channel_finite_disk_integral` over the open interval
`Set.Ioo (0 : ℝ) R` for $0 \le R$. -/
theorem proposition_channel_finite_disk_setIntegral (A z₀ zₖ lam : ℝ) (hz : 0 < z₀ + zₖ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ ρ in Set.Ioo (0 : ℝ) R, radialApertureIntegrand A z₀ zₖ lam ρ =
      asymptoticChannelGainLimit A z₀ zₖ lam -
        A * z₀ ^ 3 * lam ^ 2 /
          (160 * Real.pi ^ 2 * (R ^ 2 + (z₀ + zₖ) ^ 2 / 4) ^ ((5 : ℝ) / 2)) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR]
  exact proposition_channel_finite_disk_integral A z₀ zₖ lam hz R

/-- **Proposition `\ref{pro_channel}` (Appendix B Eq. (29) improper radial integral)**: for
$0 < z_0 + z_k$,
$$\int_0^{+\infty} \frac{A z_0^3 \lambda^2}{32\pi^2}
\frac{\rho}{(\rho^2 + (z_0 + z_k)^2/4)^{7/2}}\,d\rho =
\frac{A z_0^3 \lambda^2}{5\pi^2(z_0 + z_k)^5} =
\mathrm{asymptoticChannelGainLimit}\;A\;z_0\;z_k\;\lambda.$$ -/
theorem proposition_channel_path_loss_integral (A z₀ zₖ lam : ℝ) (hz : 0 < z₀ + zₖ) :
    ∫ ρ in Set.Ioi (0 : ℝ), radialApertureIntegrand A z₀ zₖ lam ρ =
      asymptoticChannelGainLimit A z₀ zₖ lam := by
  let c : ℝ := A * z₀ ^ 3 * lam ^ 2 / (32 * Real.pi ^ 2)
  let d : ℝ := (z₀ + zₖ) ^ 2 / 4
  have hd : 0 < d := by positivity
  let Φ : ℝ → ℝ := fun r ↦ -(1 / 5 : ℝ) * (r ^ 2 + d) ^ (-(5 : ℝ) / 2)
  let φ : ℝ → ℝ := fun r ↦ r / (r ^ 2 + d) ^ ((7 : ℝ) / 2)
  have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ φ r := fun r hr ↦ by
    have hr_pos : 0 < r := hr
    have hden_pos : 0 < (r ^ 2 + d) ^ ((7 : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    exact div_nonneg hr_pos.le hden_pos.le
  have hker : ∫ ρ in Set.Ioi (0 : ℝ), φ ρ = 0 - Φ 0 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun r _ ↦ hasDerivAt_radialKernel hd r) hnonneg (tendsto_radialKernel_atTop d)
  have hsplit : (fun ρ ↦ radialApertureIntegrand A z₀ zₖ lam ρ) = fun ρ ↦ c * φ ρ := rfl
  rw [hsplit, MeasureTheory.integral_const_mul, hker]
  dsimp only [Φ, d]
  rw [radialKernel_eval_zero hz, sub_neg_eq_add, zero_add, asymptoticChannelGainLimit_def]
  dsimp only [c]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hz_ne : z₀ + zₖ ≠ 0 := hz.ne'
  field_simp [hpi, hz_ne]

/-- **Proposition `\ref{systembound}` (Eq. (10), infinite-RIS asymptotic capacity ceiling)**:
if $\bar{\beta}_N^k \cdot N \to \beta_\infty^k$ for every user $k$ and the Gaussian RIS DPC
system capacity $C_N$ converges to $C$ as $N \to \infty$, then
$$C \le \tilde{C} = \sum_k \log_2\left(1 + \frac{P\Lambda_k\Gamma^2 M}{K\sigma^2}
\beta_\infty^k\right).$$ -/
theorem proposition_system_capacity_limit_bound {K M : ℕ} {P σSq Γ : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σSq) (hΓ : 0 ≤ Γ) {Λ : Fin K → ℝ} (hΛ : ∀ k, 0 ≤ Λ k)
    {βbar : ℕ → Fin K → ℝ} (hβ_nonneg : ∀ N k, 0 ≤ βbar N k)
    {βinf : Fin K → ℝ}
    (hβ_tendsto : ∀ k, Tendsto (fun N ↦ βbar N k * (N : ℝ)) atTop (𝓝 (βinf k)))
    {C : ℝ}
    (hC : Tendsto (fun N ↦ dpcSystemCapacity (ProbabilityTheory.stdComplexGaussianMatrix M K)
      P σSq Λ (fun W ↦ risChannelMatrix (βbar N) (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W)))
      atTop (𝓝 C)) :
    C ≤ asymptoticCapacityLimit P σSq Γ M Λ βinf := by
  let U : ℕ → ℝ := fun N ↦
    asymptoticCapacityLimit P σSq Γ M Λ (fun k ↦ βbar N k * (N : ℝ))
  have hle : ∀ N,
      dpcSystemCapacity (ProbabilityTheory.stdComplexGaussianMatrix M K) P σSq Λ
        (fun W ↦ risChannelMatrix (βbar N) (((Γ * Real.sqrt (N : ℝ) : ℝ) : ℂ) • W)) ≤ U N := by
    intro N
    refine (proposition_capacity_upper_bound_wishart hP hσ hΓ hΛ (hβ_nonneg N) N).trans_eq ?_
    dsimp only [U]
    rw [asymptoticCapacityLimit_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    ring
  have hβinf_nonneg : ∀ k, 0 ≤ βinf k := fun k ↦
    ge_of_tendsto' (hβ_tendsto k) fun N ↦ mul_nonneg (hβ_nonneg N k) (Nat.cast_nonneg N)
  have hU_tendsto : Tendsto U atTop (𝓝 (asymptoticCapacityLimit P σSq Γ M Λ βinf)) := by
    simp only [U, asymptoticCapacityLimit_def]
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    have harg : Tendsto
        (fun N ↦ 1 + (P * Λ k * Γ ^ 2 * (M : ℝ) / ((K : ℝ) * σSq)) * (βbar N k * (N : ℝ)))
        atTop (𝓝 (1 + (P * Λ k * Γ ^ 2 * (M : ℝ) / ((K : ℝ) * σSq)) * βinf k)) :=
      tendsto_const_nhds.add ((hβ_tendsto k).const_mul _)
    have hpos : 1 + (P * Λ k * Γ ^ 2 * (M : ℝ) / ((K : ℝ) * σSq)) * βinf k ≠ 0 := by
      have h1 := hΛ k
      have h2 := hβinf_nonneg k
      have : 0 ≤ (P * Λ k * Γ ^ 2 * (M : ℝ) / ((K : ℝ) * σSq)) * βinf k := by positivity
      linarith
    exact (Real.continuousAt_logb hpos).tendsto.comp harg
  exact le_of_tendsto_of_tendsto' hC hU_tendsto hle

end

end Papers.arxiv_2012_10736
