module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaowu Pan, Nicholas Arnold-Medabalimi,
   Karthik Duraisamy, "Sparsity-promoting algorithms for the discovery of informative Koopman
   invariant subspaces", arXiv:2002.10637, https://arxiv.org/abs/2002.10637, DOI:
   https://doi.org/10.1017/jfm.2021.271. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2002_10637.FrobeniusLeastSquares
public import Papers.arxiv_2002_10637.KoopmanSubspace

/-!
# Mode-Selection Error Analysis, Pareto Pruning, A Priori Losses, and Symmetry Cancellation

Formalization of a posteriori trajectory-error pruning, sorted Pareto reconstruction trade-offs,
a priori cross-validation losses, cylinder-wake symmetry cancellation, and joint intended-domain
witnesses from Pan, Arnold-Medabalimi, and Duraisamy (`arXiv:2002.10637`).

## Main declarations

- **Continuous a posteriori trajectory error**: `l2TimeNorm`, `l2TimeNorm_def`,
  `l2TimeNorm_nonneg`, `l2TimeNorm_eq_sqrt_integral_conj_mul`, `l2TimeNorm_smul`,
  `l2TimeNorm_pos`, `linearEvolveErr`, `linearEvolveErr_def`, `linearEvolveErr_nonneg`,
  `linearEvolveErr_smul`, `linearEvolveErr_eq_zero_of_isKoopmanGenEigenfunction`,
  `aPosterioriError`, `aPosterioriError_def`, `aPosterioriError_nonneg`,
  `bddAbove_linearEvolveErr_image`, `exists_isMaxOn_aPosterioriError`, `aPosterioriError_smul`,
  `aPosterioriError_eq_zero_of_isKoopmanGenEigenfunction`.
- **Discrete trajectory error, sorting & Pareto reconstruction**: `discreteL2TimeNorm`,
  `discreteL2TimeNorm_def`, `discreteL2TimeNorm_nonneg`, `discreteL2TimeNorm_smul`,
  `discreteL2TimeNorm_pos`, `discreteLinearEvolveErr`, `discreteLinearEvolveErr_def`,
  `discreteLinearEvolveErr_nonneg`, `discreteLinearEvolveErr_smul`,
  `discreteLinearEvolveErr_le_discreteAPosterioriError`, `discreteAPosterioriError`,
  `discreteAPosterioriError_def`, `discreteAPosterioriError_nonneg`,
  `discreteAPosterioriError_le`, `discreteAPosterioriError_smul`,
  `discreteAPosterioriError_eq_zero_of_isDiscreteKoopmanEigenfunction`, `sortErrorIndices`,
  `sortErrorIndices_def`, `monotone_comp_sortErrorIndices`, `selectedObservables`,
  `selectedObservables_def`, `selectedFeatureMatrix`, `selectedFeatureMatrix_def`,
  `reconstructionError`, `reconstructionError_def`, `reconstructionError_nonneg`,
  `reconstructionError_le_one`, `reconstructionError_eq_zero_iff`,
  `range_selectedFeatureMatrix_mono`, `reconstructionError_selectedFeatureMatrix_antitone`,
  `worstSelectedError_mono`.
- **A priori mean normalized accuracy**: `aprioriMeanErrDiscrete`, `aprioriMeanErrDiscrete_def`,
  `aprioriMeanErrDiscrete_nonneg`, `aprioriMeanErrDiscrete_smul`,
  `aprioriMeanErrDiscrete_eq_zero_of_isDiscreteKoopmanEigenfunction`,
  `aprioriMeanErrDiscrete_eq_zero_iff`, `aprioriMeanErrContinuous`,
  `aprioriMeanErrContinuous_def`, `aprioriMeanErrContinuous_nonneg`,
  `aprioriMeanErrContinuous_smul`,
  `aprioriMeanErrContinuous_eq_zero_of_isKoopmanGenEigenfunction`,
  `aprioriMeanErrContinuous_eq_zero_iff`.
- **Symmetry cancellation & witnesses**: `intervalIntegral_eq_zero_of_odd`,
  `cylinder_wake_symmetry_cancellation_witness`, `apriori_lt_discreteAPosteriori_witness`,
  `fixedPoint_aPosteriori_pareto_witness`, `fixedPoint_apriori_continuous_witness`.

## Source correspondence

- **Section 3.1, Eqs. (3.1)–(3.5), and Section 3.3, Eqs. (3.23)–(3.24)**: `l2TimeNorm`,
  `linearEvolveErr`, `aPosterioriError`, `discreteL2TimeNorm`, `discreteLinearEvolveErr`,
  `discreteAPosterioriError`, `sortErrorIndices`, `selectedObservables`, `selectedFeatureMatrix`,
  `reconstructionError`, `reconstructionError_selectedFeatureMatrix_antitone`,
  `worstSelectedError_mono`, `aprioriMeanErrDiscrete`, `aprioriMeanErrContinuous`.
- **Sections 4.2.1 and 4.2.3**: `intervalIntegral_eq_zero_of_odd`,
  `cylinder_wake_symmetry_cancellation_witness`, `apriori_lt_discreteAPosteriori_witness`.
- **Section 4.1.1**: `fixedPoint_aPosteriori_pareto_witness`,
  `fixedPoint_apriori_continuous_witness`.
-/

@[expose] public section

open Dynamics.Semigroup
open scoped Matrix Matrix.Norms.Frobenius ComplexConjugate ComplexOrder

noncomputable section

namespace Papers.arxiv_2002_10637

/-! ### 1. Continuous a posteriori trajectory error (Section 3.1, Eqs. (3.1)–(3.2)) -/

section ContinuousAPosteriori
variable {X : Type*}

/-- Time-averaged $L^2([0, T])$ norm of observable `g` along the trajectory $t \mapsto
\Phi_t(x_0)$: $\sqrt{\frac{1}{T} \int_0^T \|g(\Phi_t(x_0))\|^2\,dt}$ (Section 3.1, Eq. (3.1)). -/
def l2TimeNorm (g : X → ℂ) (Φ : ℝ → X → X) (x₀ : X) (T : ℝ) : ℝ :=
  Real.sqrt ((1 / T) * ∫ t in (0 : ℝ)..T, ‖g (Φ t x₀)‖ ^ 2)
lemma l2TimeNorm_def (g : X → ℂ) (Φ : ℝ → X → X) (x₀ : X) (T : ℝ) :
    l2TimeNorm g Φ x₀ T = Real.sqrt ((1 / T) * ∫ t in (0 : ℝ)..T, ‖g (Φ t x₀)‖ ^ 2) := rfl
/-- Nonnegativity of `l2TimeNorm`. -/
theorem l2TimeNorm_nonneg (g : X → ℂ) (Φ : ℝ → X → X) (x₀ : X) (T : ℝ) :
    0 ≤ l2TimeNorm g Φ x₀ T := Real.sqrt_nonneg _

/-- Rewrites `l2TimeNorm` using the real part of the Hermitian integrand $\varphi^* \varphi$
(Section 3.1, following Eq. (3.2)). -/
theorem l2TimeNorm_eq_sqrt_integral_conj_mul (g : X → ℂ) (Φ : ℝ → X → X) (x₀ : X) (T : ℝ) :
    l2TimeNorm g Φ x₀ T =
      Real.sqrt ((1 / T) * ∫ t in (0 : ℝ)..T, (conj (g (Φ t x₀)) * g (Φ t x₀)).re) := by
  rw [l2TimeNorm_def]; congr 2; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Positive homogeneity of `l2TimeNorm` under scalar multiplication of the observable. -/
theorem l2TimeNorm_smul (c : ℂ) (g : X → ℂ) (Φ : ℝ → X → X) (x₀ : X) (T : ℝ) :
    l2TimeNorm (c • g) Φ x₀ T = ‖c‖ * l2TimeNorm g Φ x₀ T := by
  rw [l2TimeNorm_def, l2TimeNorm_def]
  have hint :
      (∫ t in (0 : ℝ)..T, ‖(c • g) (Φ t x₀)‖ ^ 2) =
        ‖c‖ ^ 2 * ∫ t in (0 : ℝ)..T, ‖g (Φ t x₀)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [hint, show (1 / T) * (‖c‖ ^ 2 * ∫ t in (0 : ℝ)..T, ‖g (Φ t x₀)‖ ^ 2) =
      ‖c‖ ^ 2 * ((1 / T) * ∫ t in (0 : ℝ)..T, ‖g (Φ t x₀)‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

/-- Strict positivity of `l2TimeNorm` on a positive horizon `0 < T` when the trajectory
observable is continuous on `[0, T]` and nonzero at some point in `[0, T]`. -/
theorem l2TimeNorm_pos {g : X → ℂ} {Φ : ℝ → X → X} {x₀ : X} {T : ℝ}
    (hT : 0 < T) (hcont : ContinuousOn (fun t : ℝ ↦ g (Φ t x₀)) (Set.uIcc 0 T))
    (hne : ∃ t ∈ Set.Icc 0 T, g (Φ t x₀) ≠ 0) :
    0 < l2TimeNorm g Φ x₀ T := by
  rw [Set.uIcc_of_le hT.le] at hcont
  obtain ⟨t, ht_mem, ht_ne⟩ := hne
  have hint_pos : 0 < ∫ s in (0 : ℝ)..T, ‖g (Φ s x₀)‖ ^ 2 :=
    intervalIntegral.integral_pos hT (hcont.norm.pow 2) (fun _ _ ↦ sq_nonneg _)
      ⟨t, ht_mem, sq_pos_iff.mpr (norm_ne_zero_iff.mpr ht_ne)⟩
  rw [l2TimeNorm_def, Real.sqrt_pos]; exact mul_pos (div_pos one_pos hT) hint_pos

/-- Normalized pointwise deviation from exponential linear evolution along $\Phi_t(x_0)$:
$e_{\varphi, x_0}(t) = \lvert \varphi(\Phi_t(x_0)) - e^{\lambda t} \varphi(x_0) \rvert /
\|\varphi(\Phi_\cdot(x_0))\|_2$ (Section 3.1, Eq. (3.1)). -/
def linearEvolveErr (φ : X → ℂ) (lam : ℂ) (Φ : ℝ → X → X) (x₀ : X) (T t : ℝ) : ℝ :=
  ‖φ (Φ t x₀) - Complex.exp (lam * (t : ℂ)) * φ x₀‖ / l2TimeNorm φ Φ x₀ T
lemma linearEvolveErr_def (φ : X → ℂ) (lam : ℂ) (Φ : ℝ → X → X) (x₀ : X) (T t : ℝ) :
    linearEvolveErr φ lam Φ x₀ T t =
      ‖φ (Φ t x₀) - Complex.exp (lam * (t : ℂ)) * φ x₀‖ / l2TimeNorm φ Φ x₀ T := rfl
/-- Nonnegativity of `linearEvolveErr`. -/
theorem linearEvolveErr_nonneg (φ : X → ℂ) (lam : ℂ) (Φ : ℝ → X → X) (x₀ : X) (T t : ℝ) :
    0 ≤ linearEvolveErr φ lam Φ x₀ T t := div_nonneg (norm_nonneg _) (l2TimeNorm_nonneg _ _ _ _)

/-- Scale invariance of `linearEvolveErr` under nonzero complex rescaling of the observable. -/
theorem linearEvolveErr_smul {c : ℂ} (hc : c ≠ 0) (φ : X → ℂ) (lam : ℂ) (Φ : ℝ → X → X)
    (x₀ : X) (T t : ℝ) :
    linearEvolveErr (c • φ) lam Φ x₀ T t = linearEvolveErr φ lam Φ x₀ T t := by
  rw [linearEvolveErr_def, linearEvolveErr_def, l2TimeNorm_smul]
  have hnum :
      ‖(c • φ) (Φ t x₀) - Complex.exp (lam * (t : ℂ)) * (c • φ) x₀‖ =
        ‖c‖ * ‖φ (Φ t x₀) - Complex.exp (lam * (t : ℂ)) * φ x₀‖ := by
    rw [← norm_mul]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

/-- Along a semiflow $\Phi$, a continuous-orbit Koopman generator eigenfunction has zero pointwise
linear-evolution error at all $t \ge 0$. -/
theorem linearEvolveErr_eq_zero_of_isKoopmanGenEigenfunction {φ : X → ℂ} {lam : ℂ}
    {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ) (hcont : HasContinuousKoopmanOrbit Φ φ)
    (hgen : IsKoopmanGenEigenfunction Φ φ lam) {x₀ : X} {T t : ℝ} (ht : 0 ≤ t) :
    linearEvolveErr φ lam Φ x₀ T t = 0 := by
  rw [linearEvolveErr_def, hΦ.apply_eq_complexExp_of_isKoopmanGenEigenfunction hcont hgen ht x₀,
    sub_self, norm_zero, zero_div]

/-- A posteriori maximal normalized deviation from linear evolution on $[0, T]$:
$Q = \sup_{t \in [0, T]} e_{\varphi, x_0}(t)$ (Section 3.1, Eq. (3.2)). -/
def aPosterioriError (φ : X → ℂ) (lam : ℂ) (Φ : ℝ → X → X) (x₀ : X) (T : ℝ) : ℝ :=
  sSup (linearEvolveErr φ lam Φ x₀ T '' Set.Icc 0 T)
lemma aPosterioriError_def (φ : X → ℂ) (lam : ℂ) (Φ : ℝ → X → X) (x₀ : X) (T : ℝ) :
    aPosterioriError φ lam Φ x₀ T = sSup (linearEvolveErr φ lam Φ x₀ T '' Set.Icc 0 T) := rfl
/-- Nonnegativity of `aPosterioriError`. -/
theorem aPosterioriError_nonneg (φ : X → ℂ) (lam : ℂ) (Φ : ℝ → X → X) (x₀ : X) (T : ℝ) :
    0 ≤ aPosterioriError φ lam Φ x₀ T := by
  rw [aPosterioriError_def]; refine Real.sSup_nonneg ?_; rintro y ⟨t, _, rfl⟩
  exact linearEvolveErr_nonneg φ lam Φ x₀ T t

private lemma continuousOn_linearEvolveErr {φ : X → ℂ} (lam : ℂ) {Φ : ℝ → X → X}
    {x₀ : X} {T : ℝ} (hcont : ContinuousOn (fun t : ℝ ↦ φ (Φ t x₀)) (Set.Icc 0 T)) :
    ContinuousOn (linearEvolveErr φ lam Φ x₀ T) (Set.Icc 0 T) := by
  have hexp : ContinuousOn (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) * φ x₀) (Set.Icc 0 T) :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      continuous_const).continuousOn
  exact ((hcont.sub hexp).norm).div_const _

/-- Boundedness above of the pointwise error image on $[0, T]$ when $t \mapsto \varphi(\Phi_t(x_0))$
is continuous on $[0, T]$. -/
theorem bddAbove_linearEvolveErr_image {φ : X → ℂ} (lam : ℂ) {Φ : ℝ → X → X}
    {x₀ : X} {T : ℝ} (hcont : ContinuousOn (fun t : ℝ ↦ φ (Φ t x₀)) (Set.Icc 0 T)) :
    BddAbove (linearEvolveErr φ lam Φ x₀ T '' Set.Icc 0 T) :=
  (isCompact_Icc.image_of_continuousOn (continuousOn_linearEvolveErr lam hcont)).bddAbove

/-- Compact attainment of the maximum `aPosterioriError` on $[0, T]$ when $0 \le T$ and
$t \mapsto \varphi(\Phi_t(x_0))$ is continuous on $[0, T]$ (Section 3.1, Eq. (3.2)). -/
theorem exists_isMaxOn_aPosterioriError {φ : X → ℂ} (lam : ℂ) {Φ : ℝ → X → X}
    {x₀ : X} {T : ℝ} (hT : 0 ≤ T)
    (hcont : ContinuousOn (fun t : ℝ ↦ φ (Φ t x₀)) (Set.Icc 0 T)) :
    ∃ t₀ ∈ Set.Icc 0 T, IsMaxOn (linearEvolveErr φ lam Φ x₀ T) (Set.Icc 0 T) t₀ ∧
      aPosterioriError φ lam Φ x₀ T = linearEvolveErr φ lam Φ x₀ T t₀ := by
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT)
    (continuousOn_linearEvolveErr lam hcont)
  refine ⟨t₀, ht₀_mem, ht₀_max, ?_⟩; rw [aPosterioriError_def]
  have hle : ∀ y ∈ linearEvolveErr φ lam Φ x₀ T '' Set.Icc 0 T,
      y ≤ linearEvolveErr φ lam Φ x₀ T t₀ := by rintro y ⟨t, ht, rfl⟩; exact ht₀_max ht
  exact le_antisymm (csSup_le ⟨_, t₀, ht₀_mem, rfl⟩ hle) (le_csSup ⟨_, hle⟩ ⟨t₀, ht₀_mem, rfl⟩)

/-- Scale invariance of `aPosterioriError` under nonzero complex rescaling of the observable. -/
theorem aPosterioriError_smul {c : ℂ} (hc : c ≠ 0) (φ : X → ℂ) (lam : ℂ) (Φ : ℝ → X → X)
    (x₀ : X) (T : ℝ) :
    aPosterioriError (c • φ) lam Φ x₀ T = aPosterioriError φ lam Φ x₀ T := by
  rw [aPosterioriError_def, aPosterioriError_def,
    Set.image_congr fun t _ ↦ linearEvolveErr_smul hc φ lam Φ x₀ T t]

/-- Along a semiflow $\Phi$, every continuous-orbit Koopman generator eigenfunction has zero
`aPosterioriError` on $[0, T]$ for $0 \le T$. -/
theorem aPosterioriError_eq_zero_of_isKoopmanGenEigenfunction {φ : X → ℂ} {lam : ℂ}
    {Φ : ℝ → X → X} (hΦ : IsSemiflow Φ) (hcont : HasContinuousKoopmanOrbit Φ φ)
    (hgen : IsKoopmanGenEigenfunction Φ φ lam) {x₀ : X} {T : ℝ} (hT : 0 ≤ T) :
    aPosterioriError φ lam Φ x₀ T = 0 := by
  have himg : linearEvolveErr φ lam Φ x₀ T '' Set.Icc 0 T = (fun _ ↦ (0 : ℝ)) '' Set.Icc 0 T :=
    Set.image_congr fun t ht ↦
      linearEvolveErr_eq_zero_of_isKoopmanGenEigenfunction hΦ hcont hgen ht.1
  rw [aPosterioriError_def, himg, Set.Nonempty.image_const ⟨0, Set.left_mem_Icc.mpr hT⟩,
    csSup_singleton]

end ContinuousAPosteriori

/-! ### 2. Discrete trajectory error, sorting, and Pareto reconstruction -/

section DiscreteAndPareto
variable {X : Type*}

/-- Discrete-time $L^2$ norm of observable `g` on a sample tuple `x : Fin M → X`:
$\sqrt{\frac{1}{M} \sum_{m=0}^{M-1} \|g(x_m)\|^2}$ (Sections 3.1 and 3.3, Eq. (3.23)). -/
def discreteL2TimeNorm {M : ℕ} (g : X → ℂ) (x : Fin M → X) : ℝ :=
  Real.sqrt ((1 / (M : ℝ)) * ∑ m : Fin M, ‖g (x m)‖ ^ 2)
lemma discreteL2TimeNorm_def {M : ℕ} (g : X → ℂ) (x : Fin M → X) :
    discreteL2TimeNorm g x = Real.sqrt ((1 / (M : ℝ)) * ∑ m : Fin M, ‖g (x m)‖ ^ 2) := rfl
/-- Nonnegativity of `discreteL2TimeNorm`. -/
theorem discreteL2TimeNorm_nonneg {M : ℕ} (g : X → ℂ) (x : Fin M → X) :
    0 ≤ discreteL2TimeNorm g x := Real.sqrt_nonneg _

/-- Positive homogeneity of `discreteL2TimeNorm` under complex scalar multiplication. -/
theorem discreteL2TimeNorm_smul {M : ℕ} (c : ℂ) (g : X → ℂ) (x : Fin M → X) :
    discreteL2TimeNorm (c • g) x = ‖c‖ * discreteL2TimeNorm g x := by
  rw [discreteL2TimeNorm_def, discreteL2TimeNorm_def]
  have hsum : (∑ m : Fin M, ‖(c • g) (x m)‖ ^ 2) = ‖c‖ ^ 2 * ∑ m : Fin M, ‖g (x m)‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [hsum, show (1 / (M : ℝ)) * (‖c‖ ^ 2 * ∑ m : Fin M, ‖g (x m)‖ ^ 2) =
      ‖c‖ ^ 2 * ((1 / (M : ℝ)) * ∑ m : Fin M, ‖g (x m)‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

/-- Strict positivity of `discreteL2TimeNorm` when `0 < M` and `g` is nonzero at some sample. -/
theorem discreteL2TimeNorm_pos {M : ℕ} {g : X → ℂ} {x : Fin M → X}
    (hM : 0 < M) (hne : ∃ m : Fin M, g (x m) ≠ 0) : 0 < discreteL2TimeNorm g x := by
  obtain ⟨m, hm⟩ := hne
  have hsum_pos : 0 < ∑ k : Fin M, ‖g (x k)‖ ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨m, Finset.mem_univ _, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hm)⟩
  rw [discreteL2TimeNorm_def, Real.sqrt_pos]
  exact mul_pos (div_pos one_pos (Nat.cast_pos.mpr hM)) hsum_pos

/-- Discrete-time pointwise normalized deviation from linear evolution at step `m` along a
trajectory `x : Fin (M + 1) → X`: $\|\varphi(x_m) - \lambda^m \varphi(x_0)\| /
\|\varphi(x)\|_2$. -/
def discreteLinearEvolveErr {M : ℕ} (φ : X → ℂ) (lam : ℂ) (x : Fin (M + 1) → X)
    (m : Fin (M + 1)) : ℝ :=
  ‖φ (x m) - lam ^ (m : ℕ) * φ (x 0)‖ / discreteL2TimeNorm φ x
lemma discreteLinearEvolveErr_def {M : ℕ} (φ : X → ℂ) (lam : ℂ) (x : Fin (M + 1) → X)
    (m : Fin (M + 1)) :
    discreteLinearEvolveErr φ lam x m =
      ‖φ (x m) - lam ^ (m : ℕ) * φ (x 0)‖ / discreteL2TimeNorm φ x := rfl
/-- Nonnegativity of `discreteLinearEvolveErr`. -/
theorem discreteLinearEvolveErr_nonneg {M : ℕ} (φ : X → ℂ) (lam : ℂ) (x : Fin (M + 1) → X)
    (m : Fin (M + 1)) : 0 ≤ discreteLinearEvolveErr φ lam x m :=
  div_nonneg (norm_nonneg _) (discreteL2TimeNorm_nonneg _ _)

/-- Scale invariance of `discreteLinearEvolveErr` under nonzero complex rescaling. -/
theorem discreteLinearEvolveErr_smul {M : ℕ} {c : ℂ} (hc : c ≠ 0) (φ : X → ℂ) (lam : ℂ)
    (x : Fin (M + 1) → X) (m : Fin (M + 1)) :
    discreteLinearEvolveErr (c • φ) lam x m = discreteLinearEvolveErr φ lam x m := by
  rw [discreteLinearEvolveErr_def, discreteLinearEvolveErr_def, discreteL2TimeNorm_smul]
  have hnum : ‖(c • φ) (x m) - lam ^ (m : ℕ) * (c • φ) (x 0)‖ =
      ‖c‖ * ‖φ (x m) - lam ^ (m : ℕ) * φ (x 0)‖ := by
    rw [← norm_mul]; congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum, mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

/-- Discrete-time a posteriori maximal normalized error over `x : Fin (M + 1) → X`
(Section 3.1, Eq. (3.2)). -/
def discreteAPosterioriError {M : ℕ} (φ : X → ℂ) (lam : ℂ) (x : Fin (M + 1) → X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (discreteLinearEvolveErr φ lam x)
lemma discreteAPosterioriError_def {M : ℕ} (φ : X → ℂ) (lam : ℂ) (x : Fin (M + 1) → X) :
    discreteAPosterioriError φ lam x =
      Finset.univ.sup' Finset.univ_nonempty (discreteLinearEvolveErr φ lam x) := rfl
/-- Every step-wise error `discreteLinearEvolveErr` is bounded by `discreteAPosterioriError`. -/
theorem discreteLinearEvolveErr_le_discreteAPosterioriError {M : ℕ} (φ : X → ℂ) (lam : ℂ)
    (x : Fin (M + 1) → X) (m : Fin (M + 1)) :
    discreteLinearEvolveErr φ lam x m ≤ discreteAPosterioriError φ lam x :=
  Finset.le_sup' (discreteLinearEvolveErr φ lam x) (Finset.mem_univ m)
/-- Nonnegativity of `discreteAPosterioriError`. -/
theorem discreteAPosterioriError_nonneg {M : ℕ} (φ : X → ℂ) (lam : ℂ) (x : Fin (M + 1) → X) :
    0 ≤ discreteAPosterioriError φ lam x :=
  (discreteLinearEvolveErr_nonneg φ lam x 0).trans
    (discreteLinearEvolveErr_le_discreteAPosterioriError φ lam x 0)
/-- Upper bound criterion for `discreteAPosterioriError`. -/
theorem discreteAPosterioriError_le {M : ℕ} {φ : X → ℂ} {lam : ℂ} {x : Fin (M + 1) → X} {ε : ℝ}
    (h : ∀ m : Fin (M + 1), discreteLinearEvolveErr φ lam x m ≤ ε) :
    discreteAPosterioriError φ lam x ≤ ε := Finset.sup'_le _ _ fun m _ ↦ h m
/-- Scale invariance of `discreteAPosterioriError` under nonzero complex rescaling. -/
theorem discreteAPosterioriError_smul {M : ℕ} {c : ℂ} (hc : c ≠ 0) (φ : X → ℂ) (lam : ℂ)
    (x : Fin (M + 1) → X) :
    discreteAPosterioriError (c • φ) lam x = discreteAPosterioriError φ lam x := by
  rw [discreteAPosterioriError_def, discreteAPosterioriError_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun m _ ↦
    discreteLinearEvolveErr_smul hc φ lam x m

private lemma trajectory_eq_iterate {M : ℕ} {T : X → X} {x : Fin (M + 1) → X}
    (hx : ∀ m : Fin M, x m.succ = T (x m.castSucc)) :
    ∀ (k : ℕ) (hk : k < M + 1), x ⟨k, hk⟩ = T^[k] (x 0) := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    have hk' : k < M := Nat.lt_of_succ_lt_succ hk
    have hstep := hx ⟨k, hk'⟩
    rw [show (⟨k, hk'⟩ : Fin M).succ = ⟨k + 1, hk⟩ from rfl,
      show (⟨k, hk'⟩ : Fin M).castSucc = ⟨k, Nat.lt_succ_of_lt hk'⟩ from rfl] at hstep
    rw [hstep, ih (Nat.lt_succ_of_lt hk'), Function.iterate_succ_apply']

/-- Any discrete-time Koopman eigenfunction of `T` has zero `discreteAPosterioriError` along
exact `T`-trajectories. -/
theorem discreteAPosterioriError_eq_zero_of_isDiscreteKoopmanEigenfunction {M : ℕ}
    {T : X → X} {φ : X → ℂ} {lam : ℂ} {x : Fin (M + 1) → X}
    (hφ : IsDiscreteKoopmanEigenfunction T φ lam)
    (hx : ∀ m : Fin M, x m.succ = T (x m.castSucc)) :
    discreteAPosterioriError φ lam x = 0 := by
  refine le_antisymm (discreteAPosterioriError_le fun m ↦ ?_)
    (discreteAPosterioriError_nonneg _ _ _)
  rw [discreteLinearEvolveErr_def, show x m = x ⟨m.1, m.isLt⟩ from rfl,
    trajectory_eq_iterate hx m.1 m.isLt, hφ.iterate_eq m.1 (x 0), sub_self, norm_zero,
    zero_div]

/-- Sorting permutation $\{i_1, \dots, i_L\}$ ordering modes by nondecreasing error `Q`
(Section 3.1). -/
def sortErrorIndices {L : ℕ} (Q : Fin L → ℝ) : Equiv.Perm (Fin L) := Tuple.sort Q
lemma sortErrorIndices_def {L : ℕ} (Q : Fin L → ℝ) : sortErrorIndices Q = Tuple.sort Q := rfl
/-- The sorted error tuple $k \mapsto Q_{i_k}$ is monotone (Section 3.1). -/
theorem monotone_comp_sortErrorIndices {L : ℕ} (Q : Fin L → ℝ) :
    Monotone (Q ∘ sortErrorIndices Q) := Tuple.monotone_sort Q

/-- Top $\hat{L}$ selected observables $(\varphi_{i_1}, \dots, \varphi_{i_{\hat{L}}})$ ordered by
`sortErrorIndices Q` (Section 3.1, Eq. (3.3)). -/
def selectedObservables {L_hat L : ℕ} (hL : L_hat ≤ L) (φ : Fin L → X → ℂ) (Q : Fin L → ℝ) :
    Fin L_hat → X → ℂ := fun k ↦ φ (sortErrorIndices Q (Fin.castLE hL k))
lemma selectedObservables_def {L_hat L : ℕ} (hL : L_hat ≤ L) (φ : Fin L → X → ℂ) (Q : Fin L → ℝ) :
    selectedObservables hL φ Q = fun k ↦ φ (sortErrorIndices Q (Fin.castLE hL k)) := rfl
@[simp, grind =] lemma selectedObservables_apply {L_hat L : ℕ} (hL : L_hat ≤ L)
    (φ : Fin L → X → ℂ) (Q : Fin L → ℝ) (k : Fin L_hat) (x : X) :
    selectedObservables hL φ Q k x = φ (sortErrorIndices Q (Fin.castLE hL k)) x := rfl

/-- Feature matrix $\mathbf{\Psi}_{\hat{L}} \in \mathbb{C}^{M \times \hat{L}}$ built from the
top $\hat{L}$ selected observables at samples `x : Fin M → X` (Section 3.1, Eq. (3.5)). -/
def selectedFeatureMatrix {M L_hat L : ℕ} (hL : L_hat ≤ L) (φ : Fin L → X → ℂ)
    (Q : Fin L → ℝ) (x : Fin M → X) : Matrix (Fin M) (Fin L_hat) ℂ :=
  snapshotFeatureMatrix (selectedObservables hL φ Q) x
lemma selectedFeatureMatrix_def {M L_hat L : ℕ} (hL : L_hat ≤ L) (φ : Fin L → X → ℂ)
    (Q : Fin L → ℝ) (x : Fin M → X) :
    selectedFeatureMatrix hL φ Q x = snapshotFeatureMatrix (selectedObservables hL φ Q) x := rfl
@[simp, grind =] lemma selectedFeatureMatrix_apply {M L_hat L : ℕ} (hL : L_hat ≤ L)
    (φ : Fin L → X → ℂ) (Q : Fin L → ℝ) (x : Fin M → X) (m : Fin M) (k : Fin L_hat) :
    selectedFeatureMatrix hL φ Q x m k = φ (sortErrorIndices Q (Fin.castLE hL k)) (x m) := rfl

/-- Normalized Frobenius reconstruction error $R(\mathbf{\Phi}, \mathbf{X}) =
\|(\mathbf{I} - \mathbf{\Phi}\mathbf{\Phi}^+) \mathbf{X}\|_F / \|\mathbf{X}\|_F$
(Section 3.1, Eq. (3.4)). -/
def reconstructionError {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype k] (Φ : Matrix m n 𝕜) (Xmat : Matrix m k 𝕜) : ℝ :=
  ‖(1 - Φ * Φ.pinv) * Xmat‖ / ‖Xmat‖
lemma reconstructionError_def {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype k] (Φ : Matrix m n 𝕜) (Xmat : Matrix m k 𝕜) :
    reconstructionError Φ Xmat = ‖(1 - Φ * Φ.pinv) * Xmat‖ / ‖Xmat‖ := rfl
/-- Nonnegativity of `reconstructionError`. -/
theorem reconstructionError_nonneg {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype k] (Φ : Matrix m n 𝕜) (Xmat : Matrix m k 𝕜) :
    0 ≤ reconstructionError Φ Xmat := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For nonzero target matrix `Xmat ≠ 0`, `reconstructionError Φ Xmat ≤ 1` since orthogonal
projection onto the complement of $\mathrm{col}(\mathbf{\Phi})$ is a contraction. -/
theorem reconstructionError_le_one {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype k] (Φ : Matrix m n 𝕜) {Xmat : Matrix m k 𝕜} (hX : Xmat ≠ 0) :
    reconstructionError Φ Xmat ≤ 1 := by
  rw [reconstructionError_def, div_le_one (norm_pos_iff.mpr hX)]
  have hrange : LinearMap.range (0 : Matrix m n 𝕜).mulVecLin ≤ LinearMap.range Φ.mulVecLin := by
    simp
  have hle := frobenius_norm_orthProj_sub_le_of_range_le hrange Xmat
  simpa only [Matrix.zero_mul, sub_zero, Matrix.one_mul] using hle

/-- For nonzero target matrix `Xmat ≠ 0`, `reconstructionError Φ Xmat = 0` iff
$(I - \mathbf{\Phi}\mathbf{\Phi}^+) \mathbf{X} = 0$. -/
theorem reconstructionError_eq_zero_iff {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype k] (Φ : Matrix m n 𝕜) {Xmat : Matrix m k 𝕜} (hX : Xmat ≠ 0) :
    reconstructionError Φ Xmat = 0 ↔ (1 - Φ * Φ.pinv) * Xmat = 0 := by
  rw [reconstructionError_def, div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr hX), norm_eq_zero]

/-- Column-space inclusion of `selectedFeatureMatrix` as the truncation size $\hat{L}$ grows. -/
theorem range_selectedFeatureMatrix_mono {M L₁ L₂ L : ℕ} (h₁ : L₁ ≤ L) (h₂ : L₂ ≤ L)
    (h₁₂ : L₁ ≤ L₂) (φ : Fin L → X → ℂ) (Q : Fin L → ℝ) (x : Fin M → X) :
    LinearMap.range (selectedFeatureMatrix h₁ φ Q x).mulVecLin ≤
      LinearMap.range (selectedFeatureMatrix h₂ φ Q x).mulVecLin := by
  rintro y ⟨v, rfl⟩
  let w : Fin L₂ → ℂ := fun j ↦ if hj : (j : ℕ) < L₁ then v ⟨j, hj⟩ else 0
  refine ⟨w, ?_⟩
  ext m
  change ((selectedFeatureMatrix h₂ φ Q x).mulVec w) m =
    ((selectedFeatureMatrix h₁ φ Q x).mulVec v) m
  simp only [Matrix.mulVec, dotProduct]
  have hw : ∀ j : Fin L₂, j ∉ Finset.univ.image (Fin.castLE h₁₂) →
      selectedFeatureMatrix h₂ φ Q x m j * w j = 0 := by
    intro j hj
    have hnot : ¬ (j : ℕ) < L₁ := fun hlt ↦
      hj (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [w, hnot]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ hw j hj),
    Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective h₁₂ hab)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [w, k.isLt]

/-- **First half of the Pareto trade-off (Section 3.1)**: for nonzero target matrix
`Xmat`, increasing the number of selected eigenmodes $\hat{L}$ decreases the normalized
reconstruction error $R_{\hat{L}}$. -/
theorem reconstructionError_selectedFeatureMatrix_antitone {M L₁ L₂ L : ℕ} {k : Type*}
    [Fintype k] (h₁ : L₁ ≤ L) (h₂ : L₂ ≤ L) (h₁₂ : L₁ ≤ L₂) (φ : Fin L → X → ℂ) (Q : Fin L → ℝ)
    (x : Fin M → X) {Xmat : Matrix (Fin M) k ℂ} (hX : Xmat ≠ 0) :
    reconstructionError (selectedFeatureMatrix h₂ φ Q x) Xmat ≤
      reconstructionError (selectedFeatureMatrix h₁ φ Q x) Xmat := by
  rw [reconstructionError_def, reconstructionError_def,
    div_le_div_iff_of_pos_right (norm_pos_iff.mpr hX)]
  exact frobenius_norm_orthProj_sub_le_of_range_le
    (range_selectedFeatureMatrix_mono h₁ h₂ h₁₂ φ Q x) Xmat

/-- **Second half of the Pareto trade-off (Section 3.1)**: for $1 \le L_1 \le L_2
\le L$, the worst linear-evolution error $Q_{i_{\hat{L}}}$ among the top $\hat{L}$ selected
modes increases monotonically with $\hat{L}$. -/
theorem worstSelectedError_mono {L₁ L₂ L : ℕ} (Q : Fin L → ℝ)
    (h₁ : 1 ≤ L₁) (h₁₂ : L₁ ≤ L₂) (h₂ : L₂ ≤ L) :
    Q (sortErrorIndices Q ⟨L₁ - 1, by omega⟩) ≤
      Q (sortErrorIndices Q ⟨L₂ - 1, by omega⟩) :=
  (monotone_comp_sortErrorIndices Q) (Fin.mk_le_mk.mpr (by omega))

end DiscreteAndPareto

/-! ### 3. A priori mean normalized accuracy (Section 3.3, Eqs. (3.23)–(3.24)) -/

section APrioriLosses
variable {X : Type*}

/-- Discrete-time a priori mean normalized error along `x : Fin (M + 1) → X` (`M + 1` snapshots,
giving `M` one-step transitions and an `(M + 1)`-point `L²` denominator):
$\frac{1}{M} \sum_{j=0}^{M-1} |\varphi(x_{j+1}) - \lambda \varphi(x_j)| / \|\varphi(x)\|_2$
(Section 3.3, Eq. (3.23)). -/
def aprioriMeanErrDiscrete {M : ℕ} (φ : X → ℂ) (lam : ℂ) (x : Fin (M + 1) → X) : ℝ :=
  ((1 / (M : ℝ)) * ∑ j : Fin M, ‖φ (x j.succ) - lam * φ (x j.castSucc)‖) /
    discreteL2TimeNorm φ x
lemma aprioriMeanErrDiscrete_def {M : ℕ} (φ : X → ℂ) (lam : ℂ) (x : Fin (M + 1) → X) :
    aprioriMeanErrDiscrete φ lam x =
      ((1 / (M : ℝ)) * ∑ j : Fin M, ‖φ (x j.succ) - lam * φ (x j.castSucc)‖) /
        discreteL2TimeNorm φ x := rfl
/-- Nonnegativity of `aprioriMeanErrDiscrete`. -/
theorem aprioriMeanErrDiscrete_nonneg {M : ℕ} (φ : X → ℂ) (lam : ℂ) (x : Fin (M + 1) → X) :
    0 ≤ aprioriMeanErrDiscrete φ lam x :=
  div_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (discreteL2TimeNorm_nonneg _ _)

/-- Scale invariance of `aprioriMeanErrDiscrete` under nonzero complex rescaling. -/
theorem aprioriMeanErrDiscrete_smul {M : ℕ} {c : ℂ} (hc : c ≠ 0) (φ : X → ℂ) (lam : ℂ)
    (x : Fin (M + 1) → X) :
    aprioriMeanErrDiscrete (c • φ) lam x = aprioriMeanErrDiscrete φ lam x := by
  rw [aprioriMeanErrDiscrete_def, aprioriMeanErrDiscrete_def, discreteL2TimeNorm_smul]
  have hsum :
      (∑ j : Fin M, ‖(c • φ) (x j.succ) - lam * (c • φ) (x j.castSucc)‖) =
        ‖c‖ * ∑ j : Fin M, ‖φ (x j.succ) - lam * φ (x j.castSucc)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← norm_mul]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum, show (1 / (M : ℝ)) * (‖c‖ * ∑ j : Fin M, ‖φ (x j.succ) - lam * φ (x j.castSucc)‖) =
      ‖c‖ * ((1 / (M : ℝ)) * ∑ j : Fin M, ‖φ (x j.succ) - lam * φ (x j.castSucc)‖) by ring,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

/-- Every discrete-time Koopman eigenfunction of `T` has zero `aprioriMeanErrDiscrete` along
exact `T`-trajectories. -/
theorem aprioriMeanErrDiscrete_eq_zero_of_isDiscreteKoopmanEigenfunction {M : ℕ}
    {T : X → X} {φ : X → ℂ} {lam : ℂ} {x : Fin (M + 1) → X}
    (hφ : IsDiscreteKoopmanEigenfunction T φ lam)
    (hx : ∀ j : Fin M, x j.succ = T (x j.castSucc)) :
    aprioriMeanErrDiscrete φ lam x = 0 := by
  rw [aprioriMeanErrDiscrete_def]
  have hsum : (∑ j : Fin M, ‖φ (x j.succ) - lam * φ (x j.castSucc)‖) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hx j, hφ.apply, sub_self, norm_zero]
  rw [hsum, mul_zero, zero_div]

/-- Guarded characterization of vanishing `aprioriMeanErrDiscrete` for `1 ≤ M` and a
nonvanishing sample observable. -/
theorem aprioriMeanErrDiscrete_eq_zero_iff {M : ℕ} (hM : 1 ≤ M) {φ : X → ℂ} {lam : ℂ}
    {x : Fin (M + 1) → X} (hne : ∃ m : Fin (M + 1), φ (x m) ≠ 0) :
    aprioriMeanErrDiscrete φ lam x = 0 ↔
      ∀ j : Fin M, φ (x j.succ) = lam * φ (x j.castSucc) := by
  have hden : 0 < discreteL2TimeNorm φ x := discreteL2TimeNorm_pos (Nat.succ_pos M) hne
  have hMpos : (0 : ℝ) < (1 / (M : ℝ)) := div_pos one_pos (Nat.cast_pos.mpr hM)
  rw [aprioriMeanErrDiscrete_def, div_eq_zero_iff, or_iff_left hden.ne', mul_eq_zero,
    or_iff_right hMpos.ne', Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, norm_eq_zero, sub_eq_zero]

/-- Continuous-time a priori mean normalized error on
$(\mathbf{x}_j, \dot{\mathbf{x}}_j)_{j=0}^{M-1}$:
$\frac{1}{M} \sum_{j=0}^{M-1} |D\varphi(\mathbf{x}_j)(\dot{\mathbf{x}}_j) - \lambda
\varphi(\mathbf{x}_j)| / \|\varphi(\mathbf{x})\|_2$ (Section 3.3, Eq. (3.24)). -/
def aprioriMeanErrContinuous {M N : ℕ} (φ : EuclideanSpace ℝ (Fin N) → ℂ) (lam : ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((1 / (M : ℝ)) * ∑ j : Fin M, ‖fderiv ℝ φ (x j) (xdot j) - lam * φ (x j)‖) /
    discreteL2TimeNorm φ x
lemma aprioriMeanErrContinuous_def {M N : ℕ} (φ : EuclideanSpace ℝ (Fin N) → ℂ) (lam : ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) :
    aprioriMeanErrContinuous φ lam x xdot =
      ((1 / (M : ℝ)) * ∑ j : Fin M, ‖fderiv ℝ φ (x j) (xdot j) - lam * φ (x j)‖) /
        discreteL2TimeNorm φ x := rfl
/-- Nonnegativity of `aprioriMeanErrContinuous`. -/
theorem aprioriMeanErrContinuous_nonneg {M N : ℕ} (φ : EuclideanSpace ℝ (Fin N) → ℂ) (lam : ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) :
    0 ≤ aprioriMeanErrContinuous φ lam x xdot :=
  div_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (discreteL2TimeNorm_nonneg _ _)

/-- Scale invariance of `aprioriMeanErrContinuous` under nonzero complex rescaling. -/
theorem aprioriMeanErrContinuous_smul {M N : ℕ} {c : ℂ} (hc : c ≠ 0)
    (φ : EuclideanSpace ℝ (Fin N) → ℂ) (lam : ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) :
    aprioriMeanErrContinuous (c • φ) lam x xdot = aprioriMeanErrContinuous φ lam x xdot := by
  rw [aprioriMeanErrContinuous_def, aprioriMeanErrContinuous_def, discreteL2TimeNorm_smul]
  have hsum :
      (∑ j : Fin M, ‖fderiv ℝ (c • φ) (x j) (xdot j) - lam * (c • φ) (x j)‖) =
        ‖c‖ * ∑ j : Fin M, ‖fderiv ℝ φ (x j) (xdot j) - lam * φ (x j)‖ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_const_smul_field, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, ← norm_mul]
    congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, show (1 / (M : ℝ)) *
      (‖c‖ * ∑ j : Fin M, ‖fderiv ℝ φ (x j) (xdot j) - lam * φ (x j)‖) =
      ‖c‖ * ((1 / (M : ℝ)) * ∑ j : Fin M, ‖fderiv ℝ φ (x j) (xdot j) - lam * φ (x j)‖) by ring,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hc)]

/-- Along a semiflow $\Phi$, a differentiable Koopman generator eigenfunction evaluated at sample
points with exact forward velocity `xdot j` has zero `aprioriMeanErrContinuous`. -/
theorem aprioriMeanErrContinuous_eq_zero_of_isKoopmanGenEigenfunction {M N : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} (hΦ : IsSemiflow Φ)
    {φ : EuclideanSpace ℝ (Fin N) → ℂ} {lam : ℂ} (hφ : IsKoopmanGenEigenfunction Φ φ lam)
    {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    (hdφ : ∀ j : Fin M, DifferentiableAt ℝ φ (x j))
    (hxdot : ∀ j : Fin M, HasDerivWithinAt (fun t : ℝ ↦ Φ t (x j)) (xdot j) (Set.Ici (0 : ℝ)) 0) :
    aprioriMeanErrContinuous φ lam x xdot = 0 := by
  rw [aprioriMeanErrContinuous_def]
  have hsum : (∑ j : Fin M, ‖fderiv ℝ φ (x j) (xdot j) - lam * φ (x j)‖) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hf : HasFDerivAt φ (fderiv ℝ φ (x j)) ((fun t : ℝ ↦ Φ t (x j)) 0) := by
      dsimp only; rw [hΦ.map_zero]; exact (hdφ j).hasFDerivAt
    have hchain := hf.comp_hasDerivWithinAt 0 (hxdot j)
    have heig := (isKoopmanGenEigenfunction_iff_forall.mp hφ) (x j)
    rw [(hchain.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (heig.derivWithin (uniqueDiffWithinAt_Ici 0)), sub_self, norm_zero]
  rw [hsum, mul_zero, zero_div]

/-- Guarded characterization of vanishing `aprioriMeanErrContinuous` for `1 ≤ M` and a
nonvanishing sample observable. -/
theorem aprioriMeanErrContinuous_eq_zero_iff {M N : ℕ} (hM : 1 ≤ M)
    {φ : EuclideanSpace ℝ (Fin N) → ℂ} {lam : ℂ} {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    (hne : ∃ j : Fin M, φ (x j) ≠ 0) :
    aprioriMeanErrContinuous φ lam x xdot = 0 ↔
      ∀ j : Fin M, fderiv ℝ φ (x j) (xdot j) = lam * φ (x j) := by
  have hden : 0 < discreteL2TimeNorm φ x := discreteL2TimeNorm_pos hM hne
  have hMpos : (0 : ℝ) < (1 / (M : ℝ)) := div_pos one_pos (Nat.cast_pos.mpr hM)
  rw [aprioriMeanErrContinuous_def, div_eq_zero_iff, or_iff_left hden.ne', mul_eq_zero,
    or_iff_right hMpos.ne', Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, norm_eq_zero, sub_eq_zero]

end APrioriLosses

/-! ### 4. Cylinder symmetry cancellation and intended-domain witnesses -/

section SymmetryAndWitnesses

/-- Cross-stream symmetry cancellation (Section 4.2.1): the symmetric interval integral
$\int_{-a}^a f(y)\,dy$ of any odd function `∀ y, f (-y) = -f y` vanishes. -/
theorem intervalIntegral_eq_zero_of_odd {f : ℝ → ℝ} (hodd : ∀ y : ℝ, f (-y) = -f y) (a : ℝ) :
    ∫ y in (-a)..a, f y = 0 := by
  have h : (∫ y in (-a)..a, f y) = -(∫ y in (-a)..a, f y) := by
    calc ∫ y in (-a)..a, f y
        = ∫ y in (-a)..(-(-a)), f y := by rw [neg_neg]
      _ = ∫ y in (-a)..a, f (-y) := (intervalIntegral.integral_comp_neg f).symm
      _ = ∫ y in (-a)..a, (-f y) := intervalIntegral.integral_congr fun y _ ↦ hodd y
      _ = -(∫ y in (-a)..a, f y) := intervalIntegral.integral_neg
  linarith

/-- Concrete trigonometric cylinder-wake symmetry witness (Section 4.2.1): on $[-\pi/2, \pi/2]$,
the antisymmetric wake component `Real.sin` (and mixed product `Real.cos * Real.sin`) is interval
integrable with zero cross-stream integral, while the symmetric component `Real.cos` (and
`Real.cos ^ 2`) is interval integrable with strictly positive integral. -/
theorem cylinder_wake_symmetry_cancellation_witness :
    let a : ℝ := Real.pi / 2
    IntervalIntegrable Real.sin MeasureTheory.volume (-a) a ∧
    IntervalIntegrable Real.cos MeasureTheory.volume (-a) a ∧
    (∫ y in (-a)..a, Real.sin y = 0) ∧
    (∫ y in (-a)..a, Real.cos y * Real.sin y = 0) ∧
    (0 < ∫ y in (-a)..a, Real.cos y) ∧
    (0 < ∫ y in (-a)..a, Real.cos y ^ 2) := by
  intro a
  have ha_pos : 0 < a := by positivity [Real.pi_pos]
  have hneg_lt : -a < a := by linarith
  refine ⟨Real.continuous_sin.intervalIntegrable (-a) a,
    Real.continuous_cos.intervalIntegrable (-a) a,
    intervalIntegral_eq_zero_of_odd Real.sin_neg a,
    intervalIntegral_eq_zero_of_odd (fun y ↦ by rw [Real.cos_neg, Real.sin_neg, mul_neg]) a,
    intervalIntegral.integral_pos hneg_lt Real.continuous_cos.continuousOn
      (fun y hy ↦ Real.cos_nonneg_of_mem_Icc (Set.Ioc_subset_Icc_self hy))
      ⟨0, ⟨by linarith, by linarith⟩, by simp⟩,
    intervalIntegral.integral_pos hneg_lt (Real.continuous_cos.pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨by linarith, by linarith⟩, by simp⟩⟩

/-- Separation witness between a priori mean normalized error and a posteriori maximal trajectory
error (Sections 3.3 and 4.2.3): along the discrete trajectory
`![1, 2, 3]` in `EuclideanSpace ℝ (Fin 1)` with `φ(v) = v 0` and `λ = 1`, the one-step mean
error `aprioriMeanErrDiscrete` is positive and strictly smaller than the maximal multi-step error
`discreteAPosterioriError`. -/
theorem apriori_lt_discreteAPosteriori_witness :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![2], WithLp.toLp 2 ![3]]
    let φ : EuclideanSpace ℝ (Fin 1) → ℂ := fun v ↦ (v 0 : ℂ)
    (1 ≤ (2 : ℕ)) ∧
    0 < discreteL2TimeNorm φ x ∧
    0 < aprioriMeanErrDiscrete φ 1 x ∧
    aprioriMeanErrDiscrete φ 1 x < discreteAPosterioriError φ 1 x := by
  intro x φ
  have hden : 0 < discreteL2TimeNorm φ x :=
    discreteL2TimeNorm_pos (by norm_num) ⟨0, by simp [x, φ]⟩
  have hapriori_num :
      (1 / ((2 : ℕ) : ℝ)) * ∑ j : Fin 2, ‖φ (x j.succ) - 1 * φ (x j.castSucc)‖ = 1 := by
    simp only [Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.castSucc_zero,
      Fin.castSucc_one, x, φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      PiLp.toLp_apply, one_mul]
    norm_num [← Complex.ofReal_sub]
  have hapriori_eq : aprioriMeanErrDiscrete φ 1 x = 1 / discreteL2TimeNorm φ x := by
    rw [aprioriMeanErrDiscrete_def, hapriori_num]
  have hstep2 : 2 / discreteL2TimeNorm φ x ≤ discreteAPosterioriError φ 1 x := by
    refine le_trans ?_ (discreteLinearEvolveErr_le_discreteAPosterioriError φ 1 x 2)
    rw [discreteLinearEvolveErr_def]
    simp only [Fin.val_two, pow_two, mul_one, x, φ, Matrix.cons_val_two, Matrix.cons_val_zero]
    norm_num [← Complex.ofReal_sub]
  exact ⟨by norm_num, hden, by rw [hapriori_eq]; exact div_pos one_pos hden,
    (by rw [hapriori_eq]; exact lt_of_lt_of_le ((div_lt_div_iff_of_pos_right hden).mpr
      (by norm_num)) hstep2)⟩

private lemma fixedPoint_coord1_aPosterioriError_pos :
    let Φ := fixedPointFlow (-1 / 20) (-1)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, 2 / 5]
    let ψ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (x 1 : ℂ)
    0 < l2TimeNorm ψ Φ x₀ 30 ∧ ∀ c : ℂ, 0 < aPosterioriError ψ c Φ x₀ 30 := by
  intro Φ x₀ ψ
  have hne : (-1 : ℝ) ≠ 2 * (-1 / 20 : ℝ) := by norm_num
  have hcont_orb : ContinuousOn (fun t : ℝ ↦ ψ (Φ t x₀)) (Set.Ici (0 : ℝ)) := by
    have hmul : Continuous fun t : ℝ ↦
        Real.exp ((-1 : ℝ) * t) * (x₀ 1 - (-1 / (-1 - 2 * (-1 / 20))) * x₀ 0 ^ 2) +
          (-1 / (-1 - 2 * (-1 / 20))) * Real.exp (2 * (-1 / 20) * t) * x₀ 0 ^ 2 := by fun_prop
    exact (Complex.continuous_ofReal.comp hmul).continuousOn
  have hl2_pos : 0 < l2TimeNorm ψ Φ x₀ 30 := by
    refine l2TimeNorm_pos (by norm_num) ?_ ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    · rw [Set.uIcc_of_le (by norm_num)]; exact hcont_orb.mono Set.Icc_subset_Ici_self
    · dsimp only [Φ]; rw [(isSemiflow_fixedPointFlow hne).map_zero]; simp [ψ, x₀]
  refine ⟨hl2_pos, fun c ↦ ?_⟩
  by_contra hle
  have hzero : aPosterioriError ψ c Φ x₀ 30 = 0 :=
    le_antisymm (not_lt.mp hle) (aPosterioriError_nonneg ψ c Φ x₀ 30)
  have hbdd : BddAbove (linearEvolveErr ψ c Φ x₀ 30 '' Set.Icc 0 30) :=
    bddAbove_linearEvolveErr_image c (hcont_orb.mono Set.Icc_subset_Ici_self)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 30, ψ (Φ t x₀) = Complex.exp (c * (t : ℂ)) * ψ x₀ := by
    intro t ht
    have herr_le : linearEvolveErr ψ c Φ x₀ 30 t ≤ 0 := by
      rw [← hzero, aPosterioriError_def]; exact le_csSup hbdd ⟨t, ht, rfl⟩
    have herr0 : linearEvolveErr ψ c Φ x₀ 30 t = 0 :=
      le_antisymm herr_le (linearEvolveErr_nonneg ψ c Φ x₀ 30 t)
    rw [linearEvolveErr_def, div_eq_zero_iff, or_iff_left hl2_pos.ne', norm_eq_zero,
      sub_eq_zero] at herr0
    exact herr0
  have h10 := hpt 10 ⟨by norm_num, by norm_num⟩
  have h20 := hpt 20 ⟨by norm_num, by norm_num⟩
  have hexp20 : Complex.exp (c * ((20 : ℝ) : ℂ)) = (Complex.exp (c * ((10 : ℝ) : ℂ))) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hrelC : ψ x₀ * ψ (Φ 20 x₀) = (ψ (Φ 10 x₀)) ^ 2 := by rw [h10, h20, hexp20]; ring
  have hx₀1 : x₀ 1 = (2 / 5 : ℝ) := rfl
  have hx₀0 : x₀ 0 = (2 / 5 : ℝ) := rfl
  have hrelR : (2 / 5 : ℝ) * Φ 20 x₀ 1 = (Φ 10 x₀ 1) ^ 2 := by
    apply Complex.ofReal_injective; push_cast; simpa [ψ, hx₀1] using hrelC
  simp only [Φ, fixedPointFlow_apply_one, hx₀0, hx₀1] at hrelR
  have hexp_sq : (Real.exp (-10) - Real.exp (-1)) ^ 2 = 0 := by
    have h20a : Real.exp (-1 * 20) = Real.exp (-10) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h20b : Real.exp (2 * (-1 / 20) * 20) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have h10a : Real.exp (-1 * 10) = Real.exp (-10) := by congr 1; norm_num
    have h10b : Real.exp (2 * (-1 / 20) * 10) = Real.exp (-1) := by congr 1; norm_num
    rw [h20a, h20b, h10a, h10b] at hrelR; linarith
  exact (Real.exp_strictMono (by norm_num : (-10 : ℝ) < -1)).ne
    (sub_eq_zero.mp (sq_eq_zero_iff.mp hexp_sq))

private lemma fixedPoint_pareto_matrix_bounds
    {Φ₁ : Matrix (Fin 3) (Fin 1) ℂ} {Φ₂ : Matrix (Fin 3) (Fin 2) ℂ}
    {Φ₃ : Matrix (Fin 3) (Fin 3) ℂ} {Xmat : Matrix (Fin 3) (Fin 2) ℂ}
    (hrange : LinearMap.range Φ₁.mulVecLin ≤ LinearMap.range Φ₂.mulVecLin)
    (hX_eq : Xmat = Matrix.of ![![(2 / 5 : ℂ), (2 / 5 : ℂ)], ![(1 / 2 : ℂ), 0],
      ![(-1 / 2 : ℂ), 0]])
    (hΦ₁_0 : Φ₁ 1 0 = (-5 / 18 : ℂ) ∧ Φ₁ 2 0 = (-5 / 18 : ℂ))
    (hΦ₂_0 : Φ₂ 0 0 = (2 / 9 : ℂ) ∧ Φ₂ 1 0 = (-5 / 18 : ℂ) ∧ Φ₂ 2 0 = (-5 / 18 : ℂ))
    (hΦ₂_1 : ∀ m : Fin 3, Φ₂ m 1 = Xmat m 0)
    (hΦ₃_1 : ∀ m : Fin 3, Φ₃ m 1 = Xmat m 0)
    (hΦ₃_2 : ∀ m : Fin 3, Φ₃ m 2 = Xmat m 1) :
    Xmat ≠ 0 ∧
    reconstructionError Φ₃ Xmat = 0 ∧
    reconstructionError Φ₃ Xmat < reconstructionError Φ₂ Xmat ∧
    reconstructionError Φ₂ Xmat < reconstructionError Φ₁ Xmat := by
  have hXne : Xmat ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [hX_eq] at h00
    norm_num at h00
  have hXpos : 0 < ‖Xmat‖ := norm_pos_iff.mpr hXne
  have hmul_col1 : ∀ A : Matrix (Fin 3) (Fin 2) ℂ, A *ᵥ ![0, 1] = Matrix.col A 1 := fun A ↦ by
    ext m; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmul_col0 : ∀ A : Matrix (Fin 3) (Fin 2) ℂ, A *ᵥ ![1, 0] = Matrix.col A 0 := fun A ↦ by
    ext m; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hX_col0_mem_Φ₂ : Φ₂ *ᵥ ![0, 1] = Matrix.col Xmat 0 := by
    ext m; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hΦ₂_1 m]
  have hX_col0_mem_Φ₃ : Φ₃ *ᵥ ![0, 1, 0] = Matrix.col Xmat 0 := by
    ext m; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hΦ₃_1 m]
  have hX_col1_mem_Φ₃ : Φ₃ *ᵥ ![0, 0, 1] = Matrix.col Xmat 1 := by
    ext m; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hΦ₃_2 m]
  have hP₃X : (1 - Φ₃ * Φ₃.pinv) * Xmat = 0 := by
    have hrangeX : LinearMap.range Xmat.mulVecLin ≤ LinearMap.range Φ₃.mulVecLin := by
      rintro y ⟨v, rfl⟩
      refine ⟨v 0 • ![0, 1, 0] + v 1 • ![0, 0, 1], ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul, hX_col0_mem_Φ₃,
        hX_col1_mem_Φ₃]
      ext m; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.col_apply, mul_comm]
    rw [Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_eq_self_of_range_le hrangeX, sub_self]
  have hR₃ : reconstructionError Φ₃ Xmat = 0 :=
    (reconstructionError_eq_zero_iff Φ₃ hXne).mpr hP₃X
  have hR₂_pos : 0 < reconstructionError Φ₂ Xmat := by
    refine lt_of_le_of_ne (reconstructionError_nonneg Φ₂ Xmat) (fun h0 ↦ ?_)
    have hP₂X : (1 - Φ₂ * Φ₂.pinv) * Xmat = 0 :=
      (reconstructionError_eq_zero_iff Φ₂ hXne).mp h0.symm
    have hsub : Φ₂ * Φ₂.pinv * Xmat = Xmat :=
      (sub_eq_zero.mp (by simpa only [Matrix.sub_mul, Matrix.one_mul] using hP₂X)).symm
    have hcol1 : (Φ₂ * Φ₂.pinv) *ᵥ Matrix.col Xmat 1 = Matrix.col Xmat 1 := by
      have h1 : (Φ₂ * Φ₂.pinv * Xmat) *ᵥ ![0, 1] = Xmat *ᵥ ![0, 1] := by rw [hsub]
      rwa [← Matrix.mulVec_mulVec, hmul_col1] at h1
    let w : Fin 2 → ℂ := Φ₂.pinv *ᵥ Matrix.col Xmat 1
    have hw : Φ₂ *ᵥ w = Matrix.col Xmat 1 := by
      change Φ₂ *ᵥ (Φ₂.pinv *ᵥ Matrix.col Xmat 1) = Matrix.col Xmat 1
      rw [Matrix.mulVec_mulVec, hcol1]
    have hrow0 := congrFun hw 0; have hrow1 := congrFun hw 1; have hrow2 := congrFun hw 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hΦ₂_0.1, hΦ₂_0.2.1, hΦ₂_0.2.2,
      hΦ₂_1, Matrix.col_apply, hX_eq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      at hrow0 hrow1 hrow2
    have hw0 : w 0 = 0 := by linear_combination -((9 : ℂ) / 5) * (hrow1 + hrow2)
    rw [hw0] at hrow1
    have hw1 : w 1 = 0 := by linear_combination (2 : ℂ) * hrow1
    rw [hw0, hw1] at hrow0; norm_num at hrow0
  have hP₂P₁_ne : (Φ₂ * Φ₂.pinv - Φ₁ * Φ₁.pinv) * Xmat ≠ 0 := by
    intro h0; have hcol0 := congrArg (fun M ↦ M *ᵥ ![1, 0]) h0
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hmul_col0, Matrix.sub_mulVec] at hcol0
    have h1 : (Φ₂ * Φ₂.pinv) *ᵥ Matrix.col Xmat 0 = Matrix.col Xmat 0 := by
      rw [← hX_col0_mem_Φ₂, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
    have hc : Φ₁ *ᵥ (Φ₁.pinv *ᵥ Matrix.col Xmat 0) = Matrix.col Xmat 0 := by
      rw [Matrix.mulVec_mulVec, ← sub_eq_zero.mp hcol0, h1]
    have hrow1 := congrFun hc 1; have hrow2 := congrFun hc 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue, hΦ₁_0.1, hΦ₁_0.2,
      Matrix.col_apply, hX_eq, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hrow1 hrow2
    have hcontra : (1 / 2 : ℂ) = (-1 / 2 : ℂ) := hrow1.symm.trans hrow2
    norm_num at hcontra
  have hR₂_lt_R₁ : reconstructionError Φ₂ Xmat < reconstructionError Φ₁ Xmat := by
    rw [reconstructionError_def, reconstructionError_def, div_lt_div_iff_of_pos_right hXpos]
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hpyth := frobenius_norm_sq_orthProj_sub_of_range_le hrange Xmat
    have hdiff_pos : 0 < ‖(Φ₂ * Φ₂.pinv - Φ₁ * Φ₁.pinv) * Xmat‖ ^ 2 :=
      sq_pos_iff.mpr (norm_ne_zero_iff.mpr hP₂P₁_ne)
    linarith
  exact ⟨hXne, hR₃, by rw [hR₃]; exact hR₂_pos, hR₂_lt_R₁⟩

/-- Joint intended-domain witness on `fixedPointFlow (-1 / 20) (-1)` (Sections 3.1 and 4.1.1):
1. `l2TimeNorm` is strictly positive for both `fpEig₂` and the non-eigenmode `x ↦ x 1`.
2. Exact eigenmodes `fpEig₁` and `fpEig₂` have zero `aPosterioriError`, while `x ↦ x 1` has
   strictly positive `aPosterioriError` for every candidate eigenvalue `c : ℂ`.
3. `sortErrorIndices` orders `[x₁-coord (x 1), fpEig₁, fpEig₂]` as `[1, 2, 0]`, giving nondecreasing
   worst selected error `(0, 0, Q₀)` and strictly decreasing Pareto reconstruction error
   `R₃ = 0 < R₂ < R₁` on `Xmat ≠ 0`. -/
theorem fixedPoint_aPosteriori_pareto_witness :
    let Φ := fixedPointFlow (-1 / 20) (-1)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, 2 / 5]
    let φ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℂ :=
      ![fun x ↦ (x 1 : ℂ), fpEig₁ (-1 / 20) (-1), fpEig₂]
    let lam : Fin 3 → ℂ := ![-1, -1, -1 / 20]
    let Q : Fin 3 → ℝ := fun i ↦ aPosterioriError (φ i) (lam i) Φ x₀ 30
    let xPts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![x₀, WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![-1 / 2, 0]]
    let Xmat : Matrix (Fin 3) (Fin 2) ℂ := stateSnapshotMatrix id xPts
    0 < l2TimeNorm fpEig₂ Φ x₀ 30 ∧
    0 < l2TimeNorm (fun x ↦ (x 1 : ℂ)) Φ x₀ 30 ∧
    Q 1 = 0 ∧
    Q 2 = 0 ∧
    (∀ c : ℂ, 0 < aPosterioriError (fun x ↦ (x 1 : ℂ)) c Φ x₀ 30) ∧
    (sortErrorIndices Q 0 = 1 ∧ sortErrorIndices Q 1 = 2 ∧ sortErrorIndices Q 2 = 0) ∧
    (Q (sortErrorIndices Q 0) = 0 ∧ Q (sortErrorIndices Q 1) = 0 ∧
      0 < Q (sortErrorIndices Q 2)) ∧
    Xmat ≠ 0 ∧
    reconstructionError (selectedFeatureMatrix (by norm_num : 3 ≤ 3) φ Q xPts) Xmat = 0 ∧
    reconstructionError (selectedFeatureMatrix (by norm_num : 3 ≤ 3) φ Q xPts) Xmat <
      reconstructionError (selectedFeatureMatrix (by norm_num : 2 ≤ 3) φ Q xPts) Xmat ∧
    reconstructionError (selectedFeatureMatrix (by norm_num : 2 ≤ 3) φ Q xPts) Xmat <
      reconstructionError (selectedFeatureMatrix (by norm_num : 1 ≤ 3) φ Q xPts) Xmat := by
  intro Φ x₀ φ lam Q xPts Xmat
  have hne : (-1 : ℝ) ≠ 2 * (-1 / 20 : ℝ) := by norm_num
  have hsf := isSemiflow_fixedPointFlow hne
  have hl2_2 : 0 < l2TimeNorm fpEig₂ Φ x₀ 30 := by
    refine l2TimeNorm_pos (by norm_num) ?_ ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    · rw [Set.uIcc_of_le (by norm_num)]
      exact (hasContinuousKoopmanOrbit_fpEig₂ (-1 / 20) (-1) x₀).mono Set.Icc_subset_Ici_self
    · dsimp only [Φ]
      rw [hsf.map_zero, fpEig₂_apply]
      norm_num [x₀]
  obtain ⟨hl2_1, hall_c⟩ := fixedPoint_coord1_aPosterioriError_pos
  have hQ1 : Q 1 = 0 := by
    simpa only [Q, φ, lam, Φ, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons,
      Complex.ofReal_neg, Complex.ofReal_one] using
      aPosterioriError_eq_zero_of_isKoopmanGenEigenfunction hsf
        (hasContinuousKoopmanOrbit_fpEig₁ hne) (isKoopmanGenEigenfunction_fpEig₁ hne)
        (x₀ := x₀) (T := 30) (by norm_num)
  have hQ2 : Q 2 = 0 := by
    simpa only [Q, φ, lam, Φ, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat] using
      aPosterioriError_eq_zero_of_isKoopmanGenEigenfunction hsf
        (hasContinuousKoopmanOrbit_fpEig₂ (-1 / 20) (-1))
        (isKoopmanGenEigenfunction_fpEig₂ hne) (x₀ := x₀) (T := 30) (by norm_num)
  have hQ0_pos : 0 < Q 0 := hall_c (-1)
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hσ_eq : sortErrorIndices Q = σ := by
    rw [sortErrorIndices_def]
    refine (Tuple.eq_sort_iff.mpr ⟨?_, ?_⟩).symm
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [σ, hQ0_pos.le]
    · intro i j hij hQij
      fin_cases i <;> fin_cases j <;> simp_all [σ]
  have hsort0 : sortErrorIndices Q 0 = 1 := by rw [hσ_eq]; rfl
  have hsort1 : sortErrorIndices Q 1 = 2 := by rw [hσ_eq]; rfl
  have hsort2 : sortErrorIndices Q 2 = 0 := by rw [hσ_eq]; rfl
  let Φ₁ := selectedFeatureMatrix (by norm_num : 1 ≤ 3) φ Q xPts
  let Φ₂ := selectedFeatureMatrix (by norm_num : 2 ≤ 3) φ Q xPts
  let Φ₃ := selectedFeatureMatrix (by norm_num : 3 ≤ 3) φ Q xPts
  have hΦ₁_0 : ∀ m : Fin 3, Φ₁ m 0 = fpEig₁ (-1 / 20) (-1) (xPts m) := fun m ↦ by
    dsimp only [Φ₁]; rw [selectedFeatureMatrix_apply]; simp [Fin.castLE, hsort0, φ]
  have hΦ₂_0 : ∀ m : Fin 3, Φ₂ m 0 = fpEig₁ (-1 / 20) (-1) (xPts m) := fun m ↦ by
    dsimp only [Φ₂]; rw [selectedFeatureMatrix_apply]; simp [Fin.castLE, hsort0, φ]
  have hΦ₂_1 : ∀ m : Fin 3, Φ₂ m 1 = Xmat m 0 := fun m ↦ by
    dsimp only [Φ₂]; rw [selectedFeatureMatrix_apply]; simp [Fin.castLE, hsort1, φ, Xmat]
  have hΦ₃_1 : ∀ m : Fin 3, Φ₃ m 1 = Xmat m 0 := fun m ↦ by
    dsimp only [Φ₃]; rw [selectedFeatureMatrix_apply]; simp [Fin.castLE, hsort1, φ, Xmat]
  have hΦ₃_2 : ∀ m : Fin 3, Φ₃ m 2 = Xmat m 1 := fun m ↦ by
    dsimp only [Φ₃]; rw [selectedFeatureMatrix_apply]; simp [Fin.castLE, hsort2, φ, Xmat]
  have hX_eq : Xmat = Matrix.of ![![(2 / 5 : ℂ), (2 / 5 : ℂ)], ![(1 / 2 : ℂ), 0],
      ![(-1 / 2 : ℂ), 0]] := by
    ext m j; fin_cases m <;> fin_cases j <;> simp [Xmat, stateSnapshotMatrix_apply, xPts, x₀]
  have hΦ₁_vals : Φ₁ 1 0 = (-5 / 18 : ℂ) ∧ Φ₁ 2 0 = (-5 / 18 : ℂ) := by
    rw [hΦ₁_0 1, hΦ₁_0 2]
    constructor <;> [simp [fpEig₁_apply, xPts]; simp [fpEig₁_apply, xPts]] <;> norm_num
  have hΦ₂_vals : Φ₂ 0 0 = (2 / 9 : ℂ) ∧ Φ₂ 1 0 = (-5 / 18 : ℂ) ∧ Φ₂ 2 0 = (-5 / 18 : ℂ) := by
    rw [hΦ₂_0 0, hΦ₂_0 1, hΦ₂_0 2]
    refine ⟨?_, ?_, ?_⟩ <;> [simp [fpEig₁_apply, xPts, x₀]; simp [fpEig₁_apply, xPts];
      simp [fpEig₁_apply, xPts]] <;> norm_num
  obtain ⟨hXne, hR₃, hR₃_lt_R₂, hR₂_lt_R₁⟩ := fixedPoint_pareto_matrix_bounds
    (range_selectedFeatureMatrix_mono (by norm_num) (by norm_num) (by norm_num) φ Q xPts)
    hX_eq hΦ₁_vals hΦ₂_vals hΦ₂_1 hΦ₃_1 hΦ₃_2
  refine ⟨hl2_2, hl2_1, hQ1, hQ2, hall_c, ⟨hsort0, hsort1, hsort2⟩, ?_, hXne, hR₃, hR₃_lt_R₂,
    hR₂_lt_R₁⟩
  rw [hsort0, hsort1, hsort2]
  exact ⟨hQ1, hQ2, hQ0_pos⟩

/-- Continuous-time a priori witness on `fixedPointFlow (-1 / 20) (-1)`: at the three sample points
`xPts` with exact ODE velocities `xdot`, `fpEig₂` has strictly positive `discreteL2TimeNorm` and
zero `aprioriMeanErrContinuous`. -/
theorem fixedPoint_apriori_continuous_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, 2 / 5]
    let xPts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![x₀, WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![-1 / 2, 0]]
    let xdot : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun j ↦
      WithLp.toLp 2 ![(-1 / 20 : ℝ) * (xPts j) 0, (-1 : ℝ) * ((xPts j) 1 - (xPts j) 0 ^ 2)]
    0 < discreteL2TimeNorm fpEig₂ xPts ∧
    aprioriMeanErrContinuous fpEig₂ (-1 / 20) xPts xdot = 0 := by
  intro x₀ xPts xdot
  have hne : (-1 : ℝ) ≠ 2 * (-1 / 20 : ℝ) := by norm_num
  have hsf := isSemiflow_fixedPointFlow hne
  have hl2 : 0 < discreteL2TimeNorm fpEig₂ xPts :=
    discreteL2TimeNorm_pos (by norm_num) ⟨0, by simp [xPts, x₀]⟩
  have hdφ : ∀ j : Fin 3, DifferentiableAt ℝ fpEig₂ (xPts j) := fun j ↦
    (Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (0 : Fin 2)).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)).differentiableAt
  have hvec : ∀ v : EuclideanSpace ℝ (Fin 2),
      v 0 • WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) +
        v 1 • WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ) = v := by
    intro v; ext k; revert k; rw [Fin.forall_fin_two]; simp
  have hxdot : ∀ j : Fin 3,
      HasDerivWithinAt (fun t : ℝ ↦ fixedPointFlow (-1 / 20) (-1) t (xPts j)) (xdot j)
        (Set.Ici (0 : ℝ)) 0 := by
    intro j
    have hcoord := hasDerivAt_fixedPointFlow hne (xPts j) 0
    rw [hsf.map_zero] at hcoord
    have h0 := (hcoord.1.smul_const (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))).add
      (hcoord.2.smul_const (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)))
    refine ((h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
      (hvec (fixedPointFlow (-1 / 20) (-1) t (xPts j))).symm)).congr_deriv ?_).hasDerivWithinAt
    simpa only [xdot, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using
      hvec (xdot j)
  have hap := aprioriMeanErrContinuous_eq_zero_of_isKoopmanGenEigenfunction hsf
    (isKoopmanGenEigenfunction_fpEig₂ hne) hdφ hxdot
  rw [show ((-1 / 20 : ℝ) : ℂ) = (-1 / 20 : ℂ) from by push_cast; rfl] at hap
  exact ⟨hl2, hap⟩

end SymmetryAndWitnesses

end Papers.arxiv_2002_10637
