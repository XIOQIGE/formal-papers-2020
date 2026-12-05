module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Grinevich, P M Santini, "The linear and
   nonlinear instability of the Akhmediev breather", arXiv:2011.11402,
   https://arxiv.org/abs/2011.11402, DOI: https://doi.org/10.1088/1361-6544/ac3143. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.AkhmedievBreather
public import PaperLib.Analysis.PDE.SquaredEigenfunctionsNLS

/-!
# Stokes Background Modulation Instability, Spectral Curve, and Gap Splitting (`arXiv:2011.11402`)

Stokes-background modulation instability, periodic Zakharov–Shabat monodromy on $\Gamma_0$,
modal angles, and double-point spectral gap splitting in §1 (lines 90–172) of P. G. Grinevich &
P. M. Santini, *"The linear and nonlinear instability of the Akhmediev breather"*
(`arXiv:2011.11402`). All results are proved under the standard Lean axioms.

## Main declarations

- **Modulation instability (`\eqref{eq:nls}`–`\eqref{eq:sigmas1}`)**: `periodicWavenumber`,
  `periodicIntWavenumber`, `miGrowthRate`, `miUnstableMode`,
  `isLinearizedShiftedNLS_miUnstableMode`, `isLinearizedNLS_nlsPhaseGauge_miUnstableMode`,
  `miNeutralFreq`, `miNeutralMode`, `isLinearizedShiftedNLS_miNeutralMode`,
  `card_filter_miGrowthRate_periodicWavenumber_pos`, `miGrowthRate_periodicWavenumber_pi_erratum`.
- **Periodic monodromy & $\Gamma_0$ (`\eqref{eq:lp-x}`–`\eqref{eq:bloch1}`)**:
  `IsZSBlochEigenfunction`, `zsBackgroundFundMatrix`, `hasEntryDerivAt_zsBackgroundFundMatrix`,
  `det_zsBackgroundFundMatrix`, `trace_zsBackgroundMonodromy`,
  `zsBackgroundFundMatrix_branch_defect`, `zsBackground_doublePoint_monodromy`.
- **Modal angles & split branch points (`\eqref{eq:bps2}`, `\eqref{def_alpha_beta}`)**:
  `abModalAngle`, `abDoublePoint`, `abDoublePoint_monodromy`, `abSplitBranchPoint`,
  `abSplitBranchPoint_sub_sq`, `sub_sq_eq_div_four_sq_iff`, `abSplitBranchPoint_gap_sq`,
  `abSplitBranchPoint_abDoublePoint_sub_sq`, `abSplitBranchPoint_abDoublePoint_one_gap`
  (`namespace Papers.arxiv_2011_11402`).

## Source correspondence & errata

- `\eqref{eq:nls}`–`\eqref{eq:sigmas1}`, `\eqref{eq:lp-x}`–`\eqref{eq:bloch1}`, `\eqref{eq:bps2}`:
  unstable band $0 < |k| < 2$, `zsBackgroundFundMatrix`, double points $\lambda_n = i\sin\phi_n$,
  and split branch points $E_{2n-1, 2n}$.
- **Erratum (`\eqref{eq:sigmas1}`, lines 98–102)**: claiming $0 < |k| < 2$ gives *"exactly
  $N = \lfloor L / \pi \rfloor$ unstable modes"* omits $L \notin \pi\mathbb{Z}_{>0}$: at
  $L = \pi$, $\lfloor \pi / \pi \rfloor = 1$, yet $k_1 = 2$ has $\sigma_1 = 0$
  (`miGrowthRate_periodicWavenumber_pi_erratum`).
-/

public section
noncomputable section

namespace Papers.arxiv_2011_11402

open Filter Set PDE TauCeti
open scoped Matrix Topology

/-! ### 1. Modulation instability of the homogeneous Stokes wave -/

/-- Spatial $j$-th harmonic wavenumber $k_j = 2\pi j / L$ on $[0, L]$. -/
def periodicWavenumber (L : ℝ) (j : ℕ) : ℝ := 2 * Real.pi * j / L
lemma periodicWavenumber_def (L : ℝ) (j : ℕ) :
    periodicWavenumber L j = 2 * Real.pi * j / L := by rfl
@[simp, grind =] lemma periodicWavenumber_zero (L : ℝ) :
    periodicWavenumber L 0 = 0 := by simp [periodicWavenumber_def]
@[simp, grind =] lemma periodicWavenumber_one (L : ℝ) :
    periodicWavenumber L 1 = 2 * Real.pi / L := by simp [periodicWavenumber_def]

/-- Signed spatial integer harmonic wavenumber $k_n = 2\pi n / L$ on $[0, L]$. -/
def periodicIntWavenumber (L : ℝ) (n : ℤ) : ℝ := 2 * Real.pi * n / L
lemma periodicIntWavenumber_def (L : ℝ) (n : ℤ) :
    periodicIntWavenumber L n = 2 * Real.pi * n / L := by rfl
@[simp, grind =] lemma periodicIntWavenumber_zero (L : ℝ) :
    periodicIntWavenumber L 0 = 0 := by simp [periodicIntWavenumber_def]
@[simp, grind =] lemma periodicIntWavenumber_one (L : ℝ) :
    periodicIntWavenumber L 1 = 2 * Real.pi / L := by simp [periodicIntWavenumber_def]
@[simp, grind =] lemma periodicIntWavenumber_neg (L : ℝ) (n : ℤ) :
    periodicIntWavenumber L (-n) = -periodicIntWavenumber L n := by
  simp [periodicIntWavenumber_def, mul_neg, neg_div]
@[simp, grind =] lemma periodicIntWavenumber_natCast (L : ℝ) (j : ℕ) :
    periodicIntWavenumber L j = periodicWavenumber L j := by
  simp [periodicIntWavenumber_def, periodicWavenumber_def]

/-- Modulation-instability growth rate $\sigma(k) = |k| \sqrt{4 - k^2}$ of wavenumber $k$. -/
def miGrowthRate (k : ℝ) : ℝ := |k| * Real.sqrt (4 - k ^ 2)
lemma miGrowthRate_def (k : ℝ) : miGrowthRate k = |k| * Real.sqrt (4 - k ^ 2) := by rfl
@[simp, grind =] lemma miGrowthRate_zero : miGrowthRate 0 = 0 := by simp [miGrowthRate_def]
@[simp, grind =] lemma miGrowthRate_two : miGrowthRate 2 = 0 := by
  rw [miGrowthRate_def]; norm_num
@[simp, grind =] lemma miGrowthRate_neg (k : ℝ) :
    miGrowthRate (-k) = miGrowthRate k := by simp [miGrowthRate_def]

/-- Dispersion square identity $\sigma(k)^2 = k^2 (4 - k^2)$ across $|k| \le 2$. -/
theorem miGrowthRate_sq {k : ℝ} (hk : |k| ≤ 2) : miGrowthRate k ^ 2 = k ^ 2 * (4 - k ^ 2) := by
  rw [miGrowthRate_def, mul_pow, sq_abs, Real.sq_sqrt (by rw [← sq_abs]; nlinarith [abs_nonneg k])]

/-- Strict modulation instability $\sigma(k) > 0$ holds if and only if $0 < |k| < 2$. -/
theorem miGrowthRate_pos_iff {k : ℝ} : 0 < miGrowthRate k ↔ 0 < |k| ∧ |k| < 2 := by
  rw [miGrowthRate_def]
  refine ⟨fun h ↦ ⟨pos_of_mul_pos_left h (Real.sqrt_nonneg _), ?_⟩, fun ⟨hk0, hlt⟩ ↦ ?_⟩
  · have hsq : 0 < 4 - k ^ 2 := Real.sqrt_pos.mp (pos_of_mul_pos_right h (abs_nonneg k))
    rw [← abs_of_pos (zero_lt_two' ℝ), ← sq_lt_sq]; linarith
  · have hsq : k ^ 2 < 4 := by rw [← sq_abs]; nlinarith [abs_nonneg k]
    exact mul_pos hk0 (Real.sqrt_pos.mpr (by linarith))

/-- Bridge `miGrowthRate (PDE.akhmedievWavenumber θ) = PDE.akhmedievGrowth θ` on
$[0, \pi / 2]$. -/
theorem miGrowthRate_akhmedievWavenumber {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ Real.pi / 2) :
    miGrowthRate (akhmedievWavenumber θ) = akhmedievGrowth θ := by
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθ₁⟩
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ (by linarith [Real.pi_pos])
  rw [miGrowthRate_def, akhmedievWavenumber_def, abs_of_nonneg (by positivity),
    akhmedievGrowth_eq_four_sin_cos, show 4 - (2 * Real.cos θ) ^ 2 = (2 * Real.sin θ) ^ 2 by
      linear_combination -4 * Real.sin_sq_add_cos_sq θ, Real.sqrt_sq (by positivity)]; ring

/-- Unstable perturbation $w_k(t, x) = (k^2 + i \sigma(k)) e^{\sigma(k) t} \cos(k x)$. -/
def miUnstableMode (k : ℝ) (t x : ℝ) : ℂ :=
  (((k ^ 2 : ℝ) : ℂ) + Complex.I * miGrowthRate k) *
    Real.exp (miGrowthRate k * t) * Real.cos (k * x)
lemma miUnstableMode_def (k t x : ℝ) :
    miUnstableMode k t x = (((k ^ 2 : ℝ) : ℂ) + Complex.I * miGrowthRate k) *
      Real.exp (miGrowthRate k * t) * Real.cos (k * x) := by rfl
@[simp, grind =] lemma miUnstableMode_zero (t x : ℝ) : miUnstableMode 0 t x = 0 := by
  simp [miUnstableMode_def]
@[simp, grind =] lemma miUnstableMode_neg (k t x : ℝ) :
    miUnstableMode (-k) t x = miUnstableMode k t x := by simp [miUnstableMode_def]

private lemma contDiff_const_mul_cos (c : ℂ) (k : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ c * (Real.cos (k * x) : ℂ)) :=
  contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

private lemma hasDerivAt_const_mul_real (a x : ℝ) : HasDerivAt (fun z : ℝ ↦ a * z) a x := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul a

private lemma iteratedDeriv_two_const_mul_cos (c : ℂ) (k x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ ↦ c * (Real.cos (k * y) : ℂ)) x =
      -((k ^ 2 : ℝ) : ℂ) * c * (Real.cos (k * x) : ℂ) := by
  have hd1 : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ c * (Real.cos (k * z) : ℂ))
      (-c * (k : ℂ) * (Real.sin (k * y) : ℂ)) y := fun y ↦
    (((Real.hasDerivAt_cos (k * y)).comp y (hasDerivAt_const_mul_real k y)).ofReal_comp.const_mul
      c).congr_deriv (by simp only [Complex.ofReal_mul, Complex.ofReal_neg]; ring)
  have hd2 : HasDerivAt (fun y : ℝ ↦ -c * (k : ℂ) * (Real.sin (k * y) : ℂ))
      (-((k ^ 2 : ℝ) : ℂ) * c * (Real.cos (k * x) : ℂ)) x :=
    (((Real.hasDerivAt_sin (k * x)).comp x (hasDerivAt_const_mul_real k x)).ofReal_comp.const_mul
      (-c * (k : ℂ))).congr_deriv (by simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun y ↦ (hd1 y).deriv, hd2.deriv]

/-- For $|k| \le 2$, `miUnstableMode k` solves `PDE.IsLinearizedShiftedNLS (fun _ _ ↦ 1)`. -/
theorem isLinearizedShiftedNLS_miUnstableMode {k : ℝ} (hk : |k| ≤ 2) :
    IsLinearizedShiftedNLS (fun _ _ ↦ 1) (miUnstableMode k) := by
  let A : ℂ := ((k ^ 2 : ℝ) : ℂ) + Complex.I * miGrowthRate k
  have hdt : ∀ t x : ℝ, HasDerivAt (fun s : ℝ ↦ miUnstableMode k s x)
      (A * miGrowthRate k * Real.exp (miGrowthRate k * t) * Real.cos (k * x)) t := fun t x ↦
    ((((Real.hasDerivAt_exp _).comp t (hasDerivAt_const_mul_real (miGrowthRate k) t)).congr_deriv
      (mul_comm _ _)).ofReal_comp.const_mul A |>.mul_const (Real.cos (k * x) : ℂ)).congr_deriv
      (by simp only [Complex.ofReal_mul]; ring)
  refine isLinearizedShiftedNLS_iff.mpr ⟨fun t x ↦ (hdt t x).differentiableAt,
    fun t ↦ contDiff_const_mul_cos (A * Real.exp (miGrowthRate k * t)) k, fun t x ↦ ?_⟩
  have hsq : ((miGrowthRate k : ℂ)) ^ 2 = (k : ℂ) ^ 2 * (4 - (k : ℂ) ^ 2) := by
    exact_mod_cast miGrowthRate_sq hk
  rw [(hdt t x).deriv, show miUnstableMode k t = fun y ↦
    (A * Real.exp (miGrowthRate k * t)) * (Real.cos (k * y) : ℂ) from rfl,
    iteratedDeriv_two_const_mul_cos]
  simp only [A, norm_one, one_pow, map_mul, map_add, map_pow, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_one]
  linear_combination (Real.exp (miGrowthRate k * t) : ℂ) * (Real.cos (k * x) : ℂ) *
    (-hsq + (miGrowthRate k : ℂ) ^ 2 * Complex.I_mul_I)

/-- For $|k| \le 2$, $\mathcal{G}_2(w_k)$ solves `PDE.IsLinearizedNLS` around
$u_0(t, x) = e^{2 i t}$. -/
theorem isLinearizedNLS_nlsPhaseGauge_miUnstableMode {k : ℝ} (hk : |k| ≤ 2) :
    IsLinearizedNLS (fun t _ ↦ Complex.exp (2 * Complex.I * t))
      (nlsPhaseGauge 2 (miUnstableMode k)) := by
  convert isLinearizedNLS_nlsPhaseGauge_iff.mpr (isLinearizedShiftedNLS_miUnstableMode hk) using 1
  ext t x; rw [nlsPhaseGauge_apply, mul_one]; congr 1; push_cast; ring

/-- Spatial $L$-periodicity of `miUnstableMode (periodicWavenumber L j)` for $L \neq 0$. -/
theorem periodic_miUnstableMode {L : ℝ} (hL : L ≠ 0) (j : ℕ) (t : ℝ) :
    Function.Periodic (miUnstableMode (periodicWavenumber L j) t) L := fun x ↦ by
  have harg : periodicWavenumber L j * (x + L) = periodicWavenumber L j * x + j * (2 * Real.pi) :=
    by rw [periodicWavenumber_def]; field_simp [hL]
  simp only [miUnstableMode_def, harg, Real.cos_add_nat_mul_two_pi]

/-- Spatial $L$-periodicity of $\mathcal{G}_2(\mathrm{miUnstableMode}(k_j))$ for $L \neq 0$. -/
theorem periodic_nlsPhaseGauge_miUnstableMode {L : ℝ} (hL : L ≠ 0) (j : ℕ) (t : ℝ) :
    Function.Periodic (nlsPhaseGauge 2 (miUnstableMode (periodicWavenumber L j)) t) L :=
  fun x ↦ by rw [nlsPhaseGauge_apply, nlsPhaseGauge_apply, periodic_miUnstableMode hL j t x]

/-- Exact norm identity $\|\mathcal{G}_2(w_k)(t, 0)\| = 2 |k| e^{\sigma(k) t}$ for $|k| \le 2$. -/
theorem norm_nlsPhaseGauge_miUnstableMode_zero {k : ℝ} (hk : |k| ≤ 2) (t : ℝ) :
    ‖nlsPhaseGauge 2 (miUnstableMode k) t 0‖ = 2 * |k| * Real.exp (miGrowthRate k * t) := by
  have hA : ‖(((k ^ 2 : ℝ) : ℂ) + Complex.I * miGrowthRate k)‖ = 2 * |k| := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero,
      zero_add, add_zero]
    rw [← sq, ← sq, miGrowthRate_sq hk, show (k ^ 2) ^ 2 + k ^ 2 * (4 - k ^ 2) = (2 * |k|) ^ 2 by
      rw [mul_pow, sq_abs]; ring, Real.sqrt_sq (by positivity)]
  rw [norm_nlsPhaseGauge, miUnstableMode_def, mul_zero, Real.cos_zero, Complex.ofReal_one,
    mul_one, norm_mul, hA, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Exponential blow-up $\|\mathcal{G}_2(w_k)(t, 0)\| \to +\infty$ as $t \to +\infty$ for
$0 < |k| < 2$. -/
theorem tendsto_norm_nlsPhaseGauge_miUnstableMode_atTop {k : ℝ} (hk₀ : 0 < |k|) (hk₂ : |k| < 2) :
    Tendsto (fun t ↦ ‖nlsPhaseGauge 2 (miUnstableMode k) t 0‖) atTop atTop := by
  rw [funext (norm_nlsPhaseGauge_miUnstableMode_zero hk₂.le)]
  exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
    (miGrowthRate_pos_iff.mpr ⟨hk₀, hk₂⟩))).const_mul_atTop (mul_pos zero_lt_two hk₀)

/-- Oscillatory dispersion frequency $\omega(k) = |k| \sqrt{k^2 - 4}$ outside the unstable
band. -/
def miNeutralFreq (k : ℝ) : ℝ := |k| * Real.sqrt (k ^ 2 - 4)
lemma miNeutralFreq_def (k : ℝ) : miNeutralFreq k = |k| * Real.sqrt (k ^ 2 - 4) := by rfl
@[simp, grind =] lemma miNeutralFreq_zero : miNeutralFreq 0 = 0 := by simp [miNeutralFreq_def]
@[simp, grind =] lemma miNeutralFreq_two : miNeutralFreq 2 = 0 := by
  rw [miNeutralFreq_def]; norm_num
@[simp, grind =] lemma miNeutralFreq_neg (k : ℝ) :
    miNeutralFreq (-k) = miNeutralFreq k := by simp [miNeutralFreq_def]
private lemma miNeutralFreq_sq {k : ℝ} (hk : 2 ≤ |k|) :
    miNeutralFreq k ^ 2 = k ^ 2 * (k ^ 2 - 4) := by
  rw [miNeutralFreq_def, mul_pow, sq_abs, Real.sq_sqrt (by rw [← sq_abs]; nlinarith)]

/-- Oscillatory mode $(k^2 \cos(\omega(k) t) - i \omega(k) \sin(\omega(k) t)) \cos(k x)$. -/
def miNeutralMode (k : ℝ) (t x : ℝ) : ℂ :=
  (((k ^ 2 * Real.cos (miNeutralFreq k * t) : ℝ) : ℂ) -
    Complex.I * ((miNeutralFreq k * Real.sin (miNeutralFreq k * t) : ℝ) : ℂ)) * Real.cos (k * x)
lemma miNeutralMode_def (k t x : ℝ) :
    miNeutralMode k t x = (((k ^ 2 * Real.cos (miNeutralFreq k * t) : ℝ) : ℂ) -
      Complex.I * ((miNeutralFreq k * Real.sin (miNeutralFreq k * t) : ℝ) : ℂ)) *
      Real.cos (k * x) := by rfl
@[simp, grind =] lemma miNeutralMode_zero (t x : ℝ) :
    miNeutralMode 0 t x = 0 := by simp [miNeutralMode_def]
@[simp, grind =] lemma miNeutralMode_neg (k t x : ℝ) :
    miNeutralMode (-k) t x = miNeutralMode k t x := by simp [miNeutralMode_def]

/-- Outside $0 < |k| < 2$ ($k = 0$ or $|k| \ge 2$), `miNeutralMode k` solves
`PDE.IsLinearizedShiftedNLS (fun _ _ ↦ 1)`. -/
theorem isLinearizedShiftedNLS_miNeutralMode {k : ℝ} (hk : k = 0 ∨ 2 ≤ |k|) :
    IsLinearizedShiftedNLS (fun _ _ ↦ 1) (miNeutralMode k) := by
  rcases hk with rfl | hk2
  · rw [show miNeutralMode 0 = 0 from funext fun t ↦ funext fun x ↦ miNeutralMode_zero t x]
    exact isLinearizedShiftedNLS_zero _
  · let ω := miNeutralFreq k
    let c : ℝ → ℂ := fun t ↦ ((k ^ 2 * Real.cos (ω * t) : ℝ) : ℂ) -
      Complex.I * ((ω * Real.sin (ω * t) : ℝ) : ℂ)
    have hdt : ∀ t x : ℝ, HasDerivAt (fun s : ℝ ↦ miNeutralMode k s x)
        ((((-(k ^ 2 * ω * Real.sin (ω * t)) : ℝ) : ℂ) -
          Complex.I * ((ω ^ 2 * Real.cos (ω * t) : ℝ) : ℂ)) * (Real.cos (k * x) : ℂ)) t :=
      fun t x ↦ (((((Real.hasDerivAt_cos _).comp t (hasDerivAt_const_mul_real ω t)).const_mul
        (k ^ 2)).ofReal_comp.fun_sub ((((Real.hasDerivAt_sin _).comp t
          (hasDerivAt_const_mul_real ω t)).const_mul ω).ofReal_comp.const_mul
          Complex.I)).mul_const (Real.cos (k * x) : ℂ)).congr_deriv
        (by simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]; ring)
    refine isLinearizedShiftedNLS_iff.mpr
      ⟨fun t x ↦ (hdt t x).differentiableAt, fun t ↦ contDiff_const_mul_cos (c t) k, fun t x ↦ ?_⟩
    have hω2 : ((ω : ℂ)) ^ 2 = (k : ℂ) ^ 2 * ((k : ℂ) ^ 2 - 4) := by
      exact_mod_cast miNeutralFreq_sq hk2
    rw [(hdt t x).deriv, show miNeutralMode k t = fun y ↦ c t * (Real.cos (k * y) : ℂ) from rfl,
      iteratedDeriv_two_const_mul_cos]
    simp only [c, norm_one, one_pow, map_mul, map_sub, map_pow, Complex.conj_ofReal,
      Complex.conj_I, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_one]
    linear_combination
      (Real.cos (k * x) : ℂ) * (Real.cos (ω * t) : ℂ) * (hω2 - (ω : ℂ) ^ 2 * Complex.I_mul_I)

/-- Uniform space-time norm bound $\|w^{\mathrm{osc}}_k(t, x)\| \le k^2$ across $\mathbb{R}^2$. -/
theorem norm_miNeutralMode_le (k t x : ℝ) : ‖miNeutralMode k t x‖ ≤ k ^ 2 := by
  have hω_le : miNeutralFreq k ^ 2 ≤ (k ^ 2) ^ 2 := by
    by_cases hk : 2 ≤ |k|
    · rw [miNeutralFreq_sq hk]; nlinarith [sq_nonneg k]
    · have hk4 : k ^ 2 < 4 := by rw [← sq_abs]; nlinarith [not_le.mp hk, abs_nonneg k]
      rw [miNeutralFreq_def, Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero,
        zero_pow two_ne_zero]; positivity
  have hamp : ‖(((k ^ 2 * Real.cos (miNeutralFreq k * t) : ℝ) : ℂ) -
      Complex.I * ((miNeutralFreq k * Real.sin (miNeutralFreq k * t) : ℝ) : ℂ))‖ ≤ k ^ 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero,
      zero_sub, zero_add]
    have hcs := Real.sin_sq_add_cos_sq (miNeutralFreq k * t)
    exact Real.sqrt_le_iff.mpr ⟨sq_nonneg k,
      by nlinarith [sq_nonneg (Real.sin (miNeutralFreq k * t)), hω_le]⟩
  rw [miNeutralMode_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans hamp

/-- Characterization of harmonic wavenumbers $k_j = 2\pi j / L \in (0, 2)$ for $L > 0$. -/
theorem periodicWavenumber_mem_unstable_iff {L : ℝ} (hL : 0 < L) {j : ℕ} :
    (0 < periodicWavenumber L j ∧ periodicWavenumber L j < 2) ↔
      1 ≤ j ∧ (j : ℝ) < L / Real.pi := by
  rw [periodicWavenumber_def]
  have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  refine ⟨fun ⟨hpos, hlt⟩ ↦ ⟨Nat.succ_le_of_lt (Nat.cast_pos.mp
    (pos_of_mul_pos_right ((div_pos_iff_of_pos_right hL).mp hpos) h2pi.le)),
    (lt_div_iff₀ Real.pi_pos).mpr (by linarith [(div_lt_iff₀ hL).mp hlt])⟩,
    fun ⟨hj1, hlt⟩ ↦ ⟨div_pos (mul_pos h2pi (Nat.cast_pos.mpr
      (Nat.lt_of_lt_of_le Nat.zero_lt_one hj1))) hL,
    (div_lt_iff₀ hL).mpr (by linarith [(lt_div_iff₀ Real.pi_pos).mp hlt])⟩⟩

/-- Strict positivity $\sigma(k_j) > 0$ on $[0, L]$ ($L > 0$) iff $1 \le j$ and $j < L / \pi$. -/
theorem miGrowthRate_periodicWavenumber_pos_iff {L : ℝ} (hL : 0 < L) {j : ℕ} :
    0 < miGrowthRate (periodicWavenumber L j) ↔ 1 ≤ j ∧ (j : ℝ) < L / Real.pi := by
  rw [miGrowthRate_pos_iff, abs_of_nonneg (by rw [periodicWavenumber_def]; positivity)]
  exact periodicWavenumber_mem_unstable_iff hL

/-- For $L > 0$, $L \notin \pi \mathbb{Z}_{>0}$, every $j \in [1, \lfloor L / \pi \rfloor]$ is
strictly unstable. -/
theorem filter_miGrowthRate_periodicWavenumber_pos {L : ℝ} (hL : 0 < L)
    (hL_pi : ∀ m : ℕ, 1 ≤ m → L ≠ m * Real.pi) :
    {j ∈ Finset.Icc 1 ⌊L / Real.pi⌋₊ | 0 < miGrowthRate (periodicWavenumber L j)} =
      Finset.Icc 1 ⌊L / Real.pi⌋₊ := by
  refine Finset.filter_eq_self.mpr fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
  exact (miGrowthRate_periodicWavenumber_pos_iff hL).mpr ⟨hj.1, lt_of_le_of_ne
    ((Nat.le_floor_iff (div_pos hL Real.pi_pos).le).mp hj.2) fun heq ↦
      hL_pi j hj.1 (by rw [heq, div_mul_cancel₀ _ Real.pi_ne_zero])⟩

/-- Exact count $\lfloor L / \pi \rfloor$ of strictly unstable harmonics when
$L \notin \pi\mathbb{Z}_{>0}$. -/
theorem card_filter_miGrowthRate_periodicWavenumber_pos {L : ℝ} (hL : 0 < L)
    (hL_pi : ∀ m : ℕ, 1 ≤ m → L ≠ m * Real.pi) :
    {j ∈ Finset.Icc 1 ⌊L / Real.pi⌋₊ | 0 < miGrowthRate (periodicWavenumber L j)}.card =
      ⌊L / Real.pi⌋₊ := by
  rw [filter_miGrowthRate_periodicWavenumber_pos hL hL_pi, Nat.card_Icc]; omega

/-- On the single-mode period window $\pi < L < 2\pi$, $\lfloor L / \pi \rfloor = 1$. -/
theorem floor_div_pi_eq_one {L : ℝ} (hL₁ : Real.pi < L) (hL₂ : L < 2 * Real.pi) :
    ⌊L / Real.pi⌋₊ = 1 :=
  (Nat.floor_eq_iff (div_pos (Real.pi_pos.trans hL₁) Real.pi_pos).le).mpr
    ⟨by norm_num; exact ((one_lt_div Real.pi_pos).mpr hL₁).le,
      by norm_num; exact (div_lt_iff₀ Real.pi_pos).mpr (by linarith)⟩

/-- On $\pi < L < 2\pi$, the unstable mode finset in `Finset.Icc 1 ⌊L / Real.pi⌋₊` is `{1}`. -/
theorem filter_miGrowthRate_periodicWavenumber_pos_eq_singleton {L : ℝ} (hL₁ : Real.pi < L)
    (hL₂ : L < 2 * Real.pi) :
    {j ∈ Finset.Icc 1 ⌊L / Real.pi⌋₊ | 0 < miGrowthRate (periodicWavenumber L j)} = {1} := by
  have hL_pi : ∀ m : ℕ, 1 ≤ m → L ≠ m * Real.pi := fun m hm heq ↦ by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · linarith [show (1 : ℕ) * Real.pi = Real.pi by simp]
    · linarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ m by exact_mod_cast hm2)
        Real.pi_pos.le]
  rw [filter_miGrowthRate_periodicWavenumber_pos (Real.pi_pos.trans hL₁) hL_pi,
    floor_div_pi_eq_one hL₁ hL₂, Finset.Icc_self]

/-- On $\pi < L < 2\pi$, $j = 1$ is the unique strictly unstable harmonic in $\mathbb{N}$. -/
theorem miGrowthRate_periodicWavenumber_pos_iff_eq_one {L : ℝ} (hL₁ : Real.pi < L)
    (hL₂ : L < 2 * Real.pi) {j : ℕ} :
    0 < miGrowthRate (periodicWavenumber L j) ↔ j = 1 := by
  rw [miGrowthRate_periodicWavenumber_pos_iff (Real.pi_pos.trans hL₁)]
  refine ⟨fun ⟨_, hjlt⟩ ↦ ?_, fun h ↦ by subst h; simpa using (one_lt_div Real.pi_pos).mpr hL₁⟩
  have h2 : L / Real.pi < (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using (div_lt_iff₀ Real.pi_pos).mpr (by linarith)
  have hj2 : j < 2 := Nat.cast_lt.mp (hjlt.trans h2); omega

/-- **Source boundary erratum witness (`\eqref{eq:sigmas1}`)**: at $L = \pi$,
$\lfloor \pi / \pi \rfloor = 1$, yet $k_1 = 2$ violates $k_1 < 2$ and gives $\sigma_1 = 0$. -/
theorem miGrowthRate_periodicWavenumber_pi_erratum :
    ⌊Real.pi / Real.pi⌋₊ = 1 ∧ periodicWavenumber Real.pi 1 = 2 ∧
      ¬ (periodicWavenumber Real.pi 1 < 2) ∧ miGrowthRate (periodicWavenumber Real.pi 1) = 0 ∧
      {j ∈ Finset.Icc 1 ⌊Real.pi / Real.pi⌋₊ |
        0 < miGrowthRate (periodicWavenumber Real.pi j)} = ∅ := by
  have hfloor : ⌊Real.pi / Real.pi⌋₊ = 1 := by rw [div_self Real.pi_ne_zero, Nat.floor_one]
  have hk1 : periodicWavenumber Real.pi 1 = 2 := by
    rw [periodicWavenumber_one, mul_div_cancel_right₀ _ Real.pi_ne_zero]
  refine ⟨hfloor, hk1, by rw [hk1]; norm_num, by rw [hk1, miGrowthRate_two], ?_⟩
  rw [hfloor, Finset.Icc_self, Finset.filter_singleton, hk1, miGrowthRate_two]; simp

/-! ### 2. Background periodic monodromy, spectral curve $\Gamma_0$, branch & double points -/

/-- Zakharov–Shabat Bloch eigenfunction on period $L$ with quasi-momentum $p \in \mathbb{C}$. -/
def IsZSBlochEigenfunction (u : ℝ → ℝ → ℂ) (lam : ℂ) (L : ℝ) (p : ℂ)
    (ψ : ℝ → ℝ → Fin 2 → ℂ) : Prop :=
  IsZSLaxEigenfunction u lam ψ ∧ ∀ t x : ℝ, ψ t (x + L) = Complex.exp (Complex.I * L * p) • ψ t x
lemma isZSBlochEigenfunction_def (u : ℝ → ℝ → ℂ) (lam : ℂ) (L : ℝ) (p : ℂ)
    (ψ : ℝ → ℝ → Fin 2 → ℂ) :
    IsZSBlochEigenfunction u lam L p ψ = (IsZSLaxEigenfunction u lam ψ ∧
      ∀ t x : ℝ, ψ t (x + L) = Complex.exp (Complex.I * L * p) • ψ t x) := by rfl
@[simp, grind =] lemma isZSBlochEigenfunction_iff {u : ℝ → ℝ → ℂ} {lam : ℂ} {L : ℝ} {p : ℂ}
    {ψ : ℝ → ℝ → Fin 2 → ℂ} :
    IsZSBlochEigenfunction u lam L p ψ ↔ IsZSLaxEigenfunction u lam ψ ∧
      ∀ t x : ℝ, ψ t (x + L) = Complex.exp (Complex.I * L * p) • ψ t x := by rfl
lemma isZSBlochEigenfunction_zero (u : ℝ → ℝ → ℂ) (lam : ℂ) (L : ℝ) (p : ℂ) :
    IsZSBlochEigenfunction u lam L p 0 := by simp

/-- **Non-vacuity and non-tautology witnesses for `IsZSBlochEigenfunction`** on
$u_0(t, x) = e^{2 i t}$. -/
theorem exists_nonzero_and_not_isZSBlochEigenfunction :
    ∃ ψ : ℝ → ℝ → Fin 2 → ℂ, (∀ t x : ℝ, ψ t x ≠ 0) ∧
      IsZSBlochEigenfunction (fun t _ ↦ Complex.exp (2 * Complex.I * t)) 0 Real.pi 1 ψ ∧
      ¬ IsZSBlochEigenfunction (fun t _ ↦ Complex.exp (2 * Complex.I * t)) 0 Real.pi 0 ψ := by
  let ψ₀ : ℝ → ℝ → Fin 2 → ℂ :=
    fun _ x ↦ ![Complex.exp (Complex.I * x), Complex.exp (Complex.I * x)]
  let ψ : ℝ → ℝ → Fin 2 → ℂ := fun t x ↦ zsSpinorPhaseGauge t (ψ₀ t x)
  have hdx : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := fun x ↦
    ((Complex.hasDerivAt_exp _).comp x (by simpa only [id_eq, Complex.ofReal_one, mul_one] using
      (hasDerivAt_id x).ofReal_comp.const_mul Complex.I)).congr_deriv (mul_comm _ _)
  have hsh : IsShiftedZSLaxEigenfunction (fun _ _ ↦ 1) 0 ψ₀ :=
    isShiftedZSLaxEigenfunction_iff.mpr fun t x i ↦ by
      fin_cases i <;> refine ⟨(hdx x).congr_deriv ?_, (hasDerivAt_const t _).congr_deriv ?_⟩ <;>
        simp [ψ₀, deriv_const, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hlax : IsZSLaxEigenfunction (fun t _ ↦ Complex.exp (2 * Complex.I * t)) 0 ψ := by
    convert isZSLaxEigenfunction_phaseGauge_iff.mpr hsh using 1
    ext t x; rw [nlsPhaseGauge_apply, mul_one]; congr 1; push_cast; ring
  refine ⟨ψ, fun t x h0 ↦ ?_, ⟨hlax, fun t x ↦ ?_⟩, fun hbad ↦ ?_⟩
  · have h00 : ψ t x 0 = 0 := congrFun h0 0
    simp only [ψ, ψ₀, zsSpinorPhaseGauge_apply_zero, Matrix.cons_val_zero, mul_eq_zero,
      Complex.exp_ne_zero, or_self] at h00
  · ext i; fin_cases i <;>
      simp [ψ, ψ₀, smul_eq_mul, Complex.ofReal_add, mul_add, Complex.exp_add] <;> ring
  · have hpi := congrFun (hbad.2 0 0) 0
    simp only [ψ, ψ₀, zsSpinorPhaseGauge_zero_time, Matrix.cons_val_zero, zero_add,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, Pi.smul_apply,
      show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_pi_mul_I] at hpi
    norm_num at hpi

/-- Spatial fundamental matrix $\Phi_0(\lambda, t, x)$ of the Stokes wave $u_0 = e^{2 i t}$. -/
def zsBackgroundFundMatrix (lam : ℂ) (t x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if lam ^ 2 + 1 = 0 then 1 + (x : ℂ) • zsLaxX (Complex.exp (2 * Complex.I * t)) lam
  else
    let μ := Complex.exp (Complex.log (lam ^ 2 + 1) / 2)
    Complex.cos (μ * x) • 1 +
      (Complex.sin (μ * x) / μ) • zsLaxX (Complex.exp (2 * Complex.I * t)) lam
lemma zsBackgroundFundMatrix_def (lam : ℂ) (t x : ℝ) : zsBackgroundFundMatrix lam t x =
    if lam ^ 2 + 1 = 0 then 1 + (x : ℂ) • zsLaxX (Complex.exp (2 * Complex.I * t)) lam
    else
      let μ := Complex.exp (Complex.log (lam ^ 2 + 1) / 2)
      Complex.cos (μ * x) • 1 +
        (Complex.sin (μ * x) / μ) • zsLaxX (Complex.exp (2 * Complex.I * t)) lam := by rfl

/-- Branch-point degeneration formula for `zsBackgroundFundMatrix` when $\lambda^2 + 1 = 0$. -/
theorem zsBackgroundFundMatrix_of_sq_add_one_eq_zero {lam : ℂ} (h : lam ^ 2 + 1 = 0) (t x : ℝ) :
    zsBackgroundFundMatrix lam t x =
      1 + (x : ℂ) • zsLaxX (Complex.exp (2 * Complex.I * t)) lam := by
  simp [zsBackgroundFundMatrix_def, h]

private lemma cexp_half_log_sq {z : ℂ} (hz : z ≠ 0) :
    (Complex.exp (Complex.log z / 2)) ^ 2 = z := by
  rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

/-- Sign-independent representation of `zsBackgroundFundMatrix` for $\mu^2 = \lambda^2 + 1$. -/
theorem zsBackgroundFundMatrix_eq_of_sq {lam mu : ℂ} (hmu : mu ^ 2 = lam ^ 2 + 1) (t x : ℝ) :
    zsBackgroundFundMatrix lam t x =
      if mu = 0 then 1 + (x : ℂ) • zsLaxX (Complex.exp (2 * Complex.I * t)) lam
      else Complex.cos (mu * x) • 1 +
        (Complex.sin (mu * x) / mu) • zsLaxX (Complex.exp (2 * Complex.I * t)) lam := by
  by_cases h0 : mu = 0
  · subst h0; simp [zsBackgroundFundMatrix_def, show lam ^ 2 + 1 = 0 by simpa using hmu.symm]
  · have hlam : lam ^ 2 + 1 ≠ 0 := by rw [← hmu]; exact pow_ne_zero 2 h0
    simp only [zsBackgroundFundMatrix_def, hlam, h0, ↓reduceIte]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (hmu.trans (cexp_half_log_sq hlam).symm) with hpos | hneg
    · rw [← hpos]
    · rw [neg_eq_iff_eq_neg.mp hneg.symm, neg_mul, Complex.cos_neg, Complex.sin_neg,
        neg_div_neg_eq]

/-- Non-degenerate trigonometric formula when $\mu^2 = \lambda^2 + 1$ and $\mu \neq 0$. -/
theorem zsBackgroundFundMatrix_of_ne_zero {lam mu : ℂ} (hmu : mu ^ 2 = lam ^ 2 + 1)
    (hne : mu ≠ 0) (t x : ℝ) :
    zsBackgroundFundMatrix lam t x = Complex.cos (mu * x) • 1 +
      (Complex.sin (mu * x) / mu) • zsLaxX (Complex.exp (2 * Complex.I * t)) lam := by
  simp [zsBackgroundFundMatrix_eq_of_sq hmu, hne]

/-- Initial condition $\Phi_0(\lambda, t, 0) = I_2$ for `zsBackgroundFundMatrix`. -/
@[simp, grind =] theorem zsBackgroundFundMatrix_zero (lam : ℂ) (t : ℝ) :
    zsBackgroundFundMatrix lam t 0 = 1 := by
  by_cases h : lam ^ 2 + 1 = 0 <;> simp [zsBackgroundFundMatrix_def, h]

private lemma stokes_mul_conj (t : ℝ) :
    Complex.exp (2 * Complex.I * (t : ℂ)) *
      starRingEnd ℂ (Complex.exp (2 * Complex.I * (t : ℂ))) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]; convert Complex.exp_zero
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring

private lemma zsLaxX_stokes_mul_self (lam : ℂ) (t : ℝ) :
    zsLaxX (Complex.exp (2 * Complex.I * t)) lam *
      zsLaxX (Complex.exp (2 * Complex.I * t)) lam = (-(lam ^ 2 + 1)) • 1 := by
  have hu := stokes_mul_conj t; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    zsLaxX_zero_zero, zsLaxX_zero_one, zsLaxX_one_zero, zsLaxX_one_one, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
    smul_eq_mul, mul_one, mul_zero]
  · linear_combination (lam ^ 2 + 1) * Complex.I_sq + Complex.I ^ 2 * hu
  · ring
  · ring
  · linear_combination (lam ^ 2 + 1) * Complex.I_sq + Complex.I ^ 2 * hu

/-- Spatial Lax ODE $\partial_x \Phi_0 = \mathcal{L}_{\mathrm{ZS}}(e^{2 i t}, \lambda) \Phi_0$. -/
theorem hasEntryDerivAt_zsBackgroundFundMatrix (lam : ℂ) (t x : ℝ) :
    Matrix.HasEntryDerivAt (zsBackgroundFundMatrix lam t)
      (zsLaxX (Complex.exp (2 * Complex.I * t)) lam * zsBackgroundFundMatrix lam t x) x := by
  let L := zsLaxX (Complex.exp (2 * Complex.I * t)) lam
  have hsq : L * L = (-(lam ^ 2 + 1)) • 1 := zsLaxX_stokes_mul_self lam t
  by_cases h0 : lam ^ 2 + 1 = 0
  · rw [funext fun y ↦ zsBackgroundFundMatrix_of_sq_add_one_eq_zero h0 t y]
    have hx : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) x := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using (hasDerivAt_id x).ofReal_comp
    refine (Matrix.hasEntryDerivAt_iff.mpr fun i j ↦ ?_).congr_deriv (by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hsq, h0, neg_zero, zero_smul,
        smul_zero, add_zero])
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_add, one_mul] using
      (hasDerivAt_const x ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).fun_add (hx.mul_const (L i j))
  · let μ := Complex.exp (Complex.log (lam ^ 2 + 1) / 2)
    have hμ2 : μ ^ 2 = lam ^ 2 + 1 := cexp_half_log_sq h0
    have hμ0 : μ ≠ 0 := Complex.exp_ne_zero _
    rw [funext fun y ↦ zsBackgroundFundMatrix_of_ne_zero hμ2 hμ0 t y]
    have harg : HasDerivAt (fun y : ℝ ↦ μ * (y : ℂ)) μ x := by
      simpa only [id_eq, Complex.ofReal_one, mul_one] using
        (hasDerivAt_id x).ofReal_comp.const_mul μ
    have hcos : HasDerivAt (fun y : ℝ ↦ Complex.cos (μ * (y : ℂ)))
        (-μ * Complex.sin (μ * (x : ℂ))) x := ((Complex.hasDerivAt_cos _).comp x harg).congr_deriv
      (by ring)
    have hsin : HasDerivAt (fun y : ℝ ↦ Complex.sin (μ * (y : ℂ)) / μ)
        (Complex.cos (μ * (x : ℂ))) x := (((Complex.hasDerivAt_sin _).comp x harg).div_const
      μ).congr_deriv (by field_simp [hμ0])
    refine (Matrix.hasEntryDerivAt_iff.mpr fun i j ↦ ?_).congr_deriv (by
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hsq, ← hμ2, smul_smul,
        show (Complex.sin (μ * x) / μ) * -μ ^ 2 = -μ * Complex.sin (μ * x) by field_simp [hμ0],
        add_comm])
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      (hcos.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)).fun_add (hsin.mul_const (L i j))

private lemma det_smul_one_add_smul_zsLaxX_stokes (a b lam : ℂ) (t : ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      b • zsLaxX (Complex.exp (2 * Complex.I * t)) lam).det = a ^ 2 + b ^ 2 * (lam ^ 2 + 1) := by
  have hu := stokes_mul_conj t; rw [Matrix.det_fin_two]
  simp only [Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, zsLaxX_zero_zero,
    zsLaxX_zero_one, zsLaxX_one_zero, zsLaxX_one_one, smul_eq_mul, mul_one, mul_zero, zero_add]
  linear_combination (-b ^ 2 * lam ^ 2 - b ^ 2) * Complex.I_mul_I - b ^ 2 * Complex.I ^ 2 * hu

/-- Unit determinant $\det \Phi_0(\lambda, t, x) = 1$ for all $\lambda \in \mathbb{C}$, $t, x$. -/
@[simp, grind =] theorem det_zsBackgroundFundMatrix (lam : ℂ) (t x : ℝ) :
    (zsBackgroundFundMatrix lam t x).det = 1 := by
  by_cases h0 : lam ^ 2 + 1 = 0
  · rw [zsBackgroundFundMatrix_of_sq_add_one_eq_zero h0, show (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (x : ℂ) • zsLaxX (Complex.exp (2 * Complex.I * t)) lam =
      (1 : ℂ) • 1 + (x : ℂ) • zsLaxX (Complex.exp (2 * Complex.I * t)) lam by rw [one_smul],
      det_smul_one_add_smul_zsLaxX_stokes, h0, mul_zero, one_pow, add_zero]
  · let μ := Complex.exp (Complex.log (lam ^ 2 + 1) / 2)
    have hμ2 : μ ^ 2 = lam ^ 2 + 1 := cexp_half_log_sq h0
    have hμ0 : μ ≠ 0 := Complex.exp_ne_zero _
    rw [zsBackgroundFundMatrix_of_ne_zero hμ2 hμ0,
      det_smul_one_add_smul_zsLaxX_stokes, ← hμ2, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 hμ0), add_comm,
      Complex.sin_sq_add_cos_sq]

/-- Background monodromy trace $\mathrm{tr}\,\Phi_0(\lambda, t, L) = 2 \cos(\mu L)$ on
$\mu^2 = \lambda^2 + 1$. -/
theorem trace_zsBackgroundMonodromy {lam mu : ℂ} (hmu : mu ^ 2 = lam ^ 2 + 1) (t L : ℝ) :
    (zsBackgroundFundMatrix lam t L).trace = 2 * Complex.cos (mu * L) := by
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace]
  rw [zsBackgroundFundMatrix_eq_of_sq hmu]
  by_cases h0 : mu = 0
  · subst h0; simp [Matrix.trace_add, Matrix.trace_smul, htr1]
  · simp only [h0, ↓reduceIte, Matrix.trace_add, Matrix.trace_smul, trace_zsLaxX,
      htr1, smul_eq_mul, mul_zero, add_zero, mul_comm]

/-- Endpoint characterization ($L > 0$): $\mathrm{tr}\,\Phi_0(\lambda, t, L) = \pm 2$ iff
$\mu = n \pi / L$ for some $n \in \mathbb{Z}$. -/
theorem trace_zsBackgroundMonodromy_eq_two_or_neg_two_iff {lam mu : ℂ}
    (hmu : mu ^ 2 = lam ^ 2 + 1) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    ((zsBackgroundFundMatrix lam t L).trace = 2 ∨
      (zsBackgroundFundMatrix lam t L).trace = -2) ↔ ∃ n : ℤ, mu = n * Real.pi / L := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [trace_zsBackgroundMonodromy hmu, show (2 * Complex.cos (mu * L) = 2 ∨
      2 * Complex.cos (mu * L) = -2) ↔ (Complex.cos (mu * L) = 1 ∨ Complex.cos (mu * L) = -1) from
      ⟨fun h ↦ h.imp (fun h ↦ by linear_combination h / 2) (fun h ↦ by linear_combination h / 2),
        fun h ↦ h.imp (fun h ↦ by rw [h]; ring) (fun h ↦ by rw [h]; ring)⟩,
    ← Complex.sin_eq_zero_iff_cos_eq, Complex.sin_eq_zero_iff]
  exact exists_congr fun n ↦
    ⟨fun h ↦ by rw [eq_div_iff hLc, h], fun h ↦ by rw [h, div_mul_cancel₀ _ hLc]⟩

/-- Branch points of $\Gamma_0$ ($\mu = 0$): $\lambda^2 + 1 = 0$ iff $\lambda = \pm i$. -/
theorem zsBackground_branchPoint_iff {lam : ℂ} :
    lam ^ 2 + 1 = 0 ↔ lam = Complex.I ∨ lam = -Complex.I := by
  rw [show lam ^ 2 + 1 = lam ^ 2 - Complex.I ^ 2 by rw [Complex.I_sq]; ring, sub_eq_zero,
    sq_eq_sq_iff_eq_or_eq_neg]

@[simp, grind =] lemma trace_zsBackgroundFundMatrix_I (t L : ℝ) :
    (zsBackgroundFundMatrix Complex.I t L).trace = 2 := by
  simpa using trace_zsBackgroundMonodromy (lam := Complex.I) (mu := 0) (by simp) t L
@[simp, grind =] lemma trace_zsBackgroundFundMatrix_neg_I (t L : ℝ) :
    (zsBackgroundFundMatrix (-Complex.I) t L).trace = 2 := by
  simpa using trace_zsBackgroundMonodromy (lam := -Complex.I) (mu := 0) (by simp) t L

/-- Non-diagonalizable Jordan monodromy defect at branch points ($\lambda^2 + 1 = 0$,
$L \ne 0$). -/
theorem zsBackgroundFundMatrix_branch_defect {lam : ℂ} (hlam : lam ^ 2 + 1 = 0) {L : ℝ}
    (hL : L ≠ 0) (t : ℝ) :
    (zsBackgroundFundMatrix lam t L).trace = 2 ∧
      (∀ c : ℂ, zsBackgroundFundMatrix lam t L ≠ c • 1) ∧
      zsBackgroundFundMatrix lam t L ≠ 1 ∧ zsBackgroundFundMatrix lam t L ≠ -1 := by
  have htr : (zsBackgroundFundMatrix lam t L).trace = 2 := by
    simpa [zero_mul] using trace_zsBackgroundMonodromy (mu := 0) (by simpa using hlam.symm) t L
  have hnsmul : ∀ c : ℂ, zsBackgroundFundMatrix lam t L ≠ c • 1 := fun c hc ↦ by
    have h01 := congrFun (congrFun hc 0) 1
    rw [zsBackgroundFundMatrix_of_sq_add_one_eq_zero hlam] at h01
    simp only [Fin.isValue, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne, ne_eq,
      zero_ne_one, not_false_eq_true, zsLaxX_zero_one, smul_eq_mul, mul_zero, zero_add] at h01
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hL)
      (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) h01
  exact ⟨htr, hnsmul, by simpa only [one_smul] using hnsmul 1,
    by simpa only [neg_one_smul] using hnsmul (-1)⟩

/-- Specialization of `zsBackgroundFundMatrix_branch_defect` to $\lambda = \pm i$. -/
theorem zsBackgroundFundMatrix_I_and_neg_I_ne_pm_one {L : ℝ} (hL : L ≠ 0) (t : ℝ) :
    (zsBackgroundFundMatrix Complex.I t L ≠ 1 ∧ zsBackgroundFundMatrix Complex.I t L ≠ -1) ∧
      (zsBackgroundFundMatrix (-Complex.I) t L ≠ 1 ∧
        zsBackgroundFundMatrix (-Complex.I) t L ≠ -1) :=
  ⟨(zsBackgroundFundMatrix_branch_defect (by simp) hL t).2.2,
    (zsBackgroundFundMatrix_branch_defect (by simp) hL t).2.2⟩

private lemma ccos_int_mul_pi (n : ℤ) : Complex.cos (n * Real.pi) = (-1 : ℂ) ^ n.natAbs := by
  have hreal : Real.cos (n * Real.pi) = (-1 : ℝ) ^ n.natAbs := by
    rcases Int.natAbs_eq n with hn | hn
    · nth_rw 1 [hn]; rw [Int.cast_natCast, Real.cos_nat_mul_pi]
    · nth_rw 1 [hn]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg,
        Real.cos_nat_mul_pi]
  rw [show (n : ℂ) * (Real.pi : ℂ) = ((n * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cos, hreal, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

/-- Double points of $\Gamma_0$ ($n \neq 0$, $\mu = n\pi / L$, $L \neq 0$):
$\lambda^2 = (n\pi / L)^2 - 1$, $\Phi_0(\lambda, t, L) = (-1)^{|n|} I_2$, trace $2 (-1)^{|n|}$. -/
theorem zsBackground_doublePoint_monodromy {lam mu : ℂ} (hcurve : mu ^ 2 = lam ^ 2 + 1)
    {L : ℝ} (hL : L ≠ 0) {n : ℤ} (hn : n ≠ 0) (hmu : mu = n * Real.pi / L) (t : ℝ) :
    lam ^ 2 = (n * Real.pi / L : ℂ) ^ 2 - 1 ∧
      zsBackgroundFundMatrix lam t L = ((-1 : ℂ) ^ n.natAbs) • 1 ∧
      (zsBackgroundFundMatrix lam t L).trace = 2 * (-1 : ℂ) ^ n.natAbs := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hmu_ne : mu ≠ 0 := by
    rw [hmu]
    exact div_ne_zero
      (mul_ne_zero (Int.cast_ne_zero.mpr hn) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hLc
  have hprod : mu * (L : ℂ) = n * Real.pi := by rw [hmu, div_mul_cancel₀ _ hLc]
  have hsin : Complex.sin (mu * L) = 0 := by
    rw [hprod]; exact Complex.sin_eq_zero_iff.mpr ⟨n, rfl⟩
  have hcos : Complex.cos (mu * L) = (-1 : ℂ) ^ n.natAbs := by
    rw [hprod]; exact ccos_int_mul_pi n
  refine ⟨by linear_combination -hcurve + (hmu ▸ rfl : mu ^ 2 = (n * Real.pi / L : ℂ) ^ 2), ?_,
    ?_⟩
  · rw [zsBackgroundFundMatrix_of_ne_zero hcurve hmu_ne, hcos, hsin, zero_div, zero_smul,
      add_zero]
  · rw [trace_zsBackgroundMonodromy hcurve, hcos]

/-! ### 3. Modal angles and split branch points (`\eqref{eq:bps2}`) -/

/-- Modal angle $\phi_n = \arccos(k_n / 2)$ associated with harmonic $k_n = 2\pi n / L$. -/
def abModalAngle (L : ℝ) (n : ℕ) : ℝ := Real.arccos (periodicWavenumber L n / 2)
lemma abModalAngle_def (L : ℝ) (n : ℕ) :
    abModalAngle L n = Real.arccos (periodicWavenumber L n / 2) := by rfl

/-- First-harmonic modal angle formula $\phi_1 = \arccos(\pi / L)$. -/
theorem abModalAngle_one (L : ℝ) : abModalAngle L 1 = Real.arccos (Real.pi / L) := by
  rw [abModalAngle_def, periodicWavenumber_one]; congr 1; ring

/-- Strict positivity $0 < \phi_n$ whenever $L > 0$ and $n < L / \pi$. -/
theorem abModalAngle_pos {L : ℝ} (hL : 0 < L) {n : ℕ} (hlt : (n : ℝ) < L / Real.pi) :
    0 < abModalAngle L n := by
  rw [abModalAngle_def, periodicWavenumber_def,
    show 2 * Real.pi * (n : ℝ) / L / 2 = (n : ℝ) * Real.pi / L by ring]
  exact Real.arccos_pos.mpr ((div_lt_one hL).mpr ((lt_div_iff₀ Real.pi_pos).mp hlt))

/-- Strict upper bound $\phi_n < \pi / 2$ whenever $L > 0$ and $1 \le n$. -/
theorem abModalAngle_lt_pi_div_two {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) :
    abModalAngle L n < Real.pi / 2 := by
  rw [abModalAngle_def, Real.arccos_lt_pi_div_two, periodicWavenumber_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  positivity

/-- Exact cosine evaluation $\cos \phi_n = n \pi / L$ for $L > 0$ and $n \le L / \pi$. -/
theorem cos_abModalAngle {L : ℝ} (hL : 0 < L) {n : ℕ} (hle : (n : ℝ) ≤ L / Real.pi) :
    Real.cos (abModalAngle L n) = n * Real.pi / L := by
  rw [abModalAngle_def, periodicWavenumber_def,
    show 2 * Real.pi * (n : ℝ) / L / 2 = (n : ℝ) * Real.pi / L by ring]
  exact Real.cos_arccos (by linarith [show 0 ≤ (n : ℝ) * Real.pi / L by positivity])
    ((div_le_one hL).mpr ((le_div_iff₀ Real.pi_pos).mp hle))

/-- Strict positivity $0 < \phi_1$ whenever $\pi < L$. -/
theorem abModalAngle_one_pos {L : ℝ} (hL₁ : Real.pi < L) : 0 < abModalAngle L 1 :=
  abModalAngle_pos (Real.pi_pos.trans hL₁) (by simpa using (one_lt_div Real.pi_pos).mpr hL₁)

/-- Strict upper bound $\phi_1 < \pi / 2$ on the first-harmonic modal angle for $\pi < L$. -/
theorem abModalAngle_one_lt_pi_div_two {L : ℝ} (hL₁ : Real.pi < L) :
    abModalAngle L 1 < Real.pi / 2 :=
  abModalAngle_lt_pi_div_two (Real.pi_pos.trans hL₁) le_rfl

/-- Sharp single-mode upper bound $\phi_1 < \pi / 3$ on $\pi < L < 2\pi$. -/
theorem abModalAngle_one_lt_pi_div_three {L : ℝ} (hL₁ : Real.pi < L) (hL₂ : L < 2 * Real.pi) :
    abModalAngle L 1 < Real.pi / 3 := by
  have hL₀ : 0 < L := Real.pi_pos.trans hL₁
  rw [abModalAngle_one, ← Real.arccos_cos (by linarith [Real.pi_pos] : 0 ≤ Real.pi / 3)
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi), Real.cos_pi_div_three]
  exact Real.arccos_lt_arccos (by norm_num)
    (by rw [div_lt_div_iff₀ zero_lt_two hL₀]; linarith) ((div_lt_one hL₀).mpr hL₁).le

/-- Exact cosine evaluation $\cos \phi_1 = \pi / L$ for $\pi \le L$. -/
theorem cos_abModalAngle_one {L : ℝ} (hL₁ : Real.pi ≤ L) :
    Real.cos (abModalAngle L 1) = Real.pi / L := by
  simpa using cos_abModalAngle (Real.pi_pos.trans_le hL₁) (n := 1)
    (by simpa using (one_le_div Real.pi_pos).mpr hL₁)

/-- Period-recovery identity $\pi / \cos \phi_1 = L$ for $\pi \le L$. -/
theorem period_abModalAngle_one {L : ℝ} (hL₁ : Real.pi ≤ L) :
    Real.pi / Real.cos (abModalAngle L 1) = L := by
  rw [cos_abModalAngle_one hL₁, div_div_cancel₀ Real.pi_ne_zero]

/-- Wavenumber bridge $k(\phi_1) = k_1 = 2\pi / L$ for $\pi \le L$. -/
theorem akhmedievWavenumber_abModalAngle_one {L : ℝ} (hL₁ : Real.pi ≤ L) :
    akhmedievWavenumber (abModalAngle L 1) = periodicWavenumber L 1 := by
  rw [akhmedievWavenumber_def, cos_abModalAngle_one hL₁, periodicWavenumber_one]; ring

/-- Growth-rate bridge $\sigma(\phi_1) = \sigma(k_1)$ for $\pi \le L$. -/
theorem akhmedievGrowth_abModalAngle_one {L : ℝ} (hL₁ : Real.pi ≤ L) :
    akhmedievGrowth (abModalAngle L 1) = miGrowthRate (periodicWavenumber L 1) := by
  have hle : abModalAngle L 1 ≤ Real.pi / 2 := by
    rw [abModalAngle_one, ← Real.arccos_zero]
    exact Real.arccos_le_arccos (div_pos Real.pi_pos (Real.pi_pos.trans_le hL₁)).le
  rw [← miGrowthRate_akhmedievWavenumber
      (by rw [abModalAngle_one]; exact Real.arccos_nonneg _) hle,
    akhmedievWavenumber_abModalAngle_one hL₁]

/-- Upper-half-plane double point $\lambda_n = i \sin\phi_n$ on $\Gamma_0$ (`\eqref{eq:bps2}`). -/
def abDoublePoint (L : ℝ) (n : ℕ) : ℂ := Complex.I * Real.sin (abModalAngle L n)
lemma abDoublePoint_def (L : ℝ) (n : ℕ) :
    abDoublePoint L n = Complex.I * Real.sin (abModalAngle L n) := by rfl
@[simp, grind =] lemma conj_abDoublePoint (L : ℝ) (n : ℕ) :
    starRingEnd ℂ (abDoublePoint L n) = -abDoublePoint L n := by
  rw [abDoublePoint_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- Nonvanishing $\lambda_n = i \sin \phi_n \neq 0$ for unstable modes $1 \le n < L / \pi$. -/
theorem abDoublePoint_ne_zero {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n)
    (hlt : (n : ℝ) < L / Real.pi) : abDoublePoint L n ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
    (abModalAngle_pos hL hlt) ((abModalAngle_lt_pi_div_two hL hn).trans
      (by linarith [Real.pi_pos]))).ne')

/-- Spectral-curve relation $\lambda_n^2 + 1 = (n \pi / L)^2$ for $L > 0$, $n \le L / \pi$. -/
theorem abDoublePoint_sq_add_one {L : ℝ} (hL : 0 < L) {n : ℕ} (hle : (n : ℝ) ≤ L / Real.pi) :
    abDoublePoint L n ^ 2 + 1 = (n * Real.pi / L : ℂ) ^ 2 := by
  have hcos : (Real.cos (abModalAngle L n) : ℂ) = (n * Real.pi / L : ℂ) := by
    exact_mod_cast cos_abModalAngle hL hle
  have hcs : (Real.sin (abModalAngle L n) : ℂ) ^ 2 +
      (Real.cos (abModalAngle L n) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (abModalAngle L n)
  rw [abDoublePoint_def, mul_pow, Complex.I_sq, ← hcos]; linear_combination -hcs

/-- Monodromy at $\lambda_n^+ = i \sin \phi_n$ and $\lambda_n^- = -i \sin \phi_n$ for
$1 \le n < L / \pi$. -/
theorem abDoublePoint_monodromy {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n)
    (hlt : (n : ℝ) < L / Real.pi) (t : ℝ) :
    (zsBackgroundFundMatrix (abDoublePoint L n) t L = ((-1 : ℂ) ^ n) • 1 ∧
      (zsBackgroundFundMatrix (abDoublePoint L n) t L).trace = 2 * (-1 : ℂ) ^ n) ∧
    (zsBackgroundFundMatrix (starRingEnd ℂ (abDoublePoint L n)) t L = ((-1 : ℂ) ^ n) • 1 ∧
      (zsBackgroundFundMatrix (starRingEnd ℂ (abDoublePoint L n)) t L).trace =
        2 * (-1 : ℂ) ^ n) := by
  have hm : ∀ lam : ℂ, lam ^ 2 + 1 = ((n : ℤ) * Real.pi / L : ℂ) ^ 2 →
      zsBackgroundFundMatrix lam t L = ((-1 : ℂ) ^ n) • 1 ∧
        (zsBackgroundFundMatrix lam t L).trace = 2 * (-1 : ℂ) ^ n := fun lam hl ↦ by
    have h := zsBackground_doublePoint_monodromy hl.symm hL.ne'
      (Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)) rfl t
    simpa only [Int.natAbs_natCast] using h.2
  exact ⟨hm _ (by simpa using abDoublePoint_sq_add_one hL hlt.le),
    hm _ (by simpa [conj_abDoublePoint] using abDoublePoint_sq_add_one hL hlt.le)⟩

/-- Leading-order split branch point $E_{\pm}(\lambda, s) = \lambda \pm \frac{s}{2 \lambda}$
(`\eqref{eq:bps2}`), where $s^2 = \alpha_n \beta_n$ at $\lambda_n \neq 0$. -/
def abSplitBranchPoint (plus : Bool) (lam s : ℂ) : ℂ :=
  if plus then lam + s / (2 * lam) else lam - s / (2 * lam)
lemma abSplitBranchPoint_def (plus : Bool) (lam s : ℂ) : abSplitBranchPoint plus lam s =
    if plus then lam + s / (2 * lam) else lam - s / (2 * lam) := by rfl
@[simp, grind =] lemma abSplitBranchPoint_false (lam s : ℂ) :
    abSplitBranchPoint false lam s = lam - s / (2 * lam) := by rfl
@[simp, grind =] lemma abSplitBranchPoint_true (lam s : ℂ) :
    abSplitBranchPoint true lam s = lam + s / (2 * lam) := by rfl
@[simp, grind =] lemma conj_abSplitBranchPoint (plus : Bool) (lam s : ℂ) :
    starRingEnd ℂ (abSplitBranchPoint plus lam s) =
      abSplitBranchPoint plus (starRingEnd ℂ lam) (starRingEnd ℂ s) := by
  cases plus <;> simp [map_add, map_sub, map_div₀, map_mul, map_ofNat]

/-- Quadratic gap-splitting identity $(E - \lambda_n)^2 = \alpha_n \beta_n / (4 \lambda_n^2)$
(`\eqref{eq:bps2}`) when $\lambda_n \neq 0$ and $s^2 = \alpha_n \beta_n$. -/
theorem abSplitBranchPoint_sub_sq (plus : Bool) {lam α β s : ℂ} (hlam : lam ≠ 0)
    (hs : s ^ 2 = α * β) : (abSplitBranchPoint plus lam s - lam) ^ 2 = α * β / (4 * lam ^ 2) := by
  cases plus <;> simp only [abSplitBranchPoint_false, abSplitBranchPoint_true,
    sub_sub_cancel_left, add_sub_cancel_left, neg_sq, div_pow, hs] <;>
    field_simp [hlam] <;> ring

/-- Exact quadratic characterization of `\eqref{eq:bps2}` for $\lambda \neq 0$,
$s^2 = \alpha \beta$. -/
theorem sub_sq_eq_div_four_sq_iff {E lam α β s : ℂ} (hlam : lam ≠ 0) (hs : s ^ 2 = α * β) :
    (E - lam) ^ 2 = α * β / (4 * lam ^ 2) ↔
      E = abSplitBranchPoint false lam s ∨ E = abSplitBranchPoint true lam s := by
  have hsq : α * β / (4 * lam ^ 2) = (s / (2 * lam)) ^ 2 := by rw [← hs]; field_simp [hlam]; ring
  rw [hsq, sq_eq_sq_iff_eq_or_eq_neg, sub_eq_iff_eq_add, sub_eq_iff_eq_add, or_comm,
    abSplitBranchPoint_true, abSplitBranchPoint_false]
  simp only [add_comm, sub_eq_add_neg]

/-- Midpoint symmetry $E_{2n-1} + E_{2n} = 2 \lambda_n$ of the split branch-point pair. -/
theorem abSplitBranchPoint_add_symm (lam s : ℂ) :
    abSplitBranchPoint false lam s + abSplitBranchPoint true lam s = 2 * lam := by
  simp only [abSplitBranchPoint_false, abSplitBranchPoint_true]; ring

/-- Splitting difference $E_+ - E_- = s / \lambda$ and $E_- - E_+ = -s / \lambda$. -/
theorem abSplitBranchPoint_sub (lam s : ℂ) :
    abSplitBranchPoint true lam s - abSplitBranchPoint false lam s = s / lam ∧
      abSplitBranchPoint false lam s - abSplitBranchPoint true lam s = -(s / lam) := by
  simp only [abSplitBranchPoint_true, abSplitBranchPoint_false]; exact ⟨by ring, by ring⟩

/-- Squared gap width $(E_{2n} - E_{2n-1})^2 = \alpha_n \beta_n / \lambda_n^2$ when
$\lambda_n \neq 0$, $s^2 = \alpha_n \beta_n$. -/
theorem abSplitBranchPoint_gap_sq {lam α β s : ℂ} (hlam : lam ≠ 0) (hs : s ^ 2 = α * β) :
    (abSplitBranchPoint true lam s - abSplitBranchPoint false lam s) ^ 2 = α * β / lam ^ 2 := by
  rw [(abSplitBranchPoint_sub lam s).1]; field_simp [hlam]; rw [hs]

/-- Exact $O(\varepsilon)$ splitting amplitude $|E_{\pm} - \lambda_n| = |\varepsilon| \|s_0\| /
(2 \|\lambda_n\|)$ for $s = \varepsilon s_0$. -/
theorem norm_abSplitBranchPoint_sub_linear (plus : Bool) (lam s₀ : ℂ) (ε : ℝ) :
    ‖abSplitBranchPoint plus lam ((ε : ℂ) * s₀) - lam‖ = |ε| * (‖s₀‖ / (2 * ‖lam‖)) := by
  have hnorm : ‖(ε : ℂ) * s₀ / (2 * lam)‖ = |ε| * (‖s₀‖ / (2 * ‖lam‖)) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]; ring
  cases plus <;> simp only [abSplitBranchPoint_false, abSplitBranchPoint_true,
    sub_sub_cancel_left, add_sub_cancel_left, norm_neg, hnorm]

/-- Specialization of `\eqref{eq:bps2}` to any unstable mode $1 \le n < L / \pi$ with
$\lambda_n = i \sin \phi_n$. -/
theorem abSplitBranchPoint_abDoublePoint_sub_sq {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n)
    (hlt : (n : ℝ) < L / Real.pi) (plus : Bool) {α β s : ℂ} (hs : s ^ 2 = α * β) :
    (abSplitBranchPoint plus (abDoublePoint L n) s -
        Complex.I * Real.sin (abModalAngle L n)) ^ 2 =
      -(α * β) / (4 * (Real.sin (abModalAngle L n) : ℂ) ^ 2) := by
  rw [← abDoublePoint_def, abSplitBranchPoint_sub_sq plus (abDoublePoint_ne_zero hL hn hlt) hs,
    abDoublePoint_def, mul_pow, Complex.I_sq]; ring

/-- Single-mode ($N = 1$, $\pi < L$) specialization of `\eqref{eq:bps2}` at
$\lambda_1 = i \sin \phi_1$. -/
theorem abSplitBranchPoint_abDoublePoint_one_sub_sq {L : ℝ} (hL₁ : Real.pi < L)
    (plus : Bool) {α β s : ℂ} (hs : s ^ 2 = α * β) :
    (abSplitBranchPoint plus (abDoublePoint L 1) s -
        Complex.I * Real.sin (abModalAngle L 1)) ^ 2 =
      -(α * β) / (4 * (Real.sin (abModalAngle L 1) : ℂ) ^ 2) :=
  abSplitBranchPoint_abDoublePoint_sub_sq (Real.pi_pos.trans hL₁) le_rfl
    (by simpa only [Nat.cast_one] using (one_lt_div Real.pi_pos).mpr hL₁) plus hs

/-- Single-mode ($N = 1$, $\pi < L$) splitting width $E_1 - E_2 = -s / \lambda_1$ and
$(E_2 - E_1)^2 = -\alpha_1 \beta_1 / \sin^2 \phi_1$ at $\lambda_1 = i \sin \phi_1$. -/
theorem abSplitBranchPoint_abDoublePoint_one_gap {L : ℝ} (hL₁ : Real.pi < L) {α β s : ℂ}
    (hs : s ^ 2 = α * β) :
    abSplitBranchPoint false (abDoublePoint L 1) s -
        abSplitBranchPoint true (abDoublePoint L 1) s = -s / abDoublePoint L 1 ∧
      (abSplitBranchPoint true (abDoublePoint L 1) s -
        abSplitBranchPoint false (abDoublePoint L 1) s) ^ 2 =
        -(α * β) / (Real.sin (abModalAngle L 1) : ℂ) ^ 2 := by
  have hlam := abDoublePoint_ne_zero (Real.pi_pos.trans hL₁) le_rfl
    (by simpa only [Nat.cast_one] using (one_lt_div Real.pi_pos).mpr hL₁)
  refine ⟨by rw [(abSplitBranchPoint_sub (abDoublePoint L 1) s).2, neg_div], ?_⟩
  rw [abSplitBranchPoint_gap_sq hlam hs, abDoublePoint_def, mul_pow, Complex.I_sq]; ring

end Papers.arxiv_2011_11402

end
