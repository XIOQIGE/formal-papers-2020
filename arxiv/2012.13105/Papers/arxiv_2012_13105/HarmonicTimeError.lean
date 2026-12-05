module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dong An, Di Fang, Lin Lin, "Time-dependent unbounded Hamiltonian simulation with vector norm
scaling", arXiv:2012.13105 (v1), https://arxiv.org/abs/2012.13105v1 (DOI:
10.22331/q-2021-05-26-459; Quantum 5, 459 (2021)). Original paper copyright (c) 2020-2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2012_13105.FiniteDifference
public import Papers.arxiv_2012_13105.OperatorNormBounds
public import Papers.arxiv_2012_13105.VectorNormErrors

/-!
# Time-Discretization Error Bounds for the Effective-Mass Schrödinger Equation

Formalization of the Section 6 commutator bridge,
effective-mass/frequency control regularity, and time-error
scaling lemma of Dong An, Di Fang, and Lin Lin, *Time-dependent
unbounded Hamiltonian simulation with vector norm scaling* (`arXiv:2012.13105v1`).

## Main declarations

- **Finite-difference commutator-bound bridge**: `fdCommConst₁`, `fdCommConst₁_def`,
  `fdCommConst₁_apply`, `fdCommConst₁_nonneg`, `fdCommConst₂`, `fdCommConst₂_def`,
  `fdCommConst₂_apply`, `fdCommConst₂_nonneg`, `hasCommutatorBound_fd`.
- **Effective-mass and frequency controls**: `effMassControl₁`,
  `effMassControl₁_def`, `effMassControl₁_apply`, `effMassControl₂`, `effMassControl₂_def`,
  `effMassControl₂_apply`, `effMassControls_contDiff_two_and_bounded`.
- **Time-discretization error bounds**:
  `harmonic_time_error_operator`, `harmonic_time_error_vector`, `harmonic_time_error`.

## Source correspondence

- `main.tex` (`arXiv:2012.13105v1`), Section 6:
  - Effective-mass controls (, `main.tex:125-129, 902-907`):
    `effMassControl₁`, `effMassControl₂`, `effMassControls_contDiff_two_and_bounded`.
  - Verification of
    (, `main.tex:948-951`): `hasCommutatorBound_fd`.
  - Time-discretization error bounds (, `main.tex:1013-1038`):
    `harmonic_time_error_operator`, `harmonic_time_error_vector`, `harmonic_time_error`.

## Formalization Notes

None.
-/

public section

open Set intervalIntegral

namespace Papers.arxiv_2012_13105

/-! ### Finite-Difference Bridge to `HasCommutatorBound` -/

section FiniteDifferenceBridge

/-- First-order finite-difference commutator constant `2 ‖V'‖_∞ + ‖V''‖_∞` on `[0, 1]`. -/
noncomputable def fdCommConst₁ (V : ℝ → ℝ) : ℝ :=
  2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1

/-- Function-level unfolding of `fdCommConst₁`. -/
theorem fdCommConst₁_def :
    fdCommConst₁ = fun V ↦ 2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1 := by rfl

/-- Pointwise evaluation of `fdCommConst₁`. -/
@[simp, grind =]
theorem fdCommConst₁_apply (V : ℝ → ℝ) :
    fdCommConst₁ V = 2 * supNormIcc (deriv V) 1 + supNormIcc (iteratedDeriv 2 V) 1 := by rfl

/-- Nonnegativity of `fdCommConst₁`. -/
theorem fdCommConst₁_nonneg (V : ℝ → ℝ) : 0 ≤ fdCommConst₁ V := by
  have := supNormIcc_nonneg (deriv V) 1
  have := supNormIcc_nonneg (iteratedDeriv 2 V) 1
  rw [fdCommConst₁_apply]; positivity

/-- Second-order finite-difference commutator constant
`4 ‖V''‖_∞ + 4 ‖V'''‖_∞ + 2 ‖V⁽⁴⁾‖_∞` on `[0, 1]`. -/
noncomputable def fdCommConst₂ (V : ℝ → ℝ) : ℝ :=
  4 * supNormIcc (iteratedDeriv 2 V) 1 + 4 * supNormIcc (iteratedDeriv 3 V) 1 +
    2 * supNormIcc (iteratedDeriv 4 V) 1

/-- Function-level unfolding of `fdCommConst₂`. -/
theorem fdCommConst₂_def :
    fdCommConst₂ = fun V ↦
      4 * supNormIcc (iteratedDeriv 2 V) 1 + 4 * supNormIcc (iteratedDeriv 3 V) 1 +
        2 * supNormIcc (iteratedDeriv 4 V) 1 := by rfl

/-- Pointwise evaluation of `fdCommConst₂`. -/
@[simp, grind =]
theorem fdCommConst₂_apply (V : ℝ → ℝ) :
    fdCommConst₂ V =
      4 * supNormIcc (iteratedDeriv 2 V) 1 + 4 * supNormIcc (iteratedDeriv 3 V) 1 +
        2 * supNormIcc (iteratedDeriv 4 V) 1 := by rfl

/-- Nonnegativity of `fdCommConst₂`. -/
theorem fdCommConst₂_nonneg (V : ℝ → ℝ) : 0 ≤ fdCommConst₂ V := by
  have := supNormIcc_nonneg (iteratedDeriv 2 V) 1
  have := supNormIcc_nonneg (iteratedDeriv 3 V) 1
  have := supNormIcc_nonneg (iteratedDeriv 4 V) 1
  rw [fdCommConst₂_apply]; positivity

/-- **Verification of  for central finite differences**: for any 1-periodic `C⁴` potential `V :
ℝ → ℝ`,
the discrete Laplacian `fdLaplacianOp n`, diagonal potential `fdPotentialOp V n`, and forward
difference `fdDiffOp n` satisfy `HasCommutatorBound` with `n`-independent constants
`fdCommConst₁ V` and `fdCommConst₂ V`. -/
theorem hasCommutatorBound_fd (n : ℕ) [NeZero n] {V : ℝ → ℝ}
    (hper : Function.Periodic V 1) (hcd : ContDiff ℝ 4 V) :
    HasCommutatorBound (fdLaplacianOp n) (fdPotentialOp V n) (fdDiffOp n)
      (fdCommConst₁ V) (fdCommConst₂ V) :=
  ⟨fdLaplacianOp_eq_adjoint_mul_self n, fdCommConst₁_nonneg V, fdCommConst₂_nonneg V,
    norm_ad_fdLaplacianOp_fdPotentialOp_le n hper (hcd.of_le (by decide)),
    norm_ad_fdLaplacianOp_sq_fdPotentialOp_le n hper hcd⟩

end FiniteDifferenceBridge

/-! ### Effective-Mass and Frequency Control Functions -/

section EffectiveMassControls

/-- Kinetic control function `f₁(t) = 1 / (2 M_eff(t))` for the time-dependent effective-mass
Schrödinger equation. -/
noncomputable def effMassControl₁ (M_eff : ℝ → ℝ) (t : ℝ) : ℝ := 1 / (2 * M_eff t)

/-- Function-level unfolding of `effMassControl₁`. -/
theorem effMassControl₁_def (M_eff : ℝ → ℝ) :
    effMassControl₁ M_eff = fun t ↦ 1 / (2 * M_eff t) := by rfl

/-- Pointwise evaluation of `effMassControl₁`. -/
@[simp, grind =]
theorem effMassControl₁_apply (M_eff : ℝ → ℝ) (t : ℝ) :
    effMassControl₁ M_eff t = 1 / (2 * M_eff t) := by rfl

/-- Potential control function `f₂(t) = M_eff(t) ω(t)² / 2` for the time-dependent effective-mass
Schrödinger equation. -/
noncomputable def effMassControl₂ (M_eff ω : ℝ → ℝ) (t : ℝ) : ℝ := M_eff t * ω t ^ 2 / 2

/-- Function-level unfolding of `effMassControl₂`. -/
theorem effMassControl₂_def (M_eff ω : ℝ → ℝ) :
    effMassControl₂ M_eff ω = fun t ↦ M_eff t * ω t ^ 2 / 2 := by rfl

/-- Pointwise evaluation of `effMassControl₂`. -/
@[simp, grind =]
theorem effMassControl₂_apply (M_eff ω : ℝ → ℝ) (t : ℝ) :
    effMassControl₂ M_eff ω t = M_eff t * ω t ^ 2 / 2 := by rfl

private lemma deriv_effMassControl₁ {M_eff : ℝ → ℝ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hM_low : ∀ t, m₀ ≤ M_eff t) (hM_cd : ContDiff ℝ 2 M_eff) (t : ℝ) :
    deriv (effMassControl₁ M_eff) t = -(deriv M_eff t) / (2 * M_eff t ^ 2) := by
  have hM_ne : M_eff t ≠ 0 := (hm₀.trans_le (hM_low t)).ne'
  have hM1 : ContDiff ℝ 1 M_eff := hM_cd.of_le (by decide)
  have hdM : HasDerivAt M_eff (deriv M_eff t) t :=
    (hM1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hfn : effMassControl₁ M_eff = fun τ ↦ (1 / 2 : ℝ) * (M_eff τ)⁻¹ := by
    ext τ; rw [effMassControl₁_apply]; ring
  rw [hfn]
  have hd : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (M_eff τ)⁻¹)
      ((1 / 2 : ℝ) * (-(deriv M_eff t) / M_eff t ^ 2)) t :=
    (hdM.inv hM_ne).const_mul (1 / 2 : ℝ)
  rw [hd.deriv]; ring

private lemma iteratedDeriv_two_effMassControl₁ {M_eff : ℝ → ℝ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hM_low : ∀ t, m₀ ≤ M_eff t) (hM_cd : ContDiff ℝ 2 M_eff) (t : ℝ) :
    iteratedDeriv 2 (effMassControl₁ M_eff) t =
      deriv M_eff t ^ 2 / M_eff t ^ 3 - iteratedDeriv 2 M_eff t / (2 * M_eff t ^ 2) := by
  have hM_pos : 0 < M_eff t := hm₀.trans_le (hM_low t)
  have hM_ne : M_eff t ≠ 0 := hM_pos.ne'
  have hM1 : ContDiff ℝ 1 M_eff := hM_cd.of_le (by decide)
  have hdM1 : ContDiff ℝ 1 (deriv M_eff) := ((contDiff_succ_iff_deriv (n := 1)).mp hM_cd).2.2
  have hdM : HasDerivAt M_eff (deriv M_eff t) t :=
    (hM1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hddM : HasDerivAt (deriv M_eff) (iteratedDeriv 2 M_eff t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdM1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hfn : deriv (effMassControl₁ M_eff) = fun τ ↦ -(deriv M_eff τ) / (2 * M_eff τ ^ 2) :=
    funext fun τ ↦ deriv_effMassControl₁ hm₀ hM_low hM_cd τ
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfn]
  have hden : HasDerivAt (fun τ ↦ 2 * M_eff τ ^ 2) (2 * (2 * M_eff t ^ 1 * deriv M_eff t)) t :=
    (hdM.pow 2).const_mul 2
  have hq := hddM.neg.div hden (by positivity)
  change deriv (-deriv M_eff / fun τ ↦ 2 * M_eff τ ^ 2) t = _
  rw [hq.deriv]
  simp only [Pi.neg_apply]
  field_simp [hM_ne]
  ring

private lemma deriv_effMassControl₂ {M_eff ω : ℝ → ℝ}
    (hM_cd : ContDiff ℝ 2 M_eff) (hω_cd : ContDiff ℝ 2 ω) (t : ℝ) :
    deriv (effMassControl₂ M_eff ω) t =
      (deriv M_eff t * ω t ^ 2 + 2 * M_eff t * ω t * deriv ω t) / 2 := by
  have hM1 : ContDiff ℝ 1 M_eff := hM_cd.of_le (by decide)
  have hω1 : ContDiff ℝ 1 ω := hω_cd.of_le (by decide)
  have hdM : HasDerivAt M_eff (deriv M_eff t) t :=
    (hM1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hdω : HasDerivAt ω (deriv ω t) t :=
    (hω1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hd : HasDerivAt (effMassControl₂ M_eff ω)
      ((deriv M_eff t * ω t ^ 2 + M_eff t * (2 * ω t ^ 1 * deriv ω t)) / 2) t :=
    (hdM.mul (hdω.pow 2)).div_const 2
  rw [hd.deriv]; ring

private lemma iteratedDeriv_two_effMassControl₂ {M_eff ω : ℝ → ℝ}
    (hM_cd : ContDiff ℝ 2 M_eff) (hω_cd : ContDiff ℝ 2 ω) (t : ℝ) :
    iteratedDeriv 2 (effMassControl₂ M_eff ω) t =
      (iteratedDeriv 2 M_eff t * ω t ^ 2 + 4 * deriv M_eff t * ω t * deriv ω t +
        2 * M_eff t * deriv ω t ^ 2 + 2 * M_eff t * ω t * iteratedDeriv 2 ω t) / 2 := by
  have hM1 : ContDiff ℝ 1 M_eff := hM_cd.of_le (by decide)
  have hω1 : ContDiff ℝ 1 ω := hω_cd.of_le (by decide)
  have hdM1 : ContDiff ℝ 1 (deriv M_eff) := ((contDiff_succ_iff_deriv (n := 1)).mp hM_cd).2.2
  have hdω1 : ContDiff ℝ 1 (deriv ω) := ((contDiff_succ_iff_deriv (n := 1)).mp hω_cd).2.2
  have hdM : HasDerivAt M_eff (deriv M_eff t) t :=
    (hM1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hdω : HasDerivAt ω (deriv ω t) t :=
    (hω1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hddM : HasDerivAt (deriv M_eff) (iteratedDeriv 2 M_eff t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdM1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hddω : HasDerivAt (deriv ω) (iteratedDeriv 2 ω t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdω1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hfn : deriv (effMassControl₂ M_eff ω) =
      fun τ ↦ (deriv M_eff τ * ω τ ^ 2 + 2 * M_eff τ * ω τ * deriv ω τ) / 2 :=
    funext fun τ ↦ deriv_effMassControl₂ hM_cd hω_cd τ
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfn]
  have h1 := hddM.mul (hdω.pow 2)
  have h2 := ((hdM.const_mul 2).mul hdω).mul hddω
  have hd := (h1.add h2).div_const 2
  change deriv (fun x ↦ (deriv M_eff * ω ^ 2 + (fun y ↦ 2 * M_eff y) * ω * deriv ω) x / 2) t = _
  rw [hd.deriv]
  simp only [Pi.pow_apply, Pi.mul_apply]
  ring

/-- Under the standing assumptions of Section 6 (`main.tex:902-907`) — `M_eff` uniformly bounded
below by `m₀ > 0` and `M_eff, ω` twice continuously differentiable with globally bounded values and
first/second derivatives — the controls `f₁ = effMassControl₁ M_eff` and
`f₂ = effMassControl₂ M_eff ω` are `C²` and uniformly bounded up to second order. -/
theorem effMassControls_contDiff_two_and_bounded {M_eff ω : ℝ → ℝ} {m₀ : ℝ}
    (hm₀ : 0 < m₀) (hM_low : ∀ t, m₀ ≤ M_eff t)
    (hM_cd : ContDiff ℝ 2 M_eff) (hω_cd : ContDiff ℝ 2 ω)
    {BM₀ BM₁ BM₂ Bω₀ Bω₁ Bω₂ : ℝ}
    (hM₀ : ∀ t, |M_eff t| ≤ BM₀) (hM₁ : ∀ t, |deriv M_eff t| ≤ BM₁)
    (hM₂ : ∀ t, |iteratedDeriv 2 M_eff t| ≤ BM₂)
    (hω₀ : ∀ t, |ω t| ≤ Bω₀) (hω₁ : ∀ t, |deriv ω t| ≤ Bω₁)
    (hω₂ : ∀ t, |iteratedDeriv 2 ω t| ≤ Bω₂) :
    ContDiff ℝ 2 (effMassControl₁ M_eff) ∧
    ContDiff ℝ 2 (effMassControl₂ M_eff ω) ∧
    ∃ M₀ M₁ M₂ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ t, |effMassControl₁ M_eff t| + |effMassControl₂ M_eff ω t| ≤ M₀) ∧
      (∀ t, |deriv (effMassControl₁ M_eff) t| ≤ M₁ ∧
        |deriv (effMassControl₂ M_eff ω) t| ≤ M₁) ∧
      (∀ t, |iteratedDeriv 2 (effMassControl₁ M_eff) t| ≤ M₂ ∧
        |iteratedDeriv 2 (effMassControl₂ M_eff ω) t| ≤ M₂) := by
  have hBM₀ : 0 ≤ BM₀ := (abs_nonneg _).trans (hM₀ 0)
  have hBM₁ : 0 ≤ BM₁ := (abs_nonneg _).trans (hM₁ 0)
  have hBM₂ : 0 ≤ BM₂ := (abs_nonneg _).trans (hM₂ 0)
  have hBω₀ : 0 ≤ Bω₀ := (abs_nonneg _).trans (hω₀ 0)
  have hBω₁ : 0 ≤ Bω₁ := (abs_nonneg _).trans (hω₁ 0)
  have hBω₂ : 0 ≤ Bω₂ := (abs_nonneg _).trans (hω₂ 0)
  have hf₁_cd : ContDiff ℝ 2 (effMassControl₁ M_eff) := by
    have hfn : effMassControl₁ M_eff = fun t ↦ (1 / 2 : ℝ) * (M_eff t)⁻¹ := by
      ext t; rw [effMassControl₁_apply]; ring
    rw [hfn]
    exact contDiff_const.mul (hM_cd.inv fun t ↦ (hm₀.trans_le (hM_low t)).ne')
  have hf₂_cd : ContDiff ℝ 2 (effMassControl₂ M_eff ω) :=
    (hM_cd.mul (hω_cd.pow 2)).div_const 2
  refine ⟨hf₁_cd, hf₂_cd,
    1 / (2 * m₀) + BM₀ * Bω₀ ^ 2 / 2,
    BM₁ / (2 * m₀ ^ 2) + (BM₁ * Bω₀ ^ 2 + 2 * BM₀ * Bω₀ * Bω₁) / 2,
    BM₁ ^ 2 / m₀ ^ 3 + BM₂ / (2 * m₀ ^ 2) +
      (BM₂ * Bω₀ ^ 2 + 4 * BM₁ * Bω₀ * Bω₁ + 2 * BM₀ * Bω₁ ^ 2 + 2 * BM₀ * Bω₀ * Bω₂) / 2,
    by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro t
    have hMt : 0 < M_eff t := hm₀.trans_le (hM_low t)
    have h1 : |effMassControl₁ M_eff t| ≤ 1 / (2 * m₀) := by
      rw [effMassControl₁_apply, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [hM_low t])
    have h2 : |effMassControl₂ M_eff ω t| ≤ BM₀ * Bω₀ ^ 2 / 2 := by
      rw [effMassControl₂_apply, abs_div, abs_mul, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (hM₀ t) (pow_le_pow_left₀ (abs_nonneg _) (hω₀ t) 2) (by positivity) hBM₀)
        zero_le_two
    exact add_le_add h1 h2
  · intro t
    have hMt : 0 < M_eff t := hm₀.trans_le (hM_low t)
    have h1 : |deriv (effMassControl₁ M_eff) t| ≤ BM₁ / (2 * m₀ ^ 2) := by
      rw [deriv_effMassControl₁ hm₀ hM_low hM_cd, abs_div, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * M_eff t ^ 2)]
      exact div_le_div₀ hBM₁ (hM₁ t) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀.le (hM_low t) 2) zero_le_two)
    have h2 : |deriv (effMassControl₂ M_eff ω) t| ≤
        (BM₁ * Bω₀ ^ 2 + 2 * BM₀ * Bω₀ * Bω₁) / 2 := by
      rw [deriv_effMassControl₂ hM_cd hω_cd, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      have ha : |deriv M_eff t| * |ω t| ^ 2 ≤ BM₁ * Bω₀ ^ 2 :=
        mul_le_mul (hM₁ t) (pow_le_pow_left₀ (abs_nonneg _) (hω₀ t) 2) (by positivity) hBM₁
      have hb : 2 * |M_eff t| * |ω t| * |deriv ω t| ≤ 2 * BM₀ * Bω₀ * Bω₁ :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hM₀ t) zero_le_two) (hω₀ t)
          (abs_nonneg _) (by positivity)) (hω₁ t) (abs_nonneg _) (by positivity)
      linarith
    have hnn1 : 0 ≤ BM₁ / (2 * m₀ ^ 2) := by positivity
    have hnn2 : 0 ≤ (BM₁ * Bω₀ ^ 2 + 2 * BM₀ * Bω₀ * Bω₁) / 2 := by positivity
    exact ⟨by linarith, by linarith⟩
  · intro t
    have hMt : 0 < M_eff t := hm₀.trans_le (hM_low t)
    have h1 : |iteratedDeriv 2 (effMassControl₁ M_eff) t| ≤
        BM₁ ^ 2 / m₀ ^ 3 + BM₂ / (2 * m₀ ^ 2) := by
      rw [iteratedDeriv_two_effMassControl₁ hm₀ hM_low hM_cd]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < M_eff t ^ 3), abs_div,
        abs_of_pos (by positivity : 0 < 2 * M_eff t ^ 2)]
      refine add_le_add ?_ ?_
      · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hM₁ t) 2)
          (by positivity) (pow_le_pow_left₀ hm₀.le (hM_low t) 3)
      · exact div_le_div₀ hBM₂ (hM₂ t) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm₀.le (hM_low t) 2) zero_le_two)
    have h2 : |iteratedDeriv 2 (effMassControl₂ M_eff ω) t| ≤
        (BM₂ * Bω₀ ^ 2 + 4 * BM₁ * Bω₀ * Bω₁ + 2 * BM₀ * Bω₁ ^ 2 + 2 * BM₀ * Bω₀ * Bω₂) / 2 := by
      rw [iteratedDeriv_two_effMassControl₂ hM_cd hω_cd, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 2)]
      refine div_le_div_of_nonneg_right ?_ zero_le_two
      have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
        linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
      refine (htri _ _ _ _).trans ?_
      rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have ha : |iteratedDeriv 2 M_eff t| * |ω t| ^ 2 ≤ BM₂ * Bω₀ ^ 2 :=
        mul_le_mul (hM₂ t) (pow_le_pow_left₀ (abs_nonneg _) (hω₀ t) 2) (by positivity) hBM₂
      have hb : 4 * |deriv M_eff t| * |ω t| * |deriv ω t| ≤ 4 * BM₁ * Bω₀ * Bω₁ :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hM₁ t) (by norm_num)) (hω₀ t)
          (abs_nonneg _) (by positivity)) (hω₁ t) (abs_nonneg _) (by positivity)
      have hc : 2 * |M_eff t| * |deriv ω t| ^ 2 ≤ 2 * BM₀ * Bω₁ ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hM₀ t) zero_le_two)
          (pow_le_pow_left₀ (abs_nonneg _) (hω₁ t) 2) (by positivity) (by positivity)
      have hd : 2 * |M_eff t| * |ω t| * |iteratedDeriv 2 ω t| ≤ 2 * BM₀ * Bω₀ * Bω₂ :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hM₀ t) zero_le_two) (hω₀ t)
          (abs_nonneg _) (by positivity)) (hω₂ t) (abs_nonneg _) (by positivity)
      linarith
    have hnn1 : 0 ≤ BM₁ ^ 2 / m₀ ^ 3 + BM₂ / (2 * m₀ ^ 2) := by positivity
    have hnn2 : 0 ≤ (BM₂ * Bω₀ ^ 2 + 4 * BM₁ * Bω₀ * Bω₁ + 2 * BM₀ * Bω₁ ^ 2 +
        2 * BM₀ * Bω₀ * Bω₂) / 2 := by positivity
    exact ⟨by linarith, by linarith⟩

end EffectiveMassControls

/-! ### Time-Discretization Error Bounds -/

section HarmonicTimeError

private lemma norm_ad_symm {B : Type*} [NormedRing B] (a b : B) :
    ‖ad b (ad b a)‖ = ‖ad b (ad a b)‖ := by
  have heq : ad b (ad b a) = -(ad b (ad a b)) := by
    simp only [ad_apply]; noncomm_ring
  rw [heq, norm_neg]

private lemma periodic_eval_add_one {n : ℕ} [NeZero n] {u : ℝ → ℂ}
    (hper : Function.Periodic u 1) (k : ZMod n) :
    u (((k + 1 : ZMod n).val : ℝ) / (n : ℝ)) = u ((k.val : ℝ) / (n : ℝ) + 1 / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hlt : k.val + 1 < n
  · have hval : (k + 1 : ZMod n).val = k.val + 1 := by
      have hcast : ((k.val + 1 : ℕ) : ZMod n) = k + 1 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
    rw [hval, Nat.cast_add, Nat.cast_one, add_div]
  · have hEq : k.val + 1 = n := le_antisymm k.val_lt (le_of_not_gt hlt)
    have hzero : k + 1 = 0 := by
      have hcast : ((k.val + 1 : ℕ) : ZMod n) = k + 1 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hcast, hEq, ZMod.natCast_self]
    have hadd : (k.val : ℝ) / (n : ℝ) + 1 / (n : ℝ) = 0 + 1 := by
      rw [← add_div, show (k.val : ℝ) + 1 = (n : ℝ) by exact_mod_cast hEq, div_self hn_ne, zero_add]
    rw [hzero, ZMod.val_zero, Nat.cast_zero, zero_div, hadd, hper]

private lemma periodic_eval_sub_one {n : ℕ} [NeZero n] {u : ℝ → ℂ}
    (hper : Function.Periodic u 1) (k : ZMod n) :
    u (((k - 1 : ZMod n).val : ℝ) / (n : ℝ)) = u ((k.val : ℝ) / (n : ℝ) - 1 / (n : ℝ)) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  by_cases hk0 : k = 0
  · subst hk0
    have hcast : (((n - 1 : ℕ) : ZMod n)) = (-1 : ZMod n) := by
      rw [← add_left_inj (1 : ZMod n), ← Nat.cast_one (R := ZMod n), ← Nat.cast_add,
        Nat.sub_add_cancel hn_pos, ZMod.natCast_self, neg_add_cancel]
    have hval : ((0 - 1 : ZMod n)).val = n - 1 := by
      rw [zero_sub, ← hcast, ZMod.val_natCast_of_lt (Nat.sub_lt hn_pos zero_lt_one)]
    have hsub : ((((0 - 1 : ZMod n).val : ℝ)) / (n : ℝ)) =
        (((0 : ZMod n).val : ℝ) / (n : ℝ) - 1 / (n : ℝ)) + 1 := by
      rw [hval, ZMod.val_zero, Nat.cast_sub hn_pos, Nat.cast_one, Nat.cast_zero]
      field_simp; ring
    rw [hsub, hper]
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk0 ((ZMod.val_eq_zero k).mp h0)
    have hval : ((k - 1 : ZMod n)).val = k.val - 1 := by
      have hk_lt : k.val - 1 < n := (Nat.sub_le _ _).trans_lt k.val_lt
      have hEq : (((k.val - 1 : ℕ) : ZMod n)) = k - 1 := by
        rw [Nat.cast_sub hk_pos, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hEq, ZMod.val_natCast_of_lt hk_lt]
    rw [hval, Nat.cast_sub hk_pos, Nat.cast_one]; ring_nf

private lemma norm_iteratedDeriv_two_le_of_periodic {u : ℝ → ℂ}
    (hcd : ContDiff ℝ 4 u) (hper : Function.Periodic u 1) (x : ℝ) :
    ‖iteratedDeriv 2 u x‖ ≤
      (1 / 3 : ℝ) * sSup ((fun y ↦ ‖iteratedDeriv 4 u y‖) '' Set.Icc 0 1) := by
  have h1 := centeredSecondDiff_complex_sub_iteratedDeriv_two_le hcd hper 1 x
  have hper_sub : u (x - 1) = u x := by
    have := hper (x - 1)
    simpa only [sub_add_cancel] using this.symm
  have hper_add : u (x + 1) = u x := hper x
  simp only [Nat.cast_one, one_pow, div_one, one_mul, hper_add, hper_sub, mul_one] at h1
  have hzero : u x - 2 * u x + u x - iteratedDeriv 2 u x = -iteratedDeriv 2 u x := by ring
  rw [hzero, norm_neg] at h1
  exact h1

private lemma bddAbove_iteratedDeriv_two_image {T : ℝ} {φ : ℝ → ℝ → ℂ}
    (hφ : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (φ t) ∧ Function.Periodic (φ t) 1)
    (hφ4 : ContinuousOn (fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖)
      (Set.Icc 0 T ×ˢ Set.Icc 0 1)) :
    BddAbove ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 2 (φ p.1) p.2‖) '' (Set.Icc 0 T ×ˢ Set.Icc 0 1)) := by
  let S₄ : ℝ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
    (Set.Icc 0 T ×ˢ Set.Icc 0 1))
  have hS₄_nn : 0 ≤ S₄ := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hbdd4 : BddAbove ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
      (Set.Icc 0 T ×ˢ Set.Icc 0 1)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hφ4).bddAbove
  refine ⟨(1 / 3 : ℝ) * S₄, ?_⟩
  rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
  refine (norm_iteratedDeriv_two_le_of_periodic (hφ t ht).1 (hφ t ht).2 x).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.sSup_le (fun _ ⟨y, hy, h⟩ ↦ h ▸ le_csSup hbdd4 ⟨(t, y), ⟨ht, hy⟩, rfl⟩) hS₄_nn

private lemma rescaledNorm_fdLaplacianOp_exact_le {T M₀ : ℝ} (hT : 0 ≤ T) (hM₀ : 0 ≤ M₀)
    (n : ℕ) [NeZero n] {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hf₁_le : ∀ t ∈ Set.Icc 0 T, |f₁ t| ≤ M₀) (V : ℝ → ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (φ t) ∧ Function.Periodic (φ t) 1)
    (hφ4 : ContinuousOn (fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖)
      (Set.Icc 0 T ×ˢ Set.Icc 0 1))
    (hPDE : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      HasDerivAt (fun τ ↦ φ τ x)
        (-Complex.I * ((f₁ t : ℂ) * (-iteratedDeriv 2 (φ t) x) +
          (f₂ t : ℂ) * ((V x : ℂ) * φ t x))) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    rescaledNorm (fdLaplacianOp n
      (exactPropagator f₁ f₂ (fdLaplacianOp n) (fdPotentialOp V n) t 0 (sampleGrid n (φ 0)))) ≤
      max ((4 / 3 : ℝ) * M₀) 1 *
        ((T + 1) * sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
            (Set.Icc 0 T ×ˢ Set.Icc 0 1)) +
          sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 2 (φ p.1) p.2‖) ''
            (Set.Icc 0 T ×ˢ Set.Icc 0 1))) := by
  let H₁ := fdLaplacianOp n
  let H₂ := fdPotentialOp V n
  let ψt := exactPropagator f₁ f₂ H₁ H₂ t 0 (sampleGrid n (φ 0))
  let S₄ : ℝ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
    (Set.Icc 0 T ×ˢ Set.Icc 0 1))
  let S₂ : ℝ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 2 (φ p.1) p.2‖) ''
    (Set.Icc 0 T ×ˢ Set.Icc 0 1))
  have hS₄_nn : 0 ≤ S₄ := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hS₂_nn : 0 ≤ S₂ := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hbdd4 : BddAbove ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
      (Set.Icc 0 T ×ˢ Set.Icc 0 1)) :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hφ4).bddAbove
  have hbdd2 := bddAbove_iteratedDeriv_two_image hφ hφ4
  let r : ℝ → ℂ := fun x ↦
    ((n : ℂ) ^ 2) * (φ t (x + 1 / (n : ℝ)) - 2 * φ t x + φ t (x - 1 / (n : ℝ))) -
      iteratedDeriv 2 (φ t) x
  have hsplit : H₁ ψt =
      H₁ (ψt - sampleGrid n (φ t)) + (-sampleGrid n r + -sampleGrid n (iteratedDeriv 2 (φ t))) := by
    have hgrid : H₁ (sampleGrid n (φ t)) =
        -sampleGrid n r + -sampleGrid n (iteratedDeriv 2 (φ t)) := by
      ext k
      simp only [H₁, fdLaplacianOp_apply, PiLp.add_apply, PiLp.neg_apply, sampleGrid_apply,
        periodic_eval_add_one (hφ t ht).2 k, periodic_eval_sub_one (hφ t ht).2 k, r]
      ring
    rw [← hgrid, ← map_add, sub_add_cancel]
  have hneg : ∀ v : EuclideanSpace ℂ (ZMod n), rescaledNorm (-v) = rescaledNorm v := fun v ↦ by
    rw [rescaledNorm_apply, rescaledNorm_apply, norm_neg]
  have h1 : rescaledNorm (H₁ (ψt - sampleGrid n (φ t))) ≤ (4 / 3 : ℝ) * M₀ * T * S₄ := by
    have hsp0 := harmonic_space_error hT n hf₁.continuousOn hf₂.continuousOn V hφ hφ4 hPDE ht
    have hsSup_t_le :
        sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) '' (Set.Icc 0 t ×ˢ Set.Icc 0 1)) ≤
          S₄ :=
      Real.sSup_le
        (fun _ ⟨p, hp, h⟩ ↦ h ▸ le_csSup hbdd4 ⟨p, ⟨⟨hp.1.1, hp.1.2.trans ht.2⟩, hp.2⟩, rfl⟩)
        hS₄_nn
    have hsp : rescaledNorm (sampleGrid n (φ t) - ψt) ≤
        (t / (3 * (n : ℝ) ^ 2)) * supNormIcc f₁ T * S₄ :=
      hsp0.trans (mul_le_mul_of_nonneg_left hsSup_t_le
        (mul_nonneg (div_nonneg ht.1 (by positivity)) (supNormIcc_nonneg f₁ T)))
    have hrev : rescaledNorm (ψt - sampleGrid n (φ t)) =
        rescaledNorm (sampleGrid n (φ t) - ψt) := by
      rw [rescaledNorm_apply, rescaledNorm_apply, norm_sub_rev]
    have hf1_sup : supNormIcc f₁ T ≤ M₀ := supNormIcc_le_of_forall hM₀ hf₁_le
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    calc rescaledNorm (H₁ (ψt - sampleGrid n (φ t)))
        ≤ ‖H₁‖ * rescaledNorm (ψt - sampleGrid n (φ t)) := rescaledNorm_op_le H₁ _
      _ ≤ (4 * (n : ℝ) ^ 2) * ((t / (3 * (n : ℝ) ^ 2)) * supNormIcc f₁ T * S₄) := by
          rw [hrev]
          exact mul_le_mul (norm_fdLaplacianOp_le n) hsp (rescaledNorm_nonneg _) (by positivity)
      _ = (4 / 3 : ℝ) * t * supNormIcc f₁ T * S₄ := by field_simp [hn_ne]
      _ ≤ (4 / 3 : ℝ) * T * M₀ * S₄ := by
          have hst := mul_le_mul ht.2 hf1_sup (supNormIcc_nonneg f₁ T) hT
          have hst' := mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 4 / 3)
          have hst'' := mul_le_mul_of_nonneg_right hst' hS₄_nn
          linarith
      _ = (4 / 3 : ℝ) * M₀ * T * S₄ := by ring
  have h2 : rescaledNorm (sampleGrid n r) ≤ (1 / 3 : ℝ) * S₄ := by
    refine rescaledNorm_sampleGrid_le n fun x _ ↦ ?_
    have hsSup_t : sSup ((fun y ↦ ‖iteratedDeriv 4 (φ t) y‖) '' Set.Icc 0 1) ≤ S₄ :=
      Real.sSup_le (fun _ ⟨y, hy, h⟩ ↦ h ▸ le_csSup hbdd4 ⟨(t, y), ⟨ht, hy⟩, rfl⟩) hS₄_nn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast NeZero.pos n)
    calc ‖r x‖
        ≤ (1 / (3 * (n : ℝ) ^ 2)) * sSup ((fun y ↦ ‖iteratedDeriv 4 (φ t) y‖) '' Set.Icc 0 1) :=
          centeredSecondDiff_complex_sub_iteratedDeriv_two_le (hφ t ht).1 (hφ t ht).2 n x
      _ ≤ (1 / 3 : ℝ) * S₄ :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) (by linarith)) hsSup_t
            (Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _) (by positivity)
  have h3 : rescaledNorm (sampleGrid n (iteratedDeriv 2 (φ t))) ≤ S₂ :=
    rescaledNorm_sampleGrid_le n fun x hx ↦ le_csSup hbdd2 ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  have htri : rescaledNorm (H₁ ψt) ≤ (4 / 3 : ℝ) * M₀ * T * S₄ + (1 / 3 : ℝ) * S₄ + S₂ := by
    rw [hsplit]
    have ha := rescaledNorm_add_le (H₁ (ψt - sampleGrid n (φ t)))
      (-sampleGrid n r + -sampleGrid n (iteratedDeriv 2 (φ t)))
    have hb := rescaledNorm_add_le (-sampleGrid n r) (-sampleGrid n (iteratedDeriv 2 (φ t)))
    rw [hneg, hneg] at hb
    linarith
  set K := max ((4 / 3 : ℝ) * M₀) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK2 : (4 / 3 : ℝ) * M₀ ≤ K := le_max_left _ _
  have hterm1 : (4 / 3 : ℝ) * M₀ * T * S₄ ≤ K * (T * S₄) := by
    have := mul_le_mul_of_nonneg_right hK2 (mul_nonneg hT hS₄_nn); linarith
  have hterm2 : (1 / 3 : ℝ) * S₄ ≤ K * S₄ := by nlinarith
  have hterm3 : S₂ ≤ K * S₂ := by nlinarith
  linarith

private lemma harmonic_std2_coeff_sum_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f₁ f₂ : ℝ → ℝ} {H₁ H₂ : E →L[ℂ] E}
    {M₀ M₁ M₂ B₂ C₁ C₂ T : ℝ} {n : ℕ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf1_sup : supNormIcc f₁ T ≤ M₀) (hf2_sup : supNormIcc f₂ T ≤ M₀)
    (hdf1_sup : supNormIcc (deriv f₁) T ≤ M₁) (hdf2_sup : supNormIcc (deriv f₂) T ≤ M₁)
    (hddf1_sup : supNormIcc (iteratedDeriv 2 f₁) T ≤ M₂)
    (hddf2_sup : supNormIcc (iteratedDeriv 2 f₂) T ≤ M₂)
    (hH₁_n : ‖H₁‖ ≤ 4 * (n : ℝ) ^ 2) (hH₂_sq : ‖H₂‖ ≤ B₂ * (n : ℝ) ^ 2)
    (hcomm1_sq : ‖ad H₁ H₂‖ ≤ 3 * C₁ * (n : ℝ) ^ 2)
    (hcomm2_pot_sq : ‖ad H₂ (ad H₁ H₂)‖ ≤ 6 * B₂ * C₁ * (n : ℝ) ^ 2)
    (hcomm2_lap_sq : ‖ad H₁ (ad H₁ H₂)‖ ≤ 5 * C₂ * (n : ℝ) ^ 2) :
    alphaStd2 f₁ f₂ H₁ H₂ T + betaStd2 f₁ f₂ H₁ H₂ T + gammaStd2 f₁ f₂ H₁ H₂ T ≤
      (((7 / 6 : ℝ) * M₂ + (1 / 3 : ℝ) * M₁ * M₀ + (7 / 24 : ℝ) * M₂ * B₂ +
          M₀ * M₁ * C₁ + (5 / 24 : ℝ) * M₀ ^ 3 * C₂ + (1 / 2 : ℝ) * M₀ ^ 3 * B₂ * C₁) +
        ((1 / 16 : ℝ) * M₁ ^ 2 + ((1 / 32 : ℝ) * M₀ * M₂ + (1 / 16 : ℝ) * M₁ ^ 2) * C₁ +
          (5 / 96 : ℝ) * M₀ ^ 2 * M₁ * C₂ + (1 / 8 : ℝ) * M₀ ^ 2 * M₁ * B₂ * C₁) +
        ((1 / 192 : ℝ) * M₁ ^ 2 * M₀ * C₂ + (1 / 80 : ℝ) * M₀ * M₁ ^ 2 * B₂ * C₁)) *
        (n : ℝ) ^ 2 := by
  have hns : ∀ (g : ℝ → ℝ), 0 ≤ supNormIcc g T := fun g ↦ supNormIcc_nonneg g T
  have hα : alphaStd2 f₁ f₂ H₁ H₂ T ≤
      ((7 / 6 : ℝ) * M₂ + (1 / 3 : ℝ) * M₁ * M₀ + (7 / 24 : ℝ) * M₂ * B₂ +
        M₀ * M₁ * C₁ + (5 / 24 : ℝ) * M₀ ^ 3 * C₂ + (1 / 2 : ℝ) * M₀ ^ 3 * B₂ * C₁) *
        (n : ℝ) ^ 2 := by
    rw [alphaStd2_apply]
    have ha : (7 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) T * ‖H₁‖ ≤
        (7 / 6 : ℝ) * M₂ * (n : ℝ) ^ 2 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hddf1_sup (by norm_num : (0 : ℝ) ≤ 7 / 24))
        hH₁_n (norm_nonneg _) (by positivity); linarith only [this]
    have hb : (1 / 12 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc f₂ T * ‖H₁‖ ≤
        (1 / 3 : ℝ) * M₁ * M₀ * (n : ℝ) ^ 2 := by
      have hp := mul_le_mul hdf1_sup hf2_sup (hns _) hM₁
      have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 12))
        hH₁_n (norm_nonneg _) (by positivity); linarith only [this]
    have hc : (7 / 24 : ℝ) * supNormIcc (iteratedDeriv 2 f₂) T * ‖H₂‖ ≤
        (7 / 24 : ℝ) * M₂ * B₂ * (n : ℝ) ^ 2 := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left hddf2_sup (by norm_num : (0 : ℝ) ≤ 7 / 24))
        hH₂_sq (norm_nonneg _) (by positivity); linarith only [this]
    have hd : (1 / 6 : ℝ) * (supNormIcc (deriv f₁) T * supNormIcc f₂ T +
        supNormIcc f₁ T * supNormIcc (deriv f₂) T) * ‖ad H₁ H₂‖ ≤
        M₀ * M₁ * C₁ * (n : ℝ) ^ 2 := by
      have hp1 := mul_le_mul hdf1_sup hf2_sup (hns _) hM₁
      have hp2 := mul_le_mul hf1_sup hdf2_sup (hns _) hM₀
      have hs : supNormIcc (deriv f₁) T * supNormIcc f₂ T +
          supNormIcc f₁ T * supNormIcc (deriv f₂) T ≤ 2 * M₀ * M₁ := by linarith only [hp1, hp2]
      have := mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 6))
        hcomm1_sq (norm_nonneg _) (by positivity); linarith only [this]
    have he : (1 / 24 : ℝ) * supNormIcc f₁ T ^ 2 * supNormIcc f₂ T * ‖ad H₁ (ad H₁ H₂)‖ ≤
        (5 / 24 : ℝ) * M₀ ^ 3 * C₂ * (n : ℝ) ^ 2 := by
      have hp := mul_le_mul (pow_le_pow_left₀ (hns _) hf1_sup 2) hf2_sup (hns _) (by positivity)
      have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 24))
        hcomm2_lap_sq (norm_nonneg _) (by positivity)
      have heq : 1 / 24 * (M₀ ^ 2 * M₀) * (5 * C₂ * (n : ℝ) ^ 2) =
          (5 / 24 : ℝ) * M₀ ^ 3 * C₂ * (n : ℝ) ^ 2 := by ring
      linarith only [this, heq]
    have hf : (1 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T ^ 2 * ‖ad H₂ (ad H₁ H₂)‖ ≤
        (1 / 2 : ℝ) * M₀ ^ 3 * B₂ * C₁ * (n : ℝ) ^ 2 := by
      have hp := mul_le_mul hf1_sup (pow_le_pow_left₀ (hns _) hf2_sup 2) (by positivity) hM₀
      have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 12))
        hcomm2_pot_sq (norm_nonneg _) (by positivity)
      have heq : 1 / 12 * (M₀ * M₀ ^ 2) * (6 * B₂ * C₁ * (n : ℝ) ^ 2) =
          (1 / 2 : ℝ) * M₀ ^ 3 * B₂ * C₁ * (n : ℝ) ^ 2 := by ring
      linarith only [this, heq]
    linarith only [ha, hb, hc, hd, he, hf]
  have hβ : betaStd2 f₁ f₂ H₁ H₂ T ≤
      ((1 / 16 : ℝ) * M₁ ^ 2 + ((1 / 32 : ℝ) * M₀ * M₂ + (1 / 16 : ℝ) * M₁ ^ 2) * C₁ +
        (5 / 96 : ℝ) * M₀ ^ 2 * M₁ * C₂ + (1 / 8 : ℝ) * M₀ ^ 2 * M₁ * B₂ * C₁) *
        (n : ℝ) ^ 2 := by
    rw [betaStd2_apply]
    have ha : (1 / 64 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc (deriv f₂) T * ‖H₁‖ ≤
        (1 / 16 : ℝ) * M₁ ^ 2 * (n : ℝ) ^ 2 := by
      have hp := mul_le_mul hdf1_sup hdf2_sup (hns _) hM₁
      have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 64))
        hH₁_n (norm_nonneg _) (by positivity)
      have heq : 1 / 64 * (M₁ * M₁) * (4 * (n : ℝ) ^ 2) = (1 / 16 : ℝ) * M₁ ^ 2 * (n : ℝ) ^ 2 := by
        ring
      linarith only [this, heq]
    have hb : ((1 / 192 : ℝ) * supNormIcc f₁ T * supNormIcc (iteratedDeriv 2 f₂) T +
        (1 / 192 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) T * supNormIcc f₂ T +
        (1 / 48 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc (deriv f₂) T) * ‖ad H₁ H₂‖ ≤
        ((1 / 32 : ℝ) * M₀ * M₂ + (1 / 16 : ℝ) * M₁ ^ 2) * C₁ * (n : ℝ) ^ 2 := by
      have hp1 := mul_le_mul hf1_sup hddf2_sup (hns _) hM₀
      have hp2 := mul_le_mul hddf1_sup hf2_sup (hns _) hM₂
      have hp3 := mul_le_mul hdf1_sup hdf2_sup (hns _) hM₁
      have hs : (1 / 192 : ℝ) * supNormIcc f₁ T * supNormIcc (iteratedDeriv 2 f₂) T +
          (1 / 192 : ℝ) * supNormIcc (iteratedDeriv 2 f₁) T * supNormIcc f₂ T +
          (1 / 48 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc (deriv f₂) T ≤
          (1 / 96 : ℝ) * M₀ * M₂ + (1 / 48 : ℝ) * M₁ ^ 2 := by
        have heq : M₁ * M₁ = M₁ ^ 2 := by ring
        linarith only [hp1, hp2, hp3, heq]
      have := mul_le_mul hs hcomm1_sq (norm_nonneg _) (by positivity)
      linarith only [this]
    have hc : (1 / 96 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₁) T * supNormIcc f₂ T *
        ‖ad H₁ (ad H₁ H₂)‖ ≤ (5 / 96 : ℝ) * M₀ ^ 2 * M₁ * C₂ * (n : ℝ) ^ 2 := by
      have hp := mul_le_mul (mul_le_mul hf1_sup hdf1_sup (hns _) hM₀) hf2_sup (hns _)
        (by positivity)
      have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 96))
        hcomm2_lap_sq (norm_nonneg _) (by positivity)
      have heq : 1 / 96 * (M₀ * M₁ * M₀) * (5 * C₂ * (n : ℝ) ^ 2) =
          (5 / 96 : ℝ) * M₀ ^ 2 * M₁ * C₂ * (n : ℝ) ^ 2 := by ring
      linarith only [this, heq]
    have hd : (1 / 48 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T * supNormIcc (deriv f₂) T *
        ‖ad H₂ (ad H₁ H₂)‖ ≤ (1 / 8 : ℝ) * M₀ ^ 2 * M₁ * B₂ * C₁ * (n : ℝ) ^ 2 := by
      have hp := mul_le_mul (mul_le_mul hf1_sup hf2_sup (hns _) hM₀) hdf2_sup (hns _)
        (by positivity)
      have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 48))
        hcomm2_pot_sq (norm_nonneg _) (by positivity)
      have heq : 1 / 48 * (M₀ * M₀ * M₁) * (6 * B₂ * C₁ * (n : ℝ) ^ 2) =
          (1 / 8 : ℝ) * M₀ ^ 2 * M₁ * B₂ * C₁ * (n : ℝ) ^ 2 := by ring
      linarith only [this, heq]
    linarith only [ha, hb, hc, hd]
  have hγ : gammaStd2 f₁ f₂ H₁ H₂ T ≤
      ((1 / 192 : ℝ) * M₁ ^ 2 * M₀ * C₂ + (1 / 80 : ℝ) * M₀ * M₁ ^ 2 * B₂ * C₁) *
        (n : ℝ) ^ 2 := by
    rw [gammaStd2_apply]
    have ha : (1 / 960 : ℝ) * supNormIcc (deriv f₁) T ^ 2 * supNormIcc f₂ T *
        ‖ad H₁ (ad H₁ H₂)‖ ≤ (1 / 192 : ℝ) * M₁ ^ 2 * M₀ * C₂ * (n : ℝ) ^ 2 := by
      have hp := mul_le_mul (pow_le_pow_left₀ (hns _) hdf1_sup 2) hf2_sup (hns _) (by positivity)
      have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 960))
        hcomm2_lap_sq (norm_nonneg _) (by positivity); linarith only [this]
    have hb : (1 / 480 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T ^ 2 *
        ‖ad H₂ (ad H₁ H₂)‖ ≤ (1 / 80 : ℝ) * M₀ * M₁ ^ 2 * B₂ * C₁ * (n : ℝ) ^ 2 := by
      have hp := mul_le_mul hf1_sup (pow_le_pow_left₀ (hns _) hdf2_sup 2) (by positivity) hM₀
      have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 480))
        hcomm2_pot_sq (norm_nonneg _) (by positivity); linarith only [this]
    linarith only [ha, hb]
  linarith only [hα, hβ, hγ]

/-- **Time-discretization operator-norm error bounds (, Part 1)**:
for globally bounded `C²` controls `f₁, f₂` and 1-periodic `C⁴` potential `V`, there exist
constants `C > 0` and `h₀ > 0` independent of `T, L, H₁, n` such that whenever `T ≥ 0`, `n ≥ 1`,
`L ≥ 1`, and `T / L ≤ h₀`, all four operator-norm error bounds hold with the exact `n`-scalings
`n² T² / L`, `n T² / L`, `n² T³ / L²`, `n² T³ / L²`. -/
theorem harmonic_time_error_operator {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) {M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf₀ : ∀ t, |f₁ t| + |f₂ t| ≤ M₀)
    (hf₁' : ∀ t, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁)
    (hf₂'' : ∀ t, |iteratedDeriv 2 f₁ t| ≤ M₂ ∧ |iteratedDeriv 2 f₂ t| ≤ M₂)
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hV : ContDiff ℝ 4 V) :
    ∃ C > 0, ∃ h₀ > 0,
      ∀ {T : ℝ}, 0 ≤ T → ∀ (n : ℕ) [NeZero n], ∀ {L : ℕ}, 0 < L → T / (L : ℝ) ≤ h₀ →
        let H₁ := fdLaplacianOp n
        let H₂ := fdPotentialOp V n
        ‖discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
          C * ((n : ℝ) ^ 2 * T ^ 2 / (L : ℝ)) ∧
        ‖discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
          C * ((n : ℝ) * T ^ 2 / (L : ℝ)) ∧
        ‖discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
          C * ((n : ℝ) ^ 2 * T ^ 3 / (L : ℝ) ^ 2) ∧
        ‖discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
          C * ((n : ℝ) ^ 2 * T ^ 3 / (L : ℝ) ^ 2) := by
  set B₂ := supNormIcc V 1
  set C₁ := fdCommConst₁ V
  set C₂ := fdCommConst₂ V
  have hB₂ : 0 ≤ B₂ := supNormIcc_nonneg V 1
  have hC₁ : 0 ≤ C₁ := fdCommConst₁_nonneg V
  have hC₂ : 0 ≤ C₂ := fdCommConst₂_nonneg V
  let A_s1 := 2 * M₁ + (1 / 2 : ℝ) * M₁ * B₂ + (3 / 2 : ℝ) * M₀ ^ 2 * C₁ +
    (1 / 2 : ℝ) * M₀ * M₁ * C₁
  let A_g1 := (3 / 2 : ℝ) * M₀ ^ 2 * C₁
  let A_s2 := ((7 / 6 : ℝ) * M₂ + (1 / 3 : ℝ) * M₁ * M₀ + (7 / 24 : ℝ) * M₂ * B₂ +
      M₀ * M₁ * C₁ + (5 / 24 : ℝ) * M₀ ^ 3 * C₂ + (1 / 2 : ℝ) * M₀ ^ 3 * B₂ * C₁) +
    ((1 / 16 : ℝ) * M₁ ^ 2 + ((1 / 32 : ℝ) * M₀ * M₂ + (1 / 16 : ℝ) * M₁ ^ 2) * C₁ +
      (5 / 96 : ℝ) * M₀ ^ 2 * M₁ * C₂ + (1 / 8 : ℝ) * M₀ ^ 2 * M₁ * B₂ * C₁) +
    ((1 / 192 : ℝ) * M₁ ^ 2 * M₀ * C₂ + (1 / 80 : ℝ) * M₀ * M₁ ^ 2 * B₂ * C₁)
  let A_g2 := (25 / 8 : ℝ) * M₀ * M₁ * C₁ + (15 / 8 : ℝ) * M₀ ^ 3 * C₂ +
    (1 / 2 : ℝ) * M₀ ^ 3 * B₂ * C₁
  let C := max (max A_s1 A_g1) (max A_s2 A_g2) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, 1, one_pos, fun {T} hT n _ {L} hL hstep ↦ ?_⟩
  intro H₁ H₂
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hh_nn : 0 ≤ T / (L : ℝ) := div_nonneg hT hL_pos.le
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1_le_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := hn1.trans hn_le_sq
  have hf1_sup : supNormIcc f₁ T ≤ M₀ := supNormIcc_le_of_forall hM₀ fun t _ ↦ by
    linarith [hf₀ t, abs_nonneg (f₂ t)]
  have hf2_sup : supNormIcc f₂ T ≤ M₀ := supNormIcc_le_of_forall hM₀ fun t _ ↦ by
    linarith [hf₀ t, abs_nonneg (f₁ t)]
  have hdf1_sup : supNormIcc (deriv f₁) T ≤ M₁ := supNormIcc_le_of_forall hM₁ fun t _ ↦ (hf₁' t).1
  have hdf2_sup : supNormIcc (deriv f₂) T ≤ M₁ := supNormIcc_le_of_forall hM₁ fun t _ ↦ (hf₁' t).2
  have hddf1_sup : supNormIcc (iteratedDeriv 2 f₁) T ≤ M₂ :=
    supNormIcc_le_of_forall hM₂ fun t _ ↦ (hf₂'' t).1
  have hddf2_sup : supNormIcc (iteratedDeriv 2 f₂) T ≤ M₂ :=
    supNormIcc_le_of_forall hM₂ fun t _ ↦ (hf₂'' t).2
  have hH₁_n : ‖H₁‖ ≤ 4 * (n : ℝ) ^ 2 := norm_fdLaplacianOp_le n
  have hH₂_n : ‖H₂‖ ≤ B₂ := norm_fdPotentialOp_le V n hV.continuous
  have hH₂_sq : ‖H₂‖ ≤ B₂ * (n : ℝ) ^ 2 := hH₂_n.trans (le_mul_of_one_le_right hB₂ h1_le_sq)
  have hV2 : ContDiff ℝ 2 V := hV.of_le (by decide)
  have hcomm1_n : ‖ad H₁ H₂‖ ≤ 3 * C₁ * (n : ℝ) :=
    norm_ad_fdLaplacianOp_fdPotentialOp_op_le n hper hV2
  have hcomm1_sq : ‖ad H₁ H₂‖ ≤ 3 * C₁ * (n : ℝ) ^ 2 :=
    hcomm1_n.trans (mul_le_mul_of_nonneg_left hn_le_sq (by positivity))
  have hcomm2_pot_n : ‖ad H₂ (ad H₁ H₂)‖ ≤ 6 * B₂ * C₁ * (n : ℝ) :=
    norm_ad_fdPotentialOp_comm_op_le n hper hV2
  have hcomm2_pot_sq : ‖ad H₂ (ad H₁ H₂)‖ ≤ 6 * B₂ * C₁ * (n : ℝ) ^ 2 :=
    hcomm2_pot_n.trans (mul_le_mul_of_nonneg_left hn_le_sq (by positivity))
  have hcomm2_lap_sq : ‖ad H₁ (ad H₁ H₂)‖ ≤ 5 * C₂ * (n : ℝ) ^ 2 :=
    norm_ad_fdLaplacianOp_sq_fdPotentialOp_op_le n hper hV
  have hns : ∀ (g : ℝ → ℝ), 0 ≤ supNormIcc g T := fun g ↦ supNormIcc_nonneg g T
  have hob := operator_norm_bound hf₁ hf₂ (isSelfAdjoint_fdLaplacianOp n)
    (isSelfAdjoint_fdPotentialOp V n) hT hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hα : alphaStd1 f₁ f₂ H₁ H₂ T ≤
        (2 * M₁ + (1 / 2 : ℝ) * M₁ * B₂ + (3 / 2 : ℝ) * M₀ ^ 2 * C₁) * (n : ℝ) ^ 2 := by
      rw [alphaStd1_apply]
      have ha : (1 / 2 : ℝ) * supNormIcc (deriv f₁) T * ‖H₁‖ ≤ 2 * M₁ * (n : ℝ) ^ 2 := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hdf1_sup (by norm_num : (0 : ℝ) ≤ 1 / 2))
          hH₁_n (norm_nonneg _) (by positivity); linarith only [this]
      have hb : (1 / 2 : ℝ) * supNormIcc (deriv f₂) T * ‖H₂‖ ≤
          (1 / 2 : ℝ) * M₁ * B₂ * (n : ℝ) ^ 2 := by
        have := mul_le_mul (mul_le_mul_of_nonneg_left hdf2_sup (by norm_num : (0 : ℝ) ≤ 1 / 2))
          hH₂_sq (norm_nonneg _) (by positivity); linarith only [this]
      have hc : (1 / 2 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T * ‖ad H₁ H₂‖ ≤
          (3 / 2 : ℝ) * M₀ ^ 2 * C₁ * (n : ℝ) ^ 2 := by
        have hp := mul_le_mul hf1_sup hf2_sup (hns _) hM₀
        have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2))
          hcomm1_sq (norm_nonneg _) (by positivity)
        have heq : 1 / 2 * (M₀ * M₀) * (3 * C₁ * (n : ℝ) ^ 2) =
            (3 / 2 : ℝ) * M₀ ^ 2 * C₁ * (n : ℝ) ^ 2 := by ring
        linarith only [this, heq]
      linarith only [ha, hb, hc]
    have hβ : betaStd1 f₁ f₂ H₁ H₂ T ≤ (1 / 2 : ℝ) * M₀ * M₁ * C₁ * (n : ℝ) ^ 2 := by
      rw [betaStd1_apply]
      have hp := mul_le_mul hf1_sup hdf2_sup (hns _) hM₀
      have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 6))
        hcomm1_sq (norm_nonneg _) (by positivity)
      linarith only [this]
    have h3 : T ^ 3 / (L : ℝ) ^ 2 ≤ T ^ 2 / (L : ℝ) := by
      have heq : T ^ 3 / (L : ℝ) ^ 2 = (T / (L : ℝ)) * (T ^ 2 / (L : ℝ)) := by ring
      rw [heq]; exact mul_le_of_le_one_left (by positivity) hstep
    have hA_le : A_s1 ≤ C := by
      have := le_max_left A_s1 A_g1
      have := le_max_left (max A_s1 A_g1) (max A_s2 A_g2); linarith
    refine hob.1.trans ?_
    calc alphaStd1 f₁ f₂ H₁ H₂ T * (T ^ 2 / (L : ℝ)) +
          betaStd1 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2)
        ≤ alphaStd1 f₁ f₂ H₁ H₂ T * (T ^ 2 / (L : ℝ)) +
            betaStd1 f₁ f₂ H₁ H₂ T * (T ^ 2 / (L : ℝ)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 (betaStd1_nonneg f₁ f₂ H₁ H₂ T))
      _ ≤ A_s1 * (n : ℝ) ^ 2 * (T ^ 2 / (L : ℝ)) := by
          have hs : alphaStd1 f₁ f₂ H₁ H₂ T + betaStd1 f₁ f₂ H₁ H₂ T ≤ A_s1 * (n : ℝ) ^ 2 := by
            dsimp [A_s1]; linarith only [hα, hβ]
          have := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ T ^ 2 / (L : ℝ))
          linarith only [this]
      _ ≤ C * ((n : ℝ) ^ 2 * T ^ 2 / (L : ℝ)) := by
          have heq : A_s1 * (n : ℝ) ^ 2 * (T ^ 2 / (L : ℝ)) =
              A_s1 * ((n : ℝ) ^ 2 * T ^ 2 / (L : ℝ)) := by ring
          rw [heq]; exact mul_le_mul_of_nonneg_right hA_le (by positivity)
  · have hα : alphaGen1 f₁ f₂ H₁ H₂ T ≤ A_g1 * (n : ℝ) := by
      rw [alphaGen1_apply]
      have hp := mul_le_mul hf1_sup hf2_sup (hns _) hM₀
      have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2))
        hcomm1_n (norm_nonneg _) (by positivity)
      have heq : 1 / 2 * (M₀ * M₀) * (3 * C₁ * (n : ℝ)) = A_g1 * (n : ℝ) := by dsimp [A_g1]; ring
      linarith only [this, heq]
    have hA_le : A_g1 ≤ C := by
      have := le_max_right A_s1 A_g1
      have := le_max_left (max A_s1 A_g1) (max A_s2 A_g2); linarith
    refine hob.2.1.trans ?_
    calc alphaGen1 f₁ f₂ H₁ H₂ T * (T ^ 2 / (L : ℝ))
        ≤ (A_g1 * (n : ℝ)) * (T ^ 2 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hα (by positivity)
      _ = A_g1 * ((n : ℝ) * T ^ 2 / (L : ℝ)) := by ring
      _ ≤ C * ((n : ℝ) * T ^ 2 / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)
  · have hsum := harmonic_std2_coeff_sum_le hM₀ hM₁ hM₂ hf1_sup hf2_sup hdf1_sup
      hdf2_sup hddf1_sup hddf2_sup hH₁_n hH₂_sq hcomm1_sq hcomm2_pot_sq hcomm2_lap_sq
    have h4 : T ^ 4 / (L : ℝ) ^ 3 ≤ T ^ 3 / (L : ℝ) ^ 2 := by
      have heq : T ^ 4 / (L : ℝ) ^ 3 = (T / (L : ℝ)) * (T ^ 3 / (L : ℝ) ^ 2) := by ring
      rw [heq]; exact mul_le_of_le_one_left (by positivity) hstep
    have h5 : T ^ 5 / (L : ℝ) ^ 4 ≤ T ^ 3 / (L : ℝ) ^ 2 := by
      have heq : T ^ 5 / (L : ℝ) ^ 4 = (T / (L : ℝ)) ^ 2 * (T ^ 3 / (L : ℝ) ^ 2) := by ring
      have hsq : (T / (L : ℝ)) ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hh_nn hstep 2
      rw [heq]; exact mul_le_of_le_one_left (by positivity) hsq
    have hA_le : A_s2 ≤ C := by
      have := le_max_left A_s2 A_g2
      have := le_max_right (max A_s1 A_g1) (max A_s2 A_g2); linarith
    refine hob.2.2.1.trans ?_
    calc alphaStd2 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2) +
            betaStd2 f₁ f₂ H₁ H₂ T * (T ^ 4 / (L : ℝ) ^ 3) +
            gammaStd2 f₁ f₂ H₁ H₂ T * (T ^ 5 / (L : ℝ) ^ 4)
        ≤ alphaStd2 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2) +
            betaStd2 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2) +
            gammaStd2 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2) :=
          add_le_add (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left h4 (betaStd2_nonneg f₁ f₂ H₁ H₂ T)))
            (mul_le_mul_of_nonneg_left h5 (gammaStd2_nonneg f₁ f₂ H₁ H₂ T))
      _ = (alphaStd2 f₁ f₂ H₁ H₂ T + betaStd2 f₁ f₂ H₁ H₂ T + gammaStd2 f₁ f₂ H₁ H₂ T) *
            (T ^ 3 / (L : ℝ) ^ 2) := by ring
      _ ≤ (A_s2 * (n : ℝ) ^ 2) * (T ^ 3 / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = A_s2 * ((n : ℝ) ^ 2 * T ^ 3 / (L : ℝ) ^ 2) := by ring
      _ ≤ C * ((n : ℝ) ^ 2 * T ^ 3 / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)
  · have hα : alphaGen2 f₁ f₂ H₁ H₂ T ≤ A_g2 * (n : ℝ) ^ 2 := by
      rw [alphaGen2_apply, norm_ad_symm H₁ H₂]
      have ha : ((7 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T +
          (11 / 24 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc f₂ T) * ‖ad H₁ H₂‖ ≤
          (25 / 8 : ℝ) * M₀ * M₁ * C₁ * (n : ℝ) ^ 2 := by
        have hp1 := mul_le_mul hf1_sup hdf2_sup (hns _) hM₀
        have hp2 := mul_le_mul hdf1_sup hf2_sup (hns _) hM₁
        have hs : (7 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc (deriv f₂) T +
            (11 / 24 : ℝ) * supNormIcc (deriv f₁) T * supNormIcc f₂ T ≤
              (25 / 24 : ℝ) * M₀ * M₁ := by
          linarith only [hp1, hp2]
        have := mul_le_mul hs hcomm1_sq (norm_nonneg _) (by positivity); linarith only [this]
      have hb : (3 / 8 : ℝ) * supNormIcc f₁ T ^ 2 * supNormIcc f₂ T * ‖ad H₁ (ad H₁ H₂)‖ ≤
          (15 / 8 : ℝ) * M₀ ^ 3 * C₂ * (n : ℝ) ^ 2 := by
        have hp := mul_le_mul (pow_le_pow_left₀ (hns _) hf1_sup 2) hf2_sup (hns _) (by positivity)
        have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 3 / 8))
          hcomm2_lap_sq (norm_nonneg _) (by positivity)
        have heq : 3 / 8 * (M₀ ^ 2 * M₀) * (5 * C₂ * (n : ℝ) ^ 2) =
            (15 / 8 : ℝ) * M₀ ^ 3 * C₂ * (n : ℝ) ^ 2 := by ring
        linarith only [this, heq]
      have hc : (1 / 12 : ℝ) * supNormIcc f₁ T * supNormIcc f₂ T ^ 2 * ‖ad H₂ (ad H₁ H₂)‖ ≤
          (1 / 2 : ℝ) * M₀ ^ 3 * B₂ * C₁ * (n : ℝ) ^ 2 := by
        have hp := mul_le_mul hf1_sup (pow_le_pow_left₀ (hns _) hf2_sup 2) (by positivity) hM₀
        have := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 12))
          hcomm2_pot_sq (norm_nonneg _) (by positivity)
        have heq : 1 / 12 * (M₀ * M₀ ^ 2) * (6 * B₂ * C₁ * (n : ℝ) ^ 2) =
            (1 / 2 : ℝ) * M₀ ^ 3 * B₂ * C₁ * (n : ℝ) ^ 2 := by ring
        linarith only [this, heq]
      dsimp [A_g2]; linarith only [ha, hb, hc]
    have hA_le : A_g2 ≤ C := by
      have := le_max_right A_s2 A_g2
      have := le_max_right (max A_s1 A_g1) (max A_s2 A_g2); linarith
    refine hob.2.2.2.trans ?_
    calc alphaGen2 f₁ f₂ H₁ H₂ T * (T ^ 3 / (L : ℝ) ^ 2)
        ≤ (A_g2 * (n : ℝ) ^ 2) * (T ^ 3 / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hα (by positivity)
      _ = A_g2 * ((n : ℝ) ^ 2 * T ^ 3 / (L : ℝ) ^ 2) := by ring
      _ ≤ C * ((n : ℝ) ^ 2 * T ^ 3 / (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)

/-- **Time-discretization vector-norm error bounds (, Part 2)**:
for globally bounded `C²` controls `f₁, f₂` and 1-periodic `C⁴` potential `V`, there exist
constants `C > 0` and `h₀ > 0` independent of `T, L, H₁, n, ψ, φ` such that whenever `T ≥ 0`,
`n ≥ 1`, `L ≥ 1`, `T / L ≤ h₀`, and `φ` solves the continuous 1-periodic Schrödinger PDE on
`[0, T] × [0, 1]`, all four `n`-independent rescaled-2-norm bounds hold. -/
theorem harmonic_time_error_vector {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) {M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf₀ : ∀ t, |f₁ t| + |f₂ t| ≤ M₀)
    (hf₁' : ∀ t, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁)
    (hf₂'' : ∀ t, |iteratedDeriv 2 f₁ t| ≤ M₂ ∧ |iteratedDeriv 2 f₂ t| ≤ M₂)
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hV : ContDiff ℝ 4 V) :
    ∃ C > 0, ∃ h₀ > 0,
      ∀ {T : ℝ}, 0 ≤ T → ∀ (n : ℕ) [NeZero n], ∀ {L : ℕ}, 0 < L → T / (L : ℝ) ≤ h₀ →
        ∀ {φ : ℝ → ℝ → ℂ},
          (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (φ t) ∧ Function.Periodic (φ t) 1) →
          ContinuousOn (fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖)
            (Set.Icc 0 T ×ˢ Set.Icc 0 1) →
          (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
            HasDerivAt (fun τ ↦ φ τ x)
              (-Complex.I * ((f₁ t : ℂ) * (-iteratedDeriv 2 (φ t) x) +
                (f₂ t : ℂ) * ((V x : ℂ) * φ t x))) t) →
          let H₁ := fdLaplacianOp n
          let H₂ := fdPotentialOp V n
          let ψ₀ := sampleGrid n (φ 0)
          let ψT := exactPropagator f₁ f₂ H₁ H₂ T 0 ψ₀
          let S₄ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
            (Set.Icc 0 T ×ˢ Set.Icc 0 1))
          let S₂ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 2 (φ p.1) p.2‖) ''
            (Set.Icc 0 T ×ˢ Set.Icc 0 1))
          let S₀ := sSup ((fun y : ℝ ↦ ‖φ 0 y‖) '' Set.Icc 0 1)
          rescaledNorm (discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 2 / (L : ℝ)) * ((T + 1) * S₄ + S₂ + S₀) ∧
          rescaledNorm (discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 2 / (L : ℝ)) *
              (Real.sqrt ((T + 1) * S₄ + S₂) * Real.sqrt S₀ + S₀) ∧
          rescaledNorm (discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 3 / (L : ℝ) ^ 2) * ((T + 1) * S₄ + S₂ + S₀) ∧
          rescaledNorm (discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 3 / (L : ℝ) ^ 2) * ((T + 1) * S₄ + S₂ + S₀) := by
  set B₂ := supNormIcc V 1
  set C₁ := fdCommConst₁ V
  set C₂ := fdCommConst₂ V
  have hB₂ : 0 ≤ B₂ := supNormIcc_nonneg V 1
  have hC₁ : 0 ≤ C₁ := fdCommConst₁_nonneg V
  have hC₂ : 0 ≤ C₂ := fdCommConst₂_nonneg V
  obtain ⟨C_vec, hC_vec_pos, hglob⟩ :=
    rescaledNorm_global_error_uniform.{0} M₀ M₁ M₂ C₁ C₂ B₂ hM₀ hM₁ hM₂ hC₁ hC₂ hB₂
  set K := max ((4 / 3 : ℝ) * M₀) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  let h₀ : ℝ := 1 / (2 * (M₀ * (C₁ + B₂) + 1))
  have hh₀_pos : 0 < h₀ := by positivity
  refine ⟨C_vec * K, by positivity, h₀, hh₀_pos,
    fun {T} hT n _ {L} hL hstep {φ} hφ hφ4 hPDE ↦ ?_⟩
  intro H₁ H₂ ψ₀ ψT S₄ S₂ S₀
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsmall : (T / (L : ℝ)) * M₀ * (C₁ + B₂) ≤ 1 / 2 := by
    have h1 : (T / (L : ℝ)) * (M₀ * (C₁ + B₂)) ≤ h₀ * (M₀ * (C₁ + B₂)) :=
      mul_le_mul_of_nonneg_right hstep (by positivity)
    have h2 : h₀ * (M₀ * (C₁ + B₂)) ≤ 1 / 2 := by
      dsimp [h₀]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    linarith
  obtain ⟨hs1, hg1, hs2, hg2⟩ := hglob (hasCommutatorBound_fd n hper hV)
    (isSelfAdjoint_fdPotentialOp V n) (norm_fdPotentialOp_le V n hV.continuous) hf₁ hf₂
    hT hL hsmall (fun t _ ↦ hf₀ t) (fun t _ ↦ hf₁' t) (fun t _ ↦ hf₂'' t) ψ₀
  have hS₄_nn : 0 ≤ S₄ := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hS₂_nn : 0 ≤ S₂ := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hS₀_nn : 0 ≤ S₀ := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hbdd0 : BddAbove ((fun y : ℝ ↦ ‖φ 0 y‖) '' Set.Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn
      (hφ 0 ⟨le_rfl, hT⟩).1.continuous.norm.continuousOn).bddAbove
  have hψ₀_le : rescaledNorm ψ₀ ≤ S₀ :=
    rescaledNorm_sampleGrid_le n fun x hx ↦ le_csSup hbdd0 ⟨x, hx, rfl⟩
  have hf1_le : ∀ t ∈ Set.Icc 0 T, |f₁ t| ≤ M₀ := fun t _ ↦ by
    linarith [hf₀ t, abs_nonneg (f₂ t)]
  have hH1_pt : ∀ t ∈ Set.Icc 0 T,
      rescaledNorm (H₁ (exactPropagator f₁ f₂ H₁ H₂ t 0 ψ₀)) ≤ K * ((T + 1) * S₄ + S₂) :=
    fun t ht ↦ rescaledNorm_fdLaplacianOp_exact_le hT hM₀ n hf₁.continuous hf₂.continuous
      hf1_le V hφ hφ4 hPDE ht
  have hH1_sup : supNormIcc (fun t ↦ rescaledNorm (H₁ (exactPropagator f₁ f₂ H₁ H₂ t 0 ψ₀))) T ≤
      K * ((T + 1) * S₄ + S₂) :=
    supNormIcc_le_of_forall (by positivity) fun t ht ↦ by
      rw [abs_of_nonneg (rescaledNorm_nonneg _)]; exact hH1_pt t ht
  have hsqrt_K_le : Real.sqrt K ≤ K := by
    have : Real.sqrt K ≤ Real.sqrt (K ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hK_pos.le] at this
  have hsqrt_sup : supNormIcc
      (fun t ↦ Real.sqrt (rescaledNorm ψ₀ * rescaledNorm (H₁ (exactPropagator f₁ f₂ H₁ H₂ t 0 ψ₀))))
      T ≤ K * (Real.sqrt ((T + 1) * S₄ + S₂) * Real.sqrt S₀) :=
    supNormIcc_le_of_forall (by positivity) fun t ht ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (rescaledNorm ψ₀ * rescaledNorm (H₁ (exactPropagator f₁ f₂ H₁ H₂ t 0 ψ₀)))
          ≤ Real.sqrt (S₀ * (K * ((T + 1) * S₄ + S₂))) :=
            Real.sqrt_le_sqrt (mul_le_mul hψ₀_le (hH1_pt t ht) (rescaledNorm_nonneg _) hS₀_nn)
        _ = Real.sqrt K * (Real.sqrt ((T + 1) * S₄ + S₂) * Real.sqrt S₀) := by
            rw [show S₀ * (K * ((T + 1) * S₄ + S₂)) = K * (((T + 1) * S₄ + S₂) * S₀) by ring,
              Real.sqrt_mul hK_pos.le, Real.sqrt_mul (by positivity)]
        _ ≤ K * (Real.sqrt ((T + 1) * S₄ + S₂) * Real.sqrt S₀) :=
            mul_le_mul_of_nonneg_right hsqrt_K_le (by positivity)
  have hsum_le : supNormIcc (fun t ↦ rescaledNorm (H₁ (exactPropagator f₁ f₂ H₁ H₂ t 0 ψ₀))) T +
      rescaledNorm ψ₀ ≤ K * ((T + 1) * S₄ + S₂ + S₀) := by
    have hS0K : S₀ ≤ K * S₀ := by nlinarith
    linarith
  have hsum_g1 : supNormIcc
      (fun t ↦ Real.sqrt (rescaledNorm ψ₀ * rescaledNorm (H₁ (exactPropagator f₁ f₂ H₁ H₂ t 0 ψ₀))))
      T + rescaledNorm ψ₀ ≤ K * (Real.sqrt ((T + 1) * S₄ + S₂) * Real.sqrt S₀ + S₀) := by
    have hS0K : S₀ ≤ K * S₀ := by nlinarith
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hs1.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring))
  · exact hg1.trans ((mul_le_mul_of_nonneg_left hsum_g1 (by positivity)).trans_eq (by ring))
  · exact hs2.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring))
  · exact hg2.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring))

/-- **Combined time-discretization error bounds (, Parts 1 & 2)**:
exists a single constant `C > 0` and step-size threshold `h₀ > 0`, independent of
`T, L, H₁, n, ψ, φ`, satisfying both the operator-norm (Part 1) and rescaled-vector-norm (Part 2)
error bounds simultaneously. -/
theorem harmonic_time_error {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 2 f₁)
    (hf₂ : ContDiff ℝ 2 f₂) {M₀ M₁ M₂ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf₀ : ∀ t, |f₁ t| + |f₂ t| ≤ M₀)
    (hf₁' : ∀ t, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁)
    (hf₂'' : ∀ t, |iteratedDeriv 2 f₁ t| ≤ M₂ ∧ |iteratedDeriv 2 f₂ t| ≤ M₂)
    {V : ℝ → ℝ} (hper : Function.Periodic V 1) (hV : ContDiff ℝ 4 V) :
    ∃ C > 0, ∃ h₀ > 0,
      ∀ {T : ℝ}, 0 ≤ T → ∀ (n : ℕ) [NeZero n], ∀ {L : ℕ}, 0 < L → T / (L : ℝ) ≤ h₀ →
        let H₁ := fdLaplacianOp n
        let H₂ := fdPotentialOp V n
        (‖discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
            C * ((n : ℝ) ^ 2 * T ^ 2 / (L : ℝ)) ∧
          ‖discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
            C * ((n : ℝ) * T ^ 2 / (L : ℝ)) ∧
          ‖discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
            C * ((n : ℝ) ^ 2 * T ^ 3 / (L : ℝ) ^ 2) ∧
          ‖discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T - exactPropagator f₁ f₂ H₁ H₂ T 0‖ ≤
            C * ((n : ℝ) ^ 2 * T ^ 3 / (L : ℝ) ^ 2)) ∧
        (∀ {φ : ℝ → ℝ → ℂ},
          (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 4 (φ t) ∧ Function.Periodic (φ t) 1) →
          ContinuousOn (fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖)
            (Set.Icc 0 T ×ˢ Set.Icc 0 1) →
          (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
            HasDerivAt (fun τ ↦ φ τ x)
              (-Complex.I * ((f₁ t : ℂ) * (-iteratedDeriv 2 (φ t) x) +
                (f₂ t : ℂ) * ((V x : ℂ) * φ t x))) t) →
          let ψ₀ := sampleGrid n (φ 0)
          let ψT := exactPropagator f₁ f₂ H₁ H₂ T 0 ψ₀
          let S₄ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
            (Set.Icc 0 T ×ˢ Set.Icc 0 1))
          let S₂ := sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 2 (φ p.1) p.2‖) ''
            (Set.Icc 0 T ×ˢ Set.Icc 0 1))
          let S₀ := sSup ((fun y : ℝ ↦ ‖φ 0 y‖) '' Set.Icc 0 1)
          rescaledNorm (discretePropagator (stdTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 2 / (L : ℝ)) * ((T + 1) * S₄ + S₂ + S₀) ∧
          rescaledNorm (discretePropagator (genTrotter1 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 2 / (L : ℝ)) *
              (Real.sqrt ((T + 1) * S₄ + S₂) * Real.sqrt S₀ + S₀) ∧
          rescaledNorm (discretePropagator (stdTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 3 / (L : ℝ) ^ 2) * ((T + 1) * S₄ + S₂ + S₀) ∧
          rescaledNorm (discretePropagator (genTrotter2 f₁ f₂ H₁ H₂) L T ψ₀ - ψT) ≤
            C * (T ^ 3 / (L : ℝ) ^ 2) * ((T + 1) * S₄ + S₂ + S₀)) := by
  obtain ⟨C₁, hC₁, h₁, hh₁, hop⟩ :=
    harmonic_time_error_operator hf₁ hf₂ hM₀ hM₁ hM₂ hf₀ hf₁' hf₂'' hper hV
  obtain ⟨C₂, hC₂, h₂, hh₂, hvec⟩ :=
    harmonic_time_error_vector hf₁ hf₂ hM₀ hM₁ hM₂ hf₀ hf₁' hf₂'' hper hV
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), min h₁ h₂, lt_min hh₁ hh₂,
    fun {T} hT n _ {L} hL hstep ↦ ?_⟩
  have h1 := hop hT n hL (hstep.trans (min_le_left _ _))
  refine ⟨⟨h1.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      h1.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      h1.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      h1.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩,
    fun {φ} hφ hφ4 hPDE ↦ ?_⟩
  have h2 := hvec hT n hL (hstep.trans (min_le_right _ _)) hφ hφ4 hPDE
  have hS₄ : 0 ≤ sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 4 (φ p.1) p.2‖) ''
      (Set.Icc 0 T ×ˢ Set.Icc 0 1)) := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hS₂ : 0 ≤ sSup ((fun p : ℝ × ℝ ↦ ‖iteratedDeriv 2 (φ p.1) p.2‖) ''
      (Set.Icc 0 T ×ˢ Set.Icc 0 1)) := Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  have hS₀ : 0 ≤ sSup ((fun y : ℝ ↦ ‖φ 0 y‖) '' Set.Icc 0 1) :=
    Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ norm_nonneg _
  exact ⟨h2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)),
    h2.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)),
    h2.2.2.1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)),
    h2.2.2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))⟩

end HarmonicTimeError

end Papers.arxiv_2012_13105
