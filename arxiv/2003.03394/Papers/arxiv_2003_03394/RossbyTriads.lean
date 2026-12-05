module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ikram Ullah, Umar Hayat, Miguel D.
   Bustamante, "Image Encryption Using Elliptic Curves and Rossby/Drift Wave Triads",
   arXiv:2003.03394 (v1), https://arxiv.org/abs/2003.03394v1, DOI:
   https://doi.org/10.3390/e22040454. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_03394.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Barotropic Vorticity Rossby Waves, Resonant Triads, and Rational Parameterizations

Exact PDE solutions for harmonic Rossby waves of the barotropic vorticity /
Charney–Hasegawa–Mima equation, structural properties of resonant and quasi-resonant wavevector
triads, bijectivity of the rational elliptic-surface transformation, and algebraic resonance of
the two-parameter rational triad parameterizations, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2003_03394.rossbyDispersion_zero_neg_one`,
  `Papers.arxiv_2003_03394.rossbyWave_isTwoPiDoublyPeriodic`,
  `Papers.arxiv_2003_03394.spatialLaplacian_rossbyWave`,
  `Papers.arxiv_2003_03394.jacobianVorticity_rossbyWave_eq_zero`,
  `Papers.arxiv_2003_03394.linearizedCHMOp_rossbyWave_eq_zero`,
  `Papers.arxiv_2003_03394.chmEquationOp_rossbyWave_eq_zero`,
  `Papers.arxiv_2003_03394.chmEquationOp_rossbyWave_eq_zero_of_nonneg`: exact harmonic Rossby
  wave solutions of both the linearized and full nonlinear Charney–Hasegawa–Mima PDE with double
  $2\pi$-periodicity.
- `Papers.arxiv_2003_03394.WaveTriad.IsResonant.isQuasiResonant`,
  `Papers.arxiv_2003_03394.WaveTriad.InStrictBox.isNonzeroModes`,
  `Papers.arxiv_2003_03394.WaveTriad.InStrictBox.inClosedBox`: inclusion of resonant triads in
  quasi-resonant triads and box-bound properties.
- `Papers.arxiv_2003_03394.waveRatiosOfXYD_xydOfWaveVectors`,
  `Papers.arxiv_2003_03394.xydOfWaveVectors_waveRatiosOfXYD`,
  `Papers.arxiv_2003_03394.waveRatiosXYDEquivRat`: mutual inverse identities over arbitrary
  fields and exact bijection over $\mathbb{Q}$ between non-collinear normalized wavevector ratios
  and non-degenerate elliptic-surface coordinates $(X, Y, D)$.
- `Papers.arxiv_2003_03394.koppRatios_resonance`,
  `Papers.arxiv_2003_03394.hayatRatios_resonance`: exact rational triad resonance identities for
  the $(t, u)$ and $(a, b)$ two-parameter maps.
- `Papers.arxiv_2003_03394.koppResonantExample`,
  `Papers.arxiv_2003_03394.xydOfWaveVectorsPrinted_not_inverse_counterexample`,
  `Papers.arxiv_2003_03394.hayatRatiosPrinted_not_resonant_counterexample`: integer resonant
  triad witness and formal counterexamples to the as-printed sign and rational-fraction formulas.

## Source correspondence

- Barotropic vorticity / Charney–Hasegawa–Mima PDE and Rossby harmonic wave
  solutions (`entropy-750414-english.tex:179-183`, `arXiv:2003.03394v1`).
- Resonant and quasi-resonant wavevector triads (,
  `entropy-750414-english.tex:184-194`, `arXiv:2003.03394v1`).
- Bijective rational transformation between $(k_1/k_3, l_1/k_3, l_3/k_3)$ and $(X, Y, D)$
  (, , `entropy-750414-english.tex:196-208`, `arXiv:2003.03394v1`).
- Kopp $(t, u)$ and Hayat et al. $(a, b)$ rational parameterizations of resonant triads
  (–, `entropy-750414-english.tex:210-224`, `arXiv:2003.03394v1`).

## Formalization Notes

- In Equation, the printed numerator $k_3(k_3 k_1 - l_1 l_3)$ of $D$ fails to
  invert Equation on resonant triads
  (`xydOfWaveVectorsPrinted_not_inverse_counterexample`); the repaired numerator
  $k_3(k_3 k_1 + l_1 l_3)$ in `xydOfWaveVectors` yields the exact inverse.
- In Equation, placing the sextic factor in the denominator of $l_1 / k_3$ and
  writing $2(11 - 2a^2)b^2$ instead of $2(11 - 3a^2)b^2$ breaks the triad resonance relation
  (`hayatRatiosPrinted_not_resonant_counterexample`); `hayatRatios` restores exact resonance.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2003_03394

/-! ### Barotropic Vorticity Equation and Rossby Harmonic Solutions -/

/-- At zero deformation parameter $F = 0$ and Coriolis parameter $\gamma = -1$, the real Rossby
dispersion relation agrees with the cast of the rational dispersion frequency
$k / (k^2 + l^2)$. -/
theorem rossbyDispersion_zero_neg_one (k l : ℤ) :
    rossbyDispersion 0 (-1) k l = (triadDispersionRat k l : ℝ) := by
  rw [rossbyDispersion_def, triadDispersionRat_def]
  push_cast
  ring

/-- Explicit real trigonometric expansion of a Rossby harmonic wave
$\Re(A e^{i\theta}) = (\Re A)\cos\theta - (\Im A)\sin\theta$. -/
theorem rossbyWave_eq_re_cos_sub_im_sin (F γ : ℝ) (A : ℂ) (k l : ℤ) (x y t : ℝ) :
    rossbyWave F γ A k l x y t =
      A.re * Real.cos ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t) -
        A.im * Real.sin ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t) := by
  rw [rossbyWave_def, mul_comm Complex.I, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- Every Rossby harmonic wave with integer wavevector $(k, l) \in \mathbb{Z}^2$ is $2\pi$-periodic
in both spatial coordinates $x$ and $y$ at all times $t$. -/
theorem rossbyWave_isTwoPiDoublyPeriodic (F γ : ℝ) (A : ℂ) (k l : ℤ) :
    IsTwoPiDoublyPeriodic (rossbyWave F γ A k l) := by
  rw [isTwoPiDoublyPeriodic_iff]
  intro x y t
  constructor
  · simp only [rossbyWave_def]
    have hexp :
        Complex.I * (((k : ℝ) * (x + 2 * Real.pi) + (l : ℝ) * y -
          rossbyDispersion F γ k l * t : ℝ) : ℂ) =
        Complex.I * (((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t : ℝ) : ℂ) +
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp only [rossbyWave_def]
    have hexp :
        Complex.I * (((k : ℝ) * x + (l : ℝ) * (y + 2 * Real.pi) -
          rossbyDispersion F γ k l * t : ℝ) : ℂ) =
        Complex.I * (((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t : ℝ) : ℂ) +
          (l : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma hasDerivAt_cos_sin_linear (α β c d s : ℝ) :
    HasDerivAt (fun u ↦ α * Real.cos (c * u + d) - β * Real.sin (c * u + d))
      ((-c * β) * Real.cos (c * s + d) - (c * α) * Real.sin (c * s + d)) s := by
  have hlin : HasDerivAt (fun u ↦ c * u + d) c s := by
    simpa [mul_one] using ((hasDerivAt_id s).const_mul c).add_const d
  have hcos : HasDerivAt (fun u ↦ α * Real.cos (c * u + d))
      (α * (-Real.sin (c * s + d) * c)) s :=
    hlin.cos.const_mul α
  have hsin : HasDerivAt (fun u ↦ β * Real.sin (c * u + d))
      (β * (Real.cos (c * s + d) * c)) s :=
    hlin.sin.const_mul β
  convert hcos.sub hsin using 1
  ring

private lemma deriv_cos_sin_linear (α β c d s : ℝ) :
    deriv (fun u ↦ α * Real.cos (c * u + d) - β * Real.sin (c * u + d)) s =
      (-c * β) * Real.cos (c * s + d) - (c * α) * Real.sin (c * s + d) :=
  (hasDerivAt_cos_sin_linear α β c d s).deriv

private lemma deriv2_cos_sin_linear (α β c d s : ℝ) :
    deriv (fun s' ↦ deriv (fun s'' ↦ α * Real.cos (c * s'' + d) - β * Real.sin (c * s'' + d)) s')
        s =
      -(c ^ 2) * (α * Real.cos (c * s + d) - β * Real.sin (c * s + d)) := by
  have h₁ :
      (fun s' ↦ deriv (fun s'' ↦ α * Real.cos (c * s'' + d) - β * Real.sin (c * s'' + d)) s') =
        fun s' ↦ (-c * β) * Real.cos (c * s' + d) - (c * α) * Real.sin (c * s' + d) := by
    ext s'
    exact deriv_cos_sin_linear α β c d s'
  rw [h₁, deriv_cos_sin_linear]
  ring

private lemma deriv_x_rossbyWave (F γ : ℝ) (A : ℂ) (k l : ℤ) (x y t : ℝ) :
    deriv (fun x' ↦ rossbyWave F γ A k l x' y t) x =
      (-(k : ℝ) * A.im) * Real.cos ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t) -
        ((k : ℝ) * A.re) *
          Real.sin ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t) := by
  have hfun : (fun x' ↦ rossbyWave F γ A k l x' y t) =
      fun x' ↦ A.re * Real.cos ((k : ℝ) * x' + ((l : ℝ) * y - rossbyDispersion F γ k l * t)) -
        A.im * Real.sin ((k : ℝ) * x' + ((l : ℝ) * y - rossbyDispersion F γ k l * t)) := by
    ext x'
    rw [rossbyWave_eq_re_cos_sub_im_sin]
    ring_nf
  rw [hfun, deriv_cos_sin_linear]
  ring_nf

private lemma deriv_t_rossbyWave (F γ : ℝ) (A : ℂ) (k l : ℤ) (x y t : ℝ) :
    deriv (fun t' ↦ rossbyWave F γ A k l x y t') t =
      (rossbyDispersion F γ k l * A.im) *
          Real.cos ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t) +
        (rossbyDispersion F γ k l * A.re) *
          Real.sin ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t) := by
  have hfun : (fun t' ↦ rossbyWave F γ A k l x y t') =
      fun t' ↦ A.re * Real.cos ((-rossbyDispersion F γ k l) * t' + ((k : ℝ) * x + (l : ℝ) * y)) -
        A.im * Real.sin ((-rossbyDispersion F γ k l) * t' + ((k : ℝ) * x + (l : ℝ) * y)) := by
    ext t'
    rw [rossbyWave_eq_re_cos_sub_im_sin]
    ring_nf
  rw [hfun, deriv_cos_sin_linear]
  have hphase : (-rossbyDispersion F γ k l) * t + ((k : ℝ) * x + (l : ℝ) * y) =
      (k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t := by ring
  rw [hphase]
  ring

/-- Every Rossby harmonic wave is an eigenfunction of the two-dimensional spatial Laplacian with
eigenvalue $-(k^2 + l^2)$. -/
theorem spatialLaplacian_rossbyWave (F γ : ℝ) (A : ℂ) (k l : ℤ) (x y t : ℝ) :
    spatialLaplacian (rossbyWave F γ A k l) x y t =
      -((k : ℝ) ^ 2 + (l : ℝ) ^ 2) * rossbyWave F γ A k l x y t := by
  rw [spatialLaplacian_def]
  have hx :
      (fun x' ↦ deriv (fun x'' ↦ rossbyWave F γ A k l x'' y t) x') =
        fun x' ↦ deriv (fun x'' ↦
          A.re * Real.cos ((k : ℝ) * x'' + ((l : ℝ) * y - rossbyDispersion F γ k l * t)) -
            A.im * Real.sin ((k : ℝ) * x'' +
              ((l : ℝ) * y - rossbyDispersion F γ k l * t))) x' := by
    ext x'
    congr 1
    ext x''
    rw [rossbyWave_eq_re_cos_sub_im_sin]
    ring_nf
  have hy :
      (fun y' ↦ deriv (fun y'' ↦ rossbyWave F γ A k l x y'' t) y') =
        fun y' ↦ deriv (fun y'' ↦
          A.re * Real.cos ((l : ℝ) * y'' + ((k : ℝ) * x - rossbyDispersion F γ k l * t)) -
            A.im * Real.sin ((l : ℝ) * y'' +
              ((k : ℝ) * x - rossbyDispersion F γ k l * t))) y' := by
    ext y'
    congr 1
    ext y''
    rw [rossbyWave_eq_re_cos_sub_im_sin]
    ring_nf
  rw [hx, hy, deriv2_cos_sin_linear, deriv2_cos_sin_linear, rossbyWave_eq_re_cos_sub_im_sin]
  have hpx : (k : ℝ) * x + ((l : ℝ) * y - rossbyDispersion F γ k l * t) =
      (k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t := by ring
  have hpy : (l : ℝ) * y + ((k : ℝ) * x - rossbyDispersion F γ k l * t) =
      (k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t := by ring
  rw [hpx, hpy]
  ring

/-- The advective Jacobian nonlinearity $(\partial_x \psi)(\partial_y \nabla^2 \psi) -
(\partial_y \psi)(\partial_x \nabla^2 \psi)$ vanishes identically on every single Rossby harmonic
wave mode. -/
theorem jacobianVorticity_rossbyWave_eq_zero (F γ : ℝ) (A : ℂ) (k l : ℤ) (x y t : ℝ) :
    jacobianVorticity (rossbyWave F γ A k l) x y t = 0 := by
  rw [jacobianVorticity_def]
  have hlap_y : (fun y' ↦ spatialLaplacian (rossbyWave F γ A k l) x y' t) =
      fun y' ↦ (-((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) * rossbyWave F γ A k l x y' t := by
    ext y'
    exact spatialLaplacian_rossbyWave F γ A k l x y' t
  have hlap_x : (fun x' ↦ spatialLaplacian (rossbyWave F γ A k l) x' y t) =
      fun x' ↦ (-((k : ℝ) ^ 2 + (l : ℝ) ^ 2)) * rossbyWave F γ A k l x' y t := by
    ext x'
    exact spatialLaplacian_rossbyWave F γ A k l x' y t
  rw [hlap_y, hlap_x, deriv_const_mul_field, deriv_const_mul_field]
  ring

/-- Whenever $k^2 + l^2 + F \neq 0$, a Rossby harmonic wave satisfies the linearized
Charney–Hasegawa–Mima equation identically for all $(x, y, t) \in \mathbb{R}^3$. -/
theorem linearizedCHMOp_rossbyWave_eq_zero {F γ : ℝ} {A : ℂ} {k l : ℤ}
    (hdenom : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 + F ≠ 0) (x y t : ℝ) :
    linearizedCHMOp F γ (rossbyWave F γ A k l) x y t = 0 := by
  rw [linearizedCHMOp_def]
  have ht : (fun t' ↦ spatialLaplacian (rossbyWave F γ A k l) x y t' -
        F * rossbyWave F γ A k l x y t') =
      fun t' ↦ (-((k : ℝ) ^ 2 + (l : ℝ) ^ 2 + F)) * rossbyWave F γ A k l x y t' := by
    ext t'
    rw [spatialLaplacian_rossbyWave]
    ring
  rw [ht, deriv_const_mul_field, deriv_t_rossbyWave, deriv_x_rossbyWave]
  have hω : (-((k : ℝ) ^ 2 + (l : ℝ) ^ 2 + F)) * rossbyDispersion F γ k l = γ * (k : ℝ) := by
    rw [rossbyDispersion_def]
    field_simp [hdenom]
  calc
    (-((k : ℝ) ^ 2 + (l : ℝ) ^ 2 + F)) *
        (rossbyDispersion F γ k l * A.im *
            Real.cos ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t) +
          rossbyDispersion F γ k l * A.re *
            Real.sin ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t)) +
      γ * (-(k : ℝ) * A.im *
          Real.cos ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t) -
        (k : ℝ) * A.re *
          Real.sin ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t))
      = ((-((k : ℝ) ^ 2 + (l : ℝ) ^ 2 + F)) * rossbyDispersion F γ k l - γ * (k : ℝ)) *
          (A.im * Real.cos ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t) +
            A.re * Real.sin ((k : ℝ) * x + (l : ℝ) * y - rossbyDispersion F γ k l * t)) := by ring
    _ = 0 := by rw [hω, sub_self, zero_mul]

/-- Whenever $k^2 + l^2 + F \neq 0$, a Rossby harmonic wave satisfies the full nonlinear
barotropic vorticity / Charney–Hasegawa–Mima equation identically for all
$(x, y, t) \in \mathbb{R}^3$. -/
theorem chmEquationOp_rossbyWave_eq_zero {F γ : ℝ} {A : ℂ} {k l : ℤ}
    (hdenom : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 + F ≠ 0) (x y t : ℝ) :
    chmEquationOp F γ (rossbyWave F γ A k l) x y t = 0 := by
  rw [chmEquationOp_def, linearizedCHMOp_rossbyWave_eq_zero hdenom,
    jacobianVorticity_rossbyWave_eq_zero, add_zero]

/-- For any non-negative deformation parameter $F \ge 0$ and non-zero integer wavevector
$(k, l) \neq (0, 0)$, the dispersion denominator $k^2 + l^2 + F$ is non-zero. -/
theorem wavenumber_sq_add_deformation_ne_zero {F : ℝ} {k l : ℤ} (hF : 0 ≤ F)
    (hkl : (k, l) ≠ (0, 0)) : (k : ℝ) ^ 2 + (l : ℝ) ^ 2 + F ≠ 0 := by
  have hsq : 0 < (k : ℝ) ^ 2 + (l : ℝ) ^ 2 := by
    by_cases hk : k = 0
    · have hl : l ≠ 0 := fun hl0 ↦ hkl (Prod.ext hk hl0)
      have hlR : (l : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hl
      positivity
    · have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      positivity
  linarith

/-- For any non-negative deformation parameter $F \ge 0$ and non-zero integer wavevector
$(k, l) \neq (0, 0)$, the Rossby harmonic wave is an exact solution of the full nonlinear
Charney–Hasegawa–Mima equation. -/
theorem chmEquationOp_rossbyWave_eq_zero_of_nonneg {F γ : ℝ} {A : ℂ} {k l : ℤ} (hF : 0 ≤ F)
    (hkl : (k, l) ≠ (0, 0)) (x y t : ℝ) :
    chmEquationOp F γ (rossbyWave F γ A k l) x y t = 0 :=
  chmEquationOp_rossbyWave_eq_zero (wavenumber_sq_add_deformation_ne_zero hF hkl) x y t

/-! ### Resonant and Quasi-Resonant Wavevector Triads -/

/-- The real cast of a triad's rational detuning mismatch equals $\omega(k_1, l_1) +
\omega(k_2, l_2) - \omega(k_3, l_3)$ at $F = 0$ and $\gamma = -1$. -/
theorem WaveTriad.coe_detuningMismatch (Δ : WaveTriad) :
    (Δ.detuningMismatch : ℝ) =
      rossbyDispersion 0 (-1) Δ.k₁ Δ.l₁ + rossbyDispersion 0 (-1) Δ.k₂ Δ.l₂ -
        rossbyDispersion 0 (-1) Δ.k₃ Δ.l₃ := by
  rw [WaveTriad.detuningMismatch_def, rossbyDispersion_zero_neg_one,
    rossbyDispersion_zero_neg_one, rossbyDispersion_zero_neg_one]
  push_cast
  ring

/-- Every resonant wave triad satisfies the exact real dispersion frequency sum relation
$\omega(k_1, l_1) + \omega(k_2, l_2) = \omega(k_3, l_3)$ for $F = 0$ and $\gamma = -1$. -/
theorem WaveTriad.IsResonant.rossbyDispersion_add_eq {Δ : WaveTriad} (hΔ : Δ.IsResonant) :
    rossbyDispersion 0 (-1) Δ.k₁ Δ.l₁ + rossbyDispersion 0 (-1) Δ.k₂ Δ.l₂ =
      rossbyDispersion 0 (-1) Δ.k₃ Δ.l₃ := by
  rw [WaveTriad.isResonant_iff] at hΔ
  have h0 : (Δ.detuningMismatch : ℝ) = 0 := by exact_mod_cast hΔ.2.2.1
  rw [WaveTriad.coe_detuningMismatch] at h0
  linarith

/-- Every exact resonant wave triad is quasi-resonant at every positive detuning parameter
$\delta > 0$. -/
theorem WaveTriad.IsResonant.isQuasiResonant {Δ : WaveTriad} {δ : ℚ} (hΔ : Δ.IsResonant)
    (hδ : 0 < δ) : Δ.IsQuasiResonant δ := by
  rw [WaveTriad.isResonant_iff] at hΔ
  rw [WaveTriad.isQuasiResonant_iff]
  rcases hΔ with ⟨hmodes, hsum, hdet, hk₃⟩
  refine ⟨hmodes, hsum, ?_, hk₃⟩
  rw [hdet, abs_zero]
  exact (inv_pos.mpr hδ).le

/-- Any wave triad lying in the strict non-zero box $0 < |k_i|, |l_i| < L$ has three non-vanishing
wavevector modes. -/
theorem WaveTriad.InStrictBox.isNonzeroModes {L : ℤ} {Δ : WaveTriad} (hΔ : Δ.InStrictBox L) :
    Δ.IsNonzeroModes := by
  rw [WaveTriad.inStrictBox_iff] at hΔ
  rw [WaveTriad.isNonzeroModes_iff]
  rcases hΔ with ⟨⟨hk₁, _⟩, _, ⟨hk₂, _⟩, _, ⟨hk₃, _⟩, _⟩
  exact ⟨fun h₁ ↦ (abs_pos.mp hk₁) (congrArg Prod.fst h₁),
    fun h₂ ↦ (abs_pos.mp hk₂) (congrArg Prod.fst h₂),
    fun h₃ ↦ (abs_pos.mp hk₃) (congrArg Prod.fst h₃)⟩

/-- Any wave triad lying in the strict non-zero box $0 < |k_i|, |l_i| < L$ also lies in the closed
box $|k_i|, |l_i| \le L$. -/
theorem WaveTriad.InStrictBox.inClosedBox {L : ℤ} {Δ : WaveTriad} (hΔ : Δ.InStrictBox L) :
    Δ.InClosedBox L := by
  rw [WaveTriad.inStrictBox_iff] at hΔ
  rw [WaveTriad.inClosedBox_iff]
  exact ⟨hΔ.1.2.le, hΔ.2.1.2.le, hΔ.2.2.1.2.le, hΔ.2.2.2.1.2.le,
    hΔ.2.2.2.2.1.2.le, hΔ.2.2.2.2.2.2.le⟩

/-! ### Bijective Rational Transformation to Elliptic-Surface Coordinates -/

/-- Over any field $K$, applying the forward rational map `waveRatiosOfXYD` to
`(X, Y, D) = xydOfWaveVectors k₁ l₁ k₃ l₃` recovers the normalized wavevector ratios
$(k_1 / k_3, l_1 / k_3, l_3 / k_3)$ with non-zero denominators $Y \neq 0$ and
$Y^2 + D^2 \neq 0$. -/
theorem waveRatiosOfXYD_xydOfWaveVectors {K : Type*} [Field K] {k₁ l₁ k₃ l₃ : K}
    (hk₁ : k₁ ≠ 0) (hk₃ : k₃ ≠ 0) (hnorm₁ : k₁ ^ 2 + l₁ ^ 2 ≠ 0)
    (hnorm₃ : k₃ ^ 2 + l₃ ^ 2 ≠ 0) (hdet : k₃ * l₁ - k₁ * l₃ ≠ 0) :
    let (X, Y, D) := xydOfWaveVectors k₁ l₁ k₃ l₃
    Y ≠ 0 ∧ Y ^ 2 + D ^ 2 ≠ 0 ∧
      waveRatiosOfXYD X Y D = (k₁ / k₃, l₁ / k₃, l₃ / k₃) := by
  rw [xydOfWaveVectors_def]
  dsimp only
  have hden : k₁ * (k₃ ^ 2 + l₃ ^ 2) ≠ 0 := mul_ne_zero hk₁ hnorm₃
  have hY : k₃ * (k₃ * l₁ - k₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hk₃ hdet) hden
  have hYD_eq :
      (k₃ * (k₃ * l₁ - k₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2))) ^ 2 +
        (k₃ * (k₃ * k₁ + l₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2))) ^ 2 =
      k₃ ^ 2 * (k₁ ^ 2 + l₁ ^ 2) / (k₁ ^ 2 * (k₃ ^ 2 + l₃ ^ 2)) := by
    field_simp [hk₁, hnorm₃]
    ring
  have hYD :
      (k₃ * (k₃ * l₁ - k₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2))) ^ 2 +
        (k₃ * (k₃ * k₁ + l₁ * l₃) / (k₁ * (k₃ ^ 2 + l₃ ^ 2))) ^ 2 ≠ 0 := by
    rw [hYD_eq]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hk₃) hnorm₁)
      (mul_ne_zero (pow_ne_zero 2 hk₁) hnorm₃)
  refine ⟨hY, hYD, ?_⟩
  rw [waveRatiosOfXYD_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [hYD_eq]
    field_simp [hk₁, hk₃, hnorm₁, hnorm₃]
  · rw [hYD_eq]
    field_simp [hk₁, hk₃, hnorm₁, hnorm₃, hdet]
    ring
  · field_simp [hk₁, hk₃, hnorm₃, hdet]
    ring

/-- Over any field $K$, if $X \neq 0$, $Y \neq 0$, $Y^2 + D^2 \neq 0$, and
$Y^2 + (D - 1)^2 \neq 0$, then `(r₁, r₂, r₃) = waveRatiosOfXYD X Y D` satisfies $r_1 \neq 0$,
$r_1^2 + r_2^2 \neq 0$, $1 + r_3^2 \neq 0$, and $r_2 - r_1 r_3 \neq 0$. -/
theorem waveRatiosOfXYD_nondegenerate {K : Type*} [Field K] {X Y D : K}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hYD : Y ^ 2 + D ^ 2 ≠ 0) (hYD1 : Y ^ 2 + (D - 1) ^ 2 ≠ 0) :
    let (r₁, r₂, r₃) := waveRatiosOfXYD X Y D
    r₁ ≠ 0 ∧ r₁ ^ 2 + r₂ ^ 2 ≠ 0 ∧ 1 + r₃ ^ 2 ≠ 0 ∧ r₂ - r₁ * r₃ ≠ 0 := by
  rw [waveRatiosOfXYD_def]
  dsimp only
  have hr₁ : X / (Y ^ 2 + D ^ 2) ≠ 0 := div_ne_zero hX hYD
  have hr₁₂_eq :
      (X / (Y ^ 2 + D ^ 2)) ^ 2 + (X / Y * (1 - D / (Y ^ 2 + D ^ 2))) ^ 2 =
        X ^ 2 * (Y ^ 2 + (D - 1) ^ 2) / (Y ^ 2 * (Y ^ 2 + D ^ 2)) := by
    field_simp [hY, hYD]
    ring
  have hr₃_eq : 1 + ((D - 1) / Y) ^ 2 = (Y ^ 2 + (D - 1) ^ 2) / Y ^ 2 := by
    field_simp [hY]
  have hdet_eq :
      X / Y * (1 - D / (Y ^ 2 + D ^ 2)) - X / (Y ^ 2 + D ^ 2) * ((D - 1) / Y) =
        X * (Y ^ 2 + (D - 1) ^ 2) / (Y * (Y ^ 2 + D ^ 2)) := by
    field_simp [hY, hYD]
    ring
  refine ⟨hr₁, ?_, ?_, ?_⟩
  · rw [hr₁₂_eq]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hX) hYD1)
      (mul_ne_zero (pow_ne_zero 2 hY) hYD)
  · rw [hr₃_eq]
    exact div_ne_zero hYD1 (pow_ne_zero 2 hY)
  · rw [hdet_eq]
    exact div_ne_zero (mul_ne_zero hX hYD1) (mul_ne_zero hY hYD)

/-- Over any field $K$, applying `xydOfWaveVectors` to `(r₁, r₂, 1, r₃)` for
`(r₁, r₂, r₃) = waveRatiosOfXYD X Y D` recovers `(X, Y, D)` whenever $X \neq 0$, $Y \neq 0$,
$Y^2 + D^2 \neq 0$, and $Y^2 + (D - 1)^2 \neq 0$. -/
theorem xydOfWaveVectors_waveRatiosOfXYD {K : Type*} [Field K] {X Y D : K}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hYD : Y ^ 2 + D ^ 2 ≠ 0) (hYD1 : Y ^ 2 + (D - 1) ^ 2 ≠ 0) :
    let (r₁, r₂, r₃) := waveRatiosOfXYD X Y D
    xydOfWaveVectors r₁ r₂ 1 r₃ = (X, Y, D) := by
  have hnd := waveRatiosOfXYD_nondegenerate hX hY hYD hYD1
  rw [waveRatiosOfXYD_def] at hnd ⊢
  dsimp only at hnd ⊢
  rcases hnd with ⟨hr₁, _, hr₃, _⟩
  have hr₃' : 1 ^ 2 + ((D - 1) / Y) ^ 2 ≠ 0 := by simpa [one_pow] using hr₃
  rw [xydOfWaveVectors_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp [hX, hY, hYD, hYD1, hr₁, hr₃']
    ring
  · field_simp [hX, hY, hYD, hYD1, hr₁, hr₃']
    ring
  · field_simp [hX, hY, hYD, hYD1, hr₁, hr₃']
    ring

private lemma rat_sq_add_sq_ne_zero {x : ℚ} (hx : x ≠ 0) (y : ℚ) : x ^ 2 + y ^ 2 ≠ 0 := by
  have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  positivity

/-- Exact rational bijection between non-collinear normalized wavevector ratios
$(r_1, r_2, r_3) = (k_1 / k_3, l_1 / k_3, l_3 / k_3) \in \mathbb{Q}^3$ with $r_1 \neq 0$ and
$r_2 - r_1 r_3 \neq 0$, and non-degenerate rational coordinates $(X, Y, D) \in \mathbb{Q}^3$ with
$X \neq 0$ and $Y \neq 0$. -/
def waveRatiosXYDEquivRat :
    { r : ℚ × ℚ × ℚ // r.1 ≠ 0 ∧ r.2.1 - r.1 * r.2.2 ≠ 0 } ≃
      { xyd : ℚ × ℚ × ℚ // xyd.1 ≠ 0 ∧ xyd.2.1 ≠ 0 } where
  toFun r :=
    ⟨xydOfWaveVectors r.1.1 r.1.2.1 1 r.1.2.2, by
      rcases r with ⟨⟨r₁, r₂, r₃⟩, hr₁, hdet⟩
      have hdet' : 1 * r₂ - r₁ * r₃ ≠ 0 := by simpa only [one_mul] using hdet
      have hden : r₁ * ((1 : ℚ) ^ 2 + r₃ ^ 2) ≠ 0 :=
        mul_ne_zero hr₁ (rat_sq_add_sq_ne_zero one_ne_zero r₃)
      rw [xydOfWaveVectors_def]
      exact ⟨div_ne_zero (mul_ne_zero one_ne_zero (rat_sq_add_sq_ne_zero hr₁ r₂)) hden,
        div_ne_zero (mul_ne_zero one_ne_zero hdet') hden⟩⟩
  invFun xyd :=
    ⟨waveRatiosOfXYD xyd.1.1 xyd.1.2.1 xyd.1.2.2, by
      rcases xyd with ⟨⟨X, Y, D⟩, hX, hY⟩
      have hnd := waveRatiosOfXYD_nondegenerate hX hY (rat_sq_add_sq_ne_zero hY D)
        (rat_sq_add_sq_ne_zero hY (D - 1))
      exact ⟨hnd.1, hnd.2.2.2⟩⟩
  left_inv := by
    rintro ⟨⟨r₁, r₂, r₃⟩, hr₁, hdet⟩
    apply Subtype.ext
    have hdet' : 1 * r₂ - r₁ * r₃ ≠ 0 := by simpa only [one_mul] using hdet
    have hinv := waveRatiosOfXYD_xydOfWaveVectors hr₁ one_ne_zero
      (rat_sq_add_sq_ne_zero hr₁ r₂) (rat_sq_add_sq_ne_zero one_ne_zero r₃) hdet'
    simpa only [div_one] using hinv.2.2
  right_inv := by
    rintro ⟨⟨X, Y, D⟩, hX, hY⟩
    apply Subtype.ext
    exact xydOfWaveVectors_waveRatiosOfXYD hX hY (rat_sq_add_sq_ne_zero hY D)
      (rat_sq_add_sq_ne_zero hY (D - 1))

/-- Underlying triple of `waveRatiosXYDEquivRat r`. -/
@[simp]
theorem waveRatiosXYDEquivRat_coe
    (r : { r : ℚ × ℚ × ℚ // r.1 ≠ 0 ∧ r.2.1 - r.1 * r.2.2 ≠ 0 }) :
    (waveRatiosXYDEquivRat r : ℚ × ℚ × ℚ) = xydOfWaveVectors r.1.1 r.1.2.1 1 r.1.2.2 := by
  rfl

/-- Underlying triple of `waveRatiosXYDEquivRat.symm xyd`. -/
@[simp]
theorem waveRatiosXYDEquivRat_symm_coe
    (xyd : { xyd : ℚ × ℚ × ℚ // xyd.1 ≠ 0 ∧ xyd.2.1 ≠ 0 }) :
    (waveRatiosXYDEquivRat.symm xyd : ℚ × ℚ × ℚ) =
      waveRatiosOfXYD xyd.1.1 xyd.1.2.1 xyd.1.2.2 := by
  rfl

/-- Explicit integer resonant Rossby wave triad $((-91, -169), (96, 116), (5, -53))$ generated at
rational parameters $(t, u) = (2, 3)$. -/
def koppResonantExample : WaveTriad :=
  ⟨-91, -169, 96, 116, 5, -53⟩

/-- Definitional unfolding of `koppResonantExample`. -/
theorem koppResonantExample_def :
    koppResonantExample = ⟨-91, -169, 96, 116, 5, -53⟩ := by
  rfl

/-- The integer wavevector triad `koppResonantExample` is an exact resonant Rossby triad. -/
theorem koppResonantExample_isResonant : koppResonantExample.IsResonant := by
  rw [koppResonantExample_def, WaveTriad.isResonant_iff, WaveTriad.isNonzeroModes_iff,
    WaveTriad.isWavevectorSum_iff, WaveTriad.detuningMismatch_def, triadDispersionRat_def,
    triadDispersionRat_def, triadDispersionRat_def]
  norm_num

/-- Counterexample showing that on the exact integer resonant triad `koppResonantExample`, all
denominators in `xydOfWaveVectorsPrinted` and `waveRatiosOfXYD` are non-zero, yet the as-printed
minus sign in $D$ fails to invert `waveRatiosOfXYD`. -/
theorem xydOfWaveVectorsPrinted_not_inverse_counterexample :
    (-91 : ℚ) * ((5 : ℚ) ^ 2 + (-53 : ℚ) ^ 2) ≠ 0 ∧
      let (X, Y, D) := xydOfWaveVectorsPrinted (-91 : ℚ) (-169) 5 (-53)
      Y ≠ 0 ∧ Y ^ 2 + D ^ 2 ≠ 0 ∧
        waveRatiosOfXYD X Y D ≠ (-91 / 5, -169 / 5, -53 / 5) := by
  rw [xydOfWaveVectorsPrinted_def]
  dsimp only
  rw [waveRatiosOfXYD_def]
  norm_num

/-! ### Kopp and Auxiliary Two-Parameter Resonant Parameterizations -/

/-- Exact mode-norm factorizations for Kopp's two-parameter map `koppRatios t u` in terms of
$1 + r_3^2$. -/
theorem koppRatios_modeNorms {K : Type*} [Field K] {t u : K} (ht : t ≠ 0)
    (hu : 1 - 2 * u ≠ 0) :
    let (r₁, r₃, r₁_l) := koppRatios t u
    let r₂ := 1 - r₁
    let r₂_l := r₃ - r₁_l
    r₁ ^ 2 + r₁_l ^ 2 = (t ^ 2 + u ^ 2) * (1 + r₃ ^ 2) ∧
      r₂ ^ 2 + r₂_l ^ 2 = (t ^ 2 + (u - 1) ^ 2) * (1 + r₃ ^ 2) := by
  rw [koppRatios_def]
  dsimp only
  have htd2 : (t * (1 - 2 * u)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero ht hu)
  set q := (t ^ 2 + u ^ 2) * (t ^ 2 - 2 * u + u ^ 2)
  set n₃ := u * (2 * u - 1) + q
  set n₁ := (t ^ 2 + u ^ 2) * (2 * u - 1 + u * (t ^ 2 - 2 * u + u ^ 2))
  have hr₃_sq : 1 + (n₃ / (t * (1 - 2 * u))) ^ 2 =
      ((t * (1 - 2 * u)) ^ 2 + n₃ ^ 2) / (t * (1 - 2 * u)) ^ 2 := by
    rw [div_pow, one_add_div htd2]
  constructor
  · have hq : q / (1 - 2 * u) = (t * q) / (t * (1 - 2 * u)) :=
      (mul_div_mul_left q (1 - 2 * u) ht).symm
    rw [hq, hr₃_sq, div_pow, div_pow, ← add_div, mul_div_assoc']
    congr 1
    ring
  · have hq : 1 - q / (1 - 2 * u) = (t * (1 - 2 * u - q)) / (t * (1 - 2 * u)) := by
      rw [one_sub_div hu]
      exact (mul_div_mul_left (1 - 2 * u - q) (1 - 2 * u) ht).symm
    rw [hq, ← sub_div, hr₃_sq, div_pow, div_pow, ← add_div, mul_div_assoc']
    congr 1
    ring

/-- Over any field $K$, Kopp's two-parameter rational map $(t, u) \mapsto (r_1, r_3, r_{1,l})$
satisfies the normalized Rossby triad frequency resonance equation whenever its denominators and
three mode norms are non-zero. -/
theorem koppRatios_resonance {K : Type*} [Field K] {t u : K}
    (ht : t ≠ 0) (hu : 1 - 2 * u ≠ 0)
    (hnorm₁ : (koppRatios t u).1 ^ 2 + (koppRatios t u).2.2 ^ 2 ≠ 0)
    (hnorm₂ : (1 - (koppRatios t u).1) ^ 2 +
      ((koppRatios t u).2.1 - (koppRatios t u).2.2) ^ 2 ≠ 0)
    (hnorm₃ : 1 + (koppRatios t u).2.1 ^ 2 ≠ 0) :
    let (r₁, r₃, r₁_l) := koppRatios t u
    let r₂ := 1 - r₁
    let r₂_l := r₃ - r₁_l
    r₁ / (r₁ ^ 2 + r₁_l ^ 2) + r₂ / (r₂ ^ 2 + r₂_l ^ 2) = 1 / (1 + r₃ ^ 2) := by
  have hnorms := koppRatios_modeNorms ht hu
  rw [koppRatios_def] at hnorms hnorm₁ hnorm₂ hnorm₃ ⊢
  dsimp only at hnorms hnorm₁ hnorm₂ hnorm₃ ⊢
  rcases hnorms with ⟨hm₁, hm₂⟩
  rw [div_add_div _ _ hnorm₁ hnorm₂, div_eq_div_iff (mul_ne_zero hnorm₁ hnorm₂) hnorm₃]
  rw [hm₁, hm₂]
  set q := (t ^ 2 + u ^ 2) * (t ^ 2 - 2 * u + u ^ 2)
  set R₃ := 1 + ((u * (2 * u - 1) + q) / (t * (1 - 2 * u))) ^ 2
  rw [one_sub_div hu, div_mul_eq_mul_div, mul_div_assoc', ← add_div,
    div_mul_eq_mul_div, div_eq_iff hu]
  ring

/-- Over $\mathbb{Q}$, Kopp's two-parameter rational map satisfies the normalized Rossby triad
frequency resonance equation for all $t \neq 0$ and $1 - 2u \neq 0$, with all three mode norms
strictly positive. -/
theorem koppRatios_resonance_rat {t u : ℚ} (ht : t ≠ 0) (hu : 1 - 2 * u ≠ 0) :
    let (r₁, r₃, r₁_l) := koppRatios t u
    let r₂ := 1 - r₁
    let r₂_l := r₃ - r₁_l
    r₁ / (r₁ ^ 2 + r₁_l ^ 2) + r₂ / (r₂ ^ 2 + r₂_l ^ 2) = 1 / (1 + r₃ ^ 2) := by
  have hnorms := koppRatios_modeNorms ht hu
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  have hn₃ : 1 + (koppRatios t u).2.1 ^ 2 ≠ 0 := by positivity
  have hn₁ : (koppRatios t u).1 ^ 2 + (koppRatios t u).2.2 ^ 2 ≠ 0 := by
    rw [hnorms.1]
    have : 0 < 1 + (koppRatios t u).2.1 ^ 2 := by positivity
    positivity
  have hn₂ : (1 - (koppRatios t u).1) ^ 2 +
      ((koppRatios t u).2.1 - (koppRatios t u).2.2) ^ 2 ≠ 0 := by
    rw [hnorms.2]
    have : 0 < 1 + (koppRatios t u).2.1 ^ 2 := by positivity
    positivity
  exact koppRatios_resonance ht hu hn₁ hn₂ hn₃

/-- Evaluating `koppRatios` at $(t, u) = (2, 3)$ yields the normalized wavevector ratios of
`koppResonantExample`. -/
theorem koppRatios_two_three :
    koppRatios (2 : ℚ) 3 = (-91 / 5, -53 / 5, -169 / 5) := by
  rw [koppRatios_def]
  norm_num

private def hayatSecondNormPoly {R : Type*} [CommRing R] (a b : R) : R :=
  2 * (a + 1) ^ 2 * (a ^ 2 + 1) - 4 * b * (a + 1) ^ 2 +
    4 * b ^ 2 * (1 - 3 * a - 3 * a ^ 2) + 12 * b ^ 3 + 18 * b ^ 4

private lemma hayat_poly_identities {R : Type*} [CommRing R] (a b : R) :
    hayatBaseQuad a b - 4 * b = hayatDen₂ a b ∧
      hayatDen₂ a b * hayatDen₃ a b - hayatBaseQuad a b ^ 3 =
        -4 * b * hayatSecondNormPoly a b ∧
      hayatBaseQuad a b ^ 4 * hayatDen₁ a b ^ 2 + hayatSextic a b ^ 2 =
        hayatDen₃ a b * ((hayatDen₁ a b * hayatDen₂ a b) ^ 2 + hayatNumL₃ a b ^ 2) ∧
      (hayatDen₁ a b * (hayatDen₂ a b * hayatDen₃ a b - hayatBaseQuad a b ^ 3)) ^ 2 +
          (hayatNumL₃ a b * hayatDen₃ a b - hayatBaseQuad a b * hayatSextic a b) ^ 2 =
        hayatSecondNormPoly a b * hayatDen₃ a b *
          ((hayatDen₁ a b * hayatDen₂ a b) ^ 2 + hayatNumL₃ a b ^ 2) := by
  simp only [hayatBaseQuad_apply, hayatDen₁_apply, hayatDen₂_apply, hayatDen₃_apply,
    hayatNumL₃_apply, hayatSextic_apply, hayatSecondNormPoly]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Over any field $K$, the repaired auxiliary-parameter map `hayatRatios a b` satisfies the
normalized Rossby triad frequency resonance equation whenever its denominator factors and three
mode norms are non-zero. -/
theorem hayatRatios_resonance {K : Type*} [Field K] {a b : K}
    (hd₁ : hayatDen₁ a b ≠ 0) (hd₂ : hayatDen₂ a b ≠ 0) (hd₃ : hayatDen₃ a b ≠ 0)
    (hnorm₁ : (hayatRatios a b).1 ^ 2 + (hayatRatios a b).2.2 ^ 2 ≠ 0)
    (hnorm₂ : (1 - (hayatRatios a b).1) ^ 2 +
      ((hayatRatios a b).2.1 - (hayatRatios a b).2.2) ^ 2 ≠ 0)
    (hnorm₃ : 1 + (hayatRatios a b).2.1 ^ 2 ≠ 0) :
    let (r₁, r₃, r₁_l) := hayatRatios a b
    let r₂ := 1 - r₁
    let r₂_l := r₃ - r₁_l
    r₁ / (r₁ ^ 2 + r₁_l ^ 2) + r₂ / (r₂ ^ 2 + r₂_l ^ 2) = 1 / (1 + r₃ ^ 2) := by
  rcases hayat_poly_identities a b with ⟨hdiff, hr₂_poly, hnorm₁_poly, hnorm₂_poly⟩
  rw [hayatRatios_def] at hnorm₁ hnorm₂ hnorm₃ ⊢
  dsimp only at hnorm₁ hnorm₂ hnorm₃ ⊢
  have hm₁ :
      (hayatBaseQuad a b ^ 3 / (hayatDen₂ a b * hayatDen₃ a b)) ^ 2 +
        (hayatBaseQuad a b * hayatSextic a b /
          (hayatDen₁ a b * hayatDen₂ a b * hayatDen₃ a b)) ^ 2 =
      hayatBaseQuad a b ^ 2 * (1 + (hayatNumL₃ a b / (hayatDen₁ a b * hayatDen₂ a b)) ^ 2) /
        hayatDen₃ a b := by
    field_simp [hd₁, hd₂, hd₃]
    linear_combination hayatBaseQuad a b ^ 2 * hnorm₁_poly
  have hm₂ :
      (1 - hayatBaseQuad a b ^ 3 / (hayatDen₂ a b * hayatDen₃ a b)) ^ 2 +
        (hayatNumL₃ a b / (hayatDen₁ a b * hayatDen₂ a b) -
          hayatBaseQuad a b * hayatSextic a b /
            (hayatDen₁ a b * hayatDen₂ a b * hayatDen₃ a b)) ^ 2 =
      hayatSecondNormPoly a b * (1 + (hayatNumL₃ a b / (hayatDen₁ a b * hayatDen₂ a b)) ^ 2) /
        hayatDen₃ a b := by
    field_simp [hd₁, hd₂, hd₃]
    linear_combination hnorm₂_poly
  have hr₂_eq :
      1 - hayatBaseQuad a b ^ 3 / (hayatDen₂ a b * hayatDen₃ a b) =
        (-4 * b * hayatSecondNormPoly a b) / (hayatDen₂ a b * hayatDen₃ a b) := by
    field_simp [hd₂, hd₃]
    linear_combination hr₂_poly
  rw [div_add_div _ _ hnorm₁ hnorm₂, div_eq_div_iff (mul_ne_zero hnorm₁ hnorm₂) hnorm₃]
  rw [hm₁, hm₂, hr₂_eq]
  generalize 1 + (hayatNumL₃ a b / (hayatDen₁ a b * hayatDen₂ a b)) ^ 2 = R₃
  field_simp [hd₂, hd₃]
  linear_combination hayatBaseQuad a b ^ 2 * hayatSecondNormPoly a b * R₃ ^ 2 * hdiff

/-- Scaling the repaired auxiliary-parameter map at $(a, b) = (3, 1)$ by $k_3 = 725$ produces an
exact integer resonant Rossby wave triad via `waveTriadOfParams`. -/
theorem waveTriadOfParams_three_one_isResonant :
    (waveTriadOfParams 3 1 725).IsResonant := by
  rw [waveTriadOfParams_def, hayatRatios_def, roundNearestRat_def, roundNearestRat_def,
    roundNearestRat_def, WaveTriad.isResonant_iff, WaveTriad.isNonzeroModes_iff,
    WaveTriad.isWavevectorSum_iff, WaveTriad.detuningMismatch_def, triadDispersionRat_def,
    triadDispersionRat_def, triadDispersionRat_def]
  simp only [hayatBaseQuad_apply, hayatDen₁_apply, hayatDen₂_apply, hayatDen₃_apply,
    hayatNumL₃_apply, hayatSextic_apply]
  norm_num

/-- Counterexample at the rational parameter point $(a, b) = (-10541 / 10000, -10541 / 10000)$
showing that all denominator factors and mode norms in `hayatRatiosPrinted` are non-zero, yet the
as-printed expression fails to satisfy the Rossby triad frequency resonance equation. -/
theorem hayatRatiosPrinted_not_resonant_counterexample :
    let a : ℚ := -10541 / 10000
    let b : ℚ := -10541 / 10000
    let den₃' : ℚ := 2 * (11 - 2 * a ^ 2) * b ^ 2 + (a ^ 2 + 1) ^ 2 - 16 * a * b + 9 * b ^ 4
    let (r₁, r₃, r₁_l) := hayatRatiosPrinted a b
    let r₂ := 1 - r₁
    let r₂_l := r₃ - r₁_l
    hayatDen₁ a b ≠ 0 ∧ hayatDen₂ a b ≠ 0 ∧ hayatDen₃ a b ≠ 0 ∧
      den₃' ≠ 0 ∧ hayatSextic a b ≠ 0 ∧
      r₁ ^ 2 + r₁_l ^ 2 ≠ 0 ∧ r₂ ^ 2 + r₂_l ^ 2 ≠ 0 ∧ 1 + r₃ ^ 2 ≠ 0 ∧
      r₁ / (r₁ ^ 2 + r₁_l ^ 2) + r₂ / (r₂ ^ 2 + r₂_l ^ 2) ≠ 1 / (1 + r₃ ^ 2) := by
  dsimp only
  rw [hayatRatiosPrinted_def]
  dsimp only
  simp only [hayatBaseQuad_apply, hayatDen₁_apply, hayatDen₂_apply, hayatDen₃_apply,
    hayatNumL₃_apply, hayatSextic_apply]
  norm_num

/-- Small-integer counterexample at $(a, b) = (3, 1)$ confirming that `hayatRatiosPrinted` has
non-zero denominator factors and mode norms yet violates the triad resonance equation. -/
theorem hayatRatiosPrinted_not_resonant_at_three_one :
    let a : ℚ := 3
    let b : ℚ := 1
    let den₃' : ℚ := 2 * (11 - 2 * a ^ 2) * b ^ 2 + (a ^ 2 + 1) ^ 2 - 16 * a * b + 9 * b ^ 4
    let (r₁, r₃, r₁_l) := hayatRatiosPrinted a b
    let r₂ := 1 - r₁
    let r₂_l := r₃ - r₁_l
    hayatDen₁ a b ≠ 0 ∧ hayatDen₂ a b ≠ 0 ∧ hayatDen₃ a b ≠ 0 ∧
      den₃' ≠ 0 ∧ hayatSextic a b ≠ 0 ∧
      r₁ ^ 2 + r₁_l ^ 2 ≠ 0 ∧ r₂ ^ 2 + r₂_l ^ 2 ≠ 0 ∧ 1 + r₃ ^ 2 ≠ 0 ∧
      r₁ / (r₁ ^ 2 + r₁_l ^ 2) + r₂ / (r₂ ^ 2 + r₂_l ^ 2) ≠ 1 / (1 + r₃ ^ 2) := by
  dsimp only
  rw [hayatRatiosPrinted_def]
  dsimp only
  simp only [hayatBaseQuad_apply, hayatDen₁_apply, hayatDen₂_apply, hayatDen₃_apply,
    hayatNumL₃_apply, hayatSextic_apply]
  norm_num

end Papers.arxiv_2003_03394
