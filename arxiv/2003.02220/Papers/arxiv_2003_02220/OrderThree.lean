module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart J. Thomson, Matthew Durey, Rodolfo
   R. Rosales, "Collective vibrations of a hydrodynamic active lattice", arXiv:2003.02220 (v1),
   https://arxiv.org/abs/2003.02220, DOI: https://doi.org/10.1098/rspa.2020.0155. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_02220.WeaklyNonlinear

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Third-Order Multiple-Scales Derivation of the Stuart–Landau and Drift Equations

Formalization of the $O(\varepsilon^2)$ auxiliary equations and the full $O(\varepsilon^3)$
spatial-convolution derivation in Appendix A of Thomson, Durey, and Rosales (`arXiv:2003.02220v1`).

## Main declarations

- `Papers.arxiv_2003_02220.x2Ansatz`, `Z2Ansatz`, `Y2Ansatz_solves_auxODE`,
  `Z2Ansatz_solves_auxODE`: second-order displacement ansatz and exact auxiliary ODE verifications
  (Eqs. (30) and (32)).
- `Papers.arxiv_2003_02220.P3Ansatz`, `U3Ansatz`, `W3Ansatz`, `orderOneWave`, `orderOneWave_dT`,
  `orderThreeWaveInhom`, `orderThreeWaveInhom_solves_pde`: exact $O(\varepsilon^3)$ inhomogeneous
  wave-field PDE solution via auxiliary variables $P_m, U_m, W_m$ (Eq. (36)).
- `Papers.arxiv_2003_02220.fourierMode7`, `orderThreeForcing`, `orderThreeMode0Forcing`,
  `orderThreeMode1Forcing`, `orderThreeForcing_eq_harmonic_expansion`,
  `orderThreeMode0Forcing_eq`, `orderThreeMode1Forcing_eq`: full spatial lattice-convolution
  forcing (Eq. (35)), seven-harmonic decomposition with complete cancellation of $B, C, E$, and
  exact discrete 7-point Fourier projections.
- `Papers.arxiv_2003_02220.orderThree_stuartLandau_iff`, `orderThree_drift_eq_iff`,
  `orderThree_nonsecular_iff`: secular solvability equivalences deriving the Stuart–Landau
  equation (Eqs. (21) and (37)) and the higher-order drift equation (Eq. (38)).

## Source correspondence

- `hopf.tex`, Section 4 (Eq. (21)) and Appendix A (Eqs. (30), (32), and (35)–(38)).
-/

public section

namespace Papers.arxiv_2003_02220

open Real Complex

/-! ### Seven-Harmonic Algebra and Discrete Fourier Projection -/

private lemma auxDen_ne_zero {ν_c ω_c : ℝ} (hν : ν_c ≠ 0) (q : ℤ) :
    Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
  exact hν hre

private noncomputable def harmonic7 (N k_c : ℕ) (c : ℤ → ℂ) (n : Fin N) (θ : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-3 : ℤ) 3,
    c q * Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n θ))

private lemma harmonic7_eq_explicit (N k_c : ℕ) (c : ℤ → ℂ) (n : Fin N) (θ : ℝ) :
    harmonic7 N k_c c n θ =
      c 0 +
      c 1 * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      c (-1) * Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      c 2 * Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      c (-2) * Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      c 3 * Complex.exp (3 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      c (-3) * Complex.exp (-3 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
  unfold harmonic7
  rw [show (Finset.Icc (-3 : ℤ) 3 : Finset ℤ) = {0, 1, -1, 2, -2, 3, -3} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Int.reduceNeg, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Int.reduceEq, or_self,
    not_false_eq_true, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one,
    Int.cast_one, one_mul, Int.cast_neg, neg_one_mul, Int.cast_ofNat]
  have h2 : (-(2 : ℂ)) * Complex.I * Complex.ofReal (modePhase N k_c n θ) =
      -2 * Complex.I * Complex.ofReal (modePhase N k_c n θ) := by ring
  have h3 : (-(3 : ℂ)) * Complex.I * Complex.ofReal (modePhase N k_c n θ) =
      -3 * Complex.I * Complex.ofReal (modePhase N k_c n θ) := by ring
  rw [h2, h3]; ring

private noncomputable def solveAuxHarmonic7 (ν_c ω_c : ℝ) (N k_c : ℕ)
    (c : ℤ → ℂ) (n : Fin N) (θ : ℝ) : ℂ :=
  harmonic7 N k_c
    (fun q ↦ c q / (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c)) n θ

private lemma hasDerivAt_cexp_modePhase (ω_c : ℝ) (N k_c : ℕ) (n : Fin N) (q : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦
        Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * s))))
      ((q : ℂ) * Complex.I * Complex.ofReal ω_c *
        Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * t)))) t := by
  have hph : HasDerivAt (fun s : ℝ ↦ modePhase N k_c n (ω_c * s)) ω_c t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N +
        ω_c * s) ω_c t := by
      simpa using ((hasDerivAt_id t).const_mul ω_c).const_add
        ((k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N)
    simpa only [modePhase_def] using h1
  have harg : HasDerivAt
      (fun s : ℝ ↦ (q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * s)))
      ((q : ℂ) * Complex.I * Complex.ofReal ω_c) t := by
    simpa [Function.comp_def] using hph.ofReal_comp.const_mul ((q : ℂ) * Complex.I)
  simpa [mul_comm] using harg.cexp

private lemma solveAuxHarmonic7_hasDerivAt {ν_c : ℝ} (ω_c : ℝ) (hν : ν_c ≠ 0) (N k_c : ℕ)
    (c : ℤ → ℂ) (n : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ solveAuxHarmonic7 ν_c ω_c N k_c c n (ω_c * s))
      (harmonic7 N k_c c n (ω_c * t) -
        Complex.ofReal ν_c * solveAuxHarmonic7 ν_c ω_c N k_c c n (ω_c * t)) t := by
  have hterm : ∀ q ∈ Finset.Icc (-3 : ℤ) 3,
      HasDerivAt (fun s : ℝ ↦
          (c q / (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c)) *
            Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * s))))
        (c q * Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * t))) -
          Complex.ofReal ν_c *
            ((c q / (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c)) *
              Complex.exp ((q : ℂ) * Complex.I *
                Complex.ofReal (modePhase N k_c n (ω_c * t))))) t := by
    intro q _
    have hden := auxDen_ne_zero (ω_c := ω_c) hν q
    have hq : (c q / (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c)) *
        ((q : ℂ) * Complex.I * Complex.ofReal ω_c) =
        c q - Complex.ofReal ν_c *
          (c q / (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c)) := by
      field_simp [hden]; ring
    have hraw := (hasDerivAt_cexp_modePhase ω_c N k_c n q t).const_mul
      (c q / (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c))
    convert hraw using 1
    calc
      c q * Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * t))) -
          Complex.ofReal ν_c *
            ((c q / (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c)) *
              Complex.exp ((q : ℂ) * Complex.I *
                Complex.ofReal (modePhase N k_c n (ω_c * t)))) =
          (c q - Complex.ofReal ν_c *
            (c q / (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c))) *
            Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * t))) := by
            ring
      _ = _ := by rw [← hq]; ring
  have hsum := HasDerivAt.sum hterm
  have hfun : (fun s : ℝ ↦ solveAuxHarmonic7 ν_c ω_c N k_c c n (ω_c * s)) =
      ∑ q ∈ Finset.Icc (-3 : ℤ) 3, fun s : ℝ ↦
        (c q / (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c)) *
          Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * s))) := by
    ext s; simp [solveAuxHarmonic7, harmonic7]
  rw [hfun]
  convert hsum using 1
  unfold solveAuxHarmonic7 harmonic7
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma conv_harmonic7 {r : ℕ} {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (hper : ∀ x, H (x + Λ) = H x) {N : ℕ} (hN : N ≠ 0) (k_c : ℕ)
    (c : ℤ → ℂ) (n : Fin N) (θ : ℝ) :
    ∑ m : Fin N, harmonic7 N k_c c m θ *
      Complex.ofReal (iteratedDeriv r H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
        ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) =
    harmonic7 N k_c (fun q ↦ c q * derivModeSum r H Λ N (q * (k_c : ℤ))) n θ := by
  unfold harmonic7
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ derivModeSum_conv hΛ hper hN k_c n θ q (c q)

private lemma mul_harmonic3_harmonic5 (N k_c : ℕ) (a₀ a₁ am₁ b₀ b₁ bm₁ b₂ bm₂ : ℂ)
    (n : Fin N) (θ : ℝ) :
    (a₀ + a₁ * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      am₁ * Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))) *
    (b₀ + b₁ * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      bm₁ * Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      b₂ * Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      bm₂ * Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ))) =
    (a₀ * b₀ + a₁ * bm₁ + am₁ * b₁) +
    (a₀ * b₁ + a₁ * b₀ + am₁ * b₂) *
      Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    (a₀ * bm₁ + a₁ * bm₂ + am₁ * b₀) *
      Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    (a₀ * b₂ + a₁ * b₁) *
      Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    (a₀ * bm₂ + am₁ * bm₁) *
      Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    (a₁ * b₂) * Complex.exp (3 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
    (am₁ * bm₂) * Complex.exp (-3 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
  set E : ℂ := Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ))
  set E' : ℂ := Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))
  have hEE : E * E' = 1 := by dsimp [E, E']; rw [← Complex.exp_add]; simp
  have hE2 : Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) = E ^ 2 := by
    dsimp [E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hE2' : Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) = E' ^ 2 := by
    dsimp [E']; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hE3 : Complex.exp (3 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) = E ^ 3 := by
    dsimp [E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hE3' : Complex.exp (-3 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) = E' ^ 3 := by
    dsimp [E']; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hE2, hE2', hE3, hE3']
  linear_combination (a₁ * bm₁ + am₁ * b₁ + a₁ * bm₂ * E' + am₁ * b₂ * E) * hEE

private lemma sum_fin7_cexp_eq (d : ℤ) (hd1 : -6 ≤ d) (hd2 : d ≤ 6) :
    ∑ j : Fin 7,
      Complex.exp ((d : ℂ) * Complex.I * Complex.ofReal (2 * Real.pi * (j.1 : ℝ) / 7)) =
    if d = 0 then (7 : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp ((d : ℂ) * Complex.I * Complex.ofReal (2 * Real.pi / 7))
  have hpow : ∀ j : ℕ,
      Complex.exp ((d : ℂ) * Complex.I * Complex.ofReal (2 * Real.pi * (j : ℝ) / 7)) = ζ ^ j := by
    intro j; dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    Complex.exp ((d : ℂ) * Complex.I * Complex.ofReal (2 * Real.pi * (j : ℝ) / 7)))]
  simp_rw [hpow]
  by_cases hd : d = 0
  · subst hd; simp [ζ]
  · simp only [hd, ↓reduceIte]
    have hζ7 : ζ ^ 7 = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨d, by push_cast; ring⟩
    have hζ1 : ζ ≠ 1 := by
      intro h1; dsimp [ζ] at h1; rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have hmulC : ((d : ℝ) * (2 * Real.pi / 7) : ℂ) = (m : ℂ) * (2 * Real.pi) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        calc
          ((d : ℝ) * (2 * Real.pi / 7) : ℂ) * Complex.I
              = (d : ℂ) * Complex.I * Complex.ofReal (2 * Real.pi / 7) := by push_cast; ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = ((m : ℂ) * (2 * Real.pi)) * Complex.I := by ring
      have hmul : (d : ℝ) * (2 * Real.pi / 7) = (m : ℝ) * (2 * Real.pi) := by
        simpa using congrArg Complex.re hmulC
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hd_eq : (d : ℝ) = ((7 * m : ℤ) : ℝ) := by
        have h' : ((d : ℝ) / 7) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by linarith
        have h'' := mul_right_cancel₀ h2pi h'
        push_cast; linarith
      have hd_int : d = 7 * m := Int.cast_injective hd_eq
      omega
    rw [geom_sum_eq hζ1, hζ7, sub_self, zero_div]

/-- Exact discrete 7-point Fourier projection extracting the $e^{\mathrm{i} p \phi_n(\theta)}$
mode ($p \in \{-3, \dots, 3\}$) of a $2\pi$-periodic forcing function $f(\theta)$. -/
noncomputable def fourierMode7 (N k_c : ℕ) (n : Fin N) (p : ℤ) (f : ℝ → ℂ) : ℂ :=
  (1 / 7 : ℂ) * ∑ j : Fin 7,
    Complex.exp (-((p : ℂ) * Complex.I * Complex.ofReal (2 * Real.pi * (j.1 : ℝ) / 7))) *
      f (2 * Real.pi * (j.1 : ℝ) / 7 - (k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N)

private lemma fourierMode7_harmonic7 (N k_c : ℕ) (c : ℤ → ℂ) (n : Fin N)
    {p : ℤ} (hp1 : -3 ≤ p) (hp2 : p ≤ 3) :
    fourierMode7 N k_c n p (harmonic7 N k_c c n) = c p := by
  unfold fourierMode7 harmonic7
  have hswap :
      ∑ j : Fin 7,
          Complex.exp (-((p : ℂ) * Complex.I * Complex.ofReal (2 * Real.pi * (j.1 : ℝ) / 7))) *
            ∑ q ∈ Finset.Icc (-3 : ℤ) 3,
              c q * Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n
                (2 * Real.pi * (j.1 : ℝ) / 7 -
                  (k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N))) =
      ∑ q ∈ Finset.Icc (-3 : ℤ) 3,
          ∑ j : Fin 7,
            Complex.exp (-((p : ℂ) * Complex.I * Complex.ofReal (2 * Real.pi * (j.1 : ℝ) / 7))) *
              (c q * Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n
                (2 * Real.pi * (j.1 : ℝ) / 7 -
                  (k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N)))) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]
  have hmode : ∀ q ∈ Finset.Icc (-3 : ℤ) 3,
      ∑ j : Fin 7,
        Complex.exp (-((p : ℂ) * Complex.I * Complex.ofReal (2 * Real.pi * (j.1 : ℝ) / 7))) *
          (c q * Complex.exp ((q : ℂ) * Complex.I * Complex.ofReal (modePhase N k_c n
            (2 * Real.pi * (j.1 : ℝ) / 7 -
              (k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N)))) =
      if q = p then 7 * c q else 0 := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hph : ∀ j : Fin 7, modePhase N k_c n
        (2 * Real.pi * (j.1 : ℝ) / 7 - (k_c : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) =
        2 * Real.pi * (j.1 : ℝ) / 7 := fun j ↦ by rw [modePhase_def]; ring
    simp_rw [hph, show ∀ j : Fin 7,
        Complex.exp (-((p : ℂ) * Complex.I * Complex.ofReal (2 * Real.pi * (j.1 : ℝ) / 7))) *
          (c q * Complex.exp ((q : ℂ) * Complex.I *
            Complex.ofReal (2 * Real.pi * (j.1 : ℝ) / 7))) =
        c q * Complex.exp (((q - p : ℤ) : ℂ) * Complex.I *
          Complex.ofReal (2 * Real.pi * (j.1 : ℝ) / 7)) from fun j ↦ by
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring]
    rw [← Finset.mul_sum, sum_fin7_cexp_eq (q - p) (by omega) (by omega)]
    by_cases hqp : q = p
    · subst hqp; simp [mul_comm]
    · have hne : q - p ≠ 0 := sub_ne_zero.mpr hqp
      simp [hqp, hne]
  rw [Finset.sum_congr rfl hmode, Finset.sum_ite_eq']
  have hmem : p ∈ Finset.Icc (-3 : ℤ) 3 := Finset.mem_Icc.mpr ⟨hp1, hp2⟩
  simp [hmem]

/-! ### Second-Order Auxiliary ODEs and Third-Order Wave-Field PDE -/

/-- Second-order droplet displacement ansatz $x_n^{(2)}$ (Appendix A):
$x_n^{(2)} = E + (C e^{\mathrm{i}\phi_n} + \mathrm{c.c.}) +
(\tilde{a}_1 A^2 e^{2\mathrm{i}\phi_n} + \mathrm{c.c.})$. -/
noncomputable def x2Ansatz (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A C : ℂ) (E : ℝ) (n : Fin N) (θ : ℝ) : ℂ :=
  Complex.ofReal E +
  C * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
  starRingEnd ℂ C * Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
  a1TildeCoeff H Λ ν_c ω_c N k_c * A ^ 2 *
    Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
  starRingEnd ℂ (a1TildeCoeff H Λ ν_c ω_c N k_c * A ^ 2) *
    Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ))

/-- Second-order auxiliary variable $Z_n$ solving $\partial_t Z_n + \nu_c Z_n = x_n^{(2)}$
(Eq. (30) and Appendix A). -/
noncomputable def Z2Ansatz (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A C : ℂ) (E : ℝ) (n : Fin N) (θ : ℝ) : ℂ :=
  Complex.ofReal (E / ν_c) +
  (C / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)) *
    Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
  (starRingEnd ℂ C / (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c)) *
    Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
  (a1TildeCoeff H Λ ν_c ω_c N k_c * A ^ 2 /
      (Complex.ofReal ν_c + 2 * Complex.I * Complex.ofReal ω_c)) *
    Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
  (starRingEnd ℂ (a1TildeCoeff H Λ ν_c ω_c N k_c * A ^ 2) /
      (Complex.ofReal ν_c - 2 * Complex.I * Complex.ofReal ω_c)) *
    Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ))

/-- Verification that $Y_n$ solves $\partial_t Y_n + \nu_c Y_n = \frac{1}{2}(x_n^{(1)})^2$
(Eqs. (30) and (32)). -/
theorem Y2Ansatz_solves_auxODE {ν_c ω_c : ℝ} (hν : ν_c ≠ 0) (N k_c : ℕ)
    (A : ℂ) (B : ℝ) (n : Fin N) (t : ℝ) :
    deriv (fun s : ℝ ↦ Y2Ansatz ν_c ω_c N k_c A B n (ω_c * s)) t +
      Complex.ofReal ν_c * Y2Ansatz ν_c ω_c N k_c A B n (ω_c * t) =
    Complex.ofReal (1 / 2) * x1Ansatz N k_c A B n (ω_c * t) ^ 2 := by
  let c : ℤ → ℂ := fun q ↦
    if q = 0 then Complex.ofReal (Complex.normSq A) + Complex.ofReal (B ^ 2 / 2)
    else if q = 1 then Complex.ofReal B * A
    else if q = -1 then Complex.ofReal B * starRingEnd ℂ A
    else if q = 2 then Complex.ofReal (1 / 2) * A ^ 2
    else if q = -2 then Complex.ofReal (1 / 2) * starRingEnd ℂ A ^ 2
    else 0
  have hY : ∀ θ : ℝ, Y2Ansatz ν_c ω_c N k_c A B n θ = solveAuxHarmonic7 ν_c ω_c N k_c c n θ := by
    intro θ
    rw [Y2Ansatz_def, solveAuxHarmonic7, harmonic7_eq_explicit]
    dsimp [c]; push_cast; ring
  have hF : harmonic7 N k_c c n (ω_c * t) =
      Complex.ofReal (1 / 2) * x1Ansatz N k_c A B n (ω_c * t) ^ 2 := by
    set E : ℂ := Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * t)))
    set E' : ℂ := Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * t)))
    have hEE : E * E' = 1 := by dsimp [E, E']; rw [← Complex.exp_add]; simp
    have hE2 : Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * t))) =
        E ^ 2 := by dsimp [E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hE2' : Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n (ω_c * t))) =
        E' ^ 2 := by dsimp [E']; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [harmonic7_eq_explicit, x1Ansatz_def]; dsimp [c]
    rw [hE2, hE2', ← Complex.mul_conj A]
    push_cast; linear_combination -(A * starRingEnd ℂ A) * hEE
  have hd := (solveAuxHarmonic7_hasDerivAt ω_c hν N k_c c n t).deriv
  have hfun : (fun s : ℝ ↦ Y2Ansatz ν_c ω_c N k_c A B n (ω_c * s)) =
      fun s : ℝ ↦ solveAuxHarmonic7 ν_c ω_c N k_c c n (ω_c * s) := funext fun s ↦ hY (ω_c * s)
  rw [hfun, hd, hY (ω_c * t), sub_add_cancel, hF]

/-- Verification that $Z_n$ solves $\partial_t Z_n + \nu_c Z_n = x_n^{(2)}$ (Eq. (30)). -/
theorem Z2Ansatz_solves_auxODE {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ} (hν : ν_c ≠ 0) (N k_c : ℕ)
    (A C : ℂ) (E : ℝ) (n : Fin N) (t : ℝ) :
    deriv (fun s : ℝ ↦ Z2Ansatz H Λ ν_c ω_c N k_c A C E n (ω_c * s)) t +
      Complex.ofReal ν_c * Z2Ansatz H Λ ν_c ω_c N k_c A C E n (ω_c * t) =
    x2Ansatz H Λ ν_c ω_c N k_c A C E n (ω_c * t) := by
  let c : ℤ → ℂ := fun q ↦
    if q = 0 then Complex.ofReal E
    else if q = 1 then C
    else if q = -1 then starRingEnd ℂ C
    else if q = 2 then a1TildeCoeff H Λ ν_c ω_c N k_c * A ^ 2
    else if q = -2 then starRingEnd ℂ (a1TildeCoeff H Λ ν_c ω_c N k_c * A ^ 2)
    else 0
  have hZ : ∀ θ : ℝ, Z2Ansatz H Λ ν_c ω_c N k_c A C E n θ =
      solveAuxHarmonic7 ν_c ω_c N k_c c n θ := by
    intro θ
    rw [Z2Ansatz, solveAuxHarmonic7, harmonic7_eq_explicit]
    dsimp [c]; push_cast; ring
  have hF : harmonic7 N k_c c n (ω_c * t) = x2Ansatz H Λ ν_c ω_c N k_c A C E n (ω_c * t) := by
    rw [harmonic7_eq_explicit, x2Ansatz]; dsimp [c]; ring
  have hd := (solveAuxHarmonic7_hasDerivAt ω_c hν N k_c c n t).deriv
  have hfun : (fun s : ℝ ↦ Z2Ansatz H Λ ν_c ω_c N k_c A C E n (ω_c * s)) =
      fun s : ℝ ↦ solveAuxHarmonic7 ν_c ω_c N k_c c n (ω_c * s) := funext fun s ↦ hZ (ω_c * s)
  rw [hfun, hd, hZ (ω_c * t), sub_add_cancel, hF]

private noncomputable def P3ForceCoeff (ν_c ω_c : ℝ) (A dA : ℂ) (B dB : ℝ) (q : ℤ) : ℂ :=
  if q = 0 then Complex.ofReal ((dB - B) / ν_c)
  else if q = 1 then (dA - A) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)
  else if q = -1 then
    (starRingEnd ℂ dA - starRingEnd ℂ A) / (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c)
  else 0

private noncomputable def U3ForceCoeff (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A C : ℂ) (B E dD : ℝ) (q : ℤ) : ℂ :=
  let K : ℂ := a1TildeCoeff H Λ ν_c ω_c N k_c * A ^ 2
  if q = 0 then
    Complex.ofReal B * Complex.ofReal E + A * starRingEnd ℂ C + starRingEnd ℂ A * C -
      Complex.ofReal dD * Complex.ofReal (B / ν_c)
  else if q = 1 then
    Complex.ofReal B * C + A * Complex.ofReal E + starRingEnd ℂ A * K -
      Complex.ofReal dD * (A / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c))
  else if q = -1 then
    Complex.ofReal B * starRingEnd ℂ C + starRingEnd ℂ A * Complex.ofReal E + A * starRingEnd ℂ K -
      Complex.ofReal dD * (starRingEnd ℂ A / (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c))
  else if q = 2 then Complex.ofReal B * K + A * C
  else if q = -2 then Complex.ofReal B * starRingEnd ℂ K + starRingEnd ℂ A * starRingEnd ℂ C
  else if q = 3 then A * K
  else if q = -3 then starRingEnd ℂ A * starRingEnd ℂ K
  else 0

private noncomputable def W3ForceCoeff (A : ℂ) (B : ℝ) (q : ℤ) : ℂ :=
  let nA : ℂ := A * starRingEnd ℂ A
  let raw : ℂ :=
    if q = 0 then Complex.ofReal B ^ 3 + 6 * Complex.ofReal B * nA
    else if q = 1 then 3 * Complex.ofReal B ^ 2 * A + 3 * nA * A
    else if q = -1 then 3 * Complex.ofReal B ^ 2 * starRingEnd ℂ A + 3 * nA * starRingEnd ℂ A
    else if q = 2 then 3 * Complex.ofReal B * A ^ 2
    else if q = -2 then 3 * Complex.ofReal B * starRingEnd ℂ A ^ 2
    else if q = 3 then A ^ 3
    else if q = -3 then starRingEnd ℂ A ^ 3
    else 0
  (-(1 / 6 : ℂ)) * raw

/-- First $O(\varepsilon^3)$ auxiliary variable $P_m$ solving
$\partial_t P_m + \nu_c P_m = \partial_T X_m - X_m$ (Eq. (36)). -/
noncomputable def P3Ansatz (ν_c ω_c : ℝ) (N k_c : ℕ) (A dA : ℂ) (B dB : ℝ)
    (m : Fin N) (θ : ℝ) : ℂ :=
  solveAuxHarmonic7 ν_c ω_c N k_c (P3ForceCoeff ν_c ω_c A dA B dB) m θ

/-- Second $O(\varepsilon^3)$ auxiliary variable $U_m$ solving
$\partial_t U_m + \nu_c U_m = x_m^{(1)} x_m^{(2)} - D'(T) X_m$ (Eq. (36)). -/
noncomputable def U3Ansatz (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A C : ℂ) (B E dD : ℝ) (m : Fin N) (θ : ℝ) : ℂ :=
  solveAuxHarmonic7 ν_c ω_c N k_c (U3ForceCoeff H Λ ν_c ω_c N k_c A C B E dD) m θ

/-- Third $O(\varepsilon^3)$ auxiliary variable $W_m$ solving
$\partial_t W_m + \nu_c W_m = -\frac{1}{6}(x_m^{(1)})^3$ (Eq. (36)). -/
noncomputable def W3Ansatz (ν_c ω_c : ℝ) (N k_c : ℕ) (A : ℂ) (B : ℝ)
    (m : Fin N) (θ : ℝ) : ℂ :=
  solveAuxHarmonic7 ν_c ω_c N k_c (W3ForceCoeff A B) m θ

/-- Explicit closed-form formula for $P_m$ (Eq. (36)). -/
theorem P3Ansatz_eq (ν_c ω_c : ℝ) (N k_c : ℕ) (A dA : ℂ) (B dB : ℝ) (m : Fin N) (θ : ℝ) :
    P3Ansatz ν_c ω_c N k_c A dA B dB m θ =
      Complex.ofReal ((dB - B) / ν_c) / Complex.ofReal ν_c +
      ((dA - A) / (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) /
        (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c)) *
        Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
      ((starRingEnd ℂ dA - starRingEnd ℂ A) /
        (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c) /
        (Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c)) *
        Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c m θ)) := by
  unfold P3Ansatz solveAuxHarmonic7
  rw [harmonic7_eq_explicit]
  unfold P3ForceCoeff
  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul, Int.cast_neg, neg_one_mul,
    ↓reduceIte, Int.reduceNeg, Int.reduceEq, zero_div, zero_mul]
  ring

/-- Vanishing of $U_m$ when $A = 0$ and $B = 0$. -/
theorem U3Ansatz_zero (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ) (C : ℂ) (E dD : ℝ)
    (m : Fin N) (θ : ℝ) :
    U3Ansatz H Λ ν_c ω_c N k_c 0 C 0 E dD m θ = 0 := by
  unfold U3Ansatz solveAuxHarmonic7
  rw [harmonic7_eq_explicit]
  unfold U3ForceCoeff
  simp only [↓reduceIte, Int.reduceNeg, Int.reduceEq, map_zero, Complex.ofReal_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero, sub_zero, zero_div]

/-- Vanishing of $W_m$ when $A = 0$ and $B = 0$. -/
theorem W3Ansatz_zero (ν_c ω_c : ℝ) (N k_c : ℕ) (m : Fin N) (θ : ℝ) :
    W3Ansatz ν_c ω_c N k_c 0 0 m θ = 0 := by
  unfold W3Ansatz solveAuxHarmonic7
  rw [harmonic7_eq_explicit]
  unfold W3ForceCoeff
  simp only [↓reduceIte, Int.reduceNeg, Int.reduceEq, map_zero, Complex.ofReal_zero,
    zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
    zero_mul, mul_zero, add_zero, zero_div]

private lemma harmonic7_P3Force (ν_c ω_c : ℝ) (N k_c : ℕ) (A dA : ℂ) (B dB : ℝ)
    (m : Fin N) (θ : ℝ) :
    harmonic7 N k_c (P3ForceCoeff ν_c ω_c A dA B dB) m θ =
      X1Ansatz ν_c ω_c N k_c dA dB m θ - X1Ansatz ν_c ω_c N k_c A B m θ := by
  rw [harmonic7_eq_explicit, X1Ansatz_def, X1Ansatz_def]
  unfold P3ForceCoeff; push_cast; ring

private lemma harmonic7_U3Force (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A C : ℂ) (B E dD : ℝ) (m : Fin N) (θ : ℝ) :
    harmonic7 N k_c (U3ForceCoeff H Λ ν_c ω_c N k_c A C B E dD) m θ =
      x1Ansatz N k_c A B m θ * x2Ansatz H Λ ν_c ω_c N k_c A C E m θ -
        Complex.ofReal dD * X1Ansatz ν_c ω_c N k_c A B m θ := by
  rw [harmonic7_eq_explicit, x1Ansatz_def, X1Ansatz_def, x2Ansatz, mul_harmonic3_harmonic5]
  unfold U3ForceCoeff
  simp only [↓reduceIte, Int.reduceNeg, Int.reduceEq]
  ring

private lemma harmonic7_W3Force (N k_c : ℕ) (A : ℂ) (B : ℝ) (m : Fin N) (θ : ℝ) :
    harmonic7 N k_c (W3ForceCoeff A B) m θ =
      -(1 / 6 : ℂ) * x1Ansatz N k_c A B m θ ^ 3 := by
  have hsq : x1Ansatz N k_c A B m θ ^ 2 =
      (Complex.ofReal B ^ 2 + 2 * A * starRingEnd ℂ A) +
      (2 * Complex.ofReal B * A) *
        Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
      (2 * Complex.ofReal B * starRingEnd ℂ A) *
        Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
      A ^ 2 * Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c m θ)) +
      starRingEnd ℂ A ^ 2 *
        Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c m θ)) := by
    rw [sq, x1Ansatz_def]
    have hm := mul_harmonic3_harmonic5 N k_c (Complex.ofReal B) A (starRingEnd ℂ A)
      (Complex.ofReal B) A (starRingEnd ℂ A) 0 0 m θ
    simp only [zero_mul, mul_zero, add_zero] at hm
    rw [hm]; ring
  rw [show x1Ansatz N k_c A B m θ ^ 3 =
      x1Ansatz N k_c A B m θ * x1Ansatz N k_c A B m θ ^ 2 by ring, hsq, x1Ansatz_def,
    mul_harmonic3_harmonic5, harmonic7_eq_explicit]
  unfold W3ForceCoeff
  simp only [↓reduceIte, Int.reduceNeg, Int.reduceEq]
  ring

/-- First-order particular wave field
$h^{(1)}(x, t) = -\sum_{m=1}^N X_m(t)\mathcal{H}'(x - x_m^{(0)})$ (Eq. (26)). -/
noncomputable def orderOneWave (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A : ℂ) (B D : ℝ) (ξ t : ℝ) : ℂ :=
  -∑ m : Fin N, X1Ansatz ν_c ω_c N k_c A B m (ω_c * t) *
    Complex.ofReal (deriv H (ξ - (steadyPosition Λ N m + D)))

/-- Slow-time derivative $\partial_T h^{(1)}$ accounting for both $\partial_T X_m$ and the
moving equilibrium $x_m^{(0)}(T) = m\delta + D(T)$ (Eq. (36)). -/
noncomputable def orderOneWave_dT (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A dA : ℂ) (B dB D dD : ℝ) (ξ t : ℝ) : ℂ :=
  -∑ m : Fin N, X1Ansatz ν_c ω_c N k_c dA dB m (ω_c * t) *
      Complex.ofReal (deriv H (ξ - (steadyPosition Λ N m + D))) +
    Complex.ofReal dD * ∑ m : Fin N, X1Ansatz ν_c ω_c N k_c A B m (ω_c * t) *
      Complex.ofReal (iteratedDeriv 2 H (ξ - (steadyPosition Λ N m + D)))

/-- Particular inhomogeneous $O(\varepsilon^3)$ wave field $h^{(3)}_{\mathrm{inhom}}$
constructed from the three auxiliary variables $P_m, U_m, W_m$ (Eq. (36)). -/
noncomputable def orderThreeWaveInhom (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A dA C : ℂ) (B dB E D dD : ℝ) (ξ t : ℝ) : ℂ :=
  ∑ m : Fin N,
    (P3Ansatz ν_c ω_c N k_c A dA B dB m (ω_c * t) *
        Complex.ofReal (deriv H (ξ - (steadyPosition Λ N m + D))) +
      U3Ansatz H Λ ν_c ω_c N k_c A C B E dD m (ω_c * t) *
        Complex.ofReal (iteratedDeriv 2 H (ξ - (steadyPosition Λ N m + D))) +
      W3Ansatz ν_c ω_c N k_c A B m (ω_c * t) *
        Complex.ofReal (iteratedDeriv 3 H (ξ - (steadyPosition Λ N m + D))))

/-- Exact PDE verification for Eq. (36): the inhomogeneous $O(\varepsilon^3)$ wave field
`orderThreeWaveInhom` satisfies
$\partial_t h^{(3)}_{\mathrm{inhom}} + \nu_c h^{(3)}_{\mathrm{inhom}}
= -(\partial_T h^{(1)} - h^{(1)}) + \sum_{m=1}^N \{ x_m^{(1)} x_m^{(2)} \mathcal{H}''(x - x_m^{(0)})
- \frac{1}{6}(x_m^{(1)})^3 \mathcal{H}'''(x - x_m^{(0)}) \}$. -/
theorem orderThreeWaveInhom_solves_pde {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ} (hν : ν_c ≠ 0)
    (N k_c : ℕ) (A dA C : ℂ) (B dB E D dD : ℝ) (ξ t : ℝ) :
    deriv (fun τ : ℝ ↦ orderThreeWaveInhom H Λ ν_c ω_c N k_c A dA C B dB E D dD ξ τ) t +
      Complex.ofReal ν_c * orderThreeWaveInhom H Λ ν_c ω_c N k_c A dA C B dB E D dD ξ t =
    -(orderOneWave_dT H Λ ν_c ω_c N k_c A dA B dB D dD ξ t -
        orderOneWave H Λ ν_c ω_c N k_c A B D ξ t) +
      ∑ m : Fin N,
        (x1Ansatz N k_c A B m (ω_c * t) * x2Ansatz H Λ ν_c ω_c N k_c A C E m (ω_c * t) *
            Complex.ofReal (iteratedDeriv 2 H (ξ - (steadyPosition Λ N m + D))) -
          (1 / 6 : ℂ) * x1Ansatz N k_c A B m (ω_c * t) ^ 3 *
            Complex.ofReal (iteratedDeriv 3 H (ξ - (steadyPosition Λ N m + D)))) := by
  have hd_term : ∀ m ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun τ : ℝ ↦
          P3Ansatz ν_c ω_c N k_c A dA B dB m (ω_c * τ) *
            Complex.ofReal (deriv H (ξ - (steadyPosition Λ N m + D))) +
          U3Ansatz H Λ ν_c ω_c N k_c A C B E dD m (ω_c * τ) *
            Complex.ofReal (iteratedDeriv 2 H (ξ - (steadyPosition Λ N m + D))) +
          W3Ansatz ν_c ω_c N k_c A B m (ω_c * τ) *
            Complex.ofReal (iteratedDeriv 3 H (ξ - (steadyPosition Λ N m + D))))
        ((harmonic7 N k_c (P3ForceCoeff ν_c ω_c A dA B dB) m (ω_c * t) -
            Complex.ofReal ν_c * P3Ansatz ν_c ω_c N k_c A dA B dB m (ω_c * t)) *
            Complex.ofReal (deriv H (ξ - (steadyPosition Λ N m + D))) +
          (harmonic7 N k_c (U3ForceCoeff H Λ ν_c ω_c N k_c A C B E dD) m (ω_c * t) -
            Complex.ofReal ν_c * U3Ansatz H Λ ν_c ω_c N k_c A C B E dD m (ω_c * t)) *
            Complex.ofReal (iteratedDeriv 2 H (ξ - (steadyPosition Λ N m + D))) +
          (harmonic7 N k_c (W3ForceCoeff A B) m (ω_c * t) -
            Complex.ofReal ν_c * W3Ansatz ν_c ω_c N k_c A B m (ω_c * t)) *
            Complex.ofReal (iteratedDeriv 3 H (ξ - (steadyPosition Λ N m + D)))) t := fun m _ ↦
    (((solveAuxHarmonic7_hasDerivAt ω_c hν N k_c _ m t).mul_const _).add
      ((solveAuxHarmonic7_hasDerivAt ω_c hν N k_c _ m t).mul_const _)).add
      ((solveAuxHarmonic7_hasDerivAt ω_c hν N k_c _ m t).mul_const _)
  have hd_sum := HasDerivAt.sum hd_term
  have hfun : (fun τ : ℝ ↦ orderThreeWaveInhom H Λ ν_c ω_c N k_c A dA C B dB E D dD ξ τ) =
      ∑ m : Fin N, fun τ : ℝ ↦
        P3Ansatz ν_c ω_c N k_c A dA B dB m (ω_c * τ) *
            Complex.ofReal (deriv H (ξ - (steadyPosition Λ N m + D))) +
          U3Ansatz H Λ ν_c ω_c N k_c A C B E dD m (ω_c * τ) *
            Complex.ofReal (iteratedDeriv 2 H (ξ - (steadyPosition Λ N m + D))) +
          W3Ansatz ν_c ω_c N k_c A B m (ω_c * τ) *
            Complex.ofReal (iteratedDeriv 3 H (ξ - (steadyPosition Λ N m + D))) := by
    ext τ; simp [orderThreeWaveInhom]
  rw [hfun, hd_sum.deriv]
  unfold orderThreeWaveInhom orderOneWave_dT orderOneWave
  simp_rw [harmonic7_P3Force, harmonic7_U3Force, harmonic7_W3Force]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hrhs :
      -(-∑ m : Fin N, X1Ansatz ν_c ω_c N k_c dA dB m (ω_c * t) *
          Complex.ofReal (deriv H (ξ - (steadyPosition Λ N m + D))) +
        ∑ m : Fin N, Complex.ofReal dD * (X1Ansatz ν_c ω_c N k_c A B m (ω_c * t) *
          Complex.ofReal (iteratedDeriv 2 H (ξ - (steadyPosition Λ N m + D)))) -
        -∑ m : Fin N, X1Ansatz ν_c ω_c N k_c A B m (ω_c * t) *
          Complex.ofReal (deriv H (ξ - (steadyPosition Λ N m + D)))) +
      ∑ m : Fin N,
        (x1Ansatz N k_c A B m (ω_c * t) * x2Ansatz H Λ ν_c ω_c N k_c A C E m (ω_c * t) *
            Complex.ofReal (iteratedDeriv 2 H (ξ - (steadyPosition Λ N m + D))) -
          (1 / 6 : ℂ) * x1Ansatz N k_c A B m (ω_c * t) ^ 3 *
            Complex.ofReal (iteratedDeriv 3 H (ξ - (steadyPosition Λ N m + D)))) =
      ∑ m : Fin N,
        ((X1Ansatz ν_c ω_c N k_c dA dB m (ω_c * t) - X1Ansatz ν_c ω_c N k_c A B m (ω_c * t)) *
            Complex.ofReal (deriv H (ξ - (steadyPosition Λ N m + D))) +
          (x1Ansatz N k_c A B m (ω_c * t) * x2Ansatz H Λ ν_c ω_c N k_c A C E m (ω_c * t) -
              Complex.ofReal dD * X1Ansatz ν_c ω_c N k_c A B m (ω_c * t)) *
            Complex.ofReal (iteratedDeriv 2 H (ξ - (steadyPosition Λ N m + D))) +
          (-(1 / 6 : ℂ) * x1Ansatz N k_c A B m (ω_c * t) ^ 3) *
            Complex.ofReal (iteratedDeriv 3 H (ξ - (steadyPosition Λ N m + D)))) := by
    rw [sub_neg_eq_add, neg_add, neg_add, neg_neg]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

/-! ### Full $O(\varepsilon^3)$ Spatial-Convolution Forcing and Solvability -/

/-- Full inhomogeneous $O(\varepsilon^3)$ forcing on the right-hand side of
$\mathcal{L}_n \mathbf{x}^{(3)}$ derived directly from Eqs. (35)–(36) via spatial lattice
convolutions over `Fin N`. -/
noncomputable def orderThreeForcing (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A dA C : ℂ) (B dB E dD : ℝ) (n : Fin N) (θ : ℝ) : ℂ :=
  -(Complex.ofReal dB +
      (2 * Complex.I * Complex.ofReal ω_c + 1) * dA *
        Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      (-2 * Complex.I * Complex.ofReal ω_c + 1) * starRingEnd ℂ dA *
        Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))) -
  ∑ m : Fin N,
    (P3Ansatz ν_c ω_c N k_c A dA B dB m θ *
        Complex.ofReal (iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) +
      U3Ansatz H Λ ν_c ω_c N k_c A C B E dD m θ *
        Complex.ofReal (iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) +
      W3Ansatz ν_c ω_c N k_c A B m θ *
        Complex.ofReal (iteratedDeriv 4 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N))) -
  x1Ansatz N k_c A B n θ *
    ∑ m : Fin N,
      (Complex.ofReal (1 / ν_c ^ 2) *
          Complex.ofReal (iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
            ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) +
        Complex.ofReal (dD / ν_c ^ 2) *
          Complex.ofReal (iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
            ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) +
        Y2Ansatz ν_c ω_c N k_c A B m θ *
          Complex.ofReal (iteratedDeriv 4 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
            ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) -
        Z2Ansatz H Λ ν_c ω_c N k_c A C E m θ *
          Complex.ofReal (iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
            ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N))) +
  Complex.ofReal (1 / 2) * x1Ansatz N k_c A B n θ ^ 2 *
    ∑ m : Fin N,
      X1Ansatz ν_c ω_c N k_c A B m θ *
        Complex.ofReal (iteratedDeriv 4 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) +
  x2Ansatz H Λ ν_c ω_c N k_c A C E n θ *
    ∑ m : Fin N,
      X1Ansatz ν_c ω_c N k_c A B m θ *
        Complex.ofReal (iteratedDeriv 3 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) -
  Complex.ofReal (1 / (6 * ν_c)) * x1Ansatz N k_c A B n θ ^ 3 *
    ∑ m : Fin N,
      Complex.ofReal (iteratedDeriv 4 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
        ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N))

/-- Constant ($q = 0$) secular Fourier projection of the full $O(\varepsilon^3)$ forcing
`orderThreeForcing` (Eqs. (35)–(36) and (38)). -/
noncomputable def orderThreeMode0Forcing (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A dA C : ℂ) (B dB E dD : ℝ) (n : Fin N) : ℂ :=
  fourierMode7 N k_c n 0 (orderThreeForcing H Λ ν_c ω_c N k_c A dA C B dB E dD n)

/-- Fundamental ($q = 1$, $e^{\mathrm{i}\phi_n}$) secular Fourier projection of the full
$O(\varepsilon^3)$ forcing `orderThreeForcing` (Eqs. (35)–(37)). -/
noncomputable def orderThreeMode1Forcing (H : ℝ → ℝ) (Λ ν_c ω_c : ℝ) (N k_c : ℕ)
    (A dA C : ℂ) (B dB E dD : ℝ) (n : Fin N) : ℂ :=
  fourierMode7 N k_c n 1 (orderThreeForcing H Λ ν_c ω_c N k_c A dA C B dB E dD n)

/-- Full seven-harmonic decomposition of the $O(\varepsilon^3)$ spatial-convolution forcing
`orderThreeForcing` (Eqs. (35)–(36)): for even $\Lambda$-periodic $\mathcal{H}$, all $B, C, E$
contributions cancel identically from the resonant $e^{\pm \mathrm{i}\phi_n}$ harmonics (yielding
$-\alpha_1 A'(T) + \alpha_2 A - \alpha_3 |A|^2 A$ once Eq. (34) holds), and all $B, E, \tilde{a}_1$
contributions cancel identically from the constant harmonic (yielding
$2 a_2 \mathrm{Re}[A^* C] - \alpha_0 B'(T)$). -/
theorem orderThreeForcing_eq_harmonic_expansion {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ}
    (hΛ : Λ ≠ 0) (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k_c : ℕ) (A dA C : ℂ) (B dB E dD : ℝ) (n : Fin N) :
    ∃ c₂ c₂' c₃ c₃' : ℂ, ∀ θ : ℝ,
      orderThreeForcing H Λ ν_c ω_c N k_c A dA C B dB E dD n θ =
        Complex.ofReal (2 * a2Coeff H Λ ν_c ω_c N k_c * (starRingEnd ℂ A * C).re -
            alpha0Coeff H Λ ν_c N * dB) +
        (-(alpha1Coeff H Λ ν_c ω_c N k_c * dA) + alpha2Coeff H Λ ν_c ω_c N k_c * A -
            alpha3Coeff H Λ ν_c ω_c N k_c * Complex.ofReal (Complex.normSq A) * A +
            (Complex.ofReal dD -
              Complex.ofReal (a2Coeff H Λ ν_c ω_c N k_c / alpha0Coeff H Λ ν_c N *
                Complex.normSq A)) *
              A * derivModeSum 3 H Λ N (k_c : ℤ) /
                (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) ^ 2) *
          Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        starRingEnd ℂ
          (-(alpha1Coeff H Λ ν_c ω_c N k_c * dA) + alpha2Coeff H Λ ν_c ω_c N k_c * A -
            alpha3Coeff H Λ ν_c ω_c N k_c * Complex.ofReal (Complex.normSq A) * A +
            (Complex.ofReal dD -
              Complex.ofReal (a2Coeff H Λ ν_c ω_c N k_c / alpha0Coeff H Λ ν_c N *
                Complex.normSq A)) *
              A * derivModeSum 3 H Λ N (k_c : ℤ) /
                (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) ^ 2) *
          Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        c₂ * Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        c₂' * Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        c₃ * Complex.exp (3 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        c₃' * Complex.exp (-3 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
  set z₁ : ℂ := Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c
  set z₁' : ℂ := Complex.ofReal ν_c - Complex.I * Complex.ofReal ω_c
  set z₂ : ℂ := Complex.ofReal ν_c + 2 * Complex.I * Complex.ofReal ω_c
  set z₂' : ℂ := Complex.ofReal ν_c - 2 * Complex.I * Complex.ofReal ω_c
  set H2 := derivModeSum 2 H Λ N
  set H3 := derivModeSum 3 H Λ N
  set H4 := derivModeSum 4 H Λ N
  set K : ℂ := a1TildeCoeff H Λ ν_c ω_c N k_c * A ^ 2
  have hH2_0 : H2 0 = Complex.ofReal (dctCoeff H Λ N 0) :=
    derivModeSum_two_eq_dctCoeff hΛ heven hper hN 0
  have hH2_1 : H2 (k_c : ℤ) = Complex.ofReal (dctCoeff H Λ N k_c) :=
    derivModeSum_two_eq_dctCoeff hΛ heven hper hN k_c
  have hH2_m1 : H2 (-(k_c : ℤ)) = Complex.ofReal (dctCoeff H Λ N k_c) := by
    change derivModeSum 2 H Λ N (-(k_c : ℤ)) = _
    rw [derivModeSum_neg, derivModeSum_two_eq_dctCoeff hΛ heven hper hN k_c, Complex.conj_ofReal]
  have hH3_0 : H3 0 = 0 := derivModeSum_three_zero hΛ heven hper hN
  have hconv_const : ∀ (r : ℕ) (c : ℂ),
      (∑ m : Fin N, c * Complex.ofReal (iteratedDeriv r H
        (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N))) =
      c * derivModeSum r H Λ N 0 := by
    intro r c
    have h := derivModeSum_conv (r := r) hΛ hper hN k_c n 0 0 c
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one] at h
    exact h
  let yC : ℤ → ℂ := fun q ↦
    if q = 0 then Complex.ofReal (1 / ν_c) *
      (Complex.ofReal (Complex.normSq A) + Complex.ofReal (B ^ 2 / 2))
    else if q = 1 then Complex.ofReal B * (A / z₁)
    else if q = -1 then Complex.ofReal B * (starRingEnd ℂ A / z₁')
    else if q = 2 then Complex.ofReal (1 / 2) * (A ^ 2 / z₂)
    else if q = -2 then Complex.ofReal (1 / 2) * (starRingEnd ℂ A ^ 2 / z₂')
    else 0
  let zC : ℤ → ℂ := fun q ↦
    if q = 0 then Complex.ofReal (E / ν_c)
    else if q = 1 then C / z₁
    else if q = -1 then starRingEnd ℂ C / z₁'
    else if q = 2 then K / z₂
    else if q = -2 then starRingEnd ℂ K / z₂'
    else 0
  let xC : ℤ → ℂ := fun q ↦
    if q = 0 then Complex.ofReal (B / ν_c)
    else if q = 1 then A / z₁
    else if q = -1 then starRingEnd ℂ A / z₁'
    else 0
  have hY7 : ∀ m θ, Y2Ansatz ν_c ω_c N k_c A B m θ = harmonic7 N k_c yC m θ := fun m θ ↦ by
    rw [Y2Ansatz_def, harmonic7_eq_explicit]; dsimp [yC, z₁, z₁', z₂, z₂']; ring
  have hZ7 : ∀ m θ, Z2Ansatz H Λ ν_c ω_c N k_c A C E m θ = harmonic7 N k_c zC m θ := fun m θ ↦ by
    rw [Z2Ansatz, harmonic7_eq_explicit]; dsimp [zC, K, z₁, z₁', z₂, z₂']; ring
  have hX7 : ∀ m θ, X1Ansatz ν_c ω_c N k_c A B m θ = harmonic7 N k_c xC m θ := fun m θ ↦ by
    rw [X1Ansatz_def, harmonic7_eq_explicit]; dsimp [xC, z₁, z₁']; ring
  let p0 : ℂ := P3ForceCoeff ν_c ω_c A dA B dB 0 / Complex.ofReal ν_c * H2 0
  let p1 : ℂ := P3ForceCoeff ν_c ω_c A dA B dB 1 / z₁ * H2 (k_c : ℤ)
  let pm1 : ℂ := P3ForceCoeff ν_c ω_c A dA B dB (-1) / z₁' * H2 (-(k_c : ℤ))
  let uq (q : ℤ) : ℂ := U3ForceCoeff H Λ ν_c ω_c N k_c A C B E dD q /
    (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c) * H3 (q * (k_c : ℤ))
  let wq (q : ℤ) : ℂ := W3ForceCoeff A B q /
    (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c) * H4 (q * (k_c : ℤ))
  let d0 : ℂ := Complex.ofReal (1 / ν_c ^ 2) * H2 0 + Complex.ofReal (dD / ν_c ^ 2) * H3 0 +
    yC 0 * H4 0 - zC 0 * H3 0
  let d1 : ℂ := yC 1 * H4 (k_c : ℤ) - zC 1 * H3 (k_c : ℤ)
  let dm1 : ℂ := yC (-1) * H4 (-(k_c : ℤ)) - zC (-1) * H3 (-(k_c : ℤ))
  let d2 : ℂ := yC 2 * H4 (2 * (k_c : ℤ)) - zC 2 * H3 (2 * (k_c : ℤ))
  let dm2 : ℂ := yC (-2) * H4 (-(2 * (k_c : ℤ))) - zC (-2) * H3 (-(2 * (k_c : ℤ)))
  let c2_val : ℂ :=
    -(uq 2 + wq 2) - (Complex.ofReal B * d2 + A * d1) +
    Complex.ofReal (1 / 2) *
      (xC 0 * H4 0 * A ^ 2 + xC 1 * H4 (k_c : ℤ) * (2 * Complex.ofReal B * A)) +
    (xC 0 * H3 0 * K + xC 1 * H3 (k_c : ℤ) * C) -
    Complex.ofReal (1 / (6 * ν_c)) * H4 0 * (3 * Complex.ofReal B * A ^ 2)
  let cm2_val : ℂ :=
    -(uq (-2) + wq (-2)) - (Complex.ofReal B * dm2 + starRingEnd ℂ A * dm1) +
    Complex.ofReal (1 / 2) *
      (xC 0 * H4 0 * starRingEnd ℂ A ^ 2 +
        xC (-1) * H4 (-(k_c : ℤ)) * (2 * Complex.ofReal B * starRingEnd ℂ A)) +
    (xC 0 * H3 0 * starRingEnd ℂ K + xC (-1) * H3 (-(k_c : ℤ)) * starRingEnd ℂ C) -
    Complex.ofReal (1 / (6 * ν_c)) * H4 0 * (3 * Complex.ofReal B * starRingEnd ℂ A ^ 2)
  let c3_val : ℂ :=
    -(uq 3 + wq 3) - (A * d2) + Complex.ofReal (1 / 2) * (xC 1 * H4 (k_c : ℤ) * A ^ 2) +
    (xC 1 * H3 (k_c : ℤ) * K) - Complex.ofReal (1 / (6 * ν_c)) * H4 0 * A ^ 3
  let cm3_val : ℂ :=
    -(uq (-3) + wq (-3)) - (starRingEnd ℂ A * dm2) +
    Complex.ofReal (1 / 2) * (xC (-1) * H4 (-(k_c : ℤ)) * starRingEnd ℂ A ^ 2) +
    (xC (-1) * H3 (-(k_c : ℤ)) * starRingEnd ℂ K) -
    Complex.ofReal (1 / (6 * ν_c)) * H4 0 * starRingEnd ℂ A ^ 3
  have ha2_rel : Complex.ofReal (a2Coeff H Λ ν_c ω_c N k_c) =
      H3 (k_c : ℤ) / z₁ + H3 (-(k_c : ℤ)) / z₁' :=
    a2Coeff_ofReal_eq_modeSums H Λ ν_c ω_c N k_c
  have hAC_re : Complex.ofReal (2 * (starRingEnd ℂ A * C).re) =
      starRingEnd ℂ A * C + A * starRingEnd ℂ C := by
    rw [show A * starRingEnd ℂ C = starRingEnd ℂ (starRingEnd ℂ A * C) by simp [mul_comm],
      Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hm0 :
      -Complex.ofReal dB - (p0 + uq 0 + wq 0) -
        (Complex.ofReal B * d0 + A * dm1 + starRingEnd ℂ A * d1) +
      Complex.ofReal (1 / 2) *
        (xC 0 * H4 0 * (Complex.ofReal B ^ 2 + 2 * A * starRingEnd ℂ A) +
          xC 1 * H4 (k_c : ℤ) * (2 * Complex.ofReal B * starRingEnd ℂ A) +
          xC (-1) * H4 (-(k_c : ℤ)) * (2 * Complex.ofReal B * A)) +
      (xC 0 * H3 0 * Complex.ofReal E + xC 1 * H3 (k_c : ℤ) * starRingEnd ℂ C +
        xC (-1) * H3 (-(k_c : ℤ)) * C) -
      Complex.ofReal (1 / (6 * ν_c)) * H4 0 *
        (Complex.ofReal B ^ 3 + 6 * Complex.ofReal B * (A * starRingEnd ℂ A)) =
      Complex.ofReal (2 * a2Coeff H Λ ν_c ω_c N k_c * (starRingEnd ℂ A * C).re -
        alpha0Coeff H Λ ν_c N * dB) := by
    dsimp only [p0, uq, wq, d0, d1, dm1, yC, zC, xC, P3ForceCoeff, W3ForceCoeff]
    simp only [Int.cast_zero, zero_mul, add_zero, ↓reduceIte, Int.reduceNeg,
      show (1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega]
    rw [hH3_0, hH2_0, alpha0Coeff_eq_one_add_dctCoeff_zero, Complex.ofReal_sub,
      show 2 * a2Coeff H Λ ν_c ω_c N k_c * (starRingEnd ℂ A * C).re =
        a2Coeff H Λ ν_c ω_c N k_c * (2 * (starRingEnd ℂ A * C).re) by ring,
      Complex.ofReal_mul, hAC_re, ha2_rel, ← Complex.mul_conj A]
    push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  set R1 : ℂ := -(alpha1Coeff H Λ ν_c ω_c N k_c * dA) + alpha2Coeff H Λ ν_c ω_c N k_c * A -
    alpha3Coeff H Λ ν_c ω_c N k_c * Complex.ofReal (Complex.normSq A) * A +
    (Complex.ofReal dD -
      Complex.ofReal (a2Coeff H Λ ν_c ω_c N k_c / alpha0Coeff H Λ ν_c N * Complex.normSq A)) *
      A * H3 (k_c : ℤ) / z₁ ^ 2
  have hm1 :
      -((2 * Complex.I * Complex.ofReal ω_c + 1) * dA) - (p1 + uq 1 + wq 1) -
        (Complex.ofReal B * d1 + A * d0 + starRingEnd ℂ A * d2) +
      Complex.ofReal (1 / 2) *
        (xC 0 * H4 0 * (2 * Complex.ofReal B * A) +
          xC 1 * H4 (k_c : ℤ) * (Complex.ofReal B ^ 2 + 2 * A * starRingEnd ℂ A) +
          xC (-1) * H4 (-(k_c : ℤ)) * A ^ 2) +
      (xC 0 * H3 0 * C + xC 1 * H3 (k_c : ℤ) * Complex.ofReal E +
        xC (-1) * H3 (-(k_c : ℤ)) * K) -
      Complex.ofReal (1 / (6 * ν_c)) * H4 0 *
        (3 * Complex.ofReal B ^ 2 * A + 3 * (A * starRingEnd ℂ A) * A) = R1 := by
    dsimp only [R1, p1, uq, wq, d0, d1, d2, yC, zC, xC, K, P3ForceCoeff, U3ForceCoeff, W3ForceCoeff]
    simp only [Int.cast_one, one_mul, ↓reduceIte,
      show (1 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 1 by omega,
      show (2 : ℤ) ≠ -1 by omega, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega]
    rw [hH3_0, hH2_0, hH2_1, alpha1Coeff_def, alpha2Coeff_def, alpha3Coeff_eq_modeSums]
    have hz1 : Complex.I * Complex.ofReal ω_c + Complex.ofReal ν_c = z₁ := by dsimp [z₁]; ring
    rw [hz1]
    push_cast
    rw [← Complex.mul_conj A]
    dsimp only [H3, H4, z₁, z₁', z₂]
    simp only [div_eq_mul_inv, mul_inv, ← inv_pow]; ring
  have hmm1 :
      -((-2 * Complex.I * Complex.ofReal ω_c + 1) * starRingEnd ℂ dA) - (pm1 + uq (-1) + wq (-1)) -
        (Complex.ofReal B * dm1 + A * dm2 + starRingEnd ℂ A * d0) +
      Complex.ofReal (1 / 2) *
        (xC 0 * H4 0 * (2 * Complex.ofReal B * starRingEnd ℂ A) +
          xC 1 * H4 (k_c : ℤ) * starRingEnd ℂ A ^ 2 +
          xC (-1) * H4 (-(k_c : ℤ)) * (Complex.ofReal B ^ 2 + 2 * A * starRingEnd ℂ A)) +
      (xC 0 * H3 0 * starRingEnd ℂ C + xC 1 * H3 (k_c : ℤ) * starRingEnd ℂ K +
        xC (-1) * H3 (-(k_c : ℤ)) * Complex.ofReal E) -
      Complex.ofReal (1 / (6 * ν_c)) * H4 0 *
        (3 * Complex.ofReal B ^ 2 * starRingEnd ℂ A +
          3 * (A * starRingEnd ℂ A) * starRingEnd ℂ A) = starRingEnd ℂ R1 := by
    have hz1c : starRingEnd ℂ z₁ = z₁' := by dsimp [z₁, z₁']; simp; ring
    have hz2c : starRingEnd ℂ z₂ = z₂' := by dsimp [z₂, z₂']; simp [map_ofNat]; ring
    have hz1'c : starRingEnd ℂ z₁' = z₁ := by dsimp [z₁, z₁']; simp
    have hH4_0c : starRingEnd ℂ (H4 0) = H4 0 := by
      change starRingEnd ℂ (derivModeSum 4 H Λ N 0) = derivModeSum 4 H Λ N 0
      rw [← derivModeSum_neg]; congr 1
    have hH4_1c : starRingEnd ℂ (H4 (k_c : ℤ)) = H4 (-(k_c : ℤ)) :=
      (derivModeSum_neg _ _ _ _ _).symm
    have hH4_m1c : starRingEnd ℂ (H4 (-(k_c : ℤ))) = H4 (k_c : ℤ) := by
      rw [← hH4_1c, starRingEnd_self_apply]
    have hH4_2c : starRingEnd ℂ (H4 (2 * (k_c : ℤ))) = H4 (-(2 * (k_c : ℤ))) :=
      (derivModeSum_neg _ _ _ _ _).symm
    have hH3_1c : starRingEnd ℂ (H3 (k_c : ℤ)) = H3 (-(k_c : ℤ)) :=
      (derivModeSum_neg _ _ _ _ _).symm
    have hH3_m1c : starRingEnd ℂ (H3 (-(k_c : ℤ))) = H3 (k_c : ℤ) := by
      rw [← hH3_1c, starRingEnd_self_apply]
    have hH3_2c : starRingEnd ℂ (H3 (2 * (k_c : ℤ))) = H3 (-(2 * (k_c : ℤ))) :=
      (derivModeSum_neg _ _ _ _ _).symm
    rw [← hm1]
    dsimp only [p1, pm1, uq, wq, d0, d1, dm1, d2, dm2, yC, zC, xC, K,
      P3ForceCoeff, U3ForceCoeff, W3ForceCoeff]
    simp only [Int.cast_one, one_mul, Int.cast_neg, neg_one_mul, ↓reduceIte,
      show (1 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 1 by omega,
      show (2 : ℤ) ≠ -1 by omega, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega,
      show (-2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 1 by omega, show (-2 : ℤ) ≠ -1 by omega,
      show (-2 : ℤ) ≠ 2 by omega]
    rw [hH3_0, hH2_0, hH2_1, hH2_m1]
    simp only [map_add, map_sub, map_neg, map_mul, map_div₀, map_pow, map_zero, map_one, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal, starRingEnd_self_apply,
      hz1c, hz2c, hz1'c, hH4_0c, hH4_1c, hH4_m1c, hH4_2c, hH3_1c, hH3_m1c, hH3_2c]
    dsimp only [z₁, z₁', z₂, z₂']
    push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  refine ⟨c2_val, cm2_val, c3_val, cm3_val, fun θ ↦ ?_⟩
  unfold orderThreeForcing P3Ansatz U3Ansatz W3Ansatz solveAuxHarmonic7
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hY7, hZ7, hX7, hconv_const,
    conv_harmonic7 hΛ hper hN]
  have hP_conv :
      harmonic7 N k_c (fun q ↦ (P3ForceCoeff ν_c ω_c A dA B dB q /
          (Complex.ofReal ν_c + (q : ℂ) * Complex.I * Complex.ofReal ω_c)) *
          derivModeSum 2 H Λ N (q * (k_c : ℤ))) n θ =
      p0 + p1 * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        pm1 * Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
    rw [harmonic7_eq_explicit]
    dsimp only [p0, p1, pm1, H2, z₁, z₁', P3ForceCoeff]
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul, Int.cast_neg,
      neg_one_mul, ↓reduceIte,
      show (2 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 1 by omega, show (2 : ℤ) ≠ -1 by omega,
      show (-2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 1 by omega, show (-2 : ℤ) ≠ -1 by omega,
      show (3 : ℤ) ≠ 0 by omega, show (3 : ℤ) ≠ 1 by omega, show (3 : ℤ) ≠ -1 by omega,
      show (-3 : ℤ) ≠ 0 by omega, show (-3 : ℤ) ≠ 1 by omega, show (-3 : ℤ) ≠ -1 by omega,
      zero_div, zero_mul, add_zero]
    ring
  have hd2h2 :
      Complex.ofReal (1 / ν_c ^ 2) * derivModeSum 2 H Λ N 0 +
        Complex.ofReal (dD / ν_c ^ 2) * derivModeSum 3 H Λ N 0 +
        harmonic7 N k_c (fun q ↦ yC q * derivModeSum 4 H Λ N (q * (k_c : ℤ))) n θ -
        harmonic7 N k_c (fun q ↦ zC q * derivModeSum 3 H Λ N (q * (k_c : ℤ))) n θ =
      d0 + d1 * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        dm1 * Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        d2 * Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        dm2 * Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
    rw [harmonic7_eq_explicit, harmonic7_eq_explicit]
    dsimp only [d0, d1, dm1, d2, dm2, yC, zC, H2, H3, H4]
    simp only [zero_mul, one_mul, neg_one_mul, ↓reduceIte,
      show (-2 : ℤ) * (k_c : ℤ) = -(2 * (k_c : ℤ)) by ring,
      show (3 : ℤ) ≠ 0 by omega, show (3 : ℤ) ≠ 1 by omega, show (3 : ℤ) ≠ -1 by omega,
      show (3 : ℤ) ≠ 2 by omega, show (3 : ℤ) ≠ -2 by omega,
      show (-3 : ℤ) ≠ 0 by omega, show (-3 : ℤ) ≠ 1 by omega, show (-3 : ℤ) ≠ -1 by omega,
      show (-3 : ℤ) ≠ 2 by omega, show (-3 : ℤ) ≠ -2 by omega, zero_mul, add_zero]
    ring
  have hx1_sq : x1Ansatz N k_c A B n θ ^ 2 =
      (Complex.ofReal B ^ 2 + 2 * A * starRingEnd ℂ A) +
      (2 * Complex.ofReal B * A) *
        Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      (2 * Complex.ofReal B * starRingEnd ℂ A) *
        Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      A ^ 2 * Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      starRingEnd ℂ A ^ 2 *
        Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
    rw [sq, x1Ansatz_def]
    have hm := mul_harmonic3_harmonic5 N k_c (Complex.ofReal B) A (starRingEnd ℂ A)
      (Complex.ofReal B) A (starRingEnd ℂ A) 0 0 n θ
    simp only [zero_mul, mul_zero, add_zero] at hm
    rw [hm]; ring
  have hx1_cu : x1Ansatz N k_c A B n θ ^ 3 =
      (Complex.ofReal B ^ 3 + 6 * Complex.ofReal B * (A * starRingEnd ℂ A)) +
      (3 * Complex.ofReal B ^ 2 * A + 3 * (A * starRingEnd ℂ A) * A) *
        Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      (3 * Complex.ofReal B ^ 2 * starRingEnd ℂ A + 3 * (A * starRingEnd ℂ A) * starRingEnd ℂ A) *
        Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      (3 * Complex.ofReal B * A ^ 2) *
        Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      (3 * Complex.ofReal B * starRingEnd ℂ A ^ 2) *
        Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      A ^ 3 * Complex.exp (3 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      starRingEnd ℂ A ^ 3 *
        Complex.exp (-3 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
    rw [show x1Ansatz N k_c A B n θ ^ 3 =
      x1Ansatz N k_c A B n θ * x1Ansatz N k_c A B n θ ^ 2 by ring, hx1_sq, x1Ansatz_def,
      mul_harmonic3_harmonic5]; ring
  have hX4 : harmonic7 N k_c (fun q ↦ xC q * derivModeSum 4 H Λ N (q * (k_c : ℤ))) n θ =
      xC 0 * H4 0 +
      (xC 1 * H4 (k_c : ℤ)) * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      (xC (-1) * H4 (-(k_c : ℤ))) *
        Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
    rw [harmonic7_eq_explicit]; dsimp only [xC, H4]
    simp only [zero_mul, one_mul, neg_one_mul, ↓reduceIte,
      show (2 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 1 by omega, show (2 : ℤ) ≠ -1 by omega,
      show (-2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 1 by omega, show (-2 : ℤ) ≠ -1 by omega,
      show (3 : ℤ) ≠ 0 by omega, show (3 : ℤ) ≠ 1 by omega, show (3 : ℤ) ≠ -1 by omega,
      show (-3 : ℤ) ≠ 0 by omega, show (-3 : ℤ) ≠ 1 by omega, show (-3 : ℤ) ≠ -1 by omega,
      zero_mul, add_zero]
  have hX3 : harmonic7 N k_c (fun q ↦ xC q * derivModeSum 3 H Λ N (q * (k_c : ℤ))) n θ =
      xC 0 * H3 0 +
      (xC 1 * H3 (k_c : ℤ)) * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
      (xC (-1) * H3 (-(k_c : ℤ))) *
        Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) := by
    rw [harmonic7_eq_explicit]; dsimp only [xC, H3]
    simp only [zero_mul, one_mul, neg_one_mul, ↓reduceIte,
      show (2 : ℤ) ≠ 0 by omega, show (2 : ℤ) ≠ 1 by omega, show (2 : ℤ) ≠ -1 by omega,
      show (-2 : ℤ) ≠ 0 by omega, show (-2 : ℤ) ≠ 1 by omega, show (-2 : ℤ) ≠ -1 by omega,
      show (3 : ℤ) ≠ 0 by omega, show (3 : ℤ) ≠ 1 by omega, show (3 : ℤ) ≠ -1 by omega,
      show (-3 : ℤ) ≠ 0 by omega, show (-3 : ℤ) ≠ 1 by omega, show (-3 : ℤ) ≠ -1 by omega,
      zero_mul, add_zero]
  have h1conv := mul_harmonic3_harmonic5 N k_c (Complex.ofReal B) A (starRingEnd ℂ A)
    d0 d1 dm1 d2 dm2 n θ
  rw [← x1Ansatz_def] at h1conv
  have h2conv :
      (xC 0 * H4 0 +
        (xC 1 * H4 (k_c : ℤ)) * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        (xC (-1) * H4 (-(k_c : ℤ))) *
          Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))) *
      ((Complex.ofReal B ^ 2 + 2 * A * starRingEnd ℂ A) +
        (2 * Complex.ofReal B * A) *
          Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        (2 * Complex.ofReal B * starRingEnd ℂ A) *
          Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        A ^ 2 * Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        starRingEnd ℂ A ^ 2 *
          Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ))) = _ :=
    mul_harmonic3_harmonic5 N k_c (xC 0 * H4 0) (xC 1 * H4 (k_c : ℤ))
      (xC (-1) * H4 (-(k_c : ℤ))) (Complex.ofReal B ^ 2 + 2 * A * starRingEnd ℂ A)
      (2 * Complex.ofReal B * A) (2 * Complex.ofReal B * starRingEnd ℂ A)
      (A ^ 2) (starRingEnd ℂ A ^ 2) n θ
  have h3conv :
      (xC 0 * H3 0 +
        (xC 1 * H3 (k_c : ℤ)) * Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        (xC (-1) * H3 (-(k_c : ℤ))) *
          Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))) *
      x2Ansatz H Λ ν_c ω_c N k_c A C E n θ = _ :=
    mul_harmonic3_harmonic5 N k_c (xC 0 * H3 0) (xC 1 * H3 (k_c : ℤ))
      (xC (-1) * H3 (-(k_c : ℤ))) (Complex.ofReal E) C (starRingEnd ℂ C)
      K (starRingEnd ℂ K) n θ
  have hsum_4 : ∑ m : Fin N, Complex.ofReal (iteratedDeriv 4 H
      (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N - ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)) =
      H4 0 := by simpa using hconv_const 4 1
  rw [hP_conv, hd2h2, h1conv, hX4, hX3, hsum_4,
    show Complex.ofReal (1 / 2) * x1Ansatz N k_c A B n θ ^ 2 *
      (xC 0 * H4 0 + (xC 1 * H4 (k_c : ℤ)) *
          Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        (xC (-1) * H4 (-(k_c : ℤ))) *
          Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))) =
      Complex.ofReal (1 / 2) * ((xC 0 * H4 0 + (xC 1 * H4 (k_c : ℤ)) *
          Complex.exp (Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        (xC (-1) * H4 (-(k_c : ℤ))) *
          Complex.exp (-Complex.I * Complex.ofReal (modePhase N k_c n θ))) *
        x1Ansatz N k_c A B n θ ^ 2) by ring,
    hx1_sq, h2conv,
    mul_comm (x2Ansatz H Λ ν_c ω_c N k_c A C E n θ), h3conv, hx1_cu]
  change _ = _ + R1 * _ + starRingEnd ℂ R1 * _ + _ + _ + _ + _
  rw [← hm0, ← hmm1, ← hm1]
  rw [harmonic7_eq_explicit, harmonic7_eq_explicit]
  dsimp only [c2_val, cm2_val, c3_val, cm3_val, uq, wq, H3, H4]
  ring

/-- Exact evaluation of the constant secular mode of `orderThreeForcing` (Eqs. (35)–(36) and (38)):
`orderThreeMode0Forcing` equals $2 a_2 \mathrm{Re}[A^* C] - \alpha_0 B'(T)$, independently of
$B, E, A', D', \tilde{a}_1$, and the droplet index $n$. -/
theorem orderThreeMode0Forcing_eq {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ}
    (hΛ : Λ ≠ 0) (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k_c : ℕ) (A dA C : ℂ) (B dB E dD : ℝ) (n : Fin N) :
    orderThreeMode0Forcing H Λ ν_c ω_c N k_c A dA C B dB E dD n =
      Complex.ofReal (2 * a2Coeff H Λ ν_c ω_c N k_c * (starRingEnd ℂ A * C).re -
        alpha0Coeff H Λ ν_c N * dB) := by
  obtain ⟨c₂, c₂', c₃, c₃', hexp⟩ :=
    orderThreeForcing_eq_harmonic_expansion (ν_c := ν_c) (ω_c := ω_c)
      hΛ heven hper hN k_c A dA C B dB E dD n
  set m0 : ℂ := Complex.ofReal (2 * a2Coeff H Λ ν_c ω_c N k_c * (starRingEnd ℂ A * C).re -
    alpha0Coeff H Λ ν_c N * dB)
  set m1 : ℂ := -(alpha1Coeff H Λ ν_c ω_c N k_c * dA) + alpha2Coeff H Λ ν_c ω_c N k_c * A -
    alpha3Coeff H Λ ν_c ω_c N k_c * Complex.ofReal (Complex.normSq A) * A +
    (Complex.ofReal dD -
      Complex.ofReal (a2Coeff H Λ ν_c ω_c N k_c / alpha0Coeff H Λ ν_c N * Complex.normSq A)) *
      A * derivModeSum 3 H Λ N (k_c : ℤ) /
        (Complex.ofReal ν_c + Complex.I * Complex.ofReal ω_c) ^ 2
  let c : ℤ → ℂ := fun q ↦
    if q = 0 then m0 else if q = 1 then m1 else if q = -1 then starRingEnd ℂ m1
    else if q = 2 then c₂ else if q = -2 then c₂'
    else if q = 3 then c₃ else if q = -3 then c₃' else 0
  have hfun : orderThreeForcing H Λ ν_c ω_c N k_c A dA C B dB E dD n = harmonic7 N k_c c n :=
    funext fun θ ↦ by rw [hexp θ, harmonic7_eq_explicit]; dsimp [c]
  unfold orderThreeMode0Forcing
  rw [hfun, fourierMode7_harmonic7 N k_c c n (by omega) (by omega)]
  dsimp [c]

/-- Exact evaluation of the $e^{\mathrm{i}\phi_n}$ secular mode of `orderThreeForcing`
(Eqs. (35)–(37)): when the $O(\varepsilon^2)$ drift equation Eq. (34) holds
($\alpha_0 D'(T) = a_2 |A|^2$), `orderThreeMode1Forcing` equals
$-\alpha_1 A'(T) + \alpha_2 A(T) - \alpha_3 |A(T)|^2 A(T)$, with complete cancellation of
$B, C, B'(T), E$ and independence of the droplet index $n$. -/
theorem orderThreeMode1Forcing_eq {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ}
    (hΛ : Λ ≠ 0) (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k_c : ℕ) (hα0 : alpha0Coeff H Λ ν_c N ≠ 0)
    (A dA C : ℂ) (B dB E dD : ℝ)
    (hdD : alpha0Coeff H Λ ν_c N * dD = a2Coeff H Λ ν_c ω_c N k_c * Complex.normSq A)
    (n : Fin N) :
    orderThreeMode1Forcing H Λ ν_c ω_c N k_c A dA C B dB E dD n =
      -(alpha1Coeff H Λ ν_c ω_c N k_c * dA) + alpha2Coeff H Λ ν_c ω_c N k_c * A -
        alpha3Coeff H Λ ν_c ω_c N k_c * Complex.ofReal (Complex.normSq A) * A := by
  obtain ⟨c₂, c₂', c₃, c₃', hexp⟩ :=
    orderThreeForcing_eq_harmonic_expansion (ν_c := ν_c) (ω_c := ω_c)
      hΛ heven hper hN k_c A dA C B dB E dD n
  have hdD_eq : dD = a2Coeff H Λ ν_c ω_c N k_c / alpha0Coeff H Λ ν_c N * Complex.normSq A := by
    field_simp [hα0]; linarith
  set m0 : ℂ := Complex.ofReal (2 * a2Coeff H Λ ν_c ω_c N k_c * (starRingEnd ℂ A * C).re -
    alpha0Coeff H Λ ν_c N * dB)
  set m1 : ℂ := -(alpha1Coeff H Λ ν_c ω_c N k_c * dA) + alpha2Coeff H Λ ν_c ω_c N k_c * A -
    alpha3Coeff H Λ ν_c ω_c N k_c * Complex.ofReal (Complex.normSq A) * A
  let c : ℤ → ℂ := fun q ↦
    if q = 0 then m0 else if q = 1 then m1 else if q = -1 then starRingEnd ℂ m1
    else if q = 2 then c₂ else if q = -2 then c₂'
    else if q = 3 then c₃ else if q = -3 then c₃' else 0
  have hfun : orderThreeForcing H Λ ν_c ω_c N k_c A dA C B dB E dD n = harmonic7 N k_c c n :=
    funext fun θ ↦ by
      rw [hexp θ, hdD_eq, sub_self, zero_mul, zero_mul, zero_div, add_zero, harmonic7_eq_explicit]
      dsimp [c]
  unfold orderThreeMode1Forcing
  rw [hfun, fourierMode7_harmonic7 N k_c c n (by omega) (by omega)]
  dsimp [c]

/-- Secular solvability equivalence at $O(\varepsilon^3)$ yielding the Stuart–Landau equation
Eqs. (37) and (21) directly from the spatial-convolution forcing `orderThreeForcing`. -/
theorem orderThree_stuartLandau_iff {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ}
    (hΛ : Λ ≠ 0) (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k_c : ℕ)
    (hα0 : alpha0Coeff H Λ ν_c N ≠ 0) (hα1 : alpha1Coeff H Λ ν_c ω_c N k_c ≠ 0)
    (A dA C : ℂ) (B dB E dD : ℝ)
    (hdD : alpha0Coeff H Λ ν_c N * dD = a2Coeff H Λ ν_c ω_c N k_c * Complex.normSq A)
    (n : Fin N) :
    orderThreeMode1Forcing H Λ ν_c ω_c N k_c A dA C B dB E dD n = 0 ↔
      dA = gamma1Coeff H Λ ν_c ω_c N k_c * A -
        gamma2Coeff H Λ ν_c ω_c N k_c * Complex.ofReal (Complex.normSq A) * A := by
  rw [orderThreeMode1Forcing_eq hΛ heven hper hN k_c hα0 A dA C B dB E dD hdD n,
    gamma1Coeff_def, gamma2Coeff_def]
  exact ⟨fun h ↦ by field_simp [hα1]; linear_combination -h,
    fun h ↦ by rw [h]; field_simp [hα1]; ring⟩

/-- Higher-order drift solvability Eq. (38) ($\alpha_0 B'(T) = 2 a_2 \mathrm{Re}[A^* C]$)
derived directly from the constant secular mode of the spatial-convolution forcing
`orderThreeForcing`. -/
theorem orderThree_drift_eq_iff {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ}
    (hΛ : Λ ≠ 0) (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k_c : ℕ) (hα0 : alpha0Coeff H Λ ν_c N ≠ 0)
    (A dA C : ℂ) (B dB E dD : ℝ) (n : Fin N) :
    orderThreeMode0Forcing H Λ ν_c ω_c N k_c A dA C B dB E dD n = 0 ↔
      dB = 2 * gamma3Coeff H Λ ν_c ω_c N k_c * (starRingEnd ℂ A * C).re := by
  rw [orderThreeMode0Forcing_eq hΛ heven hper hN k_c A dA C B dB E dD n,
    Complex.ofReal_eq_zero, gamma3Coeff_def]
  exact ⟨fun h ↦ by field_simp [hα0]; linarith, fun h ↦ by rw [h]; field_simp [hα0]; ring⟩

/-- Complete non-secularity characterization of the $O(\varepsilon^3)$ forcing Eq. (35):
`orderThreeForcing` consists purely of non-resonant higher harmonics ($e^{\pm 2\mathrm{i}\phi_n},
e^{\pm 3\mathrm{i}\phi_n}$) if and only if both Eq. (37) ($\alpha_1 A'(T) = \alpha_2 A -
\alpha_3 |A|^2 A$) and Eq. (38) ($\alpha_0 B'(T) = 2 a_2 \mathrm{Re}[A^* C]$) hold. -/
theorem orderThree_nonsecular_iff {H : ℝ → ℝ} {Λ ν_c ω_c : ℝ}
    (hΛ : Λ ≠ 0) (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k_c : ℕ) (hα0 : alpha0Coeff H Λ ν_c N ≠ 0)
    (A dA C : ℂ) (B dB E dD : ℝ)
    (hdD : alpha0Coeff H Λ ν_c N * dD = a2Coeff H Λ ν_c ω_c N k_c * Complex.normSq A)
    (n : Fin N) :
    (∃ c₂ c₂' c₃ c₃' : ℂ, ∀ θ : ℝ,
      orderThreeForcing H Λ ν_c ω_c N k_c A dA C B dB E dD n θ =
        c₂ * Complex.exp (2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        c₂' * Complex.exp (-2 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        c₃ * Complex.exp (3 * Complex.I * Complex.ofReal (modePhase N k_c n θ)) +
        c₃' * Complex.exp (-3 * Complex.I * Complex.ofReal (modePhase N k_c n θ))) ↔
    (alpha1Coeff H Λ ν_c ω_c N k_c * dA = alpha2Coeff H Λ ν_c ω_c N k_c * A -
        alpha3Coeff H Λ ν_c ω_c N k_c * Complex.ofReal (Complex.normSq A) * A ∧
      alpha0Coeff H Λ ν_c N * dB = 2 * a2Coeff H Λ ν_c ω_c N k_c * (starRingEnd ℂ A * C).re) := by
  constructor
  · rintro ⟨c₂, c₂', c₃, c₃', hns⟩
    let c : ℤ → ℂ := fun q ↦
      if q = 2 then c₂ else if q = -2 then c₂'
      else if q = 3 then c₃ else if q = -3 then c₃' else 0
    have hfun : orderThreeForcing H Λ ν_c ω_c N k_c A dA C B dB E dD n = harmonic7 N k_c c n :=
      funext fun θ ↦ by rw [hns θ, harmonic7_eq_explicit]; dsimp [c]; ring
    have hm1 := orderThreeMode1Forcing_eq hΛ heven hper hN k_c hα0 A dA C B dB E dD hdD n
    have hm0 := orderThreeMode0Forcing_eq (ν_c := ν_c) (ω_c := ω_c)
      hΛ heven hper hN k_c A dA C B dB E dD n
    unfold orderThreeMode1Forcing at hm1
    unfold orderThreeMode0Forcing at hm0
    rw [hfun, fourierMode7_harmonic7 N k_c c n (by omega) (by omega)] at hm1 hm0
    dsimp [c] at hm1 hm0
    rw [eq_comm, Complex.ofReal_eq_zero] at hm0
    exact ⟨by linear_combination hm1, by linarith⟩
  · rintro ⟨hsl, hdr⟩
    obtain ⟨c₂, c₂', c₃, c₃', hexp⟩ :=
      orderThreeForcing_eq_harmonic_expansion (ν_c := ν_c) (ω_c := ω_c)
        hΛ heven hper hN k_c A dA C B dB E dD n
    have hdD_eq : dD = a2Coeff H Λ ν_c ω_c N k_c / alpha0Coeff H Λ ν_c N * Complex.normSq A := by
      field_simp [hα0]; linarith
    have hm1_zero : -(alpha1Coeff H Λ ν_c ω_c N k_c * dA) + alpha2Coeff H Λ ν_c ω_c N k_c * A -
        alpha3Coeff H Λ ν_c ω_c N k_c * Complex.ofReal (Complex.normSq A) * A = 0 := by
      linear_combination -hsl
    have hm0_zero : 2 * a2Coeff H Λ ν_c ω_c N k_c * (starRingEnd ℂ A * C).re -
        alpha0Coeff H Λ ν_c N * dB = 0 := by linarith
    refine ⟨c₂, c₂', c₃, c₃', fun θ ↦ ?_⟩
    rw [hexp θ, hdD_eq, sub_self, zero_mul, zero_mul, zero_div, add_zero, hm1_zero, hm0_zero]
    simp only [Complex.ofReal_zero, map_zero, zero_mul, zero_add]

end Papers.arxiv_2003_02220
