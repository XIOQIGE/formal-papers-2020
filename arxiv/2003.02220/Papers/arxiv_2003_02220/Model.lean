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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Active Hydrodynamic Lattice Model, Wave Kernel, and Equilibrium

This module formalizes Section 2 and the equilibrium and discrete cosine transform setup of
Section 3 of Thomson, Durey, and Rosales (`arXiv:2003.02220v1`).

## Main declarations

- `Papers.arxiv_2003_02220.sech`: hyperbolic secant $\mathrm{sech}(x) = (\cosh x)^{-1}$.
- `Papers.arxiv_2003_02220.candidateWaveForm` and `candidateWaveKernel`: axisymmetric Bessel–sech
  wave form $F_0(r) = \mathcal{A}_0 J_0(k_F r)\mathrm{sech}(r/l_d)$ and radial cut
  $\mathcal{H}(x) = F_0(2R\sin(x/(2R)))$.
- `Papers.arxiv_2003_02220.dimensionlessWaveForm` and `dimensionlessWaveKernel`: dimensionless
  wave form $F(r) = \mathcal{A} J_0(2\pi r)\mathrm{sech}(r/l)$ and kernel
  $\mathcal{H}(x) = F(2r_0\sin(x/(2r_0)))$.
- `Papers.arxiv_2003_02220.IsDimensionalLatticeSolution` and
  `IsDimensionlessLatticeSolution`: stroboscopic annular lattice ODE–PDE systems and their exact
  non-dimensionalisation equivalence.
- `Papers.arxiv_2003_02220.steadyWaveField` and `steadyLattice_isDimensionlessLatticeSolution`:
  equispaced steady lattice configuration $x_n = n\delta$, vanishing of odd spatial derivatives at
  lattice nodes, and verification that the equispaced lattice is an equilibrium.
- `Papers.arxiv_2003_02220.dctCoeff`: discrete cosine transform coefficients $c_k$ of
  $\mathcal{H}''$ and their reflection and shift symmetries.

## Source correspondence

- `hopf.tex`, Section 2, Eqs. (2a)–(2b), (3), (4), (5a)–(5b), and (6).
- `hopf.tex`, Section 3, Eqs. (7) and (13).
-/

public section

namespace Papers.arxiv_2003_02220

open Real Complex
open scoped ContDiff

/-- Hyperbolic secant $\mathrm{sech}(x) = (\cosh x)^{-1}$. -/
noncomputable def sech (x : ℝ) : ℝ := (Real.cosh x)⁻¹

theorem sech_def (x : ℝ) : sech x = (Real.cosh x)⁻¹ := by
  unfold sech
  rfl

@[simp]
theorem sech_zero : sech 0 = 1 := by
  simp [sech]

@[simp]
theorem sech_neg (x : ℝ) : sech (-x) = sech x := by
  simp [sech]

theorem even_sech : Function.Even sech := sech_neg

theorem sech_pos (x : ℝ) : 0 < sech x :=
  inv_pos.mpr (Real.cosh_pos x)

theorem sech_le_one (x : ℝ) : sech x ≤ 1 := by
  rw [sech_def]
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh x)

theorem contDiff_sech : ContDiff ℝ ∞ sech :=
  Real.contDiff_cosh.inv fun x ↦ (Real.cosh_pos x).ne'

/-- The zeroth-order Bessel function $J_0$ is real-valued on the real axis. -/
theorem besselJ_zero_ofReal_im (r : ℝ) : (Complex.besselJ 0 (r : ℂ)).im = 0 := by
  rw [Complex.besselJ_def]
  simp only [Complex.cpow_zero, one_mul, zero_add]
  unfold Complex.regularizedHGFun Complex.regularizedHGFunSeries
  have hsum :
      Summable fun n : ℕ ↦
        Complex.regularizedHGFunCoeff 0 {1} n * (-((r : ℂ) / 2) ^ 2) ^ n := by
    have hrad := Complex.radius_regularizedHGFunSeries_eq_top (a := (0 : Multiset ℂ)) (b := {1})
      (by simp)
    have hlt : ‖-((r : ℂ) / 2) ^ 2‖₊ < (Complex.regularizedHGFunSeries 0 {1}).radius := by
      rw [hrad]; exact ENNReal.coe_lt_top
    have hs := (Complex.regularizedHGFunSeries 0 {1}).summable_norm_mul_pow hlt
    refine Summable.of_norm ?_
    simpa [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars,
      norm_mul, norm_pow, norm_smul] using hs
  have heq : (fun n : ℕ ↦ Complex.regularizedHGFunCoeff 0 {1} n * (-((r : ℂ) / 2) ^ 2) ^ n) =
      fun n : ℕ ↦
        ((((1 : ℝ) / (((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ))) *
          (-(r / 2) ^ 2) ^ n : ℝ)) : ℂ) := by
    ext n
    unfold Complex.regularizedHGFunCoeff
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton,
      Multiset.prod_singleton]
    have hG : Complex.Gamma (1 + (n : ℂ)) = ((Nat.factorial n : ℝ) : ℂ) := by
      rw [add_comm, Complex.Gamma_nat_eq_factorial]; push_cast; rfl
    rw [hG]; push_cast; rfl
  have hsum_eq :
      (FormalMultilinearSeries.ofScalars ℂ (Complex.regularizedHGFunCoeff 0 {1})).sum
        (-((r : ℂ) / 2) ^ 2) =
      ∑' n : ℕ, Complex.regularizedHGFunCoeff 0 {1} n * (-((r : ℂ) / 2) ^ 2) ^ n := by
    unfold FormalMultilinearSeries.sum FormalMultilinearSeries.ofScalars
    simp only [smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [hsum_eq, Complex.im_tsum hsum]
  have hzero : (fun n : ℕ ↦
      (Complex.regularizedHGFunCoeff 0 {1} n * (-((r : ℂ) / 2) ^ 2) ^ n).im) = fun _ ↦ 0 :=
    funext fun n ↦ by rw [congrFun heq n, Complex.ofReal_im]
  rw [hzero, tsum_zero]

/-- Axisymmetric dimensional wave form
$F_0(r) = \mathcal{A}_0 J_0(k_F r)\mathrm{sech}(r / l_d)$ (Eq. (3)). -/
noncomputable def candidateWaveForm (A₀ kF ld r : ℝ) : ℝ :=
  A₀ * (Complex.besselJ 0 ((kF * r : ℝ) : ℂ)).re * sech (r / ld)

theorem candidateWaveForm_def (A₀ kF ld r : ℝ) :
    candidateWaveForm A₀ kF ld r =
      A₀ * (Complex.besselJ 0 ((kF * r : ℝ) : ℂ)).re * sech (r / ld) := by
  unfold candidateWaveForm
  rfl

@[simp]
theorem candidateWaveForm_zero (A₀ kF ld : ℝ) :
    candidateWaveForm A₀ kF ld 0 = A₀ := by
  simp [candidateWaveForm, Complex.besselJ_zero]

@[simp]
theorem candidateWaveForm_neg (A₀ kF ld r : ℝ) :
    candidateWaveForm A₀ kF ld (-r) = candidateWaveForm A₀ kF ld r := by
  have hb : Complex.besselJ 0 (((kF * -r : ℝ) : ℂ)) =
      Complex.besselJ 0 (((kF * r : ℝ) : ℂ)) := by
    rw [mul_neg, Complex.ofReal_neg]
    simpa using Complex.even_besselJ (a := (0 : ℤ)) ⟨0, rfl⟩ ((kF * r : ℝ) : ℂ)
  rw [candidateWaveForm_def, candidateWaveForm_def, hb, neg_div, sech_neg]

theorem even_candidateWaveForm (A₀ kF ld : ℝ) :
    Function.Even (candidateWaveForm A₀ kF ld) :=
  candidateWaveForm_neg A₀ kF ld

theorem contDiff_candidateWaveForm (A₀ kF ld : ℝ) :
    ContDiff ℝ ∞ (candidateWaveForm A₀ kF ld) := by
  unfold candidateWaveForm
  have hb0 : ContDiff ℝ ∞ (fun x : ℝ ↦ (Complex.besselJ 0 (x : ℂ)).re) := by
    refine AnalyticOnNhd.contDiff fun x _ ↦ ?_
    have hC : AnalyticAt ℝ (Complex.besselJ ((0 : ℤ) : ℂ)) (x : ℂ) :=
      (Complex.analyticAt_besselJ_int 0 (x : ℂ)).restrictScalars
    simpa [Function.comp_def] using
      (Complex.reCLM.analyticAt _).comp (hC.comp (Complex.ofRealCLM.analyticAt x))
  have hb : ContDiff ℝ ∞ (fun r : ℝ ↦ (Complex.besselJ 0 ((kF * r : ℝ) : ℂ)).re) := by
    simpa [Function.comp_def] using hb0.comp (contDiff_const.mul contDiff_id)
  have hs : ContDiff ℝ ∞ (fun r : ℝ ↦ sech (r / ld)) := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      contDiff_sech.comp (contDiff_id.mul contDiff_const)
  exact (contDiff_const.mul hb).mul hs

/-- Signed chord coordinate $2 R \sin(x / (2 R))$ along a circle of radius $R$ (Eq. (4)). -/
noncomputable def circularChord (R x : ℝ) : ℝ :=
  2 * R * Real.sin (x / (2 * R))

theorem circularChord_def (R x : ℝ) :
    circularChord R x = 2 * R * Real.sin (x / (2 * R)) := by
  unfold circularChord
  rfl

@[simp]
theorem circularChord_zero (R : ℝ) : circularChord R 0 = 0 := by
  simp [circularChord]

@[simp]
theorem circularChord_neg (R x : ℝ) : circularChord R (-x) = -circularChord R x := by
  simp [circularChord, neg_div]

theorem circularChord_add_two_pi_mul {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    circularChord R (x + 2 * Real.pi * R) = -circularChord R x := by
  unfold circularChord
  have hdiv : (x + 2 * Real.pi * R) / (2 * R) = x / (2 * R) + Real.pi := by
    field_simp [hR]
  rw [hdiv, Real.sin_add_pi]
  ring

/-- Squared Euclidean chord length between $(R \cos(x/R), R \sin(x/R))$ and $(R, 0)$ equals
`circularChord R x ^ 2`, justifying the radial cut Eq. (4). -/
theorem circularChord_sq_eq_euclid_dist_sq {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    circularChord R x ^ 2 =
      (R * Real.cos (x / R) - R) ^ 2 + (R * Real.sin (x / R)) ^ 2 := by
  have hx : x / R = 2 * (x / (2 * R)) := by field_simp [hR]
  unfold circularChord
  rw [hx, Real.cos_two_mul, Real.sin_two_mul]
  have hcos : Real.cos (x * R⁻¹ * (1 / 2)) ^ 2 = 1 - Real.sin (x * R⁻¹ * (1 / 2)) ^ 2 :=
    eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq _)
  have hcos4 : Real.cos (x * R⁻¹ * (1 / 2)) ^ 4 = (Real.cos (x * R⁻¹ * (1 / 2)) ^ 2) ^ 2 := by
    ring
  ring_nf
  rw [hcos4, hcos]
  ring

/-- Candidate dimensional periodic wave kernel
$\mathcal{H}(x) = F_0(2 R \sin(x / (2 R)))$ (Eq. (4)). -/
noncomputable def candidateWaveKernel (A₀ kF ld R x : ℝ) : ℝ :=
  candidateWaveForm A₀ kF ld (circularChord R x)

theorem candidateWaveKernel_def (A₀ kF ld R x : ℝ) :
    candidateWaveKernel A₀ kF ld R x =
      candidateWaveForm A₀ kF ld (circularChord R x) := by
  unfold candidateWaveKernel
  rfl

@[simp]
theorem candidateWaveKernel_neg (A₀ kF ld R x : ℝ) :
    candidateWaveKernel A₀ kF ld R (-x) = candidateWaveKernel A₀ kF ld R x := by
  simp [candidateWaveKernel]

theorem even_candidateWaveKernel (A₀ kF ld R : ℝ) :
    Function.Even (candidateWaveKernel A₀ kF ld R) :=
  candidateWaveKernel_neg A₀ kF ld R

theorem candidateWaveKernel_periodic (A₀ kF ld : ℝ) {R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    candidateWaveKernel A₀ kF ld R (x + 2 * Real.pi * R) =
      candidateWaveKernel A₀ kF ld R x := by
  simp [candidateWaveKernel, circularChord_add_two_pi_mul hR]

theorem contDiff_candidateWaveKernel (A₀ kF ld R : ℝ) :
    ContDiff ℝ ∞ (candidateWaveKernel A₀ kF ld R) := by
  have hc : ContDiff ℝ ∞ (circularChord R) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const (2 * R)))
  exact (contDiff_candidateWaveForm A₀ kF ld).comp hc

/-- Dimensionless axisymmetric wave form
$F(r) = \mathcal{A} J_0(2\pi r)\mathrm{sech}(r / l)$ (Eq. (6)). -/
noncomputable def dimensionlessWaveForm (A l r : ℝ) : ℝ :=
  candidateWaveForm A (2 * Real.pi) l r

theorem dimensionlessWaveForm_def (A l r : ℝ) :
    dimensionlessWaveForm A l r =
      A * (Complex.besselJ 0 ((2 * Real.pi * r : ℝ) : ℂ)).re * sech (r / l) := by
  unfold dimensionlessWaveForm candidateWaveForm
  rfl

/-- Dimensionless periodic wave kernel
$\mathcal{H}(x) = F(2 r_0 \sin(x / (2 r_0)))$ (Eq. (6)). -/
noncomputable def dimensionlessWaveKernel (A l r₀ x : ℝ) : ℝ :=
  dimensionlessWaveForm A l (circularChord r₀ x)

theorem dimensionlessWaveKernel_def (A l r₀ x : ℝ) :
    dimensionlessWaveKernel A l r₀ x = dimensionlessWaveForm A l (circularChord r₀ x) := by
  unfold dimensionlessWaveKernel
  rfl

theorem candidateWaveKernel_rescaling {A₀ ld R lamF H₀ : ℝ} (hlam : lamF ≠ 0) (hH₀ : H₀ ≠ 0)
    (xt : ℝ) :
    (1 / H₀) * candidateWaveKernel A₀ (2 * Real.pi / lamF) ld R (lamF * xt) =
      dimensionlessWaveKernel (A₀ / H₀) (ld / lamF) (R / lamF) xt := by
  unfold dimensionlessWaveKernel dimensionlessWaveForm candidateWaveKernel
    candidateWaveForm circularChord
  have hsin : (lamF * xt) / (2 * R) = xt / (2 * (R / lamF)) := by field_simp [hlam]
  have harg : (2 * Real.pi / lamF) * (2 * R * Real.sin (xt / (2 * (R / lamF)))) =
      2 * Real.pi * (2 * (R / lamF) * Real.sin (xt / (2 * (R / lamF)))) := by
    field_simp [hlam]
  have hdec : (2 * R * Real.sin (xt / (2 * (R / lamF)))) / ld =
      (2 * (R / lamF) * Real.sin (xt / (2 * (R / lamF)))) / (ld / lamF) := by
    field_simp [hlam]
  rw [hsin, harg, hdec]
  field_simp [hH₀]

/-- Dimensional stroboscopic annular lattice system (Eqs. (2a)–(2b)):
$m \ddot{x}_n + D \dot{x}_n = -m g \partial_x h(x_n, t)$ and
$\partial_t h + T_M^{-1} h = T_F^{-1} \sum_{m=1}^N \mathcal{H}(x - x_m)$. -/
def IsDimensionalLatticeSolution {N : ℕ} (m D g TM TF : ℝ) (H : ℝ → ℝ)
    (x : Fin N → ℝ → ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ n t,
    m * deriv (deriv (x n)) t + D * deriv (x n) t =
      -m * g * deriv (fun ξ ↦ h ξ t) (x n t)) ∧
  (∀ ξ t,
    deriv (fun τ ↦ h ξ τ) t + (1 / TM) * h ξ t =
      (1 / TF) * ∑ k : Fin N, H (ξ - x k t))

/-- Dimensionless stroboscopic annular lattice system (Eqs. (5a)–(5b)):
$\ddot{x}_n + \dot{x}_n = -\partial_x h(x_n, t)$ and
$\partial_t h + \nu h = \sum_{m=1}^N \mathcal{H}(x - x_m)$. -/
def IsDimensionlessLatticeSolution {N : ℕ} (ν : ℝ) (H : ℝ → ℝ)
    (x : Fin N → ℝ → ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ n t,
    deriv (deriv (x n)) t + deriv (x n) t =
      -deriv (fun ξ ↦ h ξ t) (x n t)) ∧
  (∀ ξ t,
    deriv (fun τ ↦ h ξ τ) t + ν * h ξ t =
      ∑ k : Fin N, H (ξ - x k t))

private lemma deriv_rescaled_arg {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    deriv (fun s ↦ f (a * s)) u = a * deriv f (a * u) := by
  have hcomp : (fun s ↦ f (a * s)) = f ∘ (fun s ↦ a * s) := rfl
  rw [hcomp]
  by_cases hf : DifferentiableAt ℝ f (a * u)
  · have hg : DifferentiableAt ℝ (fun s ↦ a * s) u := differentiableAt_id.const_mul a
    rw [deriv_comp u hf hg]
    simp [mul_comm]
  · have hnot : ¬ DifferentiableAt ℝ (f ∘ fun s ↦ a * s) u := by
      intro hfc
      have hinv : DifferentiableAt ℝ (fun s ↦ a⁻¹ * s) (a * u) :=
        differentiableAt_id.const_mul a⁻¹
      have hu : u = a⁻¹ * (a * u) := (inv_mul_cancel_left₀ ha u).symm
      rw [hu] at hfc
      have hcomp2 : DifferentiableAt ℝ ((f ∘ fun s ↦ a * s) ∘ fun s ↦ a⁻¹ * s) (a * u) :=
        hfc.comp (a * u) hinv
      have heq : ((f ∘ fun s ↦ a * s) ∘ fun s ↦ a⁻¹ * s) = f := by
        ext z
        simp [ha]
      rw [heq] at hcomp2
      exact hf hcomp2
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnot, mul_zero]

/-- Exact non-dimensionalisation equivalence between Eqs. (2a)–(2b) and
Eqs. (5a)–(5b) under $x = \lambda_F \tilde{x}$, $t = (m/D)\tilde{t}$,
$h = (\lambda_F^2 D^2 / (g m^2)) \tilde{h}$, $\mathcal{H} = (h_0 T_F / t_0)\tilde{\mathcal{H}}$,
and $\nu = (m/D)/T_M$. -/
theorem isDimensionalLatticeSolution_iff_dimensionless {N : ℕ}
    {m D g TM TF lamF : ℝ} (hm : m ≠ 0) (hD : D ≠ 0) (hg : g ≠ 0)
    (hTF : TF ≠ 0) (hlam : lamF ≠ 0)
    (Ht : ℝ → ℝ) (xt : Fin N → ℝ → ℝ) (ht : ℝ → ℝ → ℝ) :
    let t₀ := m / D
    let h₀ := lamF ^ 2 / (g * t₀ ^ 2)
    let H₀ := h₀ * TF / t₀
    IsDimensionalLatticeSolution m D g TM TF
      (fun r ↦ H₀ * Ht (r / lamF))
      (fun n t ↦ lamF * xt n (t / t₀))
      (fun ξ t ↦ h₀ * ht (ξ / lamF) (t / t₀)) ↔
    IsDimensionlessLatticeSolution (t₀ / TM) Ht xt ht := by
  intro t₀ h₀ H₀
  have ht₀ : t₀ ≠ 0 := div_ne_zero hm hD
  have hh₀ : h₀ ≠ 0 := div_ne_zero (pow_ne_zero 2 hlam) (mul_ne_zero hg (pow_ne_zero 2 ht₀))
  have hd1 : ∀ n tt,
      deriv (fun t ↦ lamF * xt n (t / t₀)) (t₀ * tt) =
        (lamF / t₀) * deriv (xt n) tt := by
    intro n tt
    have h1 : (fun t ↦ lamF * xt n (t / t₀)) = fun s ↦ lamF * xt n (t₀⁻¹ * s) := by
      ext t; simp [div_eq_mul_inv, mul_comm]
    have h2 := deriv_rescaled_arg (f := fun s ↦ lamF * xt n s) (inv_ne_zero ht₀) (t₀ * tt)
    rw [h1, h2, inv_mul_cancel_left₀ ht₀, deriv_const_mul_field]
    ring
  have hd2 : ∀ n tt,
      deriv (deriv (fun t ↦ lamF * xt n (t / t₀))) (t₀ * tt) =
        (lamF / t₀ ^ 2) * deriv (deriv (xt n)) tt := by
    intro n tt
    have hfun : deriv (fun t ↦ lamF * xt n (t / t₀)) =
        fun t ↦ (lamF / t₀) * deriv (xt n) (t₀⁻¹ * t) := by
      ext t
      have hts : t = t₀ * (t₀⁻¹ * t) := by field_simp [ht₀]
      rw [hts, hd1, inv_mul_cancel_left₀ ht₀]
    have h2 := deriv_rescaled_arg (f := fun s ↦ (lamF / t₀) * deriv (xt n) s)
      (inv_ne_zero ht₀) (t₀ * tt)
    rw [hfun, h2, inv_mul_cancel_left₀ ht₀, deriv_const_mul_field]
    ring
  have hdx : ∀ xt₀ tt,
      deriv (fun ξ ↦ h₀ * ht (ξ / lamF) tt) (lamF * xt₀) =
        (h₀ / lamF) * deriv (fun u ↦ ht u tt) xt₀ := by
    intro xt₀ tt
    have h1 : (fun ξ ↦ h₀ * ht (ξ / lamF) tt) = fun u ↦ h₀ * ht (lamF⁻¹ * u) tt := by
      ext ξ; simp [div_eq_mul_inv, mul_comm]
    have h2 := deriv_rescaled_arg (f := fun u ↦ h₀ * ht u tt) (inv_ne_zero hlam) (lamF * xt₀)
    rw [h1, h2, inv_mul_cancel_left₀ hlam, deriv_const_mul_field]
    ring
  have hdt : ∀ xt₀ tt,
      deriv (fun τ ↦ h₀ * ht xt₀ (τ / t₀)) (t₀ * tt) =
        (h₀ / t₀) * deriv (fun s ↦ ht xt₀ s) tt := by
    intro xt₀ tt
    have h1 : (fun τ ↦ h₀ * ht xt₀ (τ / t₀)) = fun s ↦ h₀ * ht xt₀ (t₀⁻¹ * s) := by
      ext τ; simp [div_eq_mul_inv, mul_comm]
    have h2 := deriv_rescaled_arg (f := fun s ↦ h₀ * ht xt₀ s) (inv_ne_zero ht₀) (t₀ * tt)
    rw [h1, h2, inv_mul_cancel_left₀ ht₀, deriv_const_mul_field]
    ring
  constructor
  · rintro ⟨hode, hpde⟩
    refine ⟨fun n tt ↦ ?_, fun xt₀ tt ↦ ?_⟩
    · have h := hode n (t₀ * tt)
      dsimp only at h
      rw [hd2, hd1, mul_div_cancel_left₀ _ ht₀, hdx] at h
      have hscale : m * (lamF / t₀ ^ 2) = D * (lamF / t₀) := by
        dsimp [t₀]; field_simp [hm, hD, hlam]
      have hrhs : -m * g * (h₀ / lamF) = -(D * (lamF / t₀)) := by
        dsimp [t₀, h₀]; field_simp [hm, hD, hg, hlam]
      have h_eq : D * (lamF / t₀) * (deriv (deriv (xt n)) tt + deriv (xt n) tt) =
          D * (lamF / t₀) * (-deriv (fun u ↦ ht u tt) (xt n tt)) := by
        calc
          D * (lamF / t₀) * (deriv (deriv (xt n)) tt + deriv (xt n) tt)
              = m * (lamF / t₀ ^ 2 * deriv (deriv (xt n)) tt) +
                  D * (lamF / t₀ * deriv (xt n) tt) := by
                rw [← mul_assoc, hscale]; ring
          _ = -m * g * (h₀ / lamF * deriv (fun u ↦ ht u tt) (xt n tt)) := h
          _ = D * (lamF / t₀) * (-deriv (fun u ↦ ht u tt) (xt n tt)) := by
                rw [← mul_assoc, hrhs]; ring
      exact mul_left_cancel₀ (mul_ne_zero hD (div_ne_zero hlam ht₀)) h_eq
    · have h := hpde (lamF * xt₀) (t₀ * tt)
      dsimp only at h
      rw [mul_div_cancel_left₀ _ hlam, hdt, mul_div_cancel_left₀ _ ht₀] at h
      have hsum : (1 / TF) * ∑ k : Fin N, H₀ * Ht ((lamF * xt₀ - lamF * xt k tt) / lamF) =
          (h₀ / t₀) * ∑ k : Fin N, Ht (xt₀ - xt k tt) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have harg : (lamF * xt₀ - lamF * xt k tt) / lamF = xt₀ - xt k tt := by field_simp [hlam]
        rw [harg]
        dsimp [H₀]
        field_simp [hTF, ht₀]
      rw [hsum] at h
      have h_eq : (h₀ / t₀) * (deriv (fun s ↦ ht xt₀ s) tt + (t₀ / TM) * ht xt₀ tt) =
          (h₀ / t₀) * ∑ k : Fin N, Ht (xt₀ - xt k tt) := by
        calc
          (h₀ / t₀) * (deriv (fun s ↦ ht xt₀ s) tt + (t₀ / TM) * ht xt₀ tt)
              = h₀ / t₀ * deriv (fun s ↦ ht xt₀ s) tt + 1 / TM * (h₀ * ht xt₀ tt) := by
                field_simp [ht₀]
          _ = (h₀ / t₀) * ∑ k : Fin N, Ht (xt₀ - xt k tt) := h
      exact mul_left_cancel₀ (div_ne_zero hh₀ ht₀) h_eq
  · rintro ⟨hode, hpde⟩
    refine ⟨fun n t ↦ ?_, fun ξ t ↦ ?_⟩
    · dsimp only
      have hts : t = t₀ * (t / t₀) := by field_simp [ht₀]
      rw [hts, hd2, hd1, mul_div_cancel_left₀ _ ht₀, hdx]
      have h := hode n (t / t₀)
      have h1 : m * (lamF / t₀ ^ 2) = D * (lamF / t₀) := by
        dsimp [t₀]; field_simp [hm, hD, hlam]
      have h2 : -m * g * (h₀ / lamF) = -(D * (lamF / t₀)) := by
        dsimp [t₀, h₀]; field_simp [hm, hD, hg, hlam]
      calc
        m * (lamF / t₀ ^ 2 * deriv (deriv (xt n)) (t / t₀)) +
            D * (lamF / t₀ * deriv (xt n) (t / t₀))
            = D * (lamF / t₀) * (deriv (deriv (xt n)) (t / t₀) + deriv (xt n) (t / t₀)) := by
              rw [← mul_assoc, h1]; ring
        _ = D * (lamF / t₀) * (-deriv (fun u ↦ ht u (t / t₀)) (xt n (t / t₀))) := by rw [h]
        _ = -m * g * (h₀ / lamF * deriv (fun u ↦ ht u (t / t₀)) (xt n (t / t₀))) := by
              rw [← mul_assoc, h2]; ring
    · dsimp only
      have hx : ξ = lamF * (ξ / lamF) := by field_simp [hlam]
      have hts : t = t₀ * (t / t₀) := by field_simp [ht₀]
      rw [hx, hts, mul_div_cancel_left₀ _ hlam, hdt, mul_div_cancel_left₀ _ ht₀]
      have h := hpde (ξ / lamF) (t / t₀)
      have hsum :
          (1 / TF) * ∑ k : Fin N, H₀ * Ht ((lamF * (ξ / lamF) - lamF * xt k (t / t₀)) / lamF) =
            (h₀ / t₀) * ∑ k : Fin N, Ht (ξ / lamF - xt k (t / t₀)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have harg : (lamF * (ξ / lamF) - lamF * xt k (t / t₀)) / lamF =
            ξ / lamF - xt k (t / t₀) := by
          field_simp [hlam]
        rw [harg]
        dsimp [H₀]
        field_simp [hTF, ht₀]
      rw [hsum]
      calc
        h₀ / t₀ * deriv (fun s ↦ ht (ξ / lamF) s) (t / t₀) +
            1 / TM * (h₀ * ht (ξ / lamF) (t / t₀))
            = (h₀ / t₀) * (deriv (fun s ↦ ht (ξ / lamF) s) (t / t₀) +
                (t₀ / TM) * ht (ξ / lamF) (t / t₀)) := by field_simp [ht₀]
        _ = (h₀ / t₀) * ∑ k : Fin N, Ht (ξ / lamF - xt k (t / t₀)) := by rw [h]

/-- Dimensionless separation distance $\delta = \Lambda / N$ between adjacent equispaced
droplets. -/
noncomputable def latticeSpacing (Λ : ℝ) (N : ℕ) : ℝ := Λ / (N : ℝ)

/-- Angular spacing $\alpha = 2\pi / N$ between adjacent droplets (Section 3). -/
noncomputable def angularSpacing (N : ℕ) : ℝ := 2 * Real.pi / (N : ℝ)

/-- Half-wavenumber bound $\overline{N} = \lfloor N / 2 \rfloor$. -/
def halfCount (N : ℕ) : ℕ := N / 2

theorem latticeSpacing_def (Λ : ℝ) (N : ℕ) : latticeSpacing Λ N = Λ / (N : ℝ) := by
  unfold latticeSpacing
  rfl

theorem angularSpacing_def (N : ℕ) : angularSpacing N = 2 * Real.pi / (N : ℝ) := by
  unfold angularSpacing
  rfl

theorem natCast_mul_latticeSpacing (Λ : ℝ) {N : ℕ} (hN : N ≠ 0) :
    (N : ℝ) * latticeSpacing Λ N = Λ := by
  unfold latticeSpacing
  exact mul_div_cancel₀ Λ (Nat.cast_ne_zero.mpr hN)

/-- Equilibrium position $x_n^{(0)} = (n + 1)\delta$ (indexing $n \in \mathrm{Fin}\,N$ as
$1, \dots, N$). -/
noncomputable def steadyPosition (Λ : ℝ) (N : ℕ) (n : Fin N) : ℝ :=
  ((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N

theorem steadyPosition_def (Λ : ℝ) (N : ℕ) (n : Fin N) :
    steadyPosition Λ N n = ((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N := by
  unfold steadyPosition
  rfl

/-- Steady free-surface elevation $h_0(x) = \nu^{-1} \sum_{m=1}^N \mathcal{H}(x - m\delta)$
(Eq. (7)). -/
noncomputable def steadyWaveField (H : ℝ → ℝ) (Λ ν : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (1 / ν) * ∑ m : Fin N, H (x - steadyPosition Λ N m)

theorem steadyWaveField_def (H : ℝ → ℝ) (Λ ν : ℝ) (N : ℕ) (x : ℝ) :
    steadyWaveField H Λ ν N x = (1 / ν) * ∑ m : Fin N, H (x - steadyPosition Λ N m) := by
  unfold steadyWaveField
  rfl

/-- Iterated spatial derivative of a periodic function is periodic of the same period. -/
theorem iteratedDeriv_periodic {H : ℝ → ℝ} {Λ : ℝ} (hper : ∀ x, H (x + Λ) = H x) (k : ℕ) (x : ℝ) :
    iteratedDeriv k H (x + Λ) = iteratedDeriv k H x := by
  induction k generalizing x with
  | zero => exact hper x
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k H = fun y ↦ iteratedDeriv k H (y + Λ) := by
      ext y; exact (ih y).symm
    have hshift : deriv (fun y ↦ iteratedDeriv k H (y + Λ)) x =
        deriv (iteratedDeriv k H) (x + Λ) := by
      have hcomp : (fun y ↦ iteratedDeriv k H (y + Λ)) =
          iteratedDeriv k H ∘ (fun y ↦ id y + Λ) := rfl
      by_cases hd : DifferentiableAt ℝ (iteratedDeriv k H) (x + Λ)
      · rw [hcomp, deriv_comp x hd (differentiableAt_id.add_const Λ)]
        simp
      · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ iteratedDeriv k H (y + Λ)) x := by
          intro hdc
          have hx_eq : id (x + Λ) - Λ = x := by simp
          have hdc' : DifferentiableAt ℝ (fun y ↦ iteratedDeriv k H (y + Λ)) (id (x + Λ) - Λ) := by
            rwa [hx_eq]
          have hsub : DifferentiableAt ℝ ((fun y ↦ iteratedDeriv k H (y + Λ)) ∘ fun y ↦ id y - Λ)
              (x + Λ) := hdc'.comp (x + Λ) (differentiableAt_id.sub_const Λ)
          have heq :
              ((fun y ↦ iteratedDeriv k H (y + Λ)) ∘ fun y ↦ id y - Λ) = iteratedDeriv k H := by
            ext z; simp
          rw [heq] at hsub
          exact hd hsub
        rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnot]
    rw [← hshift, ← hfun]

/-- Iterated spatial derivative of an even function has parity $(-1)^k$. -/
theorem iteratedDeriv_even_neg {H : ℝ → ℝ} (heven : Function.Even H) (k : ℕ) (x : ℝ) :
    iteratedDeriv k H (-x) = (-1 : ℝ) ^ k * iteratedDeriv k H x := by
  induction k generalizing x with
  | zero => simp [heven x]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : (fun y ↦ iteratedDeriv k H (-y)) =
        fun y ↦ (-1 : ℝ) ^ k * iteratedDeriv k H y := by
      ext y; exact ih y
    have hneg : deriv (fun y ↦ iteratedDeriv k H (-y)) x =
        -deriv (iteratedDeriv k H) (-x) := by
      have hcomp : (fun y ↦ iteratedDeriv k H (-y)) = iteratedDeriv k H ∘ Neg.neg := rfl
      by_cases hd : DifferentiableAt ℝ (iteratedDeriv k H) (-x)
      · rw [hcomp, deriv_comp x hd (differentiableAt_id.neg : DifferentiableAt ℝ Neg.neg x)]
        simp
      · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ iteratedDeriv k H (-y)) x := by
          intro hdc
          have hx_neg : -(-x) = x := neg_neg x
          have hdc' : DifferentiableAt ℝ (fun y ↦ iteratedDeriv k H (-y)) (-(-x)) := by
            rwa [hx_neg]
          have hcomp2 :
              DifferentiableAt ℝ ((fun y ↦ iteratedDeriv k H (-y)) ∘ Neg.neg) (-x) :=
            hdc'.comp (-x) (differentiableAt_id.neg : DifferentiableAt ℝ Neg.neg (-x))
          have heq :
              ((fun y ↦ iteratedDeriv k H (-y)) ∘ Neg.neg) = iteratedDeriv k H := by
            ext z; simp
          rw [heq] at hcomp2
          exact hd hcomp2
        rw [deriv_zero_of_not_differentiableAt hd,
          deriv_zero_of_not_differentiableAt hnot, neg_zero]
    have hmul : deriv (fun y ↦ (-1 : ℝ) ^ k * iteratedDeriv k H y) x =
        (-1 : ℝ) ^ k * deriv (iteratedDeriv k H) x :=
      deriv_const_mul_field ((-1 : ℝ) ^ k)
    have heq_deriv : -deriv (iteratedDeriv k H) (-x) =
        (-1 : ℝ) ^ k * deriv (iteratedDeriv k H) x := by
      rw [← hneg, hfun, hmul]
    calc
      deriv (iteratedDeriv k H) (-x) = -(-deriv (iteratedDeriv k H) (-x)) := by ring
      _ = -((-1 : ℝ) ^ k * deriv (iteratedDeriv k H) x) := by rw [heq_deriv]
      _ = (-1 : ℝ) ^ (k + 1) * deriv (iteratedDeriv k H) x := by rw [pow_succ']; ring

/-- Any $\Lambda$-periodic odd function sums to $0$ over the $N$ equispaced lattice offsets
$(j + 1)\delta$ ($\delta = \Lambda / N$). -/
theorem sum_lattice_offsets_eq_zero_of_odd_periodic {g : ℝ → ℝ} {Λ : ℝ}
    (hodd : Function.Odd g) (hper : ∀ x, g (x + Λ) = g x) {N : ℕ} (hN : N ≠ 0) :
    ∑ j : Fin N, g (((j.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) = 0 := by
  have hNδ : ((N : ℕ) : ℝ) * latticeSpacing Λ N = Λ := natCast_mul_latticeSpacing Λ hN
  have hg0 : g 0 = 0 := by
    have h0 := hodd 0
    simp only [neg_zero] at h0
    linarith
  have hperiod_nat : g (((N : ℕ) : ℝ) * latticeSpacing Λ N) = g 0 := by
    rw [hNδ]
    simpa using hper 0
  have hsum_shift :
      ∑ j : Fin N, g (((j.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) =
        ∑ r ∈ Finset.range N, g ((r : ℝ) * latticeSpacing Λ N) := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ g (((r + 1 : ℕ) : ℝ) * latticeSpacing Λ N))]
    rcases Nat.exists_eq_succ_of_ne_zero hN with ⟨M, rfl⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, hg0, add_zero]
    rw [hperiod_nat, hg0, add_zero]
  rw [hsum_shift]
  have hneg_sum :
      ∑ r ∈ Finset.range N, g ((r : ℝ) * latticeSpacing Λ N) =
        -∑ r ∈ Finset.range N, g ((r : ℝ) * latticeSpacing Λ N) := by
    rcases Nat.exists_eq_succ_of_ne_zero hN with ⟨M, rfl⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, hg0, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun r _ ↦ M - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr ⊢
      omega
    · intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_range] at hr₁ hr₂
      omega
    · intro b hb
      rw [Finset.mem_range] at hb
      refine ⟨M - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr
      rw [Finset.mem_range] at hr
      have hcast : (((M - 1 - r + 1 : ℕ) : ℝ)) = ((M + 1 : ℕ) : ℝ) - ((r + 1 : ℕ) : ℝ) := by
        have hle : r + 1 ≤ M + 1 := by omega
        have hsub : M - 1 - r + 1 = (M + 1) - (r + 1) := by omega
        rw [hsub, Nat.cast_sub hle]
      have harg : (((M - 1 - r + 1 : ℕ) : ℝ)) * latticeSpacing Λ (M + 1) =
          -(((r + 1 : ℕ) : ℝ) * latticeSpacing Λ (M + 1)) + Λ := by
        rw [hcast, sub_mul, hNδ]
        ring
      rw [harg, hper, hodd, neg_neg]
  linarith

/-- Shifting a $\Lambda$-periodic sum over the $N$ equispaced lattice nodes by any node index
$n \in \mathrm{Fin}\,N$ leaves the sum invariant. -/
theorem sum_lattice_shift_eq {f : ℝ → ℝ} {Λ : ℝ} (hper : ∀ x, f (x + Λ) = f x)
    {N : ℕ} (hN : N ≠ 0) (n : Fin N) :
    ∑ m : Fin N, f (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
        ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) =
      ∑ j : Fin N, f (((j.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) := by
  have hNδ : ((N : ℕ) : ℝ) * latticeSpacing Λ N = Λ := natCast_mul_latticeSpacing Λ hN
  have hperiod_nat : f (((N : ℕ) : ℝ) * latticeSpacing Λ N) = f 0 := by
    rw [hNδ]
    simpa using hper 0
  have hshift_r :
      ∑ j : Fin N, f (((j.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) =
        ∑ r ∈ Finset.range N, f ((r : ℝ) * latticeSpacing Λ N) := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ f (((r + 1 : ℕ) : ℝ) * latticeSpacing Λ N))]
    rcases Nat.exists_eq_succ_of_ne_zero hN with ⟨M, rfl⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul]
    rw [hperiod_nat]
  rw [hshift_r,
    Fin.sum_univ_eq_sum_range (fun m ↦ f (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
      ((m + 1 : ℕ) : ℝ) * latticeSpacing Λ N))]
  refine Finset.sum_bij (fun m _ ↦ (n.1 + N - m) % N) ?_ ?_ ?_ ?_
  · intro m hm
    exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hN))
  · intro m₁ hm₁ m₂ hm₂ hmod
    rw [Finset.mem_range] at hm₁ hm₂
    by_cases h1 : n.1 + N - m₁ < N <;> by_cases h2 : n.1 + N - m₂ < N
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  · intro r hr
    rw [Finset.mem_range] at hr
    by_cases hle : r ≤ n.1
    · refine ⟨n.1 - r, Finset.mem_range.mpr (by omega), ?_⟩
      have heq : n.1 + N - (n.1 - r) = N + r := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hr]
    · refine ⟨n.1 + N - r, Finset.mem_range.mpr (by omega), ?_⟩
      have heq : n.1 + N - (n.1 + N - r) = r := by omega
      rw [heq, Nat.mod_eq_of_lt hr]
  · intro m hm
    rw [Finset.mem_range] at hm
    by_cases hle : m ≤ n.1
    · have hlt : n.1 + N - m ≥ N := by omega
      have hmod : (n.1 + N - m) % N = n.1 - m := by
        rw [Nat.mod_eq_sub_mod hlt, Nat.mod_eq_of_lt (by omega)]
        exact Nat.sub_eq_of_eq_add (by omega)
      rw [hmod]
      have hcast : ((n.1 - m : ℕ) : ℝ) = ((n.1 + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [hcast, sub_mul]
    · have hlt : n.1 + N - m < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have hcast : ((n.1 + N - m : ℕ) : ℝ) =
          ((n.1 + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) + (N : ℝ) := by
        have hle2 : m ≤ n.1 + N := by omega
        rw [Nat.cast_sub hle2]
        push_cast
        ring
      rw [hcast, add_mul, sub_mul, hNδ, hper]

/-- Iterated spatial derivative of the steady free-surface elevation $h_0$ when $\mathcal{H}$ is
sufficiently differentiable (Eq. (7)). -/
theorem iteratedDeriv_steadyWaveField {H : ℝ → ℝ} (Λ ν : ℝ) (N k : ℕ)
    (hdiff : ∀ r < k, Differentiable ℝ (iteratedDeriv r H)) (x : ℝ) :
    iteratedDeriv k (steadyWaveField H Λ ν N) x =
      (1 / ν) * ∑ m : Fin N, iteratedDeriv k H (x - steadyPosition Λ N m) := by
  induction k generalizing x with
  | zero =>
    unfold steadyWaveField
    rfl
  | succ k ih =>
    simp_rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (steadyWaveField H Λ ν N) =
        fun y ↦ (1 / ν) * ∑ m : Fin N, iteratedDeriv k H (y - steadyPosition Λ N m) := by
      ext y
      exact ih (fun r hr ↦ hdiff r (Nat.lt_succ_of_lt hr)) y
    rw [hfun, deriv_const_mul_field]
    congr 1
    have hd_sum : ∀ m ∈ (Finset.univ : Finset (Fin N)),
        DifferentiableAt ℝ (fun y ↦ iteratedDeriv k H (y - steadyPosition Λ N m)) x := by
      intro m _
      exact (hdiff k (Nat.lt_succ_self k) (x - steadyPosition Λ N m)).comp x
        (differentiableAt_id.sub_const _)
    have hsum_fn : (fun y ↦ ∑ m : Fin N, iteratedDeriv k H (y - steadyPosition Λ N m)) =
        ∑ m : Fin N, (fun y ↦ iteratedDeriv k H (y - steadyPosition Λ N m)) := by
      ext y; simp
    rw [hsum_fn, deriv_sum hd_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcomp : (fun y ↦ iteratedDeriv k H (y - steadyPosition Λ N m)) =
        iteratedDeriv k H ∘ (fun y ↦ id y - steadyPosition Λ N m) := rfl
    rw [hcomp, deriv_comp x (hdiff k (Nat.lt_succ_self k) _) (differentiableAt_id.sub_const _)]
    simp

/-- At every lattice node $x_n^{(0)} = (n + 1)\delta$, all odd spatial derivatives of the
steady free-surface elevation $h_0$ vanish (Eqs. (7) and (25)). -/
theorem steadyWaveField_iteratedDeriv_odd_at_node {H : ℝ → ℝ} {Λ : ℝ} (ν : ℝ)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0)
    (j : ℕ) (hdiff : ∀ r < 2 * j + 1, Differentiable ℝ (iteratedDeriv r H))
    (n : Fin N) :
    iteratedDeriv (2 * j + 1) (steadyWaveField H Λ ν N) (steadyPosition Λ N n) = 0 := by
  rw [iteratedDeriv_steadyWaveField Λ ν N (2 * j + 1) hdiff]
  have hodd_deriv : Function.Odd (iteratedDeriv (2 * j + 1) H) := by
    intro x
    rw [iteratedDeriv_even_neg heven (2 * j + 1) x, Odd.neg_one_pow ⟨j, rfl⟩]
    ring
  have hper_deriv : ∀ x, iteratedDeriv (2 * j + 1) H (x + Λ) = iteratedDeriv (2 * j + 1) H x :=
    iteratedDeriv_periodic hper (2 * j + 1)
  have hshift := sum_lattice_shift_eq (f := iteratedDeriv (2 * j + 1) H) hper_deriv hN n
  have hzero := sum_lattice_offsets_eq_zero_of_odd_periodic hodd_deriv hper_deriv hN
  unfold steadyPosition
  rw [hshift, hzero, mul_zero]

/-- In particular, the first spatial derivative $\partial_x h_0(x_n^{(0)})$ vanishes at every
equispaced droplet position (Eq. (7)). -/
theorem steadyWaveField_deriv_at_node {H : ℝ → ℝ} {Λ : ℝ} (ν : ℝ)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (hdiff : Differentiable ℝ H) (n : Fin N) :
    deriv (steadyWaveField H Λ ν N) (steadyPosition Λ N n) = 0 := by
  have h := steadyWaveField_iteratedDeriv_odd_at_node ν heven hper hN 0
    (fun r hr ↦ by
      have hr0 : r = 0 := Nat.lt_one_iff.mp hr
      subst hr0
      simpa using hdiff) n
  simpa using h

/-- The equispaced static lattice $x_n(t) \equiv (n + 1)\delta$, $h(x, t) \equiv h_0(x)$ is an
exact steady-state solution of Eqs. (5a)–(5b) (Eq. (7)). -/
theorem steadyLattice_isDimensionlessLatticeSolution {H : ℝ → ℝ} {Λ ν : ℝ}
    (hν : ν ≠ 0) (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (hdiff : Differentiable ℝ H) :
    IsDimensionlessLatticeSolution ν H
      (fun n _ ↦ steadyPosition Λ N n)
      (fun ξ _ ↦ steadyWaveField H Λ ν N ξ) := by
  refine ⟨fun n t ↦ ?_, fun ξ t ↦ ?_⟩
  · dsimp only
    have hd1 : deriv (fun _ : ℝ ↦ steadyPosition Λ N n) = fun _ ↦ 0 := by
      ext τ; exact deriv_const τ _
    rw [hd1, deriv_const, zero_add, steadyWaveField_deriv_at_node ν heven hper hN hdiff n,
      neg_zero]
  · dsimp only
    rw [deriv_const, zero_add, steadyWaveField_def]
    field_simp [hν]

/-- Discrete cosine transform coefficients
$c_k = \sum_{n=1}^N \cos(k n \alpha)\mathcal{H}''(n \delta)$ (Eq. (13)). -/
noncomputable def dctCoeff (H : ℝ → ℝ) (Λ : ℝ) (N k : ℕ) : ℝ :=
  ∑ n : Fin N, Real.cos ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
    iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N)

theorem dctCoeff_def (H : ℝ → ℝ) (Λ : ℝ) (N k : ℕ) :
    dctCoeff H Λ N k =
      ∑ n : Fin N, Real.cos ((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * angularSpacing N) *
        iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) := by
  unfold dctCoeff
  rfl

/-- Symmetry $c_{N - k} = c_k$ for $k \le N$, justifying restriction to
$k \in \{0, \dots, \lfloor N / 2 \rfloor\}$ (Section 3). -/
theorem dctCoeff_sub (H : ℝ → ℝ) (Λ : ℝ) {N k : ℕ} (hN : N ≠ 0) (hk : k ≤ N) :
    dctCoeff H Λ N (N - k) = dctCoeff H Λ N k := by
  unfold dctCoeff angularSpacing
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hcast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk
  have harg : ((N - k : ℕ) : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ)) =
      ((n.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) -
        (k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ)) := by
    rw [hcast]
    field_simp [Nat.cast_ne_zero.mpr hN]
  rw [harg]
  have hper_cos : Real.cos (((n.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) -
      (k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ))) =
      Real.cos (-((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ)))) := by
    have heq : ((n.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) -
        (k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ)) =
        -((k : ℝ) * ((n.1 + 1 : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ))) +
          ((n.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
    rw [heq, Real.cos_add_nat_mul_two_pi]
  rw [hper_cos, Real.cos_neg]

/-- Row sum of $\mathcal{H}''(\delta(n - m))$ equals $c_0$. -/
theorem sum_secondDeriv_shift_eq_dctCoeff_zero {H : ℝ → ℝ} {Λ : ℝ}
    (hper : ∀ x, H (x + Λ) = H x) {N : ℕ} (hN : N ≠ 0) (n : Fin N) :
    ∑ m : Fin N, iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
        ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) =
      dctCoeff H Λ N 0 := by
  have hshift := sum_lattice_shift_eq (f := iteratedDeriv 2 H) (iteratedDeriv_periodic hper 2) hN n
  rw [hshift]
  unfold dctCoeff
  simp

/-- Discrete Fourier action of the kernel $\mathcal{H}''(\delta(n - m))$ on the mode
$e^{\mathrm{i} k m \alpha}$ equals $c_k e^{\mathrm{i} k n \alpha}$ (Eqs. (11) and (13)). -/
theorem sum_secondDeriv_mul_cexp_eq_dctCoeff {H : ℝ → ℝ} {Λ : ℝ} (hΛ : Λ ≠ 0)
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k : ℕ) (n : Fin N) :
    ∑ m : Fin N,
      ((iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
        ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * ((m.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ)) =
      (dctCoeff H Λ N k : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ)) := by
  have hδ : latticeSpacing Λ N ≠ 0 := div_ne_zero hΛ (Nat.cast_ne_zero.mpr hN)
  have harg_eq : ∀ u : ℝ, u * (2 * Real.pi / Λ) =
      (u / latticeSpacing Λ N) * angularSpacing N := by
    intro u
    unfold latticeSpacing angularSpacing
    field_simp [hΛ, Nat.cast_ne_zero.mpr hN]
  have hcos_shift :
      ∑ m : Fin N,
        Real.cos ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) * angularSpacing N) *
          iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
            ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) =
        dctCoeff H Λ N k := by
    have hper_prod : ∀ x,
        Real.cos ((k : ℝ) * (x + Λ) * (2 * Real.pi / Λ)) * iteratedDeriv 2 H (x + Λ) =
          Real.cos ((k : ℝ) * x * (2 * Real.pi / Λ)) * iteratedDeriv 2 H x := by
      intro x
      have harg : (k : ℝ) * (x + Λ) * (2 * Real.pi / Λ) =
          (k : ℝ) * x * (2 * Real.pi / Λ) + (k : ℝ) * (2 * Real.pi) := by
        field_simp [hΛ]
      rw [harg, Real.cos_add_nat_mul_two_pi, iteratedDeriv_periodic hper 2]
    have hshift := sum_lattice_shift_eq
      (f := fun x ↦ Real.cos ((k : ℝ) * x * (2 * Real.pi / Λ)) * iteratedDeriv 2 H x)
      hper_prod hN n
    have hterm1 : ∀ m : Fin N,
        Real.cos ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) * (2 * Real.pi / Λ)) =
        Real.cos ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) * angularSpacing N) := by
      intro m
      rw [mul_assoc (k : ℝ), harg_eq]
      congr 1
      have hsub : (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) / latticeSpacing Λ N =
          ((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ) := by
        rw [← sub_mul, mul_div_cancel_right₀ _ hδ]
      rw [hsub, mul_assoc]
    have hterm2 : ∀ j : Fin N,
        Real.cos ((k : ℝ) * (((j.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) * (2 * Real.pi / Λ)) =
        Real.cos ((k : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * angularSpacing N) := by
      intro j
      rw [mul_assoc (k : ℝ), harg_eq, mul_div_cancel_right₀ _ hδ, mul_assoc]
    simp_rw [hterm1, hterm2] at hshift
    exact hshift
  have hsin_shift :
      ∑ m : Fin N,
        Real.sin ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) * angularSpacing N) *
          iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
            ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) = 0 := by
    have hper_prod : ∀ x,
        Real.sin ((k : ℝ) * (x + Λ) * (2 * Real.pi / Λ)) * iteratedDeriv 2 H (x + Λ) =
          Real.sin ((k : ℝ) * x * (2 * Real.pi / Λ)) * iteratedDeriv 2 H x := by
      intro x
      have harg : (k : ℝ) * (x + Λ) * (2 * Real.pi / Λ) =
          (k : ℝ) * x * (2 * Real.pi / Λ) + (k : ℝ) * (2 * Real.pi) := by
        field_simp [hΛ]
      rw [harg, Real.sin_add_nat_mul_two_pi, iteratedDeriv_periodic hper 2]
    have hodd_prod : Function.Odd
        (fun x ↦ Real.sin ((k : ℝ) * x * (2 * Real.pi / Λ)) * iteratedDeriv 2 H x) := by
      intro x
      have hev2 : iteratedDeriv 2 H (-x) = iteratedDeriv 2 H x := by
        rw [iteratedDeriv_even_neg heven 2 x]
        norm_num
      have hsin_neg : Real.sin ((k : ℝ) * (-x) * (2 * Real.pi / Λ)) =
          -Real.sin ((k : ℝ) * x * (2 * Real.pi / Λ)) := by
        have ha : (k : ℝ) * (-x) * (2 * Real.pi / Λ) =
            -((k : ℝ) * x * (2 * Real.pi / Λ)) := by ring
        rw [ha, Real.sin_neg]
      dsimp
      rw [hsin_neg, hev2]
      ring
    have hshift := sum_lattice_shift_eq
      (f := fun x ↦ Real.sin ((k : ℝ) * x * (2 * Real.pi / Λ)) * iteratedDeriv 2 H x)
      hper_prod hN n
    have hzero := sum_lattice_offsets_eq_zero_of_odd_periodic hodd_prod hper_prod hN
    rw [hzero] at hshift
    have hterm1 : ∀ m : Fin N,
        Real.sin ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) * (2 * Real.pi / Λ)) =
        Real.sin ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) * angularSpacing N) := by
      intro m
      rw [mul_assoc (k : ℝ), harg_eq]
      congr 1
      have hsub : (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) / latticeSpacing Λ N =
          ((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ) := by
        rw [← sub_mul, mul_div_cancel_right₀ _ hδ]
      rw [hsub, mul_assoc]
    simp_rw [hterm1] at hshift
    exact hshift
  have hexp_split : ∀ m : Fin N,
      Complex.exp (Complex.I * (k : ℂ) * ((m.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ)) *
          Complex.exp (-(((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) *
            angularSpacing N : ℝ) : ℂ) * Complex.I) := by
    intro m
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have heuler : ∀ θ : ℝ,
      Complex.exp (-(θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    intro θ
    have h1 : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hrew :
      ∑ m : Fin N,
        ((iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * ((m.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ)) =
      (∑ m : Fin N,
        ((iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) : ℝ) : ℂ) *
          ((Real.cos ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) *
              angularSpacing N) : ℂ) -
            (Real.sin ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) *
              angularSpacing N) : ℂ) * Complex.I)) *
        Complex.exp (Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hexp_split m, heuler]
    ring
  have hsplit :
      ∑ m : Fin N,
        ((iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
          ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) : ℝ) : ℂ) *
          ((Real.cos ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) *
              angularSpacing N) : ℂ) -
            (Real.sin ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) *
              angularSpacing N) : ℂ) * Complex.I) =
      ((∑ m : Fin N,
          Real.cos ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) * angularSpacing N) *
            iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
              ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) : ℝ) : ℂ) -
        ((∑ m : Fin N,
          Real.sin ((k : ℝ) * (((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ)) * angularSpacing N) *
            iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
              ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) : ℝ) : ℂ) * Complex.I := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrew, hsplit, hcos_shift, hsin_shift]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]

end Papers.arxiv_2003_02220
