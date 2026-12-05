module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic Conjugacy, Disk Neumann Potentials, and Renormalized Ginzburg–Landau Energy

This module formalizes the harmonic-conjugate formulation of cross-field potentials, the exact
Neumann problem on the unit disk, and the renormalized Ginzburg–Landau energy asymptotics from
Macq, Reberol, Henrotte, Beaufort, Chemin, Remacle, and Van Schaftingen, *Ginzburg-Landau energy
and placement of singularities in generated cross fields* (`arXiv:2010.16381`, Section 2.6.1 and
Section 4.3), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2010_16381.planarGrad`, `Papers.arxiv_2010_16381.rotGrad`,
  `Papers.arxiv_2010_16381.differentiableAt_complex_iff_cauchyRiemann`,
  `Papers.arxiv_2010_16381.cauchyRiemann_grad_orthogonal_and_norm_eq`,
  `Papers.arxiv_2010_16381.harmonicOnNhd_re_im_of_differentiableOn`,
  `Papers.arxiv_2010_16381.exists_harmonicConjugate_on_ball`: the planar gradient
  $\nabla H$, $90^\circ$-rotated gradient $\nabla^T \theta$, Cauchy–Riemann equivalence
  $\nabla H = \nabla^T \theta$ for $w = H + i \theta$, gradient orthogonality and norm equality,
  harmonicity of real and imaginary parts, and local existence of a harmonic conjugate on open
  balls.
- `Papers.arxiv_2010_16381.diskNeumannAtom`,
  `Papers.arxiv_2010_16381.diskNeumannPotential`,
  `Papers.arxiv_2010_16381.harmonicAt_log_norm_sub`,
  `Papers.arxiv_2010_16381.harmonicAt_log_norm_one_sub_conj_mul`,
  `Papers.arxiv_2010_16381.harmonicOnNhd_diskNeumannPotential`,
  `Papers.arxiv_2010_16381.harmonicAt_diskNeumannPotential_sub_log`,
  `Papers.arxiv_2010_16381.hasDerivAt_diskNeumannAtom_radial`,
  `Papers.arxiv_2010_16381.hasDerivAt_diskNeumannPotential_radial`,
  `Papers.arxiv_2010_16381.diskNeumannPotential_neumann_eq_one_iff`,
  `Papers.arxiv_2010_16381.exists_local_phase_of_diskNeumannPotential`: the method-of-images
  Neumann potential $H$ on the unit disk (`\eqref{eq:pb}`), its harmonicity away from the
  singularities, exact logarithmic pole weights $k_j / 4$, constant unit normal derivative
  characterization $\partial_n H = 1 \iff \sum_j k_j = 4$, and local harmonic-conjugate phase
  existence.
- `Papers.arxiv_2010_16381.diskRenormalizedEnergy`,
  `Papers.arxiv_2010_16381.tendsto_diskRenormalizedEnergy_coalesce_same_sign`,
  `Papers.arxiv_2010_16381.tendsto_diskRenormalizedEnergy_coalesce_opp_sign`,
  `Papers.arxiv_2010_16381.tendsto_diskRenormalizedEnergy_boundary`: the Bethuel–Brezis–Hélein
  renormalized Ginzburg–Landau energy $W$ on the unit disk and its three asymptotic laws
  (same-sign repulsion $W \to +\infty$, opposite-sign attraction $W \to -\infty$, and boundary
  repulsion $W \to +\infty$).
- `Papers.arxiv_2010_16381.fourSymmetricVortices`,
  `Papers.arxiv_2010_16381.fourSymmetricVortices_mem_ball`,
  `Papers.arxiv_2010_16381.fourSymmetricVortices_injective`,
  `Papers.arxiv_2010_16381.fourSymmetricVortices_neumann_eq_one`,
  `Papers.arxiv_2010_16381.diskRenormalizedEnergy_fourSymmetricVortices`: concrete
  four-vortex symmetric disk configuration satisfying the unit Neumann boundary condition and
  closed-form energy $W = -4 \pi \log(4 r^3 (1 - r^8))$.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace Metric Real Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2010_16381

/-! ### Part 1: Cauchy–Riemann equations and harmonic conjugacy -/

/-- The planar gradient `∇f = (∂f/∂x, ∂f/∂y)` of a real-valued function on `ℂ`, identified with
the complex number `fderiv ℝ f z 1 + I * fderiv ℝ f z I`. -/
def planarGrad (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 : ℂ) + Complex.I * (fderiv ℝ f z Complex.I : ℂ)

/-- Definitional unfolding of `planarGrad`. -/
theorem planarGrad_def :
    planarGrad = fun (f : ℂ → ℝ) (z : ℂ) ↦
      (fderiv ℝ f z 1 : ℂ) + Complex.I * (fderiv ℝ f z Complex.I : ℂ) := by
  rfl

/-- Evaluation of `planarGrad` at `(f, z)`. -/
@[simp, grind =]
theorem planarGrad_apply (f : ℂ → ℝ) (z : ℂ) :
    planarGrad f z = (fderiv ℝ f z 1 : ℂ) + Complex.I * (fderiv ℝ f z Complex.I : ℂ) := by
  rfl

/-- The `90°`-rotated planar gradient `∇^T f = (∂f/∂y, -∂f/∂x) = -I * ∇f` of a real-valued
function on `ℂ`. -/
def rotGrad (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z Complex.I : ℂ) - Complex.I * (fderiv ℝ f z 1 : ℂ)

/-- Definitional unfolding of `rotGrad`. -/
theorem rotGrad_def :
    rotGrad = fun (f : ℂ → ℝ) (z : ℂ) ↦
      (fderiv ℝ f z Complex.I : ℂ) - Complex.I * (fderiv ℝ f z 1 : ℂ) := by
  rfl

/-- Evaluation of `rotGrad` at `(f, z)`. -/
@[simp, grind =]
theorem rotGrad_apply (f : ℂ → ℝ) (z : ℂ) :
    rotGrad f z = (fderiv ℝ f z Complex.I : ℂ) - Complex.I * (fderiv ℝ f z 1 : ℂ) := by
  rfl

/-- The rotated gradient `∇^T f` equals `-I * ∇f`. -/
theorem rotGrad_eq_neg_I_mul_planarGrad (f : ℂ → ℝ) (z : ℂ) :
    rotGrad f z = -Complex.I * planarGrad f z := by
  simp only [rotGrad_apply, planarGrad_apply]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma fderiv_re_add_I_im {H θ : ℂ → ℝ} {z : ℂ}
    (hH : DifferentiableAt ℝ H z) (hθ : DifferentiableAt ℝ θ z) (v : ℂ) :
    fderiv ℝ (fun w ↦ (H w : ℂ) + Complex.I * (θ w : ℂ)) z v =
      (fderiv ℝ H z v : ℂ) + Complex.I * (fderiv ℝ θ z v : ℂ) := by
  have h1 : HasFDerivAt (fun w ↦ (H w : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ H z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hH.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ Complex.I * (θ w : ℂ))
      ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp
        (Complex.ofRealCLM.comp (fderiv ℝ θ z))) z :=
    (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt.comp z
      (Complex.ofRealCLM.hasFDerivAt.comp z hθ.hasFDerivAt)
  rw [(h1.fun_add h2).fderiv]
  simp

/-- Cauchy–Riemann characterization of complex differentiability: a complex-valued function
`w = H + I * θ` is complex-differentiable at `z` if and only if `H` and `θ` are real-differentiable
at `z` and satisfy `∇H = ∇^T θ`. -/
theorem differentiableAt_complex_iff_cauchyRiemann {H θ : ℂ → ℝ} {z : ℂ} :
    DifferentiableAt ℂ (fun w ↦ (H w : ℂ) + Complex.I * (θ w : ℂ)) z ↔
      DifferentiableAt ℝ H z ∧ DifferentiableAt ℝ θ z ∧ planarGrad H z = rotGrad θ z := by
  rw [differentiableAt_complex_iff_differentiableAt_real]
  constructor
  · rintro ⟨hw, hcr⟩
    have hH : DifferentiableAt ℝ H z := by
      have hre := Complex.reCLM.differentiableAt.comp z hw
      have heq : (Complex.reCLM ∘ fun w ↦ (H w : ℂ) + Complex.I * (θ w : ℂ)) = H := by
        funext w; simp
      rwa [heq] at hre
    have hθ : DifferentiableAt ℝ θ z := by
      have him := Complex.imCLM.differentiableAt.comp z hw
      have heq : (Complex.imCLM ∘ fun w ↦ (H w : ℂ) + Complex.I * (θ w : ℂ)) = θ := by
        funext w; simp
      rwa [heq] at him
    refine ⟨hH, hθ, ?_⟩
    rw [fderiv_re_add_I_im hH hθ Complex.I, fderiv_re_add_I_im hH hθ 1, smul_eq_mul] at hcr
    have hre := congrArg Complex.re hcr
    have him := congrArg Complex.im hcr
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero, zero_sub,
      Complex.add_im, Complex.mul_im, zero_add] at hre him
    apply Complex.ext <;> simp [planarGrad_apply, rotGrad_apply, hre, him]
  · rintro ⟨hH, hθ, hgrad⟩
    have hw : DifferentiableAt ℝ (fun w ↦ (H w : ℂ) + Complex.I * (θ w : ℂ)) z :=
      (Complex.ofRealCLM.differentiableAt.comp z hH).add
        ((Complex.ofRealCLM.differentiableAt.comp z hθ).const_mul Complex.I)
    refine ⟨hw, ?_⟩
    rw [fderiv_re_add_I_im hH hθ Complex.I, fderiv_re_add_I_im hH hθ 1, smul_eq_mul]
    have hre := congrArg Complex.re hgrad
    have him := congrArg Complex.im hgrad
    simp only [planarGrad_apply, rotGrad_apply, Complex.add_re, Complex.sub_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, one_mul, sub_zero, add_zero, zero_sub,
      Complex.add_im, Complex.sub_im, Complex.mul_im, zero_add] at hre him
    apply Complex.ext <;> simp [hre, him]

/-- Whenever `∇H = ∇^T θ` at `z`, the planar gradients `∇H` and `∇θ` are orthogonal and have
equal Euclidean norms. -/
theorem cauchyRiemann_grad_orthogonal_and_norm_eq {H θ : ℂ → ℝ} {z : ℂ}
    (h : planarGrad H z = rotGrad θ z) :
    inner ℝ (planarGrad H z) (planarGrad θ z) = 0 ∧
      ‖planarGrad H z‖ = ‖planarGrad θ z‖ := by
  rw [h, rotGrad_eq_neg_I_mul_planarGrad]
  constructor
  · rw [Complex.inner]
    simp [mul_comm]
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- The real and imaginary parts of a complex-differentiable function on an open set `U ⊆ ℂ`
are both harmonic on `U`. -/
theorem harmonicOnNhd_re_im_of_differentiableOn {H θ : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hw : DifferentiableOn ℂ (fun z ↦ (H z : ℂ) + Complex.I * (θ z : ℂ)) U) :
    InnerProductSpace.HarmonicOnNhd H U ∧ InnerProductSpace.HarmonicOnNhd θ U := by
  have han : AnalyticOnNhd ℂ (fun z ↦ (H z : ℂ) + Complex.I * (θ z : ℂ)) U :=
    hw.analyticOnNhd hU
  have hre : (fun z ↦ ((H z : ℂ) + Complex.I * (θ z : ℂ)).re) = H := by
    funext z; simp
  have him : (fun z ↦ ((H z : ℂ) + Complex.I * (θ z : ℂ)).im) = θ := by
    funext z; simp
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simpa [hre] using (han z hz).harmonicAt_re
  · simpa [him] using (han z hz).harmonicAt_im

/-- Existence of a harmonic conjugate on any open ball: if `H` is harmonic on `Metric.ball z₀ R`,
then there exists a harmonic function `θ` on `Metric.ball z₀ R` such that `H + I * θ` is
complex-analytic and `∇H = ∇^T θ` everywhere on the ball. -/
theorem exists_harmonicConjugate_on_ball {H : ℂ → ℝ} {z₀ : ℂ} {R : ℝ}
    (hH : InnerProductSpace.HarmonicOnNhd H (Metric.ball z₀ R)) :
    ∃ θ : ℂ → ℝ,
      AnalyticOnNhd ℂ (fun z ↦ (H z : ℂ) + Complex.I * (θ z : ℂ)) (Metric.ball z₀ R) ∧
      InnerProductSpace.HarmonicOnNhd θ (Metric.ball z₀ R) ∧
      ∀ z ∈ Metric.ball z₀ R, planarGrad H z = rotGrad θ z := by
  obtain ⟨F, hF_an, hF_re⟩ := hH.exists_analyticOnNhd_ball_re_eq
  refine ⟨fun z ↦ (F z).im, ?_, ?_, ?_⟩
  · intro z hz
    refine (hF_an z hz).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hre : (F w).re = H w := hF_re hw
    rw [← hre, mul_comm Complex.I, Complex.re_add_im]
  · intro z hz
    exact (hF_an z hz).harmonicAt_im
  · intro z hz
    have hdiff : DifferentiableAt ℂ (fun w ↦ (H w : ℂ) + Complex.I * ((F w).im : ℂ)) z := by
      refine ((hF_an z hz).congr ?_).differentiableAt
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hre : (F w).re = H w := hF_re hw
      rw [← hre, mul_comm Complex.I, Complex.re_add_im]
    exact (differentiableAt_complex_iff_cauchyRiemann.mp hdiff).2.2

/-! ### Part 2: Exact Neumann potential on the unit disk -/

/-- The unit-disk method-of-images Neumann atom associated with a singularity at `a ∈ B(0, 1)`:
`log ‖z - a‖ + log ‖1 - conj a * z‖`. -/
def diskNeumannAtom (a z : ℂ) : ℝ :=
  Real.log ‖z - a‖ + Real.log ‖1 - conj a * z‖

/-- Definitional unfolding of `diskNeumannAtom`. -/
theorem diskNeumannAtom_def :
    diskNeumannAtom = fun a z ↦ Real.log ‖z - a‖ + Real.log ‖1 - conj a * z‖ := by
  rfl

/-- Evaluation of `diskNeumannAtom` at `(a, z)`. -/
@[simp, grind =]
theorem diskNeumannAtom_apply (a z : ℂ) :
    diskNeumannAtom a z = Real.log ‖z - a‖ + Real.log ‖1 - conj a * z‖ := by
  rfl

/-- The exact scalar Neumann potential on the unit disk with singularities at `p j` of weights
`k j / 4`: `H(z) = ∑ j, (k j / 4) * (log ‖z - p j‖ + log ‖1 - conj (p j) * z‖)`. -/
def diskNeumannPotential {N : ℕ} (p : Fin N → ℂ) (k : Fin N → ℝ) (z : ℂ) : ℝ :=
  ∑ j : Fin N, (k j / 4) * diskNeumannAtom (p j) z

/-- Definitional unfolding of `diskNeumannPotential`. -/
theorem diskNeumannPotential_def {N : ℕ} :
    (diskNeumannPotential (N := N)) =
      fun p k z ↦ ∑ j : Fin N, (k j / 4) * diskNeumannAtom (p j) z := by
  rfl

/-- Evaluation of `diskNeumannPotential` at `(p, k, z)`. -/
@[simp, grind =]
theorem diskNeumannPotential_apply {N : ℕ} (p : Fin N → ℂ) (k : Fin N → ℝ) (z : ℂ) :
    diskNeumannPotential p k z = ∑ j : Fin N, (k j / 4) * diskNeumannAtom (p j) z := by
  rfl

private lemma one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  intro h
  have h1 : conj a * z = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖conj a * z‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, Complex.norm_conj] at hnorm
  have hlt : ‖a‖ * ‖z‖ < 1 := by
    calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg a)
      _ = ‖a‖ := mul_one _
      _ < 1 := ha
  linarith

private lemma harmonicAt_finset_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ s, InnerProductSpace.HarmonicAt (f i) z) :
    InnerProductSpace.HarmonicAt (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfun : (fun w ↦ ∑ i ∈ insert a s, f i w) = f a + (fun w ↦ ∑ i ∈ s, f i w) := by
      funext w
      simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_finset_sum {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {x : α} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuousAt_const (y := (0 : ℝ))
  | @insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y := by
      funext y
      simp [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The logarithmic kernel `w ↦ log ‖w - a‖` is harmonic at every point `z ≠ a`. -/
theorem harmonicAt_log_norm_sub {a z : ℂ} (hz : z ≠ a) :
    InnerProductSpace.HarmonicAt (fun w ↦ Real.log ‖w - a‖) z := by
  have han : AnalyticAt ℂ (fun w : ℂ ↦ w - a) z := analyticAt_id.sub analyticAt_const
  exact han.harmonicAt_log_norm (sub_ne_zero.mpr hz)

/-- The image-charge kernel `w ↦ log ‖1 - conj a * w‖` is harmonic at every `z` with `‖z‖ ≤ 1`
whenever `‖a‖ < 1`. -/
theorem harmonicAt_log_norm_one_sub_conj_mul {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    InnerProductSpace.HarmonicAt (fun w ↦ Real.log ‖1 - conj a * w‖) z := by
  have han : AnalyticAt ℂ (fun w : ℂ ↦ 1 - conj a * w) z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact han.harmonicAt_log_norm (one_sub_conj_mul_ne_zero ha hz)

/-- The unit-disk Neumann potential `diskNeumannPotential p k` is harmonic on the punctured unit
disk `Metric.ball 0 1 \ Set.range p` whenever all singularities lie inside the open unit disk. -/
theorem harmonicOnNhd_diskNeumannPotential {N : ℕ} {p : Fin N → ℂ} {k : Fin N → ℝ}
    (hp : ∀ j, ‖p j‖ < 1) :
    InnerProductSpace.HarmonicOnNhd (diskNeumannPotential p k)
      (Metric.ball 0 1 \ Set.range p) := by
  intro z hz
  have hz_norm : ‖z‖ ≤ 1 := by
    have hlt : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz.1
    exact hlt.le
  have hne : ∀ j : Fin N, z ≠ p j := by
    intro j hj
    exact hz.2 ⟨j, hj.symm⟩
  have hsum : (diskNeumannPotential p k) =
      fun w ↦ ∑ j : Fin N, (k j / 4) * diskNeumannAtom (p j) w := by
    funext w; rfl
  rw [hsum]
  refine harmonicAt_finset_sum fun j _ ↦ ?_
  have hatom : InnerProductSpace.HarmonicAt (diskNeumannAtom (p j)) z := by
    have heq : diskNeumannAtom (p j) =
        (fun w ↦ Real.log ‖w - p j‖) + (fun w ↦ Real.log ‖1 - conj (p j) * w‖) := by
      funext w; rfl
    rw [heq]
    exact (harmonicAt_log_norm_sub (hne j)).add
      (harmonicAt_log_norm_one_sub_conj_mul (hp j) hz_norm)
  exact hatom.const_smul (c := k j / 4)

/-- Removing the singular term `(k i / 4) * log ‖z - p i‖` from `diskNeumannPotential p k` yields
a function harmonic at `p i`, certifying the exact logarithmic pole weight `k i / 4`. -/
theorem harmonicAt_diskNeumannPotential_sub_log {N : ℕ} {p : Fin N → ℂ} {k : Fin N → ℝ}
    (hp_inj : Function.Injective p) (hp : ∀ j, ‖p j‖ < 1) (i : Fin N) :
    InnerProductSpace.HarmonicAt
      (fun z ↦ diskNeumannPotential p k z - (k i / 4) * Real.log ‖z - p i‖) (p i) := by
  have heq :
      (fun z ↦ diskNeumannPotential p k z - (k i / 4) * Real.log ‖z - p i‖) =
      (fun z ↦ (k i / 4) * Real.log ‖1 - conj (p i) * z‖) +
        (fun z ↦ ∑ j ∈ Finset.univ.erase i, (k j / 4) * diskNeumannAtom (p j) z) := by
    funext z
    simp only [diskNeumannPotential_apply, Pi.add_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), diskNeumannAtom_apply]
    ring
  rw [heq]
  refine InnerProductSpace.HarmonicAt.add ?_ (harmonicAt_finset_sum fun j hj ↦ ?_)
  · exact (harmonicAt_log_norm_one_sub_conj_mul (hp i) (hp i).le).const_smul (c := k i / 4)
  · have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hpne : p i ≠ p j := fun h ↦ hji (hp_inj h.symm)
    have hatom : InnerProductSpace.HarmonicAt (diskNeumannAtom (p j)) (p i) := by
      have hde : diskNeumannAtom (p j) =
          (fun w ↦ Real.log ‖w - p j‖) + (fun w ↦ Real.log ‖1 - conj (p j) * w‖) := by
        funext w; rfl
      rw [hde]
      exact (harmonicAt_log_norm_sub hpne).add
        (harmonicAt_log_norm_one_sub_conj_mul (hp j) (hp i).le)
    exact hatom.const_smul (c := k j / 4)

private lemma norm_smul_circle_sub_sq (a : ℂ) (w : Circle) (r : ℝ) :
    ‖r • (w : ℂ) - a‖ ^ 2 = r ^ 2 - 2 * r * ((w : ℂ) * conj a).re + ‖a‖ ^ 2 := by
  have hw : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z ↦ by
    rw [Complex.normSq_eq_norm_sq]
  rw [hsq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hw, mul_one, sq_abs]
  have hre : ((r : ℂ) * (w : ℂ) * conj a).re = r * ((w : ℂ) * conj a).re := by
    rw [mul_assoc, Complex.re_ofReal_mul]
  rw [hre]
  ring

private lemma norm_one_sub_conj_mul_smul_circle_sq (a : ℂ) (w : Circle) (r : ℝ) :
    ‖1 - conj a * (r • (w : ℂ))‖ ^ 2 = 1 - 2 * r * ((w : ℂ) * conj a).re + r ^ 2 * ‖a‖ ^ 2 := by
  have hw : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z ↦ by
    rw [Complex.normSq_eq_norm_sq]
  rw [hsq, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq,
    Complex.real_smul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, hw, mul_one, mul_pow, sq_abs]
  have hre : ((1 : ℂ) * conj (conj a * ((r : ℂ) * (w : ℂ)))).re =
      r * ((w : ℂ) * conj a).re := by
    rw [one_mul, map_mul, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.conj_ofReal, ← mul_assoc, mul_comm a (r : ℂ), mul_assoc, Complex.re_ofReal_mul]
    have hconj : (a * conj (w : ℂ)).re = ((w : ℂ) * conj a).re := by
      have : conj ((w : ℂ) * conj a) = a * conj (w : ℂ) := by
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [← this, Complex.conj_re]
    rw [hconj]
  rw [hre]
  ring

/-- Every unit-disk Neumann atom `diskNeumannAtom a` has unit outward radial derivative along
every ray `r ↦ r • w` at `r = 1` whenever `‖a‖ < 1`. -/
theorem hasDerivAt_diskNeumannAtom_radial {a : ℂ} (ha : ‖a‖ < 1) (w : Circle) :
    HasDerivAt (fun r : ℝ ↦ diskNeumannAtom a (r • (w : ℂ))) 1 1 := by
  set t : ℝ := ((w : ℂ) * conj a).re
  set c : ℝ := ‖a‖ ^ 2
  have hfun : (fun r : ℝ ↦ diskNeumannAtom a (r • (w : ℂ))) =
      fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log (r ^ 2 - 2 * r * t + c) +
        (1 / 2 : ℝ) * Real.log (1 - 2 * r * t + r ^ 2 * c) := by
    funext r
    simp only [diskNeumannAtom_apply]
    have hlog : ∀ x : ℝ, Real.log x = (1 / 2 : ℝ) * Real.log (x ^ 2) := fun x ↦ by
      rw [Real.log_pow]; push_cast; ring
    rw [hlog ‖r • (w : ℂ) - a‖, hlog ‖1 - conj a * (r • (w : ℂ))‖,
      norm_smul_circle_sub_sq, norm_one_sub_conj_mul_smul_circle_sq]
  rw [hfun]
  have hdenom_pos : 0 < 1 - 2 * t + c := by
    have h1 := norm_smul_circle_sub_sq a w 1
    simp only [one_smul, one_pow, mul_one] at h1
    have hne : (w : ℂ) - a ≠ 0 := by
      intro h
      have heq : (w : ℂ) = a := sub_eq_zero.mp h
      have hw : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
      rw [heq] at hw
      linarith
    have hpos : 0 < ‖(w : ℂ) - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    linarith
  have hdenom_ne : 1 - 2 * t + c ≠ 0 := ne_of_gt hdenom_pos
  have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 - 2 * r * t + c) (2 - 2 * t) 1 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * 1) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ))
    have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r * t) (2 * 1 * t) 1 := by
      have : (fun r : ℝ ↦ 2 * r * t) = fun r : ℝ ↦ (2 * t) * r := by funext r; ring
      rw [this]
      simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_id (1 : ℝ)).const_mul (2 * t)
    convert (h1.sub h2).add (hasDerivAt_const (1 : ℝ) c) using 1
    ring
  have hd2 : HasDerivAt (fun r : ℝ ↦ 1 - 2 * r * t + r ^ 2 * c) (-2 * t + 2 * c) 1 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * r * t) (2 * t) 1 := by
      have : (fun r : ℝ ↦ 2 * r * t) = fun r : ℝ ↦ (2 * t) * r := by funext r; ring
      rw [this]
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (2 * t)
    have h2 : HasDerivAt (fun r : ℝ ↦ r ^ 2 * c) (2 * c) 1 := by
      simpa using ((hasDerivAt_pow 2 (1 : ℝ)).mul_const c)
    convert ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub h1).add h2 using 1
    ring
  have hlog1 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log (r ^ 2 - 2 * r * t + c))
      ((1 / 2 : ℝ) * ((2 - 2 * t) / (1 - 2 * t + c))) 1 := by
    have hval : (1 : ℝ) ^ 2 - 2 * 1 * t + c = 1 - 2 * t + c := by ring
    exact (hd1.log (by rw [hval]; exact hdenom_ne)).const_mul (1 / 2 : ℝ)
      |>.congr_deriv (by rw [hval])
  have hlog2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - 2 * r * t + r ^ 2 * c))
      ((1 / 2 : ℝ) * ((-2 * t + 2 * c) / (1 - 2 * t + c))) 1 := by
    have hval : 1 - 2 * (1 : ℝ) * t + 1 ^ 2 * c = 1 - 2 * t + c := by ring
    exact (hd2.log (by rw [hval]; exact hdenom_ne)).const_mul (1 / 2 : ℝ)
      |>.congr_deriv (by rw [hval])
  refine (hlog1.add hlog2).congr_deriv ?_
  field_simp [hdenom_ne]
  ring

/-- The outward radial derivative of `diskNeumannPotential p k` at every boundary point `w ∈ S¹`
equals `∑ j, k j / 4`. -/
theorem hasDerivAt_diskNeumannPotential_radial {N : ℕ} {p : Fin N → ℂ} {k : Fin N → ℝ}
    (hp : ∀ j, ‖p j‖ < 1) (w : Circle) :
    HasDerivAt (fun r : ℝ ↦ diskNeumannPotential p k (r • (w : ℂ))) (∑ j, k j / 4) 1 := by
  have hfun : (fun r : ℝ ↦ diskNeumannPotential p k (r • (w : ℂ))) =
      fun r : ℝ ↦ ∑ j : Fin N, (k j / 4) * diskNeumannAtom (p j) (r • (w : ℂ)) := by
    funext r; rfl
  rw [hfun]
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N)))
    (A := fun j r ↦ (k j / 4) * diskNeumannAtom (p j) (r • (w : ℂ)))
    (A' := fun j ↦ k j / 4) (x := (1 : ℝ)) fun j _ ↦ by
      simpa using (hasDerivAt_diskNeumannAtom_radial (hp j) w).const_mul (k j / 4)
  exact hsum

/-- Poincaré–Hopf boundary compatibility on the unit disk: the outward normal derivative of
`diskNeumannPotential p k` equals the unit boundary curvature `1` at every point of `∂B(0, 1)`
if and only if `∑ j, k j = 4`. -/
theorem diskNeumannPotential_neumann_eq_one_iff {N : ℕ} {p : Fin N → ℂ} {k : Fin N → ℝ}
    (hp : ∀ j, ‖p j‖ < 1) :
    (∀ w : Circle,
        deriv (fun r : ℝ ↦ diskNeumannPotential p k (r • (w : ℂ))) 1 = 1) ↔
      ∑ j, k j = 4 := by
  have hderiv : ∀ w : Circle,
      deriv (fun r : ℝ ↦ diskNeumannPotential p k (r • (w : ℂ))) 1 = (∑ j, k j) / 4 := by
    intro w
    rw [(hasDerivAt_diskNeumannPotential_radial hp w).deriv, Finset.sum_div]
  simp only [hderiv]
  constructor
  · intro h
    have h1 := h 1
    linarith
  · intro h _
    linarith

/-- On any open ball contained in the punctured unit disk `Metric.ball 0 1 \ Set.range p`, the
exact Neumann potential `diskNeumannPotential p k` admits a local harmonic conjugate phase `θ`
satisfying `∇H = ∇^T θ`. -/
theorem exists_local_phase_of_diskNeumannPotential {N : ℕ} {p : Fin N → ℂ} {k : Fin N → ℝ}
    {z₀ : ℂ} {R : ℝ} (hp : ∀ j, ‖p j‖ < 1)
    (hball : Metric.ball z₀ R ⊆ Metric.ball 0 1 \ Set.range p) :
    ∃ θ : ℂ → ℝ,
      AnalyticOnNhd ℂ (fun z ↦ (diskNeumannPotential p k z : ℂ) + Complex.I * (θ z : ℂ))
        (Metric.ball z₀ R) ∧
      InnerProductSpace.HarmonicOnNhd θ (Metric.ball z₀ R) ∧
      ∀ z ∈ Metric.ball z₀ R, planarGrad (diskNeumannPotential p k) z = rotGrad θ z :=
  exists_harmonicConjugate_on_ball ((harmonicOnNhd_diskNeumannPotential hp).mono hball)

/-! ### Part 3: Renormalized Ginzburg–Landau energy on the unit disk -/

/-- The renormalized Ginzburg–Landau energy on the unit disk for singularities at `p j` with
real degrees `d j`:
`W(p, d) = -π ∑_{i ≠ j} d_i d_j log ‖p_i - p_j‖ - π ∑_{i, j} d_i d_j log ‖1 - conj (p_j) * p_i‖`.
-/
def diskRenormalizedEnergy {N : ℕ} (p : Fin N → ℂ) (d : Fin N → ℝ) : ℝ :=
  -Real.pi * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
    d i * d j * Real.log ‖p i - p j‖) -
  Real.pi * (∑ i : Fin N, ∑ j : Fin N,
    d i * d j * Real.log ‖1 - conj (p j) * p i‖)

/-- Definitional unfolding of `diskRenormalizedEnergy`. -/
theorem diskRenormalizedEnergy_def {N : ℕ} :
    (diskRenormalizedEnergy (N := N)) = fun p d ↦
      -Real.pi * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        d i * d j * Real.log ‖p i - p j‖) -
      Real.pi * (∑ i : Fin N, ∑ j : Fin N,
        d i * d j * Real.log ‖1 - conj (p j) * p i‖) := by
  rfl

/-- Evaluation of `diskRenormalizedEnergy` at `(p, d)`. -/
@[simp, grind =]
theorem diskRenormalizedEnergy_apply {N : ℕ} (p : Fin N → ℂ) (d : Fin N → ℝ) :
    diskRenormalizedEnergy p d =
      -Real.pi * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        d i * d j * Real.log ‖p i - p j‖) -
      Real.pi * (∑ i : Fin N, ∑ j : Fin N,
        d i * d j * Real.log ‖1 - conj (p j) * p i‖) := by
  rfl

private lemma continuous_update_eval {N : ℕ} (p : Fin N → ℂ) (j₀ k : Fin N) :
    Continuous (fun z : ℂ ↦ Function.update p j₀ z k) := by
  by_cases h : k = j₀
  · subst h
    simp only [Function.update_self]
    exact continuous_id
  · simp only [Function.update_of_ne h]
    exact continuous_const

private lemma continuous_update_ray_eval {N : ℕ} (p : Fin N → ℂ) (i₀ k : Fin N) (w : Circle) :
    Continuous (fun r : ℝ ↦ Function.update p i₀ (r • (w : ℂ)) k) :=
  (continuous_update_eval p i₀ k).comp (continuous_id.smul continuous_const)

private lemma sum_offDiag_eq_filter {N : ℕ} (f : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j) =
      ∑ x ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun x ↦ x.1 ≠ x.2), f x.1 x.2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp [Finset.mem_erase, ne_comm]

private lemma diskRenormalizedEnergy_coalesce_decomp {N : ℕ} {p : Fin N → ℂ} {d : Fin N → ℝ}
    {i₀ j₀ : Fin N} (hij : i₀ ≠ j₀) (hp : ∀ k, ‖p k‖ < 1) (hp_inj : Function.Injective p) :
    ∃ g : ℂ → ℝ, ContinuousAt g (p i₀) ∧
      ∀ z : ℂ, diskRenormalizedEnergy (Function.update p j₀ z) d =
        (-2 * Real.pi * (d i₀ * d j₀)) * Real.log ‖z - p i₀‖ + g z := by
  set S : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin N × Fin N)).filter (fun x ↦ x.1 ≠ x.2)
  set R : Finset (Fin N × Fin N) := (S.erase (i₀, j₀)).erase (j₀, i₀)
  let pairTerm : Fin N × Fin N → ℂ → ℝ :=
    fun x z ↦ d x.1 * d x.2 * Real.log ‖Function.update p j₀ z x.1 - Function.update p j₀ z x.2‖
  let imgTerm : Fin N × Fin N → ℂ → ℝ :=
    fun x z ↦ d x.1 * d x.2 *
      Real.log ‖1 - conj (Function.update p j₀ z x.2) * Function.update p j₀ z x.1‖
  refine ⟨fun z ↦ -Real.pi * (∑ x ∈ R, pairTerm x z) -
      Real.pi * (∑ x : Fin N × Fin N, imgTerm x z), ?_, ?_⟩
  · have hpair_cont : ContinuousAt (fun z ↦ ∑ x ∈ R, pairTerm x z) (p i₀) := by
      refine continuousAt_finset_sum R fun x hx ↦ ?_
      have hx1 : x ≠ (j₀, i₀) := Finset.ne_of_mem_erase hx
      have hxS' : x ∈ S.erase (i₀, j₀) := Finset.mem_of_mem_erase hx
      have hx2 : x ≠ (i₀, j₀) := Finset.ne_of_mem_erase hxS'
      have hx_ne : x.1 ≠ x.2 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hxS')).2
      have hdiff_ne :
          Function.update p j₀ (p i₀) x.1 - Function.update p j₀ (p i₀) x.2 ≠ 0 := by
        apply sub_ne_zero.mpr
        by_cases h1 : x.1 = j₀
        · by_cases h2 : x.2 = j₀
          · exact False.elim (hx_ne (h1.trans h2.symm))
          · rw [h1, Function.update_self, Function.update_of_ne h2]
            have h2i : x.2 ≠ i₀ := fun h ↦ hx1 (Prod.ext h1 h)
            exact fun h ↦ h2i (hp_inj h.symm)
        · by_cases h2 : x.2 = j₀
          · rw [Function.update_of_ne h1, h2, Function.update_self]
            have h1i : x.1 ≠ i₀ := fun h ↦ hx2 (Prod.ext h h2)
            exact fun h ↦ h1i (hp_inj h)
          · rw [Function.update_of_ne h1, Function.update_of_ne h2]
            exact fun h ↦ hx_ne (hp_inj h)
      have hcont_sub : Continuous (fun z : ℂ ↦
          ‖Function.update p j₀ z x.1 - Function.update p j₀ z x.2‖) :=
        ((continuous_update_eval p j₀ x.1).sub (continuous_update_eval p j₀ x.2)).norm
      exact continuousAt_const.mul
        (hcont_sub.continuousAt.log (norm_ne_zero_iff.mpr hdiff_ne))
    have himg_cont : ContinuousAt (fun z ↦ ∑ x : Fin N × Fin N, imgTerm x z) (p i₀) := by
      refine continuousAt_finset_sum Finset.univ fun x _ ↦ ?_
      have hnorm_upd : ∀ k : Fin N, ‖Function.update p j₀ (p i₀) k‖ < 1 := fun k ↦ by
        by_cases hk : k = j₀
        · subst hk; simpa [Function.update_self] using hp i₀
        · simpa [Function.update_of_ne hk] using hp k
      have hne : 1 - conj (Function.update p j₀ (p i₀) x.2) *
          Function.update p j₀ (p i₀) x.1 ≠ 0 :=
        one_sub_conj_mul_ne_zero (hnorm_upd x.2) (hnorm_upd x.1).le
      have hcont_img : Continuous (fun z : ℂ ↦
          ‖1 - conj (Function.update p j₀ z x.2) * Function.update p j₀ z x.1‖) :=
        (continuous_const.sub
          ((Complex.continuous_conj.comp (continuous_update_eval p j₀ x.2)).mul
            (continuous_update_eval p j₀ x.1))).norm
      exact continuousAt_const.mul (hcont_img.continuousAt.log (norm_ne_zero_iff.mpr hne))
    exact (continuousAt_const.mul hpair_cont).sub (continuousAt_const.mul himg_cont)
  · intro z
    simp only [diskRenormalizedEnergy_apply]
    have hmem1 : (i₀, j₀) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hmem2 : (j₀, i₀) ∈ S.erase (i₀, j₀) := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩⟩
      intro h
      exact hij (congrArg Prod.fst h).symm
    have hpair_split :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
          d i * d j * Real.log ‖Function.update p j₀ z i - Function.update p j₀ z j‖) =
        2 * (d i₀ * d j₀) * Real.log ‖z - p i₀‖ + ∑ x ∈ R, pairTerm x z := by
      rw [sum_offDiag_eq_filter]
      change ∑ x ∈ S, pairTerm x z = _
      rw [← Finset.add_sum_erase S (fun x ↦ pairTerm x z) hmem1,
        ← Finset.add_sum_erase (S.erase (i₀, j₀)) (fun x ↦ pairTerm x z) hmem2]
      have ht1 : pairTerm (i₀, j₀) z = d i₀ * d j₀ * Real.log ‖z - p i₀‖ := by
        simp only [pairTerm, Function.update_self, Function.update_of_ne hij, norm_sub_rev]
      have ht2 : pairTerm (j₀, i₀) z = d i₀ * d j₀ * Real.log ‖z - p i₀‖ := by
        simp only [pairTerm, Function.update_self, Function.update_of_ne hij]
        ring
      rw [ht1, ht2]
      ring
    have himg_eq :
        (∑ i : Fin N, ∑ j : Fin N,
          d i * d j * Real.log ‖1 - conj (Function.update p j₀ z j) *
            Function.update p j₀ z i‖) =
        ∑ x : Fin N × Fin N, imgTerm x z := by
      rw [Fintype.sum_prod_type]
    rw [hpair_split, himg_eq]
    ring

private lemma tendsto_log_norm_sub_atBot (a : ℂ) :
    Filter.Tendsto (fun z : ℂ ↦ Real.log ‖z - a‖) (nhdsWithin a {a}ᶜ) Filter.atBot := by
  refine Real.tendsto_log_nhdsNE_zero.comp ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun z : ℂ ↦ ‖z - a‖) a :=
      (continuous_id.sub continuous_const).norm.continuousAt
    have h0 : ‖a - a‖ = 0 := by simp
    rw [← h0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)

/-- Same-sign vortex repulsion: when two singularities of the same degree sign coalesce inside
the unit disk, the renormalized Ginzburg–Landau energy diverges to `+∞`. -/
theorem tendsto_diskRenormalizedEnergy_coalesce_same_sign {N : ℕ} {p : Fin N → ℂ} {d : Fin N → ℝ}
    {i₀ j₀ : Fin N} (hij : i₀ ≠ j₀) (hd : 0 < d i₀ * d j₀)
    (hp : ∀ k, ‖p k‖ < 1) (hp_inj : Function.Injective p) :
    Filter.Tendsto (fun z : ℂ ↦ diskRenormalizedEnergy (Function.update p j₀ z) d)
      (nhdsWithin (p i₀) {p i₀}ᶜ) Filter.atTop := by
  obtain ⟨g, hg_cont, hdecomp⟩ := diskRenormalizedEnergy_coalesce_decomp hij hp hp_inj
  have hfun : (fun z : ℂ ↦ diskRenormalizedEnergy (Function.update p j₀ z) d) =
      fun z : ℂ ↦ (-2 * Real.pi * (d i₀ * d j₀)) * Real.log ‖z - p i₀‖ + g z :=
    funext hdecomp
  rw [hfun]
  have hc_neg : -2 * Real.pi * (d i₀ * d j₀) < 0 := by
    have hpos : 0 < 2 * Real.pi * (d i₀ * d j₀) := by positivity
    linarith
  have hsing : Filter.Tendsto
      (fun z : ℂ ↦ (-2 * Real.pi * (d i₀ * d j₀)) * Real.log ‖z - p i₀‖)
      (nhdsWithin (p i₀) {p i₀}ᶜ) Filter.atTop :=
    (tendsto_log_norm_sub_atBot (p i₀)).const_mul_atBot_of_neg hc_neg
  exact hsing.atTop_add (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)

/-- Opposite-sign vortex attraction: when two singularities of opposite degree signs coalesce
inside the unit disk, the renormalized Ginzburg–Landau energy diverges to `-∞`. -/
theorem tendsto_diskRenormalizedEnergy_coalesce_opp_sign {N : ℕ} {p : Fin N → ℂ} {d : Fin N → ℝ}
    {i₀ j₀ : Fin N} (hij : i₀ ≠ j₀) (hd : d i₀ * d j₀ < 0)
    (hp : ∀ k, ‖p k‖ < 1) (hp_inj : Function.Injective p) :
    Filter.Tendsto (fun z : ℂ ↦ diskRenormalizedEnergy (Function.update p j₀ z) d)
      (nhdsWithin (p i₀) {p i₀}ᶜ) Filter.atBot := by
  obtain ⟨g, hg_cont, hdecomp⟩ := diskRenormalizedEnergy_coalesce_decomp hij hp hp_inj
  have hfun : (fun z : ℂ ↦ diskRenormalizedEnergy (Function.update p j₀ z) d) =
      fun z : ℂ ↦ (-2 * Real.pi * (d i₀ * d j₀)) * Real.log ‖z - p i₀‖ + g z :=
    funext hdecomp
  rw [hfun]
  have hc_pos : 0 < -2 * Real.pi * (d i₀ * d j₀) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hsing : Filter.Tendsto
      (fun z : ℂ ↦ (-2 * Real.pi * (d i₀ * d j₀)) * Real.log ‖z - p i₀‖)
      (nhdsWithin (p i₀) {p i₀}ᶜ) Filter.atBot :=
    (tendsto_log_norm_sub_atBot (p i₀)).const_mul_atBot hc_pos
  exact hsing.atBot_add (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)

private lemma norm_one_sub_conj_smul_circle_self (w : Circle) (r : ℝ) :
    ‖1 - conj (r • (w : ℂ)) * (r • (w : ℂ))‖ = |1 - r ^ 2| := by
  have hw : conj (w : ℂ) * (w : ℂ) = 1 := by
    rw [Complex.conj_mul', Circle.norm_coe]
    simp
  have h1 : 1 - conj (r • (w : ℂ)) * (r • (w : ℂ)) = ((1 - r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
    calc 1 - (r : ℂ) * conj (w : ℂ) * ((r : ℂ) * (w : ℂ))
        = 1 - (r : ℂ) ^ 2 * (conj (w : ℂ) * (w : ℂ)) := by ring
      _ = 1 - (r : ℂ) ^ 2 * 1 := by rw [hw]
      _ = ((1 - r ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_real, Real.norm_eq_abs]

/-- Boundary repulsion: when a singularity of nonzero degree approaches the unit circle along a
radial ray `r ↦ r • w` as `r → 1⁻`, the renormalized Ginzburg–Landau energy diverges to `+∞`. -/
theorem tendsto_diskRenormalizedEnergy_boundary {N : ℕ} {p : Fin N → ℂ} {d : Fin N → ℝ}
    {i₀ : Fin N} (hd : d i₀ ≠ 0) (w : Circle)
    (hp_ball : ∀ k, k ≠ i₀ → ‖p k‖ < 1)
    (hp_inj : ∀ k l, k ≠ l → k ≠ i₀ → l ≠ i₀ → p k ≠ p l) :
    Filter.Tendsto (fun r : ℝ ↦ diskRenormalizedEnergy (Function.update p i₀ (r • (w : ℂ))) d)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  let q : ℝ → Fin N → ℂ := fun r ↦ Function.update p i₀ (r • (w : ℂ))
  let imgTerm : Fin N × Fin N → ℝ → ℝ :=
    fun x r ↦ d x.1 * d x.2 * Real.log ‖1 - conj (q r x.2) * q r x.1‖
  let g : ℝ → ℝ := fun r ↦
    -Real.pi * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      d i * d j * Real.log ‖q r i - q r j‖) -
    Real.pi * (∑ x ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i₀, i₀), imgTerm x r)
  have hdecomp : ∀ r : ℝ,
      diskRenormalizedEnergy (q r) d =
        (-Real.pi * (d i₀ * d i₀)) * Real.log |1 - r ^ 2| + g r := by
    intro r
    simp only [diskRenormalizedEnergy_apply, g]
    have himg : (∑ i : Fin N, ∑ j : Fin N,
        d i * d j * Real.log ‖1 - conj (q r j) * q r i‖) =
        d i₀ * d i₀ * Real.log |1 - r ^ 2| +
        ∑ x ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i₀, i₀), imgTerm x r := by
      have hprod : (∑ i : Fin N, ∑ j : Fin N,
          d i * d j * Real.log ‖1 - conj (q r j) * q r i‖) =
          ∑ x : Fin N × Fin N, imgTerm x r :=
        (Fintype.sum_prod_type fun x : Fin N × Fin N ↦ imgTerm x r).symm
      rw [hprod, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀, i₀))]
      congr 1
      simp only [imgTerm, q, Function.update_self, norm_one_sub_conj_smul_circle_self]
    rw [himg]
    ring
  have hq1_norm : ∀ k : Fin N, ‖q 1 k‖ ≤ 1 := fun k ↦ by
    by_cases hk : k = i₀
    · subst hk; simp [q, Function.update_self, Circle.norm_coe]
    · simp only [q, Function.update_of_ne hk]; exact (hp_ball k hk).le
  have hpair_cont : ContinuousAt (fun r : ℝ ↦
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, d i * d j * Real.log ‖q r i - q r j‖) 1 := by
    refine continuousAt_finset_sum Finset.univ fun i _ ↦
      continuousAt_finset_sum (Finset.univ.erase i) fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hne : q 1 i - q 1 j ≠ 0 := by
      apply sub_ne_zero.mpr
      by_cases hi : i = i₀
      · subst hi
        simp only [q, Function.update_self, Function.update_of_ne hji, one_smul]
        intro h
        have hw : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
        rw [h] at hw
        linarith [hp_ball j hji]
      · by_cases hj0 : j = i₀
        · subst hj0
          simp only [q, Function.update_self, Function.update_of_ne hi, one_smul]
          intro h
          have hw : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
          rw [← h] at hw
          linarith [hp_ball i hi]
        · simp only [q, Function.update_of_ne hi, Function.update_of_ne hj0]
          exact hp_inj i j hji.symm hi hj0
    have hcont : Continuous (fun r : ℝ ↦ ‖q r i - q r j‖) :=
      ((continuous_update_ray_eval p i₀ i w).sub (continuous_update_ray_eval p i₀ j w)).norm
    exact continuousAt_const.mul (hcont.continuousAt.log (norm_ne_zero_iff.mpr hne))
  have himg_cont : ContinuousAt (fun r : ℝ ↦
      ∑ x ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (i₀, i₀), imgTerm x r) 1 := by
    refine continuousAt_finset_sum _ fun x hx ↦ ?_
    have hx_ne : x ≠ (i₀, i₀) := Finset.ne_of_mem_erase hx
    have hne : 1 - conj (q 1 x.2) * q 1 x.1 ≠ 0 := by
      by_cases h2 : x.2 = i₀
      · have h1 : x.1 ≠ i₀ := fun h ↦ hx_ne (Prod.ext h h2)
        have hlt : ‖q 1 x.1‖ < 1 := by
          simpa [q, Function.update_of_ne h1] using hp_ball x.1 h1
        have hmul_lt : ‖conj (q 1 x.2) * q 1 x.1‖ < 1 := by
          rw [norm_mul, Complex.norm_conj]
          calc ‖q 1 x.2‖ * ‖q 1 x.1‖ ≤ 1 * ‖q 1 x.1‖ :=
                mul_le_mul_of_nonneg_right (hq1_norm x.2) (norm_nonneg _)
            _ = ‖q 1 x.1‖ := one_mul _
            _ < 1 := hlt
        intro h0
        have h1eq : ‖conj (q 1 x.2) * q 1 x.1‖ = 1 := by
          rw [(sub_eq_zero.mp h0).symm, norm_one]
        linarith
      · have hlt : ‖q 1 x.2‖ < 1 := by
          simpa [q, Function.update_of_ne h2] using hp_ball x.2 h2
        exact one_sub_conj_mul_ne_zero hlt (hq1_norm x.1)
    have hcont : Continuous (fun r : ℝ ↦ ‖1 - conj (q r x.2) * q r x.1‖) :=
      (continuous_const.sub
        ((Complex.continuous_conj.comp (continuous_update_ray_eval p i₀ x.2 w)).mul
          (continuous_update_ray_eval p i₀ x.1 w))).norm
    exact continuousAt_const.mul (hcont.continuousAt.log (norm_ne_zero_iff.mpr hne))
  have hg_cont : ContinuousAt g 1 :=
    (continuousAt_const.mul hpair_cont).sub (continuousAt_const.mul himg_cont)
  have hlog_bot : Filter.Tendsto (fun r : ℝ ↦ Real.log |1 - r ^ 2|)
      (nhdsWithin 1 (Set.Iio 1)) Filter.atBot := by
    refine Real.tendsto_log_nhdsNE_zero.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun r : ℝ ↦ |1 - r ^ 2|) 1 :=
        (continuous_const.sub (continuous_pow 2)).abs.continuousAt
      have h0 : |1 - (1 : ℝ) ^ 2| = 0 := by norm_num
      rw [← h0]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    · have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds zero_lt_one
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with r hr0 hr1
      simp only [Set.mem_Ioi, Set.mem_Iio, Set.mem_compl_iff, Set.mem_singleton_iff]
        at hr0 hr1 ⊢
      have hpos : 0 < 1 - r ^ 2 := by nlinarith
      exact abs_ne_zero.mpr (ne_of_gt hpos)
  have hc_neg : -Real.pi * (d i₀ * d i₀) < 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hd2 : 0 < d i₀ * d i₀ := mul_self_pos.mpr hd
    nlinarith
  have hfun : (fun r : ℝ ↦ diskRenormalizedEnergy (q r) d) =
      fun r : ℝ ↦ (-Real.pi * (d i₀ * d i₀)) * Real.log |1 - r ^ 2| + g r :=
    funext hdecomp
  rw [hfun]
  exact (hlog_bot.const_mul_atBot_of_neg hc_neg).atTop_add
    (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)

/-! ### Part 4: Four-vortex symmetric disk benchmark -/

/-- The symmetric configuration of four singularities on the circle of radius `r` in `ℂ`:
`![r, I * r, -r, -I * r]`. -/
def fourSymmetricVortices (r : ℝ) : Fin 4 → ℂ :=
  ![(r : ℂ), Complex.I * (r : ℂ), -(r : ℂ), -Complex.I * (r : ℂ)]

/-- Definitional unfolding of `fourSymmetricVortices`. -/
theorem fourSymmetricVortices_def :
    fourSymmetricVortices = fun r : ℝ ↦
      ![(r : ℂ), Complex.I * (r : ℂ), -(r : ℂ), -Complex.I * (r : ℂ)] := by
  rfl

/-- Evaluation of `fourSymmetricVortices` at `(r, j)`. -/
@[simp, grind =]
theorem fourSymmetricVortices_apply (r : ℝ) (j : Fin 4) :
    fourSymmetricVortices r j =
      ![(r : ℂ), Complex.I * (r : ℂ), -(r : ℂ), -Complex.I * (r : ℂ)] j := by
  rfl

/-- Every point of `fourSymmetricVortices r` has norm `|r|` and lies in the open unit disk
whenever `r ∈ Set.Ioo 0 1`. -/
theorem fourSymmetricVortices_mem_ball {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (j : Fin 4) :
    fourSymmetricVortices r j ∈ Metric.ball (0 : ℂ) 1 := by
  simp only [Metric.mem_ball, dist_zero_right]
  have habs : |r| < 1 := by rw [abs_of_pos hr.1]; exact hr.2
  fin_cases j <;> simp [fourSymmetricVortices_apply, habs]

/-- The four symmetric vortices `fourSymmetricVortices r` are pairwise distinct for `0 < r`. -/
theorem fourSymmetricVortices_injective {r : ℝ} (hr : 0 < r) :
    Function.Injective (fourSymmetricVortices r) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    exfalso
    dsimp only [fourSymmetricVortices, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hij
    have hre := congrArg Complex.re hij
    have him := congrArg Complex.im hij
    simp [Complex.mul_re, Complex.mul_im] at hre him
    linarith

/-- With equal unit weights `k = fun _ ↦ 1`, the Neumann potential of `fourSymmetricVortices r`
satisfies the exact unit normal boundary condition `∂_n H = 1` on `∂B(0, 1)` for every
`r ∈ (0, 1)`. -/
theorem fourSymmetricVortices_neumann_eq_one {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) (w : Circle) :
    deriv (fun t : ℝ ↦
      diskNeumannPotential (fourSymmetricVortices r) (fun _ ↦ 1) (t • (w : ℂ))) 1 = 1 := by
  have hp : ∀ j : Fin 4, ‖fourSymmetricVortices r j‖ < 1 := fun j ↦ by
    simpa [Metric.mem_ball] using fourSymmetricVortices_mem_ball hr j
  have hsum : (∑ _j : Fin 4, (1 : ℝ)) = 4 := by norm_num
  exact (diskNeumannPotential_neumann_eq_one_iff hp).mpr hsum w

private lemma log_norm_mul_three {z₁ z₂ z₃ : ℂ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) (h₃ : z₃ ≠ 0) :
    Real.log ‖z₁‖ + Real.log ‖z₂‖ + Real.log ‖z₃‖ = Real.log ‖z₁ * z₂ * z₃‖ := by
  rw [norm_mul, norm_mul,
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂))
      (norm_ne_zero_iff.mpr h₃),
    Real.log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂)]

private lemma log_norm_mul_four {z₁ z₂ z₃ z₄ : ℂ}
    (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) (h₃ : z₃ ≠ 0) (h₄ : z₄ ≠ 0) :
    Real.log ‖z₁‖ + Real.log ‖z₂‖ + Real.log ‖z₃‖ + Real.log ‖z₄‖ =
      Real.log ‖z₁ * z₂ * z₃ * z₄‖ := by
  rw [log_norm_mul_three h₁ h₂ h₃,
    ← Real.log_mul (norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero h₁ h₂) h₃))
      (norm_ne_zero_iff.mpr h₄),
    ← norm_mul]

private lemma sum_erase_log_norm_three {f : Fin 4 → ℂ} {i j₁ j₂ j₃ : Fin 4}
    (hs : Finset.univ.erase i = {j₁, j₂, j₃})
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (h₁ : f i - f j₁ ≠ 0) (h₂ : f i - f j₂ ≠ 0) (h₃ : f i - f j₃ ≠ 0) :
    (∑ j ∈ Finset.univ.erase i, Real.log ‖f i - f j‖) =
      Real.log ‖(f i - f j₁) * (f i - f j₂) * (f i - f j₃)‖ := by
  rw [hs, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, ← add_assoc]
  exact log_norm_mul_three h₁ h₂ h₃

/-- Closed-form renormalized Ginzburg–Landau energy of four symmetric unit-degree vortices at
radius `r ∈ (0, 1)` in the unit disk: `W = -4 π log (4 r^3 (1 - r^8))`. -/
theorem diskRenormalizedEnergy_fourSymmetricVortices {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    diskRenormalizedEnergy (fourSymmetricVortices r) (fun _ ↦ 1) =
      -4 * Real.pi * Real.log (4 * r ^ 3 * (1 - r ^ 8)) := by
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have hp : ∀ j : Fin 4, ‖fourSymmetricVortices r j‖ < 1 := fun j ↦ by
    simpa [Metric.mem_ball] using fourSymmetricVortices_mem_ball hr j
  have hinj : Function.Injective (fourSymmetricVortices r) :=
    fourSymmetricVortices_injective hr0
  have hpdiff : ∀ i j : Fin 4, i ≠ j →
      fourSymmetricVortices r i - fourSymmetricVortices r j ≠ 0 :=
    fun i j hij ↦ sub_ne_zero.mpr (fun h ↦ hij (hinj h))
  have himg_ne : ∀ i j : Fin 4,
      1 - conj (fourSymmetricVortices r j) * fourSymmetricVortices r i ≠ 0 :=
    fun i j ↦ one_sub_conj_mul_ne_zero (hp j) (hp i).le
  have hnorm_4r3 : ‖((4 * r ^ 3 : ℝ) : ℂ)‖ = 4 * r ^ 3 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_1r8 : ‖((1 - r ^ 8 : ℝ) : ℂ)‖ = 1 - r ^ 8 := by
    have hpos : 0 < 1 - r ^ 8 := by
      have : r ^ 8 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
      linarith
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have hI6 : Complex.I ^ 6 = -1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]; norm_num
  have hpair_row : ∀ i : Fin 4,
      (∑ j ∈ Finset.univ.erase i,
        Real.log ‖fourSymmetricVortices r i - fourSymmetricVortices r j‖) =
      Real.log (4 * r ^ 3) := by
    intro i
    fin_cases i
    · change (∑ j ∈ Finset.univ.erase (0 : Fin 4),
          Real.log ‖fourSymmetricVortices r 0 - fourSymmetricVortices r j‖) =
        Real.log (4 * r ^ 3)
      rw [sum_erase_log_norm_three (i := 0) (j₁ := 1) (j₂ := 2) (j₃ := 3)
        (by decide) (by decide) (by decide) (by decide)
        (hpdiff 0 1 (by decide)) (hpdiff 0 2 (by decide)) (hpdiff 0 3 (by decide))]
      have hprod :
          (fourSymmetricVortices r 0 - fourSymmetricVortices r 1) *
          (fourSymmetricVortices r 0 - fourSymmetricVortices r 2) *
          (fourSymmetricVortices r 0 - fourSymmetricVortices r 3) = ((4 * r ^ 3 : ℝ) : ℂ) := by
        dsimp only [fourSymmetricVortices, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hprod, hnorm_4r3]
    · change (∑ j ∈ Finset.univ.erase (1 : Fin 4),
          Real.log ‖fourSymmetricVortices r 1 - fourSymmetricVortices r j‖) =
        Real.log (4 * r ^ 3)
      rw [sum_erase_log_norm_three (i := 1) (j₁ := 0) (j₂ := 2) (j₃ := 3)
        (by decide) (by decide) (by decide) (by decide)
        (hpdiff 1 0 (by decide)) (hpdiff 1 2 (by decide)) (hpdiff 1 3 (by decide))]
      have hprod :
          (fourSymmetricVortices r 1 - fourSymmetricVortices r 0) *
          (fourSymmetricVortices r 1 - fourSymmetricVortices r 2) *
          (fourSymmetricVortices r 1 - fourSymmetricVortices r 3) =
          -Complex.I * ((4 * r ^ 3 : ℝ) : ℂ) := by
        dsimp only [fourSymmetricVortices, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        push_cast; ring_nf; rw [Complex.I_pow_three]; ring
      rw [hprod, norm_mul, norm_neg, Complex.norm_I, one_mul, hnorm_4r3]
    · change (∑ j ∈ Finset.univ.erase (2 : Fin 4),
          Real.log ‖fourSymmetricVortices r 2 - fourSymmetricVortices r j‖) =
        Real.log (4 * r ^ 3)
      rw [sum_erase_log_norm_three (i := 2) (j₁ := 0) (j₂ := 1) (j₃ := 3)
        (by decide) (by decide) (by decide) (by decide)
        (hpdiff 2 0 (by decide)) (hpdiff 2 1 (by decide)) (hpdiff 2 3 (by decide))]
      have hprod :
          (fourSymmetricVortices r 2 - fourSymmetricVortices r 0) *
          (fourSymmetricVortices r 2 - fourSymmetricVortices r 1) *
          (fourSymmetricVortices r 2 - fourSymmetricVortices r 3) = -((4 * r ^ 3 : ℝ) : ℂ) := by
        dsimp only [fourSymmetricVortices, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hprod, norm_neg, hnorm_4r3]
    · change (∑ j ∈ Finset.univ.erase (3 : Fin 4),
          Real.log ‖fourSymmetricVortices r 3 - fourSymmetricVortices r j‖) =
        Real.log (4 * r ^ 3)
      rw [sum_erase_log_norm_three (i := 3) (j₁ := 0) (j₂ := 1) (j₃ := 2)
        (by decide) (by decide) (by decide) (by decide)
        (hpdiff 3 0 (by decide)) (hpdiff 3 1 (by decide)) (hpdiff 3 2 (by decide))]
      have hprod :
          (fourSymmetricVortices r 3 - fourSymmetricVortices r 0) *
          (fourSymmetricVortices r 3 - fourSymmetricVortices r 1) *
          (fourSymmetricVortices r 3 - fourSymmetricVortices r 2) =
          Complex.I * ((4 * r ^ 3 : ℝ) : ℂ) := by
        dsimp only [fourSymmetricVortices, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        push_cast; ring_nf; rw [Complex.I_pow_three]; ring
      rw [hprod, norm_mul, Complex.norm_I, one_mul, hnorm_4r3]
  have himg_row : ∀ i : Fin 4,
      (∑ j : Fin 4,
        Real.log ‖1 - conj (fourSymmetricVortices r j) * fourSymmetricVortices r i‖) =
      Real.log (1 - r ^ 8) := by
    intro i
    rw [Fin.sum_univ_four, log_norm_mul_four (himg_ne i 0) (himg_ne i 1)
      (himg_ne i 2) (himg_ne i 3)]
    have hprod :
        (1 - conj (fourSymmetricVortices r 0) * fourSymmetricVortices r i) *
        (1 - conj (fourSymmetricVortices r 1) * fourSymmetricVortices r i) *
        (1 - conj (fourSymmetricVortices r 2) * fourSymmetricVortices r i) *
        (1 - conj (fourSymmetricVortices r 3) * fourSymmetricVortices r i) =
        ((1 - r ^ 8 : ℝ) : ℂ) := by
      fin_cases i <;>
        dsimp only [fourSymmetricVortices, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] <;>
        simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I] <;>
        (push_cast; ring_nf; simp only [Complex.I_sq, hI4, hI6]; ring)
    rw [hprod, hnorm_1r8]
  simp only [diskRenormalizedEnergy_apply, one_mul, hpair_row, himg_row, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have h4r3_ne : 4 * r ^ 3 ≠ 0 := by positivity
  have h1r8_ne : 1 - r ^ 8 ≠ 0 := by
    have : r ^ 8 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
    linarith
  rw [Real.log_mul h4r3_ne h1r8_ne]
  ring

end Papers.arxiv_2010_16381
