module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Russell, Louis F. Rossi,
   "Analysis and Simulation of a Novel Run-and-Tumble Model with Autochemotaxis",
   arXiv:2009.03221 (v2), https://arxiv.org/abs/2009.03221. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_03221.Analysis2D
public import Papers.arxiv_2009_03221.Instability1D
public import Papers.arxiv_2009_03221.Model1D
public import Papers.arxiv_2009_03221.Model2D
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Total Chemical Dynamics, Switch Recovery, and Intended-Domain Non-Vacuity Witnesses

This module formalizes the global total-chemical ODE and long-time convergence law for constant
deposition $f_1(c) = \gamma$ in both the 2D Lagrangian $N_p$-particle formulation and the 2D
continuum Eulerian PDE formulation (plus its 1D counterpart), the large-threshold $c_0 \to \infty$
recovery of constant-deposition linearized rates from `switchDeposition`, and joint non-vacuity
witnesses on the published simulation parameter regimes, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_03221.totalChemicalODE_eq`,
  `Papers.arxiv_2009_03221.tendsto_of_totalChemicalODE`: exact solution and $t \to \infty$ limit
  of the global linear scalar chemical balance ODE $C'(t) = -d_2 C(t) + S$.
- `Papers.arxiv_2009_03221.IsParticleChemSol2D`,
  `Papers.arxiv_2009_03221.hasDerivAt_totalChemical2D_of_particle`,
  `Papers.arxiv_2009_03221.prop3_particle_totalChemical2D_eq`,
  `Papers.arxiv_2009_03221.prop3_particle_tendsto_totalChemical2D`: global ODE and
  $\overline{c}\ell^2$ convergence for the 2D Lagrangian $N_p$-particle system under $f_1(c) =
  \gamma$.
- `Papers.arxiv_2009_03221.prop3_continuum_totalChemical2D_eq`,
  `Papers.arxiv_2009_03221.prop3_continuum_tendsto_totalChemical2D`,
  `Papers.arxiv_2009_03221.totalChemical1D_eq`,
  `Papers.arxiv_2009_03221.tendsto_totalChemical1D`: continuum 2D and 1D total-chemical ODEs and
  long-time convergence to $\overline{c}\ell^2$ (resp. $\overline{c}\ell$).
- `Papers.arxiv_2009_03221.tendsto_deriv_switchDeposition_atTop`,
  `Papers.arxiv_2009_03221.tendsto_linearizedChemRate_switchDeposition_atTop`: large-threshold
  $c_0 \to \infty$ recovery of constant-deposition linearized rates.
- `Papers.arxiv_2009_03221.table3_fig5_1D_joint_witness`,
  `Papers.arxiv_2009_03221.table4_fig9_prop3_joint_witness`: concrete non-degenerate witnesses
  jointly inhabiting the 1D stability/instability hypotheses and 2D continuum/particle Proposition 3
  hypotheses.

## Source correspondence

- `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Section 4.2 (line 380), Section 5.1 (line 490),
  Section 5.2 (Eq. (37), Proposition 3, Eq. (38)), Appendix B.3 (Eqs. (52c)–(53)), and Appendices
  C.2 & D.1–D.2 (Table 3, Eq. (57), Table 4).
- Typographical note: in Appendix B.3 (lines 732–741, Eqs. (52b)–(52e)), intermediate displays
  write $+d_2 C$ / $C' - d_2 C$ while integrating $-d_2 c$ from line 729 (Eq. (52a)); lines
  744–756 (Eqs. (52f)–(53)) solve the intended decay ODE $C' + d_2 C = \overline{\rho}\gamma\ell^2$
  yielding $e^{-d_2 t}$. See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2009_03221

open Filter MeasureTheory Topology
open scoped ContDiff

/-! ### Global Linear Scalar Balance ODE -/

/-- Exact closed-form solution $C(t) = S / d_2 + (C(0) - S / d_2) e^{-d_2 t}$ of the linear balance
ODE $C'(t) = -d_2 C(t) + S$ for $d_2 \neq 0$. -/
theorem totalChemicalODE_eq {C : ℝ → ℝ} {d₂ S : ℝ} (hd₂ : d₂ ≠ 0)
    (hderiv : ∀ t, HasDerivAt C (-d₂ * C t + S) t) (t : ℝ) :
    C t = S / d₂ + (C 0 - S / d₂) * Real.exp (-d₂ * t) := by
  let g : ℝ → ℝ := fun s ↦ (C s - S / d₂) * Real.exp (d₂ * s)
  have hg_deriv : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun τ ↦ Real.exp (d₂ * τ)) (d₂ * Real.exp (d₂ * s)) s :=
      ((Real.hasDerivAt_exp (d₂ * s)).comp s ((hasDerivAt_id s).const_mul d₂)).congr_deriv
        (by ring)
    refine (((hderiv s).sub_const (S / d₂)).mul hexp).congr_deriv ?_
    field_simp [hd₂]; ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv)
      t 0
  have hmul := congrArg (· * Real.exp (-d₂ * t)) hconst
  dsimp [g] at hmul
  have hexp_cancel : Real.exp (d₂ * t) * Real.exp (-d₂ * t) = 1 := by
    rw [← Real.exp_add, show d₂ * t + -d₂ * t = 0 by ring, Real.exp_zero]
  rw [mul_assoc, hexp_cancel, mul_one, mul_zero, Real.exp_zero, mul_one] at hmul
  linarith

private lemma tendsto_exp_decay_const (a b : ℝ) {d₂ : ℝ} (hd₂ : 0 < d₂) :
    Tendsto (fun t ↦ a + b * Real.exp (-d₂ * t)) atTop (𝓝 a) := by
  have hbot : Tendsto (fun t : ℝ ↦ -d₂ * t) atTop atBot := by
    rw [show (fun t : ℝ ↦ -d₂ * t) = fun t ↦ -(d₂ * t) by ext; ring]
    exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hd₂ tendsto_id)
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-d₂ * t)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp hbot).congr fun _ ↦ rfl
  have hlim := (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := b)).mul hexp0)
  rw [mul_zero, add_zero] at hlim
  exact hlim

/-- Long-time convergence $\lim_{t \to \infty} C(t) = S / d_2$ and equilibrium invariance for the
linear scalar balance ODE $C'(t) = -d_2 C(t) + S$ when $d_2 > 0$. -/
theorem tendsto_of_totalChemicalODE {C : ℝ → ℝ} {d₂ S : ℝ} (hd₂ : 0 < d₂)
    (hderiv : ∀ t, HasDerivAt C (-d₂ * C t + S) t) :
    Tendsto C atTop (𝓝 (S / d₂)) ∧ (C 0 = S / d₂ → ∀ t, C t = S / d₂) := by
  have heq : ∀ t, C t = S / d₂ + (C 0 - S / d₂) * Real.exp (-d₂ * t) :=
    totalChemicalODE_eq hd₂.ne' hderiv
  refine ⟨?_, fun h0 t ↦ by rw [heq t, h0, sub_self, zero_mul, add_zero]⟩
  rw [funext heq]
  exact tendsto_exp_decay_const (S / d₂) (C 0 - S / d₂) hd₂

/-! ### Total Chemical Convergence Under Constant Deposition $f_1(c) = \gamma$ -/

/-- Classical solution of the 2D periodic reaction-diffusion PDE for chemical concentration $c$
driven by $N_p$ Lagrangian plankton particles with trajectories $\vec{x}_i(t)$ and unit-mass
spatial deposition profiles $w_i(\vec{y}, t)$ on $D = [0, \ell] \times [0, \ell]$. -/
def IsParticleChemSol2D (d₁ d₂ ρBar ℓ : ℝ) (Np : ℕ) (f : ℝ → ℝ)
    (x : Fin Np → ℝ → EuclideanSpace ℝ (Fin 2))
    (w : Fin Np → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) ∧
    (∀ i, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ w i p.1 p.2)) ∧
    (∀ i t, totalChemical2D ℓ (w i) t = 1) ∧
    (∀ y t, partialT2D c y t =
      d₁ * spatialLaplacian2D c y t - d₂ * c y t +
        planktonDensityCoeff ρBar ℓ Np * ∑ i : Fin Np, f (c (x i t) t) * w i y t)

theorem isParticleChemSol2D_def (d₁ d₂ ρBar ℓ : ℝ) (Np : ℕ) (f : ℝ → ℝ)
    (x : Fin Np → ℝ → EuclideanSpace ℝ (Fin 2))
    (w : Fin Np → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsParticleChemSol2D d₁ d₂ ρBar ℓ Np f x w c =
      (ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) ∧
        (∀ i, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ w i p.1 p.2)) ∧
        (∀ i t, totalChemical2D ℓ (w i) t = 1) ∧
        (∀ y t, partialT2D c y t =
          d₁ * spatialLaplacian2D c y t - d₂ * c y t +
            planktonDensityCoeff ρBar ℓ Np * ∑ i : Fin Np, f (c (x i t) t) * w i y t)) := by rfl

@[simp]
theorem isParticleChemSol2D_iff {d₁ d₂ ρBar ℓ : ℝ} {Np : ℕ} {f : ℝ → ℝ}
    {x : Fin Np → ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : Fin Np → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} :
    IsParticleChemSol2D d₁ d₂ ρBar ℓ Np f x w c ↔
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) ∧
        (∀ i, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ w i p.1 p.2)) ∧
        (∀ i t, totalChemical2D ℓ (w i) t = 1) ∧
        (∀ y t, partialT2D c y t =
          d₁ * spatialLaplacian2D c y t - d₂ * c y t +
            planktonDensityCoeff ρBar ℓ Np * ∑ i : Fin Np, f (c (x i t) t) * w i y t) := by
  exact Iff.rfl

private lemma continuous_finset_sum_2D {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun p : α ↦ ∑ i ∈ s, g i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert j s' hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hg j (Finset.mem_insert_self j s')).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma totalChemical2D_finset_sum {ι : Type*} (s : Finset ι) (ℓ : ℝ)
    (a : ι → ℝ) (w : ι → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (hw : ∀ i ∈ s, Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ w i p.1 p.2)) (t : ℝ) :
    (∫ x₁ in (0 : ℝ)..ℓ, ∫ x₂ in (0 : ℝ)..ℓ,
        ∑ i ∈ s, a i * w i (point2D x₁ x₂) t) =
      ∑ i ∈ s, a i * totalChemical2D ℓ (w i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegral.integral_zero]
  | @insert j s' hj ih =>
    have hw_j : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ w j p.1 p.2) :=
      hw j (Finset.mem_insert_self j s')
    have hw_s' : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ∑ i ∈ s', a i * w i p.1 p.2) :=
      continuous_finset_sum_2D s'
        (fun i (p : EuclideanSpace ℝ (Fin 2) × ℝ) ↦ a i * w i p.1 p.2) fun i hi ↦
          continuous_const.mul (hw i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert hj]
    have hadd := totalChemical2D_linear_add ℓ (a j) 1
      (u := w j) (v := fun y τ ↦ ∑ i ∈ s', a i * w i y τ) hw_j hw_s' t
    simp only [one_mul] at hadd
    rw [hadd, totalChemical2D_apply (c := fun y τ ↦ ∑ i ∈ s', a i * w i y τ),
      ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi))]

/-- Global total-chemical ODE $C'(t) + d_2 C(t) = \overline{\rho}_d \sum_{i = 1}^{N_p}
f(c(\vec{x}_i(t), t))$ obtained by integrating the periodic 2D Lagrangian particle chemical PDE
over $D = [0, \ell] \times [0, \ell]$. -/
theorem hasDerivAt_totalChemical2D_of_particle {d₁ d₂ ρBar ℓ : ℝ} {Np : ℕ} {f : ℝ → ℝ}
    {x : Fin Np → ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : Fin Np → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hSol : IsParticleChemSol2D d₁ d₂ ρBar ℓ Np f x w c)
    (hper : IsSpatiallyPeriodic2D ℓ c) (t : ℝ) :
    HasDerivAt (totalChemical2D ℓ c)
      (-d₂ * totalChemical2D ℓ c t +
        planktonDensityCoeff ρBar ℓ Np * ∑ i : Fin Np, f (c (x i t) t)) t := by
  obtain ⟨hc2, hw_cont, hw_unit, heqc⟩ := isParticleChemSol2D_iff.mp hSol
  have hc1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) :=
    hc2.of_le (by norm_num)
  refine (hasDerivAt_totalChemical2D ℓ hc1 t).congr_deriv ?_
  simp_rw [heqc]
  let src : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun y τ ↦ ∑ i : Fin Np, f (c (x i t) t) * w i y τ
  have hsrc_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ src p.1 p.2) :=
    continuous_finset_sum_2D Finset.univ
      (fun i (p : EuclideanSpace ℝ (Fin 2) × ℝ) ↦ f (c (x i t) t) * w i p.1 p.2) fun i _ ↦
        continuous_const.mul (hw_cont i)
  have hlin1 := totalChemical2D_linear_add ℓ 1 (planktonDensityCoeff ρBar ℓ Np)
    (u := fun y τ ↦ d₁ * spatialLaplacian2D c y τ + (-d₂) * c y τ) (v := src)
    ((continuous_const.mul (continuous_spatialLaplacian2D hc2)).add
      (continuous_const.mul hc1.continuous)) hsrc_cont t
  have hlin2 := totalChemical2D_linear_add ℓ d₁ (-d₂)
    (u := spatialLaplacian2D c) (v := c) (continuous_spatialLaplacian2D hc2) hc1.continuous t
  have hrew : ∀ x₁ x₂,
      d₁ * spatialLaplacian2D c (point2D x₁ x₂) t - d₂ * c (point2D x₁ x₂) t +
          planktonDensityCoeff ρBar ℓ Np *
            ∑ i : Fin Np, f (c (x i t) t) * w i (point2D x₁ x₂) t =
        1 * (d₁ * spatialLaplacian2D c (point2D x₁ x₂) t + (-d₂) * c (point2D x₁ x₂) t) +
          planktonDensityCoeff ρBar ℓ Np * src (point2D x₁ x₂) t := fun _ _ ↦ by
    dsimp [src]; ring
  simp_rw [hrew]
  rw [hlin1, one_mul, totalChemical2D_apply, hlin2,
    totalChemical2D_apply (c := spatialLaplacian2D c),
    integral_spatialLaplacian2D_eq_zero hc2 hper t, mul_zero, zero_add,
    totalChemical2D_apply (c := src),
    totalChemical2D_finset_sum Finset.univ ℓ (fun i ↦ f (c (x i t) t)) w
      (fun i _ ↦ hw_cont i) t]
  simp_rw [hw_unit _ t, mul_one]

/-- Closed-form total-chemical evolution $C(t) = \overline{c}\ell^2 + (C(0) - \overline{c}\ell^2)
e^{-d_2 t}$ in the 2D Lagrangian $N_p$-particle system for constant deposition $f_1(c) = \gamma$
at steady-state balance $d_2 \overline{c} = f_1(\overline{c}) \overline{\rho}$. -/
theorem prop3_particle_totalChemical2D_eq {d₁ d₂ cBar ρBar ℓ γ : ℝ} {Np : ℕ}
    {x : Fin Np → ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : Fin Np → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hd₂ : d₂ ≠ 0) (hNp : 0 < Np)
    (hst : d₂ * cBar = constDeposition γ cBar * ρBar)
    (hSol : IsParticleChemSol2D d₁ d₂ ρBar ℓ Np (constDeposition γ) x w c)
    (hper : IsSpatiallyPeriodic2D ℓ c) (t : ℝ) :
    totalChemical2D ℓ c t =
      cBar * ℓ ^ 2 + (totalChemical2D ℓ c 0 - cBar * ℓ ^ 2) * Real.exp (-d₂ * t) := by
  have hNp_ne : (Np : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNp.ne'
  have hderiv : ∀ s, HasDerivAt (totalChemical2D ℓ c)
      (-d₂ * totalChemical2D ℓ c s + d₂ * (cBar * ℓ ^ 2)) s := fun s ↦ by
    refine (hasDerivAt_totalChemical2D_of_particle hSol hper s).congr_deriv ?_
    simp only [constDeposition_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, planktonDensityCoeff_apply]
    rw [constDeposition_apply] at hst
    have hdiv : ρBar * ℓ ^ 2 / (Np : ℝ) * ((Np : ℝ) * γ) = (γ * ρBar) * ℓ ^ 2 := by
      field_simp [hNp_ne]
    rw [hdiv, ← hst]; ring
  have hode := totalChemicalODE_eq hd₂ hderiv t
  rwa [mul_div_cancel_left₀ (cBar * ℓ ^ 2) hd₂] at hode

/-- Total chemical convergence $\lim_{t \to \infty} C(t) = \overline{c}\ell^2$ and equilibrium
invariance in the 2D Lagrangian $N_p$-particle system for constant deposition $f_1(c) = \gamma$. -/
theorem prop3_particle_tendsto_totalChemical2D {d₁ d₂ cBar ψBar ℓ γ : ℝ} {Np : ℕ}
    {x : Fin Np → ℝ → EuclideanSpace ℝ (Fin 2)}
    {w : Fin Np → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hd₂ : 0 < d₂) (hNp : 0 < Np)
    (hst : IsConstSteadyState2D d₂ (constDeposition γ) cBar ψBar)
    (hSol : IsParticleChemSol2D d₁ d₂ (2 * Real.pi * ψBar) ℓ Np (constDeposition γ) x w c)
    (hper : IsSpatiallyPeriodic2D ℓ c) :
    Tendsto (totalChemical2D ℓ c) atTop (𝓝 (cBar * ℓ ^ 2)) ∧
      (totalChemical2D ℓ c 0 = cBar * ℓ ^ 2 → ∀ t, totalChemical2D ℓ c t = cBar * ℓ ^ 2) := by
  have heq : ∀ t, totalChemical2D ℓ c t =
      cBar * ℓ ^ 2 + (totalChemical2D ℓ c 0 - cBar * ℓ ^ 2) * Real.exp (-d₂ * t) :=
    prop3_particle_totalChemical2D_eq hd₂.ne' hNp (isConstSteadyState2D_iff.mp hst) hSol hper
  refine ⟨?_, fun h0 t ↦ by rw [heq t, h0, sub_self, zero_mul, add_zero]⟩
  rw [funext heq]
  exact tendsto_exp_decay_const (cBar * ℓ ^ 2) (totalChemical2D ℓ c 0 - cBar * ℓ ^ 2) hd₂

/-- Closed-form total-chemical evolution $C(t) = \overline{c}\ell^2 + (C(0) - \overline{c}\ell^2)
e^{-d_2 t}$ for any spatially $\ell$-periodic continuum 2D solution of `IsSol2D` with constant
deposition $f_1(c) = \gamma$ and mean plankton density $2\pi \overline{\psi}$. -/
theorem prop3_continuum_totalChemical2D_eq {d₁ d₂ δ cBar ψBar ℓ γ : ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hd₂ : d₂ ≠ 0)
    (hst : IsConstSteadyState2D d₂ (constDeposition γ) cBar ψBar)
    (hSol : IsSol2D d₁ d₂ δ (constDeposition γ) c ψ)
    (hperc : IsSpatiallyPeriodic2D ℓ c)
    (hperψ : IsSpatiallyPeriodicAngular2D ℓ ψ)
    (hmass : totalPlankton2D ℓ ψ 0 = (2 * Real.pi * ψBar) * ℓ ^ 2) (t : ℝ) :
    totalChemical2D ℓ c t =
      cBar * ℓ ^ 2 + (totalChemical2D ℓ c 0 - cBar * ℓ ^ 2) * Real.exp (-d₂ * t) := by
  obtain ⟨hc2, hψ1, heqc, _⟩ := isSol2D_iff.mp hSol
  have hc1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) :=
    hc2.of_le (by norm_num)
  have hρ_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ totalDensity2D ψ p.1 p.2) :=
    (contDiff_totalDensity2D hψ1).continuous
  have hst_eq : d₂ * cBar = γ * (2 * Real.pi * ψBar) := by
    simpa only [constDeposition_apply] using isConstSteadyState2D_iff.mp hst
  have hderiv : ∀ s, HasDerivAt (totalChemical2D ℓ c)
      (-d₂ * totalChemical2D ℓ c s + d₂ * (cBar * ℓ ^ 2)) s := fun s ↦ by
    refine (hasDerivAt_totalChemical2D ℓ hc1 s).congr_deriv ?_
    simp_rw [heqc, constDeposition_apply]
    have hrew : ∀ x₁ x₂,
        d₁ * spatialLaplacian2D c (point2D x₁ x₂) s - d₂ * c (point2D x₁ x₂) s +
            γ * totalDensity2D ψ (point2D x₁ x₂) s =
          1 * (d₁ * spatialLaplacian2D c (point2D x₁ x₂) s + (-d₂) * c (point2D x₁ x₂) s) +
            γ * totalDensity2D ψ (point2D x₁ x₂) s := fun _ _ ↦ by ring
    simp_rw [hrew]
    rw [totalChemical2D_linear_add ℓ 1 γ
        (u := fun y τ ↦ d₁ * spatialLaplacian2D c y τ + (-d₂) * c y τ) (v := totalDensity2D ψ)
        ((continuous_const.mul (continuous_spatialLaplacian2D hc2)).add
          (continuous_const.mul hc1.continuous)) hρ_cont s,
      one_mul, totalChemical2D_apply,
      totalChemical2D_linear_add ℓ d₁ (-d₂)
        (u := spatialLaplacian2D c) (v := c) (continuous_spatialLaplacian2D hc2) hc1.continuous s,
      totalChemical2D_apply (c := spatialLaplacian2D c),
      integral_spatialLaplacian2D_eq_zero hc2 hperc s, mul_zero, zero_add,
      ← totalPlankton2D_apply, totalPlankton2D_eq hSol hperψ s, hmass]
    linear_combination ℓ ^ 2 * hst_eq.symm
  have hode := totalChemicalODE_eq hd₂ hderiv t
  rwa [mul_div_cancel_left₀ (cBar * ℓ ^ 2) hd₂] at hode

/-- Continuum 2D total chemical convergence $\lim_{t \to \infty} C(t) = \overline{c}\ell^2$ and
equilibrium invariance for `IsSol2D` under constant deposition $f_1(c) = \gamma$. -/
theorem prop3_continuum_tendsto_totalChemical2D {d₁ d₂ δ cBar ψBar ℓ γ : ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hd₂ : 0 < d₂)
    (hst : IsConstSteadyState2D d₂ (constDeposition γ) cBar ψBar)
    (hSol : IsSol2D d₁ d₂ δ (constDeposition γ) c ψ)
    (hperc : IsSpatiallyPeriodic2D ℓ c)
    (hperψ : IsSpatiallyPeriodicAngular2D ℓ ψ)
    (hmass : totalPlankton2D ℓ ψ 0 = (2 * Real.pi * ψBar) * ℓ ^ 2) :
    Tendsto (totalChemical2D ℓ c) atTop (𝓝 (cBar * ℓ ^ 2)) ∧
      (totalChemical2D ℓ c 0 = cBar * ℓ ^ 2 → ∀ t, totalChemical2D ℓ c t = cBar * ℓ ^ 2) := by
  have heq : ∀ t, totalChemical2D ℓ c t =
      cBar * ℓ ^ 2 + (totalChemical2D ℓ c 0 - cBar * ℓ ^ 2) * Real.exp (-d₂ * t) :=
    prop3_continuum_totalChemical2D_eq hd₂.ne' hst hSol hperc hperψ hmass
  refine ⟨?_, fun h0 t ↦ by rw [heq t, h0, sub_self, zero_mul, add_zero]⟩
  rw [funext heq]
  exact tendsto_exp_decay_const (cBar * ℓ ^ 2) (totalChemical2D ℓ c 0 - cBar * ℓ ^ 2) hd₂

private lemma hasDerivAt_single_integral_1D {G : ℝ → ℝ → ℝ} {a b t : ℝ}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) :
    HasDerivAt (fun s ↦ ∫ y in a..b, G s y)
      (∫ y in a..b, deriv (fun s ↦ G s y) t) t := by
  have hswap : ContDiffOn ℝ 1 (Function.uncurry G) (Set.univ ×ˢ Set.uIcc a b) := hG.contDiffOn
  have hFD := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := t)
    Filter.univ_mem hswap
  convert hFD.hasDerivAt using 1
  let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have hf_eq : ∀ y, fderiv ℝ (fun s ↦ G s y) t =
      (fderiv ℝ (Function.uncurry G) (t, y)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) := fun y ↦
    ((hG.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp t
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t))).fderiv
  have hf_cont : Continuous (fun y : ℝ ↦ fderiv ℝ (fun s ↦ G s y) t) := by
    rw [funext hf_eq]
    exact ((ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ)
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))).comp
        (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ)).continuous.comp
      ((hG.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
  change (∫ y in a..b, deriv (fun s ↦ G s y) t) = ev1 (∫ y in a..b, fderiv ℝ (fun s ↦ G s y) t)
  rw [← ev1.intervalIntegral_comp_comm (hf_cont.intervalIntegrable a b)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hd : HasDerivAt (fun s ↦ G s y) (fderiv ℝ (Function.uncurry G) (t, y) (1, 0)) t :=
    ((hG.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)))
  rw [hd.deriv]; simp [ev1, hf_eq y]

/-- Closed-form 1D total-chemical evolution $C_{1\mathrm{D}}(t) = \overline{c}\ell +
(C_{1\mathrm{D}}(0) - \overline{c}\ell) e^{-d_2 t}$ for periodic solutions of `IsSol1D` with
constant deposition $f_1(c) = \gamma$. -/
theorem totalChemical1D_eq {d₁ d₂ δ cBar ψBar ℓ γ : ℝ} {c ψPos ψNeg : ℝ → ℝ → ℝ}
    (hd₂ : d₂ ≠ 0)
    (hst : IsConstSteadyState1D d₂ (constDeposition γ) cBar ψBar)
    (hSol : IsSol1D d₁ d₂ δ (constDeposition γ) c ψPos ψNeg)
    (hbcc : HasPeriodicBC1D ℓ c)
    (hbcPos : ∀ t, ψPos 0 t = ψPos ℓ t) (hbcNeg : ∀ t, ψNeg 0 t = ψNeg ℓ t)
    (hmass : spatialIntegral1D ℓ (totalDensity1D ψPos ψNeg) 0 = (2 * ψBar) * ℓ) (t : ℝ) :
    spatialIntegral1D ℓ c t =
      cBar * ℓ + (spatialIntegral1D ℓ c 0 - cBar * ℓ) * Real.exp (-d₂ * t) := by
  obtain ⟨hc2, hψPos1, hψNeg1, heqc, _, _⟩ := isSol1D_iff.mp hSol
  have hc1 : ContDiff ℝ 1 (Function.uncurry c) := hc2.of_le (by norm_num)
  have hst_eq : d₂ * cBar = γ * (2 * ψBar) := by
    simpa only [constDeposition_apply] using isConstSteadyState1D_iff.mp hst
  have hderiv : ∀ s, HasDerivAt (spatialIntegral1D ℓ c)
      (-d₂ * spatialIntegral1D ℓ c s + d₂ * (cBar * ℓ)) s := fun s ↦ by
    have hG : ContDiff ℝ 1 (Function.uncurry fun τ x ↦ c x τ) :=
      hc1.comp (contDiff_snd.prodMk contDiff_fst)
    rw [spatialIntegral1D_def]
    refine (hasDerivAt_single_integral_1D hG).congr_deriv ?_
    simp_rw [← partialT1D_apply, heqc _ s, constDeposition_apply, ← totalDensity1D_apply]
    have hcx_eq : ∀ y, partialX1D c y s = fderiv ℝ (Function.uncurry c) (y, s) (1, 0) :=
      fun y ↦ by
        rw [partialX1D_apply]
        exact (((hc1.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_id y).prodMk (hasDerivAt_const y s)))).deriv
    have hd_cx : ∀ x, HasDerivAt (fun y ↦ partialX1D c y s)
        (fderiv ℝ (fderiv ℝ (Function.uncurry c)) (x, s) (1, 0) (1, 0)) x := fun x ↦ by
      simp_rw [hcx_eq]
      let ev10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
      exact ev10.hasFDerivAt.comp_hasDerivAt x
        (((hc2.fderiv_right (le_rfl : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt.differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_id x).prodMk (hasDerivAt_const x s)))
    have hcxx_deriv_cont : Continuous (fun x ↦ deriv (fun y ↦ partialX1D c y s) x) := by
      have heq : (fun x ↦ deriv (fun y ↦ partialX1D c y s) x) = fun x ↦
          fderiv ℝ (fderiv ℝ (Function.uncurry c)) (x, s) (1, 0) (1, 0) :=
        funext fun x ↦ (hd_cx x).deriv
      rw [heq]
      exact ((((hc2.fderiv_right (le_rfl : (1 : ℕ∞ω) + 1 ≤ 2)).continuous_fderiv
        one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const).clm_apply continuous_const
    have hcxx_eq : ∀ x, partialXX1D c x s = deriv (fun y ↦ partialX1D c y s) x := fun x ↦ by
      rw [partialXX1D_apply]
      congr 1; ext y; exact (partialX1D_apply c y s).symm
    have hcxx_cont : Continuous (fun x ↦ partialXX1D c x s) := by
      simp_rw [hcxx_eq]; exact hcxx_deriv_cont
    have hc_cont : Continuous (fun x ↦ c x s) :=
      hc1.continuous.comp (continuous_id.prodMk continuous_const)
    have hρ_cont : Continuous (fun x ↦ totalDensity1D ψPos ψNeg x s) := by
      simp_rw [totalDensity1D_apply]
      exact (hψPos1.continuous.comp (continuous_id.prodMk continuous_const)).add
        (hψNeg1.continuous.comp (continuous_id.prodMk continuous_const))
    have hint_cxx : IntervalIntegrable (fun x ↦ d₁ * partialXX1D c x s) volume 0 ℓ :=
      (hcxx_cont.const_mul d₁).intervalIntegrable 0 ℓ
    have hint_c : IntervalIntegrable (fun x ↦ d₂ * c x s) volume 0 ℓ :=
      (hc_cont.const_mul d₂).intervalIntegrable 0 ℓ
    have hint_sub : IntervalIntegrable (fun x ↦ d₁ * partialXX1D c x s - d₂ * c x s) volume 0 ℓ :=
      hint_cxx.sub hint_c
    have hint_ρ : IntervalIntegrable (fun x ↦ γ * totalDensity1D ψPos ψNeg x s) volume 0 ℓ :=
      (hρ_cont.const_mul γ).intervalIntegrable 0 ℓ
    rw [intervalIntegral.integral_add hint_sub hint_ρ,
      intervalIntegral.integral_sub hint_cxx hint_c,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hlap0 : ∫ x in (0 : ℝ)..ℓ, partialXX1D c x s = 0 := by
      simp_rw [hcxx_eq]
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (hd_cx x).differentiableAt)
        (hcxx_deriv_cont.intervalIntegrable 0 ℓ), (hasPeriodicBC1D_iff.mp hbcc).2 s, sub_self]
    rw [hlap0, mul_zero, zero_sub, ← spatialIntegral1D_apply, ← spatialIntegral1D_apply,
      spatialIntegral1D_totalDensity1D_eq hSol hbcPos hbcNeg s, hmass]
    linear_combination ℓ * hst_eq.symm
  have hode := totalChemicalODE_eq hd₂ hderiv t
  rwa [mul_div_cancel_left₀ (cBar * ℓ) hd₂] at hode

/-- Long-time 1D total-chemical convergence $\lim_{t \to \infty} \int_0^\ell c(x, t)\,dx =
\overline{c}\ell$ for periodic solutions of `IsSol1D` with constant deposition $f_1(c) = \gamma$. -/
theorem tendsto_totalChemical1D {d₁ d₂ δ cBar ψBar ℓ γ : ℝ} {c ψPos ψNeg : ℝ → ℝ → ℝ}
    (hd₂ : 0 < d₂)
    (hst : IsConstSteadyState1D d₂ (constDeposition γ) cBar ψBar)
    (hSol : IsSol1D d₁ d₂ δ (constDeposition γ) c ψPos ψNeg)
    (hbcc : HasPeriodicBC1D ℓ c)
    (hbcPos : ∀ t, ψPos 0 t = ψPos ℓ t) (hbcNeg : ∀ t, ψNeg 0 t = ψNeg ℓ t)
    (hmass : spatialIntegral1D ℓ (totalDensity1D ψPos ψNeg) 0 = (2 * ψBar) * ℓ) :
    Tendsto (spatialIntegral1D ℓ c) atTop (𝓝 (cBar * ℓ)) ∧
      (spatialIntegral1D ℓ c 0 = cBar * ℓ → ∀ t, spatialIntegral1D ℓ c t = cBar * ℓ) := by
  have heq := totalChemical1D_eq hd₂.ne' hst hSol hbcc hbcPos hbcNeg hmass
  refine ⟨?_, fun h0 t ↦ by rw [heq t, h0, sub_self, zero_mul, add_zero]⟩
  rw [funext heq]
  exact tendsto_exp_decay_const (cBar * ℓ) (spatialIntegral1D ℓ c 0 - cBar * ℓ) hd₂

/-! ### Large-Threshold Switch Recovery ($c_0 \to \infty$) -/

/-- As the sensitivity threshold $c_0 \to \infty$ ($T_0 > 0$), the derivative of `switchDeposition`
at any fixed concentration $c$ converges to $0 = f_1'(c)$. -/
theorem tendsto_deriv_switchDeposition_atTop (γ : ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀) (c : ℝ) :
    Tendsto (fun c₀ ↦ deriv (switchDeposition γ c₀ T₀) c) atTop (𝓝 0) := by
  have heq : (fun c₀ ↦ deriv (switchDeposition γ c₀ T₀) c) =
      fun c₀ ↦ (-γ / (2 * T₀)) * (Real.cosh ((c₀ - c) / T₀) ^ 2)⁻¹ := funext fun c₀ ↦ by
    rw [deriv_switchDeposition γ c₀ hT₀.ne' c]; ring
  rw [heq]
  have harg : Tendsto (fun c₀ : ℝ ↦ (c₀ - c) / T₀) atTop atTop := by
    rw [show (fun c₀ : ℝ ↦ (c₀ - c) / T₀) = fun c₀ ↦ T₀⁻¹ * (c₀ - c) by ext; ring]
    exact Tendsto.const_mul_atTop (inv_pos.mpr hT₀)
      (tendsto_atTop_add_const_right atTop (-c) tendsto_id)
  have hcosh : Tendsto Real.cosh atTop atTop :=
    tendsto_atTop_mono (fun x ↦ by rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)])
      (Real.tendsto_exp_atTop.atTop_div_const zero_lt_two)
  have hcosh_top : Tendsto (fun c₀ : ℝ ↦ Real.cosh ((c₀ - c) / T₀) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (hcosh.comp harg)
  have hinv0 : Tendsto (fun c₀ : ℝ ↦ (Real.cosh ((c₀ - c) / T₀) ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hcosh_top).congr fun _ ↦ rfl
  have hlim := (tendsto_const_nhds (x := -γ / (2 * T₀))).mul hinv0
  rw [mul_zero] at hlim
  exact hlim

/-- As $c_0 \to \infty$ ($T_0 > 0$), the linearized chemical reaction rate $d_3$ of
`switchDeposition` converges to $-d_2$, recovering the constant-deposition linearized rate. -/
theorem tendsto_linearizedChemRate_switchDeposition_atTop (ρBar d₂ γ : ℝ) {T₀ : ℝ}
    (hT₀ : 0 < T₀) (cBar : ℝ) :
    Tendsto (fun c₀ ↦ linearizedChemRate ρBar d₂ (switchDeposition γ c₀ T₀) cBar) atTop
      (𝓝 (linearizedChemRate ρBar d₂ (constDeposition γ) cBar)) := by
  simp only [linearizedChemRate_apply, deriv_constDeposition, mul_zero, zero_sub]
  have hlim := ((tendsto_const_nhds (x := ρBar)).mul
    (tendsto_deriv_switchDeposition_atTop γ hT₀ cBar)).sub (tendsto_const_nhds (x := d₂))
  rw [mul_zero, zero_sub] at hlim
  exact hlim

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

/-- Joint intended-domain witness on the published 1D simulation parameter set (Table 3,
Figure 5: $d_1 = 1/5$, $d_2 = 4$, $\ell = 5$, $\delta = 3/200$, $\gamma = 1/100$,
$\overline{c} = 1/5$, $\overline{\psi} = 40$) simultaneously inhabiting steady-state balance,
high-wavenumber convergence to $-1/2$, linearized PDE instability, the repaired positive
most-unstable wavenumber theorem, and positive growth on $\ell = 5$. -/
theorem table3_fig5_1D_joint_witness :
    let d₁ : ℝ := 1 / 5
    let d₂ : ℝ := 4
    let ℓ : ℝ := 5
    let δ : ℝ := 3 / 200
    let γ : ℝ := 1 / 100
    let cBar : ℝ := 1 / 5
    let ψBar : ℝ := 40
    let d₃ : ℝ := linearizedChemRate (2 * ψBar) d₂ (constDeposition γ) cBar
    IsConstSteadyState1D d₂ (constDeposition γ) cBar ψBar ∧
      (-(cBar * d₂ / δ) < d₃ ∧
        d₃ < (-1 + Real.sqrt (1 + 4 * cBar * d₂ / (d₁ * δ))) / 2 ∧
        d₃ < (1 / (2 * d₁)) * (1 + Real.sqrt (1 + 4 * cBar * d₁ * d₂ / δ))) ∧
      Tendsto (maxRealRoot1D d₁ d₂ d₃ cBar δ) atTop (𝓝 (-1 / 2)) ∧
      0 < maxRealRoot1D d₁ d₂ d₃ cBar δ (2 * Real.pi / ℓ) ∧
      ∃ ku > 0, IsMaxOn (maxRealRoot1D d₁ d₂ d₃ cBar δ) (Set.Ici 0) ku ∧
        0 < maxRealRoot1D d₁ d₂ d₃ cBar δ ku := by
  intro d₁ d₂ ℓ δ γ cBar ψBar d₃
  have hst : IsConstSteadyState1D d₂ (constDeposition γ) cBar ψBar := by
    rw [isConstSteadyState1D_iff, constDeposition_apply]; dsimp [d₂, γ, cBar, ψBar]; norm_num
  have hd3_eq : d₃ = -4 := by
    dsimp [d₃, ψBar, d₂, γ, cBar]; rw [linearizedChemRate_apply, deriv_constDeposition]; norm_num
  have hlb : -(cBar * d₂ / δ) < d₃ := by rw [hd3_eq]; dsimp [cBar, d₂, δ]; norm_num
  have hsqrt1 : 1 < Real.sqrt (1 + 4 * cBar * d₂ / (d₁ * δ)) := by
    rw [Real.lt_sqrt zero_le_one]; dsimp [cBar, d₂, d₁, δ]; norm_num
  have hub_rep : d₃ < (-1 + Real.sqrt (1 + 4 * cBar * d₂ / (d₁ * δ))) / 2 := by
    rw [hd3_eq]; linarith
  have hub_orig : d₃ < (1 / (2 * d₁)) * (1 + Real.sqrt (1 + 4 * cBar * d₁ * d₂ / δ)) := by
    rw [hd3_eq]; dsimp [d₁]
    have hs0 : 0 ≤ Real.sqrt (1 + 4 * cBar * (1 / 5) * d₂ / δ) := Real.sqrt_nonneg _
    linarith
  have hd₁_pos : 0 < d₁ := by dsimp [d₁]; norm_num
  have hδ_pos : 0 < δ := by dsimp [δ]; norm_num
  have hk_pos : 0 < 2 * Real.pi / ℓ := div_pos Real.two_pi_pos (by dsimp [ℓ]; norm_num)
  have hk_lt : d₁ * (2 * Real.pi / ℓ) ^ 2 < d₃ + cBar * d₂ / δ := by
    rw [hd3_eq]; dsimp [d₁, ℓ, cBar, d₂, δ]
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    nlinarith
  obtain ⟨ku, hku_pos, hku_max, _, hku_val, _⟩ :=
    prop2_repaired_most_unstable_wavenumber hd₁_pos hδ_pos hlb hub_rep
  exact ⟨hst, ⟨hlb, hub_rep, hub_orig⟩, prop1_tendsto_maxRealRoot1D hd₁_pos,
    maxRealRoot1D_pos_of_lt hd₁_pos hk_pos hk_lt, ku, hku_pos, hku_max, hku_val⟩

/-- Joint intended-domain witness on the published 2D simulation parameter set (Table 4,
Figure 9 / Figure 11a: $d_1 = 1/10$, $d_2 = 4$, $\ell = 10$, $\delta = 1/1000$, $\gamma = 1/100$,
$\overline{c} = 1/100$, $\overline{\psi} = 2 / \pi$, $N_p = 160000$) exhibiting both a
time-dependent periodic continuum `IsSol2D` solution and a spatially non-constant time-dependent
periodic `IsParticleChemSol2D` solution whose total chemical concentrations converge to
$\overline{c}\ell^2 = 1$. -/
theorem table4_fig9_prop3_joint_witness :
    let d₁ : ℝ := 1 / 10
    let d₂ : ℝ := 4
    let ℓ : ℝ := 10
    let δ : ℝ := 1 / 1000
    let γ : ℝ := 1 / 100
    let cBar : ℝ := 1 / 100
    let ψBar : ℝ := 2 / Real.pi
    let Np : ℕ := 160000
    IsConstSteadyState2D d₂ (constDeposition γ) cBar ψBar ∧
      (∃ (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ),
        IsSol2D d₁ d₂ δ (constDeposition γ) c ψ ∧
          IsSpatiallyPeriodic2D ℓ c ∧ IsSpatiallyPeriodicAngular2D ℓ ψ ∧
          totalPlankton2D ℓ ψ 0 = (2 * Real.pi * ψBar) * ℓ ^ 2 ∧
          totalChemical2D ℓ c 0 ≠ cBar * ℓ ^ 2 ∧
          Tendsto (totalChemical2D ℓ c) atTop (𝓝 (cBar * ℓ ^ 2))) ∧
      (∃ (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
          (x : Fin Np → ℝ → EuclideanSpace ℝ (Fin 2))
          (w : Fin Np → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
        IsParticleChemSol2D d₁ d₂ (2 * Real.pi * ψBar) ℓ Np (constDeposition γ) x w c ∧
          IsSpatiallyPeriodic2D ℓ c ∧
          (∃ y₁ y₂, c y₁ 0 ≠ c y₂ 0) ∧
          Tendsto (totalChemical2D ℓ c) atTop (𝓝 (cBar * ℓ ^ 2))) := by
  intro d₁ d₂ ℓ δ γ cBar ψBar Np
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd₂_pos : 0 < d₂ := by dsimp [d₂]; norm_num
  have hNp_pos : 0 < Np := by dsimp [Np]; omega
  have hst : IsConstSteadyState2D d₂ (constDeposition γ) cBar ψBar := by
    rw [isConstSteadyState2D_iff, constDeposition_apply]
    dsimp [d₂, γ, cBar, ψBar]; field_simp [hpi]; ring
  refine ⟨hst, ?_, ?_⟩
  · let c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ t ↦ cBar + Real.exp (-d₂ * t)
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := fun _ _ _ ↦ ψBar
    have hc_smooth : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) := by
      dsimp [c]; fun_prop
    have hSol : IsSol2D d₁ d₂ δ (constDeposition γ) c ψ := by
      rw [isSol2D_iff]
      refine ⟨hc_smooth, contDiff_const, fun y t ↦ ?_, fun y θ t ↦ ?_⟩
      · have hdt : partialT2D c y t = -d₂ * Real.exp (-d₂ * t) := by
          rw [partialT2D_apply]
          have hd : HasDerivAt (fun s ↦ cBar + Real.exp (-d₂ * s))
              (-d₂ * Real.exp (-d₂ * t)) t := by
            have hexp : HasDerivAt (fun s ↦ Real.exp (-d₂ * s)) (-d₂ * Real.exp (-d₂ * t)) t :=
              ((Real.hasDerivAt_exp (-d₂ * t)).comp t
                ((hasDerivAt_id t).const_mul (-d₂))).congr_deriv (by ring)
            exact (hexp.const_add cBar).congr_deriv (by ring)
          exact hd.deriv
        rw [hdt]; simp only [spatialLaplacian2D_apply, partialX₁2D_apply, partialX₂2D_apply, c, ψ,
          deriv_const, add_zero, mul_zero, zero_sub, constDeposition_apply, totalDensity2D_const]
        dsimp [d₂, γ, cBar, ψBar]; field_simp [hpi]; ring
      · simp only [ψ, c, deriv_const, directionalAdvection2D_apply, mul_zero, zero_mul, add_zero,
          neg_zero, directionalChemDeriv2D_apply, partialX₁2D_apply, partialX₂2D_apply,
          tumbleResponse_zero, sub_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul]
        field_simp [hpi]; ring
    have hperc : IsSpatiallyPeriodic2D ℓ c :=
      isSpatiallyPeriodic2D_iff.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    have hperψ : IsSpatiallyPeriodicAngular2D ℓ ψ :=
      isSpatiallyPeriodicAngular2D_iff.mpr ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    have hmass : totalPlankton2D ℓ ψ 0 = (2 * Real.pi * ψBar) * ℓ ^ 2 := by
      simp only [totalPlankton2D_apply, totalChemical2D_apply, ψ, totalDensity2D_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    have hne0 : totalChemical2D ℓ c 0 ≠ cBar * ℓ ^ 2 := by
      simp only [totalChemical2D_apply, c, mul_zero, Real.exp_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp [ℓ, cBar]; norm_num
    exact ⟨c, ψ, hSol, hperc, hperψ, hmass, hne0,
      (prop3_continuum_tendsto_totalChemical2D hd₂_pos hst hSol hperc hperψ hmass).1⟩
  · let k₀ : ℝ := 2 * Real.pi / ℓ
    let r : ℝ := d₁ * k₀ ^ 2 + d₂
    let c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun y t ↦ cBar + Real.exp (-r * t) * Real.cos (k₀ * y 0)
    let x : Fin Np → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ 0
    let w : Fin Np → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ _ ↦ 1 / ℓ ^ 2
    have hproj0 : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hc_smooth : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) := by
      exact contDiff_const.add
        ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)).mul
          (Real.contDiff_cos.comp (contDiff_const.mul (hproj0.comp contDiff_fst))))
    have hw_unit : ∀ i t, totalChemical2D ℓ (w i) t = 1 := fun _ _ ↦ by
      simp only [totalChemical2D_apply, w, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp [ℓ]; norm_num
    have hSol : IsParticleChemSol2D d₁ d₂ (2 * Real.pi * ψBar) ℓ Np (constDeposition γ) x w c := by
      rw [isParticleChemSol2D_iff]
      refine ⟨hc_smooth, fun _ ↦ continuous_const, hw_unit, fun y t ↦ ?_⟩
      have hdt : partialT2D c y t = -r * Real.exp (-r * t) * Real.cos (k₀ * y 0) := by
        rw [partialT2D_apply]
        have hexp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t :=
          ((Real.hasDerivAt_exp (-r * t)).comp t ((hasDerivAt_id t).const_mul (-r))).congr_deriv
            (by ring)
        exact ((hexp.mul_const (Real.cos (k₀ * y 0))).const_add cBar).congr_deriv
          (by ring) |>.deriv
      have hx1 : ∀ z : EuclideanSpace ℝ (Fin 2),
          partialX₁2D c z t = -k₀ * Real.exp (-r * t) * Real.sin (k₀ * z 0) := fun z ↦ by
        rw [partialX₁2D_apply]
        simp_rw [c, point2D_zero]
        have hcos : HasDerivAt (fun s ↦ Real.cos (k₀ * s)) (-k₀ * Real.sin (k₀ * z 0)) (z 0) := by
          have hc0 := (Real.hasDerivAt_cos (k₀ * z 0)).comp (z 0)
            ((hasDerivAt_id (z 0)).const_mul k₀)
          exact hc0.congr_deriv (by ring)
        exact ((hcos.const_mul (Real.exp (-r * t))).const_add cBar).congr_deriv (by ring) |>.deriv
      have hx2 : ∀ z : EuclideanSpace ℝ (Fin 2), partialX₂2D c z t = 0 := fun z ↦ by
        rw [partialX₂2D_apply]
        simp_rw [c, point2D_zero, deriv_const]
      have hlap : spatialLaplacian2D c y t =
          -k₀ ^ 2 * Real.exp (-r * t) * Real.cos (k₀ * y 0) := by
        rw [spatialLaplacian2D_apply]
        simp_rw [hx1, hx2, point2D_zero, deriv_const, add_zero]
        have hsin : HasDerivAt (fun s ↦ -k₀ * Real.exp (-r * t) * Real.sin (k₀ * s))
            (-k₀ ^ 2 * Real.exp (-r * t) * Real.cos (k₀ * y 0)) (y 0) := by
          have hs0 := (Real.hasDerivAt_sin (k₀ * y 0)).comp (y 0)
            ((hasDerivAt_id (y 0)).const_mul k₀)
          convert hs0.const_mul (-k₀ * Real.exp (-r * t)) using 1 <;> [rfl; ring]
        exact hsin.deriv
      rw [hdt, hlap]
      simp only [constDeposition_apply, w, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, planktonDensityCoeff_apply, c]
      dsimp [r, d₁, d₂, ℓ, γ, cBar, ψBar, Np]
      field_simp [hpi]; ring
    have hperc : IsSpatiallyPeriodic2D ℓ c := by
      rw [isSpatiallyPeriodic2D_iff]
      refine ⟨fun x₁ x₂ t ↦ ?_, fun x₁ x₂ t ↦ by simp only [c, point2D_zero]⟩
      simp only [c, point2D_zero]
      have hkℓ : k₀ * (x₁ + ℓ) = k₀ * x₁ + 2 * Real.pi := by
        dsimp [k₀, ℓ]; ring
      rw [hkℓ, Real.cos_add_two_pi]
    have hnonconst : ∃ y₁ y₂, c y₁ 0 ≠ c y₂ 0 := by
      refine ⟨point2D 0 0, point2D (ℓ / 2) 0, ?_⟩
      have hk_half : k₀ * (ℓ / 2) = Real.pi := by dsimp [k₀, ℓ]; ring
      simp only [c, point2D_zero, mul_zero, Real.exp_zero, one_mul, Real.cos_zero, hk_half,
        Real.cos_pi]
      norm_num
    exact ⟨c, x, w, hSol, hperc, hnonconst,
      (prop3_particle_tendsto_totalChemical2D hd₂_pos hNp_pos hst hSol hperc).1⟩

end Papers.arxiv_2009_03221

end
