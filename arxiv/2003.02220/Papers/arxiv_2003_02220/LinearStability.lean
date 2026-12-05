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

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2003_02220.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Stability Analysis, Collective Walking, and Oscillatory Instability Threshold

This module formalizes Section 3, Subsection 3.2 (collective walking), and Subsection 3.3
(oscillatory instability) of Thomson, Durey, and Rosales (`arXiv:2003.02220v1`).

## Main declarations

- `Papers.arxiv_2003_02220.IsLinearisedSystem`: linearised ODE–PDE system (Eqs. (8a)–(8b)) about
  the equispaced steady lattice.
- `Papers.arxiv_2003_02220.SatisfiesAuxODE`, `particularPerturbedWave`, and `linearOperator`:
  auxiliary memory variables $\overline{x}_n$ (Eq. (9)), particular wave field (Eq. (10)), reduced
  linear operator $\mathcal{L}_n(\mathbf{x})$ (Eq. (11)), exact equivalence with Eqs. (8a)–(8b),
  and exponential decay of homogeneous wave modes.
- `Papers.arxiv_2003_02220.dispersionFn`, `dispersionPoly`, and `realDispersionPoly`:
  dispersion relation $\mathcal{D}_k(\lambda; \nu) = 0$ and cubic characteristic polynomial
  (Eq. (14)), together with normal-mode action (Eq. (12)).
- `Papers.arxiv_2003_02220.walkingQuadratic`, `collectiveWalking_bifurcation_of_c0_neg`, and
  `collectiveWalking_stable_of_c0_nonneg`: factorisation at $c_k = c_0$ (Eq. (18)), pitchfork
  bifurcation threshold $M_c = 1 / \sqrt{-c_0}$ for $c_0 < 0$, and unconditional linear stability
  for $c_0 \ge 0$ (Section 3.2).
- `Papers.arxiv_2003_02220.hopfMemoryPoly`, `hopfFrequencySq_of_purelyImaginary_root`,
  `purelyImaginary_root_of_hopfMemoryPoly`, and `forall_re_neg_of_lt_hopfThreshold`: oscillatory
  instability frequency equations (Eq. (19)), critical memory cubic
  $p(M) = c_0 M^3 + c_k M^2 + M + 1$, and Routh–Hurwitz stability below $M_k$ (Section 3.3).

## Source correspondence

- `hopf.tex`, Section 3, Eqs. (8a)–(8b), (9)–(12), and (14).
- `hopf.tex`, Subsection 3.2, Eq. (18) and walking threshold $M = 1/\sqrt{-c_0}$.
- `hopf.tex`, Subsection 3.3, Eq. (19) and critical memory cubic
  $p(M) = c_0 M^3 + c_k M^2 + M + 1$.
-/

public section

namespace Papers.arxiv_2003_02220

open Real Complex Polynomial

/-! ### 1. Linearised ODE–PDE System and Auxiliary Variable Reduction -/

/-- Linearised ODE–PDE system around the equispaced steady lattice (Eqs. (8a)–(8b)). -/
def IsLinearisedSystem (ν Λ : ℝ) (H : ℝ → ℝ) {N : ℕ}
    (x : Fin N → ℝ → ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  (∀ n t,
    deriv (deriv (x n)) t + deriv (x n) t =
      -(deriv (fun ξ ↦ h ξ t) (steadyPosition Λ N n) +
        x n t * iteratedDeriv 2 (steadyWaveField H Λ ν N) (steadyPosition Λ N n))) ∧
  (∀ ξ t,
    deriv (fun τ ↦ h ξ τ) t + ν * h ξ t =
      -∑ m : Fin N, x m t * deriv H (ξ - steadyPosition Λ N m))

/-- Auxiliary memory ODE $\dot{\overline{x}}_n + \nu \overline{x}_n = x_n$ (Eq. (9)). -/
def SatisfiesAuxODE (ν : ℝ) {N : ℕ} (x xbar : Fin N → ℝ → ℝ) : Prop :=
  ∀ n t, deriv (xbar n) t + ν * xbar n t = x n t

/-- Particular perturbed wave field
$h(x, t) = -\sum_{m=1}^N \mathcal{H}'(x - m\delta)\overline{x}_m(t)$ (Eq. (10)). -/
noncomputable def particularPerturbedWave (Λ : ℝ) (H : ℝ → ℝ) {N : ℕ}
    (xbar : Fin N → ℝ → ℝ) (ξ t : ℝ) : ℝ :=
  -∑ m : Fin N, deriv H (ξ - steadyPosition Λ N m) * xbar m t

theorem particularPerturbedWave_def (Λ : ℝ) (H : ℝ → ℝ) {N : ℕ}
    (xbar : Fin N → ℝ → ℝ) (ξ t : ℝ) :
    particularPerturbedWave Λ H xbar ξ t =
      -∑ m : Fin N, deriv H (ξ - steadyPosition Λ N m) * xbar m t := by
  unfold particularPerturbedWave; rfl

/-- Reduced linear operator
$\mathcal{L}_n(\mathbf{x}) = \ddot{x}_n + \dot{x}_n +
\sum_{m=1}^N (x_n/\nu - \overline{x}_m)\mathcal{H}''(\delta(n - m))$ (Eq. (11)). -/
noncomputable def linearOperator (ν Λ : ℝ) (H : ℝ → ℝ) {N : ℕ}
    (x xbar : Fin N → ℝ → ℝ) (n : Fin N) (t : ℝ) : ℝ :=
  deriv (deriv (x n)) t + deriv (x n) t +
    ∑ m : Fin N, (x n t / ν - xbar m t) *
      iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m)

theorem linearOperator_def (ν Λ : ℝ) (H : ℝ → ℝ) {N : ℕ}
    (x xbar : Fin N → ℝ → ℝ) (n : Fin N) (t : ℝ) :
    linearOperator ν Λ H x xbar n t =
      deriv (deriv (x n)) t + deriv (x n) t +
        ∑ m : Fin N, (x n t / ν - xbar m t) *
          iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) := by
  unfold linearOperator; rfl

/-- When $\overline{x}_n$ solves Eq. (9), the particular wave perturbation Eq. (10)
satisfies the linearised free-surface PDE Eq. (8b). -/
theorem particularPerturbedWave_solves_pde {ν Λ : ℝ} {H : ℝ → ℝ} {N : ℕ}
    {x xbar : Fin N → ℝ → ℝ} (haux : SatisfiesAuxODE ν x xbar)
    (hdiff : ∀ m : Fin N, Differentiable ℝ (xbar m)) (ξ t : ℝ) :
    deriv (fun τ ↦ particularPerturbedWave Λ H xbar ξ τ) t +
        ν * particularPerturbedWave Λ H xbar ξ t =
      -∑ m : Fin N, x m t * deriv H (ξ - steadyPosition Λ N m) := by
  have hfun : (fun τ ↦ particularPerturbedWave Λ H xbar ξ τ) =
      -(∑ m : Fin N, fun τ ↦ deriv H (ξ - steadyPosition Λ N m) * xbar m τ) := by
    ext τ; rw [particularPerturbedWave_def, Pi.neg_apply, Finset.sum_apply]
  have hd_each : ∀ m ∈ (Finset.univ : Finset (Fin N)),
      DifferentiableAt ℝ (fun τ ↦ deriv H (ξ - steadyPosition Λ N m) * xbar m τ) t :=
    fun m _ ↦ (hdiff m t).const_mul _
  rw [hfun, deriv.neg, deriv_sum hd_each, particularPerturbedWave_def]
  simp_rw [deriv_const_mul_field]
  rw [mul_neg, ← neg_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm := haux m t
  linear_combination deriv H (ξ - steadyPosition Λ N m) * hm

/-- Reduction of Eqs. (8a)–(8b) to $\mathcal{L}_n(\mathbf{x}) = 0$ (Eq. (11)) when $h$ is given
by Eq. (10) and $\mathcal{H}$ is twice differentiable. -/
theorem particularPerturbedWave_isLinearisedSystem_iff {ν Λ : ℝ} {H : ℝ → ℝ} {N : ℕ}
    (hH1 : Differentiable ℝ H) (hH2 : Differentiable ℝ (deriv H))
    {x xbar : Fin N → ℝ → ℝ} (haux : SatisfiesAuxODE ν x xbar)
    (hdiff : ∀ m : Fin N, Differentiable ℝ (xbar m)) :
    IsLinearisedSystem ν Λ H x (particularPerturbedWave Λ H xbar) ↔
      ∀ n t, linearOperator ν Λ H x xbar n t = 0 := by
  have hdiffH : ∀ r < 2, Differentiable ℝ (iteratedDeriv r H) := by
    intro r hr; interval_cases r
    · simpa using hH1
    · simpa using hH2
  have hgrad : ∀ (n : Fin N) (t : ℝ),
      deriv (fun ξ ↦ particularPerturbedWave Λ H xbar ξ t) (steadyPosition Λ N n) =
        -∑ m : Fin N, iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) *
          xbar m t := by
    intro n t
    have hfun : (fun ξ ↦ particularPerturbedWave Λ H xbar ξ t) =
        -(∑ m : Fin N, fun ξ ↦ deriv H (ξ - steadyPosition Λ N m) * xbar m t) := by
      ext ξ; rw [particularPerturbedWave_def, Pi.neg_apply, Finset.sum_apply]
    have hd_each : ∀ m ∈ (Finset.univ : Finset (Fin N)),
        DifferentiableAt ℝ (fun ξ ↦ deriv H (ξ - steadyPosition Λ N m) * xbar m t)
          (steadyPosition Λ N n) :=
      fun m _ ↦ ((hH2 _).comp _ (differentiableAt_id.sub_const _)).mul_const _
    rw [hfun, deriv.neg, deriv_sum hd_each]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcomp : (fun ξ ↦ deriv H (ξ - steadyPosition Λ N m)) =
        deriv H ∘ (fun ξ ↦ id ξ - steadyPosition Λ N m) := rfl
    rw [deriv_mul_const_field, hcomp,
      deriv_comp (steadyPosition Λ N n) (hH2 _) (differentiableAt_id.sub_const _)]
    simp [iteratedDeriv_succ]
  constructor
  · rintro ⟨hode, _⟩ n t
    have h1 := hode n t
    rw [hgrad n t, iteratedDeriv_steadyWaveField Λ ν N 2 hdiffH] at h1
    rw [linearOperator_def, h1, neg_add, neg_neg, Finset.mul_sum, Finset.mul_sum]
    have hadd_sum :
        (∑ m : Fin N, iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) * xbar m t) +
          -(∑ m : Fin N, x n t * ((1 / ν) *
            iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m))) +
          ∑ m : Fin N, (x n t / ν - xbar m t) *
            iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) =
        ∑ m : Fin N,
          ((iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) * xbar m t +
            -(x n t *
              ((1 / ν) * iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m)))) +
            (x n t / ν - xbar m t) *
              iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m)) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [hadd_sum]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    simp only [div_eq_mul_inv]; ring
  · intro hlin
    refine ⟨fun n t ↦ ?_, fun ξ t ↦ particularPerturbedWave_solves_pde haux hdiff ξ t⟩
    have h1 := hlin n t
    rw [linearOperator_def] at h1
    rw [hgrad n t, iteratedDeriv_steadyWaveField Λ ν N 2 hdiffH, neg_add, neg_neg]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    have hsum :
        ∑ m : Fin N,
          (iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) * xbar m t +
            -(x n t * ((1 / ν) *
              iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m)))) =
        -∑ m : Fin N, (x n t / ν - xbar m t) *
          iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [div_eq_mul_inv]; ring
    rw [hsum]; linarith

/-- Any differentiable homogeneous wave perturbation solving $\partial_t h + \nu h = 0$ decays
exponentially as $h(\xi, t) = h(\xi, 0) e^{-\nu t}$ (Section 3). -/
theorem homogeneousWave_eq_mul_exp (ν : ℝ) (h_hom : ℝ → ℝ → ℝ) (ξ : ℝ)
    (hdiff : ∀ t, DifferentiableAt ℝ (fun τ ↦ h_hom ξ τ) t)
    (hhom : ∀ t, deriv (fun τ ↦ h_hom ξ τ) t + ν * h_hom ξ t = 0) (t : ℝ) :
    h_hom ξ t = h_hom ξ 0 * Real.exp (-ν * t) := by
  let g : ℝ → ℝ := fun τ ↦ h_hom ξ τ * Real.exp (ν * τ)
  have hg_diff : Differentiable ℝ g := fun τ ↦
    (hdiff τ).mul
      (Real.differentiable_exp.differentiableAt.comp τ (differentiableAt_id.const_mul ν))
  have hg_deriv : ∀ τ, deriv g τ = 0 := by
    intro τ
    have hd1 : HasDerivAt (fun s ↦ h_hom ξ s) (deriv (fun s ↦ h_hom ξ s) τ) τ :=
      (hdiff τ).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ Real.exp (ν * s)) (Real.exp (ν * τ) * (ν * 1)) τ :=
      (Real.hasDerivAt_exp (ν * τ)).comp τ ((hasDerivAt_id τ).const_mul ν)
    have hmul : HasDerivAt g
        (deriv (fun s ↦ h_hom ξ s) τ * Real.exp (ν * τ) +
          h_hom ξ τ * (Real.exp (ν * τ) * (ν * 1))) τ := hd1.mul hd2
    rw [hmul.deriv]
    have h0 := hhom τ
    linear_combination Real.exp (ν * τ) * h0
  have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv t 0
  dsimp [g] at hconst
  simp only [mul_zero, Real.exp_zero, mul_one] at hconst
  calc
    h_hom ξ t = (h_hom ξ t * Real.exp (ν * t)) * Real.exp (-ν * t) := by
      rw [mul_assoc, ← Real.exp_add, show ν * t + -ν * t = 0 by ring, Real.exp_zero, mul_one]
    _ = h_hom ξ 0 * Real.exp (-ν * t) := by rw [hconst]

/-! ### 2. Normal Modes and Dispersion Relation -/

/-- Linear dispersion function
$\mathcal{D}_k(\lambda; \nu) = \lambda^2 + \lambda + c_0/\nu - c_k/(\lambda + \nu)$
(Section 3). -/
noncomputable def dispersionFn (c₀ c_k ν : ℝ) (lam : ℂ) : ℂ :=
  lam ^ 2 + lam + ((c₀ / ν : ℝ) : ℂ) - (c_k : ℂ) / (lam + (ν : ℂ))

theorem dispersionFn_def (c₀ c_k ν : ℝ) (lam : ℂ) :
    dispersionFn c₀ c_k ν lam =
      lam ^ 2 + lam + ((c₀ / ν : ℝ) : ℂ) - (c_k : ℂ) / (lam + (ν : ℂ)) := by
  unfold dispersionFn; rfl

/-- Real cubic dispersion polynomial
$M \lambda^3 + (M + 1)\lambda^2 + (c_0 M^2 + 1)\lambda + M(c_0 - c_k)$ (Eq. (14)). -/
noncomputable def realDispersionPoly (c₀ c_k M : ℝ) : Polynomial ℝ :=
  C M * X ^ 3 + C (M + 1) * X ^ 2 + C (c₀ * M ^ 2 + 1) * X + C (M * (c₀ - c_k))

theorem realDispersionPoly_def (c₀ c_k M : ℝ) :
    realDispersionPoly c₀ c_k M =
      C M * X ^ 3 + C (M + 1) * X ^ 2 + C (c₀ * M ^ 2 + 1) * X + C (M * (c₀ - c_k)) := by
  unfold realDispersionPoly; rfl

theorem eval_realDispersionPoly (c₀ c_k M x : ℝ) :
    (realDispersionPoly c₀ c_k M).eval x =
      M * x ^ 3 + (M + 1) * x ^ 2 + (c₀ * M ^ 2 + 1) * x + M * (c₀ - c_k) := by
  rw [realDispersionPoly_def]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]

/-- Complex cubic dispersion polynomial
$M \lambda^3 + (M + 1)\lambda^2 + (c_0 M^2 + 1)\lambda + M(c_0 - c_k)$ (Eq. (14)). -/
noncomputable def dispersionPoly (c₀ c_k M : ℝ) : Polynomial ℂ :=
  C (M : ℂ) * X ^ 3 + C ((M + 1 : ℝ) : ℂ) * X ^ 2 + C ((c₀ * M ^ 2 + 1 : ℝ) : ℂ) * X +
    C ((M * (c₀ - c_k) : ℝ) : ℂ)

theorem dispersionPoly_def (c₀ c_k M : ℝ) :
    dispersionPoly c₀ c_k M =
      C (M : ℂ) * X ^ 3 + C ((M + 1 : ℝ) : ℂ) * X ^ 2 + C ((c₀ * M ^ 2 + 1 : ℝ) : ℂ) * X +
        C ((M * (c₀ - c_k) : ℝ) : ℂ) := by
  unfold dispersionPoly; rfl

theorem aeval_dispersionPoly (c₀ c_k M : ℝ) (lam : ℂ) :
    aeval lam (dispersionPoly c₀ c_k M) =
      (M : ℂ) * lam ^ 3 + ((M + 1 : ℝ) : ℂ) * lam ^ 2 +
        ((c₀ * M ^ 2 + 1 : ℝ) : ℂ) * lam + ((M * (c₀ - c_k) : ℝ) : ℂ) := by
  rw [dispersionPoly_def]
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- Equivalence between $\mathcal{D}_k(\lambda; 1/M) = 0$ and Eq. (14) for
$M > 0$ and $\lambda \ne -1/M$. -/
theorem dispersionFn_eq_zero_iff_aeval_dispersionPoly_eq_zero {c₀ c_k M : ℝ} (hM : 0 < M)
    {lam : ℂ} (hlam : lam ≠ -((1 / M : ℝ) : ℂ)) :
    dispersionFn c₀ c_k (1 / M) lam = 0 ↔ aeval lam (dispersionPoly c₀ c_k M) = 0 := by
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  have hdiv : ((1 / M : ℝ) : ℂ) = (M : ℂ)⁻¹ := by push_cast; ring
  have hden : lam + (M : ℂ)⁻¹ ≠ 0 := by
    rw [← hdiv]
    exact fun h0 ↦ hlam (eq_neg_of_add_eq_zero_left h0)
  have hprod_ne : (M : ℂ) * (lam + (M : ℂ)⁻¹) ≠ 0 := mul_ne_zero hMC hden
  have hmul_den : (M : ℂ) * (lam + (M : ℂ)⁻¹) = (M : ℂ) * lam + 1 := by
    rw [mul_add, mul_inv_cancel₀ hMC]
  have hident :
      (M : ℂ) * (lam + (M : ℂ)⁻¹) * dispersionFn c₀ c_k (1 / M) lam =
        aeval lam (dispersionPoly c₀ c_k M) := by
    rw [dispersionFn_def, aeval_dispersionPoly, hdiv]
    have hcoeff : ((c₀ / (1 / M) : ℝ) : ℂ) = (c₀ : ℂ) * (M : ℂ) := by push_cast; simp
    rw [hcoeff]
    calc
      (M : ℂ) * (lam + (M : ℂ)⁻¹) *
          (lam ^ 2 + lam + (c₀ : ℂ) * (M : ℂ) - (c_k : ℂ) / (lam + (M : ℂ)⁻¹))
          = ((M : ℂ) * (lam + (M : ℂ)⁻¹)) * (lam ^ 2 + lam + (c₀ : ℂ) * (M : ℂ)) -
              (M : ℂ) * ((lam + (M : ℂ)⁻¹) * ((c_k : ℂ) / (lam + (M : ℂ)⁻¹))) := by ring
      _ = ((M : ℂ) * lam + 1) * (lam ^ 2 + lam + (c₀ : ℂ) * (M : ℂ)) - (M : ℂ) * (c_k : ℂ) := by
            rw [hmul_den, mul_div_cancel₀ _ hden]
      _ = (M : ℂ) * lam ^ 3 + ((M + 1 : ℝ) : ℂ) * lam ^ 2 +
            ((c₀ * M ^ 2 + 1 : ℝ) : ℂ) * lam + ((M * (c₀ - c_k) : ℝ) : ℂ) := by
            push_cast; ring
  rw [← hident, mul_eq_zero, or_iff_right hprod_ne]

/-- Complex normal-mode displacement $A \exp(\mathrm{i} k (n + 1) \alpha + \lambda t)$
(Eq. (12)). -/
noncomputable def complexNormalMode (A : ℂ) (N k : ℕ) (lam : ℂ) (n : Fin N) (t : ℝ) : ℂ :=
  A * Complex.exp (Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ) +
    lam * (t : ℂ))

theorem complexNormalMode_def (A : ℂ) (N k : ℕ) (lam : ℂ) (n : Fin N) (t : ℝ) :
    complexNormalMode A N k lam n t =
      A * Complex.exp (Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ) +
        lam * (t : ℂ)) := by
  unfold complexNormalMode; rfl

/-- Real normal-mode displacement $\mathrm{Re}(A \exp(\mathrm{i} k (n + 1) \alpha + \lambda t))$
(Eq. (12)). -/
noncomputable def realNormalMode (A : ℂ) (N k : ℕ) (lam : ℂ) (n : Fin N) (t : ℝ) : ℝ :=
  (complexNormalMode A N k lam n t).re

theorem realNormalMode_def (A : ℂ) (N k : ℕ) (lam : ℂ) (n : Fin N) (t : ℝ) :
    realNormalMode A N k lam n t = (complexNormalMode A N k lam n t).re := by
  unfold realNormalMode; rfl

private lemma hasDerivAt_complexNormalMode (A : ℂ) (N k : ℕ) (lam : ℂ) (n : Fin N) (t : ℝ) :
    HasDerivAt (complexNormalMode A N k lam n) (lam * complexNormalMode A N k lam n t) t := by
  have harg : HasDerivAt
      (fun s : ℝ ↦ Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ) +
        lam * (s : ℂ)) (lam * 1) t :=
    (Complex.ofRealCLM.hasDerivAt.const_mul lam).const_add _
  have hexp : HasDerivAt
      (fun s : ℝ ↦ Complex.exp
        (Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ) + lam * (s : ℂ)))
      (Complex.exp
        (Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ) + lam * (t : ℂ)) *
        (lam * 1)) t :=
    (Complex.hasDerivAt_exp _).comp t harg
  have hmul := hexp.const_mul A
  have hfn : (fun s : ℝ ↦
      A * Complex.exp (Complex.I * (k : ℂ) * ((n.1 + 1 : ℕ) : ℂ) * (angularSpacing N : ℂ) +
        lam * (s : ℂ))) = complexNormalMode A N k lam n := by
    ext s; exact (complexNormalMode_def A N k lam n s).symm
  rw [hfn] at hmul
  convert hmul using 1
  rw [complexNormalMode_def]; ring

private lemma deriv_realNormalMode (A : ℂ) (N k : ℕ) (lam : ℂ) (n : Fin N) (t : ℝ) :
    deriv (realNormalMode A N k lam n) t = (lam * complexNormalMode A N k lam n t).re := by
  have hd : HasDerivAt (realNormalMode A N k lam n) (lam * complexNormalMode A N k lam n t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_complexNormalMode A N k lam n t)
  exact hd.deriv

private lemma secondDeriv_realNormalMode (A : ℂ) (N k : ℕ) (lam : ℂ) (n : Fin N) (t : ℝ) :
    deriv (deriv (realNormalMode A N k lam n)) t =
      (lam ^ 2 * complexNormalMode A N k lam n t).re := by
  have hfun : deriv (realNormalMode A N k lam n) = realNormalMode (lam * A) N k lam n := by
    ext s
    rw [deriv_realNormalMode, realNormalMode_def, complexNormalMode_def, complexNormalMode_def]
    ring_nf
  rw [hfun, deriv_realNormalMode, complexNormalMode_def, complexNormalMode_def]; ring_nf

/-- The real normal mode $\overline{x}_n(t)$ solves Eq. (9) for $x_n(t)$ (Eq. (12)). -/
theorem realNormalMode_satisfiesAuxODE {ν : ℝ} {lam : ℂ} (hlam : lam + (ν : ℂ) ≠ 0)
    (A : ℂ) (N k : ℕ) :
    SatisfiesAuxODE ν (realNormalMode A N k lam)
      (realNormalMode (A / (lam + (ν : ℂ))) N k lam) := by
  intro n t
  rw [deriv_realNormalMode, realNormalMode_def, realNormalMode_def]
  have hre : (lam * complexNormalMode (A / (lam + (ν : ℂ))) N k lam n t).re +
      ν * (complexNormalMode (A / (lam + (ν : ℂ))) N k lam n t).re =
      ((lam + (ν : ℂ)) * complexNormalMode (A / (lam + (ν : ℂ))) N k lam n t).re := by
    simp [add_mul, Complex.add_re, Complex.mul_re]
  rw [hre]
  congr 1
  rw [complexNormalMode_def, complexNormalMode_def, ← mul_assoc, mul_div_cancel₀ _ hlam]

/-- Complexified normal-mode action of the linear operator Eq. (11):
for an even $\Lambda$-periodic wave kernel $\mathcal{H}$, the complex normal mode
$z_n(t) = A\exp(\mathrm{i}k(n+1)\alpha + \lambda t)$ yields
$\mathcal{D}_k(\lambda; \nu) z_n(t)$ (Eq. (12)). -/
theorem complexMode_linearOperator_eq {ν Λ : ℝ} (hΛ : Λ ≠ 0) {H : ℝ → ℝ}
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k : ℕ) (lam : ℂ)
    (A : ℂ) (n : Fin N) (t : ℝ) :
    lam ^ 2 * complexNormalMode A N k lam n t + lam * complexNormalMode A N k lam n t +
        ∑ m : Fin N,
          (complexNormalMode A N k lam n t / (ν : ℂ) -
            complexNormalMode (A / (lam + (ν : ℂ))) N k lam m t) *
            ((iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) : ℝ) : ℂ) =
      dispersionFn (dctCoeff H Λ N 0) (dctCoeff H Λ N k) ν lam *
        complexNormalMode A N k lam n t := by
  have hpos : ∀ j : Fin N, steadyPosition Λ N j = ((j.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N :=
    steadyPosition_def Λ N
  have hsum0 :
      ∑ m : Fin N,
        ((iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) : ℝ) : ℂ) =
      (dctCoeff H Λ N 0 : ℂ) := by
    have h0 := congrArg Complex.ofReal (sum_secondDeriv_shift_eq_dctCoeff_zero hper hN n)
    rw [Complex.ofReal_sum] at h0
    simpa only [hpos] using h0
  have hsumk :
      ∑ m : Fin N,
        complexNormalMode (A / (lam + (ν : ℂ))) N k lam m t *
          ((iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) : ℝ) : ℂ) =
      ((dctCoeff H Λ N k : ℂ) / (lam + (ν : ℂ))) * complexNormalMode A N k lam n t := by
    have hk := sum_secondDeriv_mul_cexp_eq_dctCoeff hΛ heven hper hN k n
    have hfac : ∀ m : Fin N,
        complexNormalMode (A / (lam + (ν : ℂ))) N k lam m t *
          ((iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) : ℝ) : ℂ) =
        ((A / (lam + (ν : ℂ))) * Complex.exp (lam * (t : ℂ))) *
          (((iteratedDeriv 2 H (((n.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N -
            ((m.1 + 1 : ℕ) : ℝ) * latticeSpacing Λ N) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * ((m.1 + 1 : ℕ) : ℂ) *
              (angularSpacing N : ℂ))) := by
      intro m; rw [complexNormalMode_def, Complex.exp_add, hpos n, hpos m]; ring
    simp_rw [hfac, ← Finset.mul_sum, hk]
    rw [complexNormalMode_def, Complex.exp_add]; ring
  have hsplit :
      ∑ m : Fin N,
        (complexNormalMode A N k lam n t / (ν : ℂ) -
          complexNormalMode (A / (lam + (ν : ℂ))) N k lam m t) *
          ((iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) : ℝ) : ℂ) =
      (complexNormalMode A N k lam n t / (ν : ℂ)) *
        (∑ m : Fin N,
          ((iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) : ℝ) : ℂ)) -
      ∑ m : Fin N,
        complexNormalMode (A / (lam + (ν : ℂ))) N k lam m t *
          ((iteratedDeriv 2 H (steadyPosition Λ N n - steadyPosition Λ N m) : ℝ) : ℂ) := by
    simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsplit, hsum0, hsumk, dispersionFn_def]; push_cast; ring

/-- Action of the real linear operator Eq. (11) on a real normal mode (Eq. (12)). -/
theorem realNormalMode_linearOperator_eq {ν Λ : ℝ} (hΛ : Λ ≠ 0) {H : ℝ → ℝ}
    (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k : ℕ) (lam : ℂ)
    (A : ℂ) (n : Fin N) (t : ℝ) :
    linearOperator ν Λ H (realNormalMode A N k lam)
        (realNormalMode (A / (lam + (ν : ℂ))) N k lam) n t =
      (dispersionFn (dctCoeff H Λ N 0) (dctCoeff H Λ N k) ν lam *
        complexNormalMode A N k lam n t).re := by
  rw [linearOperator_def, secondDeriv_realNormalMode, deriv_realNormalMode,
    ← complexMode_linearOperator_eq hΛ heven hper hN k lam A n t]
  simp only [Complex.add_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [realNormalMode_def, realNormalMode_def]
  have hdiv : (complexNormalMode A N k lam n t / (ν : ℂ)).re =
      (complexNormalMode A N k lam n t).re / ν := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.sub_re, hdiv]

/-- When $\mathcal{D}_k(\lambda; \nu) = 0$, the real normal mode solves both Eq. (9)
and $\mathcal{L}_n(\mathbf{x}) = 0$ (Eqs. (11)–(12)). -/
theorem realNormalMode_isReducedSolution_of_dispersionFn_eq_zero {ν Λ : ℝ} (hΛ : Λ ≠ 0)
    {H : ℝ → ℝ} (heven : Function.Even H) (hper : ∀ x, H (x + Λ) = H x)
    {N : ℕ} (hN : N ≠ 0) (k : ℕ) {lam : ℂ} (hlam : lam + (ν : ℂ) ≠ 0)
    (hdisp : dispersionFn (dctCoeff H Λ N 0) (dctCoeff H Λ N k) ν lam = 0) (A : ℂ) :
    SatisfiesAuxODE ν (realNormalMode A N k lam)
        (realNormalMode (A / (lam + (ν : ℂ))) N k lam) ∧
      ∀ n t, linearOperator ν Λ H (realNormalMode A N k lam)
        (realNormalMode (A / (lam + (ν : ℂ))) N k lam) n t = 0 := by
  refine ⟨realNormalMode_satisfiesAuxODE hlam A N k, fun n t ↦ ?_⟩
  rw [realNormalMode_linearOperator_eq hΛ heven hper hN k lam A n t, hdisp, zero_mul,
    Complex.zero_re]

/-- Rotational invariance mode: whenever $c_k = c_0$ (in particular at $k = 0$), $\lambda = 0$ is
a root of the dispersion polynomial Eq. (14). -/
theorem dispersionPoly_zero_mode_root {c₀ c_k : ℝ} (hc : c_k = c₀) (M : ℝ) :
    aeval (0 : ℂ) (dispersionPoly c₀ c_k M) = 0 := by
  rw [aeval_dispersionPoly, hc]; simp

/-! ### 3. Onset of Collective Walking (Section 3.2) -/

/-- Quadratic dispersion factor for the translational ($c_k = c_0$) mode
$M \lambda^2 + (M + 1)\lambda + (c_0 M^2 + 1)$ (Eq. (18)). -/
noncomputable def walkingQuadratic (c₀ M : ℝ) : Polynomial ℝ :=
  C M * X ^ 2 + C (M + 1) * X + C (c₀ * M ^ 2 + 1)

theorem walkingQuadratic_def (c₀ M : ℝ) :
    walkingQuadratic c₀ M =
      C M * X ^ 2 + C (M + 1) * X + C (c₀ * M ^ 2 + 1) := by
  unfold walkingQuadratic; rfl

theorem eval_walkingQuadratic (c₀ M x : ℝ) :
    (walkingQuadratic c₀ M).eval x = M * x ^ 2 + (M + 1) * x + (c₀ * M ^ 2 + 1) := by
  rw [walkingQuadratic_def]; simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]

theorem aeval_walkingQuadratic (c₀ M : ℝ) (lam : ℂ) :
    aeval lam (walkingQuadratic c₀ M) =
      (M : ℂ) * lam ^ 2 + ((M + 1 : ℝ) : ℂ) * lam + ((c₀ * M ^ 2 + 1 : ℝ) : ℂ) := by
  rw [walkingQuadratic_def]
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
  push_cast; ring

/-- When $c_k = c_0$, the cubic dispersion polynomial Eq. (14) factorises as
$\lambda \cdot (M\lambda^2 + (M+1)\lambda + (c_0 M^2 + 1))$ (Eq. (18)). -/
theorem dispersionPoly_eq_X_mul_walkingQuadratic {c₀ c_k : ℝ} (hc : c_k = c₀) (M : ℝ) :
    realDispersionPoly c₀ c_k M = X * walkingQuadratic c₀ M := by
  rw [realDispersionPoly_def, walkingQuadratic_def, hc]
  simp only [sub_self, mul_zero, map_zero, add_zero]; ring

/-- **Collective walking pitchfork threshold (Section 3.2)**: when $c_0 < 0$ and $M > 0$:
1. The discriminant $(M + 1)^2 - 4M(c_0 M^2 + 1)$ is strictly positive and every complex root of
   `walkingQuadratic c₀ M` is real.
2. For $0 < M < 1/\sqrt{-c_0}$, every real root of `walkingQuadratic c₀ M` is strictly negative.
3. At $M = 1/\sqrt{-c_0}$, $0$ is a root of `walkingQuadratic c₀ M` (and a double root of
   `realDispersionPoly c₀ c₀ M`).
4. For $M > 1/\sqrt{-c_0}$, `walkingQuadratic c₀ M` admits a strictly positive real root. -/
theorem collectiveWalking_bifurcation_of_c0_neg {c₀ : ℝ} (hc₀ : c₀ < 0) :
    (∀ M > 0,
      0 < (M + 1) ^ 2 - 4 * M * (c₀ * M ^ 2 + 1) ∧
      ∀ lam : ℂ, aeval lam (walkingQuadratic c₀ M) = 0 → lam.im = 0) ∧
    (∀ M > 0, M < 1 / Real.sqrt (-c₀) →
      ∀ r : ℝ, (walkingQuadratic c₀ M).eval r = 0 → r < 0) ∧
    (let M_c := 1 / Real.sqrt (-c₀);
      (walkingQuadratic c₀ M_c).eval 0 = 0 ∧
      X ^ 2 ∣ realDispersionPoly c₀ c₀ M_c) ∧
    (∀ M > 1 / Real.sqrt (-c₀),
      ∃ r : ℝ, 0 < r ∧ (walkingQuadratic c₀ M).eval r = 0) := by
  have hneg_pos : 0 < -c₀ := neg_pos.mpr hc₀
  have hsqrt_pos : 0 < Real.sqrt (-c₀) := Real.sqrt_pos.mpr hneg_pos
  have hsqrt_sq : Real.sqrt (-c₀) ^ 2 = -c₀ := Real.sq_sqrt hneg_pos.le
  have hdisc : ∀ M > 0, 0 < (M + 1) ^ 2 - 4 * M * (c₀ * M ^ 2 + 1) := by
    intro M hM
    have hrew : (M + 1) ^ 2 - 4 * M * (c₀ * M ^ 2 + 1) = (M - 1) ^ 2 + 4 * (-c₀) * M ^ 3 := by
      ring
    rw [hrew]
    have hsq1 : 0 ≤ (M - 1) ^ 2 := sq_nonneg (M - 1)
    have hpos3 : 0 < 4 * (-c₀) * M ^ 3 := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hM
    refine ⟨hdisc M hM, fun lam hlam ↦ ?_⟩
    set Δ : ℝ := (M + 1) ^ 2 - 4 * M * (c₀ * M ^ 2 + 1)
    have hΔ : 0 < Δ := hdisc M hM
    rw [aeval_walkingQuadratic] at hlam
    have hsq : (2 * (M : ℂ) * lam + ((M + 1 : ℝ) : ℂ)) ^ 2 =
        ((Real.sqrt Δ : ℝ) : ℂ) ^ 2 := by
      calc
        (2 * (M : ℂ) * lam + ((M + 1 : ℝ) : ℂ)) ^ 2
            = 4 * (M : ℂ) *
                ((M : ℂ) * lam ^ 2 + ((M + 1 : ℝ) : ℂ) * lam +
                  ((c₀ * M ^ 2 + 1 : ℝ) : ℂ)) +
              (((M + 1) ^ 2 - 4 * M * (c₀ * M ^ 2 + 1) : ℝ) : ℂ) := by push_cast; ring
        _ = (Δ : ℂ) := by rw [hlam]; simp [Δ]
        _ = ((Real.sqrt Δ : ℝ) : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt hΔ.le]
    rw [sq_eq_sq_iff_eq_or_eq_neg] at hsq
    have hMC : (2 * (M : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hM.ne')
    rcases hsq with hplus | hminus
    · have hlam_eq : lam = (((-(M + 1) + Real.sqrt Δ) / (2 * M) : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hMC
        calc
          2 * (M : ℂ) * lam = (2 * (M : ℂ) * lam + ((M + 1 : ℝ) : ℂ)) - ((M + 1 : ℝ) : ℂ) := by
            ring
          _ = ((Real.sqrt Δ : ℝ) : ℂ) - ((M + 1 : ℝ) : ℂ) := by rw [hplus]
          _ = 2 * (M : ℂ) * (((-(M + 1) + Real.sqrt Δ) / (2 * M) : ℝ) : ℂ) := by
            push_cast; rw [mul_div_cancel₀ _ hMC]; ring
      rw [hlam_eq, Complex.ofReal_im]
    · have hlam_eq : lam = (((-(M + 1) - Real.sqrt Δ) / (2 * M) : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hMC
        calc
          2 * (M : ℂ) * lam = (2 * (M : ℂ) * lam + ((M + 1 : ℝ) : ℂ)) - ((M + 1 : ℝ) : ℂ) := by
            ring
          _ = -((Real.sqrt Δ : ℝ) : ℂ) - ((M + 1 : ℝ) : ℂ) := by rw [hminus]
          _ = 2 * (M : ℂ) * (((-(M + 1) - Real.sqrt Δ) / (2 * M) : ℝ) : ℂ) := by
            push_cast; rw [mul_div_cancel₀ _ hMC]; ring
      rw [hlam_eq, Complex.ofReal_im]
  · intro M hM hM_lt r hr
    have hM_mul : M * Real.sqrt (-c₀) < 1 := (lt_div_iff₀ hsqrt_pos).mp hM_lt
    have hM_sq : (M * Real.sqrt (-c₀)) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hM_mul (by positivity) (by norm_num)
    have hc₀M : 0 < c₀ * M ^ 2 + 1 := by
      have : (M * Real.sqrt (-c₀)) ^ 2 = -c₀ * M ^ 2 := by rw [mul_pow, hsqrt_sq]; ring
      linarith
    rw [eval_walkingQuadratic] at hr
    by_contra hnonneg
    push Not at hnonneg
    have : 0 ≤ M * r ^ 2 + (M + 1) * r := by positivity
    linarith
  · dsimp only
    have hc₀_crit : c₀ * (1 / Real.sqrt (-c₀)) ^ 2 + 1 = 0 := by
      rw [one_div, inv_pow, hsqrt_sq]; field_simp [hneg_pos.ne']; rw [div_self hc₀.ne]; ring
    refine ⟨by rw [eval_walkingQuadratic]; linarith, ?_⟩
    rw [dispersionPoly_eq_X_mul_walkingQuadratic rfl, walkingQuadratic_def, hc₀_crit,
      map_zero, add_zero]
    exact ⟨C (1 / Real.sqrt (-c₀)) * X + C (1 / Real.sqrt (-c₀) + 1), by ring⟩
  · intro M hM_gt
    have hM : 0 < M := lt_trans (one_div_pos.mpr hsqrt_pos) hM_gt
    have hM_mul : 1 < M * Real.sqrt (-c₀) := (div_lt_iff₀ hsqrt_pos).mp hM_gt
    have hM_sq : 1 ^ 2 < (M * Real.sqrt (-c₀)) ^ 2 :=
      pow_lt_pow_left₀ hM_mul (by norm_num) (by norm_num)
    have hc₀M : c₀ * M ^ 2 + 1 < 0 := by
      have : (M * Real.sqrt (-c₀)) ^ 2 = -c₀ * M ^ 2 := by rw [mul_pow, hsqrt_sq]; ring
      linarith
    set Δ : ℝ := (M + 1) ^ 2 - 4 * M * (c₀ * M ^ 2 + 1)
    have hΔ_gt : (M + 1) ^ 2 < Δ := by dsimp [Δ]; nlinarith
    have hΔ_pos : 0 < Δ := lt_trans (sq_pos_of_pos (by linarith)) hΔ_gt
    have hsqrt_gt : M + 1 < Real.sqrt Δ := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ M + 1)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ_gt
    refine ⟨(-(M + 1) + Real.sqrt Δ) / (2 * M), div_pos (by linarith) (by linarith), ?_⟩
    rw [eval_walkingQuadratic]
    have hsq_Δ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
    have h2M : 2 * M ≠ 0 := by linarith
    field_simp [h2M]
    calc
      (-(M + 1) + Real.sqrt Δ) * (-(M + 1) + Real.sqrt Δ + (M + 1) * 2) +
          M * 2 ^ 2 * (M ^ 2 * c₀ + 1)
          = Real.sqrt Δ ^ 2 - Δ := by dsimp [Δ]; ring
      _ = M * 2 ^ 2 * 0 := by rw [hsq_Δ, sub_self, mul_zero]

private lemma re_neg_of_quadratic_root {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {lam : ℂ}
    (h : lam ^ 2 + (b : ℂ) * lam + (c : ℂ) = 0) : lam.re < 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    sub_zero, add_zero, zero_mul] at hre him
  by_cases hy : lam.im = 0
  · rw [hy] at hre; nlinarith [sq_nonneg lam.re]
  · have hfac : (2 * lam.re + b) * lam.im = 0 := by linarith
    have h0 := (mul_eq_zero.mp hfac).resolve_right hy
    linarith

private lemma re_neg_of_cubic_root {a₁ a₂ a₃ : ℝ} (ha₁ : 0 < a₁) (ha₃ : 0 < a₃)
    (hrouth : a₃ < a₁ * a₂) {lam : ℂ}
    (h : lam ^ 3 + (a₁ : ℂ) * lam ^ 2 + (a₂ : ℂ) * lam + (a₃ : ℂ) = 0) : lam.re < 0 := by
  have ha₂ : 0 < a₂ := by nlinarith
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [pow_succ, pow_zero, one_mul, Complex.zero_re, Complex.zero_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero, zero_mul] at hre him
  set x := lam.re
  set y := lam.im
  by_cases hy : y = 0
  · rw [hy] at hre
    by_contra hx
    push Not at hx
    have h1 : 0 ≤ x * x * x := by positivity
    have h2 : 0 ≤ a₁ * (x * x) := by positivity
    have h3 : 0 ≤ a₂ * x := by positivity
    linarith
  · have him_fac : y * (3 * x ^ 2 - y ^ 2 + 2 * a₁ * x + a₂) = 0 := by linarith
    have hy2 : y ^ 2 = 3 * x ^ 2 + 2 * a₁ * x + a₂ := by
      linarith [(mul_eq_zero.mp him_fac).resolve_left hy]
    have hpoly : 8 * x ^ 3 + 8 * a₁ * x ^ 2 + 2 * (a₁ ^ 2 + a₂) * x = a₃ - a₁ * a₂ := by
      linear_combination -hre - (3 * x + a₁) * hy2
    by_contra hx
    push Not at hx
    have h1 : 0 ≤ 8 * x ^ 3 := by positivity
    have h2 : 0 ≤ 8 * a₁ * x ^ 2 := by positivity
    have h3 : 0 ≤ 2 * (a₁ ^ 2 + a₂) * x := by positivity
    linarith

/-- **Trough stability (Section 3.2)**: when $c_0 \ge 0$ and $M > 0$, every complex root of
`walkingQuadratic c₀ M` has strictly negative real part ($\mathrm{Re}(\lambda) < 0$). -/
theorem collectiveWalking_stable_of_c0_nonneg {c₀ : ℝ} (hc₀ : 0 ≤ c₀) {M : ℝ} (hM : 0 < M)
    {lam : ℂ} (hlam : aeval lam (walkingQuadratic c₀ M) = 0) :
    lam.re < 0 := by
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  rw [aeval_walkingQuadratic] at hlam
  have hmonic :
      lam ^ 2 + (((M + 1) / M : ℝ) : ℂ) * lam + (((c₀ * M ^ 2 + 1) / M : ℝ) : ℂ) = 0 := by
    apply mul_left_cancel₀ hMC
    push_cast
    calc
      (M : ℂ) * (lam ^ 2 + ((M : ℂ) + 1) / (M : ℂ) * lam +
          ((c₀ : ℂ) * (M : ℂ) ^ 2 + 1) / (M : ℂ))
          = (M : ℂ) * lam ^ 2 + ((M : ℂ) + 1) * lam + ((c₀ : ℂ) * (M : ℂ) ^ 2 + 1) := by
            rw [mul_add, mul_add, ← mul_assoc, mul_div_cancel₀ _ hMC, mul_div_cancel₀ _ hMC]
      _ = (M : ℂ) * lam ^ 2 + ((M + 1 : ℝ) : ℂ) * lam + ((c₀ * M ^ 2 + 1 : ℝ) : ℂ) := by
            push_cast; ring
      _ = 0 := hlam
      _ = (M : ℂ) * 0 := (mul_zero _).symm
  exact re_neg_of_quadratic_root (div_pos (by linarith) hM) (div_pos (by positivity) hM) hmonic

/-! ### 4. Oscillatory Instability (Section 3.3) -/

/-- Critical memory cubic polynomial $p(M) = c_0 M^3 + c_k M^2 + M + 1$ whose smallest positive
root determines the oscillatory instability threshold $M_k$ (Section 3.3). -/
noncomputable def hopfMemoryPoly (c₀ c_k : ℝ) : Polynomial ℝ :=
  C c₀ * X ^ 3 + C c_k * X ^ 2 + X + 1

theorem hopfMemoryPoly_def (c₀ c_k : ℝ) :
    hopfMemoryPoly c₀ c_k =
      C c₀ * X ^ 3 + C c_k * X ^ 2 + X + 1 := by
  unfold hopfMemoryPoly; rfl

theorem eval_hopfMemoryPoly (c₀ c_k M : ℝ) :
    (hopfMemoryPoly c₀ c_k).eval M = c₀ * M ^ 3 + c_k * M ^ 2 + M + 1 := by
  rw [hopfMemoryPoly_def]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]

/-- **Hopf frequency and critical memory equations (Eq. (19))**: if
$\lambda = \mathrm{i}\omega_k$ ($\omega_k \ne 0$) is a purely imaginary root of Eq. (14) at
$M_k > 0$, then $\omega_k^2 = c_0 M_k + 1/M_k$, $\omega_k^2 = M_k(c_0 - c_k)/(M_k + 1)$, and
$p(M_k) = c_0 M_k^3 + c_k M_k^2 + M_k + 1 = 0$. -/
theorem hopfFrequencySq_of_purelyImaginary_root {c₀ c_k M_k ω_k : ℝ}
    (hM : 0 < M_k) (hω : ω_k ≠ 0)
    (hroot : aeval (Complex.I * (ω_k : ℂ)) (dispersionPoly c₀ c_k M_k) = 0) :
    ω_k ^ 2 = c₀ * M_k + 1 / M_k ∧
    ω_k ^ 2 = M_k * (c₀ - c_k) / (M_k + 1) ∧
    (hopfMemoryPoly c₀ c_k).eval M_k = 0 := by
  rw [aeval_dispersionPoly] at hroot
  have hI2 : (Complex.I * (ω_k : ℂ)) ^ 2 = -((ω_k ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [Complex.I_sq]
  have hI3 : (Complex.I * (ω_k : ℂ)) ^ 3 = -(((ω_k ^ 3 : ℝ) : ℂ) * Complex.I) := by
    calc
      (Complex.I * (ω_k : ℂ)) ^ 3 = (Complex.I * (ω_k : ℂ)) ^ 2 * (Complex.I * (ω_k : ℂ)) := by
        ring
      _ = -((ω_k ^ 2 : ℝ) : ℂ) * (Complex.I * (ω_k : ℂ)) := by rw [hI2]
      _ = -(((ω_k ^ 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hI3, hI2] at hroot
  have hre := congrArg Complex.re hroot
  have him := congrArg Complex.im hroot
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_sub, neg_zero] at hre him
  have him_inner : -M_k * ω_k ^ 2 + (c₀ * M_k ^ 2 + 1) = 0 :=
    (mul_eq_zero.mp
      (by linear_combination him : ω_k * (-M_k * ω_k ^ 2 + (c₀ * M_k ^ 2 + 1)) = 0)).resolve_left hω
  have hM_ne : M_k ≠ 0 := hM.ne'
  have hM1_ne : M_k + 1 ≠ 0 := by linarith
  have hω1 : ω_k ^ 2 = c₀ * M_k + 1 / M_k := by field_simp [hM_ne]; linarith
  have hω2 : ω_k ^ 2 = M_k * (c₀ - c_k) / (M_k + 1) := by field_simp [hM1_ne]; linarith
  refine ⟨hω1, hω2, ?_⟩
  rw [eval_hopfMemoryPoly]
  have hcomb : c₀ * M_k + 1 / M_k = M_k * (c₀ - c_k) / (M_k + 1) := hω1.symm.trans hω2
  field_simp [hM_ne, hM1_ne] at hcomb
  linarith

/-- Conversely, when $M_k > 0$, $c_k < c_0$, and $p(M_k) = 0$, the quantity
$c_0 M_k + 1/M_k$ is strictly positive and $\lambda = \mathrm{i}\sqrt{c_0 M_k + 1/M_k}$ is a
purely imaginary root of Eq. (14) at $M = M_k$ (Section 3.3). -/
theorem purelyImaginary_root_of_hopfMemoryPoly {c₀ c_k M_k : ℝ}
    (hM : 0 < M_k) (hck : c_k < c₀) (hp : (hopfMemoryPoly c₀ c_k).eval M_k = 0) :
    0 < c₀ * M_k + 1 / M_k ∧
    aeval (Complex.I * (Real.sqrt (c₀ * M_k + 1 / M_k) : ℂ)) (dispersionPoly c₀ c_k M_k) = 0 := by
  rw [eval_hopfMemoryPoly] at hp
  have hM_ne : M_k ≠ 0 := hM.ne'
  have hM1_pos : 0 < M_k + 1 := by linarith
  have hprod : (c₀ * M_k ^ 2 + 1) * (M_k + 1) = M_k ^ 2 * (c₀ - c_k) := by linear_combination hp
  have hnum_pos : 0 < c₀ * M_k ^ 2 + 1 := by
    have : 0 < M_k ^ 2 * (c₀ - c_k) := mul_pos (sq_pos_of_pos hM) (sub_pos.mpr hck)
    nlinarith
  have hωsq_pos : 0 < c₀ * M_k + 1 / M_k := by
    rw [show c₀ * M_k + 1 / M_k = (c₀ * M_k ^ 2 + 1) / M_k by field_simp [hM_ne]]
    exact div_pos hnum_pos hM
  refine ⟨hωsq_pos, ?_⟩
  set ω_k : ℝ := Real.sqrt (c₀ * M_k + 1 / M_k)
  have hω_sq : ω_k ^ 2 = c₀ * M_k + 1 / M_k := Real.sq_sqrt hωsq_pos.le
  rw [aeval_dispersionPoly]
  have hI2 : (Complex.I * (ω_k : ℂ)) ^ 2 = -((ω_k ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [Complex.I_sq]
  have hI3 : (Complex.I * (ω_k : ℂ)) ^ 3 = -(((ω_k ^ 3 : ℝ) : ℂ) * Complex.I) := by
    calc
      (Complex.I * (ω_k : ℂ)) ^ 3 = (Complex.I * (ω_k : ℂ)) ^ 2 * (Complex.I * (ω_k : ℂ)) := by
        ring
      _ = -((ω_k ^ 2 : ℝ) : ℂ) * (Complex.I * (ω_k : ℂ)) := by rw [hI2]
      _ = -(((ω_k ^ 3 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hI3, hI2]
  have hre_zero : -(M_k + 1) * ω_k ^ 2 + M_k * (c₀ - c_k) = 0 := by
    rw [hω_sq]; field_simp [hM_ne]; linarith
  have him_zero : -M_k * ω_k ^ 3 + (c₀ * M_k ^ 2 + 1) * ω_k = 0 := by
    rw [show -M_k * ω_k ^ 3 + (c₀ * M_k ^ 2 + 1) * ω_k =
      ω_k * (-M_k * ω_k ^ 2 + (c₀ * M_k ^ 2 + 1)) by ring, hω_sq]
    have hinner : -M_k * (c₀ * M_k + 1 / M_k) + (c₀ * M_k ^ 2 + 1) = 0 := by
      field_simp [hM_ne]; ring
    rw [hinner, mul_zero]
  apply Complex.ext
  · simp only [Complex.zero_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero]
    linarith
  · simp only [Complex.zero_im, Complex.add_im, Complex.neg_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, add_zero, neg_zero]
    linarith

/-- **Sub-threshold stability (Section 3.3)**: when $c_k < c_0$ and $p(M) > 0$ for all
$M \in (0, M_k)$, every complex root $\lambda$ of Eq. (14) satisfies
$\mathrm{Re}(\lambda) < 0$ for all $M \in (0, M_k)$ (by the cubic Routh–Hurwitz criterion). -/
theorem forall_re_neg_of_lt_hopfThreshold {c₀ c_k M_k : ℝ}
    (hck : c_k < c₀) (hpos : ∀ M, 0 < M → M < M_k → 0 < (hopfMemoryPoly c₀ c_k).eval M)
    {M : ℝ} (hM : 0 < M) (hM_lt : M < M_k)
    {lam : ℂ} (hlam : aeval lam (dispersionPoly c₀ c_k M) = 0) :
    lam.re < 0 := by
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
  rw [aeval_dispersionPoly] at hlam
  set a₁ : ℝ := (M + 1) / M
  set a₂ : ℝ := (c₀ * M ^ 2 + 1) / M
  set a₃ : ℝ := c₀ - c_k
  have hmonic : lam ^ 3 + (a₁ : ℂ) * lam ^ 2 + (a₂ : ℂ) * lam + (a₃ : ℂ) = 0 := by
    apply mul_left_cancel₀ hMC
    dsimp [a₁, a₂, a₃]
    push_cast
    calc
      (M : ℂ) * (lam ^ 3 + ((M : ℂ) + 1) / (M : ℂ) * lam ^ 2 +
          ((c₀ : ℂ) * (M : ℂ) ^ 2 + 1) / (M : ℂ) * lam + ((c₀ : ℂ) - (c_k : ℂ)))
          = (M : ℂ) * lam ^ 3 + ((M : ℂ) + 1) * lam ^ 2 +
              ((c₀ : ℂ) * (M : ℂ) ^ 2 + 1) * lam + (M : ℂ) * ((c₀ : ℂ) - (c_k : ℂ)) := by
            rw [mul_add, mul_add, mul_add, ← mul_assoc, mul_div_cancel₀ _ hMC,
              ← mul_assoc, mul_div_cancel₀ _ hMC]
      _ = (M : ℂ) * lam ^ 3 + ((M + 1 : ℝ) : ℂ) * lam ^ 2 +
            ((c₀ * M ^ 2 + 1 : ℝ) : ℂ) * lam + ((M * (c₀ - c_k) : ℝ) : ℂ) := by
            push_cast; ring
      _ = 0 := hlam
      _ = (M : ℂ) * 0 := (mul_zero _).symm
  have ha₁ : 0 < a₁ := div_pos (by linarith) hM
  have ha₃ : 0 < a₃ := sub_pos.mpr hck
  have hpM : 0 < c₀ * M ^ 3 + c_k * M ^ 2 + M + 1 := by
    simpa only [eval_hopfMemoryPoly] using hpos M hM hM_lt
  have hrouth : a₃ < a₁ * a₂ := by
    dsimp [a₁, a₂, a₃]
    rw [div_mul_div_comm, ← sq, lt_div_iff₀ (sq_pos_of_pos hM)]
    nlinarith
  exact re_neg_of_cubic_root ha₁ ha₃ hrouth hmonic

/-- Boundary witness for Section 3.3 (Eq. (19)): for $c_0 = 1$ and $c_k = -3$, the critical memory
cubic $p(M) = M^3 - 3 M^2 + M + 1$ vanishes at both the physical positive threshold $M_k = 1$ and
the negative real root $1 - \sqrt{2} < 0$, illustrating why positivity $0 < M_k$ is required in
`purelyImaginary_root_of_hopfMemoryPoly`. -/
theorem hopfMemoryPoly_neg_real_root_example :
    (hopfMemoryPoly 1 (-3)).eval 1 = 0 ∧
    1 - Real.sqrt 2 < 0 ∧
    (hopfMemoryPoly 1 (-3)).eval (1 - Real.sqrt 2) = 0 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hgt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by rw [eval_hopfMemoryPoly]; norm_num, by linarith, ?_⟩
  rw [eval_hopfMemoryPoly]
  nlinarith [hsq,
    show (1 - Real.sqrt 2) ^ 3 = 1 - 3 * Real.sqrt 2 + 3 * Real.sqrt 2 ^ 2 -
      Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring,
    show (1 - Real.sqrt 2) ^ 2 = 1 - 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2 by ring]

end Papers.arxiv_2003_02220
