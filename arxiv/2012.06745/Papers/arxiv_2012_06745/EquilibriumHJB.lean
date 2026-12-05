module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yao Xuan, Robert Balkin, Jiequn Han, Ruimeng Hu, Hector D. Ceniceros,
"Optimal Policies for a Pandemic: A Stochastic Game Approach and a Deep Learning Algorithm",
arXiv:2012.06745 (v1), https://arxiv.org/abs/2012.06745v1. Original paper copyright (c) 2020
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2012_06745.CaseStudy
public import Papers.arxiv_2012_06745.Model
public import Papers.arxiv_2012_06745.Transmission

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled HJB System, Optimal Lockdown Policy, and Feynman–Kac PDE Reduction

Formalizes Section 2 (`\eqref{def:H}`, `\eqref{def:HJB}`, lines 287–303), Section 3
(`\eqref{def:HJB-DFP}`, `\eqref{def:alphaast}`, `\eqref{def:PDE-FK}`, lines 309–325), and
Appendix A.2 (, `\eqref{def:alpha-DFP}`, lines 571–616) of
Xuan–Balkin–Han–Hu–Ceniceros (`arXiv:2012.06745v1`):

1. **Hamiltonian and HJB PDE operators** (`seirHamiltonian`, `seirHamiltonianNoHealth`,
   `seirDiffusionGenerator`, `seirHJBResidual`, `seirDecoupledHJBResidual`): full and
   lockdown-only Hamiltonians, closed-form evaluation of
   $\frac{1}{2}\mathrm{Tr}(\Sigma(x)^T \mathrm{Hess}_x V\,\Sigma(x))$, and the coupled and
   fictitious-play decoupled HJB systems.
2. **Exact quadratic decomposition and constrained minimizer** (`dfpDiffMargin`,
   `dfpQuadCoeff`, `dfpLinCoeff`, `dfpConstCoeff`, `seirHamiltonianNoHealth_eq_quadratic`,
   `seirHamiltonianNoHealth_hasDerivAt_ell`, `dfpOptimalLockdown`,
   `dfpOptimalLockdown_isMinOn`, `dfpOptimalLockdown_unique_min`,
   `sInf_seirHamiltonianNoHealth_eq`): proves that for $A = \theta^2 \beta^{nn} s_n i_n
   (\partial_{e_n} V - \partial_{s_n} V) > 0$, the clamped policy `\eqref{def:alpha-DFP}` is the
   unique global minimizer of $H^n$ over $[0, 1]$, together with the value-function
   difference-quotient argument (`partial_e_sub_partial_s_nonneg_of_diff_le`,
   `partial_e_sub_partial_s_pos_of_diff_gap`).
3. **Nonlinear Feynman–Kac PDE reduction** (`dfpFkDrift`, `dfpFkDrift_eq_seirDrift`,
   `seirDiffusionTransposeMul`, `seirDiffusionTransposeMul_eq_sum`, `dfpFkDriver`,
   `dfpFeynmanKacResidual`, `dfpFkDrift_add_driver_eq_hamiltonian`,
   `seirDecoupledHJB_eq_feynmanKacPDE`): derives $\mu^{n,m+1}$, $\Sigma(x)^T \nabla_x V^n$,
   and $g^{n,m+1}$, proving exact equivalence between the decoupled HJB PDE and the
   semilinear Feynman–Kac PDE.
4. **NY-NJ-PA witness** (`nyNjPa_dfpOptimalLockdown_witness`): concrete non-degenerate evaluation
   verifying interior clamping, strict convexity, and HJB–Feynman–Kac equality.

## Main declarations

- `Papers.arxiv_2012_06745.seirHamiltonian`,
  `Papers.arxiv_2012_06745.seirHamiltonianNoHealth`,
  `Papers.arxiv_2012_06745.seirDiffusionGenerator`,
  `Papers.arxiv_2012_06745.seirDiffusionGenerator_eq`,
  `Papers.arxiv_2012_06745.seirHJBResidual`,
  `Papers.arxiv_2012_06745.seirDecoupledHJBResidual`.
- `Papers.arxiv_2012_06745.dfpDiffMargin`, `Papers.arxiv_2012_06745.dfpQuadCoeff`,
  `Papers.arxiv_2012_06745.dfpLinCoeff`, `Papers.arxiv_2012_06745.dfpConstCoeff`,
  `Papers.arxiv_2012_06745.seirHamiltonianNoHealth_eq_quadratic`,
  `Papers.arxiv_2012_06745.seirHamiltonianNoHealth_hasDerivAt_ell`,
  `Papers.arxiv_2012_06745.dfpOptimalLockdown`,
  `Papers.arxiv_2012_06745.dfpOptimalLockdown_mem_Icc`,
  `Papers.arxiv_2012_06745.dfpOptimalLockdown_isMinOn`,
  `Papers.arxiv_2012_06745.dfpOptimalLockdown_unique_min`,
  `Papers.arxiv_2012_06745.sInf_seirHamiltonianNoHealth_eq`.
- `Papers.arxiv_2012_06745.partial_e_sub_partial_s_nonneg_of_diff_le`,
  `Papers.arxiv_2012_06745.partial_e_sub_partial_s_pos_of_diff_gap`.
- `Papers.arxiv_2012_06745.dfpFkDrift`, `Papers.arxiv_2012_06745.dfpFkDrift_eq_seirDrift`,
  `Papers.arxiv_2012_06745.seirDiffusionTransposeMul`,
  `Papers.arxiv_2012_06745.seirDiffusionTransposeMul_eq_sum`,
  `Papers.arxiv_2012_06745.dfpFkDriver`,
  `Papers.arxiv_2012_06745.dfpFeynmanKacResidual`,
  `Papers.arxiv_2012_06745.dfpFkDrift_add_driver_eq_hamiltonian`,
  `Papers.arxiv_2012_06745.seirDecoupledHJB_eq_feynmanKacPDE`.
- `Papers.arxiv_2012_06745.nyNjPa_dfpOptimalLockdown_witness`.

## Source correspondence

- `main.tex` (`arXiv:2012.06745v1`):
  - Section 2, `\eqref{def:HJB}` and `\eqref{def:H}` (lines 290–303):
    `seirHamiltonian`, `seirDiffusionGenerator`, `seirHJBResidual`.
  - Section 3, `\eqref{def:HJB-DFP}`–`\eqref{def:PDE-FK}` (lines 310–325):
    `seirDecoupledHJBResidual`, `dfpFeynmanKacResidual`, `seirDecoupledHJB_eq_feynmanKacPDE`.
  - Appendix A.2,  and `\eqref{def:alpha-DFP}` (lines 571–616):
    `seirHamiltonianNoHealth`, `seirHamiltonianNoHealth_eq_quadratic`,
    `seirHamiltonianNoHealth_hasDerivAt_ell`, `dfpOptimalLockdown`,
    `dfpOptimalLockdown_isMinOn`, `dfpFkDrift`, `seirDiffusionTransposeMul`, `dfpFkDriver`,
    `dfpFkDrift_add_driver_eq_hamiltonian`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2012_06745

/-! ### 1. Hamiltonian, Diffusion Generator, and HJB PDE Operators -/

/-- Full control Hamiltonian `H^n(t, x, ℓ, h, p) = b(t, x, ℓ, h) · p + f^n(t, x, ℓ^n, h^n)`
(`\eqref{def:H}`). -/
def seirHamiltonian {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ h : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) : ℝ :=
  (∑ j : Fin (3 * N), seirDrift p x ℓ h j * grad j) + seirRunningCost p n t x (ℓ n) (h n)

/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirHamiltonian`. -/
theorem seirHamiltonian_def {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ h : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) :
    seirHamiltonian p n t x ℓ h grad =
      (∑ j : Fin (3 * N), seirDrift p x ℓ h j * grad j) +
        seirRunningCost p n t x (ℓ n) (h n) := rfl

@[simp, grind =]
theorem seirHamiltonian_apply {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ h : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) :
    seirHamiltonian p n t x ℓ h grad =
      (∑ j : Fin (3 * N), seirDrift p x ℓ h j * grad j) +
        seirRunningCost p n t x (ℓ n) (h n) := rfl

/-- Lockdown-only Hamiltonian `H^n(t, x, ℓ, p)` with health control omitted (`v ≡ 0`, `η = 0`,
Appendix A.2 lines 574–582). -/
def seirHamiltonianNoHealth {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) : ℝ :=
  seirHamiltonian { p with vacc := fun _ ↦ 0, healthCost := 0 } n t x ℓ 0 grad

/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirHamiltonianNoHealth`. -/
theorem seirHamiltonianNoHealth_def {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) :
    seirHamiltonianNoHealth p n t x ℓ grad =
      seirHamiltonian { p with vacc := fun _ ↦ 0, healthCost := 0 } n t x ℓ 0 grad := rfl

@[simp, grind =]
theorem seirHamiltonianNoHealth_apply {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) :
    seirHamiltonianNoHealth p n t x ℓ grad =
      seirHamiltonian { p with vacc := fun _ ↦ 0, healthCost := 0 } n t x ℓ 0 grad := rfl

/-- Second-order Itô diffusion trace operator `(1 / 2) Tr(Σ(x)^T Hess_x V Σ(x))`
(`\eqref{def:HJB}`). -/
def seirDiffusionGenerator {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (hess : Fin (3 * N) → Fin (3 * N) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin (2 * N), ∑ j₁ : Fin (3 * N), ∑ j₂ : Fin (3 * N),
    seirDiffusion p x j₁ k * hess j₁ j₂ * seirDiffusion p x j₂ k

/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirDiffusionGenerator`. -/
theorem seirDiffusionGenerator_def {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (hess : Fin (3 * N) → Fin (3 * N) → ℝ) :
    seirDiffusionGenerator p x hess =
      (1 / 2 : ℝ) * ∑ k : Fin (2 * N), ∑ j₁ : Fin (3 * N), ∑ j₂ : Fin (3 * N),
        seirDiffusion p x j₁ k * hess j₁ j₂ * seirDiffusion p x j₂ k := rfl

@[simp, grind =]
theorem seirDiffusionGenerator_apply {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (hess : Fin (3 * N) → Fin (3 * N) → ℝ) :
    seirDiffusionGenerator p x hess =
      (1 / 2 : ℝ) * ∑ k : Fin (2 * N), ∑ j₁ : Fin (3 * N), ∑ j₂ : Fin (3 * N),
        seirDiffusion p x j₁ k * hess j₁ j₂ * seirDiffusion p x j₂ k := rfl

/-- Closed-form block expansion of `(1 / 2) Tr(Σ(x)^T Hess_x V Σ(x))` across the `S ↔ E` and
`E ↔ I` diffusion channels. -/
theorem seirDiffusionGenerator_eq {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (hess : Fin (3 * N) → Fin (3 * N) → ℝ) :
    seirDiffusionGenerator p x hess =
      (1 / 2 : ℝ) * ∑ m : Fin N,
        ((p.sigmaS m * x (sStateIdx m)) ^ 2 *
            (hess (sStateIdx m) (sStateIdx m) - hess (sStateIdx m) (eStateIdx m) -
              hess (eStateIdx m) (sStateIdx m) + hess (eStateIdx m) (eStateIdx m)) +
          (p.sigmaE m * x (eStateIdx m)) ^ 2 *
            (hess (eStateIdx m) (eStateIdx m) - hess (eStateIdx m) (iStateIdx m) -
              hess (iStateIdx m) (eStateIdx m) + hess (iStateIdx m) (iStateIdx m))) := by
  rw [seirDiffusionGenerator_apply, sum_univ_two_mul, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hs_col :
      (∑ j₁ : Fin (3 * N), ∑ j₂ : Fin (3 * N),
        seirDiffusion p x j₁ (sNoiseIdx m) * hess j₁ j₂ * seirDiffusion p x j₂ (sNoiseIdx m)) =
      (p.sigmaS m * x (sStateIdx m)) ^ 2 *
        (hess (sStateIdx m) (sStateIdx m) - hess (sStateIdx m) (eStateIdx m) -
          hess (eStateIdx m) (sStateIdx m) + hess (eStateIdx m) (eStateIdx m)) := by
    simp only [sum_univ_three_mul, seirDiffusion_sStateIdx_sNoiseIdx,
      seirDiffusion_eStateIdx_sNoiseIdx, seirDiffusion_iStateIdx_sNoiseIdx,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
    ring
  have he_col :
      (∑ j₁ : Fin (3 * N), ∑ j₂ : Fin (3 * N),
        seirDiffusion p x j₁ (eNoiseIdx m) * hess j₁ j₂ * seirDiffusion p x j₂ (eNoiseIdx m)) =
      (p.sigmaE m * x (eStateIdx m)) ^ 2 *
        (hess (eStateIdx m) (eStateIdx m) - hess (eStateIdx m) (iStateIdx m) -
          hess (iStateIdx m) (eStateIdx m) + hess (iStateIdx m) (iStateIdx m)) := by
    simp only [sum_univ_three_mul, seirDiffusion_sStateIdx_eNoiseIdx,
      seirDiffusion_eStateIdx_eNoiseIdx, seirDiffusion_iStateIdx_eNoiseIdx,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add]
    ring
  rw [hs_col, he_col]

/-- Coupled HJB PDE residual `\eqref{def:HJB}` for player `n` evaluated at derivatives
`(dtV, gradV, hessV)` under strategy profile `(ℓ, h)`. -/
def seirHJBResidual {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (dtV : ℝ) (gradV : Fin (3 * N) → ℝ)
    (hessV : Fin (3 * N) → Fin (3 * N) → ℝ) (ℓ h : Fin N → ℝ) : ℝ :=
  dtV + sInf ((fun a : ℝ × ℝ ↦
      seirHamiltonian p n t x (Function.update ℓ n a.1) (Function.update h n a.2) gradV) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) + seirDiffusionGenerator p x hessV

/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirHJBResidual`. -/
theorem seirHJBResidual_def {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (dtV : ℝ) (gradV : Fin (3 * N) → ℝ)
    (hessV : Fin (3 * N) → Fin (3 * N) → ℝ) (ℓ h : Fin N → ℝ) :
    seirHJBResidual p n t x dtV gradV hessV ℓ h =
      dtV + sInf ((fun a : ℝ × ℝ ↦
          seirHamiltonian p n t x (Function.update ℓ n a.1) (Function.update h n a.2) gradV) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) + seirDiffusionGenerator p x hessV := rfl

/-- Decoupled stage-`(m+1)` HJB PDE residual `\eqref{def:HJB-DFP}` for lockdown control
`\ell^n \in [0, 1]` given opponents' stage-`m` lockdown policies `\ell^{-n}`. -/
def seirDecoupledHJBResidual {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (dtV : ℝ) (gradV : Fin (3 * N) → ℝ)
    (hessV : Fin (3 * N) → Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) : ℝ :=
  dtV + sInf ((fun ℓn : ℝ ↦
      seirHamiltonianNoHealth p n t x (Function.update ℓ n ℓn) gradV) '' Set.Icc (0 : ℝ) 1) +
    seirDiffusionGenerator p x hessV

/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirDecoupledHJBResidual`. -/
theorem seirDecoupledHJBResidual_def {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (dtV : ℝ) (gradV : Fin (3 * N) → ℝ)
    (hessV : Fin (3 * N) → Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) :
    seirDecoupledHJBResidual p n t x dtV gradV hessV ℓ =
      dtV + sInf ((fun ℓn : ℝ ↦
          seirHamiltonianNoHealth p n t x (Function.update ℓ n ℓn) gradV) '' Set.Icc (0 : ℝ) 1) +
        seirDiffusionGenerator p x hessV := rfl

/-! ### 2. Quadratic Decomposition of `H^n` and Constrained Optimal Lockdown -/

/-- Marginal infection-value term `\beta^{jk} s_j i_k (\partial_{e_j} V - \partial_{s_j} V)`
appearing in Appendix A.2 (line 90). -/
def dfpDiffMargin {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (grad : Fin (3 * N) → ℝ) (j k : Fin N) : ℝ :=
  p.beta j k * x (sStateIdx j) * x (iStateIdx k) * (grad (eStateIdx j) - grad (sStateIdx j))

/-- Definitional unfolding of `Papers.arxiv_2012_06745.dfpDiffMargin`. -/
theorem dfpDiffMargin_def {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (grad : Fin (3 * N) → ℝ) (j k : Fin N) :
    dfpDiffMargin p x grad j k =
      p.beta j k * x (sStateIdx j) * x (iStateIdx k) *
        (grad (eStateIdx j) - grad (sStateIdx j)) := rfl

@[simp, grind =]
theorem dfpDiffMargin_apply {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (grad : Fin (3 * N) → ℝ) (j k : Fin N) :
    dfpDiffMargin p x grad j k =
      p.beta j k * x (sStateIdx j) * x (iStateIdx k) *
        (grad (eStateIdx j) - grad (sStateIdx j)) := rfl

/-- Quadratic coefficient `A = \theta^2 \beta^{nn} s_n i_n (\partial_{e_n} V - \partial_{s_n} V)`
of `\ell^n` in `H^n`. -/
def dfpQuadCoeff {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (grad : Fin (3 * N) → ℝ) (n : Fin N) : ℝ :=
  p.theta ^ 2 * dfpDiffMargin p x grad n n

/-- Definitional unfolding of `Papers.arxiv_2012_06745.dfpQuadCoeff`. -/
theorem dfpQuadCoeff_def {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (grad : Fin (3 * N) → ℝ) (n : Fin N) :
    dfpQuadCoeff p x grad n = p.theta ^ 2 * dfpDiffMargin p x grad n n := rfl

@[simp, grind =]
theorem dfpQuadCoeff_apply {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (grad : Fin (3 * N) → ℝ) (n : Fin N) :
    dfpQuadCoeff p x grad n = p.theta ^ 2 * dfpDiffMargin p x grad n n := rfl

/-- Positivity of `dfpQuadCoeff` when `\theta \neq 0`, `\beta^{nn} > 0`, `s_n > 0`, `i_n > 0`,
and `\partial_{e_n} V - \partial_{s_n} V > 0`. -/
theorem dfpQuadCoeff_pos {N : ℕ} {p : SeirParams N} {x : Fin (3 * N) → ℝ}
    {grad : Fin (3 * N) → ℝ} {n : Fin N} (hθ : p.theta ≠ 0) (hβ : 0 < p.beta n n)
    (hs : 0 < x (sStateIdx n)) (hi : 0 < x (iStateIdx n))
    (hgrad : 0 < grad (eStateIdx n) - grad (sStateIdx n)) :
    0 < dfpQuadCoeff p x grad n := by
  rw [dfpQuadCoeff_apply, dfpDiffMargin_apply]
  have hθ2 : 0 < p.theta ^ 2 := sq_pos_of_ne_zero hθ
  positivity

/-- Linear coefficient `B` of `\ell^n` in `H^n(t, x, (\ell^n, \ell^{-n}), \nabla_x V)`. -/
def dfpLinCoeff {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) : ℝ :=
  Real.exp (-p.discount * t) * p.pop n *
      (x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * p.wage -
    2 * p.theta * dfpDiffMargin p x grad n n -
    ∑ j ∈ Finset.univ.erase n,
      p.theta * (1 - p.theta * ℓ j) * (dfpDiffMargin p x grad j n + dfpDiffMargin p x grad n j)

/-- Definitional unfolding of `Papers.arxiv_2012_06745.dfpLinCoeff`. -/
theorem dfpLinCoeff_def {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) :
    dfpLinCoeff p n t x ℓ grad =
      Real.exp (-p.discount * t) * p.pop n *
          (x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * p.wage -
        2 * p.theta * dfpDiffMargin p x grad n n -
        ∑ j ∈ Finset.univ.erase n,
          p.theta * (1 - p.theta * ℓ j) *
            (dfpDiffMargin p x grad j n + dfpDiffMargin p x grad n j) := rfl

/-- Constant term `C = H^n(t, x, (0, \ell^{-n}), \nabla_x V)` independent of `\ell^n`. -/
def dfpConstCoeff {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) : ℝ :=
  seirHamiltonianNoHealth p n t x (Function.update ℓ n 0) grad

/-- Definitional unfolding of `Papers.arxiv_2012_06745.dfpConstCoeff`. -/
theorem dfpConstCoeff_def {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) :
    dfpConstCoeff p n t x ℓ grad =
      seirHamiltonianNoHealth p n t x (Function.update ℓ n 0) grad := rfl

private lemma seirHamiltonianNoHealth_inner_sum {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) :
    seirHamiltonianNoHealth p n t x ℓ grad =
      (∑ j : Fin N, ∑ k : Fin N, (1 - p.theta * ℓ j) * (1 - p.theta * ℓ k) *
          dfpDiffMargin p x grad j k) +
        (∑ j : Fin N, (p.gamma * x (eStateIdx j) * (grad (iStateIdx j) - grad (eStateIdx j)) -
          p.recov 0 * x (iStateIdx j) * grad (iStateIdx j))) +
        seirRunningCost { p with vacc := fun _ ↦ 0, healthCost := 0 } n t x (ℓ n) 0 := by
  simp only [seirHamiltonianNoHealth_apply, seirHamiltonian_apply, sum_univ_three_mul,
    seirDrift_sStateIdx, seirDrift_eStateIdx, seirDrift_iStateIdx,
    effectiveLockdownRate_apply, Pi.zero_apply]
  have h1 :
      ((∑ j : Fin N, (-(∑ k : Fin N, p.beta j k * (1 - p.theta * ℓ j) * (1 - p.theta * ℓ k) *
          x (sStateIdx j) * x (iStateIdx k)) - 0 * x (sStateIdx j)) * grad (sStateIdx j)) +
        ∑ j : Fin N, ((∑ k : Fin N, p.beta j k * (1 - p.theta * ℓ j) * (1 - p.theta * ℓ k) *
          x (sStateIdx j) * x (iStateIdx k)) - p.gamma * x (eStateIdx j)) * grad (eStateIdx j)) +
        ∑ j : Fin N, (p.gamma * x (eStateIdx j) - p.recov 0 * x (iStateIdx j)) *
          grad (iStateIdx j) =
      (∑ j : Fin N, ∑ k : Fin N, (1 - p.theta * ℓ j) * (1 - p.theta * ℓ k) *
          dfpDiffMargin p x grad j k) +
        (∑ j : Fin N, (p.gamma * x (eStateIdx j) * (grad (iStateIdx j) - grad (eStateIdx j)) -
          p.recov 0 * x (iStateIdx j) * grad (iStateIdx j))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_mul, sub_mul, neg_mul, Finset.sum_mul, Finset.sum_mul]
    have hinner :
        -(∑ k : Fin N, (p.beta j k * (1 - p.theta * ℓ j) * (1 - p.theta * ℓ k) *
            x (sStateIdx j) * x (iStateIdx k)) * grad (sStateIdx j)) +
          (∑ k : Fin N, (p.beta j k * (1 - p.theta * ℓ j) * (1 - p.theta * ℓ k) *
            x (sStateIdx j) * x (iStateIdx k)) * grad (eStateIdx j)) =
        ∑ k : Fin N, (1 - p.theta * ℓ j) * (1 - p.theta * ℓ k) *
          dfpDiffMargin p x grad j k := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dfpDiffMargin_apply]; ring
    linarith
  rw [h1]

private lemma double_sum_update_split {N : ℕ} (n : Fin N) (a : Fin N → ℝ)
    (M : Fin N → Fin N → ℝ) :
    (∑ j : Fin N, ∑ k : Fin N, a j * a k * M j k) =
      a n * a n * M n n +
        (∑ j ∈ Finset.univ.erase n, a j * a n * M j n) +
        (∑ k ∈ Finset.univ.erase n, a n * a k * M n k) +
        (∑ j ∈ Finset.univ.erase n, ∑ k ∈ Finset.univ.erase n, a j * a k * M j k) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  have houter :
      (∑ j ∈ Finset.univ.erase n, ∑ k : Fin N, a j * a k * M j k) =
      (∑ j ∈ Finset.univ.erase n, a j * a n * M j n) +
        (∑ j ∈ Finset.univ.erase n, ∑ k ∈ Finset.univ.erase n, a j * a k * M j k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), houter]
  ring

/-- **Exact quadratic decomposition of `H^n` in `\ell^n`** (Appendix A.2, lines 578–586):
`H^n(t, x, (\ell^n, \ell^{-n}), \nabla_x V) = A (\ell^n)^2 + B \ell^n + C`. -/
theorem seirHamiltonianNoHealth_eq_quadratic {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) (ℓn : ℝ) :
    seirHamiltonianNoHealth p n t x (Function.update ℓ n ℓn) grad =
      dfpQuadCoeff p x grad n * ℓn ^ 2 + dfpLinCoeff p n t x ℓ grad * ℓn +
        dfpConstCoeff p n t x ℓ grad := by
  have hdiff :
      seirHamiltonianNoHealth p n t x (Function.update ℓ n ℓn) grad -
        seirHamiltonianNoHealth p n t x (Function.update ℓ n 0) grad =
      dfpQuadCoeff p x grad n * ℓn ^ 2 + dfpLinCoeff p n t x ℓ grad * ℓn := by
    rw [seirHamiltonianNoHealth_inner_sum, seirHamiltonianNoHealth_inner_sum]
    rw [double_sum_update_split n (fun j ↦ 1 - p.theta * Function.update ℓ n ℓn j)
      (dfpDiffMargin p x grad)]
    rw [double_sum_update_split n (fun j ↦ 1 - p.theta * Function.update ℓ n 0 j)
      (dfpDiffMargin p x grad)]
    simp only [Function.update_self, seirRunningCost_apply]
    have hdiag :
        (1 - p.theta * ℓn) * (1 - p.theta * ℓn) * dfpDiffMargin p x grad n n -
          (1 - p.theta * 0) * (1 - p.theta * 0) * dfpDiffMargin p x grad n n =
        dfpQuadCoeff p x grad n * ℓn ^ 2 -
          2 * p.theta * dfpDiffMargin p x grad n n * ℓn := by
      rw [dfpQuadCoeff_apply]; ring
    have hcol :
        (∑ j ∈ Finset.univ.erase n,
            (1 - p.theta * Function.update ℓ n ℓn j) * (1 - p.theta * ℓn) *
              dfpDiffMargin p x grad j n) -
          (∑ j ∈ Finset.univ.erase n,
            (1 - p.theta * Function.update ℓ n 0 j) * (1 - p.theta * 0) *
              dfpDiffMargin p x grad j n) =
        -(∑ j ∈ Finset.univ.erase n,
            p.theta * (1 - p.theta * ℓ j) * dfpDiffMargin p x grad j n) * ℓn := by
      rw [← Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≠ n := Finset.ne_of_mem_erase hj
      simp only [Function.update_of_ne hjn]; ring
    have hrow :
        (∑ k ∈ Finset.univ.erase n,
            (1 - p.theta * ℓn) * (1 - p.theta * Function.update ℓ n ℓn k) *
              dfpDiffMargin p x grad n k) -
          (∑ k ∈ Finset.univ.erase n,
            (1 - p.theta * 0) * (1 - p.theta * Function.update ℓ n 0 k) *
              dfpDiffMargin p x grad n k) =
        -(∑ j ∈ Finset.univ.erase n,
            p.theta * (1 - p.theta * ℓ j) * dfpDiffMargin p x grad n j) * ℓn := by
      rw [← Finset.sum_sub_distrib, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≠ n := Finset.ne_of_mem_erase hj
      simp only [Function.update_of_ne hjn]; ring
    have hrest :
        (∑ j ∈ Finset.univ.erase n, ∑ k ∈ Finset.univ.erase n,
            (1 - p.theta * Function.update ℓ n ℓn j) *
              (1 - p.theta * Function.update ℓ n ℓn k) * dfpDiffMargin p x grad j k) =
        (∑ j ∈ Finset.univ.erase n, ∑ k ∈ Finset.univ.erase n,
            (1 - p.theta * Function.update ℓ n 0 j) *
              (1 - p.theta * Function.update ℓ n 0 k) * dfpDiffMargin p x grad j k) := by
      refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hjn : j ≠ n := Finset.ne_of_mem_erase hj
      have hkn : k ≠ n := Finset.ne_of_mem_erase hk
      simp only [Function.update_of_ne hjn, Function.update_of_ne hkn]
    have hsum_er :
        (∑ j ∈ Finset.univ.erase n, p.theta * (1 - p.theta * ℓ j) *
            (dfpDiffMargin p x grad j n + dfpDiffMargin p x grad n j)) =
        (∑ j ∈ Finset.univ.erase n,
            p.theta * (1 - p.theta * ℓ j) * dfpDiffMargin p x grad j n) +
          (∑ j ∈ Finset.univ.erase n,
            p.theta * (1 - p.theta * ℓ j) * dfpDiffMargin p x grad n j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [dfpLinCoeff_def, hsum_er]; linarith
  rw [dfpConstCoeff_def]; linarith

/-- **First-order derivative of `H^n` with respect to `\ell^n`** (Appendix A.2, lines 584–586):
`\partial_{\ell^n} H^n = 2 A \ell^n + B`. -/
theorem seirHamiltonianNoHealth_hasDerivAt_ell {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) (ℓn : ℝ) :
    HasDerivAt (fun u ↦ seirHamiltonianNoHealth p n t x (Function.update ℓ n u) grad)
      (2 * dfpQuadCoeff p x grad n * ℓn + dfpLinCoeff p n t x ℓ grad) ℓn := by
  have hfn :
      (fun u ↦ seirHamiltonianNoHealth p n t x (Function.update ℓ n u) grad) =
      fun u ↦ dfpQuadCoeff p x grad n * u ^ 2 + dfpLinCoeff p n t x ℓ grad * u +
        dfpConstCoeff p n t x ℓ grad :=
    funext fun u ↦ seirHamiltonianNoHealth_eq_quadratic p n t x ℓ grad u
  rw [hfn]
  have hd1 : HasDerivAt (fun u : ℝ ↦ dfpQuadCoeff p x grad n * u ^ 2)
      (dfpQuadCoeff p x grad n * (2 * ℓn ^ (2 - 1))) ℓn :=
    (hasDerivAt_pow 2 ℓn).const_mul _
  have hd2 : HasDerivAt (fun u : ℝ ↦ dfpLinCoeff p n t x ℓ grad * u)
      (dfpLinCoeff p n t x ℓ grad) ℓn := by
    simpa using (hasDerivAt_id ℓn).const_mul (dfpLinCoeff p n t x ℓ grad)
  convert (hd1.add hd2).add_const (dfpConstCoeff p n t x ℓ grad) using 1
  simp only [Nat.reduceSub, pow_one]; ring

/-- Closed-form stage-`(m+1)` optimal lockdown policy `\ell^{n,m+1}(t, x)`
(`\eqref{def:alpha-DFP}`, lines 589–593). -/
def dfpOptimalLockdown {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) : ℝ :=
  max 0 (min 1
    ((2 * dfpDiffMargin p x grad n n -
        (1 / p.theta) * Real.exp (-p.discount * t) * p.pop n *
          (x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * p.wage +
        ∑ j ∈ Finset.univ.erase n,
          (1 - p.theta * ℓ j) * (dfpDiffMargin p x grad j n + dfpDiffMargin p x grad n j)) *
      (2 * p.theta * dfpDiffMargin p x grad n n)⁻¹))

/-- Definitional unfolding of `Papers.arxiv_2012_06745.dfpOptimalLockdown`. -/
theorem dfpOptimalLockdown_def {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) :
    dfpOptimalLockdown p n t x ℓ grad =
      max 0 (min 1
        ((2 * dfpDiffMargin p x grad n n -
            (1 / p.theta) * Real.exp (-p.discount * t) * p.pop n *
              (x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * p.wage +
            ∑ j ∈ Finset.univ.erase n,
              (1 - p.theta * ℓ j) * (dfpDiffMargin p x grad j n + dfpDiffMargin p x grad n j)) *
          (2 * p.theta * dfpDiffMargin p x grad n n)⁻¹)) := rfl

/-- `dfpOptimalLockdown` always takes values in the admissible action interval `[0, 1]`. -/
theorem dfpOptimalLockdown_mem_Icc {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) :
    dfpOptimalLockdown p n t x ℓ grad ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Equivalence of `dfpOptimalLockdown` with the clamped vertex `max 0 (min 1 (-B / (2A)))`
whenever `\theta \neq 0` and `\beta^{nn} s_n i_n (\partial_{e_n} V - \partial_{s_n} V) \neq 0`. -/
theorem dfpOptimalLockdown_eq_clamp_neg_div {N : ℕ} {p : SeirParams N} {n : Fin N} {t : ℝ}
    {x : Fin (3 * N) → ℝ} {ℓ : Fin N → ℝ} {grad : Fin (3 * N) → ℝ}
    (hθ : p.theta ≠ 0) (hm : dfpDiffMargin p x grad n n ≠ 0) :
    dfpOptimalLockdown p n t x ℓ grad =
      max 0 (min 1 (-dfpLinCoeff p n t x ℓ grad / (2 * dfpQuadCoeff p x grad n))) := by
  rw [dfpOptimalLockdown_def, dfpLinCoeff_def, dfpQuadCoeff_apply]
  congr 2
  have hden : 2 * p.theta * dfpDiffMargin p x grad n n ≠ 0 := by positivity
  rw [div_eq_mul_inv]
  have hnum :
      (2 * dfpDiffMargin p x grad n n -
          (1 / p.theta) * Real.exp (-p.discount * t) * p.pop n *
            (x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * p.wage +
          ∑ j ∈ Finset.univ.erase n,
            (1 - p.theta * ℓ j) * (dfpDiffMargin p x grad j n + dfpDiffMargin p x grad n j)) *
        (2 * p.theta * dfpDiffMargin p x grad n n)⁻¹ =
      -(Real.exp (-p.discount * t) * p.pop n *
            (x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * p.wage -
          2 * p.theta * dfpDiffMargin p x grad n n -
          ∑ j ∈ Finset.univ.erase n,
            p.theta * (1 - p.theta * ℓ j) *
              (dfpDiffMargin p x grad j n + dfpDiffMargin p x grad n j)) *
        (2 * (p.theta ^ 2 * dfpDiffMargin p x grad n n))⁻¹ := by
    have hsum :
        (∑ j ∈ Finset.univ.erase n,
            p.theta * (1 - p.theta * ℓ j) *
              (dfpDiffMargin p x grad j n + dfpDiffMargin p x grad n j)) =
        p.theta * ∑ j ∈ Finset.univ.erase n,
          (1 - p.theta * ℓ j) * (dfpDiffMargin p x grad j n + dfpDiffMargin p x grad n j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; field_simp; ring
  exact hnum

private lemma quad_clamp_le {A B C u : ℝ} (hA : 0 < A) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let uStar := max 0 (min 1 (-B / (2 * A)))
    A * uStar ^ 2 + B * uStar + C ≤ A * u ^ 2 + B * u + C := by
  intro uStar
  let v := -B / (2 * A)
  have hB : B = -2 * A * v := by
    dsimp only [v]; field_simp
  have hid (z : ℝ) : A * z ^ 2 + B * z + C = A * (z - v) ^ 2 + (C - A * v ^ 2) := by
    rw [hB]; ring
  rw [hid uStar, hid u]
  have habs : |uStar - v| ≤ |u - v| := by
    dsimp only [uStar]
    by_cases hv0 : v ≤ 0
    · have hm : min 1 v = v := min_eq_right (hv0.trans zero_le_one)
      have hmax : max 0 (min 1 v) = 0 := by rw [hm]; exact max_eq_left hv0
      rw [hmax, zero_sub, abs_neg, abs_of_nonpos hv0, abs_of_nonneg (by linarith [hu.1])]
      linarith [hu.1]
    · push Not at hv0
      by_cases hv1 : 1 ≤ v
      · have hm : min 1 v = 1 := min_eq_left hv1
        have hmax : max 0 (min 1 v) = 1 := by rw [hm]; exact max_eq_right zero_le_one
        rw [hmax, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hu.2])]
        linarith [hu.2]
      · push Not at hv1
        have hm : min 1 v = v := min_eq_right hv1.le
        have hmax : max 0 (min 1 v) = v := by rw [hm]; exact max_eq_right hv0.le
        rw [hmax, sub_self, abs_zero]
        exact abs_nonneg _
  linarith [mul_le_mul_of_nonneg_left (sq_le_sq.mpr habs) hA.le]

private lemma quad_clamp_unique {A B C u : ℝ} (hA : 0 < A) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hle : A * u ^ 2 + B * u + C ≤
      A * (max 0 (min 1 (-B / (2 * A)))) ^ 2 + B * (max 0 (min 1 (-B / (2 * A)))) + C) :
    u = max 0 (min 1 (-B / (2 * A))) := by
  let uStar := max 0 (min 1 (-B / (2 * A)))
  have hge := quad_clamp_le (B := B) (C := C) hA hu
  have heq : A * u ^ 2 + B * u + C = A * uStar ^ 2 + B * uStar + C := le_antisymm hle hge
  let v := -B / (2 * A)
  have hB : B = -2 * A * v := by dsimp only [v]; field_simp
  have hid (z : ℝ) : A * z ^ 2 + B * z + C = A * (z - v) ^ 2 + (C - A * v ^ 2) := by
    rw [hB]; ring
  rw [hid u, hid uStar] at heq
  have hsq : (u - v) ^ 2 = (uStar - v) ^ 2 := mul_left_cancel₀ hA.ne' (by linarith)
  have hcases : u - v = uStar - v ∨ u - v = -(uStar - v) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  dsimp only [uStar] at hcases ⊢
  by_cases hv0 : v ≤ 0
  · have hm : min 1 v = v := min_eq_right (hv0.trans zero_le_one)
    have hmax : max 0 (min 1 v) = 0 := by rw [hm]; exact max_eq_left hv0
    rw [hmax] at hcases ⊢
    rcases hcases with h | h <;> linarith [hu.1]
  · push Not at hv0
    by_cases hv1 : 1 ≤ v
    · have hm : min 1 v = 1 := min_eq_left hv1
      have hmax : max 0 (min 1 v) = 1 := by rw [hm]; exact max_eq_right zero_le_one
      rw [hmax] at hcases ⊢
      rcases hcases with h | h <;> linarith [hu.2]
    · push Not at hv1
      have hm : min 1 v = v := min_eq_right hv1.le
      have hmax : max 0 (min 1 v) = v := by rw [hm]; exact max_eq_right hv0.le
      rw [hmax] at hcases ⊢
      rcases hcases with h | h <;> linarith

/-- **Global constrained optimality of `dfpOptimalLockdown`** (`\eqref{def:alpha-DFP}`):
whenever `dfpQuadCoeff p x grad n > 0`, `dfpOptimalLockdown` minimizes
`\ell^n \mapsto H^n(t, x, (\ell^n, \ell^{-n}), \nabla_x V)` over `[0, 1]`. -/
theorem dfpOptimalLockdown_isMinOn {N : ℕ} {p : SeirParams N} {n : Fin N} {t : ℝ}
    {x : Fin (3 * N) → ℝ} {ℓ : Fin N → ℝ} {grad : Fin (3 * N) → ℝ}
    (hA : 0 < dfpQuadCoeff p x grad n) :
    IsMinOn (fun ℓn ↦ seirHamiltonianNoHealth p n t x (Function.update ℓ n ℓn) grad)
      (Set.Icc (0 : ℝ) 1) (dfpOptimalLockdown p n t x ℓ grad) := by
  have hθ : p.theta ≠ 0 := by
    intro h0; rw [dfpQuadCoeff_apply, h0] at hA; simp at hA
  have hm : dfpDiffMargin p x grad n n ≠ 0 := by
    intro h0; rw [dfpQuadCoeff_apply, h0] at hA; simp at hA
  intro u hu
  change seirHamiltonianNoHealth p n t x
      (Function.update ℓ n (dfpOptimalLockdown p n t x ℓ grad)) grad ≤
    seirHamiltonianNoHealth p n t x (Function.update ℓ n u) grad
  rw [seirHamiltonianNoHealth_eq_quadratic, seirHamiltonianNoHealth_eq_quadratic,
    dfpOptimalLockdown_eq_clamp_neg_div hθ hm]
  exact quad_clamp_le hA hu

/-- **Uniqueness of the constrained Hamiltonian minimizer on `[0, 1]`** when `dfpQuadCoeff > 0`. -/
theorem dfpOptimalLockdown_unique_min {N : ℕ} {p : SeirParams N} {n : Fin N} {t : ℝ}
    {x : Fin (3 * N) → ℝ} {ℓ : Fin N → ℝ} {grad : Fin (3 * N) → ℝ}
    (hA : 0 < dfpQuadCoeff p x grad n) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hle : seirHamiltonianNoHealth p n t x (Function.update ℓ n u) grad ≤
      seirHamiltonianNoHealth p n t x
        (Function.update ℓ n (dfpOptimalLockdown p n t x ℓ grad)) grad) :
    u = dfpOptimalLockdown p n t x ℓ grad := by
  have hθ : p.theta ≠ 0 := by
    intro h0; rw [dfpQuadCoeff_apply, h0] at hA; simp at hA
  have hm : dfpDiffMargin p x grad n n ≠ 0 := by
    intro h0; rw [dfpQuadCoeff_apply, h0] at hA; simp at hA
  rw [seirHamiltonianNoHealth_eq_quadratic, seirHamiltonianNoHealth_eq_quadratic,
    dfpOptimalLockdown_eq_clamp_neg_div hθ hm] at hle
  rw [dfpOptimalLockdown_eq_clamp_neg_div hθ hm]
  exact quad_clamp_unique hA hu hle

/-- **Exact infimum value of the Hamiltonian over `[0, 1]`**: when `dfpQuadCoeff > 0`,
`sInf_{ℓ^n ∈ [0, 1]} H^n(t, x, (ℓ^n, ℓ^{-n}), grad)` equals `H^n` evaluated at
`dfpOptimalLockdown`. -/
theorem sInf_seirHamiltonianNoHealth_eq {N : ℕ} {p : SeirParams N} {n : Fin N} {t : ℝ}
    {x : Fin (3 * N) → ℝ} {ℓ : Fin N → ℝ} {grad : Fin (3 * N) → ℝ}
    (hA : 0 < dfpQuadCoeff p x grad n) :
    sInf ((fun ℓn : ℝ ↦ seirHamiltonianNoHealth p n t x (Function.update ℓ n ℓn) grad) ''
      Set.Icc (0 : ℝ) 1) =
    seirHamiltonianNoHealth p n t x
      (Function.update ℓ n (dfpOptimalLockdown p n t x ℓ grad)) grad := by
  let f := fun ℓn : ℝ ↦ seirHamiltonianNoHealth p n t x (Function.update ℓ n ℓn) grad
  let uStar := dfpOptimalLockdown p n t x ℓ grad
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨f uStar, by rintro _ ⟨u, hu, rfl⟩; exact dfpOptimalLockdown_isMinOn hA hu⟩
      ⟨uStar, dfpOptimalLockdown_mem_Icc p n t x ℓ grad, rfl⟩
  · refine le_csInf ⟨f 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact dfpOptimalLockdown_isMinOn hA hu

/-! ### 3. Value-Function Monotonicity Difference Quotient (Appendix A.2, Line 588) -/

/-- **Exposed-vs-susceptible sensitivity inequality** (Appendix A.2, line 588): if shifting
initial mass `\varepsilon` from `s_n` to `e_n` never decreases `V(x)` for small `\varepsilon > 0`,
then `\partial_{e_n} V(x) - \partial_{s_n} V(x) \ge 0`. -/
theorem partial_e_sub_partial_s_nonneg_of_diff_le {N : ℕ}
    {V : (Fin (3 * N) → ℝ) → ℝ} {f : (Fin (3 * N) → ℝ) →L[ℝ] ℝ}
    {x : Fin (3 * N) → ℝ} (hV : HasFDerivAt V f x) (n : Fin N)
    (hmono : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      V (x + ε • Pi.single (sStateIdx n) 1) ≤ V (x + ε • Pi.single (eStateIdx n) 1)) :
    0 ≤ f (Pi.single (eStateIdx n) 1) - f (Pi.single (sStateIdx n) 1) := by
  have hx0e : x + (0 : ℝ) • Pi.single (eStateIdx n) 1 = x := by simp
  have hx0s : x + (0 : ℝ) • Pi.single (sStateIdx n) 1 = x := by simp
  have h1 : HasDerivAt (fun ε : ℝ ↦ V (x + ε • Pi.single (eStateIdx n) 1))
      (f (Pi.single (eStateIdx n) 1)) 0 := by
    have hline : HasDerivAt (fun ε : ℝ ↦ x + ε • Pi.single (eStateIdx n) 1)
        (Pi.single (eStateIdx n) 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (eStateIdx n) (1 : ℝ))).const_add x
    simpa [Function.comp_def] using (hx0e ▸ hV).comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun ε : ℝ ↦ V (x + ε • Pi.single (sStateIdx n) 1))
      (f (Pi.single (sStateIdx n) 1)) 0 := by
    have hline : HasDerivAt (fun ε : ℝ ↦ x + ε • Pi.single (sStateIdx n) 1)
        (Pi.single (sStateIdx n) 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (sStateIdx n) (1 : ℝ))).const_add x
    simpa [Function.comp_def] using (hx0s ▸ hV).comp_hasDerivAt (0 : ℝ) hline
  have hdiff := h1.sub h2
  rw [hasDerivAt_iff_tendsto_slope] at hdiff
  have hlim := hdiff.mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ (h : 0 < _) ↦ h.ne'))
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ slope (fun ε ↦ V (x + ε • Pi.single (eStateIdx n) 1) -
        V (x + ε • Pi.single (sStateIdx n) 1)) 0 ε := by
    filter_upwards [hmono, self_mem_nhdsWithin] with ε hε (hpos : 0 < ε)
    simp only [slope_def_field, zero_smul, add_zero, sub_self, sub_zero]
    exact div_nonneg (sub_nonneg.mpr hε) hpos.le
  exact ge_of_tendsto hlim hnonneg

/-- **Strict exposed-vs-susceptible sensitivity inequality** (Appendix A.2, line 588): if shifting
initial mass `\varepsilon` from `s_n` to `e_n` increases `V(x)` by at least `c \varepsilon` for
small `\varepsilon > 0`, then `\partial_{e_n} V(x) - \partial_{s_n} V(x) \ge c`. -/
theorem partial_e_sub_partial_s_pos_of_diff_gap {N : ℕ}
    {V : (Fin (3 * N) → ℝ) → ℝ} {f : (Fin (3 * N) → ℝ) →L[ℝ] ℝ}
    {x : Fin (3 * N) → ℝ} (hV : HasFDerivAt V f x) (n : Fin N) (c : ℝ)
    (hgap : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      c * ε ≤ V (x + ε • Pi.single (eStateIdx n) 1) - V (x + ε • Pi.single (sStateIdx n) 1)) :
    c ≤ f (Pi.single (eStateIdx n) 1) - f (Pi.single (sStateIdx n) 1) := by
  have hx0e : x + (0 : ℝ) • Pi.single (eStateIdx n) 1 = x := by simp
  have hx0s : x + (0 : ℝ) • Pi.single (sStateIdx n) 1 = x := by simp
  have h1 : HasDerivAt (fun ε : ℝ ↦ V (x + ε • Pi.single (eStateIdx n) 1))
      (f (Pi.single (eStateIdx n) 1)) 0 := by
    have hline : HasDerivAt (fun ε : ℝ ↦ x + ε • Pi.single (eStateIdx n) 1)
        (Pi.single (eStateIdx n) 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (eStateIdx n) (1 : ℝ))).const_add x
    simpa [Function.comp_def] using (hx0e ▸ hV).comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun ε : ℝ ↦ V (x + ε • Pi.single (sStateIdx n) 1))
      (f (Pi.single (sStateIdx n) 1)) 0 := by
    have hline : HasDerivAt (fun ε : ℝ ↦ x + ε • Pi.single (sStateIdx n) 1)
        (Pi.single (sStateIdx n) 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (sStateIdx n) (1 : ℝ))).const_add x
    simpa [Function.comp_def] using (hx0s ▸ hV).comp_hasDerivAt (0 : ℝ) hline
  have hdiff := h1.sub h2
  rw [hasDerivAt_iff_tendsto_slope] at hdiff
  have hlim := hdiff.mono_left
    (nhdsWithin_mono (0 : ℝ) (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ (h : 0 < _) ↦ h.ne'))
  have hge : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      c ≤ slope (fun ε ↦ V (x + ε • Pi.single (eStateIdx n) 1) -
        V (x + ε • Pi.single (sStateIdx n) 1)) 0 ε := by
    filter_upwards [hgap, self_mem_nhdsWithin] with ε hε (hpos : 0 < ε)
    simp only [slope_def_field, zero_smul, add_zero, sub_self, sub_zero]
    exact (le_div_iff₀ hpos).mpr hε
  exact ge_of_tendsto hlim hge

/-! ### 4. Feynman–Kac PDE Drift, Volatility Transpose, and Driver -/

/-- Susceptible-block drift component used in `dfpFkDrift`. -/
def dfpFkSDrift {N : ℕ} (p : SeirParams N) (n m : Fin N)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) : ℝ :=
  if m = n then
    -p.beta n n * x (sStateIdx n) * x (iStateIdx n) -
      ∑ k ∈ Finset.univ.erase n, p.beta n k * x (sStateIdx n) * x (iStateIdx k) *
        (1 - p.theta * ℓ k)
  else
    -p.beta m n * x (sStateIdx m) * x (iStateIdx n) * (1 - p.theta * ℓ m) -
      ∑ k ∈ Finset.univ.erase n, p.beta m k * x (sStateIdx m) * x (iStateIdx k) *
        (1 - p.theta * ℓ m) * (1 - p.theta * ℓ k)

/-- Decoupled Feynman–Kac drift vector `\mu^{n, m+1}(t, x; \ell^{-n}) \in \mathbb{R}^{3N}`
(Appendix A.2, lines 597–600). -/
def dfpFkDrift {N : ℕ} (p : SeirParams N) (n : Fin N)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (j : Fin (3 * N)) : ℝ :=
  if hj1 : j.1 < N then
    dfpFkSDrift p n ⟨j.1, hj1⟩ x ℓ
  else if hj2 : j.1 < 2 * N then
    -dfpFkSDrift p n ⟨j.1 - N, by omega⟩ x ℓ - p.gamma * x (eStateIdx ⟨j.1 - N, by omega⟩)
  else
    let m : Fin N := ⟨j.1 - 2 * N, by omega⟩
    p.gamma * x (eStateIdx m) - p.recov 0 * x (iStateIdx m)

/-- Definitional unfolding of `Papers.arxiv_2012_06745.dfpFkDrift`. -/
theorem dfpFkDrift_def {N : ℕ} (p : SeirParams N) (n : Fin N)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) :
    dfpFkDrift p n x ℓ = fun j ↦
      if hj1 : j.1 < N then
        dfpFkSDrift p n ⟨j.1, hj1⟩ x ℓ
      else if hj2 : j.1 < 2 * N then
        -dfpFkSDrift p n ⟨j.1 - N, by omega⟩ x ℓ - p.gamma * x (eStateIdx ⟨j.1 - N, by omega⟩)
      else
        let m : Fin N := ⟨j.1 - 2 * N, by omega⟩
        p.gamma * x (eStateIdx m) - p.recov 0 * x (iStateIdx m) := rfl

@[simp, grind =]
theorem dfpFkDrift_sStateIdx {N : ℕ} (p : SeirParams N) (n m : Fin N)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) :
    dfpFkDrift p n x ℓ (sStateIdx m) =
      if m = n then
        -p.beta n n * x (sStateIdx n) * x (iStateIdx n) -
          ∑ k ∈ Finset.univ.erase n, p.beta n k * x (sStateIdx n) * x (iStateIdx k) *
            (1 - p.theta * ℓ k)
      else
        -p.beta m n * x (sStateIdx m) * x (iStateIdx n) * (1 - p.theta * ℓ m) -
          ∑ k ∈ Finset.univ.erase n, p.beta m k * x (sStateIdx m) * x (iStateIdx k) *
            (1 - p.theta * ℓ m) * (1 - p.theta * ℓ k) := by
  have h1 : (sStateIdx m).1 < N := m.isLt
  dsimp only [dfpFkDrift]; rw [dite_eq_left h1]; rfl

@[simp, grind =]
theorem dfpFkDrift_eStateIdx {N : ℕ} (p : SeirParams N) (n m : Fin N)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) :
    dfpFkDrift p n x ℓ (eStateIdx m) =
      -dfpFkDrift p n x ℓ (sStateIdx m) - p.gamma * x (eStateIdx m) := by
  have h1 : ¬ (eStateIdx m).1 < N := by rw [eStateIdx_val]; omega
  have h2 : (eStateIdx m).1 < 2 * N := by rw [eStateIdx_val]; omega
  rw [dfpFkDrift_sStateIdx]
  dsimp only [dfpFkDrift]; rw [dite_eq_right h1, dite_eq_left h2]
  have hm : (⟨(eStateIdx m).1 - N, by rw [eStateIdx_val]; omega⟩ : Fin N) = m :=
    Fin.ext (by simp only [eStateIdx_val]; omega)
  simp only [hm, dfpFkSDrift]

@[simp, grind =]
theorem dfpFkDrift_iStateIdx {N : ℕ} (p : SeirParams N) (n m : Fin N)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) :
    dfpFkDrift p n x ℓ (iStateIdx m) =
      p.gamma * x (eStateIdx m) - p.recov 0 * x (iStateIdx m) := by
  have h1 : ¬ (iStateIdx m).1 < N := by rw [iStateIdx_val]; omega
  have h2 : ¬ (iStateIdx m).1 < 2 * N := by rw [iStateIdx_val]; omega
  dsimp only [dfpFkDrift]; rw [dite_eq_right h1, dite_eq_right h2]
  have hm : (⟨(iStateIdx m).1 - 2 * N, by rw [iStateIdx_val]; omega⟩ : Fin N) = m :=
    Fin.ext (by simp only [iStateIdx_val]; omega)
  simp only [hm]

/-- **Identity between `\mu^{n, m+1}` and the zero-self-lockdown drift `b(t, x, (0, \ell^{-n}))`**:
for all `j : Fin (3 * N)`, `dfpFkDrift p n x ℓ j` equals `seirDrift` evaluated at
`Function.update ℓ n 0`. -/
theorem dfpFkDrift_eq_seirDrift {N : ℕ} (p : SeirParams N) (n : Fin N)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (j : Fin (3 * N)) :
    dfpFkDrift p n x ℓ j =
      seirDrift { p with vacc := fun _ ↦ 0, healthCost := 0 } x (Function.update ℓ n 0) 0 j := by
  have hs_block (m : Fin N) :
      dfpFkDrift p n x ℓ (sStateIdx m) =
        seirDrift { p with vacc := fun _ ↦ 0, healthCost := 0 } x
          (Function.update ℓ n 0) 0 (sStateIdx m) := by
    rw [dfpFkDrift_sStateIdx, seirDrift_sStateIdx]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    simp only [effectiveLockdownRate_apply, Function.update_self, mul_zero, sub_zero, mul_one,
      zero_mul]
    by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte, Function.update_self, mul_zero, sub_zero, mul_one]
      have hsum :
          (∑ x_1 ∈ Finset.univ.erase m, p.beta m x_1 *
              (1 - p.theta * Function.update ℓ m 0 x_1) * x (sStateIdx m) * x (iStateIdx x_1)) =
          ∑ k ∈ Finset.univ.erase m, p.beta m k * x (sStateIdx m) * x (iStateIdx k) *
            (1 - p.theta * ℓ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≠ m := Finset.ne_of_mem_erase hk
        simp only [Function.update_of_ne hkn]; ring
      rw [hsum]; ring
    · simp only [hmn, ↓reduceIte, Function.update_of_ne hmn]
      have hsum :
          (∑ x_1 ∈ Finset.univ.erase n, p.beta m x_1 * (1 - p.theta * ℓ m) *
              (1 - p.theta * Function.update ℓ n 0 x_1) * x (sStateIdx m) * x (iStateIdx x_1)) =
          ∑ k ∈ Finset.univ.erase n, p.beta m k * x (sStateIdx m) * x (iStateIdx k) *
            (1 - p.theta * ℓ m) * (1 - p.theta * ℓ k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≠ n := Finset.ne_of_mem_erase hk
        simp only [Function.update_of_ne hkn]; ring
      rw [hsum]; ring
  rcases finThreeMul_cases j with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact hs_block m
  · rw [dfpFkDrift_eStateIdx, hs_block m, seirDrift_sStateIdx, seirDrift_eStateIdx]; ring
  · simp

/-- Explicit block formula for `\Sigma(x)^T p \in \mathbb{R}^{2N}` (Appendix A.2, lines 605–606). -/
def seirDiffusionTransposeMul {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (grad : Fin (3 * N) → ℝ) (k : Fin (2 * N)) : ℝ :=
  if hk : k.1 < N then
    let m : Fin N := ⟨k.1, hk⟩
    p.sigmaS m * x (sStateIdx m) * (grad (eStateIdx m) - grad (sStateIdx m))
  else
    let m : Fin N := ⟨k.1 - N, by omega⟩
    p.sigmaE m * x (eStateIdx m) * (grad (iStateIdx m) - grad (eStateIdx m))

/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirDiffusionTransposeMul`. -/
theorem seirDiffusionTransposeMul_def {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (grad : Fin (3 * N) → ℝ) :
    seirDiffusionTransposeMul p x grad = fun k ↦
      if hk : k.1 < N then
        let m : Fin N := ⟨k.1, hk⟩
        p.sigmaS m * x (sStateIdx m) * (grad (eStateIdx m) - grad (sStateIdx m))
      else
        let m : Fin N := ⟨k.1 - N, by omega⟩
        p.sigmaE m * x (eStateIdx m) * (grad (iStateIdx m) - grad (eStateIdx m)) := rfl

@[simp, grind =]
theorem seirDiffusionTransposeMul_sNoiseIdx {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (grad : Fin (3 * N) → ℝ) (m : Fin N) :
    seirDiffusionTransposeMul p x grad (sNoiseIdx m) =
      p.sigmaS m * x (sStateIdx m) * (grad (eStateIdx m) - grad (sStateIdx m)) := by
  have hk : (sNoiseIdx m).1 < N := m.isLt
  dsimp only [seirDiffusionTransposeMul]; rw [dite_eq_left hk]; rfl

@[simp, grind =]
theorem seirDiffusionTransposeMul_eNoiseIdx {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (grad : Fin (3 * N) → ℝ) (m : Fin N) :
    seirDiffusionTransposeMul p x grad (eNoiseIdx m) =
      p.sigmaE m * x (eStateIdx m) * (grad (iStateIdx m) - grad (eStateIdx m)) := by
  have hk : ¬ (eNoiseIdx m).1 < N := by rw [eNoiseIdx_val]; omega
  dsimp only [seirDiffusionTransposeMul]; rw [dite_eq_right hk]
  have hm : (⟨(eNoiseIdx m).1 - N, by rw [eNoiseIdx_val]; omega⟩ : Fin N) = m :=
    Fin.ext (by simp only [eNoiseIdx_val]; omega)
  simp only [hm]

/-- Matrix-vector verification: `seirDiffusionTransposeMul p x grad k` equals
`\sum_{j : Fin (3 * N)} seirDiffusion p x j k * grad j` for every `k : Fin (2 * N)`. -/
theorem seirDiffusionTransposeMul_eq_sum {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (grad : Fin (3 * N) → ℝ) (k : Fin (2 * N)) :
    seirDiffusionTransposeMul p x grad k =
      ∑ j : Fin (3 * N), seirDiffusion p x j k * grad j := by
  rcases finTwoMul_cases k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp only [seirDiffusionTransposeMul_sNoiseIdx, sum_univ_three_mul,
      seirDiffusion_sStateIdx_sNoiseIdx, seirDiffusion_eStateIdx_sNoiseIdx,
      seirDiffusion_iStateIdx_sNoiseIdx, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
    ring
  · simp only [seirDiffusionTransposeMul_eNoiseIdx, sum_univ_three_mul,
      seirDiffusion_sStateIdx_eNoiseIdx, seirDiffusion_eStateIdx_eNoiseIdx,
      seirDiffusion_iStateIdx_eNoiseIdx, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add]
    ring

/-- Nonlinear Feynman–Kac BSDE driver `g^{n, m+1}(t, x, z; \ell^{-n})` evaluated at control
`\ell^*` (Appendix A.2, lines 611–615). -/
def dfpFkDriver {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (z : Fin (2 * N) → ℝ) (ℓ : Fin N → ℝ) (ℓStar : ℝ) : ℝ :=
  (p.theta ^ 2 / p.sigmaS n) * p.beta n n * z (sNoiseIdx n) * x (iStateIdx n) * ℓStar ^ 2 +
    (Real.exp (-p.discount * t) * p.pop n *
        (x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * p.wage -
      2 * (p.theta / p.sigmaS n) * p.beta n n * z (sNoiseIdx n) * x (iStateIdx n) -
      ∑ j ∈ Finset.univ.erase n, p.theta * (1 - p.theta * ℓ j) *
        ((p.beta n j / p.sigmaS n) * z (sNoiseIdx n) * x (iStateIdx j) +
          (p.beta j n / p.sigmaS j) * z (sNoiseIdx j) * x (iStateIdx n))) * ℓStar +
    Real.exp (-p.discount * t) * p.pop n * p.deathWeight *
      (p.deathRate * x (iStateIdx n) * p.deathCost + p.hospRate * x (iStateIdx n) * p.hospCost)

/-- Definitional unfolding of `Papers.arxiv_2012_06745.dfpFkDriver`. -/
theorem dfpFkDriver_def {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (z : Fin (2 * N) → ℝ) (ℓ : Fin N → ℝ) (ℓStar : ℝ) :
    dfpFkDriver p n t x z ℓ ℓStar =
      (p.theta ^ 2 / p.sigmaS n) * p.beta n n * z (sNoiseIdx n) * x (iStateIdx n) * ℓStar ^ 2 +
        (Real.exp (-p.discount * t) * p.pop n *
            (x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * p.wage -
          2 * (p.theta / p.sigmaS n) * p.beta n n * z (sNoiseIdx n) * x (iStateIdx n) -
          ∑ j ∈ Finset.univ.erase n, p.theta * (1 - p.theta * ℓ j) *
            ((p.beta n j / p.sigmaS n) * z (sNoiseIdx n) * x (iStateIdx j) +
              (p.beta j n / p.sigmaS j) * z (sNoiseIdx j) * x (iStateIdx n))) * ℓStar +
        Real.exp (-p.discount * t) * p.pop n * p.deathWeight *
          (p.deathRate * x (iStateIdx n) * p.deathCost +
            p.hospRate * x (iStateIdx n) * p.hospCost) := rfl

/-- Semilinear Feynman–Kac PDE residual `\eqref{def:PDE-FK}` for player `n`. -/
def dfpFeynmanKacResidual {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (dtV : ℝ) (gradV : Fin (3 * N) → ℝ)
    (hessV : Fin (3 * N) → Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (ℓStar : ℝ) : ℝ :=
  dtV + seirDiffusionGenerator p x hessV +
    (∑ j : Fin (3 * N), dfpFkDrift p n x ℓ j * gradV j) +
    dfpFkDriver p n t x (seirDiffusionTransposeMul p x gradV) ℓ ℓStar

/-- Definitional unfolding of `Papers.arxiv_2012_06745.dfpFeynmanKacResidual`. -/
theorem dfpFeynmanKacResidual_def {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (dtV : ℝ) (gradV : Fin (3 * N) → ℝ)
    (hessV : Fin (3 * N) → Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (ℓStar : ℝ) :
    dfpFeynmanKacResidual p n t x dtV gradV hessV ℓ ℓStar =
      dtV + seirDiffusionGenerator p x hessV +
        (∑ j : Fin (3 * N), dfpFkDrift p n x ℓ j * gradV j) +
        dfpFkDriver p n t x (seirDiffusionTransposeMul p x gradV) ℓ ℓStar := rfl

/-- **Exact HJB–Feynman–Kac Hamiltonian identity** (Appendix A.2, lines 595–615):
whenever `\sigma_{s_j} \neq 0` for all `j : Fin N`, substituting `z = \Sigma(x)^T p` into
`\mu^{n,m+1} \cdot p + g^{n,m+1}(t, x, z; \ell^{-n})` recovers `H^n(t, x, (\ell^*, \ell^{-n}), p)`
identically for every `\ell^* \in \mathbb{R}`. -/
theorem dfpFkDrift_add_driver_eq_hamiltonian {N : ℕ} {p : SeirParams N}
    (hσ : ∀ j : Fin N, p.sigmaS j ≠ 0) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ : Fin N → ℝ) (grad : Fin (3 * N) → ℝ) (ℓStar : ℝ) :
    (∑ j : Fin (3 * N), dfpFkDrift p n x ℓ j * grad j) +
      dfpFkDriver p n t x (seirDiffusionTransposeMul p x grad) ℓ ℓStar =
    seirHamiltonianNoHealth p n t x (Function.update ℓ n ℓStar) grad := by
  rw [seirHamiltonianNoHealth_eq_quadratic]
  have hconst :
      (∑ j : Fin (3 * N), dfpFkDrift p n x ℓ j * grad j) +
        Real.exp (-p.discount * t) * p.pop n * p.deathWeight *
          (p.deathRate * x (iStateIdx n) * p.deathCost +
            p.hospRate * x (iStateIdx n) * p.hospCost) =
      dfpConstCoeff p n t x ℓ grad := by
    rw [dfpConstCoeff_def, seirHamiltonianNoHealth_apply, seirHamiltonian_apply]
    simp_rw [dfpFkDrift_eq_seirDrift]
    congr 1
    simp only [seirRunningCost_apply, Function.update_self]; ring
  have hσn : p.sigmaS n ≠ 0 := hσ n
  have hquad :
      (p.theta ^ 2 / p.sigmaS n) * p.beta n n *
          seirDiffusionTransposeMul p x grad (sNoiseIdx n) * x (iStateIdx n) =
      dfpQuadCoeff p x grad n := by
    rw [seirDiffusionTransposeMul_sNoiseIdx, dfpQuadCoeff_apply, dfpDiffMargin_apply]
    field_simp
  have hlin :
      (Real.exp (-p.discount * t) * p.pop n *
          (x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * p.wage -
        2 * (p.theta / p.sigmaS n) * p.beta n n *
          seirDiffusionTransposeMul p x grad (sNoiseIdx n) * x (iStateIdx n) -
        ∑ j ∈ Finset.univ.erase n, p.theta * (1 - p.theta * ℓ j) *
          ((p.beta n j / p.sigmaS n) *
              seirDiffusionTransposeMul p x grad (sNoiseIdx n) * x (iStateIdx j) +
            (p.beta j n / p.sigmaS j) *
              seirDiffusionTransposeMul p x grad (sNoiseIdx j) * x (iStateIdx n))) =
      dfpLinCoeff p n t x ℓ grad := by
    rw [dfpLinCoeff_def]
    have hdiag :
        2 * (p.theta / p.sigmaS n) * p.beta n n *
            seirDiffusionTransposeMul p x grad (sNoiseIdx n) * x (iStateIdx n) =
        2 * p.theta * dfpDiffMargin p x grad n n := by
      rw [seirDiffusionTransposeMul_sNoiseIdx, dfpDiffMargin_apply]; field_simp
    have hsum :
        (∑ j ∈ Finset.univ.erase n, p.theta * (1 - p.theta * ℓ j) *
          ((p.beta n j / p.sigmaS n) *
              seirDiffusionTransposeMul p x grad (sNoiseIdx n) * x (iStateIdx j) +
            (p.beta j n / p.sigmaS j) *
              seirDiffusionTransposeMul p x grad (sNoiseIdx j) * x (iStateIdx n))) =
        ∑ j ∈ Finset.univ.erase n, p.theta * (1 - p.theta * ℓ j) *
          (dfpDiffMargin p x grad j n + dfpDiffMargin p x grad n j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hσj : p.sigmaS j ≠ 0 := hσ j
      simp only [seirDiffusionTransposeMul_sNoiseIdx, dfpDiffMargin_apply]
      field_simp; ring
    rw [hdiag, hsum]
  rw [dfpFkDriver_def, hquad, hlin]
  linarith

/-- **Equivalence between the decoupled HJB PDE `\eqref{def:HJB-DFP}` and the semilinear
Feynman–Kac PDE `\eqref{def:PDE-FK}`** (Section 3, lines 310–325): whenever `\sigma_{s_j} \neq 0`
for all `j` and `dfpQuadCoeff p x gradV n > 0`, both PDE residuals are identical when evaluated
at `\ell^{n,m+1} = dfpOptimalLockdown`. -/
theorem seirDecoupledHJB_eq_feynmanKacPDE {N : ℕ} {p : SeirParams N}
    (hσ : ∀ j : Fin N, p.sigmaS j ≠ 0) {n : Fin N} {t : ℝ}
    {x : Fin (3 * N) → ℝ} {dtV : ℝ} {gradV : Fin (3 * N) → ℝ}
    {hessV : Fin (3 * N) → Fin (3 * N) → ℝ} {ℓ : Fin N → ℝ}
    (hA : 0 < dfpQuadCoeff p x gradV n) :
    seirDecoupledHJBResidual p n t x dtV gradV hessV ℓ =
      dfpFeynmanKacResidual p n t x dtV gradV hessV ℓ
        (dfpOptimalLockdown p n t x ℓ gradV) := by
  rw [seirDecoupledHJBResidual_def, dfpFeynmanKacResidual_def,
    sInf_seirHamiltonianNoHealth_eq hA,
    ← dfpFkDrift_add_driver_eq_hamiltonian hσ n t x ℓ gradV]
  ring

/-! ### 5. Non-Degenerate NY-NJ-PA Optimal Lockdown Witness -/

/-- **Concrete NY-NJ-PA optimal lockdown witness**: for `nyNjPaParams 100 0.99 180` at an
interior epidemic state (`s = 0.85, e = 0.03, i = 0.02`) and positive infection-vs-susceptible
marginal value (`\partial_{e_0} V - \partial_{s_0} V = 1.1 \cdot 10^6`), the quadratic coefficient
`A` is strictly positive, `dfpOptimalLockdown` lies strictly inside `(0, 1)`, and the decoupled
HJB residual matches the Feynman–Kac PDE residual identically. -/
theorem nyNjPa_dfpOptimalLockdown_witness :
    let p := nyNjPaParams 100 0.99 180
    let x : Fin (3 * 3) → ℝ := packState (fun _ ↦ 0.85) (fun _ ↦ 0.03) (fun _ ↦ 0.02)
    let grad : Fin (3 * 3) → ℝ :=
      packState (fun _ ↦ 1.0e5) (fun _ ↦ 1.2e6) (fun _ ↦ 1.5e6)
    let ℓ : Fin 3 → ℝ := fun _ ↦ 0.5
    0 < dfpQuadCoeff p x grad 0 ∧
    dfpOptimalLockdown p 0 10 x ℓ grad ∈ Set.Ioo (0 : ℝ) 1 ∧
    seirDecoupledHJBResidual p 0 10 x 0 grad (fun _ _ ↦ 0) ℓ =
      dfpFeynmanKacResidual p 0 10 x 0 grad (fun _ _ ↦ 0) ℓ
        (dfpOptimalLockdown p 0 10 x ℓ grad) := by
  intro p x grad ℓ
  have hσ : ∀ j : Fin 3, p.sigmaS j ≠ 0 := fun _ ↦ by
    simp [p, nyNjPaParams_sigmaS]; norm_num
  have hβ : 0 < p.beta 0 0 := nyNjPa_effectiveTransmissionRate_pos 0 0
  have hs : 0 < x (sStateIdx 0) := by simp [x]; norm_num
  have hi : 0 < x (iStateIdx 0) := by simp [x]; norm_num
  have hgrad : 0 < grad (eStateIdx 0) - grad (sStateIdx 0) := by simp [grad]; norm_num
  have hA : 0 < dfpQuadCoeff p x grad 0 :=
    dfpQuadCoeff_pos (by simp [p, nyNjPaParams_theta]; norm_num) hβ hs hi hgrad
  have hθ : p.theta ≠ 0 := by simp [p, nyNjPaParams_theta]; norm_num
  have hm : dfpDiffMargin p x grad 0 0 ≠ 0 := by
    rw [dfpDiffMargin_apply]; positivity
  have hclamp := dfpOptimalLockdown_eq_clamp_neg_div (n := 0) (t := 10) (ℓ := ℓ) hθ hm
  have her : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have hval :
      -dfpLinCoeff p 0 10 x ℓ grad / (2 * dfpQuadCoeff p x grad 0) ∈ Set.Ioo (0 : ℝ) 1 := by
    simp only [dfpLinCoeff_def, dfpQuadCoeff_apply, dfpDiffMargin_apply, her,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), p, x, grad, ℓ,
      nyNjPaParams_discount, nyNjPaParams_pop, nyNjPaParams_wage, nyNjPaParams_theta,
      nyNjPaParams_beta, effectiveTransmissionRate_apply, nyNjPaBeta0_def,
      nyNjPaTravelFraction_apply, nyNjPaPopulations_apply, packState_sStateIdx,
      packState_eStateIdx, packState_iStateIdx]
    constructor <;> norm_num
  refine ⟨hA, ?_, seirDecoupledHJB_eq_feynmanKacPDE hσ hA⟩
  rw [hclamp, min_eq_right hval.2.le, max_eq_right hval.1.le]
  exact hval

end Papers.arxiv_2012_06745

end
end
