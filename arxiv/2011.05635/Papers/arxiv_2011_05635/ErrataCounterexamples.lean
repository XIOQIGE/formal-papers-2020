module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sirendaoreji, "Exponential--Weierstrass
   type, exponential--Jacobi type and solitary type solutions to some conformable fractional
   equations", arXiv:2011.05635, https://arxiv.org/abs/2011.05635. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05635.JacobiExamples
public import Papers.arxiv_2011_05635.WeierstrassExamples

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

Formalizes concrete genuine-carrier counterexamples for each of the five statement discrepancies
in `main.tex` (`arXiv:2011.05635`), together with joint
non-vacuity witnesses for Examples 1--6.

## Main declarations

- `Papers.arxiv_2011_05635.kdvBurgersSol₁Printed`,
  `Papers.arxiv_2011_05635.kdvBurgersSol₁_printed_counterexample`: counterexample showing the
  printed prefactor `-12 / λ` in Example 1 (, p. 4) fails when `ν ≠ 1`.
- `Papers.arxiv_2011_05635.rlwBurgers_classical_vs_conformable_counterexample`: counterexample
  showing `rlwBurgersSol₂` fails `RLWBurgersClassicalPDE` (, p. 5) when `0 < α < 1`
  due to the classical mixed derivative `s u_{xxt}`.
- `Papers.arxiv_2011_05635.rlwBurgersSol₁Printed`,
  `Papers.arxiv_2011_05635.rlwBurgersSol₁_printed_counterexample`: counterexample showing the
  printed prefactor `-12 / q` in Example 3 (, p. 5) fails when `s ω ≠ 1`.
- `Papers.arxiv_2011_05635.mkdvBurgersSol₆_printed_sign_obstruction`,
  `Papers.arxiv_2011_05635.mkdvBurgersSol₆_repaired_nontrivial_witness`: proof that the printed
  side condition `s λ < 0` for `u₆` in Example 5 (, p. 7) yields strictly negative
  radicands `3 s / λ < 0` and `6 s / λ < 0` with no nonzero real amplitude solution, whereas
  `0 < s λ` yields a nonzero solution of (`eq3:14`).
- `Papers.arxiv_2011_05635.telegraphSol₉Printed`,
  `Papers.arxiv_2011_05635.telegraphSol₉_printed_counterexample`: counterexample showing the
  printed argument `η⁻` (without `1 / 2`) in `u₉` of Example 6 (, p. 9) fails the
  telegraph equation.
- `Papers.arxiv_2011_05635.examples_nonvacuity_witness`: joint satisfiability and non-constancy
  witnesses across Examples 1--6.

## Source correspondence

* `main.tex` (`arXiv:2011.05635`, ):
  -  (p. 4): `kdvBurgersSol₁Printed`, `kdvBurgersSol₁_printed_counterexample`.
  - , -- (p. 5):
    `rlwBurgers_classical_vs_conformable_counterexample`, `rlwBurgersSol₁Printed`,
    `rlwBurgersSol₁_printed_counterexample`.
  -  (p. 7): `mkdvBurgersSol₆_printed_sign_obstruction`,
    `mkdvBurgersSol₆_repaired_nontrivial_witness`.
  -  (pp. 8--9): `telegraphSol₉Printed`, `telegraphSol₉_printed_counterexample`.

## Formalization Notes

* Documents and proves counterexamples for all five statement discrepancies logged in
  `README.md#formalization-notes`.
-/

public noncomputable section

open Filter Topology

namespace Papers.arxiv_2011_05635

/-! ### Erratum 1: Missing factor `ν` in `u₁` of Example 1 (, p. 4) -/

/-- The printed formula for `u₁(x, t)` in Example 1 (, p. 4) with `-12 / λ` instead
of `-12 ν / λ`. -/
def kdvBurgersSol₁Printed (α β lam mu nu ω c₁ g₃ x t : ℝ) : ℝ :=
  -(12 / lam) * Real.exp (-(2 * mu / (5 * nu)) * waveCoord α β ω x t) *
    Real.weierstrassP ((5 * nu / mu) * Real.exp (-(mu / (5 * nu)) * waveCoord α β ω x t) + c₁)
      0 g₃ +
    (6 * mu ^ 2 - 25 * ω * nu) / (25 * lam * nu)

/-- Concrete counterexample showing `kdvBurgersSol₁Printed` fails the space--time fractional
KdV--Burgers equation (`eq3:1`) at `(α, β, λ, μ, ν, ω, c₁, g₃) =
(1/2, 1/2, 1, -5, 2, -1, 5/2, Real.equianharmonicG3)` and `(x, t) = (1/4, 1/4)`, where all
standing assumptions hold and the argument of `℘` is the pole-free half-period `1 / 2`. -/
theorem kdvBurgersSol₁_printed_counterexample :
    let α : ℝ := 1 / 2
    let β : ℝ := 1 / 2
    let lam : ℝ := 1
    let mu : ℝ := -5
    let nu : ℝ := 2
    let ω : ℝ := -1
    let c₁ : ℝ := 5 / 2
    let g₃ : ℝ := Real.equianharmonicG3
    let x : ℝ := 1 / 4
    let t : ℝ := 1 / 4
    (5 * nu / mu) * Real.exp (-(mu / (5 * nu)) * waveCoord α β ω x t) + c₁ = 1 / 2 ∧
    (1 / 2 : ℝ) ∉ Real.weierstrassPoleSet 0 g₃ ∧
    ¬ KdVBurgersEquation α β lam mu nu (kdvBurgersSol₁Printed α β lam mu nu ω c₁ g₃) x t := by
  intro α β lam mu nu ω c₁ g₃ x t
  have hwave : waveCoord α β ω x t = 0 := by
    rw [waveCoord_def]
    dsimp only [α, β, ω, x, t]
    have h4 : ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 2 := by
      rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  have harg : (5 * nu / mu) * Real.exp (-(mu / (5 * nu)) * waveCoord α β ω x t) + c₁ = 1 / 2 := by
    rw [hwave]
    dsimp only [mu, nu, c₁]
    norm_num
  refine ⟨harg, Real.one_half_notMem_weierstrassPoleSet_equianharmonic, ?_⟩
  have hpole : (5 * nu / mu) * Real.exp (-(mu / (5 * nu)) * waveCoord α β ω x t) + c₁ ∉
      Real.weierstrassPoleSet 0 g₃ := by
    rw [harg]
    exact Real.one_half_notMem_weierstrassPoleSet_equianharmonic
  have hrep := kdvBurgersSol₁_solves (α := α) (β := β) (lam := lam) (mu := mu) (nu := nu)
    (ω := ω) (c₁ := c₁) (g₃ := g₃) (x := x) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) Real.equianharmonicG3_ne_zero hpole
  let Urep : ℝ → ℝ := fun ξ ↦
    kdvBurgersParamA0 lam mu nu ω +
      kdvBurgersParamA1 lam nu 1 *
        auxWeierstrassSol (kdvBurgersParamA mu nu) 1 (-c₁) g₃ ξ
  let Uprt : ℝ → ℝ := fun ξ ↦ (1 / 2) * Urep ξ + 2
  have hfun_rep : kdvBurgersSol₁ α β lam mu nu ω c₁ g₃ =
      fun x' t' ↦ Urep (waveCoord α β ω x' t') := by
    ext x' t'
    exact kdvBurgersSol₁_eq_ansatz (mu := mu) (by norm_num) α β lam nu ω c₁ g₃ x' t'
  have hfun_prt : kdvBurgersSol₁Printed α β lam mu nu ω c₁ g₃ =
      fun x' t' ↦ Uprt (waveCoord α β ω x' t') := by
    ext x' t'
    have h1 := kdvBurgersSol₁_eq_ansatz (mu := mu) (by norm_num) α β lam nu ω c₁ g₃ x' t'
    unfold kdvBurgersSol₁Printed at ⊢
    rw [kdvBurgersSol₁_def] at h1
    dsimp only [Uprt, Urep, lam, mu, nu, ω] at h1 ⊢
    linarith
  have hUrep3 : ContDiffAt ℝ 3 Urep (waveCoord α β ω x t) := by
    have hpole' : Real.exp (kdvBurgersParamA mu nu * waveCoord α β ω x t) /
        kdvBurgersParamA mu nu + -c₁ ∉ Real.weierstrassPoleSet 0 g₃ := by
      rw [hwave, kdvBurgersParamA_def]
      dsimp only [mu, nu, c₁]
      have hval : Real.exp (-(-5 : ℝ) / (5 * 2) * 0) / (-(-5 : ℝ) / (5 * 2)) + -(5 / 2) =
          -(1 / 2 : ℝ) := by norm_num [Real.exp_zero]
      rw [hval, Real.neg_mem_weierstrassPoleSet_iff]
      exact Real.one_half_notMem_weierstrassPoleSet_equianharmonic
    exact contDiffAt_const.add
      (contDiffAt_const.mul
        ((contDiffAt_auxWeierstrassSol Real.equianharmonicG3_ne_zero hpole').of_le le_top))
  have hUprt3 : ContDiffAt ℝ 3 Uprt (waveCoord α β ω x t) :=
    (contDiffAt_const.mul hUrep3).add contDiffAt_const
  rw [hfun_rep] at hrep
  rw [kdvBurgersEquation_def] at hrep
  have hd1 := hUrep3.differentiableAt (by norm_num)
  have hd2 : ContDiffAt ℝ 2 Urep (waveCoord α β ω x t) := hUrep3.of_le (by norm_num)
  have hd2' :
      ContDiffAt ℝ 2 Urep (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x t) := by
    rwa [← waveCoord_eq_conformableSpaceTimeWaveCoord]
  have hd1' :
      DifferentiableAt ℝ Urep (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x t) := by
    rwa [← waveCoord_eq_conformableSpaceTimeWaveCoord]
  have hUrep3' :
      ContDiffAt ℝ 3 Urep (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x t) := by
    rwa [← waveCoord_eq_conformableSpaceTimeWaveCoord]
  have hfn_rep : (fun x' t' ↦ Urep (waveCoord α β ω x' t')) =
      fun x' t' ↦ Urep (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x' t') := by
    ext x' t'; rw [waveCoord_eq_conformableSpaceTimeWaveCoord]
  rw [hfn_rep, FractionalCalculus.conformableDerivT_wave_real (by norm_num) (by norm_num) hd1',
    FractionalCalculus.conformableDerivX_wave (by norm_num) (by norm_num) hd1',
    FractionalCalculus.iteratedConformableDerivX_wave (n := 2) (by norm_num) (by norm_num) hd2',
    FractionalCalculus.iteratedConformableDerivX_wave (n := 3) (by norm_num) (by norm_num) hUrep3']
    at hrep
  intro hprt
  rw [hfun_prt] at hprt
  rw [kdvBurgersEquation_def] at hprt
  have hd1p' :
      DifferentiableAt ℝ Uprt (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x t) := by
    rw [← waveCoord_eq_conformableSpaceTimeWaveCoord]; exact hUprt3.differentiableAt (by norm_num)
  have hd2p' :
      ContDiffAt ℝ 2 Uprt (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x t) := by
    rw [← waveCoord_eq_conformableSpaceTimeWaveCoord]; exact hUprt3.of_le (by norm_num)
  have hUprt3' :
      ContDiffAt ℝ 3 Uprt (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x t) := by
    rwa [← waveCoord_eq_conformableSpaceTimeWaveCoord]
  have hfn_prt : (fun x' t' ↦ Uprt (waveCoord α β ω x' t')) =
      fun x' t' ↦ Uprt (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x' t') := by
    ext x' t'; rw [waveCoord_eq_conformableSpaceTimeWaveCoord]
  rw [hfn_prt, FractionalCalculus.conformableDerivT_wave_real (by norm_num) (by norm_num) hd1p',
    FractionalCalculus.conformableDerivX_wave (by norm_num) (by norm_num) hd1p',
    FractionalCalculus.iteratedConformableDerivX_wave (n := 2) (by norm_num) (by norm_num) hd2p',
    FractionalCalculus.iteratedConformableDerivX_wave (n := 3) (by norm_num) (by norm_num) hUprt3']
    at hprt
  have hd_prt : deriv Uprt (waveCoord α β ω x t) = (1 / 2) * deriv Urep (waveCoord α β ω x t) := by
    dsimp only [Uprt]
    rw [deriv_add_const, deriv_const_mul_field]
  have hd2_prt : iteratedDeriv 2 Uprt (waveCoord α β ω x t) =
      (1 / 2) * iteratedDeriv 2 Urep (waveCoord α β ω x t) := by
    dsimp only [Uprt]
    have hconst : (fun ξ ↦ 1 / 2 * Urep ξ + 2) = fun ξ ↦ 2 + (1 / 2) * Urep ξ := by
      ext ξ; ring
    rw [hconst, iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field]
  have hd3_prt : iteratedDeriv 3 Uprt (waveCoord α β ω x t) =
      (1 / 2) * iteratedDeriv 3 Urep (waveCoord α β ω x t) := by
    dsimp only [Uprt]
    have hconst : (fun ξ ↦ 1 / 2 * Urep ξ + 2) = fun ξ ↦ 2 + (1 / 2) * Urep ξ := by
      ext ξ; ring
    rw [hconst, iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field]
  rw [← waveCoord_eq_conformableSpaceTimeWaveCoord] at hrep hprt
  have hUprt_val : Uprt (waveCoord α β ω x t) = (1 / 2) * Urep (waveCoord α β ω x t) + 2 := rfl
  rw [hUprt_val, hd_prt, hd2_prt, hd3_prt] at hprt
  dsimp only [lam, mu, nu, ω] at hrep hprt
  have hres :
      (1 - (1 / 4) * Urep (waveCoord α β ω x t)) * deriv Urep (waveCoord α β ω x t) = 0 := by
    linarith
  have hval0 : Urep (waveCoord α β ω x t) = 4 - 24 * Real.weierstrassP (1 / 2) 0 g₃ := by
    rw [hwave]
    dsimp only [Urep]
    rw [kdvBurgersParamA0_def, kdvBurgersParamA1_def, kdvBurgersParamA_def, auxWeierstrassSol_def]
    dsimp only [lam, mu, nu, ω, c₁]
    have hp_even : Real.weierstrassP (-1 / 2) 0 g₃ = Real.weierstrassP (1 / 2) 0 g₃ := by
      simp [neg_div]
    norm_num [Real.exp_zero, hp_even]
    ring
  have hder0 : deriv Urep (waveCoord α β ω x t) = -24 * Real.weierstrassP (1 / 2) 0 g₃ := by
    rw [hwave]
    have hP_smooth : ContDiffAt ℝ ⊤ (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2) :=
      Real.contDiffAt_weierstrassP
        (Real.equianharmonic_discriminant_ne_zero Real.equianharmonicG3_ne_zero)
        Real.one_half_notMem_weierstrassPoleSet_equianharmonic
    have hz : HasDerivAt (fun s : ℝ ↦ (5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * s) / (1 / 2))
        (-1) 0 := by
      have hmul : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (1 / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
      have he : HasDerivAt (fun s : ℝ ↦ Real.exp ((1 / 2 : ℝ) * s))
          (Real.exp ((1 / 2 : ℝ) * 0) * (1 / 2)) 0 :=
        (Real.hasDerivAt_exp ((1 / 2 : ℝ) * 0)).comp 0 hmul
      refine ((he.div_const (1 / 2)).const_sub (5 / 2)).congr_deriv ?_
      norm_num [Real.exp_zero]
    have hcomp : HasDerivAt
        (fun s : ℝ ↦ Real.weierstrassP ((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * s) / (1 / 2)) 0 g₃)
        (deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2) * (-1)) 0 := by
      have hp0 : HasDerivAt (fun w ↦ Real.weierstrassP w 0 g₃)
          (deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2)) (1 / 2) :=
        (hP_smooth.differentiableAt (by simp)).hasDerivAt
      have hpt0 : (1 / 2 : ℝ) = (5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * 0) / (1 / 2) := by
        norm_num [Real.exp_zero]
      have hp1 : HasDerivAt (fun w ↦ Real.weierstrassP w 0 g₃)
          (deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2))
          ((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * 0) / (1 / 2)) :=
        Eq.rec (motive := fun pt _ ↦ HasDerivAt (fun w ↦ Real.weierstrassP w 0 g₃)
          (deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2)) pt) hp0 hpt0
      exact hp1.comp 0 hz
    have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * (1 / 2 : ℝ) * s)) 1 0 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * (1 / 2 : ℝ) * s) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * (1 / 2 : ℝ))
      have he := (Real.hasDerivAt_exp (2 * (1 / 2 : ℝ) * 0)).comp 0 hlin
      exact he.congr_deriv (by norm_num [Real.exp_zero])
    have hmul : HasDerivAt
        (fun s : ℝ ↦ Real.exp (2 * (1 / 2 : ℝ) * s) *
          Real.weierstrassP ((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * s) / (1 / 2)) 0 g₃)
        (1 * Real.weierstrassP ((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * 0) / (1 / 2)) 0 g₃ +
          Real.exp (2 * (1 / 2 : ℝ) * 0) *
            (deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2) * (-1))) 0 :=
      hexp2.mul hcomp
    have hU_eq : Urep = fun s : ℝ ↦ 4 + (-24) *
        (Real.exp (2 * (1 / 2 : ℝ) * s) *
          Real.weierstrassP ((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * s) / (1 / 2)) 0 g₃) := by
      ext s
      dsimp only [Urep]
      rw [kdvBurgersParamA0_def, kdvBurgersParamA1_def, kdvBurgersParamA_def, auxWeierstrassSol_def]
      dsimp only [lam, mu, nu, ω, c₁]
      have hneg : Real.exp (-(-5 : ℝ) / (5 * 2) * s) / (-(-5 : ℝ) / (5 * 2)) + -(5 / 2) =
          -((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * s) / (1 / 2)) := by
        have hs : -(-5 : ℝ) / (5 * 2) = (1 / 2 : ℝ) := by norm_num
        rw [hs]
        ring
      rw [hneg, Real.weierstrassP_neg]
      norm_num
      ring
    rw [hU_eq, deriv_const_add, deriv_const_mul_field, hmul.deriv]
    have hd_half : deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2) = 0 :=
      Real.deriv_weierstrassP_equianharmonic_one_half
    dsimp only [g₃] at hd_half ⊢
    rw [hd_half]
    norm_num [Real.exp_zero]
  rw [hval0, hder0] at hres
  have hp0 := Real.weierstrassP_equianharmonic_one_half_ne_zero
  dsimp only [g₃] at hres
  have hsq : Real.weierstrassP (1 / 2) 0 Real.equianharmonicG3 ^ 2 = 0 := by linarith
  exact hp0 (sq_eq_zero_iff.mp hsq)

/-! ### Errata 2 & 3: RLW--Burgers classical mixed term `s u_{xxt}` and `-12 / q` prefactor
    (, p. 5) -/

/-- Counterexample showing `rlwBurgersSol₂` fails `RLWBurgersClassicalPDE` (`eq3:8`) when
`0 < α < 1` (while solving `RLWBurgersConformablePDE`), because `∂_t(u_{xx}) = ω t^{α - 1} U'''`
differs from `D_t^α(u_{xx}) = ω U'''` for `t ≠ 1`. -/
theorem rlwBurgers_classical_vs_conformable_counterexample :
    let α : ℝ := 1 / 2
    let p : ℝ := 0
    let q : ℝ := 1
    let r : ℝ := 5
    let s : ℝ := 1
    let ω : ℝ := -1
    let x : ℝ := 4
    let t : ℝ := 4
    RLWBurgersConformablePDE α p q r s (rlwBurgersSol₂ α p q r s ω) x t ∧
    ¬ RLWBurgersClassicalPDE α p q r s (rlwBurgersSol₂ α p q r s ω) x t := by
  intro α p q r s ω x t
  refine ⟨rlwBurgersSol₂_solves (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), ?_⟩
  let U : ℝ → ℝ := fun u ↦ rlwBurgersParamA0 p q r s ω +
    rlwBurgersParamA1 q s ω 1 * auxTanhQuadSol (rlwBurgersParamA r s ω) 1 u
  have hF3 : ContDiffAt ℝ 3 (auxTanhQuadSol (rlwBurgersParamA r s ω) 1)
      (x + ω * (t ^ α / α)) :=
    ((contDiff_auxTanhQuadSol _ _).contDiffAt).of_le le_top
  have hU3 : ContDiffAt ℝ 3 U (x + ω * (t ^ α / α)) :=
    contDiffAt_const.add (contDiffAt_const.mul hF3)
  have hfun : rlwBurgersSol₂ α p q r s ω = fun x' t' ↦ U (x' + ω * (t' ^ α / α)) := by
    ext x' t'
    exact rlwBurgersSol₂_eq_ansatz (by norm_num) (by norm_num) (by norm_num) α p r x' t'
  intro hcl
  have hconf := rlwBurgersSol₂_solves (α := α) (p := p) (q := q) (r := r) (s := s) (ω := ω)
    (x := x) (t := t) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hfun] at hcl hconf
  rw [rlwBurgersClassicalPDE_def] at hcl
  rw [rlwBurgersConformablePDE_def] at hconf
  have hmix_cl := FractionalCalculus.deriv_iteratedDeriv_wave_x_t (U := U) (n := 2) (α := α)
    (ω := ω) (x := x) (t := t) (by norm_num) (by norm_num) hU3
  have hmix_cf := FractionalCalculus.conformableDeriv_iteratedDeriv_two_wave_x_real (U := U)
    (α := α) (ω := ω) (x := x) (t := t) (by norm_num) (by norm_num) hU3
  simp only [smul_eq_mul] at hmix_cl
  rw [hmix_cl] at hcl
  rw [hmix_cf] at hconf
  have hdiff : s * (ω * t ^ (α - 1) - ω) * iteratedDeriv 3 U (x + ω * (t ^ α / α)) = 0 := by
    linarith
  have hphase : x + ω * (t ^ α / α) = 0 := by
    dsimp only [α, ω, x, t]
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  have hfactor : s * (ω * t ^ (α - 1) - ω) = 1 / 2 := by
    dsimp only [α, s, ω, t]
    have h4 : (4 : ℝ) ^ ((1 / 2 : ℝ) - 1) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [h4]
    norm_num
  rw [hfactor, hphase] at hdiff
  have hev_ode : ∀ᶠ u in 𝓝 (0 : ℝ),
      SatisfiesAuxRiccatiWeierstrassODE (auxTanhQuadSol 1 1) 1 1 u :=
    Eventually.of_forall fun u ↦ auxTanhQuadSol_satisfiesODE one_ne_zero u
  have hF3_0 : ContDiffAt ℝ 3 (auxTanhQuadSol 1 1) 0 :=
    ((contDiff_auxTanhQuadSol 1 1).contDiffAt).of_le le_top
  have h3 := iteratedDeriv_three_of_auxRiccatiWeierstrass hF3_0 hev_ode
  have hdF0 : deriv (auxTanhQuadSol 1 1) 0 = 3 / 2 := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) * u / 2) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (1 : ℝ)).div_const 2
    have ht0 : HasDerivAt (fun u : ℝ ↦ Real.tanh ((1 : ℝ) * u / 2)) (1 / 2) 0 := by
      have h := (Real.hasDerivAt_tanh ((1 : ℝ) * 0 / 2)).comp 0 hlin
      exact h.congr_deriv (by norm_num)
    have hF0 : HasDerivAt (auxTanhQuadSol 1 1) (3 / 2) 0 := by
      have hfun_aux : auxTanhQuadSol 1 1 =
          fun u : ℝ ↦ (3 * (1 : ℝ) ^ 2 / (2 * 1)) * (1 + Real.tanh ((1 : ℝ) * u / 2)) ^ 2 := by
        ext u; rw [auxTanhQuadSol_def]
      rw [hfun_aux]
      have hp : HasDerivAt (fun x : ℝ ↦ (1 + Real.tanh ((1 : ℝ) * x / 2)) ^ 2) 1 0 :=
        ((ht0.const_add 1).pow 2).congr_deriv (by norm_num)
      exact (hp.const_mul (3 * (1 : ℝ) ^ 2 / (2 * 1))).congr_deriv (by norm_num)
    exact hF0.deriv
  have hF0_val : auxTanhQuadSol 1 1 0 = 3 / 2 := by
    rw [auxTanhQuadSol_def]
    norm_num
  rw [hF0_val, hdF0] at h3
  have hU3_0 : iteratedDeriv 3 U 0 = 2 * iteratedDeriv 3 (auxTanhQuadSol 1 1) 0 := by
    have hU_eq : U = fun u ↦ rlwBurgersParamA0 p q r s ω + 2 * auxTanhQuadSol 1 1 u := by
      ext u
      dsimp only [U]
      rw [rlwBurgersParamA1_def, rlwBurgersParamA_def]
      dsimp only [q, r, s, ω]
      norm_num
    rw [hU_eq, iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field]
  rw [hU3_0, h3] at hdiff
  norm_num at hdiff

/-- The printed formula for `u₁(x, t)` in Example 3 (, p. 5) with `-12 / q` instead
of `-12 s ω / q`. -/
def rlwBurgersSol₁Printed (α p q r s ω c₁ g₃ x t : ℝ) : ℝ :=
  -(12 / q) * Real.exp (-(2 * r / (5 * s * ω)) * (x + ω * t ^ α / α)) *
    Real.weierstrassP ((5 * s * ω / r) * Real.exp (-(r / (5 * s * ω)) * (x + ω * t ^ α / α)) + c₁)
      0 g₃ -
    (25 * s * ω ^ 2 + 25 * p * s * ω - 6 * r ^ 2) / (25 * q * s * ω)

/-- Counterexample showing `rlwBurgersSol₁Printed` fails `RLWBurgersConformablePDE` (and
`RLWBurgersODE` (`eq3:9`)) when `s * ω ≠ 1`. -/
theorem rlwBurgersSol₁_printed_counterexample :
    let α : ℝ := 1 / 2
    let p : ℝ := -2
    let q : ℝ := 1
    let r : ℝ := 5
    let s : ℝ := 2
    let ω : ℝ := -1
    let c₁ : ℝ := 5 / 2
    let g₃ : ℝ := Real.equianharmonicG3
    let x : ℝ := 4
    let t : ℝ := 4
    (5 * s * ω / r) * Real.exp (-(r / (5 * s * ω)) * (x + ω * t ^ α / α)) + c₁ = 1 / 2 ∧
    ¬ RLWBurgersConformablePDE α p q r s (rlwBurgersSol₁Printed α p q r s ω c₁ g₃) x t := by
  intro α p q r s ω c₁ g₃ x t
  have hphase : x + ω * t ^ α / α = 0 := by
    dsimp only [α, ω, x, t]
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  have harg :
      (5 * s * ω / r) * Real.exp (-(r / (5 * s * ω)) * (x + ω * t ^ α / α)) + c₁ = 1 / 2 := by
    rw [hphase]
    dsimp only [r, s, ω, c₁]
    norm_num
  refine ⟨harg, ?_⟩
  have hpole : (5 * s * ω / r) * Real.exp (-(r / (5 * s * ω)) * (x + ω * t ^ α / α)) + c₁ ∉
      Real.weierstrassPoleSet 0 g₃ := by
    rw [harg]
    exact Real.one_half_notMem_weierstrassPoleSet_equianharmonic
  have hrep := rlwBurgersSol₁_solves (α := α) (p := p) (q := q) (r := r) (s := s) (ω := ω)
    (c₁ := c₁) (g₃ := g₃) (x := x) (t := t)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    Real.equianharmonicG3_ne_zero hpole
  let Urep : ℝ → ℝ := fun u ↦ rlwBurgersParamA0 p q r s ω +
    rlwBurgersParamA1 q s ω 1 * auxWeierstrassSol (rlwBurgersParamA r s ω) 1 (-c₁) g₃ u
  let Uprt : ℝ → ℝ := fun u ↦ -(1 / 2) * Urep u
  have hfun_rep : rlwBurgersSol₁ α p q r s ω c₁ g₃ =
      fun x' t' ↦ Urep (x' + ω * (t' ^ α / α)) := by
    ext x' t'
    exact rlwBurgersSol₁_eq_ansatz (r := r) (by norm_num) α p q s ω c₁ g₃ x' t'
  have hfun_prt : rlwBurgersSol₁Printed α p q r s ω c₁ g₃ =
      fun x' t' ↦ Uprt (x' + ω * (t' ^ α / α)) := by
    ext x' t'
    have h1 := rlwBurgersSol₁_eq_ansatz (r := r) (by norm_num) α p q s ω c₁ g₃ x' t'
    unfold rlwBurgersSol₁Printed at ⊢
    rw [rlwBurgersSol₁_def] at h1
    dsimp only [Uprt, Urep, p, q, r, s, ω] at h1 ⊢
    linarith
  have hUrep3 : ContDiffAt ℝ 3 Urep (x + ω * (t ^ α / α)) := by
    have hpole' : Real.exp (rlwBurgersParamA r s ω * (x + ω * (t ^ α / α))) /
        rlwBurgersParamA r s ω + -c₁ ∉ Real.weierstrassPoleSet 0 g₃ := by
      have hphase' : x + ω * (t ^ α / α) = 0 := by simpa [mul_div_assoc] using hphase
      rw [hphase', rlwBurgersParamA_def]
      dsimp only [r, s, ω, c₁]
      have hval : Real.exp (-(5 : ℝ) / (5 * 2 * -1) * 0) / (-(5 : ℝ) / (5 * 2 * -1)) + -(5 / 2) =
          -(1 / 2 : ℝ) := by norm_num [Real.exp_zero]
      rw [hval, Real.neg_mem_weierstrassPoleSet_iff]
      exact Real.one_half_notMem_weierstrassPoleSet_equianharmonic
    exact contDiffAt_const.add
      (contDiffAt_const.mul
        ((contDiffAt_auxWeierstrassSol Real.equianharmonicG3_ne_zero hpole').of_le le_top))
  have hUprt3 : ContDiffAt ℝ 3 Uprt (x + ω * (t ^ α / α)) :=
    contDiffAt_const.mul hUrep3
  rw [hfun_rep] at hrep
  rw [rlwBurgersConformablePDE_def] at hrep
  have hd1 := hUrep3.differentiableAt (by norm_num)
  rw [show FractionalCalculus.conformableDerivT α
        (fun x' t' ↦ Urep (x' + ω * (t' ^ α / α))) x t =
        ω * deriv Urep (x + ω * (t ^ α / α)) by
      simpa [FractionalCalculus.conformableDerivT_def, waveCoord_one_right] using
        FractionalCalculus.conformableDerivT_wave_real (β := 1) (by norm_num) (by norm_num)
          (by simpa using hd1),
    FractionalCalculus.deriv_wave_x hd1,
    FractionalCalculus.iteratedDeriv_wave_x (U := Urep) 2 α ω x t,
    FractionalCalculus.conformableDeriv_iteratedDeriv_two_wave_x_real
      (by norm_num) (by norm_num) hUrep3] at hrep
  intro hprt
  rw [hfun_prt] at hprt
  rw [rlwBurgersConformablePDE_def] at hprt
  have hd1p := hUprt3.differentiableAt (by norm_num)
  rw [show FractionalCalculus.conformableDerivT α
        (fun x' t' ↦ Uprt (x' + ω * (t' ^ α / α))) x t =
        ω * deriv Uprt (x + ω * (t ^ α / α)) by
      simpa [FractionalCalculus.conformableDerivT_def, waveCoord_one_right] using
        FractionalCalculus.conformableDerivT_wave_real (β := 1) (by norm_num) (by norm_num)
          (by simpa using hd1p),
    FractionalCalculus.deriv_wave_x hd1p,
    FractionalCalculus.iteratedDeriv_wave_x (U := Uprt) 2 α ω x t,
    FractionalCalculus.conformableDeriv_iteratedDeriv_two_wave_x_real
      (by norm_num) (by norm_num) hUprt3] at hprt
  have hd_prt : deriv Uprt (x + ω * (t ^ α / α)) = -(1 / 2) * deriv Urep (x + ω * (t ^ α / α)) := by
    dsimp only [Uprt]; rw [deriv_const_mul_field]
  have hd2_prt : iteratedDeriv 2 Uprt (x + ω * (t ^ α / α)) =
      -(1 / 2) * iteratedDeriv 2 Urep (x + ω * (t ^ α / α)) := by
    dsimp only [Uprt]; rw [iteratedDeriv_const_mul_field]
  have hd3_prt : iteratedDeriv 3 Uprt (x + ω * (t ^ α / α)) =
      -(1 / 2) * iteratedDeriv 3 Urep (x + ω * (t ^ α / α)) := by
    dsimp only [Uprt]; rw [iteratedDeriv_const_mul_field]
  rw [hd_prt, hd2_prt, hd3_prt] at hprt
  dsimp only [Uprt, p, q, r, s, ω] at hrep hprt
  have hres : Urep (x + ω * (t ^ α / α)) * deriv Urep (x + ω * (t ^ α / α)) = 0 := by
    linarith
  have hval0 : Urep (x + ω * (t ^ α / α)) = 24 * Real.weierstrassP (1 / 2) 0 g₃ := by
    rw [show x + ω * (t ^ α / α) = 0 by simpa [mul_div_assoc] using hphase]
    dsimp only [Urep]
    rw [rlwBurgersParamA0_def, rlwBurgersParamA1_def, rlwBurgersParamA_def, auxWeierstrassSol_def]
    dsimp only [p, q, r, s, ω, c₁]
    have hp_even : Real.weierstrassP (-1 / 2) 0 g₃ = Real.weierstrassP (1 / 2) 0 g₃ := by
      simp [neg_div]
    norm_num [Real.exp_zero, hp_even]
    ring
  have hder0 : deriv Urep (x + ω * (t ^ α / α)) = 24 * Real.weierstrassP (1 / 2) 0 g₃ := by
    rw [show x + ω * (t ^ α / α) = 0 by simpa [mul_div_assoc] using hphase]
    have hP_smooth : ContDiffAt ℝ ⊤ (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2) :=
      Real.contDiffAt_weierstrassP
        (Real.equianharmonic_discriminant_ne_zero Real.equianharmonicG3_ne_zero)
        Real.one_half_notMem_weierstrassPoleSet_equianharmonic
    have hz : HasDerivAt (fun u : ℝ ↦ (5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * u) / (1 / 2))
        (-1) 0 := by
      have hmul : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * u) (1 / 2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
      have he : HasDerivAt (fun u : ℝ ↦ Real.exp ((1 / 2 : ℝ) * u))
          (Real.exp ((1 / 2 : ℝ) * 0) * (1 / 2)) 0 :=
        (Real.hasDerivAt_exp ((1 / 2 : ℝ) * 0)).comp 0 hmul
      refine ((he.div_const (1 / 2)).const_sub (5 / 2)).congr_deriv ?_
      norm_num [Real.exp_zero]
    have hcomp : HasDerivAt
        (fun u : ℝ ↦ Real.weierstrassP ((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * u) / (1 / 2)) 0 g₃)
        (deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2) * (-1)) 0 := by
      have hp0 : HasDerivAt (fun w ↦ Real.weierstrassP w 0 g₃)
          (deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2)) (1 / 2) :=
        (hP_smooth.differentiableAt (by simp)).hasDerivAt
      have hpt0 : (1 / 2 : ℝ) = (5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * 0) / (1 / 2) := by
        norm_num [Real.exp_zero]
      have hp1 : HasDerivAt (fun w ↦ Real.weierstrassP w 0 g₃)
          (deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2))
          ((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * 0) / (1 / 2)) :=
        Eq.rec (motive := fun pt _ ↦ HasDerivAt (fun w ↦ Real.weierstrassP w 0 g₃)
          (deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2)) pt) hp0 hpt0
      exact hp1.comp 0 hz
    have hexp2 : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * (1 / 2 : ℝ) * u)) 1 0 := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 2 * (1 / 2 : ℝ) * u) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * (1 / 2 : ℝ))
      exact ((Real.hasDerivAt_exp (2 * (1 / 2 : ℝ) * 0)).comp 0 hlin).congr_deriv
        (by norm_num [Real.exp_zero])
    have hmul : HasDerivAt
        (fun u : ℝ ↦ Real.exp (2 * (1 / 2 : ℝ) * u) *
          Real.weierstrassP ((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * u) / (1 / 2)) 0 g₃)
        (1 * Real.weierstrassP ((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * 0) / (1 / 2)) 0 g₃ +
          Real.exp (2 * (1 / 2 : ℝ) * 0) *
            (deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2) * (-1))) 0 :=
      hexp2.mul hcomp
    have hU_eq : Urep = fun u : ℝ ↦ 24 *
        (Real.exp (2 * (1 / 2 : ℝ) * u) *
          Real.weierstrassP ((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * u) / (1 / 2)) 0 g₃) := by
      ext u
      dsimp only [Urep]
      rw [rlwBurgersParamA0_def, rlwBurgersParamA1_def, rlwBurgersParamA_def, auxWeierstrassSol_def]
      dsimp only [p, q, r, s, ω, c₁]
      have hneg : Real.exp (-(5 : ℝ) / (5 * 2 * -1) * u) / (-(5 : ℝ) / (5 * 2 * -1)) + -(5 / 2) =
          -((5 / 2 : ℝ) - Real.exp ((1 / 2 : ℝ) * u) / (1 / 2)) := by
        have hs : -(5 : ℝ) / (5 * 2 * -1) = (1 / 2 : ℝ) := by norm_num
        rw [hs]
        ring
      rw [hneg, Real.weierstrassP_neg]
      norm_num
      ring
    rw [hU_eq, deriv_const_mul_field, hmul.deriv]
    have hd_half : deriv (fun w ↦ Real.weierstrassP w 0 g₃) (1 / 2) = 0 :=
      Real.deriv_weierstrassP_equianharmonic_one_half
    dsimp only [g₃] at hd_half ⊢
    rw [hd_half]
    norm_num [Real.exp_zero]
  rw [hval0, hder0] at hres
  have hp0 := Real.weierstrassP_equianharmonic_one_half_ne_zero
  dsimp only [g₃] at hres
  have hsq : Real.weierstrassP (1 / 2) 0 Real.equianharmonicG3 ^ 2 = 0 := by linarith
  exact hp0 (sq_eq_zero_iff.mp hsq)

/-! ### Erratum 4: Sign condition `s λ < 0` vs `s λ > 0` in `u₆` of Example 5 (,
    p. 7) -/

/-- When `s * lam < 0` (as printed at the end of `u₆` in Example 5, p. 7), both radicands
`3 * s / lam` and `6 * s / lam` in (`eq3:16`) and `u₆` are strictly negative, so no real square root
exists and the `c = -2` amplitude equation (`main.tex` line 399) has no nonzero real solution. -/
theorem mkdvBurgersSol₆_printed_sign_obstruction {lam s : ℝ} (hsl : s * lam < 0) :
    3 * s / lam < 0 ∧
    6 * s / lam < 0 ∧
    (¬ ∃ y : ℝ, y ^ 2 = 3 * s / lam) ∧
    (∀ a₁ : ℝ, lam * a₁ ^ 3 + 3 * (-2) * s * a₁ = 0 → a₁ = 0) := by
  have hneg3 : 3 * s / lam < 0 := by
    have hmul : (3 * s) * lam < 0 := by linarith
    by_cases hlam : 0 < lam
    · exact div_neg_of_neg_of_pos (by nlinarith) hlam
    · have hlam_neg : lam < 0 := lt_of_le_of_ne (not_lt.mp hlam) (right_ne_zero_of_mul hmul.ne)
      exact div_neg_of_pos_of_neg (by nlinarith) hlam_neg
  have hneg6 : 6 * s / lam < 0 := by
    rw [show 6 * s / lam = 2 * (3 * s / lam) by ring]
    linarith
  refine ⟨hneg3, hneg6, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    linarith [sq_nonneg y]
  · intro a₁ ha₁
    by_contra ha_ne
    have hfac : a₁ * (lam * a₁ ^ 2 - 6 * s) = 0 := by linear_combination ha₁
    rcases mul_eq_zero.mp hfac with rfl | hquad
    · exact ha_ne rfl
    · have hlam_ne : lam ≠ 0 := right_ne_zero_of_mul hsl.ne
      have ha_sq : a₁ ^ 2 = 6 * s / lam := by
        rw [eq_div_iff hlam_ne]
        linarith
      have hsq_pos : 0 < a₁ ^ 2 := sq_pos_of_ne_zero ha_ne
      linarith

/-- Under the repaired condition `0 < s * lam`, `3 * s / lam > 0`, the `c = -2` amplitude equation
has a nonzero real solution `a₁ = √(6 * s / lam)`, and `mkdvBurgersSol₆` produces a nonzero
solution of (`eq3:14`). -/
theorem mkdvBurgersSol₆_repaired_nontrivial_witness :
    (∀ {lam s : ℝ}, 0 < s * lam →
      0 < 3 * s / lam ∧ ∃ a₁ : ℝ, a₁ ≠ 0 ∧ lam * a₁ ^ 3 + 3 * (-2) * s * a₁ = 0) ∧
    (let α : ℝ := 1 / 2
     let lam : ℝ := 3
     let r : ℝ := 3
     let s : ℝ := 1
     let ε : ℝ := 1
     let c₂ : ℝ := TauCeti.Real.legendreK (√2 / 2) - √2 * Real.exp (-3)
     let x : ℝ := 1 / 4
     let t : ℝ := 1 / 4
     0 < s * lam ∧
     MKdVBurgersEquation α lam r s (mkdvBurgersSol₆ α lam r s ε c₂) x t ∧
     mkdvBurgersSol₆ α lam r s ε c₂ x t ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro lam s hsl
    have hpos3 : 0 < 3 * s / lam := by
      have hmul : 0 < (3 * s) * lam := by linarith
      by_cases hlam : 0 < lam
      · exact div_pos (by nlinarith) hlam
      · have hlam_neg : lam < 0 := lt_of_le_of_ne (not_lt.mp hlam) (right_ne_zero_of_mul hmul.ne')
        exact div_pos_of_neg_of_neg (by nlinarith) hlam_neg
    have hpos6 : 0 < 6 * s / lam := by
      rw [show 6 * s / lam = 2 * (3 * s / lam) by ring]
      linarith
    have hlam_ne : lam ≠ 0 := right_ne_zero_of_mul hsl.ne'
    refine ⟨hpos3, √(6 * s / lam), (Real.sqrt_pos.mpr hpos6).ne', ?_⟩
    calc
      lam * √(6 * s / lam) ^ 3 + 3 * (-2) * s * √(6 * s / lam)
        = (lam * √(6 * s / lam) ^ 2 - 6 * s) * √(6 * s / lam) := by ring
      _ = (lam * (6 * s / lam) - 6 * s) * √(6 * s / lam) := by
          rw [Real.sq_sqrt hpos6.le]
      _ = 0 := by field_simp [hlam_ne]; ring
  · intro α lam r s ε c₂ x t
    have hsl : 0 < s * lam := by dsimp only [s, lam]; norm_num
    have hsol : MKdVBurgersEquation α lam r s (mkdvBurgersSol₆ α lam r s ε c₂) x t :=
      mkdvBurgersSol₆_solves (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsl
        (by norm_num)
    have hphase : mkdvPhase α r s x t = 3 := by
      rw [mkdvPhase_def]
      dsimp only [α, r, s, x, t]
      have h4 : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
        rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [h4]
      norm_num
    have hval : mkdvBurgersSol₆ α lam r s ε c₂ x t = Real.exp (-3) * √2 := by
      rw [mkdvBurgersSol₆_def, hphase]
      dsimp only [α, lam, r, s, ε, c₂]
      have hcoeff : (3 * 1 / (3 * 1) : ℝ) * √(3 * 1 / 3) = 1 := by norm_num
      have harg : -(3 / (3 * 1) : ℝ) * 3 = -3 := by norm_num
      rw [hcoeff, harg, show √2 * Real.exp (-3) +
        (TauCeti.Real.legendreK (√2 / 2) - √2 * Real.exp (-3)) =
        TauCeti.Real.legendreK (√2 / 2) by ring,
        TauCeti.Real.jacobiSd_legendreK_lemniscatic]
      ring
    refine ⟨hsl, hsol, ?_⟩
    rw [hval]
    exact mul_ne_zero (Real.exp_ne_zero _) (by positivity)

/-! ### Erratum 5: Omitted factor `1 / 2` in `tanh`/`coth` of Example 6 (, pp. 8--9) -/

/-- The printed formula for `u₉(x, t)` in Example 6 (, p. 9) with `tanh(η⁻)` instead
of `tanh(η⁻ / 2)`. -/
def telegraphSol₉Printed (α mu nu ε x t : ℝ) : ℝ :=
  (ε / 2) * √(-(mu / nu)) * (1 + Real.tanh (telegraphEtaMinus α mu x t))

/-- Concrete counterexample showing `telegraphSol₉Printed` fails the space--time fractional
telegraph equation (`eq3:17`) at `(α, μ, ν, ε) = (1, -2/7, 2/7, 1)` and `(x, t) = (3/4, 1)`
(where `x > 0`, `t > 0`, `η⁻ = 0`, and all standing assumptions `μ < 0, ν > 0, ε = ±1` hold),
whereas the repaired solution `telegraphSol₉` solves (`eq3:17`). -/
theorem telegraphSol₉_printed_counterexample :
    let α : ℝ := 1
    let mu : ℝ := -2 / 7
    let nu : ℝ := 2 / 7
    let ε : ℝ := 1
    let x : ℝ := 3 / 4
    let t : ℝ := 1
    mu < 0 ∧ 0 < nu ∧
    TelegraphEquation α mu nu (telegraphSol₉ α mu nu ε) x t ∧
    ¬ TelegraphEquation α mu nu (telegraphSol₉Printed α mu nu ε) x t := by
  intro α mu nu ε x t
  refine ⟨by norm_num, by norm_num,
    telegraphSol₉_solves (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num), ?_⟩
  have hrat : mu / (9 * mu - 2) = 1 / 16 := by dsimp only [mu]; norm_num
  have hsqrt_rat : √(mu / (9 * mu - 2)) = 1 / 4 := by
    rw [hrat, show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_amp : √(-(mu / nu)) = 1 := by
    have hmn : -(mu / nu) = 1 := by dsimp only [mu, nu]; norm_num
    rw [hmn, Real.sqrt_one]
  have heta : ∀ x' t', telegraphEtaMinus α mu x' t' = (-4 / 7) * (x' + (-3 / 4) * t') := by
    intro x' t'
    rw [telegraphEtaMinus_def, hsqrt_rat]
    dsimp only [α, mu]
    simp only [Real.rpow_one]
    ring
  have hfun : telegraphSol₉Printed α mu nu ε =
      fun x' t' ↦ (1 / 2 : ℝ) * (1 + Real.tanh ((-4 / 7) * (x' + (-3 / 4) * t'))) := by
    ext x' t'
    unfold telegraphSol₉Printed
    rw [hsqrt_amp, heta]
    dsimp only [ε]
    ring
  intro hprt
  rw [hfun] at hprt
  rw [telegraphEquation_def] at hprt
  let U : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * (1 + Real.tanh ((-4 / 7) * u))
  have hU_smooth : ContDiff ℝ ⊤ U :=
    contDiff_const.mul
      (contDiff_const.add (Real.contDiff_tanh.comp (contDiff_const.mul contDiff_id)))
  have hcoord : ∀ x' t',
      FractionalCalculus.conformableSpaceTimeWaveCoord α α (-3 / 4) x' t' =
        x' + (-3 / 4) * t' := by
    intro x' t'
    rw [FractionalCalculus.conformableSpaceTimeWaveCoord_def]
    dsimp only [α]
    simp only [Real.rpow_one]
    ring
  have hU_eq : (fun x' t' ↦ (1 / 2 : ℝ) * (1 + Real.tanh ((-4 / 7) * (x' + (-3 / 4) * t')))) =
      fun x' t' ↦ U (FractionalCalculus.conformableSpaceTimeWaveCoord α α (-3 / 4) x' t') := by
    ext x' t'
    rw [hcoord]
  rw [hU_eq] at hprt
  have hd2 :=
    hU_smooth.contDiffAt (x := FractionalCalculus.conformableSpaceTimeWaveCoord α α (-3 / 4) x t)
  have hd1 := hd2.differentiableAt (by simp)
  rw [FractionalCalculus.iteratedConformableDerivT_wave_real (n := 2) (by norm_num) (by norm_num)
      (hd2.of_le le_top),
    FractionalCalculus.iteratedConformableDerivX_wave (n := 2) (by norm_num) (by norm_num)
      (hd2.of_le le_top),
    FractionalCalculus.conformableDerivT_wave_real (by norm_num) (by norm_num) hd1] at hprt
  have hw0 : FractionalCalculus.conformableSpaceTimeWaveCoord α α (-3 / 4) x t = 0 := by
    rw [hcoord]
    dsimp only [x, t]
    norm_num
  rw [hw0] at hprt
  have hd_u0 : deriv U 0 = -(2 / 7) := by
    have hlin : HasDerivAt (fun u : ℝ ↦ (-4 / 7 : ℝ) * u) (-4 / 7) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-4 / 7 : ℝ)
    have ht0 : HasDerivAt (fun u : ℝ ↦ Real.tanh ((-4 / 7 : ℝ) * u)) (-4 / 7) 0 := by
      have h := (Real.hasDerivAt_tanh ((-4 / 7 : ℝ) * 0)).comp 0 hlin
      exact h.congr_deriv (by norm_num)
    have hU0 : HasDerivAt U (-(2 / 7)) 0 := by
      have h := (ht0.const_add 1).const_mul (1 / 2 : ℝ)
      exact h.congr_deriv (by norm_num)
    exact hU0.deriv
  have hd2_u0 : iteratedDeriv 2 U 0 = 0 := by
    have hU1 : ∀ u, HasDerivAt U (-(2 / 7) * (1 - Real.tanh ((-4 / 7) * u) ^ 2)) u := by
      intro u
      have hlin : HasDerivAt (fun s : ℝ ↦ (-4 / 7 : ℝ) * s) (-4 / 7) u := by
        simpa using (hasDerivAt_id u).const_mul (-4 / 7 : ℝ)
      have ht : HasDerivAt (fun s : ℝ ↦ Real.tanh ((-4 / 7 : ℝ) * s))
          ((-4 / 7) * (1 - Real.tanh ((-4 / 7 : ℝ) * u) ^ 2)) u := by
        refine ((Real.hasDerivAt_tanh ((-4 / 7 : ℝ) * u)).comp u hlin).congr_deriv ?_
        rw [← Real.one_sub_tanh_sq]
        ring
      have hadd : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + Real.tanh ((-4 / 7 : ℝ) * s))
          ((-4 / 7) * (1 - Real.tanh ((-4 / 7 : ℝ) * u) ^ 2)) u :=
        ht.const_add 1
      have hmul := hadd.const_mul (1 / 2 : ℝ)
      exact hmul.congr_deriv (by ring)
    have hderiv_eq : deriv U =
        fun u ↦ -(2 / 7) * (1 - Real.tanh ((-4 / 7 : ℝ) * u) ^ 2) :=
      funext fun u ↦ (hU1 u).deriv
    have hlin0 : HasDerivAt (fun s : ℝ ↦ (-4 / 7 : ℝ) * s) (-4 / 7) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-4 / 7 : ℝ)
    have ht0 : HasDerivAt (fun s : ℝ ↦ Real.tanh ((-4 / 7 : ℝ) * s)) (-4 / 7) 0 := by
      have h := (Real.hasDerivAt_tanh ((-4 / 7 : ℝ) * 0)).comp 0 hlin0
      exact h.congr_deriv (by norm_num)
    have hp0 := ht0.pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, mul_zero, Real.tanh_zero] at hp0
    have hU2_0 : HasDerivAt (fun u ↦ -(2 / 7) * (1 - Real.tanh ((-4 / 7) * u) ^ 2)) 0 0 := by
      have hsub : HasDerivAt (fun u ↦ (1 : ℝ) - Real.tanh ((-4 / 7) * u) ^ 2) 0 0 := by
        simpa using hp0.const_sub 1
      simpa using hsub.const_mul (-(2 / 7 : ℝ))
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq,
      hU2_0.deriv]
  rw [hd_u0, hd2_u0] at hprt
  dsimp only [x, t, mu, nu] at hprt
  norm_num at hprt

/-! ### Non-vacuity and non-constancy witness across Examples 1--6 -/

/-- Joint non-vacuity and non-constancy witness for Examples 1--6 on non-degenerate fractional
orders `α = 1 / 2`, `β = 1 / 2` and elliptic parameters `g₃ = Real.equianharmonicG3 ≠ 0` and
`k = √2 / 2`. -/
theorem examples_nonvacuity_witness :
    KdVBurgersEquation (1 / 2) (1 / 2) 1 (-5) 2
      (kdvBurgersSol₁ (1 / 2) (1 / 2) 1 (-5) 2 (-1) (5 / 2) Real.equianharmonicG3) (1 / 4) (1 / 4) ∧
    FisherEquation (1 / 2) (fisherSol₂ (1 / 2)) 0 (1 / 4) ∧
    RLWBurgersConformablePDE (1 / 2) 0 1 5 2
      (rlwBurgersSol₁ (1 / 2) 0 1 5 2 (-1) (5 / 2) Real.equianharmonicG3) 4 4 ∧
    CahnAllenEquation (1 / 2) (cahnAllenSol₃ (1 / 2) 1 1) 0 (1 / 4) ∧
    MKdVBurgersEquation (1 / 2) 3 3 1 (mkdvBurgersSol₆ (1 / 2) 3 3 1 1 0) (1 / 4) (1 / 4) ∧
    TelegraphEquation (1 / 2) (-2 / 7) (2 / 7) (telegraphSol₃ (1 / 2) (-2 / 7) (2 / 7) 1)
      (1 / 4) (1 / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hwave : waveCoord (1 / 2) (1 / 2) (-1) (1 / 4) (1 / 4) = 0 := by
      rw [waveCoord_def]
      have h4 : ((1 / 4 : ℝ) ^ (1 / 2 : ℝ)) = 1 / 2 := by
        rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [h4]
      norm_num
    have hpole : (5 * (2 : ℝ) / (-5)) *
        Real.exp (-((-5 : ℝ) / (5 * 2)) * waveCoord (1 / 2) (1 / 2) (-1) (1 / 4) (1 / 4)) +
        5 / 2 ∉ Real.weierstrassPoleSet 0 Real.equianharmonicG3 := by
      rw [hwave]
      norm_num [Real.one_half_notMem_weierstrassPoleSet_equianharmonic]
    exact kdvBurgersSol₁_solves (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) Real.equianharmonicG3_ne_zero hpole
  · exact fisherSol₂_solves (by norm_num) (by norm_num)
  · have hphase : (4 : ℝ) + (-1) * (4 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) = 0 := by
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      norm_num
    have hpole : (5 * (2 : ℝ) * (-1) / 5) *
        Real.exp (-((5 : ℝ) / (5 * 2 * (-1))) *
          ((4 : ℝ) + (-1) * (4 : ℝ) ^ (1 / 2 : ℝ) / (1 / 2))) +
        5 / 2 ∉ Real.weierstrassPoleSet 0 Real.equianharmonicG3 := by
      rw [hphase]
      norm_num [Real.one_half_notMem_weierstrassPoleSet_equianharmonic]
    exact rlwBurgersSol₁_solves (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) Real.equianharmonicG3_ne_zero hpole
  · exact cahnAllenSol₃_solves (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact mkdvBurgersSol₆_solves (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact telegraphSol₃_solves (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num)

end Papers.arxiv_2011_05635
