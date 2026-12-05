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

public import Papers.arxiv_2011_05635.AuxiliaryMethod

/-!
# Exponential--Weierstrass and Solitary Solutions to Conformable Fractional PDEs

Formalizes Section 3, Examples 1, 2, and 3 of
Sirendaoreji (`arXiv:2011.05635`):
1. The space--time fractional KdV--Burgers equation (`eq3:1`), its traveling-wave ODE (`eq3:2`),
   parameter solution (`eq3:3`), and exponential--Weierstrass and solitary wave solutions
   `u₁, u₂, u₃`.
2. The time-fractional Fisher equation (`eq3:4`), its traveling-wave ODE (`eq3:5`), parameter
   branches (`eq3:6`) and (`eq3:7`), and six traveling-wave solutions `u₁, ..., u₆`.
3. The time-fractional RLW--Burgers equation (`eq3:8`), its traveling-wave ODE (`eq3:9`), parameter
   solution (`eq3:10`), and traveling-wave solutions `u₁, u₂, u₃` (both for the ODE / conformable
   dispersion model for all `α ≠ 0` and for the classical-dispersion PDE at `α = 1`).

## Main declarations

- `Papers.arxiv_2011_05635.KdVBurgersEquation`, `Papers.arxiv_2011_05635.KdVBurgersODE`,
  `Papers.arxiv_2011_05635.kdvBurgersSol₁`, `Papers.arxiv_2011_05635.kdvBurgersSol₂`,
  `Papers.arxiv_2011_05635.kdvBurgersSol₃`: Example 1 (`eq3:1`--`eq3:3`).
- `Papers.arxiv_2011_05635.FisherEquation`, `Papers.arxiv_2011_05635.FisherODE`,
  `Papers.arxiv_2011_05635.fisherSol₁`--`fisherSol₆`: Example 2 (`eq3:4`--`eq3:7`).
- `Papers.arxiv_2011_05635.RLWBurgersClassicalPDE`,
  `Papers.arxiv_2011_05635.RLWBurgersConformablePDE`, `Papers.arxiv_2011_05635.RLWBurgersODE`,
  `Papers.arxiv_2011_05635.rlwBurgersSol₁`, `Papers.arxiv_2011_05635.rlwBurgersSol₂`,
  `Papers.arxiv_2011_05635.rlwBurgersSol₃`: Example 3 (`eq3:8`--`eq3:10`).

## Source correspondence

* `main.tex` (`arXiv:2011.05635`, ):
  - , --: `KdVBurgersEquation`, `KdVBurgersODE`,
    `kdvBurgers_of_ode`, `kdvBurgers_algebraic_system`, `kdvBurgersSol₁`, `kdvBurgersSol₂`,
    `kdvBurgersSol₃`, `kdvBurgersSol₁_solves`, `kdvBurgersSol₂_solves`, `kdvBurgersSol₃_solves`.
  - , --: `FisherEquation`, `FisherODE`,
    `fisher_of_ode`, `fisher_profile_of_aux_pos`, `fisher_profile_of_aux_neg`,
    `fisherSol₁`--`fisherSol₆`, `fisherSol₁_solves`--`fisherSol₆_solves`.
  - , --: `RLWBurgersClassicalPDE`,
    `RLWBurgersConformablePDE`, `RLWBurgersODE`, `rlwBurgersConformable_of_ode`,
    `rlwBurgersClassical_of_ode_one`, `rlwBurgers_profile_of_aux`, `rlwBurgersSol₁`,
    `rlwBurgersSol₂`, `rlwBurgersSol₃`, `rlwBurgersSol₁_solves`, `rlwBurgersSol₂_solves`,
    `rlwBurgersSol₂_solves_classical_one`, `rlwBurgersSol₃_solves`.

## Formalization Notes

* In Example 1 (, p. 4), the prefactor of `u₁(x, t)` is printed as `-12 / λ` instead
  of `-12 ν / λ` (dropping the factor `ν` from `a₁ * (6 / b) = (-2 b ν / λ) * (6 / b)`).
  `kdvBurgersSol₁` incorporates the corrected prefactor `-12 ν / λ`; the unscaled `-12 / λ`
  formula is disproved in `Papers/arxiv_2011_05635/ErrataCounterexamples.lean`.
* In Example 3 (, p. 5), the PDE writes the classical mixed
  derivative `s u_{xxt}` while the reduced ODE writes `ω s u'''` (which agrees
  with `s D_t^α u_{xx}` for all `α ≠ 0`, and with `s u_{xxt}` at `α = 1`), and `u₁(x, t)` is
  printed with leading coefficient `-12 / q` instead of `-12 s ω / q`. Both discrepancies are
  witnessed by counterexamples in `Papers/arxiv_2011_05635/ErrataCounterexamples.lean`.
-/

public noncomputable section

open Filter Topology

namespace Papers.arxiv_2011_05635

/-! ### Example 1: Space--time fractional KdV--Burgers equation (, `eq3:1`--`eq3:3`) -/

/-- Space--time conformable fractional KdV--Burgers equation
`D_t^α u + λ u D_x^β u + μ D_x^{2β} u + ν D_x^{3β} u = 0` (`eq3:1`). -/
def KdVBurgersEquation (α β lam mu nu : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  FractionalCalculus.conformableDerivT α u x t +
    lam * u x t * FractionalCalculus.conformableDerivX β u x t +
    mu * FractionalCalculus.iteratedConformableDerivX 2 β u x t +
    nu * FractionalCalculus.iteratedConformableDerivX 3 β u x t = 0

/-- Definitional unfolding of `KdVBurgersEquation`. -/
lemma kdvBurgersEquation_def (α β lam mu nu : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    KdVBurgersEquation α β lam mu nu u x t ↔
      FractionalCalculus.conformableDerivT α u x t +
        lam * u x t * FractionalCalculus.conformableDerivX β u x t +
        mu * FractionalCalculus.iteratedConformableDerivX 2 β u x t +
        nu * FractionalCalculus.iteratedConformableDerivX 3 β u x t = 0 :=
  Iff.rfl

/-- Traveling-wave ODE `ω U' + λ U U' + μ U'' + ν U''' = 0` (`eq3:2`). -/
def KdVBurgersODE (lam mu nu ω : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : Prop :=
  ω * deriv U ξ + lam * U ξ * deriv U ξ +
    mu * iteratedDeriv 2 U ξ + nu * iteratedDeriv 3 U ξ = 0

/-- Traveling-wave reduction from (`eq3:2`) to (`eq3:1`) for `α ≠ 0`, `β ≠ 0`, `x > 0`, `t > 0`. -/
theorem kdvBurgers_of_ode {U : ℝ → ℝ} {α β lam mu nu ω x t : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hU : ContDiffAt ℝ 3 U (waveCoord α β ω x t))
    (hode : KdVBurgersODE lam mu nu ω U (waveCoord α β ω x t)) :
    KdVBurgersEquation α β lam mu nu (fun x' t' ↦ U (waveCoord α β ω x' t')) x t := by
  have hU' : ContDiffAt ℝ 3 U (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x t) := by
    rwa [← waveCoord_eq_conformableSpaceTimeWaveCoord]
  have hd1 : DifferentiableAt ℝ U (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x t) :=
    hU'.differentiableAt (by norm_num)
  have hd2 : ContDiffAt ℝ 2 U (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x t) :=
    hU'.of_le (by norm_num)
  have hdt := FractionalCalculus.conformableDerivT_wave_real hα ht hd1
  have hdx1 := FractionalCalculus.conformableDerivX_wave hβ hx hd1
  have hdx2 := FractionalCalculus.iteratedConformableDerivX_wave (n := 2) hβ hx hd2
  have hdx3 := FractionalCalculus.iteratedConformableDerivX_wave (n := 3) hβ hx hU'
  have hfn : (fun x' t' ↦ U (waveCoord α β ω x' t')) =
      fun x' t' ↦ U (FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x' t') := by
    ext x' t'; rw [waveCoord_eq_conformableSpaceTimeWaveCoord]
  unfold KdVBurgersEquation
  rw [hfn, hdt, hdx1, hdx2, hdx3, ← waveCoord_eq_conformableSpaceTimeWaveCoord, ← hfn]
  exact hode

/-- Parameter `a = -μ / (5 ν)` in (`eq3:3`). -/
def kdvBurgersParamA (mu nu : ℝ) : ℝ := -mu / (5 * nu)

/-- Definitional unfolding of `kdvBurgersParamA`. -/
lemma kdvBurgersParamA_def (mu nu : ℝ) : kdvBurgersParamA mu nu = -mu / (5 * nu) := by
  unfold kdvBurgersParamA
  rfl

/-- Parameter `a₀ = (6 μ² - 25 ω ν) / (25 λ ν)` in (`eq3:3`). -/
def kdvBurgersParamA0 (lam mu nu ω : ℝ) : ℝ := (6 * mu ^ 2 - 25 * ω * nu) / (25 * lam * nu)

/-- Definitional unfolding of `kdvBurgersParamA0`. -/
lemma kdvBurgersParamA0_def (lam mu nu ω : ℝ) :
    kdvBurgersParamA0 lam mu nu ω = (6 * mu ^ 2 - 25 * ω * nu) / (25 * lam * nu) := by
  unfold kdvBurgersParamA0
  rfl

/-- Parameter `a₁ = -2 b ν / λ` in (`eq3:3`). -/
def kdvBurgersParamA1 (lam nu b : ℝ) : ℝ := -2 * b * nu / lam

/-- Definitional unfolding of `kdvBurgersParamA1`. -/
lemma kdvBurgersParamA1_def (lam nu b : ℝ) :
    kdvBurgersParamA1 lam nu b = -2 * b * nu / lam := by
  unfold kdvBurgersParamA1
  rfl

/-- Verification of the four algebraic equations in Example 1 (`eq3:3`) for `λ ≠ 0`, `ν ≠ 0`. -/
theorem kdvBurgers_algebraic_system {lam mu nu ω b : ℝ} (hlam : lam ≠ 0) (hnu : nu ≠ 0) :
    let a := kdvBurgersParamA mu nu
    let a₀ := kdvBurgersParamA0 lam mu nu ω
    let a₁ := kdvBurgersParamA1 lam nu b
    2 * b * nu * a₁ + lam * a₁ ^ 2 = 0 ∧
    -30 * a ^ 3 * nu * a₁ - 6 * a ^ 2 * mu * a₁ = 0 ∧
    5 * a * b * nu * a₁ + b * mu * a₁ = 0 ∧
    19 * a ^ 2 * nu * a₁ + 5 * a * mu * a₁ + lam * a₀ * a₁ + ω * a₁ = 0 := by
  dsimp only [kdvBurgersParamA, kdvBurgersParamA0, kdvBurgersParamA1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hlam, hnu] <;> ring

/-- Any local `C^3` solution `F` of (`eq2:5`) yields a solution `a₀ + a₁ F` of (`eq3:2`). -/
theorem kdvBurgers_profile_of_aux {F : ℝ → ℝ} {lam mu nu ω b ξ : ℝ}
    (hlam : lam ≠ 0) (hnu : nu ≠ 0) (hf : ContDiffAt ℝ 3 F ξ)
    (hode : ∀ᶠ s in 𝓝 ξ, SatisfiesAuxRiccatiWeierstrassODE F (kdvBurgersParamA mu nu) b s) :
    KdVBurgersODE lam mu nu ω
      (fun s ↦ kdvBurgersParamA0 lam mu nu ω + kdvBurgersParamA1 lam nu b * F s) ξ := by
  obtain ⟨e1, e2, e3, e4⟩ := kdvBurgers_algebraic_system (ω := ω) (b := b) hlam hnu
  have hred := affine_ansatz_third_order_reduction
    (a := kdvBurgersParamA mu nu) (b := b)
    (a₀ := kdvBurgersParamA0 lam mu nu ω) (a₁ := kdvBurgersParamA1 lam nu b)
    (c₁ := ω) (c₂ := lam) (c₃ := mu) (c₄ := nu) hf hode
  unfold KdVBurgersODE
  rw [hred, e1, e2, e3, e4]
  ring

/-- Exponential--Weierstrass solution `u₁(x, t)` to the fractional KdV--Burgers equation (`eq3:1`)
with repaired prefactor `-12 ν / λ`. -/
def kdvBurgersSol₁ (α β lam mu nu ω c₁ g₃ x t : ℝ) : ℝ :=
  -(12 * nu / lam) * Real.exp (-(2 * mu / (5 * nu)) * waveCoord α β ω x t) *
    Real.weierstrassP ((5 * nu / mu) * Real.exp (-(mu / (5 * nu)) * waveCoord α β ω x t) + c₁)
      0 g₃ +
    (6 * mu ^ 2 - 25 * ω * nu) / (25 * lam * nu)

/-- Definitional unfolding of `kdvBurgersSol₁`. -/
lemma kdvBurgersSol₁_def (α β lam mu nu ω c₁ g₃ x t : ℝ) :
    kdvBurgersSol₁ α β lam mu nu ω c₁ g₃ x t =
      -(12 * nu / lam) * Real.exp (-(2 * mu / (5 * nu)) * waveCoord α β ω x t) *
        Real.weierstrassP
          ((5 * nu / mu) * Real.exp (-(mu / (5 * nu)) * waveCoord α β ω x t) + c₁) 0 g₃ +
        (6 * mu ^ 2 - 25 * ω * nu) / (25 * lam * nu) := by
  unfold kdvBurgersSol₁
  rfl

/-- Solitary `tanh²` solution `u₂(x, t)` to the fractional KdV--Burgers equation (`eq3:1`). -/
def kdvBurgersSol₂ (α β lam mu nu ω x t : ℝ) : ℝ :=
  -(3 * mu ^ 2 / (25 * lam * nu)) *
    (1 - Real.tanh ((mu / (10 * nu)) * waveCoord α β ω x t)) ^ 2 +
    (6 * mu ^ 2 - 25 * ω * nu) / (25 * lam * nu)

/-- Singular `coth²` solution `u₃(x, t)` to the fractional KdV--Burgers equation (`eq3:1`). -/
def kdvBurgersSol₃ (α β lam mu nu ω x t : ℝ) : ℝ :=
  -(3 * mu ^ 2 / (25 * lam * nu)) *
    (1 - Real.coth ((mu / (10 * nu)) * waveCoord α β ω x t)) ^ 2 +
    (6 * mu ^ 2 - 25 * ω * nu) / (25 * lam * nu)

/-- Rewriting `kdvBurgersSol₁` as the affine ansatz `a₀ + a₁ auxWeierstrassSol`. -/
lemma kdvBurgersSol₁_eq_ansatz {mu : ℝ} (hmu : mu ≠ 0)
    (α β lam nu ω c₁ g₃ x t : ℝ) :
    kdvBurgersSol₁ α β lam mu nu ω c₁ g₃ x t =
      kdvBurgersParamA0 lam mu nu ω +
        kdvBurgersParamA1 lam nu 1 *
          auxWeierstrassSol (kdvBurgersParamA mu nu) 1 (-c₁) g₃ (waveCoord α β ω x t) := by
  unfold kdvBurgersSol₁ kdvBurgersParamA0 kdvBurgersParamA1 kdvBurgersParamA
  rw [auxWeierstrassSol_def]
  have harg : (5 * nu / mu) * Real.exp (-(mu / (5 * nu)) * waveCoord α β ω x t) + c₁ =
      -(Real.exp (-mu / (5 * nu) * waveCoord α β ω x t) / (-mu / (5 * nu)) + -c₁) := by
    have he : -(mu / (5 * nu)) * waveCoord α β ω x t = -mu / (5 * nu) * waveCoord α β ω x t := by
      ring
    rw [he]
    field_simp [hmu]
    ring
  rw [harg, Real.weierstrassP_neg]
  have he2 : -(2 * mu / (5 * nu)) * waveCoord α β ω x t =
      2 * (-mu / (5 * nu)) * waveCoord α β ω x t := by ring
  rw [he2]
  ring

private lemma kdvBurgersSol₂_eq_ansatz {lam nu : ℝ} (hlam : lam ≠ 0) (hnu : nu ≠ 0)
    (α β mu ω x t : ℝ) :
    kdvBurgersSol₂ α β lam mu nu ω x t =
      kdvBurgersParamA0 lam mu nu ω +
        kdvBurgersParamA1 lam nu 1 *
          auxTanhQuadSol (kdvBurgersParamA mu nu) 1 (waveCoord α β ω x t) := by
  unfold kdvBurgersSol₂ kdvBurgersParamA0 kdvBurgersParamA1 kdvBurgersParamA
  rw [auxTanhQuadSol_def]
  have harg : (mu / (10 * nu)) * waveCoord α β ω x t =
      -(-mu / (5 * nu) * waveCoord α β ω x t / 2) := by ring
  rw [harg, Real.tanh_neg]
  field_simp [hlam, hnu]
  ring

private lemma kdvBurgersSol₃_eq_ansatz {lam nu : ℝ} (hlam : lam ≠ 0) (hnu : nu ≠ 0)
    (α β mu ω x t : ℝ) :
    kdvBurgersSol₃ α β lam mu nu ω x t =
      kdvBurgersParamA0 lam mu nu ω +
        kdvBurgersParamA1 lam nu 1 *
          auxCothQuadSol (kdvBurgersParamA mu nu) 1 (waveCoord α β ω x t) := by
  unfold kdvBurgersSol₃ kdvBurgersParamA0 kdvBurgersParamA1 kdvBurgersParamA
  rw [auxCothQuadSol_def]
  have harg : (mu / (10 * nu)) * waveCoord α β ω x t =
      -(-mu / (5 * nu) * waveCoord α β ω x t / 2) := by ring
  rw [harg, Real.coth_neg]
  field_simp [hlam, hnu]
  ring

/-- `kdvBurgersSol₁` solves the space--time fractional KdV--Burgers equation (`eq3:1`). -/
theorem kdvBurgersSol₁_solves {α β lam mu nu ω c₁ g₃ x t : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hlam : lam ≠ 0) (hmu : mu ≠ 0) (hnu : nu ≠ 0) (hg₃ : g₃ ≠ 0)
    (hpole : (5 * nu / mu) * Real.exp (-(mu / (5 * nu)) * waveCoord α β ω x t) + c₁ ∉
      Real.weierstrassPoleSet 0 g₃) :
    KdVBurgersEquation α β lam mu nu (kdvBurgersSol₁ α β lam mu nu ω c₁ g₃) x t := by
  have ha : kdvBurgersParamA mu nu ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hmu) (mul_ne_zero (by norm_num) hnu)
  have hΔ : (0 : ℝ) ^ 3 - 27 * g₃ ^ 2 ≠ 0 := Real.equianharmonic_discriminant_ne_zero hg₃
  have hpole' : Real.exp (kdvBurgersParamA mu nu * waveCoord α β ω x t) /
      kdvBurgersParamA mu nu + -c₁ ∉ Real.weierstrassPoleSet 0 g₃ := by
    intro hm
    apply hpole
    have hneg := Real.neg_mem_weierstrassPoleSet_iff.mpr hm
    convert hneg using 1
    dsimp only [kdvBurgersParamA]
    have he : -(mu / (5 * nu)) * waveCoord α β ω x t = -mu / (5 * nu) * waveCoord α β ω x t := by
      ring
    rw [he]
    field_simp [hmu, hnu]
    ring
  let U : ℝ → ℝ := fun s ↦ kdvBurgersParamA0 lam mu nu ω +
    kdvBurgersParamA1 lam nu 1 * auxWeierstrassSol (kdvBurgersParamA mu nu) 1 (-c₁) g₃ s
  have hF3 : ContDiffAt ℝ 3 (auxWeierstrassSol (kdvBurgersParamA mu nu) 1 (-c₁) g₃)
      (waveCoord α β ω x t) :=
    (contDiffAt_auxWeierstrassSol hg₃ hpole').of_le le_top
  have hU3 : ContDiffAt ℝ 3 U (waveCoord α β ω x t) :=
    contDiffAt_const.add (contDiffAt_const.mul hF3)
  have hz_cont : ContinuousAt
      (fun s ↦ Real.exp (kdvBurgersParamA mu nu * s) / kdvBurgersParamA mu nu + -c₁)
      (waveCoord α β ω x t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _ |>.add
      continuous_const).continuousAt
  have hev_ode : ∀ᶠ s in 𝓝 (waveCoord α β ω x t),
      SatisfiesAuxRiccatiWeierstrassODE
        (auxWeierstrassSol (kdvBurgersParamA mu nu) 1 (-c₁) g₃) (kdvBurgersParamA mu nu) 1 s := by
    filter_upwards
      [hz_cont.eventually ((Real.isOpen_compl_weierstrassPoleSet 0 g₃).mem_nhds hpole')]
      with s hs using auxWeierstrassSol_satisfiesODE ha one_ne_zero hg₃ hs
  have hfun : kdvBurgersSol₁ α β lam mu nu ω c₁ g₃ = fun x' t' ↦ U (waveCoord α β ω x' t') := by
    ext x' t'
    exact kdvBurgersSol₁_eq_ansatz hmu α β lam nu ω c₁ g₃ x' t'
  rw [hfun]
  exact kdvBurgers_of_ode hα hβ hx ht hU3 (kdvBurgers_profile_of_aux hlam hnu hF3 hev_ode)

/-- `kdvBurgersSol₂` solves the space--time fractional KdV--Burgers equation (`eq3:1`). -/
theorem kdvBurgersSol₂_solves {α β lam mu nu ω x t : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hlam : lam ≠ 0) (hnu : nu ≠ 0) :
    KdVBurgersEquation α β lam mu nu (kdvBurgersSol₂ α β lam mu nu ω) x t := by
  let U : ℝ → ℝ := fun s ↦ kdvBurgersParamA0 lam mu nu ω +
    kdvBurgersParamA1 lam nu 1 * auxTanhQuadSol (kdvBurgersParamA mu nu) 1 s
  have hF3 : ContDiffAt ℝ 3 (auxTanhQuadSol (kdvBurgersParamA mu nu) 1) (waveCoord α β ω x t) :=
    ((contDiff_auxTanhQuadSol _ _).contDiffAt).of_le le_top
  have hU3 : ContDiffAt ℝ 3 U (waveCoord α β ω x t) :=
    contDiffAt_const.add (contDiffAt_const.mul hF3)
  have hev_ode : ∀ᶠ s in 𝓝 (waveCoord α β ω x t),
      SatisfiesAuxRiccatiWeierstrassODE
        (auxTanhQuadSol (kdvBurgersParamA mu nu) 1) (kdvBurgersParamA mu nu) 1 s :=
    Eventually.of_forall fun s ↦ auxTanhQuadSol_satisfiesODE one_ne_zero s
  have hfun : kdvBurgersSol₂ α β lam mu nu ω = fun x' t' ↦ U (waveCoord α β ω x' t') := by
    ext x' t'
    exact kdvBurgersSol₂_eq_ansatz hlam hnu α β mu ω x' t'
  rw [hfun]
  exact kdvBurgers_of_ode hα hβ hx ht hU3 (kdvBurgers_profile_of_aux hlam hnu hF3 hev_ode)

/-- `kdvBurgersSol₃` solves the space--time fractional KdV--Burgers equation (`eq3:1`) away from
zeros of `sinh((μ / (10 ν)) ξ)`. -/
theorem kdvBurgersSol₃_solves {α β lam mu nu ω x t : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hlam : lam ≠ 0) (hnu : nu ≠ 0)
    (hsinh : Real.sinh ((mu / (10 * nu)) * waveCoord α β ω x t) ≠ 0) :
    KdVBurgersEquation α β lam mu nu (kdvBurgersSol₃ α β lam mu nu ω) x t := by
  have hsinh' : Real.sinh (kdvBurgersParamA mu nu * waveCoord α β ω x t / 2) ≠ 0 := by
    have heq : kdvBurgersParamA mu nu * waveCoord α β ω x t / 2 =
        -((mu / (10 * nu)) * waveCoord α β ω x t) := by
      dsimp only [kdvBurgersParamA]; ring
    rw [heq, Real.sinh_neg]
    exact neg_ne_zero.mpr hsinh
  let U : ℝ → ℝ := fun s ↦ kdvBurgersParamA0 lam mu nu ω +
    kdvBurgersParamA1 lam nu 1 * auxCothQuadSol (kdvBurgersParamA mu nu) 1 s
  have hF3 : ContDiffAt ℝ 3 (auxCothQuadSol (kdvBurgersParamA mu nu) 1) (waveCoord α β ω x t) :=
    (contDiffAt_auxCothQuadSol hsinh').of_le le_top
  have hU3 : ContDiffAt ℝ 3 U (waveCoord α β ω x t) :=
    contDiffAt_const.add (contDiffAt_const.mul hF3)
  have hcont_s : Continuous (fun s : ℝ ↦ Real.sinh (kdvBurgersParamA mu nu * s / 2)) :=
    Real.continuous_sinh.comp ((continuous_const.mul continuous_id).div_const 2)
  have hev_ode : ∀ᶠ s in 𝓝 (waveCoord α β ω x t),
      SatisfiesAuxRiccatiWeierstrassODE
        (auxCothQuadSol (kdvBurgersParamA mu nu) 1) (kdvBurgersParamA mu nu) 1 s := by
    filter_upwards [hcont_s.continuousAt.eventually_ne hsinh'] with s hs using
      auxCothQuadSol_satisfiesODE one_ne_zero hs
  have hfun : kdvBurgersSol₃ α β lam mu nu ω = fun x' t' ↦ U (waveCoord α β ω x' t') := by
    ext x' t'
    exact kdvBurgersSol₃_eq_ansatz hlam hnu α β mu ω x' t'
  rw [hfun]
  exact kdvBurgers_of_ode hα hβ hx ht hU3 (kdvBurgers_profile_of_aux hlam hnu hF3 hev_ode)

/-! ### Example 2: Time-fractional Fisher equation (, `eq3:4`--`eq3:7`) -/

/-- Time-fractional Fisher equation `D_t^α u = u_{xx} + 6 u (1 - u)` (`eq3:4`). -/
def FisherEquation (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  FractionalCalculus.conformableDerivT α u x t =
    iteratedDeriv 2 (fun x' ↦ u x' t) x + 6 * u x t * (1 - u x t)

/-- Traveling-wave ODE `ω U' = U'' + 6 U (1 - U)` (`eq3:5`). -/
def FisherODE (ω : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : Prop :=
  ω * deriv U ξ = iteratedDeriv 2 U ξ + 6 * U ξ * (1 - U ξ)

/-- Traveling-wave reduction from (`eq3:5`) to (`eq3:4`) for `α ≠ 0`, `t > 0`, and `x ∈ ℝ`. -/
theorem fisher_of_ode {U : ℝ → ℝ} {α ω x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hd : DifferentiableAt ℝ U (x + ω * (t ^ α / α)))
    (hode : FisherODE ω U (x + ω * (t ^ α / α))) :
    FisherEquation α (fun x' t' ↦ U (x' + ω * (t' ^ α / α))) x t := by
  have hdt :
      FractionalCalculus.conformableDerivT α (fun x' t' ↦ U (x' + ω * (t' ^ α / α))) x t =
        ω * deriv U (x + ω * (t ^ α / α)) := by
    simpa [FractionalCalculus.conformableDerivT_def, waveCoord_one_right] using
      FractionalCalculus.conformableDerivT_wave_real (β := 1) hα ht (by simpa using hd)
  have hdx2 : iteratedDeriv 2 (fun x' ↦ U (x' + ω * (t ^ α / α))) x =
      iteratedDeriv 2 U (x + ω * (t ^ α / α)) :=
    FractionalCalculus.iteratedDeriv_wave_x 2 α ω x t
  unfold FisherEquation
  rw [hdt, hdx2]
  exact hode

/-- Parameter branch (`eq3:6`): `a₀ = 0, a₁ = b / 6, a = 1, ω = 5` yields a solution of
(`eq3:5`). -/
theorem fisher_profile_of_aux_pos {F : ℝ → ℝ} {b ξ : ℝ}
    (hode : SatisfiesAuxRiccatiWeierstrassODE F 1 b ξ) :
    FisherODE 5 (fun s ↦ (b / 6) * F s) ξ := by
  have hred := affine_ansatz_second_order_reaction_reduction (a := 1) (b := b)
    (a₀ := 0) (a₁ := b / 6) (ω := 5) hode
  unfold FisherODE
  have h0 : (fun s ↦ (0 : ℝ) + (b / 6) * F s) = fun s ↦ (b / 6) * F s := by
    ext s; ring
  rw [h0] at hred
  linarith

/-- Parameter branch (`eq3:7`): `a₀ = 0, a₁ = b / 6, a = -1, ω = -5` yields a solution of
(`eq3:5`). -/
theorem fisher_profile_of_aux_neg {F : ℝ → ℝ} {b ξ : ℝ}
    (hode : SatisfiesAuxRiccatiWeierstrassODE F (-1) b ξ) :
    FisherODE (-5) (fun s ↦ (b / 6) * F s) ξ := by
  have hred := affine_ansatz_second_order_reaction_reduction (a := -1) (b := b)
    (a₀ := 0) (a₁ := b / 6) (ω := -5) hode
  unfold FisherODE
  have h0 : (fun s ↦ (0 : ℝ) + (b / 6) * F s) = fun s ↦ (b / 6) * F s := by
    ext s; ring
  rw [h0] at hred
  linarith

/-- Solution `u₁(x, t)` to the time-fractional Fisher equation (`eq3:4`). -/
def fisherSol₁ (α c₁ g₃ x t : ℝ) : ℝ :=
  Real.exp (2 * x + 10 * t ^ α / α) *
    Real.weierstrassP (Real.exp (x + 5 * t ^ α / α) + c₁) 0 g₃

/-- Solution `u₂(x, t)` to the time-fractional Fisher equation (`eq3:4`). -/
def fisherSol₂ (α x t : ℝ) : ℝ :=
  (1 / 4) * (1 + Real.tanh ((1 / 2) * (x + 5 * t ^ α / α))) ^ 2

/-- Solution `u₃(x, t)` to the time-fractional Fisher equation (`eq3:4`). -/
def fisherSol₃ (α x t : ℝ) : ℝ :=
  (1 / 4) * (1 + Real.coth ((1 / 2) * (x + 5 * t ^ α / α))) ^ 2

/-- Solution `u₄(x, t)` to the time-fractional Fisher equation (`eq3:4`). -/
def fisherSol₄ (α c₁ g₃ x t : ℝ) : ℝ :=
  Real.exp (-2 * x + 10 * t ^ α / α) *
    Real.weierstrassP (Real.exp (-x + 5 * t ^ α / α) + c₁) 0 g₃

/-- Solution `u₅(x, t)` to the time-fractional Fisher equation (`eq3:4`). -/
def fisherSol₅ (α x t : ℝ) : ℝ :=
  (1 / 4) * (1 - Real.tanh ((1 / 2) * (x - 5 * t ^ α / α))) ^ 2

/-- Solution `u₆(x, t)` to the time-fractional Fisher equation (`eq3:4`). -/
def fisherSol₆ (α x t : ℝ) : ℝ :=
  (1 / 4) * (1 - Real.coth ((1 / 2) * (x - 5 * t ^ α / α))) ^ 2

/-- `fisherSol₁` solves the time-fractional Fisher equation (`eq3:4`). -/
theorem fisherSol₁_solves {α c₁ g₃ x t : ℝ} (hα : α ≠ 0) (ht : 0 < t) (hg₃ : g₃ ≠ 0)
    (hpole : Real.exp (x + 5 * t ^ α / α) + c₁ ∉ Real.weierstrassPoleSet 0 g₃) :
    FisherEquation α (fisherSol₁ α c₁ g₃) x t := by
  have hpole' : Real.exp (1 * (x + 5 * (t ^ α / α))) / 1 + c₁ ∉ Real.weierstrassPoleSet 0 g₃ := by
    convert hpole using 2; ring_nf
  have hF := contDiffAt_auxWeierstrassSol (a := 1) (b := 1) (c₁ := c₁) hg₃ hpole'
  have hfun : fisherSol₁ α c₁ g₃ = fun x' t' ↦
      (1 / 6 : ℝ) * auxWeierstrassSol 1 1 c₁ g₃ (x' + 5 * (t' ^ α / α)) := by
    ext x' t'
    unfold fisherSol₁
    rw [auxWeierstrassSol_def]
    have h1 : 2 * x' + 10 * t' ^ α / α = 2 * 1 * (x' + 5 * (t' ^ α / α)) := by ring
    have h2 : x' + 5 * t' ^ α / α = 1 * (x' + 5 * (t' ^ α / α)) := by ring
    rw [h1, h2]
    simp only [div_one]
    ring
  rw [hfun]
  exact fisher_of_ode hα ht (contDiffAt_const.mul hF |>.differentiableAt (by simp))
    (fisher_profile_of_aux_pos (auxWeierstrassSol_satisfiesODE one_ne_zero one_ne_zero hg₃ hpole'))

/-- `fisherSol₂` solves the time-fractional Fisher equation (`eq3:4`). -/
theorem fisherSol₂_solves {α x t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    FisherEquation α (fisherSol₂ α) x t := by
  have hfun : fisherSol₂ α = fun x' t' ↦
      (1 / 6 : ℝ) * auxTanhQuadSol 1 1 (x' + 5 * (t' ^ α / α)) := by
    ext x' t'
    unfold fisherSol₂
    rw [auxTanhQuadSol_def]
    have harg : (1 / 2 : ℝ) * (x' + 5 * t' ^ α / α) = 1 * (x' + 5 * (t' ^ α / α)) / 2 := by ring
    rw [harg]
    ring
  rw [hfun]
  exact fisher_of_ode hα ht
    (contDiffAt_const.mul (contDiff_auxTanhQuadSol 1 1).contDiffAt |>.differentiableAt (by simp))
    (fisher_profile_of_aux_pos (auxTanhQuadSol_satisfiesODE one_ne_zero _))

/-- `fisherSol₃` solves the time-fractional Fisher equation (`eq3:4`) away from zeros of
`sinh((1 / 2)(x + 5 t^α / α))`. -/
theorem fisherSol₃_solves {α x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hsinh : Real.sinh ((1 / 2) * (x + 5 * t ^ α / α)) ≠ 0) :
    FisherEquation α (fisherSol₃ α) x t := by
  have hsinh' : Real.sinh (1 * (x + 5 * (t ^ α / α)) / 2) ≠ 0 := by
    convert hsinh using 2; ring
  have hfun : fisherSol₃ α = fun x' t' ↦
      (1 / 6 : ℝ) * auxCothQuadSol 1 1 (x' + 5 * (t' ^ α / α)) := by
    ext x' t'
    unfold fisherSol₃
    rw [auxCothQuadSol_def]
    have harg : (1 / 2 : ℝ) * (x' + 5 * t' ^ α / α) = 1 * (x' + 5 * (t' ^ α / α)) / 2 := by ring
    rw [harg]
    ring
  rw [hfun]
  exact fisher_of_ode hα ht
    (contDiffAt_const.mul (contDiffAt_auxCothQuadSol hsinh') |>.differentiableAt (by simp))
    (fisher_profile_of_aux_pos (auxCothQuadSol_satisfiesODE one_ne_zero hsinh'))

/-- `fisherSol₄` solves the time-fractional Fisher equation (`eq3:4`). -/
theorem fisherSol₄_solves {α c₁ g₃ x t : ℝ} (hα : α ≠ 0) (ht : 0 < t) (hg₃ : g₃ ≠ 0)
    (hpole : Real.exp (-x + 5 * t ^ α / α) + c₁ ∉ Real.weierstrassPoleSet 0 g₃) :
    FisherEquation α (fisherSol₄ α c₁ g₃) x t := by
  have hpole' : Real.exp (-1 * (x + -5 * (t ^ α / α))) / (-1) + (-c₁) ∉
      Real.weierstrassPoleSet 0 g₃ := by
    intro hm
    apply hpole
    have hneg := Real.neg_mem_weierstrassPoleSet_iff.mpr hm
    convert hneg using 1
    have harg : -x + 5 * t ^ α / α = -1 * (x + -5 * (t ^ α / α)) := by ring
    rw [harg]
    ring
  have hF := contDiffAt_auxWeierstrassSol (a := -1) (b := 1) (c₁ := -c₁) hg₃ hpole'
  have hfun : fisherSol₄ α c₁ g₃ = fun x' t' ↦
      (1 / 6 : ℝ) * auxWeierstrassSol (-1) 1 (-c₁) g₃ (x' + -5 * (t' ^ α / α)) := by
    ext x' t'
    unfold fisherSol₄
    rw [auxWeierstrassSol_def]
    have h1 : -2 * x' + 10 * t' ^ α / α = 2 * (-1) * (x' + -5 * (t' ^ α / α)) := by ring
    have h2 : Real.exp (-x' + 5 * t' ^ α / α) + c₁ =
        -(Real.exp (-1 * (x' + -5 * (t' ^ α / α))) / (-1) + -c₁) := by
      have ha : -x' + 5 * t' ^ α / α = -1 * (x' + -5 * (t' ^ α / α)) := by ring
      rw [ha]
      ring
    rw [h1, h2, Real.weierstrassP_neg]
    ring
  rw [hfun]
  exact fisher_of_ode hα ht (contDiffAt_const.mul hF |>.differentiableAt (by simp))
    (fisher_profile_of_aux_neg
      (auxWeierstrassSol_satisfiesODE (by norm_num) one_ne_zero hg₃ hpole'))

/-- `fisherSol₅` solves the time-fractional Fisher equation (`eq3:4`). -/
theorem fisherSol₅_solves {α x t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    FisherEquation α (fisherSol₅ α) x t := by
  have hfun : fisherSol₅ α = fun x' t' ↦
      (1 / 6 : ℝ) * auxTanhQuadSol (-1) 1 (x' + -5 * (t' ^ α / α)) := by
    ext x' t'
    unfold fisherSol₅
    rw [auxTanhQuadSol_def]
    have harg : (1 / 2 : ℝ) * (x' - 5 * t' ^ α / α) =
        -(-1 * (x' + -5 * (t' ^ α / α)) / 2) := by ring
    rw [harg, Real.tanh_neg]
    ring
  rw [hfun]
  exact fisher_of_ode hα ht
    (contDiffAt_const.mul (contDiff_auxTanhQuadSol (-1) 1).contDiffAt |>.differentiableAt (by simp))
    (fisher_profile_of_aux_neg (auxTanhQuadSol_satisfiesODE one_ne_zero _))

/-- `fisherSol₆` solves the time-fractional Fisher equation (`eq3:4`) away from zeros of
`sinh((1 / 2)(x - 5 t^α / α))`. -/
theorem fisherSol₆_solves {α x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hsinh : Real.sinh ((1 / 2) * (x - 5 * t ^ α / α)) ≠ 0) :
    FisherEquation α (fisherSol₆ α) x t := by
  have hsinh' : Real.sinh (-1 * (x + -5 * (t ^ α / α)) / 2) ≠ 0 := by
    have heq : -1 * (x + -5 * (t ^ α / α)) / 2 = -((1 / 2) * (x - 5 * t ^ α / α)) := by ring
    rw [heq, Real.sinh_neg]
    exact neg_ne_zero.mpr hsinh
  have hfun : fisherSol₆ α = fun x' t' ↦
      (1 / 6 : ℝ) * auxCothQuadSol (-1) 1 (x' + -5 * (t' ^ α / α)) := by
    ext x' t'
    unfold fisherSol₆
    rw [auxCothQuadSol_def]
    have harg : (1 / 2 : ℝ) * (x' - 5 * t' ^ α / α) =
        -(-1 * (x' + -5 * (t' ^ α / α)) / 2) := by ring
    rw [harg, Real.coth_neg]
    ring
  rw [hfun]
  exact fisher_of_ode hα ht
    (contDiffAt_const.mul (contDiffAt_auxCothQuadSol hsinh') |>.differentiableAt (by simp))
    (fisher_profile_of_aux_neg (auxCothQuadSol_satisfiesODE one_ne_zero hsinh'))

/-! ### Example 3: Time-fractional RLW--Burgers equation (, `eq3:8`--`eq3:10`) -/

/-- Time-fractional RLW--Burgers equation with classical mixed dispersion `s u_{xxt}` (`eq3:8`). -/
def RLWBurgersClassicalPDE (α p q r s : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  FractionalCalculus.conformableDerivT α u x t + p * deriv (fun x' ↦ u x' t) x +
    q * u x t * deriv (fun x' ↦ u x' t) x + r * iteratedDeriv 2 (fun x' ↦ u x' t) x +
    s * deriv (fun t' ↦ iteratedDeriv 2 (fun x' ↦ u x' t') x) t = 0

/-- Definitional unfolding of `RLWBurgersClassicalPDE`. -/
lemma rlwBurgersClassicalPDE_def (α p q r s : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    RLWBurgersClassicalPDE α p q r s u x t ↔
      FractionalCalculus.conformableDerivT α u x t + p * deriv (fun x' ↦ u x' t) x +
        q * u x t * deriv (fun x' ↦ u x' t) x + r * iteratedDeriv 2 (fun x' ↦ u x' t) x +
        s * deriv (fun t' ↦ iteratedDeriv 2 (fun x' ↦ u x' t') x) t = 0 :=
  Iff.rfl

/-- Time-fractional RLW--Burgers equation with conformable mixed dispersion `s D_t^α u_{xx}`
matching the reduced ODE (`eq3:9`) for all `α ≠ 0`. -/
def RLWBurgersConformablePDE (α p q r s : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  FractionalCalculus.conformableDerivT α u x t + p * deriv (fun x' ↦ u x' t) x +
    q * u x t * deriv (fun x' ↦ u x' t) x + r * iteratedDeriv 2 (fun x' ↦ u x' t) x +
    s * conformableDeriv α (fun t' ↦ iteratedDeriv 2 (fun x' ↦ u x' t') x) t = 0

/-- Definitional unfolding of `RLWBurgersConformablePDE`. -/
lemma rlwBurgersConformablePDE_def (α p q r s : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    RLWBurgersConformablePDE α p q r s u x t ↔
      FractionalCalculus.conformableDerivT α u x t + p * deriv (fun x' ↦ u x' t) x +
        q * u x t * deriv (fun x' ↦ u x' t) x + r * iteratedDeriv 2 (fun x' ↦ u x' t) x +
        s * conformableDeriv α (fun t' ↦ iteratedDeriv 2 (fun x' ↦ u x' t') x) t = 0 :=
  Iff.rfl

/-- Traveling-wave ODE `(ω + p) U' + q U U' + r U'' + ω s U''' = 0` (`eq3:9`). -/
def RLWBurgersODE (p q r s ω : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : Prop :=
  (ω + p) * deriv U ξ + q * U ξ * deriv U ξ +
    r * iteratedDeriv 2 U ξ + ω * s * iteratedDeriv 3 U ξ = 0

/-- Traveling-wave reduction from (`eq3:9`) to `RLWBurgersConformablePDE` for all `α ≠ 0`,
`t > 0`. -/
theorem rlwBurgersConformable_of_ode {U : ℝ → ℝ} {α p q r s ω x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hU : ContDiffAt ℝ 3 U (x + ω * (t ^ α / α)))
    (hode : RLWBurgersODE p q r s ω U (x + ω * (t ^ α / α))) :
    RLWBurgersConformablePDE α p q r s (fun x' t' ↦ U (x' + ω * (t' ^ α / α))) x t := by
  have hd : DifferentiableAt ℝ U (x + ω * (t ^ α / α)) := hU.differentiableAt (by norm_num)
  have hdt :
      FractionalCalculus.conformableDerivT α (fun x' t' ↦ U (x' + ω * (t' ^ α / α))) x t =
        ω * deriv U (x + ω * (t ^ α / α)) := by
    simpa [FractionalCalculus.conformableDerivT_def, waveCoord_one_right] using
      FractionalCalculus.conformableDerivT_wave_real (β := 1) hα ht (by simpa using hd)
  have hdx1 := FractionalCalculus.deriv_wave_x (U := U) (α := α) (ω := ω) (x := x) (t := t) hd
  have hdx2 := FractionalCalculus.iteratedDeriv_wave_x (U := U) 2 α ω x t
  have hmix := FractionalCalculus.conformableDeriv_iteratedDeriv_two_wave_x_real hα ht hU
  unfold RLWBurgersConformablePDE
  rw [hdt, hdx1, hdx2, hmix]
  unfold RLWBurgersODE at hode
  linarith

/-- At `α = 1`, (`eq3:9`) also reduces directly to the classical-dispersion PDE (`eq3:8`). -/
theorem rlwBurgersClassical_of_ode_one {U : ℝ → ℝ} {p q r s ω x t : ℝ}
    (ht : 0 < t) (hU : ContDiffAt ℝ 3 U (x + ω * (t ^ (1 : ℝ) / 1)))
    (hode : RLWBurgersODE p q r s ω U (x + ω * (t ^ (1 : ℝ) / 1))) :
    RLWBurgersClassicalPDE 1 p q r s (fun x' t' ↦ U (x' + ω * (t' ^ (1 : ℝ) / 1))) x t := by
  have hd : DifferentiableAt ℝ U (x + ω * (t ^ (1 : ℝ) / 1)) := hU.differentiableAt (by norm_num)
  have hdt :
      FractionalCalculus.conformableDerivT 1 (fun x' t' ↦ U (x' + ω * (t' ^ (1 : ℝ) / 1))) x t =
        ω * deriv U (x + ω * (t ^ (1 : ℝ) / 1)) := by
    simpa [FractionalCalculus.conformableDerivT_def, waveCoord_one_right] using
      FractionalCalculus.conformableDerivT_wave_real (β := 1) one_ne_zero ht (by simpa using hd)
  have hdx1 := FractionalCalculus.deriv_wave_x (U := U) (α := 1) (ω := ω) (x := x) (t := t) hd
  have hdx2 := FractionalCalculus.iteratedDeriv_wave_x (U := U) 2 1 ω x t
  have hmix := FractionalCalculus.deriv_iteratedDeriv_wave_x_t (n := 2) one_ne_zero ht hU
  simp only [sub_self, Real.rpow_zero, mul_one, smul_eq_mul] at hmix
  unfold RLWBurgersClassicalPDE
  rw [hdt, hdx1, hdx2, hmix]
  unfold RLWBurgersODE at hode
  linarith

/-- Parameter `a = -r / (5 s ω)` in (`eq3:10`). -/
def rlwBurgersParamA (r s ω : ℝ) : ℝ := -r / (5 * s * ω)

/-- Definitional unfolding of `rlwBurgersParamA`. -/
lemma rlwBurgersParamA_def (r s ω : ℝ) : rlwBurgersParamA r s ω = -r / (5 * s * ω) := by
  unfold rlwBurgersParamA
  rfl

/-- Parameter `a₀ = -(25 s ω² + 25 p s ω - 6 r²) / (25 q s ω)` in (`eq3:10`). -/
def rlwBurgersParamA0 (p q r s ω : ℝ) : ℝ :=
  -(25 * s * ω ^ 2 + 25 * p * s * ω - 6 * r ^ 2) / (25 * q * s * ω)

/-- Definitional unfolding of `rlwBurgersParamA0`. -/
lemma rlwBurgersParamA0_def (p q r s ω : ℝ) :
    rlwBurgersParamA0 p q r s ω =
      -(25 * s * ω ^ 2 + 25 * p * s * ω - 6 * r ^ 2) / (25 * q * s * ω) := by
  unfold rlwBurgersParamA0
  rfl

/-- Parameter `a₁ = -2 b s ω / q` in (`eq3:10`). -/
def rlwBurgersParamA1 (q s ω b : ℝ) : ℝ := -2 * b * s * ω / q

/-- Definitional unfolding of `rlwBurgersParamA1`. -/
lemma rlwBurgersParamA1_def (q s ω b : ℝ) :
    rlwBurgersParamA1 q s ω b = -2 * b * s * ω / q := by
  unfold rlwBurgersParamA1
  rfl

/-- Any local `C^3` solution `F` of (`eq2:5`) yields a solution of (`eq3:9`). -/
theorem rlwBurgers_profile_of_aux {F : ℝ → ℝ} {p q r s ω b ξ : ℝ}
    (hq : q ≠ 0) (hs : s ≠ 0) (hω : ω ≠ 0) (hf : ContDiffAt ℝ 3 F ξ)
    (hode : ∀ᶠ u in 𝓝 ξ, SatisfiesAuxRiccatiWeierstrassODE F (rlwBurgersParamA r s ω) b u) :
    RLWBurgersODE p q r s ω
      (fun u ↦ rlwBurgersParamA0 p q r s ω + rlwBurgersParamA1 q s ω b * F u) ξ := by
  have hred := affine_ansatz_third_order_reduction
    (a := rlwBurgersParamA r s ω) (b := b)
    (a₀ := rlwBurgersParamA0 p q r s ω) (a₁ := rlwBurgersParamA1 q s ω b)
    (c₁ := ω + p) (c₂ := q) (c₃ := r) (c₄ := ω * s) hf hode
  unfold RLWBurgersODE
  rw [hred]
  dsimp only [rlwBurgersParamA, rlwBurgersParamA0, rlwBurgersParamA1]
  have e1 : 2 * b * (ω * s) * (-2 * b * s * ω / q) + q * (-2 * b * s * ω / q) ^ 2 = 0 := by
    field_simp [hq]; ring
  have e2 : -30 * (-r / (5 * s * ω)) ^ 3 * (ω * s) * (-2 * b * s * ω / q) -
      6 * (-r / (5 * s * ω)) ^ 2 * r * (-2 * b * s * ω / q) = 0 := by
    field_simp [hq, hs, hω]; ring
  have e3 : 5 * (-r / (5 * s * ω)) * b * (ω * s) * (-2 * b * s * ω / q) +
      b * r * (-2 * b * s * ω / q) = 0 := by
    field_simp [hq, hs, hω]; ring
  have e4 : 19 * (-r / (5 * s * ω)) ^ 2 * (ω * s) * (-2 * b * s * ω / q) +
      5 * (-r / (5 * s * ω)) * r * (-2 * b * s * ω / q) +
      q * (-(25 * s * ω ^ 2 + 25 * p * s * ω - 6 * r ^ 2) / (25 * q * s * ω)) *
        (-2 * b * s * ω / q) +
      (ω + p) * (-2 * b * s * ω / q) = 0 := by
    field_simp [hq, hs, hω]; ring
  rw [e1, e2, e3, e4]
  ring

/-- Exponential--Weierstrass solution `u₁(x, t)` for Example 3 (`eq3:9`) with repaired leading
coefficient `-12 s ω / q`. -/
def rlwBurgersSol₁ (α p q r s ω c₁ g₃ x t : ℝ) : ℝ :=
  -(12 * s * ω / q) * Real.exp (-(2 * r / (5 * s * ω)) * (x + ω * t ^ α / α)) *
    Real.weierstrassP ((5 * s * ω / r) * Real.exp (-(r / (5 * s * ω)) * (x + ω * t ^ α / α)) + c₁)
      0 g₃ -
    (25 * s * ω ^ 2 + 25 * p * s * ω - 6 * r ^ 2) / (25 * q * s * ω)

/-- Definitional unfolding of `rlwBurgersSol₁`. -/
lemma rlwBurgersSol₁_def (α p q r s ω c₁ g₃ x t : ℝ) :
    rlwBurgersSol₁ α p q r s ω c₁ g₃ x t =
      -(12 * s * ω / q) * Real.exp (-(2 * r / (5 * s * ω)) * (x + ω * t ^ α / α)) *
        Real.weierstrassP
          ((5 * s * ω / r) * Real.exp (-(r / (5 * s * ω)) * (x + ω * t ^ α / α)) + c₁) 0 g₃ -
        (25 * s * ω ^ 2 + 25 * p * s * ω - 6 * r ^ 2) / (25 * q * s * ω) := by
  unfold rlwBurgersSol₁
  rfl

/-- Solitary `tanh²` solution `u₂(x, t)` for Example 3 (`eq3:9`). -/
def rlwBurgersSol₂ (α p q r s ω x t : ℝ) : ℝ :=
  -(3 * r ^ 2 / (25 * q * s * ω)) *
    (1 - Real.tanh ((r / (10 * s * ω)) * (x + ω * t ^ α / α))) ^ 2 -
    (25 * s * ω ^ 2 + 25 * p * s * ω - 6 * r ^ 2) / (25 * q * s * ω)

/-- Singular `coth²` solution `u₃(x, t)` for Example 3 (`eq3:9`). -/
def rlwBurgersSol₃ (α p q r s ω x t : ℝ) : ℝ :=
  -(3 * r ^ 2 / (25 * q * s * ω)) *
    (1 - Real.coth ((r / (10 * s * ω)) * (x + ω * t ^ α / α))) ^ 2 -
    (25 * s * ω ^ 2 + 25 * p * s * ω - 6 * r ^ 2) / (25 * q * s * ω)

/-- Rewriting `rlwBurgersSol₁` as the affine ansatz `a₀ + a₁ auxWeierstrassSol`. -/
lemma rlwBurgersSol₁_eq_ansatz {r : ℝ} (hr : r ≠ 0)
    (α p q s ω c₁ g₃ x t : ℝ) :
    rlwBurgersSol₁ α p q r s ω c₁ g₃ x t =
      rlwBurgersParamA0 p q r s ω +
        rlwBurgersParamA1 q s ω 1 *
          auxWeierstrassSol (rlwBurgersParamA r s ω) 1 (-c₁) g₃ (x + ω * (t ^ α / α)) := by
  unfold rlwBurgersSol₁ rlwBurgersParamA0 rlwBurgersParamA1 rlwBurgersParamA
  rw [auxWeierstrassSol_def]
  have harg : (5 * s * ω / r) * Real.exp (-(r / (5 * s * ω)) * (x + ω * t ^ α / α)) + c₁ =
      -(Real.exp (-r / (5 * s * ω) * (x + ω * (t ^ α / α))) / (-r / (5 * s * ω)) + -c₁) := by
    have he : -(r / (5 * s * ω)) * (x + ω * t ^ α / α) =
        -r / (5 * s * ω) * (x + ω * (t ^ α / α)) := by ring
    rw [he]
    field_simp [hr]
    ring
  rw [harg, Real.weierstrassP_neg]
  have he2 : -(2 * r / (5 * s * ω)) * (x + ω * t ^ α / α) =
      2 * (-r / (5 * s * ω)) * (x + ω * (t ^ α / α)) := by ring
  rw [he2]
  ring

/-- Rewriting `rlwBurgersSol₂` as the affine ansatz `a₀ + a₁ auxTanhQuadSol`. -/
lemma rlwBurgersSol₂_eq_ansatz {q s ω : ℝ} (hq : q ≠ 0) (hs : s ≠ 0) (hω : ω ≠ 0)
    (α p r x t : ℝ) :
    rlwBurgersSol₂ α p q r s ω x t =
      rlwBurgersParamA0 p q r s ω +
        rlwBurgersParamA1 q s ω 1 *
          auxTanhQuadSol (rlwBurgersParamA r s ω) 1 (x + ω * (t ^ α / α)) := by
  unfold rlwBurgersSol₂ rlwBurgersParamA0 rlwBurgersParamA1 rlwBurgersParamA
  rw [auxTanhQuadSol_def]
  have harg : (r / (10 * s * ω)) * (x + ω * t ^ α / α) =
      -(-r / (5 * s * ω) * (x + ω * (t ^ α / α)) / 2) := by ring
  rw [harg, Real.tanh_neg]
  field_simp [hq, hs, hω]
  ring

private lemma rlwBurgersSol₃_eq_ansatz {q s ω : ℝ} (hq : q ≠ 0) (hs : s ≠ 0) (hω : ω ≠ 0)
    (α p r x t : ℝ) :
    rlwBurgersSol₃ α p q r s ω x t =
      rlwBurgersParamA0 p q r s ω +
        rlwBurgersParamA1 q s ω 1 *
          auxCothQuadSol (rlwBurgersParamA r s ω) 1 (x + ω * (t ^ α / α)) := by
  unfold rlwBurgersSol₃ rlwBurgersParamA0 rlwBurgersParamA1 rlwBurgersParamA
  rw [auxCothQuadSol_def]
  have harg : (r / (10 * s * ω)) * (x + ω * t ^ α / α) =
      -(-r / (5 * s * ω) * (x + ω * (t ^ α / α)) / 2) := by ring
  rw [harg, Real.coth_neg]
  field_simp [hq, hs, hω]
  ring

/-- `rlwBurgersSol₁` solves `RLWBurgersConformablePDE` for all `α ≠ 0`, `t > 0`. -/
theorem rlwBurgersSol₁_solves {α p q r s ω c₁ g₃ x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hq : q ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (hω : ω ≠ 0) (hg₃ : g₃ ≠ 0)
    (hpole : (5 * s * ω / r) * Real.exp (-(r / (5 * s * ω)) * (x + ω * t ^ α / α)) + c₁ ∉
      Real.weierstrassPoleSet 0 g₃) :
    RLWBurgersConformablePDE α p q r s (rlwBurgersSol₁ α p q r s ω c₁ g₃) x t := by
  have ha : rlwBurgersParamA r s ω ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hr) (mul_ne_zero (mul_ne_zero (by norm_num) hs) hω)
  have hpole' : Real.exp (rlwBurgersParamA r s ω * (x + ω * (t ^ α / α))) /
      rlwBurgersParamA r s ω + -c₁ ∉ Real.weierstrassPoleSet 0 g₃ := by
    intro hm
    apply hpole
    have hneg := Real.neg_mem_weierstrassPoleSet_iff.mpr hm
    convert hneg using 1
    dsimp only [rlwBurgersParamA]
    have he : -(r / (5 * s * ω)) * (x + ω * t ^ α / α) =
        -r / (5 * s * ω) * (x + ω * (t ^ α / α)) := by ring
    rw [he]
    field_simp [hr, hs, hω]
    ring
  let U : ℝ → ℝ := fun u ↦ rlwBurgersParamA0 p q r s ω +
    rlwBurgersParamA1 q s ω 1 * auxWeierstrassSol (rlwBurgersParamA r s ω) 1 (-c₁) g₃ u
  have hF3 : ContDiffAt ℝ 3 (auxWeierstrassSol (rlwBurgersParamA r s ω) 1 (-c₁) g₃)
      (x + ω * (t ^ α / α)) :=
    (contDiffAt_auxWeierstrassSol hg₃ hpole').of_le le_top
  have hU3 : ContDiffAt ℝ 3 U (x + ω * (t ^ α / α)) :=
    contDiffAt_const.add (contDiffAt_const.mul hF3)
  have hz_cont : ContinuousAt
      (fun u ↦ Real.exp (rlwBurgersParamA r s ω * u) / rlwBurgersParamA r s ω + -c₁)
      (x + ω * (t ^ α / α)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _ |>.add
      continuous_const).continuousAt
  have hev_ode : ∀ᶠ u in 𝓝 (x + ω * (t ^ α / α)),
      SatisfiesAuxRiccatiWeierstrassODE
        (auxWeierstrassSol (rlwBurgersParamA r s ω) 1 (-c₁) g₃) (rlwBurgersParamA r s ω) 1 u := by
    filter_upwards
      [hz_cont.eventually ((Real.isOpen_compl_weierstrassPoleSet 0 g₃).mem_nhds hpole')]
      with u hu using auxWeierstrassSol_satisfiesODE ha one_ne_zero hg₃ hu
  have hfun : rlwBurgersSol₁ α p q r s ω c₁ g₃ = fun x' t' ↦ U (x' + ω * (t' ^ α / α)) := by
    ext x' t'
    exact rlwBurgersSol₁_eq_ansatz hr α p q s ω c₁ g₃ x' t'
  rw [hfun]
  exact rlwBurgersConformable_of_ode hα ht hU3
    (rlwBurgers_profile_of_aux hq hs hω hF3 hev_ode)

/-- `rlwBurgersSol₂` solves `RLWBurgersConformablePDE` for all `α ≠ 0`, `t > 0`. -/
theorem rlwBurgersSol₂_solves {α p q r s ω x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hq : q ≠ 0) (hs : s ≠ 0) (hω : ω ≠ 0) :
    RLWBurgersConformablePDE α p q r s (rlwBurgersSol₂ α p q r s ω) x t := by
  let U : ℝ → ℝ := fun u ↦ rlwBurgersParamA0 p q r s ω +
    rlwBurgersParamA1 q s ω 1 * auxTanhQuadSol (rlwBurgersParamA r s ω) 1 u
  have hF3 : ContDiffAt ℝ 3 (auxTanhQuadSol (rlwBurgersParamA r s ω) 1) (x + ω * (t ^ α / α)) :=
    ((contDiff_auxTanhQuadSol _ _).contDiffAt).of_le le_top
  have hU3 : ContDiffAt ℝ 3 U (x + ω * (t ^ α / α)) :=
    contDiffAt_const.add (contDiffAt_const.mul hF3)
  have hev_ode : ∀ᶠ u in 𝓝 (x + ω * (t ^ α / α)),
      SatisfiesAuxRiccatiWeierstrassODE
        (auxTanhQuadSol (rlwBurgersParamA r s ω) 1) (rlwBurgersParamA r s ω) 1 u :=
    Eventually.of_forall fun u ↦ auxTanhQuadSol_satisfiesODE one_ne_zero u
  have hfun : rlwBurgersSol₂ α p q r s ω = fun x' t' ↦ U (x' + ω * (t' ^ α / α)) := by
    ext x' t'
    exact rlwBurgersSol₂_eq_ansatz hq hs hω α p r x' t'
  rw [hfun]
  exact rlwBurgersConformable_of_ode hα ht hU3 (rlwBurgers_profile_of_aux hq hs hω hF3 hev_ode)

/-- At `α = 1`, `rlwBurgersSol₂` also solves `RLWBurgersClassicalPDE` (`eq3:8`). -/
theorem rlwBurgersSol₂_solves_classical_one {p q r s ω x t : ℝ}
    (ht : 0 < t) (hq : q ≠ 0) (hs : s ≠ 0) (hω : ω ≠ 0) :
    RLWBurgersClassicalPDE 1 p q r s (rlwBurgersSol₂ 1 p q r s ω) x t := by
  let U : ℝ → ℝ := fun u ↦ rlwBurgersParamA0 p q r s ω +
    rlwBurgersParamA1 q s ω 1 * auxTanhQuadSol (rlwBurgersParamA r s ω) 1 u
  have hF3 : ContDiffAt ℝ 3 (auxTanhQuadSol (rlwBurgersParamA r s ω) 1)
      (x + ω * (t ^ (1 : ℝ) / 1)) :=
    ((contDiff_auxTanhQuadSol _ _).contDiffAt).of_le le_top
  have hU3 : ContDiffAt ℝ 3 U (x + ω * (t ^ (1 : ℝ) / 1)) :=
    contDiffAt_const.add (contDiffAt_const.mul hF3)
  have hev_ode : ∀ᶠ u in 𝓝 (x + ω * (t ^ (1 : ℝ) / 1)),
      SatisfiesAuxRiccatiWeierstrassODE
        (auxTanhQuadSol (rlwBurgersParamA r s ω) 1) (rlwBurgersParamA r s ω) 1 u :=
    Eventually.of_forall fun u ↦ auxTanhQuadSol_satisfiesODE one_ne_zero u
  have hfun : rlwBurgersSol₂ 1 p q r s ω = fun x' t' ↦ U (x' + ω * (t' ^ (1 : ℝ) / 1)) := by
    ext x' t'
    exact rlwBurgersSol₂_eq_ansatz hq hs hω 1 p r x' t'
  rw [hfun]
  exact rlwBurgersClassical_of_ode_one ht hU3 (rlwBurgers_profile_of_aux hq hs hω hF3 hev_ode)

/-- `rlwBurgersSol₃` solves `RLWBurgersConformablePDE` for all `α ≠ 0`, `t > 0` away from zeros of
`sinh((r / (10 s ω))(x + ω t^α / α))`. -/
theorem rlwBurgersSol₃_solves {α p q r s ω x t : ℝ}
    (hα : α ≠ 0) (ht : 0 < t) (hq : q ≠ 0) (hs : s ≠ 0) (hω : ω ≠ 0)
    (hsinh : Real.sinh ((r / (10 * s * ω)) * (x + ω * t ^ α / α)) ≠ 0) :
    RLWBurgersConformablePDE α p q r s (rlwBurgersSol₃ α p q r s ω) x t := by
  have hsinh' : Real.sinh (rlwBurgersParamA r s ω * (x + ω * (t ^ α / α)) / 2) ≠ 0 := by
    have heq : rlwBurgersParamA r s ω * (x + ω * (t ^ α / α)) / 2 =
        -((r / (10 * s * ω)) * (x + ω * t ^ α / α)) := by
      dsimp only [rlwBurgersParamA]; ring
    rw [heq, Real.sinh_neg]
    exact neg_ne_zero.mpr hsinh
  let U : ℝ → ℝ := fun u ↦ rlwBurgersParamA0 p q r s ω +
    rlwBurgersParamA1 q s ω 1 * auxCothQuadSol (rlwBurgersParamA r s ω) 1 u
  have hF3 : ContDiffAt ℝ 3 (auxCothQuadSol (rlwBurgersParamA r s ω) 1) (x + ω * (t ^ α / α)) :=
    (contDiffAt_auxCothQuadSol hsinh').of_le le_top
  have hU3 : ContDiffAt ℝ 3 U (x + ω * (t ^ α / α)) :=
    contDiffAt_const.add (contDiffAt_const.mul hF3)
  have hcont_s : Continuous (fun u : ℝ ↦ Real.sinh (rlwBurgersParamA r s ω * u / 2)) :=
    Real.continuous_sinh.comp ((continuous_const.mul continuous_id).div_const 2)
  have hev_ode : ∀ᶠ u in 𝓝 (x + ω * (t ^ α / α)),
      SatisfiesAuxRiccatiWeierstrassODE
        (auxCothQuadSol (rlwBurgersParamA r s ω) 1) (rlwBurgersParamA r s ω) 1 u := by
    filter_upwards [hcont_s.continuousAt.eventually_ne hsinh'] with u hs using
      auxCothQuadSol_satisfiesODE one_ne_zero hs
  have hfun : rlwBurgersSol₃ α p q r s ω = fun x' t' ↦ U (x' + ω * (t' ^ α / α)) := by
    ext x' t'
    exact rlwBurgersSol₃_eq_ansatz hq hs hω α p r x' t'
  rw [hfun]
  exact rlwBurgersConformable_of_ode hα ht hU3 (rlwBurgers_profile_of_aux hq hs hω hF3 hev_ode)

end Papers.arxiv_2011_05635
