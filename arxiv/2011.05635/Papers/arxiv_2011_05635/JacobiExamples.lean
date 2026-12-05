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
# Exponential--Jacobi and Solitary Solutions to Conformable Fractional PDEs

Formalizes Section 3, Examples 4, 5, and 6 of
Sirendaoreji (`arXiv:2011.05635`):
1. The time-fractional Cahn--Allen equation (`eq3:11`), its traveling-wave ODE (`eq3:12`),
   parameter solution (`eq3:13`), and four traveling-wave solutions `u₁, ..., u₄`.
2. The space--time fractional mKdV--Burgers equation (`eq3:14`), its traveling-wave ODE
   (`eq3:15`), parameter solution (`eq3:16`), and six traveling-wave solutions `u₁, ..., u₆`
   (with the corrected positivity condition `s λ > 0` for `u₆`).
3. The space--time fractional telegraph equation (`eq3:17`), its traveling-wave ODE (`eq3:18`),
   both parameter branches (`eq3:19`) and (`eq3:20`), and all twelve traveling-wave solutions
   `u₁, ..., u₁₂` (with the corrected half-argument `η^± / 2` in `u₃, u₄, u₉, u₁₀`).

## Main declarations

- `Papers.arxiv_2011_05635.CahnAllenEquation`, `Papers.arxiv_2011_05635.CahnAllenODE`,
  `Papers.arxiv_2011_05635.cahnAllenSol₁`--`cahnAllenSol₄`: Example 4 (`eq3:11`--`eq3:13`).
- `Papers.arxiv_2011_05635.MKdVBurgersEquation`, `Papers.arxiv_2011_05635.MKdVBurgersODE`,
  `Papers.arxiv_2011_05635.mkdvBurgersSol₁`--`mkdvBurgersSol₆`: Example 5 (`eq3:14`--`eq3:16`).
- `Papers.arxiv_2011_05635.TelegraphEquation`, `Papers.arxiv_2011_05635.TelegraphODE`,
  `Papers.arxiv_2011_05635.telegraphEtaPlus`, `Papers.arxiv_2011_05635.telegraphEtaMinus`,
  `Papers.arxiv_2011_05635.telegraphSol₁`--`telegraphSol₁₂`: Example 6 (`eq3:17`--`eq3:20`).

## Source correspondence

* `main.tex` (`arXiv:2011.05635`, ):
  - , --: `CahnAllenEquation`, `CahnAllenODE`,
    `cahnAllen_of_ode`, `cahnAllen_profile_of_aux`, `cahnAllenSol₁`--`cahnAllenSol₄`,
    `cahnAllenSol₁_solves`--`cahnAllenSol₄_solves`.
  - , --: `MKdVBurgersEquation`, `MKdVBurgersODE`,
    `mkdvBurgers_of_ode`, `mkdvBurgers_profile_of_aux`, `mkdvBurgersSol₁`--`mkdvBurgersSol₆`,
    `mkdvBurgersSol₁_solves`--`mkdvBurgersSol₆_solves`.
  - , --: `TelegraphEquation`, `TelegraphODE`,
    `telegraph_of_ode`, `telegraph_profile_of_aux_plus`, `telegraph_profile_of_aux_minus`,
    `telegraphSol₁`--`telegraphSol₁₂`, `telegraphSol₁_solves`--`telegraphSol₁₂_solves`.

## Formalization Notes

* In Example 5 (, p. 7), solution `u₆(x, t)` (`c = -2`) is printed with side condition
  `s λ < 0` instead of `s λ > 0` (needed for `3 s / λ > 0` under the square root); `mkdvBurgersSol₆`
  uses the repaired condition `0 < s * lam`.
* In Example 6 (, pp. 8--9), the solitary solutions `u₃, u₄, u₉, u₁₀` are printed
  with argument `η^±` inside `tanh`/`coth` instead of `η^± / 2` (omitting the factor `1 / 2` from
  `(a / 2) ξ` in `eq2:9`); `telegraphSol₃`, `telegraphSol₄`, `telegraphSol₉`, and
  `telegraphSol₁₀` use the repaired argument `η^± / 2`. Both discrepancies are disproved on the
  printed formulas in `Papers/arxiv_2011_05635/ErrataCounterexamples.lean`.
-/

public noncomputable section

open Filter Topology

namespace Papers.arxiv_2011_05635

/-! ### Example 4: Time-fractional Cahn--Allen equation (, `eq3:11`--`eq3:13`) -/

/-- Time-fractional Cahn--Allen equation `D_t^α u - u_{xx} - u + u³ = 0` (`eq3:11`). -/
def CahnAllenEquation (α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  FractionalCalculus.conformableDerivT α u x t -
    iteratedDeriv 2 (fun x' ↦ u x' t) x - u x t + u x t ^ 3 = 0

/-- Traveling-wave ODE `ω U' - U'' - U + U³ = 0` (`eq3:12`). -/
def CahnAllenODE (ω : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : Prop :=
  ω * deriv U ξ - iteratedDeriv 2 U ξ - U ξ + U ξ ^ 3 = 0

/-- Traveling-wave reduction from (`eq3:12`) to (`eq3:11`) for `α ≠ 0`, `t > 0`, and `x ∈ ℝ`. -/
theorem cahnAllen_of_ode {U : ℝ → ℝ} {α ω x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hd : DifferentiableAt ℝ U (x + ω * (t ^ α / α)))
    (hode : CahnAllenODE ω U (x + ω * (t ^ α / α))) :
    CahnAllenEquation α (fun x' t' ↦ U (x' + ω * (t' ^ α / α))) x t := by
  have hdt :
      FractionalCalculus.conformableDerivT α (fun x' t' ↦ U (x' + ω * (t' ^ α / α))) x t =
        ω * deriv U (x + ω * (t ^ α / α)) := by
    simpa [FractionalCalculus.conformableDerivT_def, waveCoord_one_right] using
      FractionalCalculus.conformableDerivT_wave_real (β := 1) hα ht (by simpa using hd)
  have hdx2 := FractionalCalculus.iteratedDeriv_wave_x (U := U) 2 α ω x t
  unfold CahnAllenEquation
  rw [hdt, hdx2]
  exact hode

/-- Parameter branch (`eq3:13`) with `c = 2`, `σ ^ 2 = 1`: `a = σ (√2 / 2)`, `a₁ = σ √2`,
`ω = -σ (3 √2 / 2)` yields a solution of (`eq3:12`). -/
theorem cahnAllen_profile_of_aux {F : ℝ → ℝ} {σ ξ : ℝ} (hσ : σ ^ 2 = 1)
    (hode : SatisfiesAuxCubicJacobiODE F (σ * (√2 / 2)) 2 ξ) :
    CahnAllenODE (-σ * (3 * √2 / 2)) (fun s ↦ (σ * √2) * F s) ξ := by
  have hred := linear_ansatz_second_order_cubic_reduction
    (a := σ * (√2 / 2)) (c := 2) (a₁ := σ * √2)
    (A₂ := -1) (A₁ := -σ * (3 * √2 / 2)) (B₁ := -1) (B₃ := 1) hode
  unfold CahnAllenODE
  have hlin : (-σ * (3 * √2 / 2)) * deriv (fun s ↦ σ * √2 * F s) ξ -
      iteratedDeriv 2 (fun s ↦ σ * √2 * F s) ξ - σ * √2 * F ξ + (σ * √2 * F ξ) ^ 3 =
      (-1) * iteratedDeriv 2 (fun s ↦ σ * √2 * F s) ξ +
        (-σ * (3 * √2 / 2)) * deriv (fun s ↦ σ * √2 * F s) ξ +
        (-1) * (σ * √2 * F ξ) + 1 * (σ * √2 * F ξ) ^ 3 := by ring
  rw [hlin, hred]
  have e1 : -3 * (σ * (√2 / 2)) * (-1) * (σ * √2) + -σ * (3 * √2 / 2) * (σ * √2) = 0 := by ring
  have e2 : -2 * (σ * (√2 / 2)) ^ 2 * (-1) * (σ * √2) + -1 * (σ * √2) = 0 := by
    calc
      -2 * (σ * (√2 / 2)) ^ 2 * (-1) * (σ * √2) + -1 * (σ * √2)
        = (σ ^ 2 * ((√2) ^ 2 / 2) - 1) * (σ * √2) := by ring
      _ = (1 * (2 / 2) - 1) * (σ * √2) := by rw [hσ, Real.sq_sqrt zero_le_two]
      _ = 0 := by ring
  have e3 : 1 * (σ * √2) ^ 3 + 2 * (-1) * (σ * √2) = 0 := by
    calc
      1 * (σ * √2) ^ 3 + 2 * (-1) * (σ * √2)
        = (σ ^ 2 * (√2) ^ 2 - 2) * (σ * √2) := by ring
      _ = (1 * 2 - 2) * (σ * √2) := by rw [hσ, Real.sq_sqrt zero_le_two]
      _ = 0 := by ring
  rw [e1, e2, e3]
  ring

/-- Exponential--`ds` solution `u₁(x, t)` (`σ ^ 2 = 1`, `ε ^ 2 = 1`) for Example 4 (`eq3:11`). -/
def cahnAllenSol₁ (α σ ε c₂ x t : ℝ) : ℝ :=
  ε * Real.exp (-σ * (√2 / 2) * (x - σ * (3 * √2 / (2 * α)) * t ^ α)) *
    TauCeti.Real.jacobiDs (√2 / 2)
      (Real.exp (-σ * (√2 / 2) * (x - σ * (3 * √2 / (2 * α)) * t ^ α)) + c₂)

/-- Exponential--`nc` solution `u₂(x, t)` (`σ ^ 2 = 1`, `ε ^ 2 = 1`) for Example 4 (`eq3:11`). -/
def cahnAllenSol₂ (α σ ε c₂ x t : ℝ) : ℝ :=
  ε * Real.exp (-σ * (√2 / 2) * (x - σ * (3 * √2 / (2 * α)) * t ^ α)) *
    TauCeti.Real.jacobiNc (√2 / 2)
      (√2 * Real.exp (-σ * (√2 / 2) * (x - σ * (3 * √2 / (2 * α)) * t ^ α)) + c₂)

/-- Solitary `tanh` solution `u₃(x, t)` (`σ ^ 2 = 1`, `ε ^ 2 = 1`) for Example 4 (`eq3:11`). -/
def cahnAllenSol₃ (α σ ε x t : ℝ) : ℝ :=
  (ε / 2) * (1 - Real.tanh (σ * (√2 / 4) * (x - σ * (3 * √2 * t ^ α / (2 * α)))))

/-- Singular `coth` solution `u₄(x, t)` (`σ ^ 2 = 1`, `ε ^ 2 = 1`) for Example 4 (`eq3:11`). -/
def cahnAllenSol₄ (α σ ε x t : ℝ) : ℝ :=
  (ε / 2) * (1 - Real.coth (σ * (√2 / 4) * (x - σ * (3 * √2 * t ^ α / (2 * α)))))

private lemma cahnAllen_phase_eq (α σ x t : ℝ) :
    -σ * (√2 / 2) * (x - σ * (3 * √2 / (2 * α)) * t ^ α) =
      -(σ * (√2 / 2)) * (x + (-σ * (3 * √2 / 2)) * (t ^ α / α)) := by
  ring

/-- `cahnAllenSol₁` solves the time-fractional Cahn--Allen equation (`eq3:11`). -/
theorem cahnAllenSol₁_solves {α σ ε c₂ x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (hsn : TauCeti.Real.jacobiSn (√2 / 2)
      (Real.exp (-σ * (√2 / 2) * (x - σ * (3 * √2 / (2 * α)) * t ^ α)) + c₂) ≠ 0) :
    CahnAllenEquation α (cahnAllenSol₁ α σ ε c₂) x t := by
  have hsn' : TauCeti.Real.jacobiSn (√2 / 2)
      (Real.exp (-(σ * (√2 / 2)) * (x + (-σ * (3 * √2 / 2)) * (t ^ α / α))) + c₂) ≠ 0 := by
    rwa [← cahnAllen_phase_eq]
  have hF := contDiffAt_auxJacobiDsSol (ε := ε) (a := σ * (√2 / 2)) (c₂ := c₂) hsn'
  let U : ℝ → ℝ := fun s ↦ (σ * √2) * auxJacobiDsSol ε (σ * (√2 / 2)) c₂ s
  have hfun : cahnAllenSol₁ α σ ε c₂ =
      fun x' t' ↦ U (x' + (-σ * (3 * √2 / 2)) * (t' ^ α / α)) := by
    ext x' t'
    dsimp only [U]
    unfold cahnAllenSol₁
    rw [auxJacobiDsSol_def, cahnAllen_phase_eq]
    calc
      ε * Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) *
          TauCeti.Real.jacobiDs (√2 / 2)
            (Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) + c₂)
        = (σ ^ 2 * ((√2) ^ 2 / 2)) *
            (ε * Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) *
              TauCeti.Real.jacobiDs (√2 / 2)
                (Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) + c₂)) := by
          rw [hσ, Real.sq_sqrt zero_le_two]; ring
      _ = σ * √2 * (ε * (σ * (√2 / 2)) *
            Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) *
            TauCeti.Real.jacobiDs (√2 / 2)
              (Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) + c₂)) := by
          ring
  rw [hfun]
  exact cahnAllen_of_ode (U := U) hα ht
    (contDiffAt_const.mul hF |>.differentiableAt (by simp))
    (cahnAllen_profile_of_aux hσ (auxJacobiDsSol_satisfiesODE hε hsn'))

/-- `cahnAllenSol₂` solves the time-fractional Cahn--Allen equation (`eq3:11`). -/
theorem cahnAllenSol₂_solves {α σ ε c₂ x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (hcn : TauCeti.Real.jacobiCn (√2 / 2)
      (√2 * Real.exp (-σ * (√2 / 2) * (x - σ * (3 * √2 / (2 * α)) * t ^ α)) + c₂) ≠ 0) :
    CahnAllenEquation α (cahnAllenSol₂ α σ ε c₂) x t := by
  have hcn' : TauCeti.Real.jacobiCn (√2 / 2)
      (√2 * Real.exp (-(σ * (√2 / 2)) * (x + (-σ * (3 * √2 / 2)) * (t ^ α / α))) + c₂) ≠ 0 := by
    rwa [← cahnAllen_phase_eq]
  have hF := contDiffAt_auxJacobiNcSol (ε := ε) (a := σ * (√2 / 2)) (c₂ := c₂) hcn'
  let U : ℝ → ℝ := fun s ↦ (σ * √2) * auxJacobiNcSol ε (σ * (√2 / 2)) c₂ s
  have hfun : cahnAllenSol₂ α σ ε c₂ =
      fun x' t' ↦ U (x' + (-σ * (3 * √2 / 2)) * (t' ^ α / α)) := by
    ext x' t'
    dsimp only [U]
    unfold cahnAllenSol₂
    rw [auxJacobiNcSol_def, cahnAllen_phase_eq]
    calc
      ε * Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) *
          TauCeti.Real.jacobiNc (√2 / 2)
            (√2 * Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) + c₂)
        = (σ ^ 2 * ((√2) ^ 2 / 2)) *
            (ε * Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) *
              TauCeti.Real.jacobiNc (√2 / 2)
                (√2 * Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) +
                  c₂)) := by
          rw [hσ, Real.sq_sqrt zero_le_two]; ring
      _ = σ * √2 * (ε * (σ * (√2 / 2)) *
            Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) *
            TauCeti.Real.jacobiNc (√2 / 2)
              (√2 * Real.exp (-(σ * (√2 / 2)) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α))) +
                c₂)) := by
          ring
  rw [hfun]
  exact cahnAllen_of_ode (U := U) hα ht
    (contDiffAt_const.mul hF |>.differentiableAt (by simp))
    (cahnAllen_profile_of_aux hσ (auxJacobiNcSol_satisfiesODE hε hcn'))

/-- `cahnAllenSol₃` solves the time-fractional Cahn--Allen equation (`eq3:11`). -/
theorem cahnAllenSol₃_solves {α σ ε x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1) :
    CahnAllenEquation α (cahnAllenSol₃ α σ ε) x t := by
  let U : ℝ → ℝ := fun s ↦ (σ * √2) * auxTanhLinearSol ε (σ * (√2 / 2)) s
  have hfun : cahnAllenSol₃ α σ ε =
      fun x' t' ↦ U (x' + (-σ * (3 * √2 / 2)) * (t' ^ α / α)) := by
    ext x' t'
    dsimp only [U]
    unfold cahnAllenSol₃
    rw [auxTanhLinearSol_def]
    have harg : σ * (√2 / 4) * (x' - σ * (3 * √2 * t' ^ α / (2 * α))) =
        σ * (√2 / 2) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α)) / 2 := by ring
    rw [harg]
    calc
      (ε / 2) * (1 - Real.tanh (σ * (√2 / 2) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α)) / 2))
        = (σ ^ 2 * ((√2) ^ 2 / 2)) *
            ((ε / 2) * (1 - Real.tanh (σ * (√2 / 2) *
              (x' + -σ * (3 * √2 / 2) * (t' ^ α / α)) / 2))) := by
          rw [hσ, Real.sq_sqrt zero_le_two]; ring
      _ = σ * √2 * (ε * (σ * (√2 / 2)) / 2 *
            (1 - Real.tanh (σ * (√2 / 2) *
              (x' + -σ * (3 * √2 / 2) * (t' ^ α / α)) / 2))) := by ring
  rw [hfun]
  exact cahnAllen_of_ode (U := U) hα ht
    (contDiffAt_const.mul (contDiff_auxTanhLinearSol _ _).contDiffAt |>.differentiableAt (by simp))
    (cahnAllen_profile_of_aux hσ (auxTanhLinearSol_satisfiesODE hε _))

/-- `cahnAllenSol₄` solves the time-fractional Cahn--Allen equation (`eq3:11`) away from zeros of
`sinh(σ (√2 / 4) (x - σ (3 √2 t^α / (2 α))))`. -/
theorem cahnAllenSol₄_solves {α σ ε x t : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (hsinh : Real.sinh (σ * (√2 / 4) * (x - σ * (3 * √2 * t ^ α / (2 * α)))) ≠ 0) :
    CahnAllenEquation α (cahnAllenSol₄ α σ ε) x t := by
  have hsinh' : Real.sinh (σ * (√2 / 2) * (x + (-σ * (3 * √2 / 2)) * (t ^ α / α)) / 2) ≠ 0 := by
    convert hsinh using 2; ring
  let U : ℝ → ℝ := fun s ↦ (σ * √2) * auxCothLinearSol ε (σ * (√2 / 2)) s
  have hfun : cahnAllenSol₄ α σ ε =
      fun x' t' ↦ U (x' + (-σ * (3 * √2 / 2)) * (t' ^ α / α)) := by
    ext x' t'
    dsimp only [U]
    unfold cahnAllenSol₄
    rw [auxCothLinearSol_def]
    have harg : σ * (√2 / 4) * (x' - σ * (3 * √2 * t' ^ α / (2 * α))) =
        σ * (√2 / 2) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α)) / 2 := by ring
    rw [harg]
    calc
      (ε / 2) * (1 - Real.coth (σ * (√2 / 2) * (x' + -σ * (3 * √2 / 2) * (t' ^ α / α)) / 2))
        = (σ ^ 2 * ((√2) ^ 2 / 2)) *
            ((ε / 2) * (1 - Real.coth (σ * (√2 / 2) *
              (x' + -σ * (3 * √2 / 2) * (t' ^ α / α)) / 2))) := by
          rw [hσ, Real.sq_sqrt zero_le_two]; ring
      _ = σ * √2 * (ε * (σ * (√2 / 2)) / 2 *
            (1 - Real.coth (σ * (√2 / 2) *
              (x' + -σ * (3 * √2 / 2) * (t' ^ α / α)) / 2))) := by ring
  rw [hfun]
  have hd_u : DifferentiableAt ℝ U (x + (-σ * (3 * √2 / 2)) * (t ^ α / α)) :=
    (contDiffAt_const.mul (contDiffAt_auxCothLinearSol hsinh')).differentiableAt (by simp)
  exact cahnAllen_of_ode (U := U) hα ht hd_u
    (cahnAllen_profile_of_aux hσ (auxCothLinearSol_satisfiesODE hε hsinh'))

/-! ### Example 5: Space--time fractional mKdV--Burgers equation (, `eq3:14`--`eq3:16`)
-/

/-- Space--time fractional mKdV--Burgers equation
`D_t^α u + λ u² D_x^α u + r D_x^{2α} u + s D_x^{3α} u = 0` (`eq3:14`). -/
def MKdVBurgersEquation (α lam r s : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  FractionalCalculus.conformableDerivT α u x t +
    lam * u x t ^ 2 * FractionalCalculus.conformableDerivX α u x t +
    r * FractionalCalculus.iteratedConformableDerivX 2 α u x t +
    s * FractionalCalculus.iteratedConformableDerivX 3 α u x t = 0

/-- Traveling-wave ODE `ω U' + λ U² U' + r U'' + s U''' = 0` (`eq3:15`). -/
def MKdVBurgersODE (lam r s ω : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : Prop :=
  ω * deriv U ξ + lam * U ξ ^ 2 * deriv U ξ +
    r * iteratedDeriv 2 U ξ + s * iteratedDeriv 3 U ξ = 0

/-- Traveling-wave reduction from (`eq3:15`) to (`eq3:14`) for `α ≠ 0`, `x > 0`, `t > 0`. -/
theorem mkdvBurgers_of_ode {U : ℝ → ℝ} {α lam r s ω x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hU : ContDiffAt ℝ 3 U (waveCoord α α ω x t))
    (hode : MKdVBurgersODE lam r s ω U (waveCoord α α ω x t)) :
    MKdVBurgersEquation α lam r s (fun x' t' ↦ U (waveCoord α α ω x' t')) x t := by
  have hU' : ContDiffAt ℝ 3 U (FractionalCalculus.conformableSpaceTimeWaveCoord α α ω x t) := by
    rwa [← waveCoord_eq_conformableSpaceTimeWaveCoord]
  have hd1 : DifferentiableAt ℝ U (FractionalCalculus.conformableSpaceTimeWaveCoord α α ω x t) :=
    hU'.differentiableAt (by norm_num)
  have hd2 : ContDiffAt ℝ 2 U (FractionalCalculus.conformableSpaceTimeWaveCoord α α ω x t) :=
    hU'.of_le (by norm_num)
  have hdt := FractionalCalculus.conformableDerivT_wave_real hα ht hd1
  have hdx1 := FractionalCalculus.conformableDerivX_wave hα hx hd1
  have hdx2 := FractionalCalculus.iteratedConformableDerivX_wave (n := 2) hα hx hd2
  have hdx3 := FractionalCalculus.iteratedConformableDerivX_wave (n := 3) hα hx hU'
  have hfn : (fun x' t' ↦ U (waveCoord α α ω x' t')) =
      fun x' t' ↦ U (FractionalCalculus.conformableSpaceTimeWaveCoord α α ω x' t') := by
    ext x' t'; rw [waveCoord_eq_conformableSpaceTimeWaveCoord]
  unfold MKdVBurgersEquation
  rw [hfn, hdt, hdx1, hdx2, hdx3, ← waveCoord_eq_conformableSpaceTimeWaveCoord, ← hfn]
  exact hode

/-- Parameter branch (`eq3:16`): `a = r / (3 s)`, `a₁ = √(-3 c s / lam)`, `ω = 2 r² / (9 s)` yields
a solution of (`eq3:15`) when `0 ≤ -3 * c * s / lam`, `lam ≠ 0`, `s ≠ 0`. -/
theorem mkdvBurgers_profile_of_aux {F : ℝ → ℝ} {lam r s c ξ : ℝ}
    (hlam : lam ≠ 0) (hs : s ≠ 0) (hpos : 0 ≤ -3 * c * s / lam)
    (hf : ContDiffAt ℝ 3 F ξ)
    (hode : ∀ᶠ u in 𝓝 ξ, SatisfiesAuxCubicJacobiODE F (r / (3 * s)) c u) :
    MKdVBurgersODE lam r s (2 * r ^ 2 / (9 * s))
      (fun u ↦ √(-3 * c * s / lam) * F u) ξ := by
  have hred := linear_ansatz_third_order_reduction
    (a := r / (3 * s)) (c := c) (a₁ := √(-3 * c * s / lam))
    (ω := 2 * r ^ 2 / (9 * s)) (lam := lam) (r := r) (s := s) hf hode
  unfold MKdVBurgersODE
  rw [hred]
  have e1 : 6 * (r / (3 * s)) ^ 3 * s * √(-3 * c * s / lam) -
      2 * (r / (3 * s)) ^ 2 * r * √(-3 * c * s / lam) = 0 := by
    field_simp [hs]; ring
  have e2 : lam * √(-3 * c * s / lam) ^ 3 + 3 * c * s * √(-3 * c * s / lam) = 0 := by
    calc
      lam * √(-3 * c * s / lam) ^ 3 + 3 * c * s * √(-3 * c * s / lam)
        = (lam * √(-3 * c * s / lam) ^ 2 + 3 * c * s) * √(-3 * c * s / lam) := by ring
      _ = (lam * (-3 * c * s / lam) + 3 * c * s) * √(-3 * c * s / lam) := by
          rw [Real.sq_sqrt hpos]
      _ = 0 := by field_simp [hlam]; ring
  have e3 : -3 * (r / (3 * s)) * c * s * √(-3 * c * s / lam) +
      c * r * √(-3 * c * s / lam) = 0 := by
    field_simp [hs]; ring
  have e4 : 7 * (r / (3 * s)) ^ 2 * s * √(-3 * c * s / lam) -
      3 * (r / (3 * s)) * r * √(-3 * c * s / lam) +
      2 * r ^ 2 / (9 * s) * √(-3 * c * s / lam) = 0 := by
    field_simp [hs]; ring
  rw [e1, e2, e3, e4]
  ring

/-- Traveling-wave phase `(x^α / α) + (2 r² t^α / (9 s α))` for Example 5 (`eq3:16`). -/
def mkdvPhase (α r s x t : ℝ) : ℝ := x ^ α / α + 2 * r ^ 2 * t ^ α / (9 * s * α)

/-- Definitional unfolding of `mkdvPhase`. -/
lemma mkdvPhase_def (α r s x t : ℝ) :
    mkdvPhase α r s x t = x ^ α / α + 2 * r ^ 2 * t ^ α / (9 * s * α) := by
  unfold mkdvPhase
  rfl

private lemma mkdvPhase_eq_waveCoord (α r s x t : ℝ) :
    mkdvPhase α r s x t = waveCoord α α (2 * r ^ 2 / (9 * s)) x t := by
  rw [mkdvPhase_def, waveCoord_def]
  ring

/-- Solution `u₁(x, t)` (`c = 2`, `s λ < 0`) for Example 5 (`eq3:14`). -/
def mkdvBurgersSol₁ (α lam r s ε c₂ x t : ℝ) : ℝ :=
  (r * ε / (3 * s)) * √(-(6 * s / lam)) *
    Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) *
    TauCeti.Real.jacobiDs (√2 / 2) (Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) + c₂)

/-- Solution `u₂(x, t)` (`c = 2`, `s λ < 0`) for Example 5 (`eq3:14`). -/
def mkdvBurgersSol₂ (α lam r s ε c₂ x t : ℝ) : ℝ :=
  (r * ε / (3 * s)) * √(-(6 * s / lam)) *
    Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) *
    TauCeti.Real.jacobiNc (√2 / 2) (√2 * Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) + c₂)

/-- Solution `u₃(x, t)` (`c = 2`, `s λ < 0`) for Example 5 (`eq3:14`). -/
def mkdvBurgersSol₃ (α lam r s ε x t : ℝ) : ℝ :=
  -(r * ε / (6 * s)) * √(-(6 * s / lam)) *
    (1 - Real.tanh ((r / (6 * s)) * mkdvPhase α r s x t))

/-- Solution `u₄(x, t)` (`c = 2`, `s λ < 0`) for Example 5 (`eq3:14`). -/
def mkdvBurgersSol₄ (α lam r s ε x t : ℝ) : ℝ :=
  -(r * ε / (6 * s)) * √(-(6 * s / lam)) *
    (1 - Real.coth ((r / (6 * s)) * mkdvPhase α r s x t))

/-- Solution `u₅(x, t)` (`c = -2`, `s λ > 0`) for Example 5 (`eq3:14`). -/
def mkdvBurgersSol₅ (α lam r s ε c₂ x t : ℝ) : ℝ :=
  (r * ε / (3 * s)) * √(6 * s / lam) *
    Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) *
    TauCeti.Real.jacobiCn (√2 / 2) (√2 * Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) + c₂)

/-- Solution `u₆(x, t)` (`c = -2`, repaired condition `s λ > 0`) for Example 5 (`eq3:14`). -/
def mkdvBurgersSol₆ (α lam r s ε c₂ x t : ℝ) : ℝ :=
  (r * ε / (3 * s)) * √(3 * s / lam) *
    Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) *
    TauCeti.Real.jacobiSd (√2 / 2) (√2 * Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) + c₂)

/-- Definitional unfolding of `mkdvBurgersSol₆`. -/
lemma mkdvBurgersSol₆_def (α lam r s ε c₂ x t : ℝ) :
    mkdvBurgersSol₆ α lam r s ε c₂ x t =
      (r * ε / (3 * s)) * √(3 * s / lam) *
        Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) *
        TauCeti.Real.jacobiSd (√2 / 2)
          (√2 * Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) + c₂) := by
  unfold mkdvBurgersSol₆
  rfl

private lemma div_pos_of_mul_pos_real {a b : ℝ} (h : 0 < a * b) : 0 < a / b := by
  by_cases hb : 0 < b
  · exact div_pos (pos_of_mul_pos_left h hb.le) hb
  · have hb_ne : b ≠ 0 := right_ne_zero_of_mul h.ne'
    have hb_neg : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hb_ne
    exact div_pos_of_neg_of_neg (neg_of_mul_pos_left h hb_neg.le) hb_neg

private lemma div_neg_of_mul_neg_real {a b : ℝ} (h : a * b < 0) : a / b < 0 := by
  have hpos : 0 < (-a) * b := by linarith
  have hdiv : 0 < (-a) / b := div_pos_of_mul_pos_real hpos
  rw [neg_div] at hdiv
  linarith

/-- `mkdvBurgersSol₁` solves the space--time fractional mKdV--Burgers equation (`eq3:14`). -/
theorem mkdvBurgersSol₁_solves {α lam r s ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hs : s ≠ 0) (hsl : s * lam < 0) (hε : ε ^ 2 = 1)
    (hsn : TauCeti.Real.jacobiSn (√2 / 2)
      (Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) + c₂) ≠ 0) :
    MKdVBurgersEquation α lam r s (mkdvBurgersSol₁ α lam r s ε c₂) x t := by
  have hlam : lam ≠ 0 := by intro h; rw [h, mul_zero] at hsl; exact lt_irrefl 0 hsl
  have hpos : 0 ≤ -3 * 2 * s / lam := by
    have : 0 < -((6 * s) / lam) := neg_pos.mpr (div_neg_of_mul_neg_real (by linarith))
    linarith [show -3 * 2 * s / lam = -((6 * s) / lam) by ring]
  have hsn' : TauCeti.Real.jacobiSn (√2 / 2)
      (Real.exp (-(r / (3 * s)) * waveCoord α α (2 * r ^ 2 / (9 * s)) x t) + c₂) ≠ 0 := by
    rwa [← mkdvPhase_eq_waveCoord]
  let U : ℝ → ℝ := fun u ↦ √(-3 * 2 * s / lam) * auxJacobiDsSol ε (r / (3 * s)) c₂ u
  have hF3 : ContDiffAt ℝ 3 (auxJacobiDsSol ε (r / (3 * s)) c₂)
      (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    (contDiffAt_auxJacobiDsSol hsn').of_le (by simp)
  have hU3 : ContDiffAt ℝ 3 U (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    contDiffAt_const.mul hF3
  have hz_cont : ContinuousAt (fun u ↦ Real.exp (-(r / (3 * s)) * u) + c₂)
      (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).add
      continuous_const).continuousAt
  have hev_ode : ∀ᶠ u in 𝓝 (waveCoord α α (2 * r ^ 2 / (9 * s)) x t),
      SatisfiesAuxCubicJacobiODE (auxJacobiDsSol ε (r / (3 * s)) c₂) (r / (3 * s)) 2 u := by
    filter_upwards [hz_cont.eventually
      ((TauCeti.Real.isOpen_setOf_jacobiSn_ne_zero (√2 / 2)).mem_nhds hsn')] with u hu using
      auxJacobiDsSol_satisfiesODE hε hu
  have hfun : mkdvBurgersSol₁ α lam r s ε c₂ =
      fun x' t' ↦ U (waveCoord α α (2 * r ^ 2 / (9 * s)) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold mkdvBurgersSol₁
    rw [auxJacobiDsSol_def, mkdvPhase_eq_waveCoord, show -3 * 2 * s / lam = -(6 * s / lam) by ring]
    ring
  rw [hfun]
  exact mkdvBurgers_of_ode hα hx ht hU3 (mkdvBurgers_profile_of_aux hlam hs hpos hF3 hev_ode)

/-- `mkdvBurgersSol₂` solves the space--time fractional mKdV--Burgers equation (`eq3:14`). -/
theorem mkdvBurgersSol₂_solves {α lam r s ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hs : s ≠ 0) (hsl : s * lam < 0) (hε : ε ^ 2 = 1)
    (hcn : TauCeti.Real.jacobiCn (√2 / 2)
      (√2 * Real.exp (-(r / (3 * s)) * mkdvPhase α r s x t) + c₂) ≠ 0) :
    MKdVBurgersEquation α lam r s (mkdvBurgersSol₂ α lam r s ε c₂) x t := by
  have hlam : lam ≠ 0 := by intro h; rw [h, mul_zero] at hsl; exact lt_irrefl 0 hsl
  have hpos : 0 ≤ -3 * 2 * s / lam := by
    have : 0 < -((6 * s) / lam) := neg_pos.mpr (div_neg_of_mul_neg_real (by linarith))
    linarith [show -3 * 2 * s / lam = -((6 * s) / lam) by ring]
  have hcn' : TauCeti.Real.jacobiCn (√2 / 2)
      (√2 * Real.exp (-(r / (3 * s)) * waveCoord α α (2 * r ^ 2 / (9 * s)) x t) + c₂) ≠ 0 := by
    rwa [← mkdvPhase_eq_waveCoord]
  let U : ℝ → ℝ := fun u ↦ √(-3 * 2 * s / lam) * auxJacobiNcSol ε (r / (3 * s)) c₂ u
  have hF3 : ContDiffAt ℝ 3 (auxJacobiNcSol ε (r / (3 * s)) c₂)
      (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    (contDiffAt_auxJacobiNcSol hcn').of_le (by simp)
  have hU3 : ContDiffAt ℝ 3 U (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    contDiffAt_const.mul hF3
  have hz_cont : ContinuousAt (fun u ↦ √2 * Real.exp (-(r / (3 * s)) * u) + c₂)
      (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      continuous_const).continuousAt
  have hev_ode : ∀ᶠ u in 𝓝 (waveCoord α α (2 * r ^ 2 / (9 * s)) x t),
      SatisfiesAuxCubicJacobiODE (auxJacobiNcSol ε (r / (3 * s)) c₂) (r / (3 * s)) 2 u := by
    filter_upwards [hz_cont.eventually
      ((TauCeti.Real.isOpen_setOf_jacobiCn_ne_zero (√2 / 2)).mem_nhds hcn')] with u hu using
      auxJacobiNcSol_satisfiesODE hε hu
  have hfun : mkdvBurgersSol₂ α lam r s ε c₂ =
      fun x' t' ↦ U (waveCoord α α (2 * r ^ 2 / (9 * s)) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold mkdvBurgersSol₂
    rw [auxJacobiNcSol_def, mkdvPhase_eq_waveCoord, show -3 * 2 * s / lam = -(6 * s / lam) by ring]
    ring
  rw [hfun]
  exact mkdvBurgers_of_ode hα hx ht hU3 (mkdvBurgers_profile_of_aux hlam hs hpos hF3 hev_ode)

/-- `mkdvBurgersSol₃` solves the space--time fractional mKdV--Burgers equation (`eq3:14`). -/
theorem mkdvBurgersSol₃_solves {α lam r s ε x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hs : s ≠ 0) (hsl : s * lam < 0) (hε : ε ^ 2 = 1) :
    MKdVBurgersEquation α lam r s (mkdvBurgersSol₃ α lam r s ε) x t := by
  have hlam : lam ≠ 0 := by intro h; rw [h, mul_zero] at hsl; exact lt_irrefl 0 hsl
  have hpos : 0 ≤ -3 * 2 * s / lam := by
    have : 0 < -((6 * s) / lam) := neg_pos.mpr (div_neg_of_mul_neg_real (by linarith))
    linarith [show -3 * 2 * s / lam = -((6 * s) / lam) by ring]
  let U : ℝ → ℝ := fun u ↦ √(-3 * 2 * s / lam) * auxTanhLinearSol (-ε) (r / (3 * s)) u
  have hF3 : ContDiffAt ℝ 3 (auxTanhLinearSol (-ε) (r / (3 * s)))
      (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    ((contDiff_auxTanhLinearSol _ _).contDiffAt).of_le (by simp)
  have hU3 : ContDiffAt ℝ 3 U (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    contDiffAt_const.mul hF3
  have hneg_eps : (-ε) ^ 2 = 1 := by ring_nf; exact hε
  have hev_ode : ∀ᶠ u in 𝓝 (waveCoord α α (2 * r ^ 2 / (9 * s)) x t),
      SatisfiesAuxCubicJacobiODE (auxTanhLinearSol (-ε) (r / (3 * s))) (r / (3 * s)) 2 u :=
    Eventually.of_forall fun u ↦ auxTanhLinearSol_satisfiesODE hneg_eps u
  have hfun : mkdvBurgersSol₃ α lam r s ε =
      fun x' t' ↦ U (waveCoord α α (2 * r ^ 2 / (9 * s)) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold mkdvBurgersSol₃
    rw [auxTanhLinearSol_def, mkdvPhase_eq_waveCoord,
      show -3 * 2 * s / lam = -(6 * s / lam) by ring,
      show r / (3 * s) * waveCoord α α (2 * r ^ 2 / (9 * s)) x' t' / 2 =
        r / (6 * s) * waveCoord α α (2 * r ^ 2 / (9 * s)) x' t' by ring]
    ring
  rw [hfun]
  exact mkdvBurgers_of_ode hα hx ht hU3 (mkdvBurgers_profile_of_aux hlam hs hpos hF3 hev_ode)

/-- `mkdvBurgersSol₄` solves the space--time fractional mKdV--Burgers equation (`eq3:14`) away
from zeros of `sinh((r / (6 s)) ξ)`. -/
theorem mkdvBurgersSol₄_solves {α lam r s ε x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hs : s ≠ 0) (hsl : s * lam < 0) (hε : ε ^ 2 = 1)
    (hsinh : Real.sinh ((r / (6 * s)) * mkdvPhase α r s x t) ≠ 0) :
    MKdVBurgersEquation α lam r s (mkdvBurgersSol₄ α lam r s ε) x t := by
  have hlam : lam ≠ 0 := by intro h; rw [h, mul_zero] at hsl; exact lt_irrefl 0 hsl
  have hpos : 0 ≤ -3 * 2 * s / lam := by
    have : 0 < -((6 * s) / lam) := neg_pos.mpr (div_neg_of_mul_neg_real (by linarith))
    linarith [show -3 * 2 * s / lam = -((6 * s) / lam) by ring]
  have hsinh' : Real.sinh (r / (3 * s) * waveCoord α α (2 * r ^ 2 / (9 * s)) x t / 2) ≠ 0 := by
    convert hsinh using 2
    rw [mkdvPhase_eq_waveCoord]
    ring
  let U : ℝ → ℝ := fun u ↦ √(-3 * 2 * s / lam) * auxCothLinearSol (-ε) (r / (3 * s)) u
  have hF3 : ContDiffAt ℝ 3 (auxCothLinearSol (-ε) (r / (3 * s)))
      (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    (contDiffAt_auxCothLinearSol hsinh').of_le (by simp)
  have hU3 : ContDiffAt ℝ 3 U (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    contDiffAt_const.mul hF3
  have hneg_eps : (-ε) ^ 2 = 1 := by ring_nf; exact hε
  have hcont_s : Continuous (fun u : ℝ ↦ Real.sinh (r / (3 * s) * u / 2)) :=
    Real.continuous_sinh.comp ((continuous_const.mul continuous_id).div_const 2)
  have hev_ode : ∀ᶠ u in 𝓝 (waveCoord α α (2 * r ^ 2 / (9 * s)) x t),
      SatisfiesAuxCubicJacobiODE (auxCothLinearSol (-ε) (r / (3 * s))) (r / (3 * s)) 2 u := by
    filter_upwards [hcont_s.continuousAt.eventually_ne hsinh'] with u hu using
      auxCothLinearSol_satisfiesODE hneg_eps hu
  have hfun : mkdvBurgersSol₄ α lam r s ε =
      fun x' t' ↦ U (waveCoord α α (2 * r ^ 2 / (9 * s)) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold mkdvBurgersSol₄
    rw [auxCothLinearSol_def, mkdvPhase_eq_waveCoord,
      show -3 * 2 * s / lam = -(6 * s / lam) by ring,
      show r / (3 * s) * waveCoord α α (2 * r ^ 2 / (9 * s)) x' t' / 2 =
        r / (6 * s) * waveCoord α α (2 * r ^ 2 / (9 * s)) x' t' by ring]
    ring
  rw [hfun]
  exact mkdvBurgers_of_ode hα hx ht hU3 (mkdvBurgers_profile_of_aux hlam hs hpos hF3 hev_ode)

/-- `mkdvBurgersSol₅` solves the space--time fractional mKdV--Burgers equation (`eq3:14`) for
`c = -2`, `s λ > 0`. -/
theorem mkdvBurgersSol₅_solves {α lam r s ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hs : s ≠ 0) (hsl : 0 < s * lam) (hε : ε ^ 2 = 1) :
    MKdVBurgersEquation α lam r s (mkdvBurgersSol₅ α lam r s ε c₂) x t := by
  have hlam : lam ≠ 0 := by intro h; rw [h, mul_zero] at hsl; exact lt_irrefl 0 hsl
  have hpos : 0 ≤ -3 * (-2) * s / lam := by
    have : 0 < (6 * s) / lam := div_pos_of_mul_pos_real (by linarith)
    linarith [show -3 * (-2) * s / lam = (6 * s) / lam by ring]
  let U : ℝ → ℝ := fun u ↦ √(-3 * (-2) * s / lam) * auxJacobiCnSol ε (r / (3 * s)) c₂ u
  have hF3 : ContDiffAt ℝ 3 (auxJacobiCnSol ε (r / (3 * s)) c₂)
      (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    ((contDiff_auxJacobiCnSol _ _ _).contDiffAt).of_le (by simp)
  have hU3 : ContDiffAt ℝ 3 U (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    contDiffAt_const.mul hF3
  have hev_ode : ∀ᶠ u in 𝓝 (waveCoord α α (2 * r ^ 2 / (9 * s)) x t),
      SatisfiesAuxCubicJacobiODE (auxJacobiCnSol ε (r / (3 * s)) c₂) (r / (3 * s)) (-2) u :=
    Eventually.of_forall fun u ↦ auxJacobiCnSol_satisfiesODE hε u
  have hfun : mkdvBurgersSol₅ α lam r s ε c₂ =
      fun x' t' ↦ U (waveCoord α α (2 * r ^ 2 / (9 * s)) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold mkdvBurgersSol₅
    rw [auxJacobiCnSol_def, mkdvPhase_eq_waveCoord,
      show -3 * (-2) * s / lam = (6 * s) / lam by ring]
    ring
  rw [hfun]
  exact mkdvBurgers_of_ode hα hx ht hU3 (mkdvBurgers_profile_of_aux hlam hs hpos hF3 hev_ode)

/-- `mkdvBurgersSol₆` solves the space--time fractional mKdV--Burgers equation (`eq3:14`) for
`c = -2` under the repaired condition `s λ > 0`. -/
theorem mkdvBurgersSol₆_solves {α lam r s ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hs : s ≠ 0) (hsl : 0 < s * lam) (hε : ε ^ 2 = 1) :
    MKdVBurgersEquation α lam r s (mkdvBurgersSol₆ α lam r s ε c₂) x t := by
  have hlam : lam ≠ 0 := by intro h; rw [h, mul_zero] at hsl; exact lt_irrefl 0 hsl
  have hpos : 0 ≤ -3 * (-2) * s / lam := by
    have : 0 < (6 * s) / lam := div_pos_of_mul_pos_real (by linarith)
    linarith [show -3 * (-2) * s / lam = (6 * s) / lam by ring]
  have hsqrt : √(-3 * (-2) * s / lam) * (√2 / 2) = √(3 * s / lam) := by
    have hq : 0 ≤ (3 * s) / lam := (div_pos_of_mul_pos_real (by linarith)).le
    rw [show -3 * (-2) * s / lam = 2 * ((3 * s) / lam) by ring, Real.sqrt_mul zero_le_two]
    calc
      √2 * √((3 * s) / lam) * (√2 / 2) = ((√2) ^ 2 / 2) * √((3 * s) / lam) := by ring
      _ = (2 / 2) * √((3 * s) / lam) := by rw [Real.sq_sqrt zero_le_two]
      _ = √(3 * s / lam) := by ring
  let U : ℝ → ℝ := fun u ↦ √(-3 * (-2) * s / lam) * auxJacobiSdSol ε (r / (3 * s)) c₂ u
  have hF3 : ContDiffAt ℝ 3 (auxJacobiSdSol ε (r / (3 * s)) c₂)
      (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    ((contDiff_auxJacobiSdSol _ _ _).contDiffAt).of_le (by simp)
  have hU3 : ContDiffAt ℝ 3 U (waveCoord α α (2 * r ^ 2 / (9 * s)) x t) :=
    contDiffAt_const.mul hF3
  have hev_ode : ∀ᶠ u in 𝓝 (waveCoord α α (2 * r ^ 2 / (9 * s)) x t),
      SatisfiesAuxCubicJacobiODE (auxJacobiSdSol ε (r / (3 * s)) c₂) (r / (3 * s)) (-2) u :=
    Eventually.of_forall fun u ↦ auxJacobiSdSol_satisfiesODE hε u
  have hfun : mkdvBurgersSol₆ α lam r s ε c₂ =
      fun x' t' ↦ U (waveCoord α α (2 * r ^ 2 / (9 * s)) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold mkdvBurgersSol₆
    rw [auxJacobiSdSol_def, mkdvPhase_eq_waveCoord, ← hsqrt]
    ring
  rw [hfun]
  exact mkdvBurgers_of_ode hα hx ht hU3 (mkdvBurgers_profile_of_aux hlam hs hpos hF3 hev_ode)

/-! ### Example 6: Space--time fractional telegraph equation (, `eq3:17`--`eq3:20`) -/

/-- Space--time fractional telegraph equation
`D_t^{2α} u - D_x^{2α} u + D_t^α u + μ u + ν u³ = 0` (`eq3:17`). -/
def TelegraphEquation (α mu nu : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  FractionalCalculus.iteratedConformableDerivT 2 α u x t -
    FractionalCalculus.iteratedConformableDerivX 2 α u x t +
    FractionalCalculus.conformableDerivT α u x t + mu * u x t + nu * u x t ^ 3 = 0

/-- Definitional unfolding of `TelegraphEquation`. -/
lemma telegraphEquation_def (α mu nu : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    TelegraphEquation α mu nu u x t ↔
      FractionalCalculus.iteratedConformableDerivT 2 α u x t -
        FractionalCalculus.iteratedConformableDerivX 2 α u x t +
        FractionalCalculus.conformableDerivT α u x t + mu * u x t + nu * u x t ^ 3 = 0 := by
  unfold TelegraphEquation
  rfl

/-- Traveling-wave ODE `(ω² - 1) U'' + ω U' + μ U + ν U³ = 0` (`eq3:18`). -/
def TelegraphODE (mu nu ω : ℝ) (U : ℝ → ℝ) (ξ : ℝ) : Prop :=
  (ω ^ 2 - 1) * iteratedDeriv 2 U ξ + ω * deriv U ξ + mu * U ξ + nu * U ξ ^ 3 = 0

/-- Traveling-wave reduction from (`eq3:18`) to (`eq3:17`) for `α ≠ 0`, `x > 0`, `t > 0`. -/
theorem telegraph_of_ode {U : ℝ → ℝ} {α mu nu ω x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hU : ContDiffAt ℝ 2 U (waveCoord α α ω x t))
    (hode : TelegraphODE mu nu ω U (waveCoord α α ω x t)) :
    TelegraphEquation α mu nu (fun x' t' ↦ U (waveCoord α α ω x' t')) x t := by
  have hU' : ContDiffAt ℝ 2 U (FractionalCalculus.conformableSpaceTimeWaveCoord α α ω x t) := by
    rwa [← waveCoord_eq_conformableSpaceTimeWaveCoord]
  have hd1 : DifferentiableAt ℝ U (FractionalCalculus.conformableSpaceTimeWaveCoord α α ω x t) :=
    hU'.differentiableAt (by norm_num)
  have hdt2 := FractionalCalculus.iteratedConformableDerivT_wave_real (n := 2) hα ht hU'
  have hdx2 := FractionalCalculus.iteratedConformableDerivX_wave (n := 2) hα hx hU'
  have hdt1 := FractionalCalculus.conformableDerivT_wave_real hα ht hd1
  have hfn : (fun x' t' ↦ U (waveCoord α α ω x' t')) =
      fun x' t' ↦ U (FractionalCalculus.conformableSpaceTimeWaveCoord α α ω x' t') := by
    ext x' t'; rw [waveCoord_eq_conformableSpaceTimeWaveCoord]
  unfold TelegraphEquation
  rw [hfn, hdt2, hdx2, hdt1, ← waveCoord_eq_conformableSpaceTimeWaveCoord, ← hfn]
  unfold TelegraphODE at hode
  linear_combination hode

/-- Wave speed `ω = 3 √(μ / (9 μ - 2))` in (`eq3:19`). -/
def telegraphOmega (mu : ℝ) : ℝ := 3 * √(mu / (9 * mu - 2))

/-- Auxiliary parameter `a = ((9 μ - 2) / 2) √(μ / (9 μ - 2))` in (`eq3:19`). -/
def telegraphA (mu : ℝ) : ℝ := ((9 * mu - 2) / 2) * √(mu / (9 * mu - 2))

/-- Amplitude parameter `a₁ = √(-2 c / (ν (9 μ - 2)))` in (`eq3:19`) and (`eq3:20`). -/
def telegraphA1 (c mu nu : ℝ) : ℝ := √(-2 * c / (nu * (9 * mu - 2)))

private lemma telegraph_ratio_pos {mu : ℝ} (hmu : mu < 0 ∨ 2 / 9 < mu) :
    0 < mu / (9 * mu - 2) ∧ 9 * mu - 2 ≠ 0 ∧ mu ≠ 0 := by
  rcases hmu with hneg | hpos
  · have hden : 9 * mu - 2 < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hneg hden, hden.ne, hneg.ne⟩
  · have hden : 0 < 9 * mu - 2 := by linarith
    have hnum : 0 < mu := by linarith
    exact ⟨div_pos hnum hden, hden.ne', hnum.ne'⟩

private lemma telegraph_algebraic_relations {c mu nu sgn : ℝ}
    (hmu : mu < 0 ∨ 2 / 9 < mu) (hnu : nu ≠ 0) (hsgn : sgn ^ 2 = 1)
    (hc : 0 ≤ -2 * c / (nu * (9 * mu - 2))) :
    let a := telegraphA mu;
    let a₁ := sgn * telegraphA1 c mu nu;
    let ω := telegraphOmega mu;
    -3 * a * (ω ^ 2 - 1) * a₁ + ω * a₁ = 0 ∧
    -2 * a ^ 2 * (ω ^ 2 - 1) * a₁ + mu * a₁ = 0 ∧
    nu * a₁ ^ 3 + c * (ω ^ 2 - 1) * a₁ = 0 := by
  obtain ⟨hrat, hden, _⟩ := telegraph_ratio_pos hmu
  dsimp only [telegraphA, telegraphA1, telegraphOmega]
  have hsq : √(mu / (9 * mu - 2)) ^ 2 = mu / (9 * mu - 2) := Real.sq_sqrt hrat.le
  have hw2 : (3 * √(mu / (9 * mu - 2))) ^ 2 - 1 = 2 / (9 * mu - 2) := by
    calc
      (3 * √(mu / (9 * mu - 2))) ^ 2 - 1 = 9 * √(mu / (9 * mu - 2)) ^ 2 - 1 := by ring
      _ = 9 * (mu / (9 * mu - 2)) - 1 := by rw [hsq]
      _ = 2 / (9 * mu - 2) := by field_simp [hden]; ring
  have ha2 : (((9 * mu - 2) / 2) * √(mu / (9 * mu - 2))) ^ 2 = (9 * mu - 2) * mu / 4 := by
    calc
      (((9 * mu - 2) / 2) * √(mu / (9 * mu - 2))) ^ 2
        = ((9 * mu - 2) ^ 2 / 4) * √(mu / (9 * mu - 2)) ^ 2 := by ring
      _ = ((9 * mu - 2) ^ 2 / 4) * (mu / (9 * mu - 2)) := by rw [hsq]
      _ = (9 * mu - 2) * mu / 4 := by field_simp [hden]
  refine ⟨?_, ?_, ?_⟩
  · rw [hw2]
    field_simp [hden]
    ring
  · rw [hw2, ha2]
    field_simp [hden]
    ring
  · rw [hw2]
    calc
      nu * (sgn * √(-2 * c / (nu * (9 * mu - 2)))) ^ 3 +
          c * (2 / (9 * mu - 2)) * (sgn * √(-2 * c / (nu * (9 * mu - 2))))
        = (nu * sgn ^ 2 * √(-2 * c / (nu * (9 * mu - 2))) ^ 2 + c * (2 / (9 * mu - 2))) *
            (sgn * √(-2 * c / (nu * (9 * mu - 2)))) := by ring
      _ = (nu * 1 * (-2 * c / (nu * (9 * mu - 2))) + c * (2 / (9 * mu - 2))) *
            (sgn * √(-2 * c / (nu * (9 * mu - 2)))) := by rw [hsgn, Real.sq_sqrt hc]
      _ = 0 := by field_simp [hnu, hden]; ring

private theorem telegraph_profile_of_aux_plus_signed {F : ℝ → ℝ} {c mu nu sgn ξ : ℝ}
    (hmu : mu < 0 ∨ 2 / 9 < mu) (hnu : nu ≠ 0) (hsgn : sgn ^ 2 = 1)
    (hc : 0 ≤ -2 * c / (nu * (9 * mu - 2)))
    (hode : SatisfiesAuxCubicJacobiODE F (telegraphA mu) c ξ) :
    TelegraphODE mu nu (telegraphOmega mu) (fun s ↦ (sgn * telegraphA1 c mu nu) * F s) ξ := by
  obtain ⟨e1, e2, e3⟩ := telegraph_algebraic_relations hmu hnu hsgn hc
  have hred := linear_ansatz_second_order_cubic_reduction
    (a := telegraphA mu) (c := c) (a₁ := sgn * telegraphA1 c mu nu)
    (A₂ := telegraphOmega mu ^ 2 - 1) (A₁ := telegraphOmega mu) (B₁ := mu) (B₃ := nu) hode
  unfold TelegraphODE
  rw [hred]
  have e1' : -3 * telegraphA mu * (telegraphOmega mu ^ 2 - 1) * (sgn * telegraphA1 c mu nu) +
      telegraphOmega mu * (sgn * telegraphA1 c mu nu) = 0 := e1
  rw [e1', e2, e3]
  ring

private theorem telegraph_profile_of_aux_minus_signed {F : ℝ → ℝ} {c mu nu sgn ξ : ℝ}
    (hmu : mu < 0 ∨ 2 / 9 < mu) (hnu : nu ≠ 0) (hsgn : sgn ^ 2 = 1)
    (hc : 0 ≤ -2 * c / (nu * (9 * mu - 2)))
    (hode : SatisfiesAuxCubicJacobiODE F (-telegraphA mu) c ξ) :
    TelegraphODE mu nu (-telegraphOmega mu) (fun s ↦ (sgn * telegraphA1 c mu nu) * F s) ξ := by
  obtain ⟨e1, e2, e3⟩ := telegraph_algebraic_relations hmu hnu hsgn hc
  have hred := linear_ansatz_second_order_cubic_reduction
    (a := -telegraphA mu) (c := c) (a₁ := sgn * telegraphA1 c mu nu)
    (A₂ := (-telegraphOmega mu) ^ 2 - 1) (A₁ := -telegraphOmega mu) (B₁ := mu) (B₃ := nu) hode
  unfold TelegraphODE
  rw [hred]
  have hsq : (-telegraphOmega mu) ^ 2 - 1 = telegraphOmega mu ^ 2 - 1 := by ring
  rw [hsq]
  have e1' : -3 * -telegraphA mu * (telegraphOmega mu ^ 2 - 1) * (sgn * telegraphA1 c mu nu) +
      -telegraphOmega mu * (sgn * telegraphA1 c mu nu) = 0 := by linarith
  have e2' : -2 * (-telegraphA mu) ^ 2 * (telegraphOmega mu ^ 2 - 1) *
      (sgn * telegraphA1 c mu nu) + mu * (sgn * telegraphA1 c mu nu) = 0 := by linarith
  rw [e1', e2', e3]
  ring

/-- Positive-speed parameter branch (`eq3:19`) yields a solution of (`eq3:18`). -/
theorem telegraph_profile_of_aux_plus {F : ℝ → ℝ} {c mu nu ξ : ℝ}
    (hmu : mu < 0 ∨ 2 / 9 < mu) (hnu : nu ≠ 0) (hc : 0 ≤ -2 * c / (nu * (9 * mu - 2)))
    (hode : SatisfiesAuxCubicJacobiODE F (telegraphA mu) c ξ) :
    TelegraphODE mu nu (telegraphOmega mu) (fun s ↦ telegraphA1 c mu nu * F s) ξ := by
  simpa only [one_mul] using
    telegraph_profile_of_aux_plus_signed hmu hnu (one_pow 2) hc hode

/-- Negative-speed parameter branch (`eq3:20`) yields a solution of (`eq3:18`). -/
theorem telegraph_profile_of_aux_minus {F : ℝ → ℝ} {c mu nu ξ : ℝ}
    (hmu : mu < 0 ∨ 2 / 9 < mu) (hnu : nu ≠ 0) (hc : 0 ≤ -2 * c / (nu * (9 * mu - 2)))
    (hode : SatisfiesAuxCubicJacobiODE F (-telegraphA mu) c ξ) :
    TelegraphODE mu nu (-telegraphOmega mu) (fun s ↦ telegraphA1 c mu nu * F s) ξ := by
  simpa only [one_mul] using
    telegraph_profile_of_aux_minus_signed hmu hnu (one_pow 2) hc hode

/-- Phase variable `η⁺` in Example 6 (p. 8). -/
def telegraphEtaPlus (α mu x t : ℝ) : ℝ :=
  ((9 * mu - 2) / 2) * √(mu / (9 * mu - 2)) *
    (x ^ α / α + (3 / α) * √(mu / (9 * mu - 2)) * t ^ α)

/-- Definitional unfolding of `telegraphEtaPlus`. -/
lemma telegraphEtaPlus_def (α mu x t : ℝ) :
    telegraphEtaPlus α mu x t =
      ((9 * mu - 2) / 2) * √(mu / (9 * mu - 2)) *
        (x ^ α / α + (3 / α) * √(mu / (9 * mu - 2)) * t ^ α) := by
  unfold telegraphEtaPlus
  rfl

/-- Phase variable `η⁻` in Example 6 (p. 9). -/
def telegraphEtaMinus (α mu x t : ℝ) : ℝ :=
  ((9 * mu - 2) / 2) * √(mu / (9 * mu - 2)) *
    (x ^ α / α - (3 / α) * √(mu / (9 * mu - 2)) * t ^ α)

/-- Definitional unfolding of `telegraphEtaMinus`. -/
lemma telegraphEtaMinus_def (α mu x t : ℝ) :
    telegraphEtaMinus α mu x t =
      ((9 * mu - 2) / 2) * √(mu / (9 * mu - 2)) *
        (x ^ α / α - (3 / α) * √(mu / (9 * mu - 2)) * t ^ α) := by
  unfold telegraphEtaMinus
  rfl

private lemma telegraphEtaPlus_eq (α mu x t : ℝ) :
    telegraphEtaPlus α mu x t = telegraphA mu * waveCoord α α (telegraphOmega mu) x t := by
  unfold telegraphEtaPlus telegraphA telegraphOmega
  rw [waveCoord_def]
  ring

private lemma telegraphEtaMinus_eq (α mu x t : ℝ) :
    telegraphEtaMinus α mu x t = telegraphA mu * waveCoord α α (-telegraphOmega mu) x t := by
  unfold telegraphEtaMinus telegraphA telegraphOmega
  rw [waveCoord_def]
  ring

private lemma neg_neg_telegraphA_mul_waveCoord (α mu x t : ℝ) :
    -(-telegraphA mu) * waveCoord α α (-telegraphOmega mu) x t =
      telegraphEtaMinus α mu x t := by
  rw [telegraphEtaMinus_eq]
  ring

private def telegraphSgn (mu : ℝ) : ℝ := if mu < 0 then -1 else 1

private lemma telegraphSgn_sq (mu : ℝ) : telegraphSgn mu ^ 2 = 1 := by
  unfold telegraphSgn
  split_ifs <;> norm_num

private lemma telegraphSgn_mul_telegraphA_nonneg {mu : ℝ} (hmu : mu < 0 ∨ 2 / 9 < mu) :
    0 ≤ telegraphSgn mu * telegraphA mu := by
  unfold telegraphSgn telegraphA
  rcases hmu with h1 | h1
  · simp only [h1, ↓reduceIte]
    have hneg : ((9 * mu - 2) / 2) * √(mu / (9 * mu - 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith
  · have hnot : ¬ mu < 0 := by linarith
    simp only [hnot, ↓reduceIte, one_mul]
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)

private lemma telegraph_amp_c2 {mu nu : ℝ}
    (hsign : (mu < 0 ∧ 0 < nu) ∨ (2 / 9 < mu ∧ nu < 0)) :
    0 ≤ -2 * 2 / (nu * (9 * mu - 2)) ∧
      (telegraphSgn mu * telegraphA1 2 mu nu) * telegraphA mu = √(-(mu / nu)) := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  obtain ⟨hrat, hden, _⟩ := telegraph_ratio_pos hmu
  have hpos1 : 0 < -2 * 2 / (nu * (9 * mu - 2)) := by
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : nu * (9 * mu - 2) < 0 := mul_neg_of_pos_of_neg h2 (by linarith)
      exact div_pos_of_neg_of_neg (by norm_num) this
    · have : nu * (9 * mu - 2) < 0 := mul_neg_of_neg_of_pos h2 (by linarith)
      exact div_pos_of_neg_of_neg (by norm_num) this
  have hprod_nonneg : 0 ≤ (telegraphSgn mu * telegraphA1 2 mu nu) * telegraphA mu := by
    have h1 : (telegraphSgn mu * telegraphA1 2 mu nu) * telegraphA mu =
        telegraphA1 2 mu nu * (telegraphSgn mu * telegraphA mu) := by ring
    rw [h1]
    exact mul_nonneg (Real.sqrt_nonneg _) (telegraphSgn_mul_telegraphA_nonneg hmu)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
  refine ⟨hpos1.le, ?_⟩
  rw [← Real.sqrt_sq hprod_nonneg]
  congr 1
  have hsq_eq : ((telegraphSgn mu * telegraphA1 2 mu nu) * telegraphA mu) ^ 2 =
      telegraphSgn mu ^ 2 * (telegraphA1 2 mu nu ^ 2 * telegraphA mu ^ 2) := by ring
  rw [hsq_eq, telegraphSgn_sq]
  unfold telegraphA1 telegraphA
  calc
    1 * (√(-2 * 2 / (nu * (9 * mu - 2))) ^ 2 *
        (((9 * mu - 2) / 2) * √(mu / (9 * mu - 2))) ^ 2)
      = √(-2 * 2 / (nu * (9 * mu - 2))) ^ 2 * ((9 * mu - 2) ^ 2 / 4) *
          √(mu / (9 * mu - 2)) ^ 2 := by ring
    _ = (-2 * 2 / (nu * (9 * mu - 2))) * ((9 * mu - 2) ^ 2 / 4) * (mu / (9 * mu - 2)) := by
        rw [Real.sq_sqrt hpos1.le, Real.sq_sqrt hrat.le]
    _ = -(mu / nu) := by field_simp [hnu, hden]; ring

private lemma telegraph_amp_cm2 {mu nu : ℝ}
    (hsign : (mu < 0 ∧ nu < 0) ∨ (2 / 9 < mu ∧ 0 < nu)) :
    0 ≤ -2 * (-2) / (nu * (9 * mu - 2)) ∧
      (telegraphSgn mu * telegraphA1 (-2) mu nu) * telegraphA mu = √(mu / nu) ∧
      (√2 / 2) * ((telegraphSgn mu * telegraphA1 (-2) mu nu) * telegraphA mu) =
        (1 / 2) * √(2 * mu / nu) := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  obtain ⟨hrat, hden, _⟩ := telegraph_ratio_pos hmu
  have hpos1 : 0 < -2 * (-2) / (nu * (9 * mu - 2)) := by
    rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : 0 < nu * (9 * mu - 2) := mul_pos_of_neg_of_neg h2 (by linarith)
      exact div_pos (by norm_num) this
    · have : 0 < nu * (9 * mu - 2) := mul_pos h2 (by linarith)
      exact div_pos (by norm_num) this
  have hprod_nonneg : 0 ≤ (telegraphSgn mu * telegraphA1 (-2) mu nu) * telegraphA mu := by
    have h1 : (telegraphSgn mu * telegraphA1 (-2) mu nu) * telegraphA mu =
        telegraphA1 (-2) mu nu * (telegraphSgn mu * telegraphA mu) := by ring
    rw [h1]
    exact mul_nonneg (Real.sqrt_nonneg _) (telegraphSgn_mul_telegraphA_nonneg hmu)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne) (fun h ↦ h.2.ne')
  have hamp : (telegraphSgn mu * telegraphA1 (-2) mu nu) * telegraphA mu = √(mu / nu) := by
    rw [← Real.sqrt_sq hprod_nonneg]
    congr 1
    have hsq_eq : ((telegraphSgn mu * telegraphA1 (-2) mu nu) * telegraphA mu) ^ 2 =
        telegraphSgn mu ^ 2 * (telegraphA1 (-2) mu nu ^ 2 * telegraphA mu ^ 2) := by ring
    rw [hsq_eq, telegraphSgn_sq]
    unfold telegraphA1 telegraphA
    calc
      1 * (√(-2 * (-2) / (nu * (9 * mu - 2))) ^ 2 *
          (((9 * mu - 2) / 2) * √(mu / (9 * mu - 2))) ^ 2)
        = √(-2 * (-2) / (nu * (9 * mu - 2))) ^ 2 * ((9 * mu - 2) ^ 2 / 4) *
            √(mu / (9 * mu - 2)) ^ 2 := by ring
      _ = (-2 * (-2) / (nu * (9 * mu - 2))) * ((9 * mu - 2) ^ 2 / 4) * (mu / (9 * mu - 2)) := by
          rw [Real.sq_sqrt hpos1.le, Real.sq_sqrt hrat.le]
      _ = mu / nu := by field_simp [hnu, hden]; ring
  refine ⟨hpos1.le, hamp, ?_⟩
  rw [hamp, show 2 * mu / nu = 2 * (mu / nu) by ring, Real.sqrt_mul zero_le_two]
  ring

/-- Solution `u₁(x, t)` (`c = 2`, `+` branch) for Example 6 (`eq3:17`). -/
def telegraphSol₁ (α mu nu ε c₂ x t : ℝ) : ℝ :=
  ε * √(-(mu / nu)) * Real.exp (-telegraphEtaPlus α mu x t) *
    TauCeti.Real.jacobiDs (√2 / 2) (Real.exp (-telegraphEtaPlus α mu x t) + c₂)

/-- Solution `u₂(x, t)` (`c = 2`, `+` branch) for Example 6 (`eq3:17`). -/
def telegraphSol₂ (α mu nu ε c₂ x t : ℝ) : ℝ :=
  ε * √(-(mu / nu)) * Real.exp (-telegraphEtaPlus α mu x t) *
    TauCeti.Real.jacobiNc (√2 / 2) (√2 * Real.exp (-telegraphEtaPlus α mu x t) + c₂)

/-- Solution `u₃(x, t)` (`c = 2`, `+` branch, repaired half-argument `η⁺ / 2`) for Example 6. -/
def telegraphSol₃ (α mu nu ε x t : ℝ) : ℝ :=
  (ε / 2) * √(-(mu / nu)) * (1 - Real.tanh (telegraphEtaPlus α mu x t / 2))

/-- Solution `u₄(x, t)` (`c = 2`, `+` branch, repaired half-argument `η⁺ / 2`) for Example 6. -/
def telegraphSol₄ (α mu nu ε x t : ℝ) : ℝ :=
  (ε / 2) * √(-(mu / nu)) * (1 - Real.coth (telegraphEtaPlus α mu x t / 2))

/-- Solution `u₅(x, t)` (`c = -2`, `+` branch) for Example 6 (`eq3:17`). -/
def telegraphSol₅ (α mu nu ε c₂ x t : ℝ) : ℝ :=
  ε * √(mu / nu) * Real.exp (-telegraphEtaPlus α mu x t) *
    TauCeti.Real.jacobiCn (√2 / 2) (√2 * Real.exp (-telegraphEtaPlus α mu x t) + c₂)

/-- Solution `u₆(x, t)` (`c = -2`, `+` branch) for Example 6 (`eq3:17`). -/
def telegraphSol₆ (α mu nu ε c₂ x t : ℝ) : ℝ :=
  (ε / 2) * √(2 * mu / nu) * Real.exp (-telegraphEtaPlus α mu x t) *
    TauCeti.Real.jacobiSd (√2 / 2) (√2 * Real.exp (-telegraphEtaPlus α mu x t) + c₂)

/-- Solution `u₇(x, t)` (`c = 2`, `-` branch) for Example 6 (`eq3:17`). -/
def telegraphSol₇ (α mu nu ε c₂ x t : ℝ) : ℝ :=
  ε * √(-(mu / nu)) * Real.exp (telegraphEtaMinus α mu x t) *
    TauCeti.Real.jacobiDs (√2 / 2) (Real.exp (telegraphEtaMinus α mu x t) + c₂)

/-- Solution `u₈(x, t)` (`c = 2`, `-` branch) for Example 6 (`eq3:17`). -/
def telegraphSol₈ (α mu nu ε c₂ x t : ℝ) : ℝ :=
  ε * √(-(mu / nu)) * Real.exp (telegraphEtaMinus α mu x t) *
    TauCeti.Real.jacobiNc (√2 / 2) (√2 * Real.exp (telegraphEtaMinus α mu x t) + c₂)

/-- Solution `u₉(x, t)` (`c = 2`, `-` branch, repaired half-argument `η⁻ / 2`) for Example 6. -/
def telegraphSol₉ (α mu nu ε x t : ℝ) : ℝ :=
  (ε / 2) * √(-(mu / nu)) * (1 + Real.tanh (telegraphEtaMinus α mu x t / 2))

/-- Solution `u₁₀(x, t)` (`c = 2`, `-` branch, repaired half-argument `η⁻ / 2`) for Example 6. -/
def telegraphSol₁₀ (α mu nu ε x t : ℝ) : ℝ :=
  (ε / 2) * √(-(mu / nu)) * (1 + Real.coth (telegraphEtaMinus α mu x t / 2))

/-- Solution `u₁₁(x, t)` (`c = -2`, `-` branch) for Example 6 (`eq3:17`). -/
def telegraphSol₁₁ (α mu nu ε c₂ x t : ℝ) : ℝ :=
  ε * √(mu / nu) * Real.exp (telegraphEtaMinus α mu x t) *
    TauCeti.Real.jacobiCn (√2 / 2) (√2 * Real.exp (telegraphEtaMinus α mu x t) + c₂)

/-- Solution `u₁₂(x, t)` (`c = -2`, `-` branch) for Example 6 (`eq3:17`). -/
def telegraphSol₁₂ (α mu nu ε c₂ x t : ℝ) : ℝ :=
  (ε / 2) * √(2 * mu / nu) * Real.exp (telegraphEtaMinus α mu x t) *
    TauCeti.Real.jacobiSd (√2 / 2) (√2 * Real.exp (telegraphEtaMinus α mu x t) + c₂)

/-- `telegraphSol₁` solves the space--time fractional telegraph equation (`eq3:17`). -/
theorem telegraphSol₁_solves {α mu nu ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ 0 < nu) ∨ (2 / 9 < mu ∧ nu < 0)) (hε : ε ^ 2 = 1)
    (hsn : TauCeti.Real.jacobiSn (√2 / 2) (Real.exp (-telegraphEtaPlus α mu x t) + c₂) ≠ 0) :
    TelegraphEquation α mu nu (telegraphSol₁ α mu nu ε c₂) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
  obtain ⟨hc, hamp⟩ := telegraph_amp_c2 hsign
  have hsn' : TauCeti.Real.jacobiSn (√2 / 2)
      (Real.exp (-telegraphA mu * waveCoord α α (telegraphOmega mu) x t) + c₂) ≠ 0 := by
    have heq : -telegraphA mu * waveCoord α α (telegraphOmega mu) x t =
        -telegraphEtaPlus α mu x t := by rw [telegraphEtaPlus_eq]; ring
    rwa [heq]
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 2 mu nu) * auxJacobiDsSol ε (telegraphA mu) c₂ u
  have hF2 : ContDiffAt ℝ 2 (auxJacobiDsSol ε (telegraphA mu) c₂)
      (waveCoord α α (telegraphOmega mu) x t) :=
    (contDiffAt_auxJacobiDsSol hsn').of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hfun : telegraphSol₁ α mu nu ε c₂ =
      fun x' t' ↦ U (waveCoord α α (telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₁
    rw [auxJacobiDsSol_def, telegraphEtaPlus_eq, ← hamp]
    ring_nf
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_plus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxJacobiDsSol_satisfiesODE hε hsn'))

/-- `telegraphSol₂` solves the space--time fractional telegraph equation (`eq3:17`). -/
theorem telegraphSol₂_solves {α mu nu ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ 0 < nu) ∨ (2 / 9 < mu ∧ nu < 0)) (hε : ε ^ 2 = 1)
    (hcn : TauCeti.Real.jacobiCn (√2 / 2)
      (√2 * Real.exp (-telegraphEtaPlus α mu x t) + c₂) ≠ 0) :
    TelegraphEquation α mu nu (telegraphSol₂ α mu nu ε c₂) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
  obtain ⟨hc, hamp⟩ := telegraph_amp_c2 hsign
  have hcn' : TauCeti.Real.jacobiCn (√2 / 2)
      (√2 * Real.exp (-telegraphA mu * waveCoord α α (telegraphOmega mu) x t) + c₂) ≠ 0 := by
    have heq : -telegraphA mu * waveCoord α α (telegraphOmega mu) x t =
        -telegraphEtaPlus α mu x t := by rw [telegraphEtaPlus_eq]; ring
    rwa [heq]
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 2 mu nu) * auxJacobiNcSol ε (telegraphA mu) c₂ u
  have hF2 : ContDiffAt ℝ 2 (auxJacobiNcSol ε (telegraphA mu) c₂)
      (waveCoord α α (telegraphOmega mu) x t) :=
    (contDiffAt_auxJacobiNcSol hcn').of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hfun : telegraphSol₂ α mu nu ε c₂ =
      fun x' t' ↦ U (waveCoord α α (telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₂
    rw [auxJacobiNcSol_def, telegraphEtaPlus_eq, ← hamp]
    ring_nf
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_plus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxJacobiNcSol_satisfiesODE hε hcn'))

/-- `telegraphSol₃` solves the space--time fractional telegraph equation (`eq3:17`). -/
theorem telegraphSol₃_solves {α mu nu ε x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ 0 < nu) ∨ (2 / 9 < mu ∧ nu < 0)) (hε : ε ^ 2 = 1) :
    TelegraphEquation α mu nu (telegraphSol₃ α mu nu ε) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
  obtain ⟨hc, hamp⟩ := telegraph_amp_c2 hsign
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 2 mu nu) * auxTanhLinearSol ε (telegraphA mu) u
  have hF2 : ContDiffAt ℝ 2 (auxTanhLinearSol ε (telegraphA mu))
      (waveCoord α α (telegraphOmega mu) x t) :=
    ((contDiff_auxTanhLinearSol _ _).contDiffAt).of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hfun : telegraphSol₃ α mu nu ε =
      fun x' t' ↦ U (waveCoord α α (telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₃
    rw [auxTanhLinearSol_def, telegraphEtaPlus_eq, ← hamp]
    ring
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_plus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxTanhLinearSol_satisfiesODE hε _))

/-- `telegraphSol₄` solves the space--time fractional telegraph equation (`eq3:17`) away from
zeros of `sinh(η⁺ / 2)`. -/
theorem telegraphSol₄_solves {α mu nu ε x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ 0 < nu) ∨ (2 / 9 < mu ∧ nu < 0)) (hε : ε ^ 2 = 1)
    (hsinh : Real.sinh (telegraphEtaPlus α mu x t / 2) ≠ 0) :
    TelegraphEquation α mu nu (telegraphSol₄ α mu nu ε) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
  obtain ⟨hc, hamp⟩ := telegraph_amp_c2 hsign
  have hsinh' : Real.sinh (telegraphA mu * waveCoord α α (telegraphOmega mu) x t / 2) ≠ 0 := by
    rwa [← telegraphEtaPlus_eq]
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 2 mu nu) * auxCothLinearSol ε (telegraphA mu) u
  have hF2 : ContDiffAt ℝ 2 (auxCothLinearSol ε (telegraphA mu))
      (waveCoord α α (telegraphOmega mu) x t) :=
    (contDiffAt_auxCothLinearSol hsinh').of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hfun : telegraphSol₄ α mu nu ε =
      fun x' t' ↦ U (waveCoord α α (telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₄
    rw [auxCothLinearSol_def, telegraphEtaPlus_eq, ← hamp]
    ring
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_plus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxCothLinearSol_satisfiesODE hε hsinh'))

/-- `telegraphSol₅` solves the space--time fractional telegraph equation (`eq3:17`). -/
theorem telegraphSol₅_solves {α mu nu ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ nu < 0) ∨ (2 / 9 < mu ∧ 0 < nu)) (hε : ε ^ 2 = 1) :
    TelegraphEquation α mu nu (telegraphSol₅ α mu nu ε c₂) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne) (fun h ↦ h.2.ne')
  obtain ⟨hc, hamp, _⟩ := telegraph_amp_cm2 hsign
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 (-2) mu nu) * auxJacobiCnSol ε (telegraphA mu) c₂ u
  have hF2 : ContDiffAt ℝ 2 (auxJacobiCnSol ε (telegraphA mu) c₂)
      (waveCoord α α (telegraphOmega mu) x t) :=
    ((contDiff_auxJacobiCnSol _ _ _).contDiffAt).of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hfun : telegraphSol₅ α mu nu ε c₂ =
      fun x' t' ↦ U (waveCoord α α (telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₅
    rw [auxJacobiCnSol_def, telegraphEtaPlus_eq, ← hamp]
    ring_nf
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_plus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxJacobiCnSol_satisfiesODE hε _))

/-- `telegraphSol₆` solves the space--time fractional telegraph equation (`eq3:17`). -/
theorem telegraphSol₆_solves {α mu nu ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ nu < 0) ∨ (2 / 9 < mu ∧ 0 < nu)) (hε : ε ^ 2 = 1) :
    TelegraphEquation α mu nu (telegraphSol₆ α mu nu ε c₂) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne) (fun h ↦ h.2.ne')
  obtain ⟨hc, _, hamp6⟩ := telegraph_amp_cm2 hsign
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 (-2) mu nu) * auxJacobiSdSol ε (telegraphA mu) c₂ u
  have hF2 : ContDiffAt ℝ 2 (auxJacobiSdSol ε (telegraphA mu) c₂)
      (waveCoord α α (telegraphOmega mu) x t) :=
    ((contDiff_auxJacobiSdSol _ _ _).contDiffAt).of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hfun : telegraphSol₆ α mu nu ε c₂ =
      fun x' t' ↦ U (waveCoord α α (telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₆
    rw [auxJacobiSdSol_def, telegraphEtaPlus_eq]
    have hmul : (ε / 2) * √(2 * mu / nu) =
        ε * ((1 / 2) * √(2 * mu / nu)) := by ring
    rw [hmul, ← hamp6]
    ring_nf
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_plus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxJacobiSdSol_satisfiesODE hε _))

/-- `telegraphSol₇` solves the space--time fractional telegraph equation (`eq3:17`). -/
theorem telegraphSol₇_solves {α mu nu ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ 0 < nu) ∨ (2 / 9 < mu ∧ nu < 0)) (hε : ε ^ 2 = 1)
    (hsn : TauCeti.Real.jacobiSn (√2 / 2) (Real.exp (telegraphEtaMinus α mu x t) + c₂) ≠ 0) :
    TelegraphEquation α mu nu (telegraphSol₇ α mu nu ε c₂) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
  obtain ⟨hc, hamp⟩ := telegraph_amp_c2 hsign
  have hsn' : TauCeti.Real.jacobiSn (√2 / 2)
      (Real.exp (-(-telegraphA mu) * waveCoord α α (-telegraphOmega mu) x t) + c₂) ≠ 0 := by
    rwa [neg_neg_telegraphA_mul_waveCoord]
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 2 mu nu) * auxJacobiDsSol (-ε) (-telegraphA mu) c₂ u
  have hF2 : ContDiffAt ℝ 2 (auxJacobiDsSol (-ε) (-telegraphA mu) c₂)
      (waveCoord α α (-telegraphOmega mu) x t) :=
    (contDiffAt_auxJacobiDsSol hsn').of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (-telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hneg_eps : (-ε) ^ 2 = 1 := by ring_nf; exact hε
  have hfun : telegraphSol₇ α mu nu ε c₂ =
      fun x' t' ↦ U (waveCoord α α (-telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₇
    rw [auxJacobiDsSol_def, neg_neg_telegraphA_mul_waveCoord, ← hamp]
    ring_nf
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_minus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxJacobiDsSol_satisfiesODE hneg_eps hsn'))

/-- `telegraphSol₈` solves the space--time fractional telegraph equation (`eq3:17`). -/
theorem telegraphSol₈_solves {α mu nu ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ 0 < nu) ∨ (2 / 9 < mu ∧ nu < 0)) (hε : ε ^ 2 = 1)
    (hcn : TauCeti.Real.jacobiCn (√2 / 2)
      (√2 * Real.exp (telegraphEtaMinus α mu x t) + c₂) ≠ 0) :
    TelegraphEquation α mu nu (telegraphSol₈ α mu nu ε c₂) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
  obtain ⟨hc, hamp⟩ := telegraph_amp_c2 hsign
  have hcn' : TauCeti.Real.jacobiCn (√2 / 2)
      (√2 * Real.exp (-(-telegraphA mu) * waveCoord α α (-telegraphOmega mu) x t) + c₂) ≠ 0 := by
    rwa [neg_neg_telegraphA_mul_waveCoord]
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 2 mu nu) * auxJacobiNcSol (-ε) (-telegraphA mu) c₂ u
  have hF2 : ContDiffAt ℝ 2 (auxJacobiNcSol (-ε) (-telegraphA mu) c₂)
      (waveCoord α α (-telegraphOmega mu) x t) :=
    (contDiffAt_auxJacobiNcSol hcn').of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (-telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hneg_eps : (-ε) ^ 2 = 1 := by ring_nf; exact hε
  have hfun : telegraphSol₈ α mu nu ε c₂ =
      fun x' t' ↦ U (waveCoord α α (-telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₈
    rw [auxJacobiNcSol_def, neg_neg_telegraphA_mul_waveCoord, ← hamp]
    ring_nf
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_minus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxJacobiNcSol_satisfiesODE hneg_eps hcn'))

/-- `telegraphSol₉` solves the space--time fractional telegraph equation (`eq3:17`). -/
theorem telegraphSol₉_solves {α mu nu ε x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ 0 < nu) ∨ (2 / 9 < mu ∧ nu < 0)) (hε : ε ^ 2 = 1) :
    TelegraphEquation α mu nu (telegraphSol₉ α mu nu ε) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
  obtain ⟨hc, hamp⟩ := telegraph_amp_c2 hsign
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 2 mu nu) * auxTanhLinearSol (-ε) (-telegraphA mu) u
  have hF2 : ContDiffAt ℝ 2 (auxTanhLinearSol (-ε) (-telegraphA mu))
      (waveCoord α α (-telegraphOmega mu) x t) :=
    ((contDiff_auxTanhLinearSol _ _).contDiffAt).of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (-telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hneg_eps : (-ε) ^ 2 = 1 := by ring_nf; exact hε
  have hfun : telegraphSol₉ α mu nu ε =
      fun x' t' ↦ U (waveCoord α α (-telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₉
    rw [auxTanhLinearSol_def]
    have harg : -telegraphA mu * waveCoord α α (-telegraphOmega mu) x' t' / 2 =
        -(telegraphEtaMinus α mu x' t' / 2) := by rw [telegraphEtaMinus_eq]; ring
    rw [harg, Real.tanh_neg, ← hamp]
    ring
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_minus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxTanhLinearSol_satisfiesODE hneg_eps _))

/-- `telegraphSol₁₀` solves the space--time fractional telegraph equation (`eq3:17`) away from
zeros of `sinh(η⁻ / 2)`. -/
theorem telegraphSol₁₀_solves {α mu nu ε x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ 0 < nu) ∨ (2 / 9 < mu ∧ nu < 0)) (hε : ε ^ 2 = 1)
    (hsinh : Real.sinh (telegraphEtaMinus α mu x t / 2) ≠ 0) :
    TelegraphEquation α mu nu (telegraphSol₁₀ α mu nu ε) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne') (fun h ↦ h.2.ne)
  obtain ⟨hc, hamp⟩ := telegraph_amp_c2 hsign
  have hsinh' : Real.sinh (-telegraphA mu * waveCoord α α (-telegraphOmega mu) x t / 2) ≠ 0 := by
    have heq : -telegraphA mu * waveCoord α α (-telegraphOmega mu) x t / 2 =
        -(telegraphEtaMinus α mu x t / 2) := by rw [telegraphEtaMinus_eq]; ring
    rw [heq, Real.sinh_neg]
    exact neg_ne_zero.mpr hsinh
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 2 mu nu) * auxCothLinearSol (-ε) (-telegraphA mu) u
  have hF2 : ContDiffAt ℝ 2 (auxCothLinearSol (-ε) (-telegraphA mu))
      (waveCoord α α (-telegraphOmega mu) x t) :=
    (contDiffAt_auxCothLinearSol hsinh').of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (-telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hneg_eps : (-ε) ^ 2 = 1 := by ring_nf; exact hε
  have hfun : telegraphSol₁₀ α mu nu ε =
      fun x' t' ↦ U (waveCoord α α (-telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₁₀
    rw [auxCothLinearSol_def]
    have harg : -telegraphA mu * waveCoord α α (-telegraphOmega mu) x' t' / 2 =
        -(telegraphEtaMinus α mu x' t' / 2) := by rw [telegraphEtaMinus_eq]; ring
    rw [harg, Real.coth_neg, ← hamp]
    ring
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_minus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxCothLinearSol_satisfiesODE hneg_eps hsinh'))

/-- `telegraphSol₁₁` solves the space--time fractional telegraph equation (`eq3:17`). -/
theorem telegraphSol₁₁_solves {α mu nu ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ nu < 0) ∨ (2 / 9 < mu ∧ 0 < nu)) (hε : ε ^ 2 = 1) :
    TelegraphEquation α mu nu (telegraphSol₁₁ α mu nu ε c₂) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne) (fun h ↦ h.2.ne')
  obtain ⟨hc, hamp, _⟩ := telegraph_amp_cm2 hsign
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 (-2) mu nu) * auxJacobiCnSol (-ε) (-telegraphA mu) c₂ u
  have hF2 : ContDiffAt ℝ 2 (auxJacobiCnSol (-ε) (-telegraphA mu) c₂)
      (waveCoord α α (-telegraphOmega mu) x t) :=
    ((contDiff_auxJacobiCnSol _ _ _).contDiffAt).of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (-telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hneg_eps : (-ε) ^ 2 = 1 := by ring_nf; exact hε
  have hfun : telegraphSol₁₁ α mu nu ε c₂ =
      fun x' t' ↦ U (waveCoord α α (-telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₁₁
    rw [auxJacobiCnSol_def, neg_neg_telegraphA_mul_waveCoord, ← hamp]
    ring_nf
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_minus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxJacobiCnSol_satisfiesODE hneg_eps _))

/-- `telegraphSol₁₂` solves the space--time fractional telegraph equation (`eq3:17`). -/
theorem telegraphSol₁₂_solves {α mu nu ε c₂ x t : ℝ}
    (hα : α ≠ 0) (hx : 0 < x) (ht : 0 < t)
    (hsign : (mu < 0 ∧ nu < 0) ∨ (2 / 9 < mu ∧ 0 < nu)) (hε : ε ^ 2 = 1) :
    TelegraphEquation α mu nu (telegraphSol₁₂ α mu nu ε c₂) x t := by
  have hmu : mu < 0 ∨ 2 / 9 < mu := hsign.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hnu : nu ≠ 0 := hsign.elim (fun h ↦ h.2.ne) (fun h ↦ h.2.ne')
  obtain ⟨hc, _, hamp6⟩ := telegraph_amp_cm2 hsign
  let U : ℝ → ℝ := fun u ↦
    (telegraphSgn mu * telegraphA1 (-2) mu nu) * auxJacobiSdSol (-ε) (-telegraphA mu) c₂ u
  have hF2 : ContDiffAt ℝ 2 (auxJacobiSdSol (-ε) (-telegraphA mu) c₂)
      (waveCoord α α (-telegraphOmega mu) x t) :=
    ((contDiff_auxJacobiSdSol _ _ _).contDiffAt).of_le (by simp)
  have hU2 : ContDiffAt ℝ 2 U (waveCoord α α (-telegraphOmega mu) x t) :=
    contDiffAt_const.mul hF2
  have hneg_eps : (-ε) ^ 2 = 1 := by ring_nf; exact hε
  have hfun : telegraphSol₁₂ α mu nu ε c₂ =
      fun x' t' ↦ U (waveCoord α α (-telegraphOmega mu) x' t') := by
    ext x' t'
    dsimp only [U]
    unfold telegraphSol₁₂
    rw [auxJacobiSdSol_def, neg_neg_telegraphA_mul_waveCoord]
    have hmul : (ε / 2) * √(2 * mu / nu) =
        ε * ((1 / 2) * √(2 * mu / nu)) := by ring
    rw [hmul, ← hamp6]
    ring_nf
  rw [hfun]
  exact telegraph_of_ode hα hx ht hU2
    (telegraph_profile_of_aux_minus_signed hmu hnu (telegraphSgn_sq mu) hc
      (auxJacobiSdSol_satisfiesODE hneg_eps _))

end Papers.arxiv_2011_05635
