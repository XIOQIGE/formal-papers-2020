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

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import PaperLib.Analysis.FractionalCalculus.ConformableWave
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.GlaisherQuotients
public import PaperLib.Analysis.SpecialFunctions.RealWeierstrass

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Auxiliary Nonlinear ODE Method for Conformable Fractional PDEs

Formalizes Sections 1 and 2 of Sirendaoreji (`arXiv:2011.05635`):
1. The conformable fractional derivative properties and traveling-wave coordinate reduction
   (`eq1:2`--`eq1:6`, `eq2:2`--`eq2:3`).
2. The first auxiliary second-order nonlinear ODE `F'' = b F² - 6 a² F + 5 a F'` (`eq2:5`) and its
   three explicit exponential--Weierstrass and solitary wave solutions (`eq2:6`).
3. The second auxiliary second-order nonlinear ODE `F'' = c F³ - 2 a² F - 3 a F'` (`eq2:8`) and
   its six explicit exponential--Jacobi and solitary wave solutions (`eq2:9`) at the lemniscatic
   modulus `k = √2 / 2`.
4. Higher-derivative expansions and algebraic coefficient reductions for the affine ansatz
   `u(ξ) = a₀ + a₁ F(ξ)` (`eq2:4`) and linear ansatz `u(ξ) = a₁ F(ξ)` (`eq2:7`).

## Main declarations

- `Papers.arxiv_2011_05635.waveCoord`, `Papers.arxiv_2011_05635.cfd_linear_combination`,
  `Papers.arxiv_2011_05635.cfd_rpow`, `Papers.arxiv_2011_05635.cfd_mul`,
  `Papers.arxiv_2011_05635.cfd_comp`, `Papers.arxiv_2011_05635.cfd_eq_rpow_mul_deriv`:
  conformable calculus rules and traveling-wave coordinate.
- `Papers.arxiv_2011_05635.SatisfiesAuxRiccatiWeierstrassODE`,
  `Papers.arxiv_2011_05635.auxWeierstrassSol`, `Papers.arxiv_2011_05635.auxTanhQuadSol`,
  `Papers.arxiv_2011_05635.auxCothQuadSol`: auxiliary ODE (`eq2:5`) and its three solutions
  (`eq2:6`).
- `Papers.arxiv_2011_05635.SatisfiesAuxCubicJacobiODE`,
  `Papers.arxiv_2011_05635.auxJacobiDsSol`, `Papers.arxiv_2011_05635.auxJacobiNcSol`,
  `Papers.arxiv_2011_05635.auxTanhLinearSol`, `Papers.arxiv_2011_05635.auxCothLinearSol`,
  `Papers.arxiv_2011_05635.auxJacobiCnSol`, `Papers.arxiv_2011_05635.auxJacobiSdSol`:
  auxiliary ODE (`eq2:8`) and its six solutions (`eq2:9`).
- `Papers.arxiv_2011_05635.affine_ansatz_third_order_reduction`,
  `Papers.arxiv_2011_05635.affine_ansatz_second_order_reaction_reduction`,
  `Papers.arxiv_2011_05635.linear_ansatz_third_order_reduction`,
  `Papers.arxiv_2011_05635.linear_ansatz_second_order_cubic_reduction`: Step 3 algebraic
  coefficient reductions.

## Source correspondence

* `main.tex` (`arXiv:2011.05635`, , ):
  - --: `cfd_linear_combination`, `cfd_rpow`, `cfd_mul`, `cfd_comp`,
    `cfd_eq_rpow_mul_deriv`.
  - : `waveCoord`.
  - --: `SatisfiesAuxRiccatiWeierstrassODE`, `auxWeierstrassSol`,
    `auxTanhQuadSol`, `auxCothQuadSol`, `auxWeierstrassSol_satisfiesODE`,
    `auxTanhQuadSol_satisfiesODE`, `auxCothQuadSol_satisfiesODE`.
  - --: `SatisfiesAuxCubicJacobiODE`, `auxJacobiDsSol`,
    `auxJacobiNcSol`, `auxTanhLinearSol`, `auxCothLinearSol`, `auxJacobiCnSol`, `auxJacobiSdSol`,
    `auxJacobiDsSol_satisfiesODE`, `auxJacobiNcSol_satisfiesODE`, `auxTanhLinearSol_satisfiesODE`,
    `auxCothLinearSol_satisfiesODE`, `auxJacobiCnSol_satisfiesODE`, `auxJacobiSdSol_satisfiesODE`.

## Formalization Notes

None in Sections 1 and 2 (--).
-/

public noncomputable section

open Filter Topology

namespace Papers.arxiv_2011_05635

/-! ### Conformable derivative interface -/

private lemma contDiffAt_coth {x : ℝ} (hx : Real.sinh x ≠ 0) : ContDiffAt ℝ ⊤ Real.coth x := by
  have heq : Real.coth = fun y : ℝ ↦ Real.cosh y / Real.sinh y := funext Real.coth_def
  rw [heq]
  exact (Real.contDiff_cosh.contDiffAt).div (Real.contDiff_sinh.contDiffAt) hx

private lemma hasDerivAt_coth {x : ℝ} (hx : Real.sinh x ≠ 0) :
    HasDerivAt Real.coth (1 - Real.coth x ^ 2) x := by
  have heq : Real.coth = fun y : ℝ ↦ Real.cosh y / Real.sinh y := funext Real.coth_def
  rw [heq]
  have h := (Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hx
  refine h.congr_deriv ?_
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hx]

/-- Space-time conformable traveling-wave coordinate `ξ = x ^ β / β + ω * (t ^ α / α)` (`eq2:2`). -/
def waveCoord (α β ω x t : ℝ) : ℝ :=
  FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x t

/-- Definitional unfolding of `waveCoord`. -/
lemma waveCoord_def (α β ω x t : ℝ) :
    waveCoord α β ω x t = x ^ β / β + ω * (t ^ α / α) := by
  unfold waveCoord
  exact FractionalCalculus.conformableSpaceTimeWaveCoord_def α β ω x t

/-- Rewriting `waveCoord` to `FractionalCalculus.conformableSpaceTimeWaveCoord`. -/
lemma waveCoord_eq_conformableSpaceTimeWaveCoord (α β ω x t : ℝ) :
    waveCoord α β ω x t = FractionalCalculus.conformableSpaceTimeWaveCoord α β ω x t := by
  unfold waveCoord
  rfl

/-- At `β = 1`, `waveCoord α 1 ω x t = x + ω * (t ^ α / α)` for all `x : ℝ`. -/
@[simp]
theorem waveCoord_one_right (α ω x t : ℝ) :
    waveCoord α 1 ω x t = x + ω * (t ^ α / α) :=
  FractionalCalculus.conformableSpaceTimeWaveCoord_one_right α ω x t

/-- Linearity of the conformable fractional derivative (`eq1:2`). -/
theorem cfd_linear_combination {f g : ℝ → ℝ} {a b α t : ℝ}
    (hf : ConformableDifferentiableAt α f t)
    (hg : ConformableDifferentiableAt α g t) :
    conformableDeriv α (fun s ↦ a * f s + b * g s) t =
      a * conformableDeriv α f t + b * conformableDeriv α g t :=
  conformableDeriv_linear_comb hf hg

/-- Conformable power rule `D_t^α (t ^ β) = β t ^ (β - α)` for `t > 0` (`eq1:3`). -/
theorem cfd_rpow {α β t : ℝ} (ht : 0 < t) :
    conformableDeriv α (fun s : ℝ ↦ s ^ β) t = β * t ^ (β - α) :=
  conformableDeriv_rpow α β ht

/-- Conformable Leibniz product rule (`eq1:4`) for `t > 0`. -/
theorem cfd_mul {f g : ℝ → ℝ} {α t : ℝ} (ht : 0 < t)
    (hf : ConformableDifferentiableAt α f t)
    (hg : ConformableDifferentiableAt α g t) :
    conformableDeriv α (fun s ↦ f s * g s) t =
      g t * conformableDeriv α f t + f t * conformableDeriv α g t := by
  simpa [mul_comm, add_comm] using conformableDeriv_mul ht hf hg

/-- Conformable chain rule `D_t^α (f ∘ g)(t) = f'(g(t)) D_t^α g(t)` (`eq1:5`) for `t > 0`. -/
theorem cfd_comp {f g : ℝ → ℝ} {α t : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (g t))
    (hg : ConformableDifferentiableAt α g t) :
    conformableDeriv α (fun s ↦ f (g s)) t =
      deriv f (g t) * conformableDeriv α g t := by
  rw [show (fun s ↦ f (g s)) = f ∘ g from rfl,
    conformableDeriv_comp_of_differentiableAt ht hg hf,
    conformableDeriv_eq_mul_deriv α g ht]
  ring

/-- Classical-derivative representation `D_t^α f(t) = t ^ (1 - α) f'(t)` for `t > 0`
(`eq1:6`). -/
theorem cfd_eq_rpow_mul_deriv {f : ℝ → ℝ} {α t : ℝ} (ht : 0 < t) :
    conformableDeriv α f t = t ^ (1 - α) * deriv f t :=
  conformableDeriv_eq_mul_deriv α f ht

/-! ### First auxiliary ODE (`eq2:5`) and its solutions (`eq2:6`) -/

/-- Second-order auxiliary Riccati--Weierstrass ODE `F''(ξ) = b F(ξ)² - 6 a² F(ξ) + 5 a F'(ξ)`
(`eq2:5`). -/
def SatisfiesAuxRiccatiWeierstrassODE (F : ℝ → ℝ) (a b ξ : ℝ) : Prop :=
  iteratedDeriv 2 F ξ = b * F ξ ^ 2 - 6 * a ^ 2 * F ξ + 5 * a * deriv F ξ

/-- Definitional characterization of `SatisfiesAuxRiccatiWeierstrassODE`. -/
theorem satisfiesAuxRiccatiWeierstrassODE_iff {F : ℝ → ℝ} {a b ξ : ℝ} :
    SatisfiesAuxRiccatiWeierstrassODE F a b ξ ↔
      iteratedDeriv 2 F ξ = b * F ξ ^ 2 - 6 * a ^ 2 * F ξ + 5 * a * deriv F ξ :=
  Iff.rfl

/-- Exponential--Weierstrass solution `(6 / b) exp(2 a ξ) ℘(exp(a ξ) / a + c₁; 0, g₃)` of (`eq2:5`)
given in (`eq2:6`). -/
def auxWeierstrassSol (a b c₁ g₃ ξ : ℝ) : ℝ :=
  (6 / b) * Real.exp (2 * a * ξ) * Real.weierstrassP (Real.exp (a * ξ) / a + c₁) 0 g₃

/-- Definitional unfolding of `auxWeierstrassSol`. -/
lemma auxWeierstrassSol_def (a b c₁ g₃ ξ : ℝ) :
    auxWeierstrassSol a b c₁ g₃ ξ =
      (6 / b) * Real.exp (2 * a * ξ) * Real.weierstrassP (Real.exp (a * ξ) / a + c₁) 0 g₃ := by
  unfold auxWeierstrassSol
  rfl

/-- Bright/kink squared-tanh solitary solution `(3 a² / (2 b)) [1 + tanh(a ξ / 2)]²` of (`eq2:5`)
given in (`eq2:6`). -/
def auxTanhQuadSol (a b ξ : ℝ) : ℝ :=
  (3 * a ^ 2 / (2 * b)) * (1 + Real.tanh (a * ξ / 2)) ^ 2

/-- Definitional unfolding of `auxTanhQuadSol`. -/
lemma auxTanhQuadSol_def (a b ξ : ℝ) :
    auxTanhQuadSol a b ξ = (3 * a ^ 2 / (2 * b)) * (1 + Real.tanh (a * ξ / 2)) ^ 2 := by
  unfold auxTanhQuadSol
  rfl

/-- Singular squared-coth solitary solution `(3 a² / (2 b)) [1 + coth(a ξ / 2)]²` of (`eq2:5`)
given in (`eq2:6`). -/
def auxCothQuadSol (a b ξ : ℝ) : ℝ :=
  (3 * a ^ 2 / (2 * b)) * (1 + Real.coth (a * ξ / 2)) ^ 2

/-- Definitional unfolding of `auxCothQuadSol`. -/
lemma auxCothQuadSol_def (a b ξ : ℝ) :
    auxCothQuadSol a b ξ = (3 * a ^ 2 / (2 * b)) * (1 + Real.coth (a * ξ / 2)) ^ 2 := by
  unfold auxCothQuadSol
  rfl

private lemma contDiffAt_exp_linear (c : ℝ) (ξ : ℝ) :
    ContDiffAt ℝ ⊤ (fun s : ℝ ↦ Real.exp (c * s)) ξ :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt

private lemma hasDerivAt_exp_linear (c ξ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * ξ)) ξ := by
  have hd : HasDerivAt (fun s : ℝ ↦ c * s) c ξ := by simpa using (hasDerivAt_id ξ).const_mul c
  exact ((Real.hasDerivAt_exp (c * ξ)).comp ξ hd).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_iteratedDeriv_of_contDiffAt_three {f : ℝ → ℝ} {ξ : ℝ}
    (hf : ContDiffAt ℝ 3 f ξ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f ξ) ξ := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  have hd : DifferentiableAt ℝ (deriv f) ξ := by
    rw [← differentiableWithinAt_univ, ← derivWithin_univ, ← iteratedDerivWithin_one]
    exact (contDiffWithinAt_univ.mpr hf).differentiableWithinAt_iteratedDerivWithin
      (by norm_num) (by simp [uniqueDiffOn_univ])
  exact hd.hasDerivAt

private lemma hasDerivAt_riccati_tanh_like {T : ℝ → ℝ} {a ξ : ℝ}
    (hT : HasDerivAt T ((a / 2) * (1 - T ξ ^ 2)) ξ) :
    HasDerivAt (fun s ↦ (1 + T s) ^ 2) (a * (1 - T ξ) * (1 + T ξ) ^ 2) ξ := by
  have h1 : HasDerivAt (fun s ↦ 1 + T s) ((a / 2) * (1 - T ξ ^ 2)) ξ := hT.const_add 1
  refine (h1.pow 2).congr_deriv ?_
  simp only [Nat.cast_ofNat]
  ring

/-- Local `C^∞` smoothness of `auxWeierstrassSol` away from the real pole set of `℘(·; 0, g₃)`. -/
theorem contDiffAt_auxWeierstrassSol {a b c₁ g₃ ξ : ℝ} (hg₃ : g₃ ≠ 0)
    (hpole : Real.exp (a * ξ) / a + c₁ ∉ Real.weierstrassPoleSet 0 g₃) :
    ContDiffAt ℝ ⊤ (auxWeierstrassSol a b c₁ g₃) ξ := by
  have hΔ : (0 : ℝ) ^ 3 - 27 * g₃ ^ 2 ≠ 0 := Real.equianharmonic_discriminant_ne_zero hg₃
  have hwp : ContDiffAt ℝ ⊤ (fun z ↦ Real.weierstrassP z 0 g₃) (Real.exp (a * ξ) / a + c₁) :=
    Real.contDiffAt_weierstrassP hΔ hpole
  have harg : ContDiffAt ℝ ⊤ (fun s ↦ Real.exp (a * s) / a + c₁) ξ :=
    ((contDiffAt_exp_linear a ξ).div_const a).add contDiffAt_const
  have hpre : ContDiffAt ℝ ⊤ (fun s ↦ (6 / b) * Real.exp (2 * a * s)) ξ :=
    contDiffAt_const.mul (contDiffAt_exp_linear (2 * a) ξ)
  have hcomp := hwp.comp ξ harg
  exact hpre.mul hcomp

/-- `auxWeierstrassSol` solves (`eq2:5`) for `a ≠ 0`, `b ≠ 0`, `g₃ ≠ 0` away from poles. -/
theorem auxWeierstrassSol_satisfiesODE {a b c₁ g₃ ξ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hg₃ : g₃ ≠ 0) (hpole : Real.exp (a * ξ) / a + c₁ ∉ Real.weierstrassPoleSet 0 g₃) :
    SatisfiesAuxRiccatiWeierstrassODE (auxWeierstrassSol a b c₁ g₃) a b ξ := by
  have hΔ : (0 : ℝ) ^ 3 - 27 * g₃ ^ 2 ≠ 0 := Real.equianharmonic_discriminant_ne_zero hg₃
  let z : ℝ → ℝ := fun s ↦ Real.exp (a * s) / a + c₁
  let P : ℝ → ℝ := fun w ↦ Real.weierstrassP w 0 g₃
  let P' : ℝ → ℝ := deriv P
  have hz_cont : ContinuousAt z ξ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const a |>.add
      continuous_const).continuousAt
  have hz' : ∀ s, HasDerivAt z (Real.exp (a * s)) s := fun s ↦ by
    have h1 := (hasDerivAt_exp_linear a s).div_const a |>.add_const c₁
    refine h1.congr_deriv ?_
    field_simp [ha]
  have hP1 : ∀ w ∉ Real.weierstrassPoleSet 0 g₃, HasDerivAt P (P' w) w := fun w hw ↦
    ((Real.contDiffAt_weierstrassP hΔ hw).differentiableAt (by simp)).hasDerivAt
  have hP2 : ∀ w ∉ Real.weierstrassPoleSet 0 g₃, HasDerivAt P' (6 * P w ^ 2) w := fun w hw ↦ by
    have h2 := Real.hasDerivAt_deriv_weierstrassP hΔ hw
    simpa [P', P] using h2
  have hF1 : ∀ s, z s ∉ Real.weierstrassPoleSet 0 g₃ →
      HasDerivAt (auxWeierstrassSol a b c₁ g₃)
        (2 * a * auxWeierstrassSol a b c₁ g₃ s + (6 / b) * Real.exp (3 * a * s) * P' (z s)) s := by
    intro s hs
    have hcomp : HasDerivAt (fun t ↦ P (z t)) (P' (z s) * Real.exp (a * s)) s :=
      (hP1 (z s) hs).comp s (hz' s)
    have hmul := ((hasDerivAt_exp_linear (2 * a) s).const_mul (6 / b)).mul hcomp
    refine hmul.congr_deriv ?_
    have hexp : Real.exp (2 * a * s) * Real.exp (a * s) = Real.exp (3 * a * s) := by
      rw [← Real.exp_add]; ring_nf
    dsimp only [auxWeierstrassSol, P]
    calc
      (6 / b) * (2 * a * Real.exp (2 * a * s)) * P (z s) +
          (6 / b) * Real.exp (2 * a * s) * (P' (z s) * Real.exp (a * s))
        = 2 * a * ((6 / b) * Real.exp (2 * a * s) * P (z s)) +
            (6 / b) * (Real.exp (2 * a * s) * Real.exp (a * s)) * P' (z s) := by ring
      _ = 2 * a * ((6 / b) * Real.exp (2 * a * s) * P (z s)) +
            (6 / b) * Real.exp (3 * a * s) * P' (z s) := by rw [hexp]
  have hev_pole : ∀ᶠ s in 𝓝 ξ, z s ∉ Real.weierstrassPoleSet 0 g₃ :=
    hz_cont.eventually ((Real.isOpen_compl_weierstrassPoleSet 0 g₃).mem_nhds hpole)
  have hderiv_ev : deriv (auxWeierstrassSol a b c₁ g₃) =ᶠ[𝓝 ξ]
      fun s ↦ 2 * a * auxWeierstrassSol a b c₁ g₃ s +
        (6 / b) * Real.exp (3 * a * s) * P' (z s) := by
    filter_upwards [hev_pole] with s hs using (hF1 s hs).deriv
  have hcomp2 : HasDerivAt (fun s ↦ P' (z s)) (6 * P (z ξ) ^ 2 * Real.exp (a * ξ)) ξ :=
    (hP2 (z ξ) hpole).comp ξ (hz' ξ)
  have hterm2 := ((hasDerivAt_exp_linear (3 * a) ξ).const_mul (6 / b)).mul hcomp2
  have hF2 : HasDerivAt
      (fun s ↦ 2 * a * auxWeierstrassSol a b c₁ g₃ s +
        (6 / b) * Real.exp (3 * a * s) * P' (z s))
      (2 * a * (2 * a * auxWeierstrassSol a b c₁ g₃ ξ +
          (6 / b) * Real.exp (3 * a * ξ) * P' (z ξ)) +
        ((6 / b) * (3 * a * Real.exp (3 * a * ξ)) * P' (z ξ) +
          (6 / b) * Real.exp (3 * a * ξ) * (6 * P (z ξ) ^ 2 * Real.exp (a * ξ)))) ξ :=
    ((hF1 ξ hpole).const_mul (2 * a)).add hterm2
  rw [SatisfiesAuxRiccatiWeierstrassODE, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
    iteratedDeriv_one, hderiv_ev.deriv_eq, hF2.deriv, (hF1 ξ hpole).deriv]
  have hexp4 : Real.exp (3 * a * ξ) * Real.exp (a * ξ) = Real.exp (2 * a * ξ) ^ 2 := by
    rw [← Real.exp_add, sq, ← Real.exp_add]; ring_nf
  have hb6 : b * (6 / b) = 6 := mul_div_cancel₀ 6 hb
  dsimp only [auxWeierstrassSol, P]
  calc
    2 * a * (2 * a * ((6 / b) * Real.exp (2 * a * ξ) * Real.weierstrassP (z ξ) 0 g₃) +
        (6 / b) * Real.exp (3 * a * ξ) * P' (z ξ)) +
      ((6 / b) * (3 * a * Real.exp (3 * a * ξ)) * P' (z ξ) +
        (6 / b) * Real.exp (3 * a * ξ) * (6 * Real.weierstrassP (z ξ) 0 g₃ ^ 2 * Real.exp (a * ξ)))
      = 2 * a * (2 * a * ((6 / b) * Real.exp (2 * a * ξ) * Real.weierstrassP (z ξ) 0 g₃) +
          (6 / b) * Real.exp (3 * a * ξ) * P' (z ξ)) +
        ((6 / b) * (3 * a * Real.exp (3 * a * ξ)) * P' (z ξ) +
          6 * (6 / b) * Real.exp (2 * a * ξ) ^ 2 * Real.weierstrassP (z ξ) 0 g₃ ^ 2) := by
        rw [← hexp4]; ring
    _ = (b * (6 / b)) * (6 / b) * Real.exp (2 * a * ξ) ^ 2 * Real.weierstrassP (z ξ) 0 g₃ ^ 2 -
          6 * a ^ 2 * ((6 / b) * Real.exp (2 * a * ξ) * Real.weierstrassP (z ξ) 0 g₃) +
          5 * a * (2 * a * ((6 / b) * Real.exp (2 * a * ξ) * Real.weierstrassP (z ξ) 0 g₃) +
            (6 / b) * Real.exp (3 * a * ξ) * P' (z ξ)) := by
        rw [hb6]; ring
    _ = b * ((6 / b) * Real.exp (2 * a * ξ) * Real.weierstrassP (z ξ) 0 g₃) ^ 2 -
          6 * a ^ 2 * ((6 / b) * Real.exp (2 * a * ξ) * Real.weierstrassP (z ξ) 0 g₃) +
          5 * a * (2 * a * ((6 / b) * Real.exp (2 * a * ξ) * Real.weierstrassP (z ξ) 0 g₃) +
            (6 / b) * Real.exp (3 * a * ξ) * P' (z ξ)) := by ring

/-- Global `C^∞` smoothness of `auxTanhQuadSol` on `ℝ`. -/
theorem contDiff_auxTanhQuadSol (a b : ℝ) : ContDiff ℝ ⊤ (auxTanhQuadSol a b) := by
  unfold auxTanhQuadSol
  exact contDiff_const.mul ((contDiff_const.add
    (Real.contDiff_tanh.comp ((contDiff_const.mul contDiff_id).div_const 2))).pow 2)

/-- `auxTanhQuadSol` solves (`eq2:5`) for `b ≠ 0` everywhere on `ℝ`. -/
theorem auxTanhQuadSol_satisfiesODE {a b : ℝ} (hb : b ≠ 0) (ξ : ℝ) :
    SatisfiesAuxRiccatiWeierstrassODE (auxTanhQuadSol a b) a b ξ := by
  let T : ℝ → ℝ := fun s ↦ Real.tanh (a * s / 2)
  have hT : ∀ s, HasDerivAt T ((a / 2) * (1 - T s ^ 2)) s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t / 2) (a / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul a).div_const 2
    refine ((Real.hasDerivAt_tanh (a * s / 2)).comp s hlin).congr_deriv ?_
    dsimp only [T]
    rw [← Real.one_sub_tanh_sq]
    ring
  have hF1 : ∀ s, HasDerivAt (auxTanhQuadSol a b)
      ((3 * a ^ 2 / (2 * b)) * (a * (1 - T s) * (1 + T s) ^ 2)) s := fun s ↦
    (hasDerivAt_riccati_tanh_like (hT s)).const_mul (3 * a ^ 2 / (2 * b))
  have hderiv : deriv (auxTanhQuadSol a b) =
      fun s ↦ (3 * a ^ 2 / (2 * b)) * (a * (1 - T s) * (1 + T s) ^ 2) :=
    funext fun s ↦ (hF1 s).deriv
  have hprod : HasDerivAt (fun s ↦ a * (1 - T s) * (1 + T s) ^ 2)
      ((a * -((a / 2) * (1 - T ξ ^ 2))) * (1 + T ξ) ^ 2 +
        (a * (1 - T ξ)) * (a * (1 - T ξ) * (1 + T ξ) ^ 2)) ξ :=
    (((hT ξ).const_sub 1).const_mul a).mul (hasDerivAt_riccati_tanh_like (hT ξ))
  have hF2 : HasDerivAt (deriv (auxTanhQuadSol a b))
      ((3 * a ^ 2 / (2 * b)) *
        ((a * -((a / 2) * (1 - T ξ ^ 2))) * (1 + T ξ) ^ 2 +
          (a * (1 - T ξ)) * (a * (1 - T ξ) * (1 + T ξ) ^ 2))) ξ := by
    rw [hderiv]
    exact hprod.const_mul (3 * a ^ 2 / (2 * b))
  rw [SatisfiesAuxRiccatiWeierstrassODE, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
    iteratedDeriv_one, hF2.deriv, (hF1 ξ).deriv]
  have hb2 : b * (3 * a ^ 2 / (2 * b)) = 3 * a ^ 2 / 2 := by
    rw [show 3 * a ^ 2 / (2 * b) = (3 * a ^ 2 / 2) / b by ring, mul_div_cancel₀ _ hb]
  dsimp only [auxTanhQuadSol, T]
  set k : ℝ := 3 * a ^ 2 / (2 * b)
  set t : ℝ := Real.tanh (a * ξ / 2)
  have hk : b * k = 3 * a ^ 2 / 2 := hb2
  calc
    k * ((a * -((a / 2) * (1 - t ^ 2))) * (1 + t) ^ 2 +
        (a * (1 - t)) * (a * (1 - t) * (1 + t) ^ 2))
      = k * ((3 * a ^ 2 / 2) * (1 + t) ^ 4 - 6 * a ^ 2 * (1 + t) ^ 2 +
          5 * a * (a * (1 - t) * (1 + t) ^ 2)) := by ring
    _ = k * ((b * k) * (1 + t) ^ 4 - 6 * a ^ 2 * (1 + t) ^ 2 +
          5 * a * (a * (1 - t) * (1 + t) ^ 2)) := by rw [hk]
    _ = b * (k * (1 + t) ^ 2) ^ 2 - 6 * a ^ 2 * (k * (1 + t) ^ 2) +
          5 * a * (k * (a * (1 - t) * (1 + t) ^ 2)) := by ring

/-- Local `C^∞` smoothness of `auxCothQuadSol` away from zeros of `sinh(a ξ / 2)`. -/
theorem contDiffAt_auxCothQuadSol {a b ξ : ℝ} (hsinh : Real.sinh (a * ξ / 2) ≠ 0) :
    ContDiffAt ℝ ⊤ (auxCothQuadSol a b) ξ := by
  have hlin : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ a * s / 2) ξ :=
    ((contDiff_const.mul contDiff_id).div_const 2).contDiffAt
  exact contDiffAt_const.mul
    ((contDiffAt_const.add ((contDiffAt_coth hsinh).comp ξ hlin)).pow 2)

/-- `auxCothQuadSol` solves (`eq2:5`) for `b ≠ 0` away from zeros of `sinh(a ξ / 2)`. -/
theorem auxCothQuadSol_satisfiesODE {a b ξ : ℝ} (hb : b ≠ 0)
    (hsinh : Real.sinh (a * ξ / 2) ≠ 0) :
    SatisfiesAuxRiccatiWeierstrassODE (auxCothQuadSol a b) a b ξ := by
  let C : ℝ → ℝ := fun s ↦ Real.coth (a * s / 2)
  have hC : ∀ s, Real.sinh (a * s / 2) ≠ 0 → HasDerivAt C ((a / 2) * (1 - C s ^ 2)) s := by
    intro s hs
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t / 2) (a / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul a).div_const 2
    refine ((hasDerivAt_coth hs).comp s hlin).congr_deriv ?_
    dsimp only [C]
    ring
  have hfun : auxCothQuadSol a b = fun s ↦ (3 * a ^ 2 / (2 * b)) * (1 + C s) ^ 2 := by
    ext s; rw [auxCothQuadSol_def]
  have hF1 : ∀ s, Real.sinh (a * s / 2) ≠ 0 → HasDerivAt (auxCothQuadSol a b)
      ((3 * a ^ 2 / (2 * b)) * (a * (1 - C s) * (1 + C s) ^ 2)) s := fun s hs ↦ by
    rw [hfun]
    exact (hasDerivAt_riccati_tanh_like (hC s hs)).const_mul (3 * a ^ 2 / (2 * b))
  have hev_sinh : ∀ᶠ s in 𝓝 ξ, Real.sinh (a * s / 2) ≠ 0 := by
    have hcont : Continuous (fun s : ℝ ↦ Real.sinh (a * s / 2)) :=
      Real.continuous_sinh.comp ((continuous_const.mul continuous_id).div_const 2)
    exact hcont.continuousAt.eventually_ne hsinh
  have hderiv_ev : deriv (auxCothQuadSol a b) =ᶠ[𝓝 ξ]
      fun s ↦ (3 * a ^ 2 / (2 * b)) * (a * (1 - C s) * (1 + C s) ^ 2) := by
    filter_upwards [hev_sinh] with s hs using (hF1 s hs).deriv
  have hprod : HasDerivAt (fun s ↦ a * (1 - C s) * (1 + C s) ^ 2)
      ((a * -((a / 2) * (1 - C ξ ^ 2))) * (1 + C ξ) ^ 2 +
        (a * (1 - C ξ)) * (a * (1 - C ξ) * (1 + C ξ) ^ 2)) ξ :=
    (((hC ξ hsinh).const_sub 1).const_mul a).mul (hasDerivAt_riccati_tanh_like (hC ξ hsinh))
  have hF2 : HasDerivAt
      (fun s ↦ (3 * a ^ 2 / (2 * b)) * (a * (1 - C s) * (1 + C s) ^ 2))
      ((3 * a ^ 2 / (2 * b)) *
        ((a * -((a / 2) * (1 - C ξ ^ 2))) * (1 + C ξ) ^ 2 +
          (a * (1 - C ξ)) * (a * (1 - C ξ) * (1 + C ξ) ^ 2))) ξ :=
    hprod.const_mul (3 * a ^ 2 / (2 * b))
  rw [SatisfiesAuxRiccatiWeierstrassODE, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
    iteratedDeriv_one, hderiv_ev.deriv_eq, hF2.deriv, (hF1 ξ hsinh).deriv]
  have hb2 : b * (3 * a ^ 2 / (2 * b)) = 3 * a ^ 2 / 2 := by
    rw [show 3 * a ^ 2 / (2 * b) = (3 * a ^ 2 / 2) / b by ring, mul_div_cancel₀ _ hb]
  dsimp only [auxCothQuadSol, C]
  set k : ℝ := 3 * a ^ 2 / (2 * b)
  set c : ℝ := Real.coth (a * ξ / 2)
  have hk : b * k = 3 * a ^ 2 / 2 := hb2
  calc
    k * ((a * -((a / 2) * (1 - c ^ 2))) * (1 + c) ^ 2 +
        (a * (1 - c)) * (a * (1 - c) * (1 + c) ^ 2))
      = k * ((3 * a ^ 2 / 2) * (1 + c) ^ 4 - 6 * a ^ 2 * (1 + c) ^ 2 +
          5 * a * (a * (1 - c) * (1 + c) ^ 2)) := by ring
    _ = k * ((b * k) * (1 + c) ^ 4 - 6 * a ^ 2 * (1 + c) ^ 2 +
          5 * a * (a * (1 - c) * (1 + c) ^ 2)) := by rw [hk]
    _ = b * (k * (1 + c) ^ 2) ^ 2 - 6 * a ^ 2 * (k * (1 + c) ^ 2) +
          5 * a * (k * (a * (1 - c) * (1 + c) ^ 2)) := by ring

/-! ### Second auxiliary ODE (`eq2:8`) and its six solutions (`eq2:9`) -/

/-- Second-order auxiliary cubic--Jacobi ODE `F''(ξ) = c F(ξ)³ - 2 a² F(ξ) - 3 a F'(ξ)`
(`eq2:8`). -/
def SatisfiesAuxCubicJacobiODE (F : ℝ → ℝ) (a c ξ : ℝ) : Prop :=
  iteratedDeriv 2 F ξ = c * F ξ ^ 3 - 2 * a ^ 2 * F ξ - 3 * a * deriv F ξ

/-- Definitional characterization of `SatisfiesAuxCubicJacobiODE`. -/
theorem satisfiesAuxCubicJacobiODE_iff {F : ℝ → ℝ} {a c ξ : ℝ} :
    SatisfiesAuxCubicJacobiODE F a c ξ ↔
      iteratedDeriv 2 F ξ = c * F ξ ^ 3 - 2 * a ^ 2 * F ξ - 3 * a * deriv F ξ :=
  Iff.rfl

/-- Exponential--`ds` solution `ε a e^{-a ξ} ds(e^{-a ξ} + c₂, √2 / 2)` for `c = 2` (`eq2:9`). -/
def auxJacobiDsSol (ε a c₂ ξ : ℝ) : ℝ :=
  ε * a * Real.exp (-a * ξ) * TauCeti.Real.jacobiDs (√2 / 2) (Real.exp (-a * ξ) + c₂)

/-- Definitional unfolding of `auxJacobiDsSol`. -/
lemma auxJacobiDsSol_def (ε a c₂ ξ : ℝ) :
    auxJacobiDsSol ε a c₂ ξ =
      ε * a * Real.exp (-a * ξ) * TauCeti.Real.jacobiDs (√2 / 2) (Real.exp (-a * ξ) + c₂) := by
  unfold auxJacobiDsSol
  rfl

/-- Exponential--`nc` solution `ε a e^{-a ξ} nc(√2 e^{-a ξ} + c₂, √2 / 2)` for `c = 2` (`eq2:9`). -/
def auxJacobiNcSol (ε a c₂ ξ : ℝ) : ℝ :=
  ε * a * Real.exp (-a * ξ) * TauCeti.Real.jacobiNc (√2 / 2) (√2 * Real.exp (-a * ξ) + c₂)

/-- Definitional unfolding of `auxJacobiNcSol`. -/
lemma auxJacobiNcSol_def (ε a c₂ ξ : ℝ) :
    auxJacobiNcSol ε a c₂ ξ =
      ε * a * Real.exp (-a * ξ) * TauCeti.Real.jacobiNc (√2 / 2) (√2 * Real.exp (-a * ξ) + c₂) := by
  unfold auxJacobiNcSol
  rfl

/-- Solitary `tanh` solution `(ε a / 2) [1 - tanh(a ξ / 2)]` for `c = 2` (`eq2:9`). -/
def auxTanhLinearSol (ε a ξ : ℝ) : ℝ :=
  (ε * a / 2) * (1 - Real.tanh (a * ξ / 2))

/-- Definitional unfolding of `auxTanhLinearSol`. -/
lemma auxTanhLinearSol_def (ε a ξ : ℝ) :
    auxTanhLinearSol ε a ξ = (ε * a / 2) * (1 - Real.tanh (a * ξ / 2)) := by
  unfold auxTanhLinearSol
  rfl

/-- Singular `coth` solution `(ε a / 2) [1 - coth(a ξ / 2)]` for `c = 2` (`eq2:9`). -/
def auxCothLinearSol (ε a ξ : ℝ) : ℝ :=
  (ε * a / 2) * (1 - Real.coth (a * ξ / 2))

/-- Definitional unfolding of `auxCothLinearSol`. -/
lemma auxCothLinearSol_def (ε a ξ : ℝ) :
    auxCothLinearSol ε a ξ = (ε * a / 2) * (1 - Real.coth (a * ξ / 2)) := by
  unfold auxCothLinearSol
  rfl

/-- Exponential--`cn` solution `ε a e^{-a ξ} cn(√2 e^{-a ξ} + c₃, √2 / 2)` for `c = -2`
(`eq2:9`). -/
def auxJacobiCnSol (ε a c₃ ξ : ℝ) : ℝ :=
  ε * a * Real.exp (-a * ξ) * TauCeti.Real.jacobiCn (√2 / 2) (√2 * Real.exp (-a * ξ) + c₃)

/-- Definitional unfolding of `auxJacobiCnSol`. -/
lemma auxJacobiCnSol_def (ε a c₃ ξ : ℝ) :
    auxJacobiCnSol ε a c₃ ξ =
      ε * a * Real.exp (-a * ξ) * TauCeti.Real.jacobiCn (√2 / 2) (√2 * Real.exp (-a * ξ) + c₃) := by
  unfold auxJacobiCnSol
  rfl

/-- Exponential--`sd` solution `(√2 / 2) ε a e^{-a ξ} sd(√2 e^{-a ξ} + c₃, √2 / 2)` for `c = -2`
(`eq2:9`). -/
def auxJacobiSdSol (ε a c₃ ξ : ℝ) : ℝ :=
  (√2 / 2) * ε * a * Real.exp (-a * ξ) *
    TauCeti.Real.jacobiSd (√2 / 2) (√2 * Real.exp (-a * ξ) + c₃)

/-- Definitional unfolding of `auxJacobiSdSol`. -/
lemma auxJacobiSdSol_def (ε a c₃ ξ : ℝ) :
    auxJacobiSdSol ε a c₃ ξ =
      (√2 / 2) * ε * a * Real.exp (-a * ξ) *
        TauCeti.Real.jacobiSd (√2 / 2) (√2 * Real.exp (-a * ξ) + c₃) := by
  unfold auxJacobiSdSol
  rfl

/-- General exponential-modulation lemma for (`eq2:8`): if `w` is locally `C^3` near
`z(ξ) = β₀ exp(-a ξ) + c₀` and satisfies `w''(z(ξ)) = κ w(z(ξ))³`, then
`F(ξ) = α₀ exp(-a ξ) w(z(ξ))` satisfies
`F''(ξ) = (a² β₀² κ / α₀²) F(ξ)³ - 2 a² F(ξ) - 3 a F'(ξ)`. -/
private theorem exp_modulated_cubic_ode {w : ℝ → ℝ} {α₀ β₀ c₀ a κ ξ : ℝ} (hα₀ : α₀ ≠ 0)
    (hw_smooth : ContDiffAt ℝ 3 w (β₀ * Real.exp (-a * ξ) + c₀))
    (hw_ode : iteratedDeriv 2 w (β₀ * Real.exp (-a * ξ) + c₀) =
      κ * w (β₀ * Real.exp (-a * ξ) + c₀) ^ 3) :
    SatisfiesAuxCubicJacobiODE
      (fun s ↦ α₀ * Real.exp (-a * s) * w (β₀ * Real.exp (-a * s) + c₀))
      a (a ^ 2 * β₀ ^ 2 * κ / α₀ ^ 2) ξ := by
  let z : ℝ → ℝ := fun s ↦ β₀ * Real.exp (-a * s) + c₀
  let F : ℝ → ℝ := fun s ↦ α₀ * Real.exp (-a * s) * w (z s)
  have hz_cont : ContinuousAt z ξ :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).add
      continuous_const).continuousAt
  have hz' : ∀ s, HasDerivAt z (-a * β₀ * Real.exp (-a * s)) s := fun s ↦ by
    have h1 := ((hasDerivAt_exp_linear (-a) s).const_mul β₀).add_const c₀
    refine h1.congr_deriv ?_
    ring
  have hw1 : ∀ u, ContDiffAt ℝ 3 w u → HasDerivAt w (deriv w u) u := fun u hu ↦
    (hu.differentiableAt (by norm_num)).hasDerivAt
  have hw2 : ∀ u, ContDiffAt ℝ 3 w u → HasDerivAt (deriv w) (iteratedDeriv 2 w u) u :=
    fun _ hu ↦ hasDerivAt_iteratedDeriv_of_contDiffAt_three hu
  have hF1 : ∀ s, ContDiffAt ℝ 3 w (z s) →
      HasDerivAt F (-a * F s - a * α₀ * β₀ * Real.exp (-2 * a * s) * deriv w (z s)) s := by
    intro s hs
    have hcomp : HasDerivAt (fun t ↦ w (z t)) (deriv w (z s) * (-a * β₀ * Real.exp (-a * s))) s :=
      (hw1 (z s) hs).comp s (hz' s)
    have hmul := ((hasDerivAt_exp_linear (-a) s).const_mul α₀).mul hcomp
    refine hmul.congr_deriv ?_
    have hexp : Real.exp (-a * s) * Real.exp (-a * s) = Real.exp (-2 * a * s) := by
      rw [← Real.exp_add]; ring_nf
    dsimp only [F]
    calc
      α₀ * (-a * Real.exp (-a * s)) * w (z s) +
          α₀ * Real.exp (-a * s) * (deriv w (z s) * (-a * β₀ * Real.exp (-a * s)))
        = -a * (α₀ * Real.exp (-a * s) * w (z s)) -
            a * α₀ * β₀ * (Real.exp (-a * s) * Real.exp (-a * s)) * deriv w (z s) := by ring
      _ = -a * (α₀ * Real.exp (-a * s) * w (z s)) -
            a * α₀ * β₀ * Real.exp (-2 * a * s) * deriv w (z s) := by rw [hexp]
  have hev_w : ∀ᶠ s in 𝓝 ξ, ContDiffAt ℝ 3 w (z s) :=
    hz_cont.eventually (hw_smooth.eventually (by simp))
  have hderiv_ev : deriv F =ᶠ[𝓝 ξ]
      fun s ↦ -a * F s - a * α₀ * β₀ * Real.exp (-2 * a * s) * deriv w (z s) := by
    filter_upwards [hev_w] with s hs using (hF1 s hs).deriv
  have hcomp2 : HasDerivAt (fun s ↦ deriv w (z s))
      (iteratedDeriv 2 w (z ξ) * (-a * β₀ * Real.exp (-a * ξ))) ξ :=
    (hw2 (z ξ) hw_smooth).comp ξ (hz' ξ)
  have hterm2 := ((hasDerivAt_exp_linear (-2 * a) ξ).const_mul (a * α₀ * β₀)).mul hcomp2
  have hF2 : HasDerivAt
      (fun s ↦ -a * F s - a * α₀ * β₀ * Real.exp (-2 * a * s) * deriv w (z s))
      (-a * (-a * F ξ - a * α₀ * β₀ * Real.exp (-2 * a * ξ) * deriv w (z ξ)) -
        (a * α₀ * β₀ * (-2 * a * Real.exp (-2 * a * ξ)) * deriv w (z ξ) +
          a * α₀ * β₀ * Real.exp (-2 * a * ξ) *
            (iteratedDeriv 2 w (z ξ) * (-a * β₀ * Real.exp (-a * ξ))))) ξ :=
    ((hF1 ξ hw_smooth).const_mul (-a)).sub hterm2
  rw [SatisfiesAuxCubicJacobiODE, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
    iteratedDeriv_one, hderiv_ev.deriv_eq, hF2.deriv, (hF1 ξ hw_smooth).deriv]
  have hexp3 : Real.exp (-2 * a * ξ) * Real.exp (-a * ξ) = Real.exp (-a * ξ) ^ 3 := by
    rw [← Real.exp_add, show Real.exp (-a * ξ) ^ 3 = Real.exp (-a * ξ) * Real.exp (-a * ξ) *
      Real.exp (-a * ξ) by ring, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hcalc :
      -a * (-a * F ξ - a * α₀ * β₀ * Real.exp (-2 * a * ξ) * deriv w (z ξ)) -
        (a * α₀ * β₀ * (-2 * a * Real.exp (-2 * a * ξ)) * deriv w (z ξ) +
          a * α₀ * β₀ * Real.exp (-2 * a * ξ) *
            (iteratedDeriv 2 w (z ξ) * (-a * β₀ * Real.exp (-a * ξ)))) =
      a ^ 2 * α₀ * β₀ ^ 2 * Real.exp (-a * ξ) ^ 3 * iteratedDeriv 2 w (z ξ) -
        2 * a ^ 2 * F ξ -
        3 * a * (-a * F ξ - a * α₀ * β₀ * Real.exp (-2 * a * ξ) * deriv w (z ξ)) := by
    calc
      -a * (-a * F ξ - a * α₀ * β₀ * Real.exp (-2 * a * ξ) * deriv w (z ξ)) -
          (a * α₀ * β₀ * (-2 * a * Real.exp (-2 * a * ξ)) * deriv w (z ξ) +
            a * α₀ * β₀ * Real.exp (-2 * a * ξ) *
              (iteratedDeriv 2 w (z ξ) * (-a * β₀ * Real.exp (-a * ξ))))
        = a ^ 2 * α₀ * β₀ ^ 2 * (Real.exp (-2 * a * ξ) * Real.exp (-a * ξ)) *
              iteratedDeriv 2 w (z ξ) -
            2 * a ^ 2 * F ξ -
            3 * a * (-a * F ξ - a * α₀ * β₀ * Real.exp (-2 * a * ξ) * deriv w (z ξ)) := by ring
      _ = a ^ 2 * α₀ * β₀ ^ 2 * Real.exp (-a * ξ) ^ 3 * iteratedDeriv 2 w (z ξ) -
            2 * a ^ 2 * F ξ -
            3 * a * (-a * F ξ - a * α₀ * β₀ * Real.exp (-2 * a * ξ) * deriv w (z ξ)) := by
          rw [hexp3]
  rw [hcalc, hw_ode]
  dsimp only [F, z]
  field_simp [hα₀]
  ring

private lemma lemniscatic_modulus_sq_lt_one : (√2 / 2 : ℝ) ^ 2 < 1 := by
  rw [div_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-- Local `C^∞` smoothness of `auxJacobiDsSol` away from zeros of `sn(e^{-a ξ} + c₂, √2 / 2)`. -/
theorem contDiffAt_auxJacobiDsSol {ε a c₂ ξ : ℝ}
    (hsn : TauCeti.Real.jacobiSn (√2 / 2) (Real.exp (-a * ξ) + c₂) ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (auxJacobiDsSol ε a c₂) ξ := by
  have hw := TauCeti.Real.contDiffAt_jacobiDs lemniscatic_modulus_sq_lt_one hsn
  have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun s ↦ Real.exp (-a * s) + c₂) ξ :=
    ((contDiffAt_exp_linear (-a) ξ).add contDiffAt_const).of_le le_top
  have hpre : ContDiffAt ℝ (⊤ : ℕ∞) (fun s ↦ ε * a * Real.exp (-a * s)) ξ :=
    (contDiffAt_const.mul (contDiffAt_exp_linear (-a) ξ)).of_le le_top
  have hcomp := hw.comp ξ harg
  exact hpre.mul hcomp

/-- `auxJacobiDsSol` solves (`eq2:8`) with `c = 2` for `ε ^ 2 = 1` away from poles. -/
theorem auxJacobiDsSol_satisfiesODE {ε a c₂ ξ : ℝ} (hε : ε ^ 2 = 1)
    (hsn : TauCeti.Real.jacobiSn (√2 / 2) (Real.exp (-a * ξ) + c₂) ≠ 0) :
    SatisfiesAuxCubicJacobiODE (auxJacobiDsSol ε a c₂) a 2 ξ := by
  by_cases ha : a = 0
  · subst ha
    have hzero : auxJacobiDsSol ε 0 c₂ = fun _ ↦ (0 : ℝ) := by
      ext s
      simp [auxJacobiDsSol]
    rw [SatisfiesAuxCubicJacobiODE, hzero, iteratedDeriv_const]
    simp
  · have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
    have hw3 : ContDiffAt ℝ 3 (TauCeti.Real.jacobiDs (√2 / 2)) (1 * Real.exp (-a * ξ) + c₂) := by
      rw [one_mul]
      exact (TauCeti.Real.contDiffAt_jacobiDs lemniscatic_modulus_sq_lt_one hsn).of_le (by simp)
    have hwode : iteratedDeriv 2 (TauCeti.Real.jacobiDs (√2 / 2)) (1 * Real.exp (-a * ξ) + c₂) =
        2 * TauCeti.Real.jacobiDs (√2 / 2) (1 * Real.exp (-a * ξ) + c₂) ^ 3 := by
      rw [one_mul]
      exact TauCeti.Real.iteratedDeriv_two_jacobiDs_lemniscatic hsn
    have hgen := exp_modulated_cubic_ode (α₀ := ε * a) (β₀ := 1) (c₀ := c₂) (a := a) (κ := 2)
      (mul_ne_zero hε0 ha) hw3 hwode
    have hcoeff : a ^ 2 * 1 ^ 2 * 2 / (ε * a) ^ 2 = 2 := by
      calc
        a ^ 2 * 1 ^ 2 * 2 / (ε * a) ^ 2 = (2 * a ^ 2) / (ε ^ 2 * a ^ 2) := by ring
        _ = (2 * a ^ 2) / (1 * a ^ 2) := by rw [hε]
        _ = 2 := by field_simp [ha]
    rw [hcoeff] at hgen
    have hgen' : SatisfiesAuxCubicJacobiODE
        (fun s ↦ ε * a * Real.exp (-a * s) *
          TauCeti.Real.jacobiDs (√2 / 2) (Real.exp (-a * s) + c₂)) a 2 ξ := by
      simpa only [one_mul] using hgen
    exact hgen'

/-- Local `C^∞` smoothness of `auxJacobiNcSol` away from zeros of
`cn(√2 e^{-a ξ} + c₂, √2 / 2)`. -/
theorem contDiffAt_auxJacobiNcSol {ε a c₂ ξ : ℝ}
    (hcn : TauCeti.Real.jacobiCn (√2 / 2) (√2 * Real.exp (-a * ξ) + c₂) ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (auxJacobiNcSol ε a c₂) ξ := by
  have hw := TauCeti.Real.contDiffAt_jacobiNc lemniscatic_modulus_sq_lt_one hcn
  have harg : ContDiffAt ℝ (⊤ : ℕ∞) (fun s ↦ √2 * Real.exp (-a * s) + c₂) ξ :=
    ((contDiffAt_const.mul (contDiffAt_exp_linear (-a) ξ)).add contDiffAt_const).of_le le_top
  have hpre : ContDiffAt ℝ (⊤ : ℕ∞) (fun s ↦ ε * a * Real.exp (-a * s)) ξ :=
    (contDiffAt_const.mul (contDiffAt_exp_linear (-a) ξ)).of_le le_top
  have hcomp := hw.comp ξ harg
  exact hpre.mul hcomp

/-- `auxJacobiNcSol` solves (`eq2:8`) with `c = 2` for `ε ^ 2 = 1` away from poles. -/
theorem auxJacobiNcSol_satisfiesODE {ε a c₂ ξ : ℝ} (hε : ε ^ 2 = 1)
    (hcn : TauCeti.Real.jacobiCn (√2 / 2) (√2 * Real.exp (-a * ξ) + c₂) ≠ 0) :
    SatisfiesAuxCubicJacobiODE (auxJacobiNcSol ε a c₂) a 2 ξ := by
  by_cases ha : a = 0
  · subst ha
    have hzero : auxJacobiNcSol ε 0 c₂ = fun _ ↦ (0 : ℝ) := by
      ext s
      simp [auxJacobiNcSol]
    rw [SatisfiesAuxCubicJacobiODE, hzero, iteratedDeriv_const]
    simp
  · have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
    have hw3 :
        ContDiffAt ℝ 3 (TauCeti.Real.jacobiNc (√2 / 2)) (√2 * Real.exp (-a * ξ) + c₂) :=
      (TauCeti.Real.contDiffAt_jacobiNc lemniscatic_modulus_sq_lt_one hcn).of_le (by simp)
    have hwode : iteratedDeriv 2 (TauCeti.Real.jacobiNc (√2 / 2)) (√2 * Real.exp (-a * ξ) + c₂) =
        1 * TauCeti.Real.jacobiNc (√2 / 2) (√2 * Real.exp (-a * ξ) + c₂) ^ 3 := by
      rw [one_mul]
      exact TauCeti.Real.iteratedDeriv_two_jacobiNc_lemniscatic hcn
    have hgen := exp_modulated_cubic_ode (α₀ := ε * a) (β₀ := √2) (c₀ := c₂) (a := a) (κ := 1)
      (mul_ne_zero hε0 ha) hw3 hwode
    have hcoeff : a ^ 2 * (√2) ^ 2 * 1 / (ε * a) ^ 2 = 2 := by
      rw [Real.sq_sqrt zero_le_two]
      calc
        a ^ 2 * 2 * 1 / (ε * a) ^ 2 = (2 * a ^ 2) / (ε ^ 2 * a ^ 2) := by ring
        _ = (2 * a ^ 2) / (1 * a ^ 2) := by rw [hε]
        _ = 2 := by field_simp [ha]
    rw [hcoeff] at hgen
    exact hgen

/-- Global `C^∞` smoothness of `auxTanhLinearSol` on `ℝ`. -/
theorem contDiff_auxTanhLinearSol (ε a : ℝ) : ContDiff ℝ ⊤ (auxTanhLinearSol ε a) := by
  unfold auxTanhLinearSol
  exact contDiff_const.mul (contDiff_const.sub
    (Real.contDiff_tanh.comp ((contDiff_const.mul contDiff_id).div_const 2)))

/-- `auxTanhLinearSol` solves (`eq2:8`) with `c = 2` for `ε ^ 2 = 1` everywhere on `ℝ`. -/
theorem auxTanhLinearSol_satisfiesODE {ε a : ℝ} (hε : ε ^ 2 = 1) (ξ : ℝ) :
    SatisfiesAuxCubicJacobiODE (auxTanhLinearSol ε a) a 2 ξ := by
  let T : ℝ → ℝ := fun s ↦ Real.tanh (a * s / 2)
  have hT : ∀ s, HasDerivAt T ((a / 2) * (1 - T s ^ 2)) s := fun s ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t / 2) (a / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul a).div_const 2
    refine ((Real.hasDerivAt_tanh (a * s / 2)).comp s hlin).congr_deriv ?_
    dsimp only [T]
    rw [← Real.one_sub_tanh_sq]
    ring
  have hF1 : ∀ s, HasDerivAt (auxTanhLinearSol ε a)
      (-(ε * a / 2) * ((a / 2) * (1 - T s ^ 2))) s := fun s ↦ by
    have hsub : HasDerivAt (fun y ↦ 1 - T y) (-((a / 2) * (1 - T s ^ 2))) s :=
      (hT s).const_sub 1
    change HasDerivAt (fun y ↦ (ε * a / 2) * (1 - T y))
      (-(ε * a / 2) * ((a / 2) * (1 - T s ^ 2))) s
    refine (hsub.const_mul (ε * a / 2)).congr_deriv ?_
    ring
  have hderiv : deriv (auxTanhLinearSol ε a) =
      fun s ↦ -(ε * a / 2) * ((a / 2) * (1 - T s ^ 2)) :=
    funext fun s ↦ (hF1 s).deriv
  have hF2 : HasDerivAt (deriv (auxTanhLinearSol ε a))
      (-(ε * a / 2) * ((a / 2) * -(2 * T ξ * ((a / 2) * (1 - T ξ ^ 2))))) ξ := by
    rw [hderiv]
    have hp := (hT ξ).pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one] at hp
    have hsub : HasDerivAt (fun y ↦ 1 - T y ^ 2) (-(2 * T ξ * ((a / 2) * (1 - T ξ ^ 2)))) ξ :=
      hp.const_sub 1
    exact (hsub.const_mul (a / 2)).const_mul (-(ε * a / 2))
  rw [SatisfiesAuxCubicJacobiODE, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ (n := 1),
    iteratedDeriv_one, hF2.deriv, (hF1 ξ).deriv]
  dsimp only [auxTanhLinearSol, T]
  linear_combination (a ^ 3 * ε / 4) * (1 - Real.tanh (a * ξ / 2)) ^ 3 * hε.symm

/-- Local `C^∞` smoothness of `auxCothLinearSol` away from zeros of `sinh(a ξ / 2)`. -/
theorem contDiffAt_auxCothLinearSol {ε a ξ : ℝ} (hsinh : Real.sinh (a * ξ / 2) ≠ 0) :
    ContDiffAt ℝ ⊤ (auxCothLinearSol ε a) ξ := by
  have hlin : ContDiffAt ℝ ⊤ (fun s : ℝ ↦ a * s / 2) ξ :=
    ((contDiff_const.mul contDiff_id).div_const 2).contDiffAt
  have hcomp := (contDiffAt_coth hsinh).comp ξ hlin
  exact contDiffAt_const.mul (contDiffAt_const.sub hcomp)

/-- `auxCothLinearSol` solves (`eq2:8`) with `c = 2` for `ε ^ 2 = 1` away from zeros of
`sinh(a ξ / 2)`. -/
theorem auxCothLinearSol_satisfiesODE {ε a ξ : ℝ} (hε : ε ^ 2 = 1)
    (hsinh : Real.sinh (a * ξ / 2) ≠ 0) :
    SatisfiesAuxCubicJacobiODE (auxCothLinearSol ε a) a 2 ξ := by
  let C : ℝ → ℝ := fun s ↦ Real.coth (a * s / 2)
  have hC : ∀ s, Real.sinh (a * s / 2) ≠ 0 → HasDerivAt C ((a / 2) * (1 - C s ^ 2)) s := by
    intro s hs
    have hlin : HasDerivAt (fun t : ℝ ↦ a * t / 2) (a / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul a).div_const 2
    refine ((hasDerivAt_coth hs).comp s hlin).congr_deriv ?_
    dsimp only [C]
    ring
  have hfun : auxCothLinearSol ε a = fun y ↦ (ε * a / 2) * (1 - C y) := by
    ext y; rw [auxCothLinearSol_def]
  have hF1 : ∀ s, Real.sinh (a * s / 2) ≠ 0 → HasDerivAt (auxCothLinearSol ε a)
      (-(ε * a / 2) * ((a / 2) * (1 - C s ^ 2))) s := fun s hs ↦ by
    have hsub : HasDerivAt (fun y ↦ 1 - C y) (-((a / 2) * (1 - C s ^ 2))) s :=
      (hC s hs).const_sub 1
    rw [hfun]
    refine (hsub.const_mul (ε * a / 2)).congr_deriv ?_
    ring
  have hev_sinh : ∀ᶠ s in 𝓝 ξ, Real.sinh (a * s / 2) ≠ 0 := by
    have hcont : Continuous (fun s : ℝ ↦ Real.sinh (a * s / 2)) :=
      Real.continuous_sinh.comp ((continuous_const.mul continuous_id).div_const 2)
    exact hcont.continuousAt.eventually_ne hsinh
  have hderiv_ev : deriv (auxCothLinearSol ε a) =ᶠ[𝓝 ξ]
      fun s ↦ -(ε * a / 2) * ((a / 2) * (1 - C s ^ 2)) := by
    filter_upwards [hev_sinh] with s hs using (hF1 s hs).deriv
  have hF2 : HasDerivAt
      (fun s ↦ -(ε * a / 2) * ((a / 2) * (1 - C s ^ 2)))
      (-(ε * a / 2) * ((a / 2) * -(2 * C ξ * ((a / 2) * (1 - C ξ ^ 2))))) ξ := by
    have hp := (hC ξ hsinh).pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one] at hp
    have hsub : HasDerivAt (fun y ↦ 1 - C y ^ 2) (-(2 * C ξ * ((a / 2) * (1 - C ξ ^ 2)))) ξ :=
      hp.const_sub 1
    exact (hsub.const_mul (a / 2)).const_mul (-(ε * a / 2))
  rw [SatisfiesAuxCubicJacobiODE, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ (n := 1),
    iteratedDeriv_one, hderiv_ev.deriv_eq, hF2.deriv, (hF1 ξ hsinh).deriv]
  dsimp only [auxCothLinearSol, C]
  linear_combination (a ^ 3 * ε / 4) * (1 - Real.coth (a * ξ / 2)) ^ 3 * hε.symm

/-- Global `C^∞` smoothness of `auxJacobiCnSol` on `ℝ`. -/
theorem contDiff_auxJacobiCnSol (ε a c₃ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (auxJacobiCnSol ε a c₃) := by
  have hw := TauCeti.Real.contDiff_jacobiCn lemniscatic_modulus_sq_lt_one
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ √2 * Real.exp (-a * s) + c₃) :=
    ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).add
      contDiff_const).of_le le_top
  have hpre : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ ε * a * Real.exp (-a * s)) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).of_le le_top
  exact hpre.mul (hw.comp harg)

/-- `auxJacobiCnSol` solves (`eq2:8`) with `c = -2` for `ε ^ 2 = 1` everywhere on `ℝ`. -/
theorem auxJacobiCnSol_satisfiesODE {ε a c₃ : ℝ} (hε : ε ^ 2 = 1) (ξ : ℝ) :
    SatisfiesAuxCubicJacobiODE (auxJacobiCnSol ε a c₃) a (-2) ξ := by
  by_cases ha : a = 0
  · subst ha
    have hzero : auxJacobiCnSol ε 0 c₃ = fun _ ↦ (0 : ℝ) := by
      ext s
      simp [auxJacobiCnSol]
    rw [SatisfiesAuxCubicJacobiODE, hzero, iteratedDeriv_const]
    simp
  · have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
    have hw3 :
        ContDiffAt ℝ 3 (TauCeti.Real.jacobiCn (√2 / 2)) (√2 * Real.exp (-a * ξ) + c₃) :=
      ((TauCeti.Real.contDiff_jacobiCn lemniscatic_modulus_sq_lt_one).contDiffAt).of_le (by simp)
    have hwode : iteratedDeriv 2 (TauCeti.Real.jacobiCn (√2 / 2)) (√2 * Real.exp (-a * ξ) + c₃) =
        (-1) * TauCeti.Real.jacobiCn (√2 / 2) (√2 * Real.exp (-a * ξ) + c₃) ^ 3 := by
      rw [neg_one_mul]
      exact TauCeti.Real.iteratedDeriv_two_jacobiCn_lemniscatic _
    have hgen := exp_modulated_cubic_ode (α₀ := ε * a) (β₀ := √2) (c₀ := c₃) (a := a) (κ := -1)
      (mul_ne_zero hε0 ha) hw3 hwode
    have hcoeff : a ^ 2 * (√2) ^ 2 * (-1) / (ε * a) ^ 2 = -2 := by
      rw [Real.sq_sqrt zero_le_two]
      calc
        a ^ 2 * 2 * (-1) / (ε * a) ^ 2 = -(2 * a ^ 2) / (ε ^ 2 * a ^ 2) := by ring
        _ = -(2 * a ^ 2) / (1 * a ^ 2) := by rw [hε]
        _ = -2 := by field_simp [ha]
    rw [hcoeff] at hgen
    exact hgen

/-- Global `C^∞` smoothness of `auxJacobiSdSol` on `ℝ`. -/
theorem contDiff_auxJacobiSdSol (ε a c₃ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (auxJacobiSdSol ε a c₃) := by
  have hw := TauCeti.Real.contDiff_jacobiSd lemniscatic_modulus_sq_lt_one
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ √2 * Real.exp (-a * s) + c₃) :=
    ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).add
      contDiff_const).of_le le_top
  have hpre : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (√2 / 2) * ε * a * Real.exp (-a * s)) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).of_le le_top
  exact hpre.mul (hw.comp harg)

/-- `auxJacobiSdSol` solves (`eq2:8`) with `c = -2` for `ε ^ 2 = 1` everywhere on `ℝ`. -/
theorem auxJacobiSdSol_satisfiesODE {ε a c₃ : ℝ} (hε : ε ^ 2 = 1) (ξ : ℝ) :
    SatisfiesAuxCubicJacobiODE (auxJacobiSdSol ε a c₃) a (-2) ξ := by
  by_cases ha : a = 0
  · subst ha
    have hzero : auxJacobiSdSol ε 0 c₃ = fun _ ↦ (0 : ℝ) := by
      ext s
      simp [auxJacobiSdSol]
    rw [SatisfiesAuxCubicJacobiODE, hzero, iteratedDeriv_const]
    simp
  · have hε0 : ε ≠ 0 := by intro h; rw [h] at hε; norm_num at hε
    have hα₀ : (√2 / 2) * ε * a ≠ 0 := by
      have hs : (√2 / 2 : ℝ) ≠ 0 := by positivity
      exact mul_ne_zero (mul_ne_zero hs hε0) ha
    have hw3 :
        ContDiffAt ℝ 3 (TauCeti.Real.jacobiSd (√2 / 2)) (√2 * Real.exp (-a * ξ) + c₃) :=
      ((TauCeti.Real.contDiff_jacobiSd lemniscatic_modulus_sq_lt_one).contDiffAt).of_le (by simp)
    have hwode : iteratedDeriv 2 (TauCeti.Real.jacobiSd (√2 / 2)) (√2 * Real.exp (-a * ξ) + c₃) =
        (-(1 / 2)) * TauCeti.Real.jacobiSd (√2 / 2) (√2 * Real.exp (-a * ξ) + c₃) ^ 3 :=
      TauCeti.Real.iteratedDeriv_two_jacobiSd_lemniscatic _
    have hgen := exp_modulated_cubic_ode (α₀ := (√2 / 2) * ε * a) (β₀ := √2) (c₀ := c₃)
      (a := a) (κ := -(1 / 2)) hα₀ hw3 hwode
    have hcoeff : a ^ 2 * (√2) ^ 2 * (-(1 / 2)) / ((√2 / 2) * ε * a) ^ 2 = -2 := by
      have hsq : ((√2 / 2) * ε * a) ^ 2 = (1 / 2) * ε ^ 2 * a ^ 2 := by
        calc
          ((√2 / 2) * ε * a) ^ 2 = ((√2) ^ 2 / 4) * ε ^ 2 * a ^ 2 := by ring
          _ = (2 / 4) * ε ^ 2 * a ^ 2 := by rw [Real.sq_sqrt zero_le_two]
          _ = (1 / 2) * ε ^ 2 * a ^ 2 := by norm_num
      rw [Real.sq_sqrt zero_le_two, hsq, hε]
      field_simp [ha]
    rw [hcoeff] at hgen
    exact hgen

/-! ### Step 3 higher-derivative expansions and algebraic coefficient reductions -/

private lemma hasDerivAt_iteratedDeriv_two_of_contDiffAt_three {f : ℝ → ℝ} {ξ : ℝ}
    (hf : ContDiffAt ℝ 3 f ξ) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f ξ) ξ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ (n := 2)]
  have hd : DifferentiableAt ℝ (iteratedDeriv 2 f) ξ := by
    rw [← differentiableWithinAt_univ, ← iteratedDerivWithin_univ]
    exact (contDiffWithinAt_univ.mpr hf).differentiableWithinAt_iteratedDerivWithin
      (by norm_num) (by simp [uniqueDiffOn_univ])
  exact hd.hasDerivAt

/-- Third derivative along a local `C^3` solution of (`eq2:5`):
`F''' = 2 b F F' + 5 a b F² - 30 a³ F + 19 a² F'`. -/
theorem iteratedDeriv_three_of_auxRiccatiWeierstrass {F : ℝ → ℝ} {a b ξ : ℝ}
    (hf : ContDiffAt ℝ 3 F ξ) (hode : ∀ᶠ s in 𝓝 ξ, SatisfiesAuxRiccatiWeierstrassODE F a b s) :
    iteratedDeriv 3 F ξ =
      2 * b * F ξ * deriv F ξ + 5 * a * b * F ξ ^ 2 -
        30 * a ^ 3 * F ξ + 19 * a ^ 2 * deriv F ξ := by
  have hd1 : HasDerivAt F (deriv F ξ) ξ := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (deriv F) (iteratedDeriv 2 F ξ) ξ :=
    hasDerivAt_iteratedDeriv_of_contDiffAt_three hf
  have hrhs : HasDerivAt (fun s ↦ b * F s ^ 2 - 6 * a ^ 2 * F s + 5 * a * deriv F s)
      (b * (2 * F ξ * deriv F ξ) - 6 * a ^ 2 * deriv F ξ + 5 * a * iteratedDeriv 2 F ξ) ξ := by
    have hp := hd1.pow 2
    simp only [Nat.cast_ofNat, Nat.reduceSubDiff, pow_one] at hp
    exact ((hp.const_mul b).sub (hd1.const_mul (6 * a ^ 2))).add (hd2.const_mul (5 * a))
  have h2eq : iteratedDeriv 2 F =ᶠ[𝓝 ξ]
      fun s ↦ b * F s ^ 2 - 6 * a ^ 2 * F s + 5 * a * deriv F s := hode
  have h3 := (hasDerivAt_iteratedDeriv_two_of_contDiffAt_three hf).congr_of_eventuallyEq h2eq.symm
  rw [h3.unique hrhs, hode.self_of_nhds]
  ring

/-- Third derivative along a local `C^3` solution of (`eq2:8`):
`F''' = 3 c F² F' - 3 a c F³ + 6 a³ F + 7 a² F'`. -/
theorem iteratedDeriv_three_of_auxCubicJacobi {F : ℝ → ℝ} {a c ξ : ℝ}
    (hf : ContDiffAt ℝ 3 F ξ) (hode : ∀ᶠ s in 𝓝 ξ, SatisfiesAuxCubicJacobiODE F a c s) :
    iteratedDeriv 3 F ξ =
      3 * c * F ξ ^ 2 * deriv F ξ - 3 * a * c * F ξ ^ 3 +
        6 * a ^ 3 * F ξ + 7 * a ^ 2 * deriv F ξ := by
  have hd1 : HasDerivAt F (deriv F ξ) ξ := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : HasDerivAt (deriv F) (iteratedDeriv 2 F ξ) ξ :=
    hasDerivAt_iteratedDeriv_of_contDiffAt_three hf
  have hrhs : HasDerivAt (fun s ↦ c * F s ^ 3 - 2 * a ^ 2 * F s - 3 * a * deriv F s)
      (c * (3 * F ξ ^ 2 * deriv F ξ) - 2 * a ^ 2 * deriv F ξ - 3 * a * iteratedDeriv 2 F ξ) ξ := by
    have hp := hd1.pow 3
    simp only [Nat.cast_ofNat] at hp
    exact ((hp.const_mul c).sub (hd1.const_mul (2 * a ^ 2))).sub (hd2.const_mul (3 * a))
  have h2eq : iteratedDeriv 2 F =ᶠ[𝓝 ξ]
      fun s ↦ c * F s ^ 3 - 2 * a ^ 2 * F s - 3 * a * deriv F s := hode
  have h3 := (hasDerivAt_iteratedDeriv_two_of_contDiffAt_three hf).congr_of_eventuallyEq h2eq.symm
  rw [h3.unique hrhs, hode.self_of_nhds]
  ring

/-- Derivatives of `U(ξ) = a₀ + a₁ F(ξ)` (`eq2:4`). -/
theorem deriv_affine_ansatz (a₀ a₁ : ℝ) (F : ℝ → ℝ) (ξ : ℝ) :
    deriv (fun s ↦ a₀ + a₁ * F s) ξ = a₁ * deriv F ξ ∧
    iteratedDeriv 2 (fun s ↦ a₀ + a₁ * F s) ξ = a₁ * iteratedDeriv 2 F ξ ∧
    iteratedDeriv 3 (fun s ↦ a₀ + a₁ * F s) ξ = a₁ * iteratedDeriv 3 F ξ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_const_add, deriv_const_mul_field]
  · rw [iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field]
  · rw [iteratedDeriv_const_add (by omega), iteratedDeriv_const_mul_field]

private lemma deriv_linear_ansatz (a₁ : ℝ) (F : ℝ → ℝ) (ξ : ℝ) :
    deriv (fun s ↦ a₁ * F s) ξ = a₁ * deriv F ξ ∧
    iteratedDeriv 2 (fun s ↦ a₁ * F s) ξ = a₁ * iteratedDeriv 2 F ξ ∧
    iteratedDeriv 3 (fun s ↦ a₁ * F s) ξ = a₁ * iteratedDeriv 3 F ξ := by
  simp

/-- Step 3 algebraic coefficient expansion for third-order Burgers-type equations
`c₁ U' + c₂ U U' + c₃ U'' + c₄ U'''` under the affine ansatz `U = a₀ + a₁ F` (`eq2:4`, `eq2:5`). -/
theorem affine_ansatz_third_order_reduction {F : ℝ → ℝ} {a b a₀ a₁ c₁ c₂ c₃ c₄ ξ : ℝ}
    (hf : ContDiffAt ℝ 3 F ξ) (hode : ∀ᶠ s in 𝓝 ξ, SatisfiesAuxRiccatiWeierstrassODE F a b s) :
    let U : ℝ → ℝ := fun s ↦ a₀ + a₁ * F s
    c₁ * deriv U ξ + c₂ * U ξ * deriv U ξ + c₃ * iteratedDeriv 2 U ξ + c₄ * iteratedDeriv 3 U ξ =
      (2 * b * c₄ * a₁ + c₂ * a₁ ^ 2) * (F ξ * deriv F ξ) +
      (-30 * a ^ 3 * c₄ * a₁ - 6 * a ^ 2 * c₃ * a₁) * F ξ +
      (5 * a * b * c₄ * a₁ + b * c₃ * a₁) * F ξ ^ 2 +
      (19 * a ^ 2 * c₄ * a₁ + 5 * a * c₃ * a₁ + c₂ * a₀ * a₁ + c₁ * a₁) * deriv F ξ := by
  intro U
  obtain ⟨h1, h2, h3⟩ := deriv_affine_ansatz a₀ a₁ F ξ
  have hF2 : iteratedDeriv 2 F ξ = b * F ξ ^ 2 - 6 * a ^ 2 * F ξ + 5 * a * deriv F ξ :=
    hode.self_of_nhds
  have hF3 := iteratedDeriv_three_of_auxRiccatiWeierstrass hf hode
  dsimp only [U]
  rw [h1, h2, h3, hF2, hF3]
  ring

/-- Step 3 algebraic coefficient expansion for the reaction--diffusion equation
`ω U' - U'' - 6 U (1 - U)` under the affine ansatz `U = a₀ + a₁ F` (`eq2:4`, `eq2:5`). -/
theorem affine_ansatz_second_order_reaction_reduction {F : ℝ → ℝ} {a b a₀ a₁ ω ξ : ℝ}
    (hode : SatisfiesAuxRiccatiWeierstrassODE F a b ξ) :
    let U : ℝ → ℝ := fun s ↦ a₀ + a₁ * F s
    ω * deriv U ξ - iteratedDeriv 2 U ξ - 6 * U ξ * (1 - U ξ) =
      (6 * a₀ ^ 2 - 6 * a₀) +
      (6 * a₁ ^ 2 - a₁ * b) * F ξ ^ 2 +
      (-5 * a * a₁ + a₁ * ω) * deriv F ξ +
      (6 * a ^ 2 * a₁ + 12 * a₀ * a₁ - 6 * a₁) * F ξ := by
  intro U
  obtain ⟨h1, h2, _⟩ := deriv_affine_ansatz a₀ a₁ F ξ
  have hF2 : iteratedDeriv 2 F ξ = b * F ξ ^ 2 - 6 * a ^ 2 * F ξ + 5 * a * deriv F ξ := hode
  dsimp only [U]
  rw [h1, h2, hF2]
  ring

/-- Step 3 algebraic coefficient expansion for third-order mKdV--Burgers-type equations
`ω U' + λ U² U' + r U'' + s U'''` under the linear ansatz `U = a₁ F` (`eq2:7`, `eq2:8`). -/
theorem linear_ansatz_third_order_reduction {F : ℝ → ℝ} {a c a₁ ω lam r s ξ : ℝ}
    (hf : ContDiffAt ℝ 3 F ξ) (hode : ∀ᶠ s in 𝓝 ξ, SatisfiesAuxCubicJacobiODE F a c s) :
    let U : ℝ → ℝ := fun t ↦ a₁ * F t
    ω * deriv U ξ + lam * U ξ ^ 2 * deriv U ξ + r * iteratedDeriv 2 U ξ + s * iteratedDeriv 3 U ξ =
      (6 * a ^ 3 * s * a₁ - 2 * a ^ 2 * r * a₁) * F ξ +
      (lam * a₁ ^ 3 + 3 * c * s * a₁) * (F ξ ^ 2 * deriv F ξ) +
      (-3 * a * c * s * a₁ + c * r * a₁) * F ξ ^ 3 +
      (7 * a ^ 2 * s * a₁ - 3 * a * r * a₁ + ω * a₁) * deriv F ξ := by
  intro U
  obtain ⟨h1, h2, h3⟩ := deriv_linear_ansatz a₁ F ξ
  have hF2 : iteratedDeriv 2 F ξ = c * F ξ ^ 3 - 2 * a ^ 2 * F ξ - 3 * a * deriv F ξ :=
    hode.self_of_nhds
  have hF3 := iteratedDeriv_three_of_auxCubicJacobi hf hode
  dsimp only [U]
  rw [h1, h2, h3, hF2, hF3]
  ring

/-- Step 3 algebraic coefficient expansion for second-order cubic equations
`A₂ U'' + A₁ U' + B₁ U + B₃ U³` under the linear ansatz `U = a₁ F` (`eq2:7`, `eq2:8`). -/
theorem linear_ansatz_second_order_cubic_reduction {F : ℝ → ℝ} {a c a₁ A₂ A₁ B₁ B₃ ξ : ℝ}
    (hode : SatisfiesAuxCubicJacobiODE F a c ξ) :
    let U : ℝ → ℝ := fun t ↦ a₁ * F t
    A₂ * iteratedDeriv 2 U ξ + A₁ * deriv U ξ + B₁ * U ξ + B₃ * U ξ ^ 3 =
      (-3 * a * A₂ * a₁ + A₁ * a₁) * deriv F ξ +
      (-2 * a ^ 2 * A₂ * a₁ + B₁ * a₁) * F ξ +
      (B₃ * a₁ ^ 3 + c * A₂ * a₁) * F ξ ^ 3 := by
  intro U
  obtain ⟨h1, h2, _⟩ := deriv_linear_ansatz a₁ F ξ
  have hF2 : iteratedDeriv 2 F ξ = c * F ξ ^ 3 - 2 * a ^ 2 * F ξ - 3 * a * deriv F ξ := hode
  dsimp only [U]
  rw [h1, h2, hF2]
  ring

end Papers.arxiv_2011_05635
