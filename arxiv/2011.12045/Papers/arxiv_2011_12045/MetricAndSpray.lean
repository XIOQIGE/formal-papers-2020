module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Anjali Shriwastawa,
   Bankteshwar Tiwari, "On equivalence of two non-Riemannian curvatures in warped product
   Finsler metrics", arXiv:2011.12045, https://arxiv.org/abs/2011.12045. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.AlphaBeta
public import PaperLib.Geometry.Finsler.Cartan
public import PaperLib.Geometry.Finsler.SCurvature

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Warped Product Finsler Metrics, Auxiliary Profiles, and Velocity Derivatives

Coordinate splitting on `M = I × M̄` modeled on `EuclideanSpace ℝ (Fin (m + 1))`
(`n = m + 1`), warped product Finsler metrics `F = ᾱ φ(r, s) = ᾱ √(w(r, s))` with
`s = v¹ / ᾱ`, profile auxiliary functions (`χ`, `χ_s`, `Λ`, `U`, `V`, `W`, `X`, `Φ`, `Ψ`),
and first and second velocity derivatives of `ᾱ` and `s`.

## Main declarations

- **Coordinate splitting & metrics**: `headCoord`, `tailVec`, `joinVec`, `tailVecCLM`,
  `joinVecCLM`, `baseAlpha`, `warpedRatio`, `warpedFinslerOfPhi`, `warpedFinslerOfW`,
  `warpedFinslerOfW_eq_warpedFinslerOfPhi`, `halfSq_warpedFinslerOfW`.
- **Profile auxiliary functions**: `warpedChi`, `warpedChiS`, `warpedLambda`, `warpedU`,
  `warpedV`, `warpedW`, `warpedX`, `warpedPhi`, `warpedPsi`,
  `warpedChi_sub_mul_warpedChiS`, `wss_mul_warpedChi_sub_sq_warpedChiS`, `warpedW_add_warpedX`,
  `warpedChi_sq`, `warpedLambda_sq`, `det_prefactor_sq`.
- **Velocity derivatives of `ᾱ` and `s`**: `fderiv_sq_baseAlpha_single`, `fderiv_baseAlpha_vel`,
  `fderiv_baseAlpha_vel_self`, `fderiv_baseAlpha_single_zero`, `fderiv_baseAlpha_single_succ`,
  `fderiv2_baseAlpha_vel`, `fderiv2_baseAlpha_single_zero`, `fderiv2_baseAlpha_single_succ_succ`,
  `fderiv_warpedRatio_vel`, `fderiv_warpedRatio_single_zero`, `fderiv_warpedRatio_single_succ`,
  `sum_succ_fderiv_warpedRatio_mul_coord`, `fderiv2_warpedRatio_vel`,
  `fderiv2_warpedRatio_single_zero_zero`, `fderiv2_warpedRatio_single_zero_succ`,
  `fderiv2_warpedRatio_single_succ_zero`, `fderiv2_warpedRatio_single_succ_succ`.

## Source correspondence

- `main.tex` (`arXiv:2011.12045`):
  - Equations `\eqref{eqn2}` and `\eqref{eqn1}`: `warpedFinslerOfW`, `warpedFinslerOfPhi`.
  - Section 2 Lemma (`\eqref{eqn10.0}` and line 116): `warpedU`, `warpedV`, `warpedW`, `warpedX`,
    `warpedPhi`, `warpedPsi`.
  - Equations `\eqref{eqn11}`, `\eqref{eqn11.0}`, and `\eqref{eqn12}`: `fderiv_sq_baseAlpha_single`,
    `fderiv_baseAlpha_single_zero`, `fderiv_baseAlpha_single_succ`,
    `fderiv_warpedRatio_single_zero`, `fderiv_warpedRatio_single_succ`,
    `sum_succ_fderiv_warpedRatio_mul_coord`, `fderiv2_baseAlpha_single_zero`,
    `fderiv2_baseAlpha_single_succ_succ`, `fderiv2_warpedRatio_single_zero_zero`,
    `fderiv2_warpedRatio_single_zero_succ`, `fderiv2_warpedRatio_single_succ_succ`.

## Formalization notes

- In Section 2, line 116 of `main.tex`, `X = 2 w_s χ_s / (χ Λ)` is the exact Schur-complement
  inverse-metric rank-1 coefficient while `W = 2 / Λ` is a misprint for `W = 2 / χ`; Lean defines
  `warpedW = 2 / Λ` and `warpedX = 2 (w_{ss} - 1) / Λ` so that `W + X = 2 w_{ss} / Λ`.
- In `\eqref{eqn11.0}` (line 169 of `main.tex`), `s_{v^j} v^j = 0` is stated for `j = 2, ..., n`;
  the exact radial sum over `j = 2, ..., n` is `∑_{j=2}^n s_{v^j} v^j = -s`.
  See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Matrix FinslerGeometry
open scoped Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2011_12045

/-! ### 1. Coordinate Splitting and Warped Product Finsler Metrics -/

section CoordinateSplit

variable {m : ℕ}

/-- The base interval coordinate `r = x 0` (or radial velocity `v¹ = y 0`) on `ℝ^{m + 1}`. -/
def headCoord (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ := x 0

/-- Definitional formula for `headCoord`. -/
theorem headCoord_def (x : EuclideanSpace ℝ (Fin (m + 1))) : headCoord x = x 0 := rfl

/-- Evaluation formula for `headCoord`. -/
@[simp, grind =]
theorem headCoord_apply (x : EuclideanSpace ℝ (Fin (m + 1))) : headCoord x = x 0 := rfl

/-- The fiber projection `x̄ = (x 1, ..., x m) ∈ ℝ^m` on `M = I × M̄`. -/
noncomputable def tailVec (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m ↦ x j.succ)

/-- Definitional formula for `tailVec`. -/
theorem tailVec_def (x : EuclideanSpace ℝ (Fin (m + 1))) :
    tailVec x = WithLp.toLp 2 (fun j : Fin m ↦ x j.succ) := rfl

/-- Coordinate access on `tailVec`. -/
@[simp, grind =]
theorem tailVec_apply (x : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    tailVec x j = x j.succ := rfl

/-- Recombine a scalar `r : ℝ` and fiber vector `v : ℝ^m` into `(r, v) ∈ ℝ^{m + 1}`. -/
noncomputable def joinVec (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cases r (fun j ↦ v j))

/-- Definitional formula for `joinVec`. -/
theorem joinVec_def (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    joinVec r v = WithLp.toLp 2 (Fin.cases r (fun j ↦ v j)) := rfl

/-- Zero-index evaluation of `joinVec`. -/
@[simp, grind =]
theorem joinVec_apply_zero (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    joinVec r v 0 = r := rfl

/-- Successor-index evaluation of `joinVec`. -/
@[simp, grind =]
theorem joinVec_apply_succ (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    joinVec r v j.succ = v j := rfl

/-- `tailVec (joinVec r v) = v`. -/
@[simp, grind =]
theorem tailVec_joinVec (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    tailVec (joinVec r v) = v := by
  ext j; simp

/-- `joinVec (x 0) (tailVec x) = x`. -/
@[simp, grind =]
theorem joinVec_headCoord_tailVec (x : EuclideanSpace ℝ (Fin (m + 1))) :
    joinVec (x 0) (tailVec x) = x := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp

/-- `tailVec` is additive. -/
@[simp]
theorem tailVec_add (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    tailVec (x + y) = tailVec x + tailVec y := by
  ext j; simp

/-- `tailVec` is scalar-equivariant. -/
@[simp]
theorem tailVec_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    tailVec (c • x) = c • tailVec x := by
  ext j; simp

/-- `tailVec` vanishes on `EuclideanSpace.single 0 c`. -/
@[simp]
theorem tailVec_single_zero (c : ℝ) :
    tailVec (EuclideanSpace.single (0 : Fin (m + 1)) c) = 0 := by
  ext j; simp [EuclideanSpace.single]

/-- `tailVec` maps `EuclideanSpace.single j.succ c` to `EuclideanSpace.single j c`. -/
@[simp]
theorem tailVec_single_succ (j : Fin m) (c : ℝ) :
    tailVec (EuclideanSpace.single j.succ c) = EuclideanSpace.single j c := by
  ext k; simp [EuclideanSpace.single]

/-- `tailVec` as a continuous `ℝ`-linear map `ℝ^{m + 1} →L[ℝ] ℝ^m`. -/
noncomputable def tailVecCLM : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := tailVec
      map_add' := tailVec_add
      map_smul' := fun c x ↦ tailVec_smul c x }

/-- Evaluation of `tailVecCLM`. -/
@[simp, grind =]
theorem tailVecCLM_apply (x : EuclideanSpace ℝ (Fin (m + 1))) :
    tailVecCLM x = tailVec x := rfl

/-- `joinVec` as a continuous `ℝ`-linear map `ℝ × ℝ^m →L[ℝ] ℝ^{m + 1}`. -/
noncomputable def joinVecCLM :
    (ℝ × EuclideanSpace ℝ (Fin m)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ joinVec p.1 p.2
      map_add' := fun p q ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c p ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }

/-- Evaluation of `joinVecCLM`. -/
@[simp, grind =]
theorem joinVecCLM_apply (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    joinVecCLM p = joinVec p.1 p.2 := rfl

end CoordinateSplit

section WarpedMetricDefs

variable {m : ℕ}

/-- The fiber Riemannian norm `ᾱ(x̄, ȳ) = √(ȳᵀ Ā(x̄) ȳ)` on `(M̄, ᾱ)`. -/
noncomputable def baseAlpha (Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (xbar ybar : EuclideanSpace ℝ (Fin m)) : ℝ :=
  riemannianNorm (Abar xbar) ybar

/-- Definitional formula for `baseAlpha`. -/
theorem baseAlpha_def (Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (xbar ybar : EuclideanSpace ℝ (Fin m)) :
    baseAlpha Abar xbar ybar = riemannianNorm (Abar xbar) ybar := rfl

/-- Evaluation formula for `baseAlpha`. -/
@[simp, grind =]
theorem baseAlpha_apply (Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (xbar ybar : EuclideanSpace ℝ (Fin m)) :
    baseAlpha Abar xbar ybar = riemannianNorm (Abar xbar) ybar := rfl

/-- The warped ratio `s = v¹ / ᾱ(x̄, v̄)` on `M = I × M̄`. -/
noncomputable def warpedRatio (Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  y 0 / baseAlpha Abar (tailVec x) (tailVec y)

/-- Definitional formula for `warpedRatio`. -/
theorem warpedRatio_def (Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    warpedRatio Abar x y = y 0 / baseAlpha Abar (tailVec x) (tailVec y) := rfl

/-- Warped product Finsler metric `F(x, y) = ᾱ(x̄, ȳ) φ(x₀, s)` (`\eqref{eqn1}`), extended
radially along the vertical axis `{y | tailVec y = 0}` by its directional limits
`y₀ · lim_{s → +∞} φ(x₀, s)/s` (`y₀ ≥ 0`) and `(-y₀) · lim_{s → -∞} φ(x₀, s)/(-s)` (`y₀ < 0`). -/
noncomputable def warpedFinslerOfPhi (Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (phi : ℝ → ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if tailVec y = 0 then
    if 0 ≤ y 0 then
      y 0 * Filter.limUnder Filter.atTop (fun s ↦ phi (x 0) s / s)
    else
      (-y 0) * Filter.limUnder Filter.atBot (fun s ↦ phi (x 0) s / (-s))
  else
    baseAlpha Abar (tailVec x) (tailVec y) * phi (x 0) (warpedRatio Abar x y)

/-- Definitional formula for `warpedFinslerOfPhi`. -/
theorem warpedFinslerOfPhi_def (Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (phi : ℝ → ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    warpedFinslerOfPhi Abar phi x y =
      if tailVec y = 0 then
        if 0 ≤ y 0 then
          y 0 * Filter.limUnder Filter.atTop (fun s ↦ phi (x 0) s / s)
        else
          (-y 0) * Filter.limUnder Filter.atBot (fun s ↦ phi (x 0) s / (-s))
      else
        baseAlpha Abar (tailVec x) (tailVec y) * phi (x 0) (warpedRatio Abar x y) := rfl

/-- Evaluation of `warpedFinslerOfPhi` off the vertical axis (`tailVec y ≠ 0`). -/
theorem warpedFinslerOfPhi_of_tailVec_ne_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {phi : ℝ → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin (m + 1))} (hy : tailVec y ≠ 0) :
    warpedFinslerOfPhi Abar phi x y =
      baseAlpha Abar (tailVec x) (tailVec y) * phi (x 0) (warpedRatio Abar x y) := by
  simp only [warpedFinslerOfPhi_def, hy, ↓reduceIte]

/-- Warped product Finsler metric `F(x, y) = ᾱ(x̄, ȳ) √(w(x₀, s))` (`\eqref{eqn2}`), defined as
`warpedFinslerOfPhi Abar (fun r s ↦ Real.sqrt (w r s))`. -/
noncomputable def warpedFinslerOfW (Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (w : ℝ → ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  warpedFinslerOfPhi Abar (fun r s ↦ Real.sqrt (w r s)) x y

/-- Definitional formula for `warpedFinslerOfW`. -/
theorem warpedFinslerOfW_def (Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (w : ℝ → ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    warpedFinslerOfW Abar w x y =
      warpedFinslerOfPhi Abar (fun r s ↦ Real.sqrt (w r s)) x y := rfl

/-- Connection between `warpedFinslerOfW` and `warpedFinslerOfPhi` via `φ(r, s) = √(w(r, s))`. -/
theorem warpedFinslerOfW_eq_warpedFinslerOfPhi
    (Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (w : ℝ → ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin (m + 1))) :
    warpedFinslerOfW Abar w x y =
      warpedFinslerOfPhi Abar (fun r s ↦ Real.sqrt (w r s)) x y := rfl

/-- Evaluation of `warpedFinslerOfW` off the vertical axis (`tailVec y ≠ 0`). -/
theorem warpedFinslerOfW_of_tailVec_ne_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {w : ℝ → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin (m + 1))} (hy : tailVec y ≠ 0) :
    warpedFinslerOfW Abar w x y =
      baseAlpha Abar (tailVec x) (tailVec y) * Real.sqrt (w (x 0) (warpedRatio Abar x y)) :=
  warpedFinslerOfPhi_of_tailVec_ne_zero hy

/-- Squared-energy functional `halfSq` of `warpedFinslerOfW` off the vertical axis when
`0 ≤ w (x 0) s`. -/
theorem halfSq_warpedFinslerOfW {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {w : ℝ → ℝ → ℝ} {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : tailVec y ≠ 0) (hw : 0 ≤ w (x 0) (warpedRatio Abar x y)) :
    halfSq (warpedFinslerOfW Abar w x) y =
      (1 / 2 : ℝ) * (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 *
        w (x 0) (warpedRatio Abar x y) := by
  rw [halfSq_apply, warpedFinslerOfW_of_tailVec_ne_zero hy, mul_pow, Real.sq_sqrt hw]; ring

end WarpedMetricDefs

/-! ### 2. Warped Product Profile Auxiliary Functions (`\eqref{eqn10.0}`–`(116)`) -/

section ProfileAux

/-- `χ(r, s) = 2 w(r, s) - s w_s(r, s)` (Section 2). -/
def warpedChi (w ws : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  2 * w r s - s * ws r s

/-- Definitional formula for `warpedChi`. -/
theorem warpedChi_def (w ws : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedChi w ws r s = 2 * w r s - s * ws r s := rfl

/-- `χ_s(r, s) = w_s(r, s) - s w_{ss}(r, s)` (Section 2). -/
def warpedChiS (ws wss : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  ws r s - s * wss r s

/-- Definitional formula for `warpedChiS`. -/
theorem warpedChiS_def (ws wss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedChiS ws wss r s = ws r s - s * wss r s := rfl

/-- `Λ(r, s) = 2 w(r, s) w_{ss}(r, s) - w_s(r, s)²` (Section 2). -/
def warpedLambda (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  2 * w r s * wss r s - (ws r s) ^ 2

/-- Definitional formula for `warpedLambda`. -/
theorem warpedLambda_def (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedLambda w ws wss r s = 2 * w r s * wss r s - (ws r s) ^ 2 := rfl

/-- `U(r, s) = (2 χ - 2 s χ_s) / Λ` (Section 2, line 116). -/
noncomputable def warpedU (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  (2 * warpedChi w ws r s - 2 * s * warpedChiS ws wss r s) / warpedLambda w ws wss r s

/-- Definitional formula for `warpedU`. -/
theorem warpedU_def (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedU w ws wss r s =
      (2 * warpedChi w ws r s - 2 * s * warpedChiS ws wss r s) / warpedLambda w ws wss r s := rfl

/-- `V(r, s) = -2 χ_s / Λ` (Section 2, line 116). -/
noncomputable def warpedV (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  -(2 * warpedChiS ws wss r s) / warpedLambda w ws wss r s

/-- Definitional formula for `warpedV`. -/
theorem warpedV_def (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedV w ws wss r s = -(2 * warpedChiS ws wss r s) / warpedLambda w ws wss r s := rfl

/-- `W(r, s) = 2 / Λ` (Section 2, line 116). -/
noncomputable def warpedW (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  2 / warpedLambda w ws wss r s

/-- Definitional formula for `warpedW`. -/
theorem warpedW_def (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedW w ws wss r s = 2 / warpedLambda w ws wss r s := rfl

/-- `X(r, s) = 2 (w_{ss} - 1) / Λ` (so that `warpedW + warpedX = 2 w_{ss} / Λ`, matching
`2 / χ + 2 w_s χ_s / (χ Λ)` in Section 2, line 116). -/
noncomputable def warpedX (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  2 * (wss r s - 1) / warpedLambda w ws wss r s

/-- Definitional formula for `warpedX`. -/
theorem warpedX_def (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedX w ws wss r s = 2 * (wss r s - 1) / warpedLambda w ws wss r s := rfl

/-- Identity `W + X = 2 w_{ss} / Λ`. -/
theorem warpedW_add_warpedX (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedW w ws wss r s + warpedX w ws wss r s =
      2 * wss r s / warpedLambda w ws wss r s := by
  simp only [warpedW_def, warpedX_def]; ring

/-- `Φ(r, s) = (1 / 4) * ((w_r - χ_r) U + s χ_r V)` (`\eqref{eqn10.0}`), where
`χ_r = 2 w_r - s w_{rs}` so `w_r - χ_r = s w_{rs} - w_r`. -/
noncomputable def warpedPhi (w ws wss wr wrs : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  let chir := 2 * wr r s - s * wrs r s
  (1 / 4 : ℝ) * ((wr r s - chir) * warpedU w ws wss r s +
    s * chir * warpedV w ws wss r s)

/-- Definitional formula for `warpedPhi`. -/
theorem warpedPhi_def (w ws wss wr wrs : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedPhi w ws wss wr wrs r s =
      let chir := 2 * wr r s - s * wrs r s
      (1 / 4 : ℝ) * ((wr r s - chir) * warpedU w ws wss r s +
        s * chir * warpedV w ws wss r s) := rfl

/-- `Ψ(r, s) = (1 / 4) * ((w_r - χ_r) V + s χ_r (W + X))` (`\eqref{eqn10.0}`), where
`χ_r = 2 w_r - s w_{rs}`. -/
noncomputable def warpedPsi (w ws wss wr wrs : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  let chir := 2 * wr r s - s * wrs r s
  (1 / 4 : ℝ) * ((wr r s - chir) * warpedV w ws wss r s +
    s * chir * (warpedW w ws wss r s + warpedX w ws wss r s))

/-- Definitional formula for `warpedPsi`. -/
theorem warpedPsi_def (w ws wss wr wrs : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedPsi w ws wss wr wrs r s =
      let chir := 2 * wr r s - s * wrs r s
      (1 / 4 : ℝ) * ((wr r s - chir) * warpedV w ws wss r s +
        s * chir * (warpedW w ws wss r s + warpedX w ws wss r s)) := rfl

/-- Exact vertical spray-divergence profile `Q(r, s) = Φ_s(r, s) + (m + 1) Ψ(r, s) - s Ψ_s(r, s)`
in dimension `n = m + 1` (correcting `\eqref{eqn15}`). -/
def warpedSprayDivProfile (m : ℕ) (Phis Psi Psis : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  Phis r s + (m + 1 : ℝ) * Psi r s - s * Psis r s

/-- Definitional formula for `warpedSprayDivProfile`. -/
theorem warpedSprayDivProfile_def (m : ℕ) (Phis Psi Psis : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedSprayDivProfile m Phis Psi Psis r s =
      Phis r s + (m + 1 : ℝ) * Psi r s - s * Psis r s := rfl

/-- First `s`-derivative `Q_s(r, s) = Φ_{ss} + m Ψ_s - s Ψ_{ss}` of `warpedSprayDivProfile`. -/
def warpedSprayDivProfileS (m : ℕ) (Phiss Psis Psiss : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  Phiss r s + (m : ℝ) * Psis r s - s * Psiss r s

/-- Definitional formula for `warpedSprayDivProfileS`. -/
theorem warpedSprayDivProfileS_def (m : ℕ) (Phiss Psis Psiss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedSprayDivProfileS m Phiss Psis Psiss r s =
      Phiss r s + (m : ℝ) * Psis r s - s * Psiss r s := rfl

/-- Second `s`-derivative `Q_{ss}(r, s) = Φ_{sss} + (m - 1) Ψ_{ss} - s Ψ_{sss}` of
`warpedSprayDivProfile`. -/
def warpedSprayDivProfileSS (m : ℕ) (Phisss Psiss Psisss : ℝ → ℝ → ℝ) (r s : ℝ) : ℝ :=
  Phisss r s + ((m : ℝ) - 1) * Psiss r s - s * Psisss r s

/-- Definitional formula for `warpedSprayDivProfileSS`. -/
theorem warpedSprayDivProfileSS_def (m : ℕ) (Phisss Psiss Psisss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedSprayDivProfileSS m Phisss Psiss Psisss r s =
      Phisss r s + ((m : ℝ) - 1) * Psiss r s - s * Psisss r s := rfl

/-- Algebraic expansion of `Q(r, s) - s Q_s(r, s)` in terms of `Φ` and `Ψ`. -/
theorem warpedSprayDivProfile_sub_mul_S (m : ℕ)
    (Phis Phiss Psi Psis Psiss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedSprayDivProfile m Phis Psi Psis r s -
        s * warpedSprayDivProfileS m Phiss Psis Psiss r s =
      (Phis r s - s * Phiss r s) +
        (m + 1 : ℝ) * (Psi r s - s * Psis r s) + s ^ 2 * Psiss r s := by
  simp only [warpedSprayDivProfile_def, warpedSprayDivProfileS_def]; ring

/-- `s`-derivative of `warpedSprayDivProfile`. -/
theorem hasDerivAt_warpedSprayDivProfile (m : ℕ)
    {Phis Phiss Psi Psis Psiss : ℝ → ℝ → ℝ} {r s : ℝ}
    (hPhis : HasDerivAt (Phis r) (Phiss r s) s)
    (hPsi : HasDerivAt (Psi r) (Psis r s) s)
    (hPsis : HasDerivAt (Psis r) (Psiss r s) s) :
    HasDerivAt (warpedSprayDivProfile m Phis Psi Psis r)
      (warpedSprayDivProfileS m Phiss Psis Psiss r s) s := by
  have h1 := (hPhis.add (hPsi.const_mul (m + 1 : ℝ))).sub ((hasDerivAt_id' s).mul hPsis)
  refine h1.congr_deriv ?_
  simp only [warpedSprayDivProfileS_def, one_mul]; ring

/-- `s`-derivative of `warpedSprayDivProfileS`. -/
theorem hasDerivAt_warpedSprayDivProfileS (m : ℕ)
    {Phiss Phisss Psis Psiss Psisss : ℝ → ℝ → ℝ} {r s : ℝ}
    (hPhiss : HasDerivAt (Phiss r) (Phisss r s) s)
    (hPsis : HasDerivAt (Psis r) (Psiss r s) s)
    (hPsiss : HasDerivAt (Psiss r) (Psisss r s) s) :
    HasDerivAt (warpedSprayDivProfileS m Phiss Psis Psiss r)
      (warpedSprayDivProfileSS m Phisss Psiss Psisss r s) s := by
  have h1 := (hPhiss.add (hPsis.const_mul (m : ℝ))).sub ((hasDerivAt_id' s).mul hPsiss)
  refine h1.congr_deriv ?_
  simp only [warpedSprayDivProfileSS_def, one_mul]; ring

/-- Algebraic identity `χ - s χ_s = 2 w - 2 s w_s + s² w_{ss}`. -/
theorem warpedChi_sub_mul_warpedChiS (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedChi w ws r s - s * warpedChiS ws wss r s =
      2 * w r s - 2 * s * ws r s + s ^ 2 * wss r s := by
  simp only [warpedChi_def, warpedChiS_def]; ring

/-- Determinant identity `w_{ss} (χ - s χ_s) - χ_s² = Λ`. -/
theorem wss_mul_warpedChi_sub_sq_warpedChiS (w ws wss : ℝ → ℝ → ℝ) (r s : ℝ) :
    wss r s * (warpedChi w ws r s - s * warpedChiS ws wss r s) -
      (warpedChiS ws wss r s) ^ 2 = warpedLambda w ws wss r s := by
  simp only [warpedChi_def, warpedChiS_def, warpedLambda_def]; ring

/-- Transition from `w = φ²` to `χ = 2 φ (φ - s φ_s)`. -/
theorem warpedChi_sq (phi phis : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedChi (fun r' s' ↦ (phi r' s') ^ 2) (fun r' s' ↦ 2 * phi r' s' * phis r' s') r s =
      2 * phi r s * (phi r s - s * phis r s) := by
  simp only [warpedChi_def]; ring

/-- Transition from `w = φ²` to `Λ = 4 φ³ φ_{ss}`. -/
theorem warpedLambda_sq (phi phis phiss : ℝ → ℝ → ℝ) (r s : ℝ) :
    warpedLambda (fun r' s' ↦ (phi r' s') ^ 2) (fun r' s' ↦ 2 * phi r' s' * phis r' s')
      (fun r' s' ↦ 2 * (phis r' s') ^ 2 + 2 * phi r' s' * phiss r' s') r s =
      4 * (phi r s) ^ 3 * phiss r s := by
  simp only [warpedLambda_def]; ring

/-- Transition between `w`-form and `φ`-form of the fundamental determinant (`\eqref{eqn18.5}`). -/
theorem det_prefactor_sq {m : ℕ} (hm : 1 ≤ m) (phi phis phiss : ℝ → ℝ → ℝ) (r s : ℝ) :
    (1 / 2 ^ (m + 1) : ℝ) *
      (warpedChi (fun r' s' ↦ (phi r' s') ^ 2)
        (fun r' s' ↦ 2 * phi r' s' * phis r' s') r s) ^ (m - 1) *
      warpedLambda (fun r' s' ↦ (phi r' s') ^ 2) (fun r' s' ↦ 2 * phi r' s' * phis r' s')
        (fun r' s' ↦ 2 * (phis r' s') ^ 2 + 2 * phi r' s' * phiss r' s') r s =
      (phi r s) ^ (m + 2) * phiss r s * (phi r s - s * phis r s) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [warpedChi_sq, warpedLambda_sq, mul_pow, mul_pow]
  have hpow : (2 : ℝ) ^ k * (1 / 2 ^ (k + 2) : ℝ) * 4 = 1 := by
    rw [pow_succ', pow_succ']; field_simp; ring
  have hphi : (phi r s) ^ k * (phi r s) ^ 3 = (phi r s) ^ (k + 3) := by ring
  calc
    (1 / 2 ^ (k + 1 + 1) : ℝ) *
        ((2 : ℝ) ^ k * (phi r s) ^ k * (phi r s - s * phis r s) ^ k) *
        (4 * (phi r s) ^ 3 * phiss r s)
      = ((2 : ℝ) ^ k * (1 / 2 ^ (k + 2) : ℝ) * 4) * ((phi r s) ^ k * (phi r s) ^ 3) *
          phiss r s * (phi r s - s * phis r s) ^ k := by ring
    _ = (phi r s) ^ (k + 1 + 2) * phiss r s * (phi r s - s * phis r s) ^ (k + 1 - 1) := by
        rw [hpow, hphi]; simp

end ProfileAux

/-! ### 3. Velocity Derivatives of `ᾱ` and `s` (`\eqref{eqn11}`, `\eqref{eqn11.0}`,
`\eqref{eqn12}`) -/

section VelocityDerivatives

variable {m : ℕ}

private noncomputable def quadBilin (A : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u : EuclideanSpace ℝ (Fin m) ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v : EuclideanSpace ℝ (Fin m) ↦ u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)
            map_add' := fun v₁ v₂ ↦ by
              rw [WithLp.ofLp_add, mulVec_add, dotProduct_add]
            map_smul' := fun c v ↦ by
              rw [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, RingHom.id_apply] }
      map_add' := fun u₁ u₂ ↦ by
        ext v; rw [WithLp.ofLp_add]; exact add_dotProduct (u₁.ofLp) (u₂.ofLp) (A *ᵥ v.ofLp)
      map_smul' := fun c u ↦ by
        ext v; rw [WithLp.ofLp_smul]; exact smul_dotProduct c (u.ofLp) (A *ᵥ v.ofLp) }

private lemma quadBilin_apply (A : Matrix (Fin m) (Fin m) ℝ)
    (u v : EuclideanSpace ℝ (Fin m)) :
    quadBilin A u v = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := rfl

private lemma quadBilin_symm {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (u v : EuclideanSpace ℝ (Fin m)) :
    quadBilin A u v = quadBilin A v u := by
  have hT : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  rw [quadBilin_apply, quadBilin_apply, dotProduct_mulVec, ← vecMul_transpose, hT, dotProduct_comm]

private lemma baseAlpha_pos {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {xbar ybar : EuclideanSpace ℝ (Fin m)} (hA : (Abar xbar).PosDef) (hy : ybar ≠ 0) :
    0 < baseAlpha Abar xbar ybar :=
  riemannianNorm_pos hA hy

private lemma hasFDerivAt_inv' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x) (hfx : f x ≠ 0) :
    HasFDerivAt (fun z ↦ (f z)⁻¹) (-((f x) ^ 2)⁻¹ • f') x :=
  (hasDerivAt_inv hfx).comp_hasFDerivAt x hf

private lemma hasFDerivAt_sq_baseAlpha_vel {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (ybar : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun z ↦ (riemannianNorm A z) ^ 2)
      ((2 : ℝ) • quadBilin A ybar) ybar := by
  have heq : (fun z ↦ (riemannianNorm A z) ^ 2) = fun z ↦ quadBilin A z z :=
    funext fun z ↦ sq_riemannianNorm hA.posSemidef z
  rw [heq]
  have h1 := (quadBilin A).isBoundedBilinearMap.hasFDerivAt (ybar, ybar)
  have h2 := HasFDerivAt.comp
    (g := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦ quadBilin A p.1 p.2)
    (f := fun x : EuclideanSpace ℝ (Fin m) ↦ (x, x))
    ybar h1 ((hasFDerivAt_id ybar).prodMk (hasFDerivAt_id ybar))
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [quadBilin_symm hA, two_mul]

/-- Coordinate derivative `∂(ᾱ²)/∂v^{j+1} = 2 (Ā ȳ)_j` (`\eqref{eqn11}`). -/
theorem fderiv_sq_baseAlpha_single {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    (ybar : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    fderiv ℝ (fun z ↦ (riemannianNorm A z) ^ 2) ybar (EuclideanSpace.single j 1) =
      2 * (A *ᵥ ybar.ofLp) j := by
  rw [(hasFDerivAt_sq_baseAlpha_vel hA ybar).fderiv]
  simp [quadBilin_symm hA ybar, quadBilin_apply, dotProduct, mulVec, EuclideanSpace.single]

private lemma hasFDerivAt_baseAlpha_vel {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {ybar : EuclideanSpace ℝ (Fin m)} (hy : ybar ≠ 0) :
    HasFDerivAt (riemannianNorm A) ((riemannianNorm A ybar)⁻¹ • quadBilin A ybar) ybar := by
  have hα_pos : 0 < riemannianNorm A ybar := riemannianNorm_pos hA hy
  have hsq : ∀ z, riemannianNorm A z = Real.sqrt ((riemannianNorm A z) ^ 2) := fun z ↦
    (Real.sqrt_sq (riemannianNorm_nonneg A z)).symm
  rw [funext hsq]
  have h1 := (hasFDerivAt_sq_baseAlpha_vel hA ybar).sqrt (pow_ne_zero 2 hα_pos.ne')
  rw [Real.sqrt_sq (riemannianNorm_nonneg A ybar)] at h1
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [smul_apply, smul_eq_mul, Real.sqrt_sq (riemannianNorm_nonneg A ybar)]
  field_simp [hα_pos.ne']

/-- Velocity Fréchet derivative `fderiv ℝ (riemannianNorm A) ybar vbar` for `ybar ≠ 0`. -/
theorem fderiv_baseAlpha_vel {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {ybar : EuclideanSpace ℝ (Fin m)} (hy : ybar ≠ 0) (vbar : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (riemannianNorm A) ybar vbar =
      (vbar.ofLp ⬝ᵥ (A *ᵥ ybar.ofLp)) / riemannianNorm A ybar := by
  rw [(hasFDerivAt_baseAlpha_vel hA hy).fderiv]
  simp [quadBilin_symm hA ybar vbar, quadBilin_apply, div_eq_inv_mul]

/-- Radial Euler identity for `riemannianNorm A`: `fderiv ℝ (riemannianNorm A) ybar ybar = ᾱ`. -/
theorem fderiv_baseAlpha_vel_self {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {ybar : EuclideanSpace ℝ (Fin m)} (hy : ybar ≠ 0) :
    fderiv ℝ (riemannianNorm A) ybar ybar = riemannianNorm A ybar := by
  have hα_pos : 0 < riemannianNorm A ybar := riemannianNorm_pos hA hy
  rw [fderiv_baseAlpha_vel hA hy, ← sq_riemannianNorm hA.posSemidef ybar, sq,
    mul_div_cancel_right₀ _ hα_pos.ne']

/-- Second velocity derivative of `ᾱ(x̄, ȳ)` at `ȳ ≠ 0` (`\eqref{eqn12}`). -/
theorem fderiv2_baseAlpha_vel {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {ybar : EuclideanSpace ℝ (Fin m)} (hy : ybar ≠ 0)
    (ubar vbar : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (riemannianNorm A)) ybar ubar vbar =
      ((ubar.ofLp ⬝ᵥ (A *ᵥ vbar.ofLp)) * (riemannianNorm A ybar) ^ 2 -
        (ubar.ofLp ⬝ᵥ (A *ᵥ ybar.ofLp)) * (vbar.ofLp ⬝ᵥ (A *ᵥ ybar.ofLp))) /
        (riemannianNorm A ybar) ^ 3 := by
  have hα_pos : 0 < riemannianNorm A ybar := riemannianNorm_pos hA hy
  have heq : fderiv ℝ (riemannianNorm A) =ᶠ[𝓝 ybar]
      fun z ↦ (riemannianNorm A z)⁻¹ • quadBilin A z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    exact (hasFDerivAt_baseAlpha_vel hA hz).fderiv
  have hd_inv : HasFDerivAt (fun z ↦ (riemannianNorm A z)⁻¹)
      (-((riemannianNorm A ybar) ^ 2)⁻¹ •
        ((riemannianNorm A ybar)⁻¹ • quadBilin A ybar)) ybar :=
    hasFDerivAt_inv' (hasFDerivAt_baseAlpha_vel hA hy) hα_pos.ne'
  have hprod := hd_inv.smul (quadBilin A).hasFDerivAt
  rw [heq.fderiv_eq]
  change fderiv ℝ ((fun z ↦ (riemannianNorm A z)⁻¹) • ⇑(quadBilin A)) ybar ubar vbar = _
  rw [hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    quadBilin_symm hA ybar ubar, quadBilin_symm hA ybar vbar, quadBilin_apply]
  field_simp [hα_pos.ne']; ring

/-- First velocity derivative of `s = y₀ / ᾱ(x̄, ȳ)` at `tailVec y ≠ 0` (`\eqref{eqn11.0}`). -/
theorem fderiv_warpedRatio_vel {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fun z ↦ warpedRatio Abar x z) y u =
      u 0 / baseAlpha Abar (tailVec x) (tailVec y) -
        (warpedRatio Abar x y / (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2) *
          ((tailVec u).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ (tailVec y).ofLp)) := by
  let α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun z ↦ riemannianNorm (Abar (tailVec x)) (tailVec z)
  have hα_pos : 0 < α y := baseAlpha_pos hA hy
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).hasFDerivAt
  have hdα : HasFDerivAt α
      (((α y)⁻¹ • quadBilin (Abar (tailVec x)) (tailVec y)).comp tailVecCLM) y :=
    (hasFDerivAt_baseAlpha_vel hA hy).comp y tailVecCLM.hasFDerivAt
  have hdiv := hd0.mul (hasFDerivAt_inv' hdα hα_pos.ne')
  change fderiv ℝ ((fun z ↦ z 0) * fun z ↦ (α z)⁻¹) y u = _
  rw [hdiv.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, tailVecCLM_apply,
    smul_eq_mul, quadBilin_symm hA (tailVec y) (tailVec u), quadBilin_apply,
    warpedRatio_def, baseAlpha_apply, α]
  change y 0 * (-((riemannianNorm (Abar (tailVec x)) (tailVec y)) ^ 2)⁻¹ *
      ((riemannianNorm (Abar (tailVec x)) (tailVec y))⁻¹ *
        ((tailVec u).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ (tailVec y).ofLp)))) +
      (riemannianNorm (Abar (tailVec x)) (tailVec y))⁻¹ * u 0 = _
  field_simp [hα_pos.ne']; ring

/-- Radial derivative `∂s/∂v¹ = 1 / ᾱ` (`\eqref{eqn11.0}`). -/
theorem fderiv_warpedRatio_single_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) :
    fderiv ℝ (fun z ↦ warpedRatio Abar x z) y (EuclideanSpace.single 0 1) =
      1 / baseAlpha Abar (tailVec x) (tailVec y) := by
  rw [fderiv_warpedRatio_vel hA hy]
  simp [EuclideanSpace.single]

/-- Fiber coordinate derivative `∂s/∂v^{j+1} = -s v_{j+1} / ᾱ²` (`\eqref{eqn11.0}`). -/
theorem fderiv_warpedRatio_single_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) (j : Fin m) :
    fderiv ℝ (fun z ↦ warpedRatio Abar x z) y (EuclideanSpace.single j.succ 1) =
      -(warpedRatio Abar x y * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 := by
  rw [fderiv_warpedRatio_vel hA hy]
  simp [EuclideanSpace.single, dotProduct]; ring

/-- Exact radial fiber contraction `∑_{j=0}^{m-1} (∂s/∂v^{j+1}) v^{j+1} = -s`
(correcting `\eqref{eqn11.0}`). -/
theorem sum_succ_fderiv_warpedRatio_mul_coord
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) :
    ∑ j : Fin m,
      fderiv ℝ (fun z ↦ warpedRatio Abar x z) y (EuclideanSpace.single j.succ 1) * y j.succ =
      -warpedRatio Abar x y := by
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := baseAlpha_pos hA hy
  simp_rw [fderiv_warpedRatio_single_succ hA hy]
  have hsum : ∑ j : Fin m,
      -(warpedRatio Abar x y * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 * y j.succ =
      -(warpedRatio Abar x y / (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2) *
        ((tailVec y).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ (tailVec y).ofLp)) := by
    simp only [dotProduct, tailVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, ← sq_riemannianNorm hA.posSemidef (tailVec y), ← baseAlpha_apply]
  field_simp [hα_pos.ne']

/-- Second velocity derivative of `s = y₀ / ᾱ(x̄, ȳ)` at `tailVec y ≠ 0` (`\eqref{eqn12}`). -/
theorem fderiv2_warpedRatio_vel
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) (u v : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fderiv ℝ (fun z ↦ warpedRatio Abar x z)) y u v =
      (3 * warpedRatio Abar x y *
          ((tailVec u).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ (tailVec y).ofLp)) *
          ((tailVec v).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ (tailVec y).ofLp)) -
        warpedRatio Abar x y * (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 *
          ((tailVec u).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ (tailVec v).ofLp)) -
        baseAlpha Abar (tailVec x) (tailVec y) *
          (u 0 * ((tailVec v).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ (tailVec y).ofLp)) +
           v 0 * ((tailVec u).ofLp ⬝ᵥ (Abar (tailVec x) *ᵥ (tailVec y).ofLp)))) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 4 := by
  let A := Abar (tailVec x)
  let α : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ riemannianNorm A (tailVec z)
  have hα_pos : 0 < α y := baseAlpha_pos hA hy
  let L0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin m)) ℝ).flip tailVecCLM).comp
      ((quadBilin A).comp tailVecCLM)
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} :=
    tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have heq : fderiv ℝ (fun z ↦ warpedRatio Abar x z) =ᶠ[𝓝 y]
      fun z ↦ (α z)⁻¹ • L0 - (z 0 * (α z)⁻¹ ^ 3) • B z := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    ext w
    have hαz : 0 < α z := baseAlpha_pos hA hz
    rw [fderiv_warpedRatio_vel hA hz w]
    simp only [sub_apply, smul_apply, smul_eq_mul, L0, B, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, tailVecCLM_apply,
      warpedRatio_def, baseAlpha_apply, α]
    change w 0 / riemannianNorm A (tailVec z) -
      (z 0 / riemannianNorm A (tailVec z) / (riemannianNorm A (tailVec z)) ^ 2) *
        ((tailVec w).ofLp ⬝ᵥ (A *ᵥ (tailVec z).ofLp)) =
      (riemannianNorm A (tailVec z))⁻¹ * w 0 -
        (z 0 * (riemannianNorm A (tailVec z))⁻¹ ^ 3) *
          ((tailVec z).ofLp ⬝ᵥ (A *ᵥ (tailVec w).ofLp))
    rw [← quadBilin_apply A (tailVec z) (tailVec w), quadBilin_symm hA, quadBilin_apply]
    field_simp [hαz.ne']; ring
  have hdα : HasFDerivAt α (((α y)⁻¹ • quadBilin A (tailVec y)).comp tailVecCLM) y :=
    (hasFDerivAt_baseAlpha_vel hA hy).comp y tailVecCLM.hasFDerivAt
  have hd_inv1 : HasFDerivAt (fun z ↦ (α z)⁻¹)
      (-((α y) ^ 2)⁻¹ • (((α y)⁻¹ • quadBilin A (tailVec y)).comp tailVecCLM)) y :=
    hasFDerivAt_inv' hdα hα_pos.ne'
  have hd_inv3 : HasFDerivAt (fun z ↦ (α z)⁻¹ ^ 3)
      (((3 : ℕ) • (α y)⁻¹ ^ 2) • (-((α y) ^ 2)⁻¹ •
        (((α y)⁻¹ • quadBilin A (tailVec y)).comp tailVecCLM))) y :=
    hd_inv1.pow 3
  have hd_num : HasFDerivAt (fun z ↦ z 0 * (α z)⁻¹ ^ 3)
      (y 0 • (((3 : ℕ) • (α y)⁻¹ ^ 2) • (-((α y) ^ 2)⁻¹ •
        (((α y)⁻¹ • quadBilin A (tailVec y)).comp tailVecCLM))) +
        ((α y)⁻¹ ^ 3) • L0) y :=
    L0.hasFDerivAt.mul hd_inv3
  have hd_all := (hd_inv1.smul_const L0).sub (hd_num.smul B.hasFDerivAt)
  rw [heq.fderiv_eq]
  change fderiv ℝ ((fun z ↦ (α z)⁻¹ • L0) - (fun z ↦ z 0 * (α z)⁻¹ ^ 3) • ⇑B) y u v = _
  rw [hd_all.fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, L0, B,
    tailVecCLM_apply, quadBilin_symm hA (tailVec y), quadBilin_apply, warpedRatio_def,
    baseAlpha_apply, α, A]
  change -(riemannianNorm A (tailVec y) ^ 2)⁻¹ *
      ((riemannianNorm A (tailVec y))⁻¹ *
        ((tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec y).ofLp))) * (L0 v) -
    (y 0 * (riemannianNorm A (tailVec y))⁻¹ ^ 3 *
      ((tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec v).ofLp)) +
      (y 0 * (3 * (riemannianNorm A (tailVec y))⁻¹ ^ 2 *
        (-(riemannianNorm A (tailVec y) ^ 2)⁻¹ * ((riemannianNorm A (tailVec y))⁻¹ *
          ((tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec y).ofLp))))) +
        (riemannianNorm A (tailVec y))⁻¹ ^ 3 * (L0 u)) *
      ((tailVec v).ofLp ⬝ᵥ (A *ᵥ (tailVec y).ofLp))) = _
  change -(riemannianNorm A (tailVec y) ^ 2)⁻¹ *
      ((riemannianNorm A (tailVec y))⁻¹ *
        ((tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec y).ofLp))) * v 0 -
    (y 0 * (riemannianNorm A (tailVec y))⁻¹ ^ 3 *
      ((tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec v).ofLp)) +
      (y 0 * (3 * (riemannianNorm A (tailVec y))⁻¹ ^ 2 *
        (-(riemannianNorm A (tailVec y) ^ 2)⁻¹ * ((riemannianNorm A (tailVec y))⁻¹ *
          ((tailVec u).ofLp ⬝ᵥ (A *ᵥ (tailVec y).ofLp))))) +
        (riemannianNorm A (tailVec y))⁻¹ ^ 3 * u 0) *
      ((tailVec v).ofLp ⬝ᵥ (A *ᵥ (tailVec y).ofLp))) = _
  field_simp [hα_pos.ne']; ring

private lemma contDiffOn_riemannianNorm_compl {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    ContDiffOn ℝ ∞ (riemannianNorm A) ({(0 : EuclideanSpace ℝ (Fin m))}ᶜ) := by
  have hsq : riemannianNorm A = fun v ↦ Real.sqrt (quadBilin A v v) := funext fun v ↦ by
    change riemannianNorm A v = Real.sqrt (v.ofLp ⬝ᵥ (A *ᵥ v.ofLp))
    rw [← sq_riemannianNorm hA.posSemidef v, Real.sqrt_sq (riemannianNorm_nonneg _ v)]
  rw [hsq]
  refine ((quadBilin A).isBoundedBilinearMap.contDiff.comp
    (contDiff_id.prodMk contDiff_id)).contDiffOn.sqrt fun v hv ↦ ?_
  change v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) ≠ 0
  rw [← sq_riemannianNorm hA.posSemidef v]
  exact pow_ne_zero 2 (riemannianNorm_pos hA hv).ne'

/-- Radial first derivative `∂ᾱ/∂v¹ = 0` (`\eqref{eqn11}`). -/
theorem fderiv_baseAlpha_single_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} :
    fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)) y
      (EuclideanSpace.single 0 1) = 0 := by
  let g : EuclideanSpace ℝ (Fin m) → ℝ := riemannianNorm (Abar (tailVec x))
  have heq : (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)) = g ∘ tailVec := rfl
  rw [heq]
  by_cases hd : DifferentiableAt ℝ g (tailVec y)
  · rw [(hd.hasFDerivAt.comp y tailVecCLM.hasFDerivAt).fderiv,
      ContinuousLinearMap.comp_apply, tailVecCLM_apply, tailVec_single_zero, map_zero]
  · have hnd : ¬ DifferentiableAt ℝ (g ∘ tailVec) y := by
      intro hcomp
      let sec : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) :=
        fun v ↦ y + joinVec 0 (v - tailVec y)
      have hsec_at : sec (tailVec y) = y := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [sec]
      have hsec : (g ∘ tailVec) ∘ sec = g := by
        ext v; simp [g, sec]
      have hsec_d : DifferentiableAt ℝ sec (tailVec y) :=
        differentiableAt_const y |>.add
          (joinVecCLM.differentiableAt.comp (tailVec y)
            ((differentiableAt_const (0 : ℝ)).prodMk
              (differentiableAt_id.sub (differentiableAt_const (tailVec y)))))
      have hdiff : DifferentiableAt ℝ ((g ∘ tailVec) ∘ sec) (tailVec y) :=
        (hsec_at ▸ hcomp).comp (tailVec y) hsec_d
      rw [hsec] at hdiff
      exact hd hdiff
    rw [fderiv_zero_of_not_differentiableAt hnd]; rfl

/-- Fiber first derivative `∂ᾱ/∂v^{j+1} = v_{j+1} / ᾱ` (`\eqref{eqn11}`). -/
theorem fderiv_baseAlpha_single_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) (j : Fin m) :
    fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)) y (EuclideanSpace.single j.succ 1) =
      (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j / baseAlpha Abar (tailVec x) (tailVec y) := by
  have hd : HasFDerivAt (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z))
      (((riemannianNorm (Abar (tailVec x)) (tailVec y))⁻¹ •
        quadBilin (Abar (tailVec x)) (tailVec y)).comp tailVecCLM) y :=
    (hasFDerivAt_baseAlpha_vel hA hy).comp y tailVecCLM.hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, tailVecCLM_apply, tailVec_single_succ,
    smul_apply, smul_eq_mul, quadBilin_symm hA (tailVec y), quadBilin_apply, baseAlpha_apply]
  simp [EuclideanSpace.single, dotProduct, div_eq_inv_mul]

/-- Mixed radial-velocity second derivative `∂²ᾱ/(∂v¹∂v^i) = 0` (`\eqref{eqn12}`). -/
theorem fderiv2_baseAlpha_single_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) (u : EuclideanSpace ℝ (Fin (m + 1))) :
    fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z))) y
      (EuclideanSpace.single 0 1) u = 0 := by
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} :=
    tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have heq : (fun z ↦ fderiv ℝ (fun w ↦ baseAlpha Abar (tailVec x) (tailVec w)) z
      (EuclideanSpace.single 0 1)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hy] with z _
    exact fderiv_baseAlpha_single_zero
  have hcomp : ContDiffOn ℝ ∞ (fun w ↦ baseAlpha Abar (tailVec x) (tailVec w))
      {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} :=
    (contDiffOn_riemannianNorm_compl hA).comp tailVecCLM.contDiff.contDiffOn fun _ hz ↦ hz
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun w ↦ baseAlpha Abar (tailVec x) (tailVec w))) y :=
    ((hcomp.fderiv_of_isOpen hopen (m := ∞) (by simp)).contDiffAt
      (hopen.mem_nhds hy)).differentiableAt (by simp)
  have hsymm := ((hcomp.contDiffAt (hopen.mem_nhds hy)).of_le (by simp)).isSymmSndFDerivAt
    (n := 2) (by simp)
  have h1 := DFunLike.congr_fun
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin (m + 1)) 1)).hasFDerivAt.comp
      y hd.hasFDerivAt).fderiv u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h1
  change fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ baseAlpha Abar (tailVec x) (tailVec w)) z
    (EuclideanSpace.single 0 1)) y u = _ at h1
  rw [hsymm.eq, ← h1, heq.fderiv_eq, fderiv_const_apply]; rfl

/-- Fiber second derivative `∂²ᾱ/(∂v^{i+1}∂v^{j+1}) = (ᾱ² Ā_{ij} - v_{i+1} v_{j+1}) / ᾱ³`
(`\eqref{eqn12}`). -/
theorem fderiv2_baseAlpha_single_succ_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) (i j : Fin m) :
    fderiv ℝ (fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z))) y
      (EuclideanSpace.single i.succ 1) (EuclideanSpace.single j.succ 1) =
      ((baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 * Abar (tailVec x) i j -
        (Abar (tailVec x) *ᵥ (tailVec y).ofLp) i * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 3 := by
  let A := Abar (tailVec x)
  have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (m + 1)) | tailVec z ≠ 0} :=
    tailVecCLM.continuous.isOpen_preimage _ isOpen_compl_singleton
  have heq : fderiv ℝ (fun z ↦ baseAlpha Abar (tailVec x) (tailVec z)) =ᶠ[𝓝 y]
      fun z ↦ (fderiv ℝ (riemannianNorm A) (tailVec z)).comp tailVecCLM := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    have hcomp := ((hasFDerivAt_baseAlpha_vel hA hz).comp z tailVecCLM.hasFDerivAt).fderiv
    have hinner := (hasFDerivAt_baseAlpha_vel hA hz).fderiv
    exact hcomp.trans (by rw [hinner])
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ (riemannianNorm A)) (tailVec y) :=
    (((contDiffOn_riemannianNorm_compl hA).fderiv_of_isOpen isOpen_compl_singleton
      (m := ∞) (by simp)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  let compB : (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (m + 1)))
      (EuclideanSpace ℝ (Fin m)) ℝ).flip tailVecCLM
  have hfd := ((compB.hasFDerivAt.comp (tailVec y) hd_fderiv.hasFDerivAt).comp y
    tailVecCLM.hasFDerivAt).fderiv
  rw [heq.fderiv_eq]
  change fderiv ℝ ((compB ∘ fderiv ℝ (riemannianNorm A)) ∘ tailVec) y
    (EuclideanSpace.single i.succ 1) (EuclideanSpace.single j.succ 1) = _
  rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, tailVecCLM_apply, tailVecCLM_apply,
    tailVec_single_succ, tailVec_single_succ,
    fderiv2_baseAlpha_vel hA hy, baseAlpha_apply]
  simp [EuclideanSpace.single, dotProduct, mulVec]; ring

/-- Radial second derivative `∂²s/(∂v¹)² = 0` (`\eqref{eqn12}`). -/
theorem fderiv2_warpedRatio_single_zero_zero
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) :
    fderiv ℝ (fderiv ℝ (fun z ↦ warpedRatio Abar x z)) y
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) = 0 := by
  rw [fderiv2_warpedRatio_vel hA hy]; simp [EuclideanSpace.single]

/-- Mixed second derivative `∂²s/(∂v¹∂v^{j+1}) = -v_{j+1} / ᾱ³` (`\eqref{eqn12}`). -/
theorem fderiv2_warpedRatio_single_zero_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) (j : Fin m) :
    fderiv ℝ (fderiv ℝ (fun z ↦ warpedRatio Abar x z)) y
      (EuclideanSpace.single 0 1) (EuclideanSpace.single j.succ 1) =
      -(Abar (tailVec x) *ᵥ (tailVec y).ofLp) j /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 3 := by
  have hα_pos : 0 < baseAlpha Abar (tailVec x) (tailVec y) := baseAlpha_pos hA hy
  rw [fderiv2_warpedRatio_vel hA hy]
  simp [EuclideanSpace.single, dotProduct]
  field_simp [hα_pos.ne']

/-- Fiber second derivative `∂²s/(∂v^{i+1}∂v^{j+1}) = (3 s v_{i+1} v_{j+1} - s ᾱ² Ā_{ij}) / ᾱ⁴`
(`\eqref{eqn12}`). -/
theorem fderiv2_warpedRatio_single_succ_succ
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {x y : EuclideanSpace ℝ (Fin (m + 1))} (hA : (Abar (tailVec x)).PosDef)
    (hy : tailVec y ≠ 0) (i j : Fin m) :
    fderiv ℝ (fderiv ℝ (fun z ↦ warpedRatio Abar x z)) y
      (EuclideanSpace.single i.succ 1) (EuclideanSpace.single j.succ 1) =
      (3 * warpedRatio Abar x y * (Abar (tailVec x) *ᵥ (tailVec y).ofLp) i *
          (Abar (tailVec x) *ᵥ (tailVec y).ofLp) j -
        warpedRatio Abar x y * (baseAlpha Abar (tailVec x) (tailVec y)) ^ 2 *
          Abar (tailVec x) i j) /
        (baseAlpha Abar (tailVec x) (tailVec y)) ^ 4 := by
  rw [fderiv2_warpedRatio_vel hA hy]
  simp [EuclideanSpace.single, dotProduct, mulVec]

end VelocityDerivatives

end Papers.arxiv_2011_12045
