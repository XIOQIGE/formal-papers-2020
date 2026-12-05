module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Andrea Zanelli, Quoc
   Tran-Dinh, Moritz Diehl, Frank Hutter, "Convergence Analysis of Homotopy-SGD for non-convex
   optimization", arXiv:2011.10298 (v1), https://arxiv.org/abs/2011.10298. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10298.Assumptions
public import PaperLib.Optimization.FirstOrder.ProximalGradient

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Probability.UniformOn

/-!
# Appendix C Remarks and Section 4 Parametric Homotopy Models

Formalizes Appendix C and the parametric homotopy objective
models of Section 4 from *Convergence Analysis of Homotopy-SGD for
non-convex optimization* (`arXiv:2011.10298v1`, `iclr2021_conference.tex`):

1. **Remark C.1 (`\label{app:remark}`, `iclr2021_conference.tex:565-596`)**:
   - Derivation of `IsOptValLipschitz` with $\gamma = \delta + \kappa_1 \kappa_2$ from
     `IsParamLipschitz` and Lipschitz solution tracks (`abs_f_solTrack_sub_le_of_lipschitz`,
     `isOptValLipschitz_of_solTrack_lipschitz`, `solTrack_lipschitz_of_global_lipschitz`).
2. **Remark C.2 (`\label{remark_PL}`, Figure 1, `iclr2021_conference.tex:598-600`)**:
   - Pointwise Polyak–Łojasiewicz (`TauCeti.IsPolyakLojasiewicz`) implies `HasExpectedPL`
     (`hasExpectedPL_of_isPolyakLojasiewicz`), while the converse fails non-vacuously
     (`0 < expectedGap ≤ 10`, failing `IsPolyakLojasiewicz μ'` for every $\mu' \in \mathbb{R}$) on
     a smooth non-convex 1D quartic (`exists_expectedPL_not_isPolyakLojasiewicz`).
3. **Section 4 parametric homotopy models (`iclr2021_conference.tex:375-395`)**:
   - Linear target homotopy (`targetHomotopyLabel`), 1D regression
     objective (`toySquaredLossObj`), and cubic binary
     classification homotopy predictor (`cubicHomotopyPredictor`).

## Main declarations

- `Papers.arxiv_2011_10298.abs_f_solTrack_sub_le_of_lipschitz`,
  `Papers.arxiv_2011_10298.isOptValLipschitz_of_solTrack_lipschitz`,
  `Papers.arxiv_2011_10298.solTrack_lipschitz_of_global_lipschitz`.
- `Papers.arxiv_2011_10298.hasExpectedPL_of_isPolyakLojasiewicz`,
  `Papers.arxiv_2011_10298.exists_expectedPL_not_isPolyakLojasiewicz`.
- `Papers.arxiv_2011_10298.targetHomotopyLabel`,
  `Papers.arxiv_2011_10298.toySquaredLossObj`,
  `Papers.arxiv_2011_10298.cubicHomotopyPredictor`.

## Source correspondence

- `\label{app:remark}`,
  `\label{eq:requirement}` (`iclr2021_conference.tex:565-596`):
  `abs_f_solTrack_sub_le_of_lipschitz`, `isOptValLipschitz_of_solTrack_lipschitz`,
  `solTrack_lipschitz_of_global_lipschitz`.
- `\label{remark_PL}` (`iclr2021_conference.tex:598-600`): `TauCeti.IsPolyakLojasiewicz`,
  `hasExpectedPL_of_isPolyakLojasiewicz`, `exists_expectedPL_not_isPolyakLojasiewicz`.
- `\label{eq:obj_fun_toy_case}`, `\label{eq:homotopy_mapping}`
  (`iclr2021_conference.tex:375-395`): `targetHomotopyLabel`, `toySquaredLossObj`,
  `cubicHomotopyPredictor`.

## Formalization Notes

None in this module. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

/-! ### Appendix C: Additional Remarks -/

section AdditionalRemarks

section LipschitzTrackRemark

variable {E : Type*} {z : ℕ} [SeminormedAddCommGroup E]

/-- **Remark C.1 (`\label{app:remark}`, Equation `\label{eq:requirement}`)**:
if a solution trajectory $w^* : [0, 1]^z \to E$ satisfies
$|f(w^*(\tilde{\lambda}), \hat{\lambda}) - f(w^*(\hat{\lambda}), \hat{\lambda})| \le
\kappa_1 \|w^*(\tilde{\lambda}) - w^*(\hat{\lambda})\|$ and
$\|w^*(\tilde{\lambda}) - w^*(\hat{\lambda})\| \le \kappa_2 \|\tilde{\lambda} - \hat{\lambda}\|$
with $\kappa_1 > 0$, then
$|f(w^*(\tilde{\lambda}), \hat{\lambda}) - f(w^*(\hat{\lambda}), \hat{\lambda})| \le
(\kappa_2 * \kappa_1) \|\tilde{\lambda} - \hat{\lambda}\|$. -/
theorem abs_f_solTrack_sub_le_of_lipschitz
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {wStar : EuclideanSpace ℝ (Fin z) → E}
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁)
    (hreq₁ : ∀ lam₁ ∈ EuclideanSpace.unitCube z, ∀ lam₂ ∈ EuclideanSpace.unitCube z,
      |f (wStar lam₁) lam₂ - f (wStar lam₂) lam₂| ≤ κ₁ * ‖wStar lam₁ - wStar lam₂‖)
    (hreq₂ : ∀ lam₁ ∈ EuclideanSpace.unitCube z, ∀ lam₂ ∈ EuclideanSpace.unitCube z,
      ‖wStar lam₁ - wStar lam₂‖ ≤ κ₂ * ‖lam₁ - lam₂‖)
    {lam₁ lam₂ : EuclideanSpace ℝ (Fin z)}
    (h₁ : lam₁ ∈ EuclideanSpace.unitCube z) (h₂ : lam₂ ∈ EuclideanSpace.unitCube z) :
    |f (wStar lam₁) lam₂ - f (wStar lam₂) lam₂| ≤ (κ₂ * κ₁) * ‖lam₁ - lam₂‖ := by
  calc |f (wStar lam₁) lam₂ - f (wStar lam₂) lam₂|
      ≤ κ₁ * ‖wStar lam₁ - wStar lam₂‖ := hreq₁ lam₁ h₁ lam₂ h₂
    _ ≤ κ₁ * (κ₂ * ‖lam₁ - lam₂‖) := mul_le_mul_of_nonneg_left (hreq₂ lam₁ h₁ lam₂ h₂) hκ₁.le
    _ = (κ₂ * κ₁) * ‖lam₁ - lam₂‖ := by ring

/-- **Remark C.1 (`\label{app:remark}`, `iclr2021_conference.tex:585-592`)**:
when $f^*(\lambda) = f(w^*(\lambda), \lambda)$ along a vector-valued solution trajectory
$w^* : [0, 1]^z \to E$ satisfying Inequalities and with $\kappa_1 > 0$ and $\kappa_2 > 0$,
Assumption 3.2
(`IsParamLipschitz f δ`) implies Assumption 3.3 (`IsOptValLipschitz fStar γ`) with
$\gamma = \delta + \kappa_1 \kappa_2$. -/
theorem isOptValLipschitz_of_solTrack_lipschitz
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {fStar : EuclideanSpace ℝ (Fin z) → ℝ}
    {wStar : EuclideanSpace ℝ (Fin z) → E} {δ κ₁ κ₂ : ℝ}
    (hreg₁ : IsParamLipschitz f δ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hfStar : ∀ lam ∈ EuclideanSpace.unitCube z, fStar lam = f (wStar lam) lam)
    (hreq₁ : ∀ lam₁ ∈ EuclideanSpace.unitCube z, ∀ lam₂ ∈ EuclideanSpace.unitCube z,
      |f (wStar lam₁) lam₂ - f (wStar lam₂) lam₂| ≤ κ₁ * ‖wStar lam₁ - wStar lam₂‖)
    (hreq₂ : ∀ lam₁ ∈ EuclideanSpace.unitCube z, ∀ lam₂ ∈ EuclideanSpace.unitCube z,
      ‖wStar lam₁ - wStar lam₂‖ ≤ κ₂ * ‖lam₁ - lam₂‖) :
    IsOptValLipschitz fStar (δ + κ₁ * κ₂) := by
  have hpos : 0 < δ + κ₁ * κ₂ := add_pos hreg₁.1 (mul_pos hκ₁ hκ₂)
  refine ⟨hpos, fun lam₁ h₁ lam₂ h₂ ↦ ?_⟩
  rw [hfStar lam₁ h₁, hfStar lam₂ h₂]
  have htri : |f (wStar lam₁) lam₁ - f (wStar lam₂) lam₂| ≤
      |f (wStar lam₁) lam₁ - f (wStar lam₁) lam₂| +
        |f (wStar lam₁) lam₂ - f (wStar lam₂) lam₂| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le (f (wStar lam₁) lam₁ - f (wStar lam₁) lam₂)
        (f (wStar lam₁) lam₂ - f (wStar lam₂) lam₂)
  have hterm₁ : |f (wStar lam₁) lam₁ - f (wStar lam₁) lam₂| ≤ δ * ‖lam₁ - lam₂‖ :=
    hreg₁.2 (wStar lam₁) lam₁ h₁ lam₂ h₂
  have hterm₂ : |f (wStar lam₁) lam₂ - f (wStar lam₂) lam₂| ≤ (κ₂ * κ₁) * ‖lam₁ - lam₂‖ :=
    abs_f_solTrack_sub_le_of_lipschitz hκ₁ hreq₁ hreq₂ h₁ h₂
  linarith

/-- **Remark C.1 (`\label{app:remark}`, `iclr2021_conference.tex:594-597`)**:
the global spatial Lipschitz condition
$|f(v, \hat{\lambda}) - f(w, \hat{\lambda})| \le C \|v - w\|$ for all $v, w \in E$ and
$\hat{\lambda} \in [0, 1]^z$ implies Requirement with
$\kappa_1 = C$. -/
theorem solTrack_lipschitz_of_global_lipschitz
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} (wStar : EuclideanSpace ℝ (Fin z) → E) {C : ℝ}
    (hlip : ∀ v w : E, ∀ lam ∈ EuclideanSpace.unitCube z, |f v lam - f w lam| ≤ C * ‖v - w‖) :
    ∀ lam₁ ∈ EuclideanSpace.unitCube z, ∀ lam₂ ∈ EuclideanSpace.unitCube z,
      |f (wStar lam₁) lam₂ - f (wStar lam₂) lam₂| ≤ C * ‖wStar lam₁ - wStar lam₂‖ :=
  fun lam₁ _ lam₂ h₂ ↦ hlip (wStar lam₁) (wStar lam₂) lam₂ h₂

end LipschitzTrackRemark

section PLRemark

variable {Ω E : Type*} {m : MeasurableSpace Ω} {z : ℕ} [SeminormedAddCommGroup E]

/-- **Remark C.2 (`\label{remark_PL}`, forward implication)**:
the classical pointwise Polyak–Łojasiewicz condition (`TauCeti.IsPolyakLojasiewicz`) implies the
expected PL condition (`HasExpectedPL`, Assumption 3.6) for every integrable random vector
$v : \Omega \to E$ and every threshold $B > \frac{\sigma^2}{2\mu}$. -/
theorem hasExpectedPL_of_isPolyakLojasiewicz
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : E → EuclideanSpace ℝ (Fin z) → ℝ} {gradF : E → EuclideanSpace ℝ (Fin z) → E}
    {fStar : EuclideanSpace ℝ (Fin z) → ℝ} {B μ σSq : ℝ} {v : Ω → E}
    {lam : EuclideanSpace ℝ (Fin z)}
    (hpl : TauCeti.IsPolyakLojasiewicz μ (fStar lam) (fun w ↦ f w lam) (fun w ↦ gradF w lam))
    (hB : σSq / (2 * μ) < B)
    (hf_int : Integrable (fun ω ↦ f (v ω) lam) P)
    (hgrad_int : Integrable (fun ω ↦ ‖gradF (v ω) lam‖ ^ 2) P) :
    HasExpectedPL P f gradF fStar B μ σSq v lam := by
  refine ⟨hpl.pos, hB, fun _ ↦ ?_⟩
  have hmono : ∫ ω, 2 * μ * (f (v ω) lam - fStar lam) ∂P ≤ ∫ ω, ‖gradF (v ω) lam‖ ^ 2 ∂P :=
    integral_mono ((hf_int.sub (integrable_const (fStar lam))).const_mul (2 * μ)) hgrad_int
      (fun ω ↦ hpl.two_mul_sub_le_norm_sq (v ω))
  rw [integral_const_mul, integral_sub hf_int (integrable_const (fStar lam)),
    integral_const, probReal_univ, one_smul] at hmono
  exact hmono

end PLRemark

/-- **Remark C.2 (`\label{remark_PL}`, failure of converse, Figure 1)**:
there exists a smooth 1-dimensional objective function $f : \mathbb{R} \to [0, 1]^1 \to \mathbb{R}$
with global minimum value $f^*(\lambda) = 0$ and a non-degenerate random variable $v$ on
$(\mathrm{Bool}, P)$ with positive mass on both points (hitting the non-minimal critical point
$v(\mathrm{false}) = 0$) such that $0 < \phi_v(\lambda) \le 10$ and `HasExpectedPL` holds
non-vacuously with $\mu = 1$, $\sigma^2 = 0$, and $B = 10$, whereas
`TauCeti.IsPolyakLojasiewicz μ'` fails for every $\mu' \in \mathbb{R}$. -/
theorem exists_expectedPL_not_isPolyakLojasiewicz :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradF : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
      (fStar : EuclideanSpace ℝ (Fin 1) → ℝ)
      (v : Bool → ℝ) (lam : EuclideanSpace ℝ (Fin 1)),
      lam ∈ EuclideanSpace.unitCube 1 ∧
      (∀ x : ℝ, HasFDerivAt (fun w ↦ f w lam) (innerSL ℝ (gradF x lam)) x) ∧
      (∀ x : ℝ, fStar lam ≤ f x lam) ∧
      f 1 lam = fStar lam ∧
      0 < P {false} ∧ 0 < P {true} ∧
      0 < expectedGap P f fStar v lam ∧ expectedGap P f fStar v lam ≤ 10 ∧
      HasExpectedPL P f gradF fStar 10 1 0 v lam ∧
      ∀ μ' : ℝ, ¬ TauCeti.IsPolyakLojasiewicz μ' (fStar lam) (fun w ↦ f w lam)
        (fun w ↦ gradF w lam) := by
  let P : Measure Bool := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  have hP : IsProbabilityMeasure P := ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  let f : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun w _ ↦ (w ^ 2 - 1) ^ 2
  let gradF : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun w _ ↦ 4 * w * (w ^ 2 - 1)
  let fStar : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let v : Bool → ℝ := fun b ↦ if b then 2 else 0
  let lam : EuclideanSpace ℝ (Fin 1) := 0
  have hp_real : ∀ b : Bool, P.real {b} = (1 / 2 : ℝ) := fun b ↦ by
    rw [measureReal_def, ProbabilityTheory.uniformOn_univ]
    simp
  have hp_pos : ∀ b : Bool, 0 < P {b} := fun b ↦ by
    rw [ProbabilityTheory.uniformOn_univ]
    simp
  have hgap_val : expectedGap P f fStar v lam = 5 := by
    have hint : ∫ b, f (v b) lam ∂P = ∑ b : Bool, P.real {b} • f (v b) lam :=
      integral_fintype (f := fun b ↦ f (v b) lam) Integrable.of_finite
    rw [expectedGap_apply, hint, Fintype.sum_bool, hp_real true, hp_real false]
    dsimp only [f, fStar, v]
    norm_num [smul_eq_mul]
  have hgrad_val : ∫ b, ‖gradF (v b) lam‖ ^ 2 ∂P = 288 := by
    have hint : ∫ b, ‖gradF (v b) lam‖ ^ 2 ∂P =
        ∑ b : Bool, P.real {b} • ‖gradF (v b) lam‖ ^ 2 :=
      integral_fintype (f := fun b ↦ ‖gradF (v b) lam‖ ^ 2) Integrable.of_finite
    rw [hint, Fintype.sum_bool, hp_real true, hp_real false]
    dsimp only [gradF, v]
    norm_num [smul_eq_mul]
  refine ⟨P, hP, f, gradF, fStar, v, lam, EuclideanSpace.zero_mem_unitCube 1, ?_, ?_, ?_,
    hp_pos false, hp_pos true, by rw [hgap_val]; norm_num, by rw [hgap_val]; norm_num, ?_, ?_⟩
  · intro x
    have hd : HasDerivAt (fun w : ℝ ↦ (w ^ 2 - 1) ^ 2) (4 * x * (x ^ 2 - 1)) x := by
      have h1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 - 1) ((2 : ℕ) * x ^ (2 - 1)) x :=
        (hasDerivAt_pow 2 x).sub_const 1
      have h2 : HasDerivAt (fun w : ℝ ↦ (w ^ 2 - 1) ^ 2)
          ((2 : ℕ) * (x ^ 2 - 1) ^ (2 - 1) * ((2 : ℕ) * x ^ (2 - 1))) x :=
        HasDerivAt.fun_pow h1 2
      convert h2 using 1
      ring
    refine hd.hasFDerivAt.congr_fderiv ?_
    ext
    simp [gradF, mul_comm]
  · intro x
    exact sq_nonneg (x ^ 2 - 1)
  · dsimp only [f, fStar]; norm_num
  · refine ⟨by norm_num, by norm_num, fun _ ↦ ?_⟩
    rw [hgap_val, hgrad_val]
    norm_num
  · intro μ' hpl
    have hpos := hpl.pos
    have h0 := hpl.two_mul_sub_le_norm_sq 0
    dsimp only [f, gradF, fStar] at h0
    norm_num at h0
    linarith

end AdditionalRemarks

/-! ### Section 4: Experimental Homotopy Models -/

section ExperimentalModels

/-- Linear target homotopy mapping $y_{j, \lambda} = \lambda y_j + (1 - \lambda) y_{j, 0}$
from Section 4.1, Equation (7) (`\label{eq:homotopy_mapping}`,
`iclr2021_conference.tex:380-382`). -/
def targetHomotopyLabel (y y₀ lam : ℝ) : ℝ :=
  lam * y + (1 - lam) * y₀

/-- Defining formula for `targetHomotopyLabel`. -/
theorem targetHomotopyLabel_def (y y₀ lam : ℝ) :
    targetHomotopyLabel y y₀ lam = lam * y + (1 - lam) * y₀ := rfl

@[simp, grind =]
theorem targetHomotopyLabel_zero (y y₀ : ℝ) :
    targetHomotopyLabel y y₀ 0 = y₀ := by
  simp [targetHomotopyLabel]

@[simp, grind =]
theorem targetHomotopyLabel_one (y y₀ : ℝ) :
    targetHomotopyLabel y y₀ 1 = y := by
  simp [targetHomotopyLabel]

/-- Exact Lipschitz difference identity for `targetHomotopyLabel`:
$y_{j, \tilde{\lambda}} - y_{j, \hat{\lambda}} =
(\tilde{\lambda} - \hat{\lambda})(y_j - y_{j, 0})$. -/
theorem targetHomotopyLabel_sub (y y₀ lam₁ lam₂ : ℝ) :
    targetHomotopyLabel y y₀ lam₁ - targetHomotopyLabel y y₀ lam₂ =
      (lam₁ - lam₂) * (y - y₀) := by
  dsimp only [targetHomotopyLabel]; ring

/-- Parametric 1-dimensional regression objective
$f(w, \lambda) = \frac{1}{N} \sum_{j=1}^N (y_{j, \lambda} - \sigma(w \cdot x_j))^2$
with activation function $\sigma : \mathbb{R} \to \mathbb{R}$ (Section 4.1, Equation (6),
`iclr2021_conference.tex:375-382`). -/
def toySquaredLossObj {N : ℕ} (act : ℝ → ℝ) (x y y₀ : Fin N → ℝ)
    (w : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, (targetHomotopyLabel (y j) (y₀ j) (lam 0) - act (w * x j)) ^ 2

/-- Defining formula for `toySquaredLossObj`. -/
theorem toySquaredLossObj_def {N : ℕ} (act : ℝ → ℝ) (x y y₀ : Fin N → ℝ)
    (w : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) :
    toySquaredLossObj act x y y₀ w lam =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        (targetHomotopyLabel (y j) (y₀ j) (lam 0) - act (w * x j)) ^ 2 := rfl

/-- `toySquaredLossObj` equals `TauCeti.finiteSumObj` applied to the component squared losses
$w \mapsto (y_{j, \lambda} - \sigma(w \cdot x_j))^2$. -/
theorem toySquaredLossObj_eq_finiteSumObj {N : ℕ} (act : ℝ → ℝ) (x y y₀ : Fin N → ℝ)
    (w : ℝ) (lam : EuclideanSpace ℝ (Fin 1)) :
    toySquaredLossObj act x y y₀ w lam =
      TauCeti.finiteSumObj
        (fun j u ↦ (targetHomotopyLabel (y j) (y₀ j) (lam 0) - act (u * x j)) ^ 2) w := rfl

/-- At $\lambda = 1$, `toySquaredLossObj` recovers the target regression objective
$\frac{1}{N} \sum_{j=1}^N (y_j - \sigma(w \cdot x_j))^2$. -/
@[simp]
theorem toySquaredLossObj_target {N : ℕ} (act : ℝ → ℝ) (x y y₀ : Fin N → ℝ) (w : ℝ) :
    toySquaredLossObj act x y y₀ w (targetParam 1) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (y j - act (w * x j)) ^ 2 := by
  simp [toySquaredLossObj]

/-- At $\lambda = 0$, `toySquaredLossObj` recovers the source regression objective
$\frac{1}{N} \sum_{j=1}^N (y_{j, 0} - \sigma(w \cdot x_j))^2$. -/
@[simp]
theorem toySquaredLossObj_source {N : ℕ} (act : ℝ → ℝ) (x y y₀ : Fin N → ℝ) (w : ℝ) :
    toySquaredLossObj act x y y₀ w 0 =
      (N : ℝ)⁻¹ * ∑ j : Fin N, (y₀ j - act (w * x j)) ^ 2 := by
  simp [toySquaredLossObj]

/-- Cubic binary classification homotopy predictor from Section 4.3, Equation (8)
(`iclr2021_conference.tex:391-395`):
$\lambda (c_1 x_1^3 + c_2 x_2^3 + c_3 x_1^2 + c_4 x_2^2 + c_5 x_1^2 x_2 + c_6 x_1 x_2^2) +
c_7 x_1 + c_8 x_2 + c_9$. -/
def cubicHomotopyPredictor (c : Fin 9 → ℝ) (x₁ x₂ lam : ℝ) : ℝ :=
  lam * (c 0 * x₁ ^ 3 + c 1 * x₂ ^ 3 + c 2 * x₁ ^ 2 + c 3 * x₂ ^ 2 +
    c 4 * x₁ ^ 2 * x₂ + c 5 * x₁ * x₂ ^ 2) +
    c 6 * x₁ + c 7 * x₂ + c 8

/-- Defining formula for `cubicHomotopyPredictor`. -/
theorem cubicHomotopyPredictor_def (c : Fin 9 → ℝ) (x₁ x₂ lam : ℝ) :
    cubicHomotopyPredictor c x₁ x₂ lam =
      lam * (c 0 * x₁ ^ 3 + c 1 * x₂ ^ 3 + c 2 * x₁ ^ 2 + c 3 * x₂ ^ 2 +
        c 4 * x₁ ^ 2 * x₂ + c 5 * x₁ * x₂ ^ 2) +
        c 6 * x₁ + c 7 * x₂ + c 8 := rfl

/-- At $\lambda = 0$, `cubicHomotopyPredictor` reduces to the affine source predictor
$c_7 x_1 + c_8 x_2 + c_9$ (`iclr2021_conference.tex:391-395`). -/
@[simp, grind =]
theorem cubicHomotopyPredictor_zero (c : Fin 9 → ℝ) (x₁ x₂ : ℝ) :
    cubicHomotopyPredictor c x₁ x₂ 0 = c 6 * x₁ + c 7 * x₂ + c 8 := by
  simp [cubicHomotopyPredictor]

/-- At $\lambda = 1$, `cubicHomotopyPredictor` recovers the full cubic target model
(`iclr2021_conference.tex:391-395`). -/
@[simp, grind =]
theorem cubicHomotopyPredictor_one (c : Fin 9 → ℝ) (x₁ x₂ : ℝ) :
    cubicHomotopyPredictor c x₁ x₂ 1 =
      (c 0 * x₁ ^ 3 + c 1 * x₂ ^ 3 + c 2 * x₁ ^ 2 + c 3 * x₂ ^ 2 +
        c 4 * x₁ ^ 2 * x₂ + c 5 * x₁ * x₂ ^ 2) +
        c 6 * x₁ + c 7 * x₂ + c 8 := by
  simp [cubicHomotopyPredictor]

end ExperimentalModels

end Papers.arxiv_2011_10298

end
