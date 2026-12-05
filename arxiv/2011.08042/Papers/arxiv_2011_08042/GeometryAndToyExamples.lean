module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Landro, Ignazio Gallo, Riccardo La
   Grassa, "Mixing ADAM and SGD: a Combined Optimization Method", arXiv:2011.08042 (v1),
   https://arxiv.org/abs/2011.08042. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08042.Algorithms
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometric Explanation and Analytical Toy Surfaces

Formalizes Section 4.4 (*Geometric explanation*, Fig. 2, lines 561–575) and
Section 4.5 (*Toy examples*, Eq. (28), lines 600–645) of
*Mixing ADAM and SGD: a Combined Optimization Method* (`arXiv:2011.08042v1`):

1. **Directional reinforcement and damping (Fig. 2)**:
   In any real inner product space `E` (such as `EuclideanSpace ℝ (Fin n)`), two update vectors
   `w₁, w₂` with positive inner product `⟪w₁, w₂⟫ > 0` satisfy `max ‖w₁‖ ‖w₂‖ < ‖w₁ + w₂‖`,
   whereas opposing updates with `2 ⟪w₁, w₂⟫ < -min (‖w₁‖²) (‖w₂‖²)` satisfy
   `‖w₁ + w₂‖ < max ‖w₁‖ ‖w₂‖`.
2. **Convex learning-rate interpolation**:
   For `λ_s, λ_a > 0` with `λ_s + λ_a = 1`, `η > 0`, and `β₁ ∈ (0, 1)`, the merged MAS step size
   `η_m = λ_s η + λ_a η_a` strictly interpolates between `η` and `η_a = η / (1 - β₁)`.
3. **Analytical toy surfaces (Section 4.5)**:
   - Toy bilinear surface (Eq. (28)): `ℒ_toy(w₁, w₂) = 3 w₁ w₂ - 20`, its exact Fréchet
     derivative, and an explicit non-degenerate `masRollout` trajectory witness at `(4, 4)` with
     strict first-step objective decrease under the paper's hyperparameters.
   - Rosenbrock surface: `f(a, b; x, y) = (a - y)² + b(y - x²)²`, global nonnegativity, exact
     global minimizer locus `x² = a ∧ y = a`, exact Fréchet derivative, and gradient
     `(9600, -1600)` at `(3, 1)` for `a = 1, b = 100`.
   - Nonsmooth L1-weighted surface: `z(x, y) = |x| / 10 + |y|`, global minimizer `(0, 0)`, and
     exact first-quadrant Fréchet derivative `(1/10, 1)`.

## Main declarations

- `Papers.arxiv_2011_08042.norm_add_gt_max_iff`,
  `Papers.arxiv_2011_08042.norm_add_gt_max_of_inner_pos`,
  `Papers.arxiv_2011_08042.norm_smul_add_smul_gt_max_of_inner_pos`,
  `Papers.arxiv_2011_08042.norm_add_lt_max_iff`,
  `Papers.arxiv_2011_08042.norm_add_lt_max_of_inner_lt`: directional amplification and damping
  in inner product spaces (Fig. 2).
- `Papers.arxiv_2011_08042.eta_lt_masLearningRate_lt_etaAdam`: strict convex interpolation of
  `η_m` between `η` and `η_a`.
- `Papers.arxiv_2011_08042.toyBilinearObj`,
  `Papers.arxiv_2011_08042.hasFDerivAt_toyBilinearObj`,
  `Papers.arxiv_2011_08042.toyBilinearMasParams_isAdmissible`,
  `Papers.arxiv_2011_08042.toyBilinear_masRollout_step1`: Toy Example 1 (Eq. (28))
  and non-vacuity witness for `MasHyperparameters.IsAdmissible`.
- `Papers.arxiv_2011_08042.rosenbrockObj`,
  `Papers.arxiv_2011_08042.rosenbrockObj_eq_zero_iff`,
  `Papers.arxiv_2011_08042.hasFDerivAt_rosenbrockObj`,
  `Papers.arxiv_2011_08042.rosenbrockGrad_paper_init`: Toy Example 2 (Rosenbrock function).
- `Papers.arxiv_2011_08042.nonsmoothL1Obj`,
  `Papers.arxiv_2011_08042.nonsmoothL1Obj_eq_zero_iff`,
  `Papers.arxiv_2011_08042.hasFDerivAt_nonsmoothL1Obj_first_quadrant`:
  Toy Example 3 (`|x| / 10 + |y|`).

## Source correspondence

- Fig. 2, Section 4.4 (lines 561–575): `norm_add_gt_max_iff`,
  `norm_add_gt_max_of_inner_pos`, `norm_smul_add_smul_gt_max_of_inner_pos`,
  `norm_add_lt_max_iff`, `norm_add_lt_max_of_inner_lt`, `eta_lt_masLearningRate_lt_etaAdam`.
- Eq. (28), Section 4.5 (lines 605–619): `toyBilinearObj`,
  `hasFDerivAt_toyBilinearObj`, `toyBilinear_masRollout_step1`.
- Eq. (29), Section 4.5 (lines 621–645): `rosenbrockObj`, `rosenbrockObj_eq_zero_iff`,
  `hasFDerivAt_rosenbrockObj`, `rosenbrockGrad_paper_init`, `nonsmoothL1Obj`,
  `nonsmoothL1Obj_eq_zero_iff`, `hasFDerivAt_nonsmoothL1Obj_first_quadrant`.

## Implementation notes

- In Eq. (28) (line 613), the loss is typeset as `∑_{i=0}^1 (p_i - y_i^2)` rather
  than `∑_{i=0}^1 (p_i - y_i)^2`; we formalize the exact expression `∑_{i=0}^1 (p_i - y_i^2)`
  printed in Eq. (28) and record the typographical exponent placement in `README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2011_08042

open scoped RealInnerProductSpace

/-! ### Geometric Vector Combination and Learning-Rate Interpolation (Section 4.4) -/

/-- Exact inner-product characterization of strict norm amplification (Fig. 2):
in any real inner product space `E`, `max ‖w₁‖ ‖w₂‖ < ‖w₁ + w₂‖` holds if and only if
`-min (‖w₁‖ ^ 2) (‖w₂‖ ^ 2) < 2 * ⟪w₁, w₂⟫`. -/
theorem norm_add_gt_max_iff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w₁ w₂ : E) :
    max ‖w₁‖ ‖w₂‖ < ‖w₁ + w₂‖ ↔ -min (‖w₁‖ ^ 2) (‖w₂‖ ^ 2) < 2 * ⟪w₁, w₂⟫ := by
  have hsq : ‖w₁ + w₂‖ ^ 2 = ‖w₁‖ ^ 2 + 2 * ⟪w₁, w₂⟫ + ‖w₂‖ ^ 2 :=
    norm_add_sq_real w₁ w₂
  rcases le_total ‖w₁‖ ‖w₂‖ with hle | hle
  · have hsq_le : ‖w₁‖ ^ 2 ≤ ‖w₂‖ ^ 2 := by nlinarith [norm_nonneg w₁, norm_nonneg w₂]
    rw [max_eq_right hle, min_eq_left hsq_le]
    constructor <;> intro h <;> nlinarith [norm_nonneg w₂, norm_nonneg (w₁ + w₂)]
  · have hsq_le : ‖w₂‖ ^ 2 ≤ ‖w₁‖ ^ 2 := by nlinarith [norm_nonneg w₁, norm_nonneg w₂]
    rw [max_eq_left hle, min_eq_right hsq_le]
    constructor <;> intro h <;> nlinarith [norm_nonneg w₁, norm_nonneg (w₁ + w₂)]

/-- Directional reinforcement (Fig. 2): in any real inner product space `E`, if
`w₁` and `w₂` form an acute angle (`0 < ⟪w₁, w₂⟫`), then the combined displacement `w₁ + w₂`
strictly exceeds `max ‖w₁‖ ‖w₂‖` in norm. -/
theorem norm_add_gt_max_of_inner_pos {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w₁ w₂ : E} (h : 0 < ⟪w₁, w₂⟫) :
    max ‖w₁‖ ‖w₂‖ < ‖w₁ + w₂‖ := by
  rw [norm_add_gt_max_iff]
  have hmin : 0 ≤ min (‖w₁‖ ^ 2) (‖w₂‖ ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  linarith

/-- Weighted directional reinforcement (Fig. 2 caption, Section 4.4): for
strictly positive weights `λ₁, λ₂ > 0` and acute update directions `0 < ⟪w₁, w₂⟫`, the weighted
combination `λ₁ • w₁ + λ₂ • w₂` strictly exceeds `max (λ₁ * ‖w₁‖) (λ₂ * ‖w₂‖)` in norm. -/
theorem norm_smul_add_smul_gt_max_of_inner_pos {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w₁ w₂ : E} {lam₁ lam₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (h : 0 < ⟪w₁, w₂⟫) :
    max (lam₁ * ‖w₁‖) (lam₂ * ‖w₂‖) < ‖lam₁ • w₁ + lam₂ • w₂‖ := by
  have hinner : 0 < ⟪lam₁ • w₁, lam₂ • w₂⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]
    positivity
  have hamp := norm_add_gt_max_of_inner_pos hinner
  rwa [norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hlam₁),
    Real.norm_of_nonneg (le_of_lt hlam₂)] at hamp

/-- Exact inner-product characterization of strict norm damping (Fig. 2): in any
real inner product space `E`, `‖w₁ + w₂‖ < max ‖w₁‖ ‖w₂‖` holds if and only if
`2 * ⟪w₁, w₂⟫ < -min (‖w₁‖ ^ 2) (‖w₂‖ ^ 2)`. -/
theorem norm_add_lt_max_iff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w₁ w₂ : E) :
    ‖w₁ + w₂‖ < max ‖w₁‖ ‖w₂‖ ↔ 2 * ⟪w₁, w₂⟫ < -min (‖w₁‖ ^ 2) (‖w₂‖ ^ 2) := by
  have hsq : ‖w₁ + w₂‖ ^ 2 = ‖w₁‖ ^ 2 + 2 * ⟪w₁, w₂⟫ + ‖w₂‖ ^ 2 :=
    norm_add_sq_real w₁ w₂
  rcases le_total ‖w₁‖ ‖w₂‖ with hle | hle
  · have hsq_le : ‖w₁‖ ^ 2 ≤ ‖w₂‖ ^ 2 := by nlinarith [norm_nonneg w₁, norm_nonneg w₂]
    rw [max_eq_right hle, min_eq_left hsq_le]
    constructor <;> intro h <;> nlinarith [norm_nonneg w₂, norm_nonneg (w₁ + w₂)]
  · have hsq_le : ‖w₂‖ ^ 2 ≤ ‖w₁‖ ^ 2 := by nlinarith [norm_nonneg w₁, norm_nonneg w₂]
    rw [max_eq_left hle, min_eq_right hsq_le]
    constructor <;> intro h <;> nlinarith [norm_nonneg w₁, norm_nonneg (w₁ + w₂)]

/-- Directional damping (Fig. 2): in any real inner product space `E`, if `w₁`
and `w₂` oppose each other strongly enough that `2 * ⟪w₁, w₂⟫ < -min (‖w₁‖ ^ 2) (‖w₂‖ ^ 2)`, then
`‖w₁ + w₂‖ < max ‖w₁‖ ‖w₂‖`. -/
theorem norm_add_lt_max_of_inner_lt {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w₁ w₂ : E}
    (h : 2 * ⟪w₁, w₂⟫ < -min (‖w₁‖ ^ 2) (‖w₂‖ ^ 2)) :
    ‖w₁ + w₂‖ < max ‖w₁‖ ‖w₂‖ :=
  (norm_add_lt_max_iff w₁ w₂).mpr h

/-- Convex learning-rate interpolation: when `η > 0`, `β₁ ∈ (0, 1)`, `λ_s, λ_a > 0`, and
`λ_s + λ_a = 1`, the merged MAS learning rate `η_m = λ_s η + λ_a η_a` lies strictly between the
SGD learning rate `η` and the scaled ADAM learning rate `η_a = η / (1 - β₁)`. -/
theorem eta_lt_masLearningRate_lt_etaAdam (cfg : MasHyperparameters)
    (hη : 0 < cfg.lr) (hβ1_pos : 0 < cfg.beta1) (hβ1_lt : cfg.beta1 < 1)
    (hs_pos : 0 < cfg.sgdWeight) (ha_pos : 0 < cfg.adamWeight)
    (hsum : cfg.sgdWeight + cfg.adamWeight = 1) :
    cfg.lr < masLearningRate cfg ∧ masLearningRate cfg < paperAdamLearningRate cfg.toAdam := by
  have h1_pos : 0 < 1 - cfg.beta1 := sub_pos.mpr hβ1_lt
  have h1_lt_one : 1 - cfg.beta1 < 1 := by linarith
  have hη_lt_ηa : cfg.lr < paperAdamLearningRate cfg.toAdam := by
    rw [paperAdamLearningRate_def, MasHyperparameters.toAdam_lr, MasHyperparameters.toAdam_beta1]
    rw [lt_div_iff₀ h1_pos]
    nlinarith
  rw [masLearningRate_def]
  constructor
  · have : cfg.lr = cfg.sgdWeight * cfg.lr + cfg.adamWeight * cfg.lr := by
      calc cfg.lr = (cfg.sgdWeight + cfg.adamWeight) * cfg.lr := by rw [hsum, one_mul]
        _ = cfg.sgdWeight * cfg.lr + cfg.adamWeight * cfg.lr := by ring
    nlinarith
  · have : paperAdamLearningRate cfg.toAdam =
        cfg.sgdWeight * paperAdamLearningRate cfg.toAdam +
          cfg.adamWeight * paperAdamLearningRate cfg.toAdam := by
      calc paperAdamLearningRate cfg.toAdam
          = (cfg.sgdWeight + cfg.adamWeight) * paperAdamLearningRate cfg.toAdam := by
              rw [hsum, one_mul]
        _ = cfg.sgdWeight * paperAdamLearningRate cfg.toAdam +
              cfg.adamWeight * paperAdamLearningRate cfg.toAdam := by ring
    nlinarith

/-! ### Toy Example 1: Bilinear Surface (Eq. (28), lines 605–619) -/

/-- Objective function of the bilinear toy surface (Eq. (28)): with `x = [1, 2]`
and `y = [2, 4]`,
`ℒ_toy(w₁, w₂) = ∑_{i=0}^1 (w₁ · (w₂ · x_i) - y_i²) = (w₁ w₂ - 4) + (2 w₁ w₂ - 16)`. -/
def toyBilinearObj (w : Fin 2 → ℝ) : ℝ :=
  (w 0 * (w 1 * 1) - 2 ^ 2) + (w 0 * (w 1 * 2) - 4 ^ 2)

/-- Simplified algebraic form `ℒ_toy(w₁, w₂) = 3 w₁ w₂ - 20`. -/
theorem toyBilinearObj_eq (w : Fin 2 → ℝ) :
    toyBilinearObj w = 3 * w 0 * w 1 - 20 := by
  simp only [toyBilinearObj]
  ring

/-- Analytical gradient `(∂ℒ_toy/∂w₁, ∂ℒ_toy/∂w₂) = (3 w₂, 3 w₁)` of `toyBilinearObj`. -/
def toyBilinearGrad (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![3 * w 1, 3 * w 0]

/-- Exact Fréchet derivative of `toyBilinearObj` on `Fin 2 → ℝ`. -/
theorem hasFDerivAt_toyBilinearObj (w : Fin 2 → ℝ) :
    HasFDerivAt toyBilinearObj
      ((3 * w 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
        (3 * w 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) w := by
  have heq : toyBilinearObj = fun u : Fin 2 → ℝ ↦ 3 * u 0 * u 1 - 20 := by
    ext u
    exact toyBilinearObj_eq u
  rw [heq]
  have h0 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ 3 * u 0)
      ((3 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt.const_mul
      (3 : ℝ)
  have h1 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt
  have hmul := (h0.mul h1).sub_const (20 : ℝ)
  convert hmul using 1
  ext v
  simp [smul_eq_mul]
  ring

/-- Hyperparameter configuration for the bilinear toy surface: `η = 0.002`, `γ = 0`, `μ = 0`,
`d = 0`, `nesterov = false`, `β₁ = 0.9`, `β₂ = 0.999`, `ε = 10⁻⁸`, `amsgrad = false`,
`λ_s = 0.5`, `λ_a = 0.5`. -/
noncomputable def toyBilinearMasParams : MasHyperparameters where
  lr := 2 / 1000
  weightDecay := 0
  momentum := 0
  dampening := 0
  nesterov := false
  beta1 := 9 / 10
  beta2 := 999 / 1000
  eps := 1 / 100000000
  amsgrad := false
  sgdWeight := 1 / 2
  adamWeight := 1 / 2

/-- Non-vacuity witness: `toyBilinearMasParams` satisfies `MasHyperparameters.IsAdmissible`. -/
theorem toyBilinearMasParams_isAdmissible : toyBilinearMasParams.IsAdmissible := by
  refine ⟨?_, ?_⟩
  · rw [SgdHyperparameters.isAdmissible_iff]
    simp only [MasHyperparameters.toSgd_lr, MasHyperparameters.toSgd_weightDecay,
      MasHyperparameters.toSgd_momentum, MasHyperparameters.toSgd_dampening]
    dsimp [toyBilinearMasParams]
    norm_num
  · rw [PaperAdamHyperparameters.isAdmissible_iff]
    simp only [MasHyperparameters.toAdam_lr, MasHyperparameters.toAdam_weightDecay,
      MasHyperparameters.toAdam_beta1, MasHyperparameters.toAdam_beta2,
      MasHyperparameters.toAdam_eps]
    dsimp [toyBilinearMasParams]
    norm_num

/-- Exact first-step evaluation of `masRollout` on `toyBilinearObj` starting from `(4, 4)`:
the initial gradient is `(12, 12)`, both coordinates update symmetrically, and the first MAS
iterate strictly decreases the objective value below `toyBilinearObj ![4, 4] = 28`. -/
theorem toyBilinear_masRollout_step1 :
    let w₀ : Fin 2 → ℝ := ![4, 4]
    let w₁ :=
      (masRollout toyBilinearMasParams (fun _ ↦ toyBilinearGrad) 1
        (MasIterate.init w₀)).weights
    w₁ 0 = w₁ 1 ∧ w₁ 0 < 4 ∧ 0 < w₁ 0 ∧ toyBilinearObj w₁ < toyBilinearObj w₀ := by
  dsimp only
  have hg0 : toyBilinearGrad ![4, 4] 0 = 12 := by simp [toyBilinearGrad]; norm_num
  have hg1 : toyBilinearGrad ![4, 4] 1 = 12 := by simp [toyBilinearGrad]; norm_num
  have hsqrt_num : 0 < Real.sqrt (1 - (999 / 1000 : ℝ)) :=
    Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_den : 0 < Real.sqrt ((1 - (999 / 1000 : ℝ)) * 12 ^ 2) + 1 / 100000000 := by
    positivity
  have hsgd_dir : ∀ j : Fin 2,
      sgdDirection toyBilinearMasParams.toSgd 0 0 ![4, 4] (toyBilinearGrad ![4, 4]) j =
        toyBilinearGrad ![4, 4] j :=
    fun j ↦ sgdDirection_plain_sgd _ rfl rfl 0 0 ![4, 4] (toyBilinearGrad ![4, 4]) j
  have hstep_eq :
      (masRollout toyBilinearMasParams (fun _ ↦ toyBilinearGrad) 1
        (MasIterate.init ![4, 4])).weights 0 =
      4 - ((1 / 2 : ℝ) * (2 / 1000) + (1 / 2) * ((2 / 1000) / (1 - 9 / 10))) *
        ((1 / 2) * 12 +
          (1 / 2) *
            ((Real.sqrt (1 - 999 / 1000) * ((1 - 9 / 10) * 12)) /
              (Real.sqrt ((1 - 999 / 1000) * 12 ^ 2) + 1 / 100000000))) := by
    simp only [masRollout_succ, masRollout_zero, masStep_weights, masStepIncrement_def,
      masLearningRate_def, masMergedDirection_def, MasIterate.init_step, MasIterate.init_weights,
      MasIterate.init_sgdVelocity]
    rw [hsgd_dir]
    simp [paperAdamLearningRate_def, paperAdamDirection_def, paperAdamFirstMomentNext_def,
      paperAdamMaxSecondMomentNext_def, paperAdamSecondMomentNext_def,
      toyBilinearMasParams, hg0]
  have hstep_eq1 :
      (masRollout toyBilinearMasParams (fun _ ↦ toyBilinearGrad) 1
        (MasIterate.init ![4, 4])).weights 1 =
      4 - ((1 / 2 : ℝ) * (2 / 1000) + (1 / 2) * ((2 / 1000) / (1 - 9 / 10))) *
        ((1 / 2) * 12 +
          (1 / 2) *
            ((Real.sqrt (1 - 999 / 1000) * ((1 - 9 / 10) * 12)) /
              (Real.sqrt ((1 - 999 / 1000) * 12 ^ 2) + 1 / 100000000))) := by
    simp only [masRollout_succ, masRollout_zero, masStep_weights, masStepIncrement_def,
      masLearningRate_def, masMergedDirection_def, MasIterate.init_step, MasIterate.init_weights,
      MasIterate.init_sgdVelocity]
    rw [hsgd_dir]
    simp [paperAdamLearningRate_def, paperAdamDirection_def, paperAdamFirstMomentNext_def,
      paperAdamMaxSecondMomentNext_def, paperAdamSecondMomentNext_def,
      toyBilinearMasParams, hg1]
  have hsymm :
      (masRollout toyBilinearMasParams (fun _ ↦ toyBilinearGrad) 1
        (MasIterate.init ![4, 4])).weights 0 =
      (masRollout toyBilinearMasParams (fun _ ↦ toyBilinearGrad) 1
        (MasIterate.init ![4, 4])).weights 1 := by
    rw [hstep_eq, hstep_eq1]
  have hlt4 :
      (masRollout toyBilinearMasParams (fun _ ↦ toyBilinearGrad) 1
        (MasIterate.init ![4, 4])).weights 0 < 4 := by
    rw [hstep_eq]
    have hpos_term :
        0 < ((1 / 2 : ℝ) * (2 / 1000) + (1 / 2) * ((2 / 1000) / (1 - 9 / 10))) *
          ((1 / 2) * 12 +
            (1 / 2) *
              ((Real.sqrt (1 - 999 / 1000) * ((1 - 9 / 10) * 12)) /
                (Real.sqrt ((1 - 999 / 1000) * 12 ^ 2) + 1 / 100000000))) := by
      positivity
    linarith
  have hgt0 :
      0 < (masRollout toyBilinearMasParams (fun _ ↦ toyBilinearGrad) 1
        (MasIterate.init ![4, 4])).weights 0 := by
    rw [hstep_eq]
    have hsqrt_le :
        Real.sqrt (1 - (999 / 1000 : ℝ)) * ((1 - 9 / 10) * 12) ≤
          2 * (Real.sqrt ((1 - (999 / 1000 : ℝ)) * 12 ^ 2) + 1 / 100000000) := by
      have hsq_id :
          Real.sqrt ((1 - (999 / 1000 : ℝ)) * 12 ^ 2) =
            Real.sqrt (1 - (999 / 1000 : ℝ)) * 12 := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      rw [hsq_id]
      nlinarith
    have hfrac_le :
        (Real.sqrt (1 - (999 / 1000 : ℝ)) * ((1 - 9 / 10) * 12)) /
          (Real.sqrt ((1 - (999 / 1000 : ℝ)) * 12 ^ 2) + 1 / 100000000) ≤ 2 :=
      (div_le_iff₀ hsqrt_den).mpr hsqrt_le
    nlinarith
  refine ⟨hsymm, hlt4, hgt0, ?_⟩
  rw [toyBilinearObj_eq, toyBilinearObj_eq, ← hsymm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

/-! ### Toy Example 2: Rosenbrock Surface (lines 621–631) -/

/-- Rosenbrock benchmark function `z(x, y) = (a - y)² + b(y - x²)²`. -/
@[expose] def rosenbrockObj (a b x y : ℝ) : ℝ :=
  (a - y) ^ 2 + b * (y - x ^ 2) ^ 2

/-- Definitional unfolding of `rosenbrockObj`. -/
theorem rosenbrockObj_def (a b x y : ℝ) :
    rosenbrockObj a b x y = (a - y) ^ 2 + b * (y - x ^ 2) ^ 2 := rfl

/-- Global nonnegativity of the Rosenbrock function for `b ≥ 0`. -/
theorem rosenbrockObj_nonneg {a b : ℝ} (hb : 0 ≤ b) (x y : ℝ) :
    0 ≤ rosenbrockObj a b x y := by
  unfold rosenbrockObj
  positivity

/-- Global minimizers of `rosenbrockObj a b x y = (a - y)² + b(y - x²)²`: for `b > 0`,
`rosenbrockObj a b x y = 0 ↔ x² = a ∧ y = a` (in particular, for `a = 1, b = 100`, the global
minimizers are `(±1, 1)`). -/
theorem rosenbrockObj_eq_zero_iff {a b : ℝ} (hb : 0 < b) (x y : ℝ) :
    rosenbrockObj a b x y = 0 ↔ x ^ 2 = a ∧ y = a := by
  constructor
  · intro h
    unfold rosenbrockObj at h
    have h1 : 0 ≤ (a - y) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ b * (y - x ^ 2) ^ 2 := by positivity
    have hy0 : (a - y) ^ 2 = 0 := by linarith
    have hx0 : b * (y - x ^ 2) ^ 2 = 0 := by linarith
    have hy : y = a := by
      have : a - y = 0 := sq_eq_zero_iff.mp hy0
      linarith
    have hxsq : y - x ^ 2 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hx0).resolve_left (ne_of_gt hb))
    exact ⟨by linarith, hy⟩
  · rintro ⟨hx, hy⟩
    simp [rosenbrockObj, hx, hy]

/-- Analytical gradient of `rosenbrockObj a b x y = (a - y)² + b(y - x²)²` at `(w 0, w 1)`:
`(-4 b x (y - x²), -2(a - y) + 2 b (y - x²))`. -/
def rosenbrockGrad (a b : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-4 * b * w 0 * (w 1 - w 0 ^ 2), -2 * (a - w 1) + 2 * b * (w 1 - w 0 ^ 2)]

/-- Exact Fréchet derivative of `rosenbrockObj a b` on `Fin 2 → ℝ`, verifying that
`rosenbrockGrad a b w` gives the exact partial derivatives of Eq. (29). -/
theorem hasFDerivAt_rosenbrockObj (a b : ℝ) (w : Fin 2 → ℝ) :
    HasFDerivAt (fun u : Fin 2 → ℝ ↦ rosenbrockObj a b (u 0) (u 1))
      ((rosenbrockGrad a b w 0) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
        (rosenbrockGrad a b w 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) w := by
  have p0 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
  have p1 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt
  have ha_sub := (hasFDerivAt_const a w).sub p1
  have hterm1 := ha_sub.mul ha_sub
  have hsq0 := p0.mul p0
  have hdiff := p1.sub hsq0
  have hterm2 := (hdiff.mul hdiff).const_mul b
  have htot := hterm1.add hterm2
  have hfun : (fun u : Fin 2 → ℝ ↦ rosenbrockObj a b (u 0) (u 1)) =
      fun u : Fin 2 → ℝ ↦ (a - u 1) * (a - u 1) + b * ((u 1 - u 0 * u 0) * (u 1 - u 0 * u 0)) := by
    ext u
    simp only [rosenbrockObj_def]
    ring
  rw [hfun]
  convert htot using 1
  ext v
  simp [rosenbrockGrad, smul_eq_mul]
  ring

/-- Gradient evaluation of the Rosenbrock surface (`a = 1, b = 100`) at `(x, y) = (3, 1)`:
`∇z(3, 1) = (9600, -1600)`. -/
theorem rosenbrockGrad_paper_init :
    rosenbrockGrad 1 100 ![3, 1] = ![9600, -1600] := by
  ext i
  fin_cases i <;> simp [rosenbrockGrad] <;> norm_num

/-! ### Toy Example 3: Nonsmooth L1-Weighted Surface (lines 639–645) -/

/-- Nonsmooth L1-weighted benchmark surface `z(x, y) = |x| / 10 + |y|`. -/
noncomputable def nonsmoothL1Obj (x y : ℝ) : ℝ :=
  |x| / 10 + |y|

/-- Global nonnegativity of `nonsmoothL1Obj`. -/
theorem nonsmoothL1Obj_nonneg (x y : ℝ) : 0 ≤ nonsmoothL1Obj x y := by
  unfold nonsmoothL1Obj
  positivity

/-- Unique global minimizer `(0, 0)` of `nonsmoothL1Obj`:
`nonsmoothL1Obj x y = 0 ↔ x = 0 ∧ y = 0`. -/
theorem nonsmoothL1Obj_eq_zero_iff (x y : ℝ) :
    nonsmoothL1Obj x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    unfold nonsmoothL1Obj at h
    have hx0 : |x| / 10 = 0 := by
      have : 0 ≤ |x| / 10 := by positivity
      have : 0 ≤ |y| := abs_nonneg _
      linarith
    have hy0 : |y| = 0 := by
      have : 0 ≤ |x| / 10 := by positivity
      have : 0 ≤ |y| := abs_nonneg _
      linarith
    exact ⟨abs_eq_zero.mp (by linarith), abs_eq_zero.mp hy0⟩
  · rintro ⟨rfl, rfl⟩
    simp [nonsmoothL1Obj]

/-- On the open first quadrant `x > 0, y > 0`, `nonsmoothL1Obj x y = x / 10 + y` has constant
gradient `(1 / 10, 1)`. -/
theorem nonsmoothL1Obj_eq_first_quadrant {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    nonsmoothL1Obj x y = x / 10 + y := by
  simp [nonsmoothL1Obj, abs_of_pos hx, abs_of_pos hy]

/-- Exact Fréchet derivative `(1 / 10, 1)` of `nonsmoothL1Obj` on the open first quadrant
`0 < w 0, 0 < w 1` (including the paper's initial point `(3, 2)`). -/
theorem hasFDerivAt_nonsmoothL1Obj_first_quadrant {w : Fin 2 → ℝ}
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) :
    HasFDerivAt (fun u : Fin 2 → ℝ ↦ nonsmoothL1Obj (u 0) (u 1))
      ((1 / 10 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2) +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) w := by
  have p0 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ (1 / 10 : ℝ) * u 0)
      ((1 / 10 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt.const_mul
      (1 / 10 : ℝ)
  have p1 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) w :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt
  have hlin := p0.add p1
  refine hlin.congr_of_eventuallyEq ?_
  have ho0 : {u : Fin 2 → ℝ | 0 < u 0} ∈ nhds w :=
    (isOpen_lt continuous_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).continuous).mem_nhds
      hw0
  have ho1 : {u : Fin 2 → ℝ | 0 < u 1} ∈ nhds w :=
    (isOpen_lt continuous_const
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).continuous).mem_nhds
      hw1
  filter_upwards [ho0, ho1] with u hu0 hu1
  rw [nonsmoothL1Obj_eq_first_quadrant hu0 hu1]
  simp only [Pi.add_apply]
  ring

end Papers.arxiv_2011_08042
