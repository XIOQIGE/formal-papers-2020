module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Fukushima, Kenji Yamanishi,
   "Detecting Hierarchical Changes in Latent Variable Models", arXiv:2011.09465 (v1),
   https://arxiv.org/abs/2011.09465. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2011_09465.DNML

/-!
# Hierarchical Change Detection (HCDL) and Experimental Evaluation Framework

This module formalizes Section 5 and Section 6 of Shintaro Fukushima and Kenji Yamanishi,
*Detecting Hierarchical Changes in Latent Variable Models* (`arXiv:2011.09465v1`), in Lean with
standard axioms:

1. **Section 5 (`5_Hierarchical_Change_Detection.tex`)**:
   - Hierarchical decomposition (`dnmlChangeStat_eq_hierarchical_decomposition`,
     Equation `eq:decomposition`) of $\Phi_t$ into Level 1 ($\Phi_t^{X \mid Z}$,
     `level1ChangeStat`, `estimatedLevel1ChangeStat`), Level 2 ($\Phi_t^Z$, `level2ChangeStat`,
     `estimatedLevel2ChangeStat`), and model code-length difference
     $\Delta L_t(\hat{M}, \hat{M}_1, \hat{M}_2)$ (`modelCodeDiff`, `estimatedModelCodeDiff`).
   - Parameter change thresholds $\epsilon_{X \mid Z}(M, \delta_{X \mid Z})$ (`level1Threshold`)
     and $\epsilon_Z(M, \delta_Z)$ (`level2Threshold`,
     Equation `eq:estimation_of_threshold_for_changes_of_parameters`) and fixed-model Level 1 and
     Level 2 Type I error bounds (`level1TypeIErrorProbCond_le_delta`,
     `level1TypeIErrorProbJoint_le_delta`, `level2TypeIErrorProb_le_delta`,
     `level2TypeIErrorProbJoint_le_delta`).
   - Simultaneous change importance weights $w_t^{X \mid Z}$ (`level1Weight`) and $w_t^Z$
     (`level2Weight`, Equation `eq:weights_of_observed_variables_and_latent_variables`) and the
     complete single-step specification of Algorithm 1 (`HcdlStepOutput`, `hcdlStep`).

2. **Section 6 (`6_Experiments.tex`)**:
   - Krichevsky--Trofimov transition estimator $\alpha = (N_t + 1/2)/(t + 1)$ (`ktEstimator`),
     conditional model code-length $L(M_2 \mid M_1)$ (`ktCondModelCodeLength`), joint model
     code-length $L(M_1, M_2) = L(M_1) + L(M_2 \mid M_1)$ (`ktJointModelCodeLength`), and their
     Kraft normalization theorems (`sum_exp_neg_ktCondModelCodeLength_eq_one`,
     `isKraftCodeLength_ktCondModelCodeLength`, `isKraftCodeLength_ktJointModelCodeLength`).
   - Detection evaluation metrics: detection benefit (`detectionBenefit`, Equation `eq:def_benefit`)
     and pre-change false alarm rate (`falseAlarmRate`, Equation `eq:def_far`).
   - Tracking the Best Expert / Fixed-Share weight updates (`tbeLossUpdate`, `tbePool`,
     `tbeShareUpdate`) and exact weight conservation (`sum_tbeShareUpdate_eq`).
   - Synthetic SBM abrupt and gradual link-probability and mixture transition schedules
     (`sbmPerturbLinkProb`, `sbmAbruptMixture2`, `sbmAbruptMixture3`, `sbmGradualMixture2`,
     `sbmGradualLinkProb12`, `sbmGradualMixture12`, `sbmGradualMixture23`) and simplex invariance.
   - Joint intended-domain non-vacuity (`joint_hierarchical_detection_nonvacuity`).

## Main declarations

- `Papers.arxiv_2011_09465.level1ChangeStat`, `Papers.arxiv_2011_09465.level2ChangeStat`,
  `Papers.arxiv_2011_09465.modelCodeDiff`,
  `Papers.arxiv_2011_09465.dnmlChangeStat_eq_hierarchical_decomposition`
- `Papers.arxiv_2011_09465.level1Threshold`, `Papers.arxiv_2011_09465.level2Threshold`,
  `Papers.arxiv_2011_09465.level1TypeIErrorProbCond_le_delta`,
  `Papers.arxiv_2011_09465.level2TypeIErrorProb_le_delta`
- `Papers.arxiv_2011_09465.level1Weight`, `Papers.arxiv_2011_09465.level2Weight`,
  `Papers.arxiv_2011_09465.HcdlStepOutput`, `Papers.arxiv_2011_09465.hcdlStep`
- `Papers.arxiv_2011_09465.ktEstimator`, `Papers.arxiv_2011_09465.ktCondModelCodeLength`,
  `Papers.arxiv_2011_09465.ktJointModelCodeLength`,
  `Papers.arxiv_2011_09465.isKraftCodeLength_ktJointModelCodeLength`
- `Papers.arxiv_2011_09465.detectionBenefit`, `Papers.arxiv_2011_09465.falseAlarmRate`
- `Papers.arxiv_2011_09465.tbeLossUpdate`, `Papers.arxiv_2011_09465.tbePool`,
  `Papers.arxiv_2011_09465.tbeShareUpdate`, `Papers.arxiv_2011_09465.sum_tbeShareUpdate_eq`

## Source correspondence

- `5_Hierarchical_Change_Detection.tex`:
  Equations (`eq:decomposition`), (`eq:estimation_of_threshold_for_changes_of_parameters`),
  (`eq:weights_of_observed_variables_and_latent_variables`), and Algorithm 1 (`algorithm:hcsd`).
- `6_Experiments.tex`:
  Section 6.1--6.2 Krichevsky--Trofimov conditional model code-length, Equations (`eq:def_benefit`)
  and (`eq:def_far`), Fixed-Share / TBE update equations, and synthetic SBM abrupt/gradual parameter
  schedules.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2011_09465

/-! ### Section 5.1: Hierarchical Decomposition of the MDL+DNML Change Statistic -/

section HierarchicalDecomposition

variable {Xh Zh : Type*} [Fintype Xh] [Fintype Zh] {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- Level 1 (observation $X$ given latent variable $Z$) MDL change statistic $\Phi_t^{X \mid Z}$
evaluated at a model triple $(m_{\mathrm{hat}}, m_1, m_2)$ (`eq:decomposition`). -/
noncomputable def level1ChangeStat (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (mHat m₁ m₂ : M) (xMinus xPlus : Xh) (zMinus zPlus : Zh) : ℝ :=
  (1 / (2 * (h : ℝ))) *
    (Lfull.condNmlCodeLength mHat (xMinus, xPlus) (zMinus, zPlus) -
      (Lhalf.condNmlCodeLength m₁ xMinus zMinus + Lhalf.condNmlCodeLength m₂ xPlus zPlus))

/-- Unfolding formula for `level1ChangeStat`. -/
lemma level1ChangeStat_def (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (mHat m₁ m₂ : M) (xMinus xPlus : Xh)
    (zMinus zPlus : Zh) :
    level1ChangeStat h Lfull Lhalf mHat m₁ m₂ xMinus xPlus zMinus zPlus =
      (1 / (2 * (h : ℝ))) *
        (Lfull.condNmlCodeLength mHat (xMinus, xPlus) (zMinus, zPlus) -
          (Lhalf.condNmlCodeLength m₁ xMinus zMinus + Lhalf.condNmlCodeLength m₂ xPlus zPlus)) :=
  rfl

/-- Level 2 (latent variable $Z$) MDL change statistic $\Phi_t^Z$ evaluated at a model triple
$(m_{\mathrm{hat}}, m_1, m_2)$ (`eq:decomposition`). -/
noncomputable def level2ChangeStat (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (mHat m₁ m₂ : M) (zMinus zPlus : Zh) : ℝ :=
  (1 / (2 * (h : ℝ))) *
    (Lfull.latentNmlCodeLength mHat (zMinus, zPlus) -
      (Lhalf.latentNmlCodeLength m₁ zMinus + Lhalf.latentNmlCodeLength m₂ zPlus))

/-- Unfolding formula for `level2ChangeStat`. -/
lemma level2ChangeStat_def (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (mHat m₁ m₂ : M) (zMinus zPlus : Zh) :
    level2ChangeStat h Lfull Lhalf mHat m₁ m₂ zMinus zPlus =
      (1 / (2 * (h : ℝ))) *
        (Lfull.latentNmlCodeLength mHat (zMinus, zPlus) -
          (Lhalf.latentNmlCodeLength m₁ zMinus + Lhalf.latentNmlCodeLength m₂ zPlus)) := rfl

/-- Per-sample model code-length difference
$\Delta L_t(m_{\mathrm{hat}}, m_1, m_2) = \frac{1}{2h}\{L(m_{\mathrm{hat}}) - L(m_1, m_2)\}$. -/
noncomputable def modelCodeDiff (h : ℕ)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (mHat m₁ m₂ : M) : ℝ :=
  (1 / (2 * (h : ℝ))) * (modelLen mHat - pairLen m₁ m₂)

/-- Unfolding formula for `modelCodeDiff`. -/
lemma modelCodeDiff_def (h : ℕ) (modelLen : M → ℝ) (pairLen : M → M → ℝ) (mHat m₁ m₂ : M) :
    modelCodeDiff h modelLen pairLen mHat m₁ m₂ =
      (1 / (2 * (h : ℝ))) * (modelLen mHat - pairLen m₁ m₂) := rfl

/-- When $L(m) = L(m, m)$, the model code-length difference $\Delta L_t(m, m, m)$ vanishes. -/
lemma modelCodeDiff_eq_zero_of_eq (h : ℕ) (modelLen : M → ℝ) (pairLen : M → M → ℝ) (m : M)
    (heq : modelLen m = pairLen m m) : modelCodeDiff h modelLen pairLen m m m = 0 := by
  simp [modelCodeDiff_def, heq]

/-- For $h \neq 0$, multiplying `level1ChangeStat` by $2h$ recovers the raw conditional NML
code-length difference. -/
lemma two_mul_mul_level1ChangeStat {h : ℕ} (hh : h ≠ 0)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (mHat m₁ m₂ : M) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    2 * (h : ℝ) * level1ChangeStat h Lfull Lhalf mHat m₁ m₂ xMinus xPlus zMinus zPlus =
      Lfull.condNmlCodeLength mHat (xMinus, xPlus) (zMinus, zPlus) -
        (Lhalf.condNmlCodeLength m₁ xMinus zMinus + Lhalf.condNmlCodeLength m₂ xPlus zPlus) := by
  have h2 : (2 * (h : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hh)
  rw [level1ChangeStat_def, ← mul_assoc, mul_one_div_cancel h2, one_mul]

/-- For $h \neq 0$, multiplying `level2ChangeStat` by $2h$ recovers the raw latent NML code-length
difference. -/
lemma two_mul_mul_level2ChangeStat {h : ℕ} (hh : h ≠ 0)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (mHat m₁ m₂ : M) (zMinus zPlus : Zh) :
    2 * (h : ℝ) * level2ChangeStat h Lfull Lhalf mHat m₁ m₂ zMinus zPlus =
      Lfull.latentNmlCodeLength mHat (zMinus, zPlus) -
        (Lhalf.latentNmlCodeLength m₁ zMinus + Lhalf.latentNmlCodeLength m₂ zPlus) := by
  have h2 : (2 * (h : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hh)
  rw [level2ChangeStat_def, ← mul_assoc, mul_one_div_cancel h2, one_mul]

/-- Pointwise hierarchical decomposition for any triple of models $(m_{\mathrm{hat}}, m_1, m_2)$. -/
lemma single_sub_split_eq_level1_add_level2_add_modelCodeDiff (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (mHat m₁ m₂ : M) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    (1 / (2 * (h : ℝ))) *
        (Lfull.dnmlCodeLength mHat (xMinus, xPlus) (zMinus, zPlus) + modelLen mHat) -
      (1 / (2 * (h : ℝ))) *
        (Lhalf.dnmlCodeLength m₁ xMinus zMinus +
          Lhalf.dnmlCodeLength m₂ xPlus zPlus + pairLen m₁ m₂) =
      level1ChangeStat h Lfull Lhalf mHat m₁ m₂ xMinus xPlus zMinus zPlus +
        level2ChangeStat h Lfull Lhalf mHat m₁ m₂ zMinus zPlus +
        modelCodeDiff h modelLen pairLen mHat m₁ m₂ := by
  simp only [LatentVariableModel.dnmlCodeLength_def, level1ChangeStat_def,
    level2ChangeStat_def, modelCodeDiff_def]
  ring

/-- Level 1 MDL change statistic $\Phi_t^{X \mid Z}$ evaluated at the DNML minimizers $\hat{M}_t$
and $(\hat{M}_1, \hat{M}_2)$ of Equation (`eq:def_MDL+DNML`). -/
noncomputable def estimatedLevel1ChangeStat [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) : ℝ :=
  let mHat := Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus)
  let mPair := Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus
  level1ChangeStat h Lfull Lhalf mHat mPair.1 mPair.2 xMinus xPlus zMinus zPlus

/-- Unfolding formula for `estimatedLevel1ChangeStat`. -/
lemma estimatedLevel1ChangeStat_def [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    estimatedLevel1ChangeStat h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus =
      level1ChangeStat h Lfull Lhalf
        (Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus))
        (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).1
        (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).2
        xMinus xPlus zMinus zPlus := rfl

/-- Level 2 MDL change statistic $\Phi_t^Z$ evaluated at the DNML minimizers $\hat{M}_t$ and
$(\hat{M}_1, \hat{M}_2)$ of Equation (`eq:def_MDL+DNML`). -/
noncomputable def estimatedLevel2ChangeStat [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) : ℝ :=
  let mHat := Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus)
  let mPair := Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus
  level2ChangeStat h Lfull Lhalf mHat mPair.1 mPair.2 zMinus zPlus

/-- Unfolding formula for `estimatedLevel2ChangeStat`. -/
lemma estimatedLevel2ChangeStat_def [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    estimatedLevel2ChangeStat h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus =
      level2ChangeStat h Lfull Lhalf
        (Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus))
        (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).1
        (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).2
        zMinus zPlus := rfl

/-- Model code-length difference $\Delta L_t(\hat{M}, \hat{M}_1, \hat{M}_2)$ evaluated at the DNML
minimizers $\hat{M}_t$ and $(\hat{M}_1, \hat{M}_2)$ of Equation (`eq:def_MDL+DNML`). -/
noncomputable def estimatedModelCodeDiff [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) : ℝ :=
  let mHat := Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus)
  let mPair := Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus
  modelCodeDiff h modelLen pairLen mHat mPair.1 mPair.2

/-- Unfolding formula for `estimatedModelCodeDiff`. -/
lemma estimatedModelCodeDiff_def [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    estimatedModelCodeDiff h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus =
      modelCodeDiff h modelLen pairLen
        (Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus))
        (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).1
        (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).2 := rfl

/-- **Hierarchical Decomposition of the MDL+DNML Change Statistic** (`eq:decomposition`):
$\Phi_t = \Phi_t^{X \mid Z} + \Phi_t^Z + \Delta L_t(\hat{M}, \hat{M}_1, \hat{M}_2)$. -/
theorem dnmlChangeStat_eq_hierarchical_decomposition [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    dnmlChangeStat h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus =
      estimatedLevel1ChangeStat h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus +
        estimatedLevel2ChangeStat h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus +
        estimatedModelCodeDiff h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus := by
  rw [dnmlChangeStat_eq_estimators, estimatedLevel1ChangeStat_def,
    estimatedLevel2ChangeStat_def, estimatedModelCodeDiff_def]
  exact single_sub_split_eq_level1_add_level2_add_modelCodeDiff h Lfull Lhalf modelLen pairLen
    (Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus))
    (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).1
    (Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus).2
    xMinus xPlus zMinus zPlus

/-- When no model change is estimated ($\hat{M} = \hat{M}_1 = \hat{M}_2 = m$) and $L(m) = L(m, m)$,
$\Delta L_t(\hat{M}, \hat{M}_1, \hat{M}_2) = 0$ and $\Phi_t = \Phi_t^{X \mid Z} + \Phi_t^Z$. -/
theorem dnmlChangeStat_eq_level1_add_level2_of_no_model_change [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) (m : M)
    (hmHat : Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus) = m)
    (hmPair : Lhalf.dnmlPairEstimator pairLen xMinus xPlus zMinus zPlus = (m, m))
    (hLen : modelLen m = pairLen m m) :
    estimatedModelCodeDiff h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus = 0 ∧
      dnmlChangeStat h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus =
        level1ChangeStat h Lfull Lhalf m m m xMinus xPlus zMinus zPlus +
          level2ChangeStat h Lfull Lhalf m m m zMinus zPlus := by
  have hDiff :
      estimatedModelCodeDiff h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus = 0 := by
    rw [estimatedModelCodeDiff_def, hmHat, hmPair]
    exact modelCodeDiff_eq_zero_of_eq h modelLen pairLen m hLen
  refine ⟨hDiff, ?_⟩
  rw [dnmlChangeStat_eq_hierarchical_decomposition, hDiff, add_zero,
    estimatedLevel1ChangeStat_def, estimatedLevel2ChangeStat_def, hmHat, hmPair]

end HierarchicalDecomposition

/-! ### Section 5.2: Lower-Level Thresholds and Type I Error Probability Bounds -/

section LowerLevelThresholdsAndTypeIError

variable {Xh Zh : Type*} [Fintype Xh] [Fintype Zh] {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- Minimum threshold $\epsilon_{X \mid Z}(m, \delta_{X \mid Z}) =
\frac{\log C_{X \mid Z}(m) - \log \delta_{X \mid Z}}{2h}$
(`eq:estimation_of_threshold_for_changes_of_parameters`). -/
noncomputable def level1Threshold [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (m : M) (δ₁ : ℝ) : ℝ :=
  (Real.log (Lfull.maxCondParamComplexity m) - Real.log δ₁) / (2 * (h : ℝ))

/-- Unfolding formula for `level1Threshold`. -/
lemma level1Threshold_def [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (m : M) (δ₁ : ℝ) :
    level1Threshold h Lfull m δ₁ =
      (Real.log (Lfull.maxCondParamComplexity m) - Real.log δ₁) / (2 * (h : ℝ)) := rfl

/-- Minimum threshold $\epsilon_Z(m, \delta_Z) = \frac{\log C_Z(m) - \log \delta_Z}{2h}$
(`eq:estimation_of_threshold_for_changes_of_parameters`). -/
noncomputable def level2Threshold (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (m : M) (δ₂ : ℝ) : ℝ :=
  (Real.log (Lfull.latentParamComplexity m) - Real.log δ₂) / (2 * (h : ℝ))

/-- Unfolding formula for `level2Threshold`. -/
lemma level2Threshold_def (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (m : M) (δ₂ : ℝ) :
    level2Threshold h Lfull m δ₂ =
      (Real.log (Lfull.latentParamComplexity m) - Real.log δ₂) / (2 * (h : ℝ)) := rfl

/-- On nonempty domains with $h > 0$ and $\delta_1 \in (0, 1)$, $\epsilon_{X \mid Z}(m, \delta_1)$
is strictly positive. -/
lemma level1Threshold_pos [Nonempty Xh] [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (m : M)
    {δ₁ : ℝ} (hδ₀ : 0 < δ₁) (hδ₁ : δ₁ < 1) : 0 < level1Threshold h Lfull m δ₁ := by
  rw [level1Threshold_def]
  have hlogC : 0 ≤ Real.log (Lfull.maxCondParamComplexity m) :=
    Lfull.log_maxCondParamComplexity_nonneg m
  have hlogδ : Real.log δ₁ < 0 := Real.log_neg hδ₀ hδ₁
  exact div_pos (by linarith) (by positivity)

/-- On a nonempty latent domain with $h > 0$ and $\delta_2 \in (0, 1)$, $\epsilon_Z(m, \delta_2)$
is strictly positive. -/
lemma level2Threshold_pos [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (m : M)
    {δ₂ : ℝ} (hδ₀ : 0 < δ₂) (hδ₁ : δ₂ < 1) : 0 < level2Threshold h Lfull m δ₂ := by
  rw [level2Threshold_def]
  have hlogC : 0 ≤ Real.log (Lfull.latentParamComplexity m) :=
    Lfull.log_latentParamComplexity_nonneg m
  have hlogδ : Real.log δ₂ < 0 := Real.log_neg hδ₀ hδ₁
  exact div_pos (by linarith) (by positivity)

private lemma exp_neg_two_mul_sub_div_le_of_threshold_le {h : ℕ} (hh : 0 < h)
    {C δ ε : ℝ} (hδ : 0 < δ) (hε : (Real.log C - Real.log δ) / (2 * (h : ℝ)) ≤ ε) :
    Real.exp (-2 * (h : ℝ) * (ε - Real.log C / (2 * (h : ℝ)))) ≤ δ := by
  have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  have h2h_ne : (2 * (h : ℝ)) ≠ 0 := ne_of_gt h2h_pos
  have h1 : Real.log C - Real.log δ ≤ 2 * (h : ℝ) * ε := by
    have := mul_le_mul_of_nonneg_left hε (le_of_lt h2h_pos)
    rwa [mul_div_cancel₀ _ h2h_ne] at this
  have h2 : -2 * (h : ℝ) * (ε - Real.log C / (2 * (h : ℝ))) = Real.log C - 2 * (h : ℝ) * ε := by
    have : (2 * (h : ℝ)) * (Real.log C / (2 * (h : ℝ))) = Real.log C :=
      mul_div_cancel₀ _ h2h_ne
    linarith
  calc
    Real.exp (-2 * (h : ℝ) * (ε - Real.log C / (2 * (h : ℝ))))
      ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

/-- Fixed-model conditional Level 1 Type I error probability under $f(\bm{x} \mid \bm{z}; \theta_1,
m)$ for testing $\Phi_t^{X \mid Z}(m, m, m) > \epsilon_1$. -/
noncomputable def level1TypeIErrorProbCond (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (z : Zh × Zh) (ε₁ : ℝ) : ℝ := by
  classical
  exact ∑ x : Xh × Xh,
    if ε₁ < level1ChangeStat h Lfull Lhalf m m m x.1 x.2 z.1 z.2 then
      Lfull.condDist m θ₁ z x else 0

/-- Fixed-model joint Level 1 Type I error probability under $f(\bm{x}, \bm{z}; \theta_1, \theta_2,
m)$ for testing $\Phi_t^{X \mid Z}(m, m, m) > \epsilon_1$. -/
noncomputable def level1TypeIErrorProbJoint (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (ε₁ : ℝ) : ℝ := by
  classical
  exact ∑ xz : (Xh × Xh) × (Zh × Zh),
    if ε₁ < level1ChangeStat h Lfull Lhalf m m m xz.1.1 xz.1.2 xz.2.1 xz.2.2 then
      Lfull.jointDist m θ₁ θ₂ xz else 0

/-- The conditional Level 1 Type I error probability is nonnegative. -/
lemma level1TypeIErrorProbCond_nonneg (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (z : Zh × Zh) (ε₁ : ℝ) :
    0 ≤ level1TypeIErrorProbCond h Lfull Lhalf m θ₁ z ε₁ := by
  classical
  refine Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs
  · exact Lfull.condDist_nonneg m θ₁ z x
  · exact le_refl 0

/-- The joint Level 1 Type I error probability equals the expectation over $\bm{z}$ of the
conditional Level 1 Type I error probability. -/
lemma level1TypeIErrorProbJoint_eq_sum_cond (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (ε₁ : ℝ) :
    level1TypeIErrorProbJoint h Lfull Lhalf m θ₁ θ₂ ε₁ =
      ∑ z : Zh × Zh,
        level1TypeIErrorProbCond h Lfull Lhalf m θ₁ z ε₁ * Lfull.latentDist m θ₂ z := by
  classical
  unfold level1TypeIErrorProbJoint level1TypeIErrorProbCond
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> simp

/-- **Exponential Upper Bound on Level 1 Conditional Type I Error Probability**:
$\mathbb{P}(\Phi_t^{X \mid Z}(m) > \epsilon_1 \mid \bm{z}) \le
\exp(-2h(\epsilon_1 - \log C_{X \mid Z}(m) / (2h)))$. -/
theorem level1TypeIErrorProbCond_le_exp [Nonempty Xh] [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (z : Zh × Zh) (ε₁ : ℝ) :
    level1TypeIErrorProbCond h Lfull Lhalf m θ₁ z ε₁ ≤
      Real.exp (-2 * (h : ℝ) *
        (ε₁ - Real.log (Lfull.maxCondParamComplexity m) / (2 * (h : ℝ)))) := by
  classical
  unfold level1TypeIErrorProbCond
  have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  have h2h_ne : (2 * (h : ℝ)) ≠ 0 := ne_of_gt h2h_pos
  have hC_pos : 0 < Lfull.maxCondParamComplexity m := Lfull.maxCondParamComplexity_pos m
  have hterm : ∀ x : Xh × Xh,
      (if ε₁ < level1ChangeStat h Lfull Lhalf m m m x.1 x.2 z.1 z.2 then
        Lfull.condDist m θ₁ z x else 0) ≤
      Lfull.maxCondParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₁) *
        (Real.exp (-Lhalf.condNmlCodeLength m x.1 z.1) *
          Real.exp (-Lhalf.condNmlCodeLength m x.2 z.2)) := by
    intro x
    split_ifs with hlt
    · have hmul : 2 * (h : ℝ) * ε₁ <
          2 * (h : ℝ) * level1ChangeStat h Lfull Lhalf m m m x.1 x.2 z.1 z.2 :=
        mul_lt_mul_of_pos_left hlt h2h_pos
      rw [two_mul_mul_level1ChangeStat (Nat.ne_of_gt hh)] at hmul
      have hneg : -Lfull.condNmlCodeLength m x z ≤ -2 * (h : ℝ) * ε₁ +
          (-Lhalf.condNmlCodeLength m x.1 z.1 + -Lhalf.condNmlCodeLength m x.2 z.2) := by linarith
      calc
        Lfull.condDist m θ₁ z x
          ≤ Lfull.maxCondParamComplexity m * Real.exp (-Lfull.condNmlCodeLength m x z) :=
            Lfull.condDist_le_maxCondParamComplexity_mul_exp_neg m θ₁ x z
        _ ≤ Lfull.maxCondParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₁ +
              (-Lhalf.condNmlCodeLength m x.1 z.1 + -Lhalf.condNmlCodeLength m x.2 z.2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (le_of_lt hC_pos)
        _ = Lfull.maxCondParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₁) *
            (Real.exp (-Lhalf.condNmlCodeLength m x.1 z.1) *
              Real.exp (-Lhalf.condNmlCodeLength m x.2 z.2)) := by
            rw [Real.exp_add, Real.exp_add]; ring
    · positivity
  have hsum_prod : (∑ x : Xh × Xh, Real.exp (-Lhalf.condNmlCodeLength m x.1 z.1) *
      Real.exp (-Lhalf.condNmlCodeLength m x.2 z.2)) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simpa using mul_le_mul (Lhalf.sum_exp_neg_condNmlCodeLength_le_one m z.1)
      (Lhalf.sum_exp_neg_condNmlCodeLength_le_one m z.2)
      (Finset.sum_nonneg fun _ _ ↦ le_of_lt (Real.exp_pos _)) zero_le_one
  have hC_exp : Lfull.maxCondParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₁) =
      Real.exp (-2 * (h : ℝ) *
        (ε₁ - Real.log (Lfull.maxCondParamComplexity m) / (2 * (h : ℝ)))) := by
    have harg : Real.log (Lfull.maxCondParamComplexity m) + (-2 * (h : ℝ) * ε₁) =
        -2 * (h : ℝ) * (ε₁ - Real.log (Lfull.maxCondParamComplexity m) / (2 * (h : ℝ))) := by
      have : (2 * (h : ℝ)) * (Real.log (Lfull.maxCondParamComplexity m) / (2 * (h : ℝ))) =
          Real.log (Lfull.maxCondParamComplexity m) := mul_div_cancel₀ _ h2h_ne
      linarith
    rw [← harg, Real.exp_add, Real.exp_log hC_pos]
  calc
    (∑ x : Xh × Xh, if ε₁ < level1ChangeStat h Lfull Lhalf m m m x.1 x.2 z.1 z.2 then
        Lfull.condDist m θ₁ z x else 0)
      ≤ ∑ x : Xh × Xh, Lfull.maxCondParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₁) *
          (Real.exp (-Lhalf.condNmlCodeLength m x.1 z.1) *
            Real.exp (-Lhalf.condNmlCodeLength m x.2 z.2)) := Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (Lfull.maxCondParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₁)) *
          ∑ x : Xh × Xh, Real.exp (-Lhalf.condNmlCodeLength m x.1 z.1) *
            Real.exp (-Lhalf.condNmlCodeLength m x.2 z.2) := by rw [← Finset.mul_sum]
    _ ≤ (Lfull.maxCondParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₁)) * 1 :=
        mul_le_mul_of_nonneg_left hsum_prod (by positivity)
    _ = Real.exp (-2 * (h : ℝ) *
          (ε₁ - Real.log (Lfull.maxCondParamComplexity m) / (2 * (h : ℝ)))) := by
        rw [mul_one, hC_exp]

/-- **Exponential Upper Bound on Level 1 Joint Type I Error Probability**. -/
theorem level1TypeIErrorProbJoint_le_exp [Nonempty Xh] [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (ε₁ : ℝ) :
    level1TypeIErrorProbJoint h Lfull Lhalf m θ₁ θ₂ ε₁ ≤
      Real.exp (-2 * (h : ℝ) *
        (ε₁ - Real.log (Lfull.maxCondParamComplexity m) / (2 * (h : ℝ)))) := by
  rw [level1TypeIErrorProbJoint_eq_sum_cond]
  let B := Real.exp (-2 * (h : ℝ) *
    (ε₁ - Real.log (Lfull.maxCondParamComplexity m) / (2 * (h : ℝ))))
  calc
    (∑ z : Zh × Zh, level1TypeIErrorProbCond h Lfull Lhalf m θ₁ z ε₁ * Lfull.latentDist m θ₂ z)
      ≤ ∑ z : Zh × Zh, B * Lfull.latentDist m θ₂ z :=
        Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right
          (level1TypeIErrorProbCond_le_exp hh Lfull Lhalf m θ₁ z ε₁)
          (Lfull.latentDist_nonneg m θ₂ z)
    _ = B * ∑ z : Zh × Zh, Lfull.latentDist m θ₂ z := by rw [← Finset.mul_sum]
    _ = B := by rw [Lfull.sum_latentDist_eq_one, mul_one]

/-- **Level 1 Threshold Guarantee** (`eq:estimation_of_threshold_for_changes_of_parameters`):
whenever $\epsilon_1 \ge \epsilon_{X \mid Z}(m, \delta_1)$ with $\delta_1 > 0$, the conditional
Level 1 Type I error probability is at most $\delta_1$. -/
theorem level1TypeIErrorProbCond_le_delta [Nonempty Xh] [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (z : Zh × Zh) {δ₁ ε₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hε₁ : level1Threshold h Lfull m δ₁ ≤ ε₁) :
    level1TypeIErrorProbCond h Lfull Lhalf m θ₁ z ε₁ ≤ δ₁ :=
  le_trans (level1TypeIErrorProbCond_le_exp hh Lfull Lhalf m θ₁ z ε₁)
    (exp_neg_two_mul_sub_div_le_of_threshold_le hh hδ₁ hε₁)

/-- **Joint Level 1 Threshold Guarantee**: whenever
$\epsilon_1 \ge \epsilon_{X \mid Z}(m, \delta_1)$ with $\delta_1 > 0$, the joint Level 1 Type I
error probability is at most $\delta_1$. -/
theorem level1TypeIErrorProbJoint_le_delta [Nonempty Xh] [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) {δ₁ ε₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hε₁ : level1Threshold h Lfull m δ₁ ≤ ε₁) :
    level1TypeIErrorProbJoint h Lfull Lhalf m θ₁ θ₂ ε₁ ≤ δ₁ :=
  le_trans (level1TypeIErrorProbJoint_le_exp hh Lfull Lhalf m θ₁ θ₂ ε₁)
    (exp_neg_two_mul_sub_div_le_of_threshold_le hh hδ₁ hε₁)

/-- Fixed-model Level 2 Type I error probability on $Z_h \times Z_h$ under $f(\bm{z}; \theta_2, m)$
for testing $\Phi_t^Z(m, m, m) > \epsilon_2$. -/
noncomputable def level2TypeIErrorProb (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₂ : Θ₂ m) (ε₂ : ℝ) : ℝ := by
  classical
  exact ∑ z : Zh × Zh,
    if ε₂ < level2ChangeStat h Lfull Lhalf m m m z.1 z.2 then
      Lfull.latentDist m θ₂ z else 0

/-- Fixed-model joint Level 2 Type I error probability on $(X_h \times X_h) \times (Z_h \times Z_h)$
under $f(\bm{x}, \bm{z}; \theta_1, \theta_2, m)$. -/
noncomputable def level2TypeIErrorProbJoint (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (ε₂ : ℝ) : ℝ := by
  classical
  exact ∑ xz : (Xh × Xh) × (Zh × Zh),
    if ε₂ < level2ChangeStat h Lfull Lhalf m m m xz.2.1 xz.2.2 then
      Lfull.jointDist m θ₁ θ₂ xz else 0

/-- The Level 2 Type I error probability is nonnegative. -/
lemma level2TypeIErrorProb_nonneg (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (m : M) (θ₂ : Θ₂ m) (ε₂ : ℝ) :
    0 ≤ level2TypeIErrorProb h Lfull Lhalf m θ₂ ε₂ := by
  classical
  refine Finset.sum_nonneg fun z _ ↦ ?_
  split_ifs
  · exact Lfull.latentDist_nonneg m θ₂ z
  · exact le_refl 0

/-- Marginalizing the joint Level 2 Type I error probability over $\bm{x} \in X_h \times X_h$
recovers `level2TypeIErrorProb`. -/
lemma level2TypeIErrorProbJoint_eq (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) (ε₂ : ℝ) :
    level2TypeIErrorProbJoint h Lfull Lhalf m θ₁ θ₂ ε₂ =
      level2TypeIErrorProb h Lfull Lhalf m θ₂ ε₂ := by
  classical
  unfold level2TypeIErrorProbJoint level2TypeIErrorProb
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hlt
  · exact Lfull.sum_jointDist_fst_eq_latentDist m θ₁ θ₂ z
  · simp

/-- **Exponential Upper Bound on Level 2 Type I Error Probability**:
$\mathbb{P}(\Phi_t^Z(m) > \epsilon_2) \le \exp(-2h(\epsilon_2 - \log C_Z(m) / (2h)))$. -/
theorem level2TypeIErrorProb_le_exp [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₂ : Θ₂ m) (ε₂ : ℝ) :
    level2TypeIErrorProb h Lfull Lhalf m θ₂ ε₂ ≤
      Real.exp (-2 * (h : ℝ) *
        (ε₂ - Real.log (Lfull.latentParamComplexity m) / (2 * (h : ℝ)))) := by
  classical
  unfold level2TypeIErrorProb
  have h2h_pos : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  have h2h_ne : (2 * (h : ℝ)) ≠ 0 := ne_of_gt h2h_pos
  have hC_pos : 0 < Lfull.latentParamComplexity m := Lfull.latentParamComplexity_pos m
  have hterm : ∀ z : Zh × Zh,
      (if ε₂ < level2ChangeStat h Lfull Lhalf m m m z.1 z.2 then
        Lfull.latentDist m θ₂ z else 0) ≤
      Lfull.latentParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₂) *
        (Real.exp (-Lhalf.latentNmlCodeLength m z.1) *
          Real.exp (-Lhalf.latentNmlCodeLength m z.2)) := by
    intro z
    split_ifs with hlt
    · have hmul : 2 * (h : ℝ) * ε₂ <
          2 * (h : ℝ) * level2ChangeStat h Lfull Lhalf m m m z.1 z.2 :=
        mul_lt_mul_of_pos_left hlt h2h_pos
      rw [two_mul_mul_level2ChangeStat (Nat.ne_of_gt hh)] at hmul
      have hneg : -Lfull.latentNmlCodeLength m z ≤ -2 * (h : ℝ) * ε₂ +
          (-Lhalf.latentNmlCodeLength m z.1 + -Lhalf.latentNmlCodeLength m z.2) := by linarith
      calc
        Lfull.latentDist m θ₂ z
          ≤ Lfull.latentParamComplexity m * Real.exp (-Lfull.latentNmlCodeLength m z) :=
            Lfull.latentDist_le_latentParamComplexity_mul_exp_neg m θ₂ z
        _ ≤ Lfull.latentParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₂ +
              (-Lhalf.latentNmlCodeLength m z.1 + -Lhalf.latentNmlCodeLength m z.2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (le_of_lt hC_pos)
        _ = Lfull.latentParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₂) *
            (Real.exp (-Lhalf.latentNmlCodeLength m z.1) *
              Real.exp (-Lhalf.latentNmlCodeLength m z.2)) := by
            rw [Real.exp_add, Real.exp_add]; ring
    · positivity
  have hsum_prod : (∑ z : Zh × Zh, Real.exp (-Lhalf.latentNmlCodeLength m z.1) *
      Real.exp (-Lhalf.latentNmlCodeLength m z.2)) ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simpa using mul_le_mul (Lhalf.sum_exp_neg_latentNmlCodeLength_le_one m)
      (Lhalf.sum_exp_neg_latentNmlCodeLength_le_one m)
      (Finset.sum_nonneg fun _ _ ↦ le_of_lt (Real.exp_pos _)) zero_le_one
  have hC_exp : Lfull.latentParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₂) =
      Real.exp (-2 * (h : ℝ) *
        (ε₂ - Real.log (Lfull.latentParamComplexity m) / (2 * (h : ℝ)))) := by
    have harg : Real.log (Lfull.latentParamComplexity m) + (-2 * (h : ℝ) * ε₂) =
        -2 * (h : ℝ) * (ε₂ - Real.log (Lfull.latentParamComplexity m) / (2 * (h : ℝ))) := by
      have : (2 * (h : ℝ)) * (Real.log (Lfull.latentParamComplexity m) / (2 * (h : ℝ))) =
          Real.log (Lfull.latentParamComplexity m) := mul_div_cancel₀ _ h2h_ne
      linarith
    rw [← harg, Real.exp_add, Real.exp_log hC_pos]
  calc
    (∑ z : Zh × Zh, if ε₂ < level2ChangeStat h Lfull Lhalf m m m z.1 z.2 then
        Lfull.latentDist m θ₂ z else 0)
      ≤ ∑ z : Zh × Zh, Lfull.latentParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₂) *
          (Real.exp (-Lhalf.latentNmlCodeLength m z.1) *
            Real.exp (-Lhalf.latentNmlCodeLength m z.2)) := Finset.sum_le_sum fun z _ ↦ hterm z
    _ = (Lfull.latentParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₂)) *
          ∑ z : Zh × Zh, Real.exp (-Lhalf.latentNmlCodeLength m z.1) *
            Real.exp (-Lhalf.latentNmlCodeLength m z.2) := by rw [← Finset.mul_sum]
    _ ≤ (Lfull.latentParamComplexity m * Real.exp (-2 * (h : ℝ) * ε₂)) * 1 :=
        mul_le_mul_of_nonneg_left hsum_prod (by positivity)
    _ = Real.exp (-2 * (h : ℝ) *
          (ε₂ - Real.log (Lfull.latentParamComplexity m) / (2 * (h : ℝ)))) := by
        rw [mul_one, hC_exp]

/-- **Level 2 Threshold Guarantee** (`eq:estimation_of_threshold_for_changes_of_parameters`):
whenever $\epsilon_2 \ge \epsilon_Z(m, \delta_2)$ with $\delta_2 > 0$, the Level 2 Type I error
probability is at most $\delta_2$. -/
theorem level2TypeIErrorProb_le_delta [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₂ : Θ₂ m) {δ₂ ε₂ : ℝ}
    (hδ₂ : 0 < δ₂) (hε₂ : level2Threshold h Lfull m δ₂ ≤ ε₂) :
    level2TypeIErrorProb h Lfull Lhalf m θ₂ ε₂ ≤ δ₂ :=
  le_trans (level2TypeIErrorProb_le_exp hh Lfull Lhalf m θ₂ ε₂)
    (exp_neg_two_mul_sub_div_le_of_threshold_le hh hδ₂ hε₂)

/-- **Joint Level 2 Threshold Guarantee**: whenever $\epsilon_2 \ge \epsilon_Z(m, \delta_2)$ with
$\delta_2 > 0$, the joint Level 2 Type I error probability is at most $\delta_2$. -/
theorem level2TypeIErrorProbJoint_le_delta [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m : M) (θ₁ : Θ₁ m) (θ₂ : Θ₂ m) {δ₂ ε₂ : ℝ}
    (hδ₂ : 0 < δ₂) (hε₂ : level2Threshold h Lfull m δ₂ ≤ ε₂) :
    level2TypeIErrorProbJoint h Lfull Lhalf m θ₁ θ₂ ε₂ ≤ δ₂ := by
  rw [level2TypeIErrorProbJoint_eq]
  exact level2TypeIErrorProb_le_delta hh Lfull Lhalf m θ₂ hδ₂ hε₂

end LowerLevelThresholdsAndTypeIError

/-! ### Section 5.3: Simultaneous Change Importance Weights and Algorithm 1 (HCDL) -/

section SimultaneousWeightsAndHCDL

variable {Xh Zh : Type*} [Fintype Xh] [Fintype Zh] {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- Relative importance weight
$w_t^{X \mid Z} = \frac{\Phi_t^{X \mid Z}}{\Phi_t^{X \mid Z} + \Phi_t^Z}$ of a Level 1 change
(`eq:weights_of_observed_variables_and_latent_variables`). -/
noncomputable def level1Weight (Φ₁ Φ₂ : ℝ) : ℝ := Φ₁ / (Φ₁ + Φ₂)

/-- Unfolding formula for `level1Weight`. -/
lemma level1Weight_def (Φ₁ Φ₂ : ℝ) : level1Weight Φ₁ Φ₂ = Φ₁ / (Φ₁ + Φ₂) := rfl

/-- Relative importance weight $w_t^Z = \frac{\Phi_t^Z}{\Phi_t^{X \mid Z} + \Phi_t^Z}$ of a Level 2
change (`eq:weights_of_observed_variables_and_latent_variables`). -/
noncomputable def level2Weight (Φ₁ Φ₂ : ℝ) : ℝ := Φ₂ / (Φ₁ + Φ₂)

/-- Unfolding formula for `level2Weight`. -/
lemma level2Weight_def (Φ₁ Φ₂ : ℝ) : level2Weight Φ₁ Φ₂ = Φ₂ / (Φ₁ + Φ₂) := rfl

/-- When $\Phi_1 + \Phi_2 \neq 0$, $w_t^{X \mid Z} + w_t^Z = 1$. -/
lemma level1Weight_add_level2Weight_eq_one {Φ₁ Φ₂ : ℝ} (hsum : Φ₁ + Φ₂ ≠ 0) :
    level1Weight Φ₁ Φ₂ + level2Weight Φ₁ Φ₂ = 1 := by
  rw [level1Weight_def, level2Weight_def, ← add_div, div_self hsum]

/-- When $\Phi_1 > 0$ and $\Phi_2 > 0$, $0 < w_t^{X \mid Z}$. -/
lemma level1Weight_pos {Φ₁ Φ₂ : ℝ} (h₁ : 0 < Φ₁) (h₂ : 0 < Φ₂) : 0 < level1Weight Φ₁ Φ₂ :=
  div_pos h₁ (add_pos h₁ h₂)

/-- When $\Phi_1 > 0$ and $\Phi_2 > 0$, $0 < w_t^Z$. -/
lemma level2Weight_pos {Φ₁ Φ₂ : ℝ} (h₁ : 0 < Φ₁) (h₂ : 0 < Φ₂) : 0 < level2Weight Φ₁ Φ₂ :=
  div_pos h₂ (add_pos h₁ h₂)

/-- When $\Phi_1 > 0$ and $\Phi_2 > 0$, $w_t^{X \mid Z} < 1$. -/
lemma level1Weight_lt_one {Φ₁ Φ₂ : ℝ} (h₁ : 0 < Φ₁) (h₂ : 0 < Φ₂) : level1Weight Φ₁ Φ₂ < 1 := by
  rw [level1Weight_def, div_lt_one (add_pos h₁ h₂)]; linarith

/-- When $\Phi_1 > 0$ and $\Phi_2 > 0$, $w_t^Z < 1$. -/
lemma level2Weight_lt_one {Φ₁ Φ₂ : ℝ} (h₁ : 0 < Φ₁) (h₂ : 0 < Φ₂) : level2Weight Φ₁ Φ₂ < 1 := by
  rw [level2Weight_def, div_lt_one (add_pos h₁ h₂)]; linarith

/-- When $\Phi_t^{X \mid Z} > \epsilon_{X \mid Z} \ge 0$ and $\Phi_t^Z > \epsilon_Z \ge 0$, both
weights lie strictly in $(0, 1)$ and $w_t^{X \mid Z} + w_t^Z = 1$. -/
lemma weights_in_Ioo_and_sum_eq_one_of_gt_thresholds {Φ₁ Φ₂ ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h₁ : ε₁ < Φ₁) (h₂ : ε₂ < Φ₂) :
    0 < Φ₁ + Φ₂ ∧
      0 < level1Weight Φ₁ Φ₂ ∧ level1Weight Φ₁ Φ₂ < 1 ∧
      0 < level2Weight Φ₁ Φ₂ ∧ level2Weight Φ₁ Φ₂ < 1 ∧
      level1Weight Φ₁ Φ₂ + level2Weight Φ₁ Φ₂ = 1 := by
  have hΦ₁ : 0 < Φ₁ := lt_of_le_of_lt hε₁ h₁
  have hΦ₂ : 0 < Φ₂ := lt_of_le_of_lt hε₂ h₂
  have hsum : 0 < Φ₁ + Φ₂ := add_pos hΦ₁ hΦ₂
  exact ⟨hsum, level1Weight_pos hΦ₁ hΦ₂, level1Weight_lt_one hΦ₁ hΦ₂,
    level2Weight_pos hΦ₁ hΦ₂, level2Weight_lt_one hΦ₁ hΦ₂,
    level1Weight_add_level2Weight_eq_one (ne_of_gt hsum)⟩

/-- Output of a single time step $t$ of the Hierarchical Change Detection Algorithm for Latent
Variable Models (HCDL, Algorithm 1 / `algorithm:hcsd`). -/
structure HcdlStepOutput (M : Type*) where
  /-- Total MDL+DNML change statistic $\Phi_t$. -/
  phiTotal : ℝ
  /-- Level 3 (model change) alarm indicator ($\Phi_t > \epsilon$). -/
  level3Alarm : Bool
  /-- Estimated model $\hat{M}_t$ from Equation (`eq:DMDLestimator`). -/
  estimatedModel : M
  /-- Level 1 threshold $\epsilon_{X \mid Z}(\hat{M}_t, \delta_{X \mid Z})$. -/
  epsLevel1 : ℝ
  /-- Level 2 threshold $\epsilon_Z(\hat{M}_t, \delta_Z)$. -/
  epsLevel2 : ℝ
  /-- Level 1 change statistic $\Phi_t^{X \mid Z}$ evaluated at $\hat{M}_t$. -/
  phiLevel1 : ℝ
  /-- Level 2 change statistic $\Phi_t^Z$ evaluated at $\hat{M}_t$. -/
  phiLevel2 : ℝ
  /-- Level 1 (conditional observation parameter change) alarm indicator. -/
  level1Alarm : Bool
  /-- Level 2 (latent parameter change) alarm indicator. -/
  level2Alarm : Bool
  /-- Indicator that both Level 1 and Level 2 alarms are raised simultaneously. -/
  bothLevel1And2 : Bool
  /-- Level 1 importance weight $w_t^{X \mid Z}$ when `bothLevel1And2` holds (and $0$ otherwise). -/
  weightLevel1 : ℝ
  /-- Level 2 importance weight $w_t^Z$ when `bothLevel1And2` holds (and $0$ otherwise). -/
  weightLevel2 : ℝ

/-- Single time-step execution of Algorithm 1 (HCDL, `algorithm:hcsd` lines 2--19). -/
noncomputable def hcdlStep [Fintype M] [Nonempty M] [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (ε δ₁ δ₂ : ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) : HcdlStepOutput M := by
  classical
  let phi := dnmlChangeStat h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus
  let mHat := Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus)
  let eps1 := level1Threshold h Lfull mHat δ₁
  let eps2 := level2Threshold h Lfull mHat δ₂
  let phi1 := level1ChangeStat h Lfull Lhalf mHat mHat mHat xMinus xPlus zMinus zPlus
  let phi2 := level2ChangeStat h Lfull Lhalf mHat mHat mHat zMinus zPlus
  let l3 : Bool := decide (ε < phi)
  let l1 : Bool := (!l3) && decide (eps1 < phi1)
  let l2 : Bool := (!l3) && decide (eps2 < phi2)
  let both : Bool := l1 && l2
  exact {
    phiTotal := phi, level3Alarm := l3, estimatedModel := mHat,
    epsLevel1 := eps1, epsLevel2 := eps2, phiLevel1 := phi1, phiLevel2 := phi2,
    level1Alarm := l1, level2Alarm := l2, bothLevel1And2 := both,
    weightLevel1 := if both then level1Weight phi1 phi2 else 0,
    weightLevel2 := if both then level2Weight phi1 phi2 else 0 }

/-- The `phiTotal` field of `hcdlStep` is `dnmlChangeStat`. -/
@[simp, grind =]
lemma hcdlStep_phiTotal [Fintype M] [Nonempty M] [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (ε δ₁ δ₂ : ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).phiTotal =
      dnmlChangeStat h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus := rfl

/-- The `estimatedModel` field of `hcdlStep` is `Lfull.dnmlModelEstimator`. -/
@[simp, grind =]
lemma hcdlStep_estimatedModel [Fintype M] [Nonempty M] [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (ε δ₁ δ₂ : ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).estimatedModel =
      Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus) := rfl

/-- The `epsLevel1` field of `hcdlStep` is `level1Threshold` at $\hat{M}_t$. -/
@[simp, grind =]
lemma hcdlStep_epsLevel1 [Fintype M] [Nonempty M] [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (ε δ₁ δ₂ : ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).epsLevel1 =
      level1Threshold h Lfull
        (Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus)) δ₁ := rfl

/-- The `epsLevel2` field of `hcdlStep` is `level2Threshold` at $\hat{M}_t$. -/
@[simp, grind =]
lemma hcdlStep_epsLevel2 [Fintype M] [Nonempty M] [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (ε δ₁ δ₂ : ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).epsLevel2 =
      level2Threshold h Lfull
        (Lfull.dnmlModelEstimator modelLen (xMinus, xPlus) (zMinus, zPlus)) δ₂ := rfl

/-- Characterization of the Level 3 alarm in `hcdlStep`. -/
lemma hcdlStep_level3Alarm_eq_true_iff [Fintype M] [Nonempty M] [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (ε δ₁ δ₂ : ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).level3Alarm =
        true ↔
      ε < dnmlChangeStat h Lfull Lhalf modelLen pairLen xMinus xPlus zMinus zPlus := by
  classical
  simp [hcdlStep]

/-- In Algorithm 1, when a Level 3 alarm is raised ($\Phi_t > \epsilon$), the `else` branch for
lower-level alarms is not entered. -/
lemma hcdlStep_lower_alarms_false_of_level3Alarm [Fintype M] [Nonempty M] [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (ε δ₁ δ₂ : ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh)
    (hl3 : (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
      xMinus xPlus zMinus zPlus).level3Alarm = true) :
    (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).level1Alarm =
        false ∧
      (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).level2Alarm =
        false ∧
      (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).bothLevel1And2 =
        false := by
  classical
  revert hl3; simp only [hcdlStep]; intro hl3; simp [hl3]

/-- Characterization of the Level 1 alarm in `hcdlStep`. -/
lemma hcdlStep_level1Alarm_eq_true_iff [Fintype M] [Nonempty M] [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (ε δ₁ δ₂ : ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).level1Alarm =
        true ↔
      ¬(ε < (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
          xMinus xPlus zMinus zPlus).phiTotal) ∧
        (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
            xMinus xPlus zMinus zPlus).epsLevel1 <
          (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
            xMinus xPlus zMinus zPlus).phiLevel1 := by
  classical
  simp [hcdlStep]

/-- Characterization of the Level 2 alarm in `hcdlStep`. -/
lemma hcdlStep_level2Alarm_eq_true_iff [Fintype M] [Nonempty M] [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (ε δ₁ δ₂ : ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).level2Alarm =
        true ↔
      ¬(ε < (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
          xMinus xPlus zMinus zPlus).phiTotal) ∧
        (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
            xMinus xPlus zMinus zPlus).epsLevel2 <
          (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
            xMinus xPlus zMinus zPlus).phiLevel2 := by
  classical
  simp [hcdlStep]

/-- When `bothLevel1And2 = true` in `hcdlStep` with nonnegative thresholds
$\epsilon_{X \mid Z} \ge 0$ and $\epsilon_Z \ge 0$, `weightLevel1` and `weightLevel2` are strictly
positive and sum to $1$. -/
lemma hcdlStep_weights_pos_and_sum_eq_one [Fintype M] [Nonempty M] [Nonempty Zh] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (ε δ₁ δ₂ : ℝ) (xMinus xPlus : Xh) (zMinus zPlus : Zh)
    (hboth : (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
      xMinus xPlus zMinus zPlus).bothLevel1And2 = true)
    (heps1 : 0 ≤ (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
      xMinus xPlus zMinus zPlus).epsLevel1)
    (heps2 : 0 ≤ (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
      xMinus xPlus zMinus zPlus).epsLevel2) :
    0 < (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).weightLevel1 ∧
      0 < (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
        xMinus xPlus zMinus zPlus).weightLevel2 ∧
      (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).weightLevel1 +
        (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus).weightLevel2 =
        1 := by
  classical
  let out := hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂ xMinus xPlus zMinus zPlus
  have h12 : out.level1Alarm = true ∧ out.level2Alarm = true := by
    change (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
      xMinus xPlus zMinus zPlus).bothLevel1And2 = true at hboth
    revert hboth; simp [hcdlStep, out]
  have hlt1 := ((hcdlStep_level1Alarm_eq_true_iff h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
    xMinus xPlus zMinus zPlus).mp h12.1).2
  have hlt2 := ((hcdlStep_level2Alarm_eq_true_iff h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
    xMinus xPlus zMinus zPlus).mp h12.2).2
  have hw := weights_in_Ioo_and_sum_eq_one_of_gt_thresholds heps1 heps2 hlt1 hlt2
  have hw1 : out.weightLevel1 = level1Weight out.phiLevel1 out.phiLevel2 := by
    change (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
      xMinus xPlus zMinus zPlus).bothLevel1And2 = true at hboth
    revert hboth; simp only [hcdlStep, out]; intro hboth; simp [hboth]
  have hw2 : out.weightLevel2 = level2Weight out.phiLevel1 out.phiLevel2 := by
    change (hcdlStep h Lfull Lhalf modelLen pairLen ε δ₁ δ₂
      xMinus xPlus zMinus zPlus).bothLevel1And2 = true at hboth
    revert hboth; simp only [hcdlStep, out]; intro hboth; simp [hboth]
  change 0 < out.weightLevel1 ∧ 0 < out.weightLevel2 ∧ out.weightLevel1 + out.weightLevel2 = 1
  rw [hw1, hw2]
  exact ⟨hw.2.1, hw.2.2.2.1, hw.2.2.2.2.2⟩

end SimultaneousWeightsAndHCDL

/-! ### Section 6.1: Krichevsky--Trofimov Model Code-Lengths and Evaluation Metrics -/

section KTCodeLengthAndEvaluationMetrics

/-- Krichevsky--Trofimov model change probability estimator
$\alpha(N_t, t) = \frac{N_t + 1/2}{t + 1}$ (`6_Experiments.tex` line 143). -/
noncomputable def ktEstimator (N_t t : ℕ) : ℝ := ((N_t : ℝ) + 1 / 2) / ((t : ℝ) + 1)

/-- Unfolding formula for `ktEstimator`. -/
lemma ktEstimator_def (N_t t : ℕ) :
    ktEstimator N_t t = ((N_t : ℝ) + 1 / 2) / ((t : ℝ) + 1) := rfl

/-- The Krichevsky--Trofimov estimator $\alpha(N_t, t)$ is strictly positive. -/
lemma ktEstimator_pos (N_t t : ℕ) : 0 < ktEstimator N_t t := by
  rw [ktEstimator_def]; positivity

/-- Whenever $N_t \le t$, $\alpha(N_t, t) < 1$. -/
lemma ktEstimator_lt_one {N_t t : ℕ} (hNt : N_t ≤ t) : ktEstimator N_t t < 1 := by
  rw [ktEstimator_def, div_lt_one (by positivity)]
  have hcast : (N_t : ℝ) ≤ (t : ℝ) := by exact_mod_cast hNt
  linarith

/-- Whenever $N_t \le t$, $\alpha(N_t, t) \in (0, 1)$. -/
lemma ktEstimator_mem_Ioo {N_t t : ℕ} (hNt : N_t ≤ t) :
    0 < ktEstimator N_t t ∧ ktEstimator N_t t < 1 :=
  ⟨ktEstimator_pos N_t t, ktEstimator_lt_one hNt⟩

/-- Conditional model transition code-length $L(M_2 \mid M_1)$ (`6_Experiments.tex` lines 135--141):
$-\log(1 - \alpha)$ if $M_1 = M_2$ and $-\log(\alpha / (K - 1))$ if $M_1 \neq M_2$. -/
noncomputable def ktCondModelCodeLength {M : Type*} [DecidableEq M]
    (K : ℕ) (α : ℝ) (m₁ m₂ : M) : ℝ :=
  if m₁ = m₂ then -Real.log (1 - α) else -Real.log (α / ((K : ℝ) - 1))

/-- Unfolding formula for `ktCondModelCodeLength`. -/
lemma ktCondModelCodeLength_def {M : Type*} [DecidableEq M] (K : ℕ) (α : ℝ) (m₁ m₂ : M) :
    ktCondModelCodeLength K α m₁ m₂ =
      if m₁ = m₂ then -Real.log (1 - α) else -Real.log (α / ((K : ℝ) - 1)) := rfl

/-- Evaluation of `ktCondModelCodeLength` when $m_1 = m_2$. -/
@[simp, grind =]
lemma ktCondModelCodeLength_self {M : Type*} [DecidableEq M] (K : ℕ) (α : ℝ) (m : M) :
    ktCondModelCodeLength K α m m = -Real.log (1 - α) := by
  simp [ktCondModelCodeLength_def]

/-- Evaluation of `ktCondModelCodeLength` when $m_1 \neq m_2$. -/
lemma ktCondModelCodeLength_of_ne {M : Type*} [DecidableEq M]
    (K : ℕ) (α : ℝ) {m₁ m₂ : M} (hne : m₁ ≠ m₂) :
    ktCondModelCodeLength K α m₁ m₂ = -Real.log (α / ((K : ℝ) - 1)) := by
  simp [ktCondModelCodeLength_def, hne]

/-- For $K \ge 2$ and $\alpha \in (0, 1)$, $L(m_2 \mid m_1) \ge 0$. -/
lemma ktCondModelCodeLength_nonneg {M : Type*} [DecidableEq M]
    {K : ℕ} {α : ℝ} (hK : 2 ≤ K) (hα₀ : 0 < α) (hα₁ : α < 1) (m₁ m₂ : M) :
    0 ≤ ktCondModelCodeLength K α m₁ m₂ := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  rw [ktCondModelCodeLength_def]
  split_ifs
  · rw [neg_nonneg]; exact Real.log_nonpos (by linarith) (by linarith)
  · rw [neg_nonneg]
    refine Real.log_nonpos (div_nonneg (le_of_lt hα₀) (by linarith)) ?_
    rw [div_le_one (by linarith)]; linarith

/-- Pointwise exponential weight $\exp(-L(m_2 \mid m_1))$ of `ktCondModelCodeLength`. -/
lemma exp_neg_ktCondModelCodeLength {M : Type*} [DecidableEq M]
    {K : ℕ} {α : ℝ} (hK : 2 ≤ K) (hα₀ : 0 < α) (hα₁ : α < 1) (m₁ m₂ : M) :
    Real.exp (-ktCondModelCodeLength K α m₁ m₂) =
      if m₁ = m₂ then 1 - α else α / ((K : ℝ) - 1) := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  rw [ktCondModelCodeLength_def]
  split_ifs
  · rw [neg_neg, Real.exp_log (by linarith)]
  · rw [neg_neg, Real.exp_log (div_pos hα₀ hK1)]

/-- On a finite model class $M$ of cardinality $K \ge 2$ with $\alpha \in (0, 1)$, the conditional
model transition probabilities $\exp(-L(m_2 \mid m_1))$ sum over $m_2 \in M$ to $1$. -/
lemma sum_exp_neg_ktCondModelCodeLength_eq_one {M : Type*} [Fintype M] [DecidableEq M]
    {K : ℕ} {α : ℝ} (hcard : Fintype.card M = K) (hK : 2 ≤ K)
    (hα₀ : 0 < α) (hα₁ : α < 1) (m₁ : M) :
    ∑ m₂ : M, Real.exp (-ktCondModelCodeLength K α m₁ m₂) = 1 := by
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  let c : ℝ := α / ((K : ℝ) - 1)
  have hsplit : ∀ m₂ : M, Real.exp (-ktCondModelCodeLength K α m₁ m₂) =
      c + (if m₁ = m₂ then 1 - α - c else 0) := by
    intro m₂; rw [exp_neg_ktCondModelCodeLength hK hα₀ hα₁]; split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
    Finset.sum_ite_eq Finset.univ m₁ (fun _ ↦ 1 - α - c)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hKc : (K : ℝ) * c - c = α := by
    dsimp [c]
    have : (K : ℝ) * (α / ((K : ℝ) - 1)) - α / ((K : ℝ) - 1) =
        ((K : ℝ) - 1) * (α / ((K : ℝ) - 1)) := by ring
    rw [this, mul_div_cancel₀ _ hK1]
  linarith

/-- For $|M| = K \ge 2$ and $\alpha \in (0, 1)$, `ktCondModelCodeLength K α m₁` satisfies
`IsKraftCodeLength`. -/
lemma isKraftCodeLength_ktCondModelCodeLength {M : Type*} [Fintype M] [DecidableEq M]
    {K : ℕ} {α : ℝ} (hcard : Fintype.card M = K) (hK : 2 ≤ K)
    (hα₀ : 0 < α) (hα₁ : α < 1) (m₁ : M) :
    IsKraftCodeLength (ktCondModelCodeLength K α m₁) :=
  ⟨fun m₂ ↦ ktCondModelCodeLength_nonneg hK hα₀ hα₁ m₁ m₂,
    le_of_eq (sum_exp_neg_ktCondModelCodeLength_eq_one hcard hK hα₀ hα₁ m₁)⟩

/-- Joint model-pair code-length $L(M_1, M_2) = L(M_1) + L(M_2 \mid M_1)$ (`6_Experiments.tex`
line 132). -/
noncomputable def ktJointModelCodeLength {M : Type*} [DecidableEq M]
    (modelLen : M → ℝ) (K : ℕ) (α : ℝ) (m₁ m₂ : M) : ℝ :=
  modelLen m₁ + ktCondModelCodeLength K α m₁ m₂

/-- Unfolding formula for `ktJointModelCodeLength`. -/
lemma ktJointModelCodeLength_def {M : Type*} [DecidableEq M]
    (modelLen : M → ℝ) (K : ℕ) (α : ℝ) (m₁ m₂ : M) :
    ktJointModelCodeLength modelLen K α m₁ m₂ =
      modelLen m₁ + ktCondModelCodeLength K α m₁ m₂ := rfl

/-- Summing $\exp(-L(m_1, m_2))$ over all $(m_1, m_2) \in M \times M$ preserves the single-model
Kraft sum $\sum_{m_1 \in M} \exp(-L(m_1))$. -/
lemma sum_exp_neg_ktJointModelCodeLength_eq {M : Type*} [Fintype M] [DecidableEq M]
    (modelLen : M → ℝ) {K : ℕ} {α : ℝ} (hcard : Fintype.card M = K) (hK : 2 ≤ K)
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∑ p : M × M, Real.exp (-ktJointModelCodeLength modelLen K α p.1 p.2) =
      ∑ m₁ : M, Real.exp (-modelLen m₁) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  have hfac : ∀ m₂ : M, Real.exp (-ktJointModelCodeLength modelLen K α m₁ m₂) =
      Real.exp (-modelLen m₁) * Real.exp (-ktCondModelCodeLength K α m₁ m₂) := by
    intro m₂; rw [ktJointModelCodeLength_def, neg_add, Real.exp_add]
  simp_rw [hfac, ← Finset.mul_sum,
    sum_exp_neg_ktCondModelCodeLength_eq_one hcard hK hα₀ hα₁ m₁, mul_one]

/-- Whenever `modelLen` satisfies `IsKraftCodeLength`, the Krichevsky--Trofimov joint model
code-length $L(M_1, M_2) = L(M_1) + L(M_2 \mid M_1)$ satisfies `IsKraftCodeLength`. -/
theorem isKraftCodeLength_ktJointModelCodeLength {M : Type*} [Fintype M] [DecidableEq M]
    {modelLen : M → ℝ} {K : ℕ} {α : ℝ} (hL : IsKraftCodeLength modelLen)
    (hcard : Fintype.card M = K) (hK : 2 ≤ K) (hα₀ : 0 < α) (hα₁ : α < 1) :
    IsKraftCodeLength (fun p : M × M ↦ ktJointModelCodeLength modelLen K α p.1 p.2) := by
  refine ⟨fun p ↦ add_nonneg (hL.nonneg p.1)
    (ktCondModelCodeLength_nonneg hK hα₀ hα₁ p.1 p.2), ?_⟩
  rw [sum_exp_neg_ktJointModelCodeLength_eq modelLen hcard hK hα₀ hα₁]
  exact hL.sum_exp_neg_le_one

/-- Detection benefit $\mathrm{benefit}(\hat{t}, t^\ast, T) = \max(1 - |\hat{t} - t^\ast| / T, 0)$
(`eq:def_benefit`). -/
noncomputable def detectionBenefit (tHat tStar T : ℝ) : ℝ := max (1 - |tHat - tStar| / T) 0

/-- Unfolding formula for `detectionBenefit`. -/
lemma detectionBenefit_def (tHat tStar T : ℝ) :
    detectionBenefit tHat tStar T = max (1 - |tHat - tStar| / T) 0 := rfl

/-- The detection benefit is always nonnegative. -/
lemma detectionBenefit_nonneg (tHat tStar T : ℝ) : 0 ≤ detectionBenefit tHat tStar T :=
  le_max_right _ _

/-- For $T > 0$, the detection benefit is at most $1$. -/
lemma detectionBenefit_le_one {T : ℝ} (hT : 0 < T) (tHat tStar : ℝ) :
    detectionBenefit tHat tStar T ≤ 1 := by
  rw [detectionBenefit_def, max_le_iff]
  have hdiv : 0 ≤ |tHat - tStar| / T := div_nonneg (abs_nonneg _) (le_of_lt hT)
  exact ⟨by linarith, zero_le_one⟩

/-- Zero-delay detection ($\hat{t} = t^\ast$) achieves the maximum benefit of $1$. -/
@[simp, grind =]
lemma detectionBenefit_self (tStar T : ℝ) : detectionBenefit tStar tStar T = 1 := by
  simp [detectionBenefit_def]

/-- When $T > 0$ and $|\hat{t} - t^\ast| \ge T$, the detection benefit vanishes. -/
lemma detectionBenefit_eq_zero_of_le {tHat tStar T : ℝ} (hT : 0 < T)
    (hdist : T ≤ |tHat - tStar|) :
    detectionBenefit tHat tStar T = 0 := by
  rw [detectionBenefit_def, max_eq_right_iff, sub_nonpos, one_le_div hT]; exact hdist

/-- Pre-change evaluation window $\{t \in \mathbb{N} \mid t^\ast - U < t < t^\ast\}$
(`eq:def_far`). -/
def falseAlarmWindow (tStar U : ℕ) : Finset ℕ := Finset.Ioo (tStar - U) tStar

/-- Number of false alarms $|\{t : t^\ast - U < t < t^\ast, \phi_t > e\}|$ (`eq:def_far`). -/
noncomputable def falseAlarmCount (tStar U : ℕ) (φ : ℕ → ℝ) (e : ℝ) : ℕ := by
  classical
  exact ((falseAlarmWindow tStar U).filter (fun t ↦ e < φ t)).card

/-- False alarm rate $\mathrm{FAR} =
\frac{|\{t : t^\ast - U < t < t^\ast, \phi_t > e\}|}{|\{t : t^\ast - U < t < t^\ast\}|}$
(`eq:def_far`). -/
noncomputable def falseAlarmRate (tStar U : ℕ) (φ : ℕ → ℝ) (e : ℝ) : ℝ :=
  (falseAlarmCount tStar U φ e : ℝ) / ((falseAlarmWindow tStar U).card : ℝ)

/-- Unfolding formula for `falseAlarmRate`. -/
lemma falseAlarmRate_def (tStar U : ℕ) (φ : ℕ → ℝ) (e : ℝ) :
    falseAlarmRate tStar U φ e =
      (falseAlarmCount tStar U φ e : ℝ) / ((falseAlarmWindow tStar U).card : ℝ) := rfl

/-- The number of false alarms in the pre-change window is at most the size of the window. -/
lemma falseAlarmCount_le_card (tStar U : ℕ) (φ : ℕ → ℝ) (e : ℝ) :
    falseAlarmCount tStar U φ e ≤ (falseAlarmWindow tStar U).card := by
  classical
  exact Finset.card_filter_le _ _

/-- The false alarm rate is always nonnegative. -/
lemma falseAlarmRate_nonneg (tStar U : ℕ) (φ : ℕ → ℝ) (e : ℝ) :
    0 ≤ falseAlarmRate tStar U φ e := by
  rw [falseAlarmRate_def]; positivity

/-- The false alarm rate is always at most $1$. -/
lemma falseAlarmRate_le_one (tStar U : ℕ) (φ : ℕ → ℝ) (e : ℝ) :
    falseAlarmRate tStar U φ e ≤ 1 := by
  rw [falseAlarmRate_def]
  rcases eq_or_ne (falseAlarmWindow tStar U).card 0 with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos))]
    exact_mod_cast falseAlarmCount_le_card tStar U φ e

end KTCodeLengthAndEvaluationMetrics

/-! ### Section 6.2: Tracking the Best Expert (Fixed-Share) and Synthetic SBM Transitions -/

section FixedShareAndSBMTransitions

/-- Multiplicative loss update $w_{t, k}^m = w_{t, k}^s \exp(-\eta |\mathrm{DNML}(x_t, z_t; K_t) -
\mathrm{DNML}(x_t, \hat{z}_t; k)|)$ (`6_Experiments.tex` lines 235--242). -/
noncomputable def tbeLossUpdate {K : ℕ} (η : ℝ) (dnmlTrue : ℝ) (dnmlExpert : Fin K → ℝ)
    (ws : Fin K → ℝ) (k : Fin K) : ℝ :=
  ws k * Real.exp (-η * |dnmlTrue - dnmlExpert k|)

/-- Unfolding formula for `tbeLossUpdate`. -/
lemma tbeLossUpdate_def {K : ℕ} (η : ℝ) (dnmlTrue : ℝ) (dnmlExpert : Fin K → ℝ)
    (ws : Fin K → ℝ) (k : Fin K) :
    tbeLossUpdate η dnmlTrue dnmlExpert ws k =
      ws k * Real.exp (-η * |dnmlTrue - dnmlExpert k|) := rfl

/-- The multiplicative loss update preserves nonnegativity of expert weights. -/
lemma tbeLossUpdate_nonneg {K : ℕ} (η : ℝ) (dnmlTrue : ℝ) (dnmlExpert : Fin K → ℝ)
    {ws : Fin K → ℝ} (hws : ∀ k, 0 ≤ ws k) (k : Fin K) :
    0 ≤ tbeLossUpdate η dnmlTrue dnmlExpert ws k :=
  mul_nonneg (hws k) (le_of_lt (Real.exp_pos _))

/-- Shared weight pool $\mathrm{pool} = \sum_{i=1}^K \alpha w_{t, i}^m$ (`6_Experiments.tex`
line 243). -/
def tbePool {K : ℕ} (α : ℝ) (wm : Fin K → ℝ) : ℝ := ∑ i : Fin K, α * wm i

/-- Unfolding formula for `tbePool`. -/
lemma tbePool_def {K : ℕ} (α : ℝ) (wm : Fin K → ℝ) : tbePool α wm = ∑ i : Fin K, α * wm i := rfl

/-- Factored representation $\mathrm{pool} = \alpha \sum_{i=1}^K w_{t, i}^m$. -/
lemma tbePool_eq_mul_sum {K : ℕ} (α : ℝ) (wm : Fin K → ℝ) :
    tbePool α wm = α * ∑ i : Fin K, wm i := by
  rw [tbePool_def, ← Finset.mul_sum]

/-- Fixed-Share weight redistribution update
$w_{t+1, k}^s = (1 - \alpha) w_{t, k}^m + \frac{1}{K - 1} (\mathrm{pool} - \alpha w_{t, k}^m)$
(`6_Experiments.tex` line 244). -/
noncomputable def tbeShareUpdate {K : ℕ} (α : ℝ) (wm : Fin K → ℝ) (k : Fin K) : ℝ :=
  (1 - α) * wm k + (1 / ((K : ℝ) - 1)) * (tbePool α wm - α * wm k)

/-- Unfolding formula for `tbeShareUpdate`. -/
lemma tbeShareUpdate_def {K : ℕ} (α : ℝ) (wm : Fin K → ℝ) (k : Fin K) :
    tbeShareUpdate α wm k =
      (1 - α) * wm k + (1 / ((K : ℝ) - 1)) * (tbePool α wm - α * wm k) := rfl

/-- Subtracting $\alpha w_{t, k}^m$ from `tbePool` equals $\sum_{i \neq k} \alpha w_{t, i}^m$. -/
lemma tbePool_sub_self_eq_sum_erase {K : ℕ} (α : ℝ) (wm : Fin K → ℝ) (k : Fin K) :
    tbePool α wm - α * wm k = ∑ i ∈ Finset.univ.erase k, α * wm i := by
  rw [tbePool_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ k), add_sub_cancel_right]

/-- For $K \ge 2$, $\alpha \in [0, 1]$, and $w_{t, i}^m \ge 0$, $w_{t+1, k}^s \ge 0$. -/
lemma tbeShareUpdate_nonneg {K : ℕ} {α : ℝ} {wm : Fin K → ℝ}
    (hK : 2 ≤ K) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hwm : ∀ i, 0 ≤ wm i) (k : Fin K) :
    0 ≤ tbeShareUpdate α wm k := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  rw [tbeShareUpdate_def, tbePool_sub_self_eq_sum_erase]
  refine add_nonneg (mul_nonneg (by linarith) (hwm k)) (mul_nonneg (by positivity) ?_)
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hα₀ (hwm i)

/-- **Fixed-Share Total Weight Conservation**: for $K \ge 2$,
$\sum_{k=1}^K w_{t+1, k}^s = \sum_{k=1}^K w_{t, k}^m$. -/
theorem sum_tbeShareUpdate_eq {K : ℕ} (hK : 2 ≤ K) (α : ℝ) (wm : Fin K → ℝ) :
    ∑ k : Fin K, tbeShareUpdate α wm k = ∑ k : Fin K, wm k := by
  have hK1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hsum : (∑ k : Fin K, tbeShareUpdate α wm k) =
      (1 - α) * (∑ k : Fin K, wm k) +
        ((1 / ((K : ℝ) - 1)) * ((K : ℝ) - 1)) * (α * ∑ k : Fin K, wm k) := by
    simp only [tbeShareUpdate_def, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, tbePool_eq_mul_sum]
    ring
  rw [hsum, one_div_mul_cancel hK1]
  ring

/-- Whenever `wm` is a probability distribution over $K \ge 2$ experts and $\alpha \in [0, 1]$,
`tbeShareUpdate α wm` is also a probability distribution. -/
lemma isProbDist_tbeShareUpdate {K : ℕ} {α : ℝ} {wm : Fin K → ℝ}
    (hK : 2 ≤ K) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hwm : ProbabilityTheory.IsProbDist wm) :
    ProbabilityTheory.IsProbDist (tbeShareUpdate α wm) :=
  ⟨tbeShareUpdate_nonneg hK hα₀ hα₁ hwm.nonneg,
    by rw [sum_tbeShareUpdate_eq hK, hwm.sum_eq_one]⟩

/-- Clipped link-probability perturbation rule (`6_Experiments.tex` lines 71--78 and 452--460). -/
noncomputable def sbmPerturbLinkProb (θ u ε : ℝ) : ℝ :=
  if 0 ≤ θ + u ∧ θ + u ≤ 1 then θ + u
  else if 1 < θ + u then 1 - ε
  else ε

/-- Unfolding formula for `sbmPerturbLinkProb`. -/
lemma sbmPerturbLinkProb_def (θ u ε : ℝ) :
    sbmPerturbLinkProb θ u ε =
      (if 0 ≤ θ + u ∧ θ + u ≤ 1 then θ + u
      else if 1 < θ + u then 1 - ε
      else ε) := rfl

/-- For every $\epsilon \in [0, 1]$, `sbmPerturbLinkProb θ u ε` lies in $[0, 1]$. -/
lemma sbmPerturbLinkProb_mem_Icc {θ u ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    0 ≤ sbmPerturbLinkProb θ u ε ∧ sbmPerturbLinkProb θ u ε ≤ 1 := by
  rw [sbmPerturbLinkProb_def]
  split_ifs with h1 h2
  · exact h1
  · constructor <;> linarith
  · exact ⟨hε₀, hε₁⟩

/-- Abrupt Level 2 mixture transition $\pi^2 = (\pi_1^1, \pi_2^1 + (\pi_3^1 - \pi_2^1)/3,
\pi_3^1 - (\pi_3^1 - \pi_2^1)/3)$ at $t = 40$ (`6_Experiments.tex` lines 94--99). -/
noncomputable def sbmAbruptMixture2 (π₁ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![π₁ 0, π₁ 1 + (π₁ 2 - π₁ 1) / 3, π₁ 2 - (π₁ 2 - π₁ 1) / 3]

/-- `sbmAbruptMixture2` preserves the sum of mixture components. -/
lemma sum_sbmAbruptMixture2_eq (π₁ : Fin 3 → ℝ) :
    ∑ k : Fin 3, sbmAbruptMixture2 π₁ k = ∑ k : Fin 3, π₁ k := by
  simp [Fin.sum_univ_three, sbmAbruptMixture2]; ring

/-- Level 3 block-splitting mixture transition $\pi^3 = (\pi_1^2, \pi_2^2, 3\pi_3^2/4, \pi_3^2/4)$
from $K = 3$ to $K = 4$ blocks at $t = 60$ (`6_Experiments.tex` lines 101--108 and 441--451). -/
noncomputable def sbmAbruptMixture3 (π₂ : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![π₂ 0, π₂ 1, 3 * π₂ 2 / 4, π₂ 2 / 4]

/-- `sbmAbruptMixture3` preserves the sum of mixture components across the $K = 3 \to 4$ split. -/
lemma sum_sbmAbruptMixture3_eq (π₂ : Fin 3 → ℝ) :
    ∑ k : Fin 4, sbmAbruptMixture3 π₂ k = ∑ k : Fin 3, π₂ k := by
  simp [Fin.sum_univ_four, Fin.sum_univ_three, sbmAbruptMixture3]; ring

/-- The split blocks $k = 3, 4$ satisfy the $3:1$ ratio $\pi_3^3 = 3 \pi_4^3$. -/
lemma sbmAbruptMixture3_split_ratio (π₂ : Fin 3 → ℝ) :
    sbmAbruptMixture3 π₂ 2 = 3 * sbmAbruptMixture3 π₂ 3 := by
  simp [sbmAbruptMixture3]; ring

/-- Target Level 2 mixture $\pi^2 = (\pi_1^1, (\pi_2^1 + \pi_3^1)/2, (\pi_2^1 + \pi_3^1)/2)$ in
Synthetic Dataset 2 (`6_Experiments.tex` lines 436--439). -/
noncomputable def sbmGradualMixture2 (π₁ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![π₁ 0, (π₁ 1 + π₁ 2) / 2, (π₁ 1 + π₁ 2) / 2]

/-- `sbmGradualMixture2` preserves the sum of mixture components. -/
lemma sum_sbmGradualMixture2_eq (π₁ : Fin 3 → ℝ) :
    ∑ k : Fin 3, sbmGradualMixture2 π₁ k = ∑ k : Fin 3, π₁ k := by
  simp [Fin.sum_univ_three, sbmGradualMixture2]; ring

/-- Gradual Level 1 link-probability schedule
$\theta^{1, 2}(t) = \theta^1 + (t - 10)(\theta^2 - \theta^1)/5$ (`6_Experiments.tex` line 470). -/
noncomputable def sbmGradualLinkProb12 (θ₁ θ₂ t : ℝ) : ℝ :=
  θ₁ + (t - 10) * (θ₂ - θ₁) / 5

/-- At $t = 10$, $\theta^{1, 2}(10) = \theta^1$. -/
@[simp, grind =]
lemma sbmGradualLinkProb12_at_ten (θ₁ θ₂ : ℝ) : sbmGradualLinkProb12 θ₁ θ₂ 10 = θ₁ := by
  unfold sbmGradualLinkProb12; ring

/-- At $t = 15$, $\theta^{1, 2}(15) = \theta^2$. -/
@[simp, grind =]
lemma sbmGradualLinkProb12_at_fifteen (θ₁ θ₂ : ℝ) : sbmGradualLinkProb12 θ₁ θ₂ 15 = θ₂ := by
  unfold sbmGradualLinkProb12; ring

/-- Gradual Level 2 mixture schedule $\pi^{1, 2}(t)$ for $t \in [35, 40]$ (`6_Experiments.tex`
lines 476--481). -/
noncomputable def sbmGradualMixture12 (π₁ : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![π₁ 0, π₁ 1 + (t - 35) * (π₁ 2 - π₁ 1) / 10, π₁ 2 - (t - 35) * (π₁ 2 - π₁ 1) / 10]

/-- `sbmGradualMixture12` conserves the mixture sum for every $t \in \mathbb{R}$. -/
lemma sum_sbmGradualMixture12_eq (π₁ : Fin 3 → ℝ) (t : ℝ) :
    ∑ k : Fin 3, sbmGradualMixture12 π₁ t k = ∑ k : Fin 3, π₁ k := by
  simp [Fin.sum_univ_three, sbmGradualMixture12]; ring

/-- At $t = 35$, $\pi^{1, 2}(35) = \pi^1$. -/
lemma sbmGradualMixture12_at_35 (π₁ : Fin 3 → ℝ) : sbmGradualMixture12 π₁ 35 = π₁ := by
  ext k; fin_cases k <;> simp [sbmGradualMixture12]

/-- At $t = 40$, $\pi^{1, 2}(40) = \pi^2$ (`sbmGradualMixture2`). -/
lemma sbmGradualMixture12_at_40 (π₁ : Fin 3 → ℝ) :
    sbmGradualMixture12 π₁ 40 = sbmGradualMixture2 π₁ := by
  ext k; fin_cases k <;> simp [sbmGradualMixture12, sbmGradualMixture2] <;> ring

/-- Gradual Level 3 mixture schedule $\pi^{2, 3}(t)$ for $t \in [60, 70]$ (`6_Experiments.tex`
lines 488--495). -/
noncomputable def sbmGradualMixture23 (π₂ : Fin 3 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  ![π₂ 0, π₂ 1, π₂ 2 - (t - 60) * π₂ 2 / 40, (t - 60) * π₂ 2 / 40]

/-- `sbmGradualMixture23` conserves the mixture sum for every $t \in \mathbb{R}$. -/
lemma sum_sbmGradualMixture23_eq (π₂ : Fin 3 → ℝ) (t : ℝ) :
    ∑ k : Fin 4, sbmGradualMixture23 π₂ t k = ∑ k : Fin 3, π₂ k := by
  simp [Fin.sum_univ_four, Fin.sum_univ_three, sbmGradualMixture23]; ring

/-- At $t = 60$, $\pi^{2, 3}(60) = (\pi_1^2, \pi_2^2, \pi_3^2, 0)$. -/
lemma sbmGradualMixture23_at_60 (π₂ : Fin 3 → ℝ) :
    sbmGradualMixture23 π₂ 60 = ![π₂ 0, π₂ 1, π₂ 2, 0] := by
  ext k; fin_cases k <;> simp [sbmGradualMixture23]

/-- At $t = 70$, $\pi^{2, 3}(70) = \pi^3$ (`sbmAbruptMixture3`) with $3:1$ split ratio. -/
lemma sbmGradualMixture23_at_70 (π₂ : Fin 3 → ℝ) :
    sbmGradualMixture23 π₂ 70 = sbmAbruptMixture3 π₂ := by
  ext k; fin_cases k <;> simp [sbmGradualMixture23, sbmAbruptMixture3] <;> ring

end FixedShareAndSBMTransitions

/-! ### Section 6.3: Joint Intended-Domain Non-Vacuity of the Hierarchical Detection Framework -/

section JointNonVacuity

/-- Full-window latent variable model on $(\mathrm{Fin}\,2 \times \mathrm{Fin}\,2)$ over
$M = \mathrm{Fin}\,2$ with parameter spaces $\Theta_1(m) = \Theta_2(m) = \mathrm{Fin}\,2$. -/
noncomputable def binaryFullWindowLVM :
    LatentVariableModel (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2)
      (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  condDist := fun _ θ₁ _ x ↦ if x.1 = θ₁ then (1 / 2 : ℝ) else 0
  latentDist := fun _ θ₂ z ↦ if z.1 = θ₂ then (1 / 2 : ℝ) else 0
  isProbDist_condDist := by
    intro _ θ₁ _
    refine ⟨fun x ↦ by dsimp; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_prod_type]
    fin_cases θ₁ <;> simp
  isProbDist_latentDist := by
    intro _ θ₂
    refine ⟨fun z ↦ by dsimp; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_prod_type]
    fin_cases θ₂ <;> simp
  mleCond := fun _ x _ ↦ x.1
  mleLatent := fun _ z ↦ z.1
  le_mleCond := by
    intro _ x _ θ₁; simp only [↓reduceIte]; split_ifs <;> norm_num
  le_mleLatent := by
    intro _ z θ₂; simp only [↓reduceIte]; split_ifs <;> norm_num
  mleCond_pos := by intro _ x _; simp
  mleLatent_pos := by intro _ z; simp

/-- In `binaryFullWindowLVM`, $C_{X \mid z}(m) = 2$. -/
@[simp, grind =]
lemma binaryFullWindowLVM_condParamComplexity (m : Fin 2) (z : Fin 2 × Fin 2) :
    binaryFullWindowLVM.condParamComplexity m z = 2 := by
  simp only [LatentVariableModel.condParamComplexity_def, binaryFullWindowLVM, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- In `binaryFullWindowLVM`, $C_{X \mid Z}(m) = 2$. -/
@[simp, grind =]
lemma binaryFullWindowLVM_maxCondParamComplexity (m : Fin 2) :
    binaryFullWindowLVM.maxCondParamComplexity m = 2 := by
  rw [LatentVariableModel.maxCondParamComplexity_def]
  simp [binaryFullWindowLVM_condParamComplexity]

/-- In `binaryFullWindowLVM`, $C_Z(m) = 2$. -/
@[simp, grind =]
lemma binaryFullWindowLVM_latentParamComplexity (m : Fin 2) :
    binaryFullWindowLVM.latentParamComplexity m = 2 := by
  simp only [LatentVariableModel.latentParamComplexity_def, binaryFullWindowLVM, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  norm_num

/-- **Joint Intended-Domain Non-Vacuity Theorem**: on `binaryFullWindowLVM` and
`binaryPointMassLVM` ($|M| = 2 \ge 2$, $h = 2$, uniform single-model code-length $L(M) = \log 2$,
Krichevsky--Trofimov joint model code-length $L(M_1, M_2)$, and confidence parameters
$\delta_{X \mid Z} = \delta_Z = 0.05 = 1/20$), all hypotheses and conclusions of the hierarchical
decomposition and Level 1--2 Type I error bounds hold simultaneously. -/
theorem joint_hierarchical_detection_nonvacuity :
    let modelLen : Fin 2 → ℝ := fun _ ↦ Real.log (Fintype.card (Fin 2))
    let α : ℝ := ktEstimator 0 1
    let pairLen : Fin 2 → Fin 2 → ℝ := ktJointModelCodeLength modelLen 2 α
    let δ : ℝ := 1 / 20
    IsKraftCodeLength modelLen ∧
      IsKraftCodeLength (fun p : Fin 2 × Fin 2 ↦ pairLen p.1 p.2) ∧
      (∀ m : Fin 2, 1 < binaryFullWindowLVM.maxCondParamComplexity m ∧
        1 < binaryFullWindowLVM.latentParamComplexity m) ∧
      (∀ m : Fin 2, 0 < level1Threshold 2 binaryFullWindowLVM m δ ∧
        0 < level2Threshold 2 binaryFullWindowLVM m δ) ∧
      (∀ xMinus xPlus zMinus zPlus : Fin 2,
        dnmlChangeStat 2 binaryFullWindowLVM binaryPointMassLVM modelLen pairLen
            xMinus xPlus zMinus zPlus =
          estimatedLevel1ChangeStat 2 binaryFullWindowLVM binaryPointMassLVM modelLen pairLen
              xMinus xPlus zMinus zPlus +
            estimatedLevel2ChangeStat 2 binaryFullWindowLVM binaryPointMassLVM modelLen pairLen
              xMinus xPlus zMinus zPlus +
            estimatedModelCodeDiff 2 binaryFullWindowLVM binaryPointMassLVM modelLen pairLen
              xMinus xPlus zMinus zPlus) ∧
      (∀ (m : Fin 2) (θ₁ θ₂ : Fin 2),
        level1TypeIErrorProbJoint 2 binaryFullWindowLVM binaryPointMassLVM m θ₁ θ₂
            (level1Threshold 2 binaryFullWindowLVM m δ) ≤ δ ∧
          level2TypeIErrorProbJoint 2 binaryFullWindowLVM binaryPointMassLVM m θ₁ θ₂
            (level2Threshold 2 binaryFullWindowLVM m δ) ≤ δ) := by
  intro modelLen α pairLen δ
  have hModelKraft : IsKraftCodeLength modelLen := isKraftCodeLength_const_log_card (Fin 2)
  have hα : 0 < α ∧ α < 1 := ktEstimator_mem_Ioo (Nat.zero_le 1)
  have hPairKraft : IsKraftCodeLength (fun p : Fin 2 × Fin 2 ↦ pairLen p.1 p.2) :=
    isKraftCodeLength_ktJointModelCodeLength hModelKraft (Fintype.card_fin 2)
      (by decide) hα.1 hα.2
  have hδ₀ : (0 : ℝ) < δ := by norm_num [δ]
  have hδ₁ : δ < 1 := by norm_num [δ]
  have hh : 0 < (2 : ℕ) := by decide
  refine ⟨hModelKraft, hPairKraft, ?_, ?_, ?_, ?_⟩
  · intro m
    simp [binaryFullWindowLVM_maxCondParamComplexity, binaryFullWindowLVM_latentParamComplexity]
  · intro m
    exact ⟨level1Threshold_pos hh binaryFullWindowLVM m hδ₀ hδ₁,
      level2Threshold_pos hh binaryFullWindowLVM m hδ₀ hδ₁⟩
  · intro xMinus xPlus zMinus zPlus
    exact dnmlChangeStat_eq_hierarchical_decomposition 2 binaryFullWindowLVM binaryPointMassLVM
      modelLen pairLen xMinus xPlus zMinus zPlus
  · intro m θ₁ θ₂
    exact ⟨level1TypeIErrorProbJoint_le_delta hh binaryFullWindowLVM binaryPointMassLVM m θ₁ θ₂
        hδ₀ (le_refl _),
      level2TypeIErrorProbJoint_le_delta hh binaryFullWindowLVM binaryPointMassLVM m θ₁ θ₂
        hδ₀ (le_refl _)⟩

end JointNonVacuity

end Papers.arxiv_2011_09465
