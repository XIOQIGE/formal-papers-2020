module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2001_01098.MagnusRecursion

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FiniteDimIto
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Papers.arxiv_2001_01098.OneDimItoIBP

/-!
# Time-Dependent Upper-Triangular Stochastic Magnus Benchmark (`q = 1`)

Formalization of Section 3.3 (`\label{subsec:Auppertriang}`, `\label{eq:AB_upper_triangular}`) of
Kamm, Pagliarani, and Pascucci, *On the stochastic Magnus expansion and its application to SPDEs*
(`arXiv:2001.01098v5`), under standard Lean axioms:

1. **Benchmark diffusion matrix and closed-form solution**:
   `upperTriangA`, `upperTriangA_def`, `isBoundedProgMatrixProcess_upperTriangA`,
   `upperTriangSol`, `upperTriangSol_def`, `upperTriangSol_ae_eq_pathwise`,
   `upperTriangSol_ae_integral_eq`, `upperTriangSol_isLinearSDESolution`.
2. **Explicit stochastic Magnus terms of orders 1–3**:
   `magnusTerm_upperTriang_one`, `magnusTerm_upperTriang_two`, `magnusTerm_upperTriang_three`.
3. **Exact spectral norm formula**:
   `l2_opNorm_upperTriangA` (`\snorm{A_t} = \sqrt{(t^2 + \sqrt{t^4 + 10 t^2 + 9} + 5) / 2}`).

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  - Section 3.3 (`\label{subsec:Auppertriang}`, `\label{eq:AB_upper_triangular}`):
    `upperTriangA`, `upperTriangSol`, `upperTriangSol_ae_eq_pathwise`,
    `upperTriangSol_ae_integral_eq`, `upperTriangSol_isLinearSDESolution`,
    `magnusTerm_upperTriang_one`, `magnusTerm_upperTriang_two`, `magnusTerm_upperTriang_three`,
    `l2_opNorm_upperTriangA`.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}

/-! ### 1. Upper-Triangular Benchmark Coefficient and Closed-Form Solution -/

section UpperTriangularSolution

/-- Time-dependent upper-triangular diffusion matrix `A_t = ![![2, t], ![0, -1]]`
(`\label{eq:AB_upper_triangular}`). -/
def upperTriangA (t : ℝ≥0) (_ : Ω) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2, (t : ℝ)], ![0, -1]]

/-- Definitional expansion of `upperTriangA`. -/
theorem upperTriangA_def (t : ℝ≥0) (ω : Ω) :
    upperTriangA t ω = ![![2, (t : ℝ)], ![0, -1]] := by
  unfold upperTriangA; rfl

private lemma continuous_upperTriangA_time :
    Continuous (fun t : ℝ≥0 ↦ ![![2, (t : ℝ)], ![0, -1]] : ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ) :=
  continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp [NNReal.continuous_coe, continuous_const]

private lemma isProgressive_upperTriangA : IsProgressive ℱ (upperTriangA (Ω := Ω)) := fun t ↦ by
  let : MeasurableSpace Ω := ℱ t
  rw [show (upperTriangA (Ω := Ω)) = fun (t : ℝ≥0) (_ : Ω) ↦
      (![![2, (t : ℝ)], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℝ) from funext₂ upperTriangA_def]
  exact continuous_upperTriangA_time.measurable.comp
    (measurable_subtype_coe.comp measurable_fst)

/-- `upperTriangA` is a bounded progressively measurable matrix process on `[0, T]`. -/
theorem isBoundedProgMatrixProcess_upperTriangA [SFinite P] (T : ℝ≥0) :
    IsBoundedProgMatrixProcess ℱ P T (upperTriangA (Ω := Ω)) := by
  refine (IsBoundedProgMatrixProcess.of_forall_le (ℱ := ℱ) (P := P) (T := T)
    isProgressive_upperTriangA (K := Real.sqrt (5 + (T : ℝ) ^ 2)) fun s hs ω ↦ ?_).1
  rw [Matrix.matrixFrobNorm_def, upperTriangA_def]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    sq_abs]
  have hs' : (s : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by nlinarith [s.coe_nonneg, show (s : ℝ) ≤ T from hs]
  linarith

/-- Explicit closed-form solution `X_t` for the upper-triangular benchmark SDE
`dX_t = upperTriangA_t X_t dW_t`, `X_0 = I_2` (`\label{subsec:Auppertriang}`). -/
def upperTriangSol {W : Fin 1 → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (t : ℝ≥0) (ω : Ω) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![Real.exp (2 * (W 0 t ω - (t : ℝ))),
      Real.exp (2 * (W 0 t ω - (t : ℝ))) *
        ((hW.coord_isFilteredPreBrownianReal 0).localItoIntegral
            (fun s ω' ↦ (s : ℝ) *
              Real.exp (-3 * predictableLeftSample (W 0) s ω' + (3 / 2 : ℝ) * (s : ℝ))) t ω -
          2 * ∫ s in Iic t, (s : ℝ) *
            Real.exp (-3 * predictableLeftSample (W 0) s ω + (3 / 2 : ℝ) * (s : ℝ)) ∂nnvolume)],
    ![0, Real.exp (-(W 0 t ω + (2⁻¹ : ℝ) * (t : ℝ)))]]

/-- Definitional expansion of `upperTriangSol`. -/
theorem upperTriangSol_def {W : Fin 1 → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (t : ℝ≥0) (ω : Ω) :
    upperTriangSol hW t ω =
      ![![Real.exp (2 * (W 0 t ω - (t : ℝ))),
          Real.exp (2 * (W 0 t ω - (t : ℝ))) *
            ((hW.coord_isFilteredPreBrownianReal 0).localItoIntegral
                (fun s ω' ↦ (s : ℝ) *
                  Real.exp (-3 * predictableLeftSample (W 0) s ω' + (3 / 2 : ℝ) * (s : ℝ))) t ω -
              2 * ∫ s in Iic t, (s : ℝ) *
                Real.exp (-3 * predictableLeftSample (W 0) s ω + (3 / 2 : ℝ) * (s : ℝ))
                  ∂nnvolume)],
        ![0, Real.exp (-(W 0 t ω + (2⁻¹ : ℝ) * (t : ℝ)))]] := by
  unfold upperTriangSol; rfl

/-- `upperTriangSol` agrees `P`-almost surely simultaneously for all `t : ℝ≥0` with the
pathwise `W 0 s ω` drift-integral expression (`magnus_final.tex`, lines 2899–2934). -/
theorem upperTriangSol_ae_eq_pathwise {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      upperTriangSol hW t ω =
        ![![Real.exp (2 * (W 0 t ω - (t : ℝ))),
            Real.exp (2 * (W 0 t ω - (t : ℝ))) *
              ((hW.coord_isFilteredPreBrownianReal 0).localItoIntegral
                  (fun s ω' ↦ (s : ℝ) *
                    Real.exp (-3 * predictableLeftSample (W 0) s ω' + (3 / 2 : ℝ) * (s : ℝ))) t ω -
                2 * ∫ s in Iic t,
                  (s : ℝ) * Real.exp (-3 * W 0 s ω + (3 / 2 : ℝ) * (s : ℝ)) ∂nnvolume)],
          ![0, Real.exp (-(W 0 t ω + (2⁻¹ : ℝ) * (t : ℝ)))]] := by
  filter_upwards [hc 0] with ω hcω t
  have hint :
      (∫ s in Iic t, (s : ℝ) *
          Real.exp (-3 * predictableLeftSample (W 0) s ω + (3 / 2 : ℝ) * (s : ℝ)) ∂nnvolume) =
        ∫ s in Iic t, (s : ℝ) * Real.exp (-3 * W 0 s ω + (3 / 2 : ℝ) * (s : ℝ)) ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
      rw [predictableLeftSample_eq_of_continuous hcω s]
  rw [upperTriangSol_def, hint]

private lemma exp_gbm_ito {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (c : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Real.exp (c * W t ω - (c ^ 2 / 2) * (t : ℝ)) = 1 +
        hW.localItoIntegral (fun s ω' ↦
          c * Real.exp (c * predictableLeftSample W s ω' - (c ^ 2 / 2) * (s : ℝ))) t ω := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let L : (Fin 2 → ℝ) →L[ℝ] ℝ := c • p0 - (c ^ 2 / 2) • p1
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.exp (L x)
  have hF : ContDiff ℝ 2 F := Real.contDiff_exp.comp L.contDiff
  have hfderiv (x v : Fin 2 → ℝ) : fderiv ℝ F x v = F x * L v := by
    have hd : HasFDerivAt F (F x • L) x :=
      (Real.hasDerivAt_exp (L x)).comp_hasFDerivAt x L.hasFDerivAt
    rw [hd.fderiv]; simp [smul_eq_mul]
  have hfderiv2 (x v : Fin 2 → ℝ) : fderiv ℝ (fderiv ℝ F) x v v = F x * (L v) ^ 2 := by
    have hEq : fderiv ℝ F = fun y ↦ F y • L := by ext y w; simp [hfderiv, smul_eq_mul]
    have hdF : HasFDerivAt (fderiv ℝ F) ((F x • L).smulRight L) x := by
      rw [hEq]
      exact ((Real.hasDerivAt_exp (L x)).comp_hasFDerivAt x L.hasFDerivAt).smul_const L
    rw [hdF.fderiv]; simp [sq, mul_assoc]
  filter_upwards [ito_formula_W_integral_drift hW hc (g := fun _ _ ↦ (1 : ℝ))
      stronglyMeasurable_const (.of_forall fun _ ↦ continuous_const) hF] with ω hω t
  have hit := hω t
  have hV (s : ℝ≥0) : ∫ _ in Iic s, (1 : ℝ) ∂nnvolume = (s : ℝ) := by
    rw [setIntegral_Iic_const, mul_one]
  simp only [hV, hfderiv, hfderiv2] at hit
  simp only [F, L, sub_apply, smul_apply, p0, p1, ContinuousLinearMap.proj_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_zero, mul_one, sub_zero, zero_sub,
    Real.exp_zero] at hit
  have h0 : (∫ s in Iic t,
      (Real.exp (c * W s ω - c ^ 2 / 2 * (s : ℝ)) * -(c ^ 2 / 2) +
        (1 / 2 : ℝ) * (Real.exp (c * W s ω - c ^ 2 / 2 * (s : ℝ)) * c ^ 2)) ∂nnvolume) = 0 := by
    rw [show (fun s : ℝ≥0 ↦
        Real.exp (c * W s ω - c ^ 2 / 2 * (s : ℝ)) * -(c ^ 2 / 2) +
          (1 / 2 : ℝ) * (Real.exp (c * W s ω - c ^ 2 / 2 * (s : ℝ)) * c ^ 2)) = fun _ ↦ 0 from
      funext fun _ ↦ by ring, integral_zero]
  rw [h0, add_zero] at hit
  have heq : (fun s ω' ↦ Real.exp (c * predictableLeftSample W s ω' - c ^ 2 / 2 * (s : ℝ)) * c) =
      fun s ω' ↦ c * Real.exp (c * predictableLeftSample W s ω' - c ^ 2 / 2 * (s : ℝ)) := by
    ext s ω'; ring
  rw [heq] at hit; linarith

/-- Explicit closed-form SDE integral equation for the upper-triangular benchmark
`dX_t = upperTriangA_t X_t dW_t`, `X_0 = I_2` (`\label{subsec:Auppertriang}`). -/
theorem upperTriangSol_ae_integral_eq {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0) :
    (∀ t ≤ T, Measurable[ℱ t] (upperTriangSol hW t)) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ upperTriangSol hW t ω) (Icc 0 T)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, upperTriangSol hW t ω = 1 + matLocalItoIntegral hW
        (fun _ s ω' ↦ if s ≤ T then progToPredMatrix ℱ (upperTriangA (Ω := Ω)) s ω' *
          predictableLeftSample (fun u ω'' ↦ upperTriangSol hW (min u T) ω'') s ω' else 0)
        t ω) := by
  have := hW.isProbabilityMeasure
  let hW0 := hW.coord_isFilteredPreBrownianReal 0
  let X11 : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (2 * (W 0 t ω - (t : ℝ)))
  let X11_p : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (2 * (predictableLeftSample (W 0) t ω - (t : ℝ)))
  let X22 : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (-(W 0 t ω + (2⁻¹ : ℝ) * (t : ℝ)))
  let g : ℝ≥0 → Ω → ℝ := fun s ω ↦
    (s : ℝ) * Real.exp (-3 * predictableLeftSample (W 0) s ω + (3 / 2 : ℝ) * (s : ℝ))
  let I : ℝ≥0 → Ω → ℝ := hW0.localItoIntegral g
  let J : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in Iic t, g s ω ∂nnvolume
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ I t ω - 2 * J t ω
  have hWp := isStronglyPredictable_predictableLeftSample_real hW0.adapted
  have hWc := ae_continuous_predictableLeftSample_real (hc 0)
  have hdet_coe : IsStronglyPredictable ℱ (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) :=
    isStronglyPredictable_deterministic_of_continuous NNReal.continuous_coe
  have hg_pred : IsStronglyPredictable ℱ g :=
    hdet_coe.mul (Real.continuous_exp.comp_stronglyMeasurable
      ((stronglyMeasurable_const.mul hWp).add
        (isStronglyPredictable_deterministic_of_continuous
          (continuous_const.mul NNReal.continuous_coe))))
  have hg_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ g s ω) :=
    hWc.mono fun _ hcω ↦ NNReal.continuous_coe.mul
      (Real.continuous_exp.comp ((continuous_const.mul hcω).add
        (continuous_const.mul NNReal.continuous_coe)))
  have hg_lbi : LocallyBrownianIntegrable ℱ P g :=
    locallyBrownianIntegrable_of_ae_continuous hg_pred hg_cont
  have hX11_p_pred : IsStronglyPredictable ℱ X11_p :=
    Real.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul (hWp.sub hdet_coe))
  have hX11_p_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X11_p t ω) :=
    hWc.mono fun _ hcω ↦ Real.continuous_exp.comp
      (continuous_const.mul (hcω.sub NNReal.continuous_coe))
  have hI_pred : IsStronglyPredictable ℱ I := hW0.isStronglyPredictable_localItoIntegral g
  have hI_ad : Adapted ℱ I := fun t ↦ (hI_pred.stronglyAdapted t).measurable
  have hJ_pred : IsStronglyPredictable ℱ J := isStronglyPredictable_integral_Iic hg_pred
  have hJ_ad : Adapted ℱ J := fun t ↦ (hJ_pred.stronglyAdapted t).measurable
  have hZ_pred : IsStronglyPredictable ℱ Z := hI_pred.sub (stronglyMeasurable_const.mul hJ_pred)
  have hI_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω) :=
    hW0.ae_continuous_localItoIntegral (hc 0) hg_lbi
  have hJ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ J t ω) :=
    hg_cont.mono fun _ hcω ↦ continuous_integral_Iic_of_continuous hcω
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω) := by
    filter_upwards [hI_cont, hJ_cont] with ω hcI hcJ
    exact hcI.sub (continuous_const.mul hcJ)
  have hX11_ad : Adapted ℱ X11 := fun t ↦
    Real.continuous_exp.measurable.comp
      (measurable_const.mul ((hW0.adapted t).sub measurable_const))
  have hX22_ad : Adapted ℱ X22 := fun t ↦
    Real.continuous_exp.measurable.comp ((hW0.adapted t).add measurable_const).neg
  have hX_ad : Adapted ℱ (upperTriangSol hW) := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    rw [show upperTriangSol hW t = fun ω ↦
        ![![X11 t ω, X11 t ω * (I t ω - 2 * J t ω)], ![0, X22 t ω]] from
      funext fun ω ↦ upperTriangSol_def hW t ω]
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact hX11_ad t
    · exact (hX11_ad t).mul ((hI_ad t).sub (measurable_const.mul (hJ_ad t)))
    · exact measurable_const
    · exact hX22_ad t
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ upperTriangSol hW t ω) := by
    filter_upwards [hc 0, hI_cont, hJ_cont] with ω hc0 hcI hcJ
    rw [show (fun t ↦ upperTriangSol hW t ω) = fun t ↦
        ![![X11 t ω, X11 t ω * Z t ω], ![0, X22 t ω]] from
      funext fun t ↦ upperTriangSol_def hW t ω]
    have hc11 : Continuous (fun t ↦ X11 t ω) :=
      Real.continuous_exp.comp (continuous_const.mul (hc0.sub NNReal.continuous_coe))
    have hc22 : Continuous (fun t ↦ X22 t ω) :=
      Real.continuous_exp.comp ((hc0.add (continuous_const.mul NNReal.continuous_coe)).neg)
    have hcZ : Continuous (fun t ↦ Z t ω) := hcI.sub (continuous_const.mul hcJ)
    exact continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦ by
      fin_cases i <;> fin_cases j
      · exact hc11
      · exact hc11.mul hcZ
      · exact continuous_const
      · exact hc22
  refine ⟨fun t _ ↦ hX_ad t, hX_cont.mono fun _ hcω ↦ hcω.continuousOn, ?_⟩
  let σ_rhs : Fin 1 → ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℝ := fun _ s ω' ↦
    if s ≤ T then progToPredMatrix ℱ (upperTriangA (Ω := Ω)) s ω' *
      predictableLeftSample (fun u ω'' ↦ upperTriangSol hW (min u T) ω'') s ω' else 0
  have hσ_rhs_lbi (a b : Fin 2) :
      LocallyBrownianIntegrable ℱ P (fun s ω ↦ σ_rhs 0 s ω a b) := by
    have hAp := isStronglyPredictable_progToPredMatrix (ℱ := ℱ) (isProgressive_upperTriangA)
    have hXp := isStronglyPredictable_predictableLeftSample
      (X := fun u ω' ↦ upperTriangSol hW (min u T) ω') fun t ↦
      (hX_ad (min t T)).mono (ℱ.mono (min_le_left t T)) le_rfl |>.stronglyMeasurable
    have hpred : IsStronglyPredictable ℱ (fun s ω ↦ σ_rhs 0 s ω a b) := by
      have heq : (fun s ω ↦ σ_rhs 0 s ω a b) = fun s ω ↦ if s ≤ T then
          (progToPredMatrix ℱ (upperTriangA (Ω := Ω)) s ω *
            predictableLeftSample (fun u ω' ↦ upperTriangSol hW (min u T) ω') s ω) a b
          else 0 := by
        ext s ω; simp only [σ_rhs]; split_ifs <;> rfl
      have hmul_pred : IsStronglyPredictable ℱ (fun s ω ↦
          (progToPredMatrix ℱ (upperTriangA (Ω := Ω)) s ω *
            predictableLeftSample (fun u ω' ↦ upperTriangSol hW (min u T) ω') s ω) a b) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact ((continuous_apply b).comp (continuous_apply a)).comp_stronglyMeasurable
          (hAp.mul hXp)
      rw [heq]; exact isStronglyPredictable_ite_le_Iic T hmul_pred
    refine ⟨hpred, ?_⟩
    filter_upwards [hX_cont] with ω hcXω S
    have : IsFiniteMeasure ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
      rw [comap_volume_restrict_Ioc_eq_nnvolume S, ← nnvolume_restrict_Iic_eq_Ioc]
      exact isFiniteMeasure_nnvolume_restrict_Iic S
    have hcontA : Continuous (fun t ↦ upperTriangA t ω) := by
      rw [show (fun t ↦ upperTriangA t ω) = fun (t : ℝ≥0) ↦
          (![![2, (t : ℝ)], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℝ) from
        funext fun t ↦ upperTriangA_def t ω]
      exact continuous_upperTriangA_time
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hcontA.mul hcXω).continuousOn (s := Icc 0 T))
    refine (memLp_top_of_bound (((hpred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (max K 0) ?_).mono_exponent
      le_top
    rw [comap_volume_restrict_Ioc_eq_nnvolume S]
    filter_upwards [(progToPredMatrix_ae_eq_time (ℱ := ℱ) isProgressive_upperTriangA ω).filter_mono
      (ae_mono Measure.restrict_le_self)] with s hAs
    by_cases hs : s ≤ T
    · simp only [Function.comp_apply, Function.uncurry, id_eq, σ_rhs, hs, ↓reduceIte, hAs]
      have hXc : Continuous (fun u ↦ upperTriangSol hW (min u T) ω) :=
        hcXω.comp (continuous_id.min continuous_const)
      rw [predictableLeftSample_eq_of_continuous hXc s, min_eq_left hs]
      exact (Matrix.norm_apply_le_l2_opNorm _ a b).trans
        ((hK s ⟨zero_le, hs⟩).trans (le_max_left K 0))
    · simp only [Function.comp_apply, Function.uncurry, id_eq, σ_rhs, hs, ↓reduceIte,
        Matrix.zero_apply, norm_zero, le_max_right]
  let σ00 : ℝ≥0 → Ω → ℝ := fun s ω' ↦ 2 * X11_p s ω'
  let σ11 : ℝ≥0 → Ω → ℝ := fun s ω' ↦
    (-1 : ℝ) * Real.exp ((-1 : ℝ) * predictableLeftSample (W 0) s ω' -
      ((-1 : ℝ) ^ 2 / 2) * (s : ℝ))
  let σ01 : ℝ≥0 → Ω → ℝ := fun s ω' ↦ 2 * X11_p s ω' * Z s ω' + X11_p s ω' * g s ω'
  have hσ00_lbi : LocallyBrownianIntegrable ℱ P σ00 :=
    locallyBrownianIntegrable_of_ae_continuous (stronglyMeasurable_const.mul hX11_p_pred)
      (hX11_p_cont.mono fun _ hcω ↦ continuous_const.mul hcω)
  have hσ11_lbi : LocallyBrownianIntegrable ℱ P σ11 :=
    locallyBrownianIntegrable_of_ae_continuous
      (stronglyMeasurable_const.mul (Real.continuous_exp.comp_stronglyMeasurable
        ((stronglyMeasurable_const.mul hWp).sub (stronglyMeasurable_const.mul hdet_coe))))
      (hWc.mono fun _ hcω ↦ continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul hcω).sub (continuous_const.mul NNReal.continuous_coe))))
  have hσ01_lbi : LocallyBrownianIntegrable ℱ P σ01 :=
    locallyBrownianIntegrable_of_ae_continuous
      (((stronglyMeasurable_const.mul hX11_p_pred).mul hZ_pred).add (hX11_p_pred.mul hg_pred))
      (by
        filter_upwards [hX11_p_cont, hZ_cont, hg_cont] with ω hc1 hcZ hcg
        exact ((continuous_const.mul hc1).mul hcZ).add (hc1.mul hcg))
  have h00_ae := ae_localItoIntegral_eq_on_Iic hW0 (hc 0) T hσ00_lbi (hσ_rhs_lbi 0 0) (by
    filter_upwards [hc 0, hX_cont] with ω hc0 hcXω
    filter_upwards [(progToPredMatrix_ae_eq_time (ℱ := ℱ) isProgressive_upperTriangA ω).filter_mono
        (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Iic] with s hAs hs
    have hsT : s ≤ T := Set.mem_Iic.mp hs
    have hXc : Continuous (fun u ↦ upperTriangSol hW (min u T) ω) :=
      hcXω.comp (continuous_id.min continuous_const)
    dsimp only [σ_rhs]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT h, Matrix.mul_apply, Fin.sum_univ_two, hAs,
      predictableLeftSample_eq_of_continuous hXc s, min_eq_left hsT, upperTriangA_def,
      upperTriangSol_def]
    dsimp only [σ00, X11_p]
    rw [predictableLeftSample_eq_of_continuous hc0 s]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero])
  have h11_ae := ae_localItoIntegral_eq_on_Iic hW0 (hc 0) T hσ11_lbi (hσ_rhs_lbi 1 1) (by
    filter_upwards [hc 0, hX_cont] with ω hc0 hcXω
    filter_upwards [(progToPredMatrix_ae_eq_time (ℱ := ℱ) isProgressive_upperTriangA ω).filter_mono
        (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Iic] with s hAs hs
    have hsT : s ≤ T := Set.mem_Iic.mp hs
    have hXc : Continuous (fun u ↦ upperTriangSol hW (min u T) ω) :=
      hcXω.comp (continuous_id.min continuous_const)
    dsimp only [σ_rhs]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT h, Matrix.mul_apply, Fin.sum_univ_two, hAs,
      predictableLeftSample_eq_of_continuous hXc s, min_eq_left hsT, upperTriangA_def,
      upperTriangSol_def]
    dsimp only [σ11]
    rw [predictableLeftSample_eq_of_continuous hc0 s]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add]
    congr 2; ring)
  have h0_lbi : LocallyBrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)).mpr stronglyMeasurable_const
  have h10_ae := ae_localItoIntegral_eq_on_Iic hW0 (hc 0) T h0_lbi (hσ_rhs_lbi 1 0) (by
    filter_upwards [hX_cont] with ω hcXω
    filter_upwards [(progToPredMatrix_ae_eq_time (ℱ := ℱ) isProgressive_upperTriangA ω).filter_mono
        (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Iic] with s hAs hs
    have hsT : s ≤ T := Set.mem_Iic.mp hs
    have hXc : Continuous (fun u ↦ upperTriangSol hW (min u T) ω) :=
      hcXω.comp (continuous_id.min continuous_const)
    dsimp only [σ_rhs]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT h, Matrix.mul_apply, Fin.sum_univ_two, hAs,
      predictableLeftSample_eq_of_continuous hXc s, min_eq_left hsT, upperTriangA_def,
      upperTriangSol_def]
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero,
      add_zero])
  have h01_ae := ae_localItoIntegral_eq_on_Iic hW0 (hc 0) T hσ01_lbi (hσ_rhs_lbi 0 1) (by
    filter_upwards [hc 0, hX_cont] with ω hc0 hcXω
    filter_upwards [(progToPredMatrix_ae_eq_time (ℱ := ℱ) isProgressive_upperTriangA ω).filter_mono
        (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Iic] with s hAs hs
    have hsT : s ≤ T := Set.mem_Iic.mp hs
    have hXc : Continuous (fun u ↦ upperTriangSol hW (min u T) ω) :=
      hcXω.comp (continuous_id.min continuous_const)
    dsimp only [σ_rhs]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hsT h, Matrix.mul_apply, Fin.sum_univ_two, hAs,
      predictableLeftSample_eq_of_continuous hXc s, min_eq_left hsT, upperTriangA_def,
      upperTriangSol_def]
    dsimp only [σ01, X11_p, g, Z, I, J]
    rw [predictableLeftSample_eq_of_continuous hc0 s]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hexp : Real.exp (2 * (W 0 s ω - (s : ℝ))) *
        Real.exp (-3 * W 0 s ω + (3 / 2 : ℝ) * (s : ℝ)) =
        Real.exp (-(W 0 s ω + (2⁻¹ : ℝ) * (s : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hint_eq : (∫ u in Iic s, (u : ℝ) *
          Real.exp (-3 * predictableLeftSample (W 0) u ω + (3 / 2 : ℝ) * (u : ℝ)) ∂nnvolume) =
        ∫ u in Iic s, (u : ℝ) * Real.exp (-3 * W 0 u ω + (3 / 2 : ℝ) * (u : ℝ)) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by
        rw [predictableLeftSample_eq_of_continuous hc0 u]
    rw [mul_assoc, mul_left_comm (Real.exp (2 * (W 0 s ω - (s : ℝ)))) (s : ℝ), hexp])
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
  have hF : ContDiff ℝ 2 F := p0.contDiff.mul p1.contDiff
  have hfderiv (x v : Fin 2 → ℝ) : fderiv ℝ F x v = v 0 * x 1 + x 0 * v 1 := by
    have hd := (p0.hasFDerivAt (x := x)).mul (p1.hasFDerivAt (x := x))
    change HasFDerivAt F (p0 x • p1 + p1 x • p0) x at hd
    rw [hd.fderiv]; simp [p0, p1]; ring
  have hfderiv2 (x v : Fin 2 → ℝ) : fderiv ℝ (fderiv ℝ F) x v v = 2 * v 0 * v 1 := by
    let L : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) := p1.smulRight p0 + p0.smulRight p1
    have hEq : fderiv ℝ F = fun y ↦ L y := by ext y w; simp [hfderiv, L, p0, p1]; ring
    rw [hEq, L.hasFDerivAt.fderiv]; simp [L, p0, p1]; ring
  let Xvec : Fin 2 → ℝ≥0 → Ω → ℝ := ![X11_p, Z]
  let bvec : Fin 2 → ℝ≥0 → Ω → ℝ := ![0, fun s ω ↦ -2 * g s ω]
  let σvec : Fin 2 → Fin 1 → ℝ≥0 → Ω → ℝ := ![fun _ ↦ σ00, fun _ ↦ g]
  have hXvec_pred : ∀ a : Fin 2, IsStronglyPredictable ℱ (Xvec a) := fun a ↦ by
    fin_cases a
    · exact hX11_p_pred
    · exact hZ_pred
  have hXvec_cont : ∀ a : Fin 2, ∀ᵐ ω ∂P, Continuous (fun t ↦ Xvec a t ω) := fun a ↦ by
    fin_cases a
    · exact hX11_p_cont
    · exact hZ_cont
  have hσvec_lbi : ∀ a : Fin 2, ∀ i : Fin 1, LocallyBrownianIntegrable ℱ P (σvec a i) :=
    fun a _ ↦ by
      fin_cases a
      · exact hσ00_lbi
      · exact hg_lbi
  have hbvec_int : ∀ a : Fin 2, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ bvec a s ω) (Iic T) nnvolume :=
    fun a ↦ by
      fin_cases a
      · exact .of_forall fun _ ↦ integrableOn_zero
      · exact hg_cont.mono fun _ hcω ↦ (integrableOn_Iic_of_continuous hcω T).const_mul (-2)
  have hXvec_semi : ∀ a : Fin 2, ∀ᵐ ω ∂P, ∀ t ≤ T,
      Xvec a t ω = Xvec a 0 ω + multiLocalItoIntegral hW (σvec a) t ω +
        ∫ s in Iic t, bvec a s ω ∂nnvolume := fun a ↦ by
    fin_cases a
    · filter_upwards [exp_gbm_ito hW0 (hc 0) 2, hc 0, hW0.eval_zero_ae_eq_zero]
        with ω hexp hc0 h0 t _
      simp only [Xvec, bvec, σvec, multiLocalItoIntegral_apply, Fin.sum_univ_one]
      change X11_p t ω =
        X11_p 0 ω + hW0.localItoIntegral σ00 t ω + ∫ _ in Iic t, (0 : ℝ) ∂nnvolume
      have h0eq : X11_p 0 ω = 1 := by
        dsimp only [X11_p]; rw [predictableLeftSample_eq_of_continuous hc0 0, h0]; simp
      have hloc_eq : σ00 = fun s ω' ↦
          2 * Real.exp (2 * predictableLeftSample (W 0) s ω' - (2 ^ 2 / 2) * (s : ℝ)) := by
        ext s ω'; simp only [σ00, X11_p]; congr 2; ring
      have hexp_t := hexp t
      simp only [X11_p, predictableLeftSample_eq_of_continuous hc0 t, integral_zero, add_zero, h0eq]
      rw [hloc_eq,
        show (2 : ℝ) * (W 0 t ω - (t : ℝ)) = 2 * W 0 t ω - (2 ^ 2 / 2) * (t : ℝ) by ring]
      exact hexp_t
    · filter_upwards [hW0.localItoIntegral_zero_time_ae_eq (hc 0) hg_lbi, hg_cont]
        with ω hI0 hcg t _
      simp only [Xvec, bvec, σvec, multiLocalItoIntegral_apply, Fin.sum_univ_one]
      change Z t ω = Z 0 ω + hW0.localItoIntegral g t ω +
        ∫ s in Iic t, -2 * g s ω ∂nnvolume
      have hJ0 : J 0 ω = 0 := by simp [J, nnvolume_restrict_Iic_eq_Ioc]
      have hZ0 : Z 0 ω = 0 := by simp [Z, I, hI0, hJ0]
      rw [hZ0, zero_add,
        integral_const_mul (μ := nnvolume.restrict (Iic t)) (-2 : ℝ) (fun s ↦ g s ω)]
      simp only [Z, I, J]; ring
  have hito_prod := hW.ito_formula_contDiff_pi_predictable hc hF (T := T)
    hXvec_pred hXvec_cont hσvec_lbi hbvec_int hXvec_semi
  filter_upwards [exp_gbm_ito hW0 (hc 0) 2, exp_gbm_ito hW0 (hc 0) (-1),
    hW0.localItoIntegral_zero_indist (hc 0), hW0.localItoIntegral_zero_time_ae_eq (hc 0) hg_lbi,
    hc 0, hW0.eval_zero_ae_eq_zero, hito_prod, h00_ae, h01_ae, h10_ae, h11_ae]
    with ω hexp2 hexpneg1 hz0 hI0 hc0 h0 hitoprod h00 h01 h10 h11 t ht
  ext i j; fin_cases i <;> fin_cases j
  · change upperTriangSol hW t ω 0 0 = (1 + matLocalItoIntegral hW σ_rhs t ω) 0 0
    rw [Matrix.add_apply, Matrix.one_apply_eq, matLocalItoIntegral_apply,
      multiLocalItoIntegral_apply, Fin.sum_univ_one, ← h00 t ht]
    conv_lhs => rw [upperTriangSol_def]
    change Real.exp (2 * (W 0 t ω - (t : ℝ))) = _
    have he2 := hexp2 t
    rw [show (2 : ℝ) * W 0 t ω - 2 ^ 2 / 2 * (t : ℝ) = 2 * (W 0 t ω - (t : ℝ)) by ring] at he2
    rw [he2]
    congr 2; ext s ω'; simp only [σ00, X11_p]; congr 2; ring
  · change upperTriangSol hW t ω 0 1 = (1 + matLocalItoIntegral hW σ_rhs t ω) 0 1
    rw [Matrix.add_apply, Matrix.one_apply_ne (by decide), zero_add, matLocalItoIntegral_apply,
      multiLocalItoIntegral_apply, Fin.sum_univ_one, ← h01 t ht]
    conv_lhs => rw [upperTriangSol_def]
    have hprod := hitoprod t ht
    have hvec_t : (fun a : Fin 2 ↦ Xvec a t ω) = ![X11 t ω, Z t ω] := by
      ext a; fin_cases a
      · change X11_p t ω = X11 t ω
        dsimp only [X11_p, X11]; rw [predictableLeftSample_eq_of_continuous hc0 t]
      · rfl
    have hvec_0 : (fun a : Fin 2 ↦ Xvec a 0 ω) = ![1, 0] := by
      ext a; fin_cases a
      · change X11_p 0 ω = 1
        dsimp only [X11_p]; rw [predictableLeftSample_eq_of_continuous hc0 0, h0]; simp
      · simp [Xvec, Z, I, J, hI0, nnvolume_restrict_Iic_eq_Ioc]
    have hdrift_0 : (∫ s in Iic t, (fderiv ℝ F (fun a ↦ Xvec a s ω) (fun a ↦ bvec a s ω) +
        (1 / 2 : ℝ) * ∑ i : Fin 1, fderiv ℝ (fderiv ℝ F) (fun a ↦ Xvec a s ω)
          (fun a ↦ σvec a i s ω) (fun a ↦ σvec a i s ω)) ∂nnvolume) = 0 := by
      rw [show (fun s : ℝ≥0 ↦ fderiv ℝ F (fun a ↦ Xvec a s ω) (fun a ↦ bvec a s ω) +
          (1 / 2 : ℝ) * ∑ i : Fin 1, fderiv ℝ (fderiv ℝ F) (fun a ↦ Xvec a s ω)
            (fun a ↦ σvec a i s ω) (fun a ↦ σvec a i s ω)) = fun _ ↦ 0 by
        ext s
        have hxvec : (fun a : Fin 2 ↦ Xvec a s ω) = ![X11_p s ω, Z s ω] := by
          ext a; fin_cases a <;> rfl
        have hbvec_s : (fun a : Fin 2 ↦ bvec a s ω) = ![0, -2 * g s ω] := by
          ext a; fin_cases a <;> rfl
        have hσvec_s : (fun a : Fin 2 ↦ σvec a 0 s ω) = ![σ00 s ω, g s ω] := by
          ext a; fin_cases a <;> rfl
        rw [Fin.sum_univ_one, hxvec, hbvec_s, hσvec_s, hfderiv, hfderiv2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, σ00]
        change 0 * Z s ω + X11_p s ω * (-2 * g s ω) +
          1 / 2 * (2 * (2 * X11_p s ω) * g s ω) = 0
        ring, integral_zero]
    rw [hvec_t, hvec_0, hdrift_0, add_zero] at hprod
    simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero,
      multiLocalItoIntegral_apply, Fin.sum_univ_one] at hprod
    have hdiff_eq :
        (fun s ω' ↦ fderiv ℝ F (fun a ↦ Xvec a s ω') (fun a ↦ σvec a 0 s ω')) = σ01 := by
      ext s ω'
      have hxvec : (fun a : Fin 2 ↦ Xvec a s ω') = ![X11_p s ω', Z s ω'] := by
        ext a; fin_cases a <;> rfl
      have hσvec_s : (fun a : Fin 2 ↦ σvec a 0 s ω') = ![σ00 s ω', g s ω'] := by
        ext a; fin_cases a <;> rfl
      rw [hxvec, hσvec_s, hfderiv]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, σ00, σ01]
    rw [hdiff_eq] at hprod
    exact hprod
  · change upperTriangSol hW t ω 1 0 = (1 + matLocalItoIntegral hW σ_rhs t ω) 1 0
    rw [Matrix.add_apply, Matrix.one_apply_ne (by decide), zero_add, matLocalItoIntegral_apply,
      multiLocalItoIntegral_apply, Fin.sum_univ_one, ← h10 t ht]
    conv_lhs => rw [upperTriangSol_def]
    change (0 : ℝ) = hW0.localItoIntegral 0 t ω
    exact (hz0 t).symm
  · change upperTriangSol hW t ω 1 1 = (1 + matLocalItoIntegral hW σ_rhs t ω) 1 1
    rw [Matrix.add_apply, Matrix.one_apply_eq, matLocalItoIntegral_apply,
      multiLocalItoIntegral_apply, Fin.sum_univ_one, ← h11 t ht]
    conv_lhs => rw [upperTriangSol_def]
    change Real.exp (-(W 0 t ω + (2⁻¹ : ℝ) * (t : ℝ))) = _
    have heneg1 := hexpneg1 t
    rw [show (-1 : ℝ) * W 0 t ω - (-1 : ℝ) ^ 2 / 2 * (t : ℝ) =
        -(W 0 t ω + (2⁻¹ : ℝ) * (t : ℝ)) by ring] at heneg1
    exact heneg1

/-- `upperTriangSol hW` is a strong linear SDE solution to
`dX_t = upperTriangA_t X_t dW_t`, `X_0 = I_2` (`\label{subsec:Auppertriang}`). -/
theorem upperTriangSol_isLinearSDESolution {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0) :
    IsLinearSDESolution ℱ P hW T (fun _ ↦ upperTriangA) 0 (upperTriangSol hW) := by
  obtain ⟨had, hcont, heq⟩ := upperTriangSol_ae_integral_eq hW hc T
  refine ⟨had, hcont, ?_⟩
  filter_upwards [heq] with ω hω t ht
  have hzero : matTimeIntegral (fun s ↦ (0 : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℝ) s ω *
      upperTriangSol hW s ω) t = 0 := by
    rw [show (fun s ↦ (0 : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℝ) s ω * upperTriangSol hW s ω) =
        0 by ext s a b; simp, matTimeIntegral_zero]
  rw [hzero, add_zero]
  convert hω t ht using 3
  ext j s ω' a b
  rw [realDiffIntegrand_def]

end UpperTriangularSolution

/-! ### 2. Explicit Magnus Terms and Spectral Norm for `upperTriangA` -/

section UpperTriangularMagnus

private def upperE12 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

private lemma smul_upperE12 (x : ℝ) :
    x • upperE12 = (![![0, x], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [show (x • upperE12) i j = x * upperE12 i j from rfl, upperE12]
  fin_cases i <;> fin_cases j <;> simp

private lemma add_mat2_e12 (x y : ℝ) :
    !![0, x; 0, 0] + !![0, y; 0, 0] = (x + y) • upperE12 := by
  rw [smul_upperE12]; ext i j
  simp only [Matrix.add_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma upperTriang_matComm (a b c d e f : ℝ) :
    matComm (![![a, b], ![0, c]] : Matrix (Fin 2) (Fin 2) ℝ) ![![d, e], ![0, f]] =
      ((a - c) * e - (d - f) * b) • upperE12 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![a, b], ![0, c]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![d, e], ![0, f]]
  change matComm A B = _
  ext i j
  rw [show (((a - c) * e - (d - f) * b) • upperE12) i j =
      ((a - c) * e - (d - f) * b) * upperE12 i j from rfl,
    matComm_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [A, B, upperE12] <;> ring

private lemma upperTriang_matComm_smul_upperE12 (a b c k : ℝ) :
    matComm (![![a, b], ![0, c]] : Matrix (Fin 2) (Fin 2) ℝ) (k • upperE12) =
      (k * (a - c)) • upperE12 := by
  rw [smul_upperE12, upperTriang_matComm]; congr 1; ring

private lemma upperTriangA_sq (s : ℝ≥0) (_ω : Ω) :
    upperTriangA s _ω ^ 2 = (![![4, (s : ℝ)], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ) := by
  change (upperTriangA s _ω ^ 2 : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [sq]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, upperTriangA_def]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma upperTriang_setup [SFinite P] (T : ℝ≥0) :
    (∀ _j : Fin 1, IsBoundedProgMatrixProcess ℱ P T (upperTriangA (Ω := Ω))) ∧
      IsBoundedProgMatrixProcess ℱ P T (0 : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsProgressive ℱ (upperTriangA (Ω := Ω)) :=
  ⟨fun _ ↦ isBoundedProgMatrixProcess_upperTriangA T, isBoundedProgMatrixProcess_const T 0,
    isProgressive_upperTriangA⟩

/-- Order-1 stochastic Magnus term for the upper-triangular benchmark
(`\label{subsec:Auppertriang}`). -/
theorem magnusTerm_upperTriang_one {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      magnusTerm hW T (fun _ ↦ upperTriangA) 0 1 t ω =
        ![![2 * W 0 t ω, (t : ℝ) * W 0 t ω - ∫ s in Iic t, W 0 s ω ∂nnvolume],
          ![0, -W 0 t ω]] := by
  have := hW.isProbabilityMeasure
  let hW0 := hW.coord_isFilteredPreBrownianReal 0
  obtain ⟨hA, hB0, hprog⟩ := upperTriang_setup (ℱ := ℱ) (P := P) T
  have hσ_lbi (a b : Fin 2) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ (if s ≤ T then progToPredMatrix ℱ (upperTriangA (Ω := Ω)) s ω else 0) a b) := by
    simpa [magnusSigmaProc_def, magnusSigmaAlg_one_zero] using
      locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB0 1 0 0 a b
  have hlbi_det (φ : ℝ≥0 → ℝ) (hφ : Continuous φ) :
      LocallyBrownianIntegrable ℱ P (fun s (_ : Ω) ↦ φ s) :=
    locallyBrownianIntegrable_of_ae_continuous
      (isStronglyPredictable_deterministic_of_continuous hφ) (.of_forall fun _ ↦ hφ)
  have h_ae (a b : Fin 2) := ae_localItoIntegral_eq_on_Iic hW0 (hc 0) T (hσ_lbi a b)
    (hlbi_det (fun s ↦ (![![2, (s : ℝ)], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℝ) a b)
      (by fin_cases a <;> fin_cases b <;> simp [NNReal.continuous_coe, continuous_const]))
    (.of_forall fun ω ↦ by
      filter_upwards [(progToPredMatrix_ae_eq_time hprog ω).filter_mono
          (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Iic] with s hs hst
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hst) h, hs, upperTriangA_def])
  filter_upwards [ae_magnusTerm_eq_biv_zero_of_B_zero hW hc T hA 1,
    ae_all_iff.mpr fun a : Fin 2 ↦ ae_all_iff.mpr fun b : Fin 2 ↦ h_ae a b,
    hW0.localItoIntegral_const_mul_indist (hc 0) (2 : ℝ) (hlbi_det (fun _ ↦ 1) continuous_const),
    hW0.localItoIntegral_const_mul_indist (hc 0) (-1 : ℝ) (hlbi_det (fun _ ↦ 1) continuous_const),
    hW0.localItoIntegral_one_indist (hc 0), hW0.localItoIntegral_zero_indist (hc 0),
    ito_t_dW_eq hW0 (hc 0)] with ω hterm heq h2 hneg1 h1 h0 hit t ht
  rw [hterm t ht, magnusBivTerm_one_zero_eq]
  ext a b
  rw [matLocalItoIntegral_apply, multiLocalItoIntegral_apply, Fin.sum_univ_one, heq a b t ht]
  fin_cases a <;> fin_cases b
  · change hW0.localItoIntegral (fun _ _ ↦ (2 : ℝ)) t ω = 2 * W 0 t ω
    rw [show (fun (_ : ℝ≥0) (_ : Ω) ↦ (2 : ℝ)) = fun _ _ ↦ (2 : ℝ) * 1 by ext; norm_num,
      h2 t, show hW0.localItoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = W 0 t ω from h1 t]
  · exact hit t
  · exact h0 t
  · change hW0.localItoIntegral (fun _ _ ↦ (-1 : ℝ)) t ω = -W 0 t ω
    rw [show (fun (_ : ℝ≥0) (_ : Ω) ↦ (-1 : ℝ)) = fun _ _ ↦ (-1 : ℝ) * 1 by ext; norm_num,
      hneg1 t, show hW0.localItoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = W 0 t ω from h1 t]; ring

/-- Order-2 stochastic Magnus term for the upper-triangular benchmark
(`\label{subsec:Auppertriang}`). -/
theorem magnusTerm_upperTriang_two {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      magnusTerm hW T (fun _ ↦ upperTriangA) 0 2 t ω =
        -(2⁻¹ : ℝ) • !![4 * (t : ℝ), (2⁻¹ : ℝ) * (t : ℝ) ^ 2; 0, (t : ℝ)] -
          (3 / 2 : ℝ) • !![0, W 0 t ω * (∫ u in Iic t, W 0 u ω ∂nnvolume) -
            ∫ u in Iic t, W 0 u ω ^ 2 ∂nnvolume; 0, 0] := by
  have := hW.isProbabilityMeasure
  let hW0 := hW.coord_isFilteredPreBrownianReal 0
  obtain ⟨hA, hB0, hprog⟩ := upperTriang_setup (ℱ := ℱ) (P := P) T
  let g_intW : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ u in Iic s, predictableLeftSample (W 0) u ω ∂nnvolume
  have hlbi_intW : LocallyBrownianIntegrable ℱ P g_intW :=
    locallyBrownianIntegrable_of_ae_continuous
      (isStronglyPredictable_integral_Iic
        (isStronglyPredictable_predictableLeftSample_real hW0.adapted))
      ((ae_continuous_predictableLeftSample_real (hc 0)).mono fun _ hcω ↦
        continuous_integral_Iic_of_continuous hcω)
  have hY10 : ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T (fun _ ↦ upperTriangA) 0 1 0 t ω =
      ![![2 * W 0 t ω, (t : ℝ) * W 0 t ω - ∫ s in Iic t, W 0 s ω ∂nnvolume], ![0, -W 0 t ω]] := by
    filter_upwards [ae_magnusTerm_eq_biv_zero_of_B_zero hW hc T hA 1,
      magnusTerm_upperTriang_one hW hc T] with ω h1 h2 t ht
    rw [← h1 t ht, h2 t ht]
  have hM20 := ae_matLocalItoIntegral_smul_const_on_Iic hW hc T
    (locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB0 2 0 0)
    (hlbi_intW.const_mul (-(3 / 2 : ℝ))) upperE12 (by
      filter_upwards [hY10, hc 0, ae_continuous_magnusBivTerm hW hc T hA hB0 1 0]
        with ω h10 hc0 hc10
      filter_upwards [(progToPredMatrix_ae_eq_time (ℱ := ℱ) hprog ω).filter_mono
          (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Iic] with s hAs hs
      have hint : g_intW s ω = ∫ u in Iic s, W 0 u ω ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Iic fun u _ ↦
          predictableLeftSample_eq_of_continuous hc0 u
      rw [magnusSigmaProc_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h,
        magnusSigmaAlg_two_zero_eq, hAs, upperTriangA_def,
        predictableLeftSample_eq_of_continuous hc10 s, h10 s hs, upperTriang_matComm, hint,
        smul_smul]
      congr 1; ring)
  filter_upwards [ae_magnusTerm_eq_biv_zero_of_B_zero hW hc T hA 2, hM20,
    hW0.localItoIntegral_const_mul_indist (hc 0) (-(3 / 2 : ℝ)) hlbi_intW,
    ito_intW_dW_eq hW0 (hc 0)] with ω hterm hMω hmul hintW t ht
  rw [hterm t ht, magnusBivTerm_eq hW T _ 0 (by omega),
    magnusBivTerm_eq_on_Iic hW T _ 0 2 0 ht, hMω t ht, hmul t, hintW t]
  have hμ : matTimeIntegral (fun s ↦ magnusMuAlg
      (fun j' k' ↦ magnusBivTerm hW T (fun _ ↦ upperTriangA) 0 j' k' s ω)
      (fun _ : Fin 1 ↦ upperTriangA s ω)
      ((0 : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℝ) s ω) 2 0) t =
      Matrix.of ![![-(2 : ℝ) * (t : ℝ), -(4⁻¹ : ℝ) * (t : ℝ) ^ 2],
        ![0, -(2⁻¹ : ℝ) * (t : ℝ)]] := by
    have hEq : (fun s ↦ magnusMuAlg
        (fun j' k' ↦ magnusBivTerm hW T (fun _ ↦ upperTriangA) 0 j' k' s ω)
        (fun _ : Fin 1 ↦ upperTriangA s ω)
        ((0 : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℝ) s ω) 2 0) =
        fun s : ℝ≥0 ↦ Matrix.of ![![-(2 : ℝ), -(2⁻¹ : ℝ) * (s : ℝ)], ![0, -(2⁻¹ : ℝ)]] := by
      funext s; rw [magnusMuAlg_def]
      simp only [↓reduceIte, show ¬ (2 < 2) by omega, show (2 + 0 - 1 : ℕ) = 1 from rfl,
        Fin.sum_univ_one, Finset.range_one, Finset.sum_singleton, Finset.Icc_self, Nat.sub_self,
        and_true, magnusSOpPt_zero, magnusQAlg_two_zero_eq, bernoulli_zero,
        Rat.cast_one, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, zero_add]
      have hsq : (fun _ : Fin 1 ↦ upperTriangA s ω) 0 ^ 2 =
          Matrix.of ![![4, (s : ℝ)], ![0, 1]] := by
        rw [sq]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, upperTriangA_def]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [hsq]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    rw [hEq]; ext i j
    rw [matTimeIntegral_apply]
    fin_cases i <;> fin_cases j <;> dsimp
    · rw [setIntegral_Iic_const]; ring
    · rw [integral_const_mul, setIntegral_Iic_coe]; ring
    · rw [setIntegral_Iic_const]; ring
    · rw [setIntegral_Iic_const]; ring
  rw [hμ]; ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, upperE12,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Order-3 stochastic Magnus term for the upper-triangular benchmark
(`\label{subsec:Auppertriang}`). -/
theorem magnusTerm_upperTriang_three {W : Fin 1 → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      magnusTerm hW T (fun _ ↦ upperTriangA) 0 3 t ω =
        !![0, (3 / 4 : ℝ) * ((t : ℝ) - W 0 t ω ^ 2) * (∫ u in Iic t, W 0 u ω ∂nnvolume) -
            (3 / 2 : ℝ) * (∫ u in Iic t, (u : ℝ) * W 0 u ω ∂nnvolume); 0, 0] +
        !![0, (9 / 4 : ℝ) * W 0 t ω * (∫ u in Iic t, W 0 u ω ^ 2 ∂nnvolume) -
            (3 / 2 : ℝ) * (∫ u in Iic t, W 0 u ω ^ 3 ∂nnvolume) +
            (3 / 8 : ℝ) * (t : ℝ) ^ 2 * W 0 t ω; 0, 0] := by
  have := hW.isProbabilityMeasure
  let hW0 := hW.coord_isFilteredPreBrownianReal 0
  obtain ⟨hA, hB0, hprog⟩ := upperTriang_setup (ℱ := ℱ) (P := P) T
  have hY10 : ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T (fun _ ↦ upperTriangA) 0 1 0 t ω =
      ![![2 * W 0 t ω, (t : ℝ) * W 0 t ω - ∫ s in Iic t, W 0 s ω ∂nnvolume], ![0, -W 0 t ω]] := by
    filter_upwards [ae_magnusTerm_eq_biv_zero_of_B_zero hW hc T hA 1,
      magnusTerm_upperTriang_one hW hc T] with ω h1 h2 t ht
    rw [← h1 t ht, h2 t ht]
  have hY20 : ∀ᵐ ω ∂P, ∀ t ≤ T, magnusBivTerm hW T (fun _ ↦ upperTriangA) 0 2 0 t ω =
      ![![-2 * (t : ℝ), -(4⁻¹ : ℝ) * (t : ℝ) ^ 2 -
        (3 / 2 : ℝ) * (W 0 t ω * (∫ u in Iic t, W 0 u ω ∂nnvolume) -
          ∫ u in Iic t, W 0 u ω ^ 2 ∂nnvolume)], ![0, -(2⁻¹ : ℝ) * (t : ℝ)]] := by
    filter_upwards [ae_magnusTerm_eq_biv_zero_of_B_zero hW hc T hA 2,
      magnusTerm_upperTriang_two hW hc T] with ω h1 h2 t ht
    rw [← h1 t ht, h2 t ht]; ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  let f1 : ℝ≥0 → Ω → ℝ := fun s _ ↦ (s : ℝ) ^ 2
  let f2 : ℝ≥0 → Ω → ℝ := fun s ω ↦
    predictableLeftSample (W 0) s ω * ∫ u in Iic s, predictableLeftSample (W 0) u ω ∂nnvolume
  let f3 : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ u in Iic s, predictableLeftSample (W 0) u ω ^ 2 ∂nnvolume
  have hWp := isStronglyPredictable_predictableLeftSample_real hW0.adapted
  have hWc := ae_continuous_predictableLeftSample_real (hc 0)
  have hf1 : LocallyBrownianIntegrable ℱ P f1 := locallyBrownianIntegrable_of_ae_continuous
    (isStronglyPredictable_deterministic_of_continuous (NNReal.continuous_coe.pow 2))
    (.of_forall fun _ ↦ NNReal.continuous_coe.pow 2)
  have hf2 : LocallyBrownianIntegrable ℱ P f2 := locallyBrownianIntegrable_of_ae_continuous
    (hWp.mul (isStronglyPredictable_integral_Iic hWp))
    (hWc.mono fun _ hcω ↦ hcω.mul (continuous_integral_Iic_of_continuous hcω))
  have hf3 : LocallyBrownianIntegrable ℱ P f3 := locallyBrownianIntegrable_of_ae_continuous
    (isStronglyPredictable_integral_Iic (hWp.pow 2))
    (hWc.mono fun _ hcω ↦ continuous_integral_Iic_of_continuous (hcω.pow 2))
  let fComb := ((fun s ω ↦ (3 / 8 : ℝ) * f1 s ω) + (fun s ω ↦ -(3 / 2 : ℝ) * f2 s ω)) +
    (fun s ω ↦ (9 / 4 : ℝ) * f3 s ω)
  have hfComb : LocallyBrownianIntegrable ℱ P fComb :=
    ((hf1.const_mul (3 / 8 : ℝ)).add (hf2.const_mul (-(3 / 2 : ℝ)))).add
      (hf3.const_mul (9 / 4 : ℝ))
  have hM30 := ae_matLocalItoIntegral_smul_const_on_Iic hW hc T
    (locallyBrownianIntegrable_magnusSigmaProc hW hc T hA hB0 3 0 0) hfComb upperE12 (by
      filter_upwards [hY10, hY20, hc 0, ae_continuous_magnusBivTerm hW hc T hA hB0 1 0,
        ae_continuous_magnusBivTerm hW hc T hA hB0 2 0] with ω h10 h20 hc0 hc10 hc20
      filter_upwards [(progToPredMatrix_ae_eq_time (ℱ := ℱ) hprog ω).filter_mono
          (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Iic] with s hAs hs
      have hint1 : ∫ u in Iic s, predictableLeftSample (W 0) u ω ∂nnvolume =
          ∫ u in Iic s, W 0 u ω ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Iic fun u _ ↦
          predictableLeftSample_eq_of_continuous hc0 u
      have hint2 : ∫ u in Iic s, predictableLeftSample (W 0) u ω ^ 2 ∂nnvolume =
          ∫ u in Iic s, W 0 u ω ^ 2 ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Iic fun u _ ↦ by
          rw [predictableLeftSample_eq_of_continuous hc0 u]
      rw [magnusSigmaProc_def, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iic.mp hs) h,
        magnusSigmaAlg_three_zero_eq, hAs, upperTriangA_def,
        predictableLeftSample_eq_of_continuous hc10 s,
        predictableLeftSample_eq_of_continuous hc20 s, h10 s hs, h20 s hs,
        upperTriang_matComm, upperTriang_matComm, upperTriang_matComm_smul_upperE12]
      simp only [smul_smul, ← add_smul, fComb, Pi.add_apply, f1, f2, f3,
        predictableLeftSample_eq_of_continuous hc0 s, hint1, hint2]
      congr 1; ring)
  filter_upwards [ae_magnusTerm_eq_biv_zero_of_B_zero hW hc T hA 3, hY10, hM30,
    hW0.localItoIntegral_add_indist (hc 0)
      ((hf1.const_mul (3 / 8 : ℝ)).add (hf2.const_mul (-(3 / 2 : ℝ))))
      (hf3.const_mul (9 / 4 : ℝ)),
    hW0.localItoIntegral_add_indist (hc 0)
      (hf1.const_mul (3 / 8 : ℝ)) (hf2.const_mul (-(3 / 2 : ℝ))),
    hW0.localItoIntegral_const_mul_indist (hc 0) (3 / 8 : ℝ) hf1,
    hW0.localItoIntegral_const_mul_indist (hc 0) (-(3 / 2 : ℝ)) hf2,
    hW0.localItoIntegral_const_mul_indist (hc 0) (9 / 4 : ℝ) hf3,
    ito_t_sq_dW_eq hW0 (hc 0), ito_W_intW_dW_eq hW0 (hc 0), ito_intWsq_dW_eq hW0 (hc 0)]
    with ω hterm h10 hMω hadd1 hadd2 hm1 hm2 hm3 hi1 hi2 hi3 t ht
  rw [add_mat2_e12, hterm t ht, magnusBivTerm_eq hW T _ 0 (by omega),
    magnusBivTerm_eq_on_Iic hW T _ 0 3 0 ht, hMω t ht]
  have hμ0 : matTimeIntegral (fun s ↦ magnusMuAlg
      (fun j' k' ↦ magnusBivTerm hW T (fun _ ↦ upperTriangA) 0 j' k' s ω)
      (fun _ : Fin 1 ↦ upperTriangA s ω)
      ((0 : ℝ≥0 → Ω → Matrix (Fin 2) (Fin 2) ℝ) s ω) 3 0) t = 0 := by
    rw [matTimeIntegral_congr_ae (M₂ := 0) ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
      have hsq : upperTriangA s ω ^ 2 = Matrix.of ![![4, (s : ℝ)], ![0, 1]] := by
        rw [sq]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, upperTriangA_def]
        fin_cases i <;> fin_cases j <;> simp <;> ring
      rw [magnusMuAlg_three_zero_eq, hsq, upperTriangA_def, h10 s (hs.trans ht)]
      change -(2⁻¹ : ℝ) • ((6⁻¹ : ℝ) • matComm (![![2, (s : ℝ)], ![0, -1]] :
          Matrix (Fin 2) (Fin 2) ℝ)
          (matComm (![![2 * W 0 s ω, (s : ℝ) * W 0 s ω - ∫ u in Iic s, W 0 u ω ∂nnvolume],
            ![0, -W 0 s ω]] : Matrix (Fin 2) (Fin 2) ℝ)
            (![![2, (s : ℝ)], ![0, -1]] : Matrix (Fin 2) (Fin 2) ℝ)) -
          (2⁻¹ : ℝ) • matComm
            (![![2 * W 0 s ω, (s : ℝ) * W 0 s ω - ∫ u in Iic s, W 0 u ω ∂nnvolume],
              ![0, -W 0 s ω]] : Matrix (Fin 2) (Fin 2) ℝ)
            (![![4, (s : ℝ)], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ)) = 0
      rw [upperTriang_matComm, upperTriang_matComm, upperTriang_matComm_smul_upperE12]
      simp only [smul_smul, ← sub_smul]
      rw [show -(2⁻¹ : ℝ) * ((6⁻¹ : ℝ) * (((2 * W 0 s ω - -W 0 s ω) * (s : ℝ) -
            (2 - -1) * ((s : ℝ) * W 0 s ω - ∫ u in Iic s, W 0 u ω ∂nnvolume)) *
            (2 - -1)) - (2⁻¹ : ℝ) * ((2 * W 0 s ω - -W 0 s ω) * (s : ℝ) -
            (4 - 1) * ((s : ℝ) * W 0 s ω - ∫ u in Iic s, W 0 u ω ∂nnvolume))) = 0 by ring,
        zero_smul]), matTimeIntegral_zero]
  rw [hμ0, zero_add]
  have ha1 := hadd1 t; have ha2 := hadd2 t
  simp only [Pi.add_apply] at ha1 ha2
  have hval : hW0.localItoIntegral fComb t ω =
      (3 / 8 : ℝ) * hW0.localItoIntegral f1 t ω +
        (-(3 / 2 : ℝ)) * hW0.localItoIntegral f2 t ω +
        (9 / 4 : ℝ) * hW0.localItoIntegral f3 t ω := by
    rw [show fComb = (fun t ω ↦ 3 / 8 * f1 t ω + -(3 / 2) * f2 t ω) +
        fun t ω ↦ 9 / 4 * f3 t ω from rfl, ha1,
      show (fun t ω ↦ 3 / 8 * f1 t ω + -(3 / 2) * f2 t ω) =
        (fun t ω ↦ 3 / 8 * f1 t ω) + fun t ω ↦ -(3 / 2) * f2 t ω from rfl,
      ha2, hm1 t, hm2 t, hm3 t]
  rw [hval, hi1 t, hi2 t, hi3 t]; congr 1; ring

/-- Exact spectral norm of `upperTriangA t ω`:
`‖A_t‖₂ = √((t² + √(t⁴ + 10 t² + 9) + 5) / 2)` (`\label{subsec:Auppertriang}`). -/
theorem l2_opNorm_upperTriangA (t : ℝ≥0) (ω : Ω) :
    ‖upperTriangA t ω‖ =
      Real.sqrt (((t : ℝ) ^ 2 + Real.sqrt ((t : ℝ) ^ 4 + 10 * (t : ℝ) ^ 2 + 9) + 5) / 2) := by
  let s : ℝ := (t : ℝ)
  have hs0 : 0 ≤ s := t.coe_nonneg
  let D : ℝ := s ^ 4 + 10 * s ^ 2 + 9
  have hD9 : 9 ≤ D := by dsimp only [D]; nlinarith [sq_nonneg s, sq_nonneg (s ^ 2)]
  have hD0 : 0 ≤ D := by linarith
  let R : ℝ := Real.sqrt D
  have hR2 : R ^ 2 = D := Real.sq_sqrt hD0
  have hR3 : 3 ≤ R := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3), show (3 : ℝ) ^ 2 = 9 by norm_num]
    exact Real.sqrt_le_sqrt hD9
  let lam : ℝ := (s ^ 2 + R + 5) / 2
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; nlinarith
  have hlam4 : 0 ≤ lam - 4 := by
    have hle : 3 - s ^ 2 ≤ R :=
      (le_abs_self _).trans (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp only [D]; nlinarith))
    dsimp only [lam]; linarith
  have hlams : 0 ≤ lam - (s ^ 2 + 1) := by
    have hle : s ^ 2 - 3 ≤ R :=
      (le_abs_self _).trans (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by dsimp only [D]; nlinarith))
    dsimp only [lam]; linarith
  have hprod : (lam - 4) * (lam - (s ^ 2 + 1)) = 4 * s ^ 2 := by
    dsimp only [lam]; nlinarith [hR2]
  have hsq_prod : Real.sqrt (lam - 4) * Real.sqrt (lam - (s ^ 2 + 1)) = 2 * s := by
    rw [← Real.sqrt_mul hlam4, hprod, show 4 * s ^ 2 = (2 * s) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  let M : ℝ := Real.sqrt lam
  have hM0 : 0 ≤ M := Real.sqrt_nonneg lam
  have hM2 : M ^ 2 = lam := Real.sq_sqrt hlam0
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (upperTriangA t ω)]
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (upperTriangA t ω)
  have hmulVec_sq (x : EuclideanSpace ℝ (Fin 2)) :
      ‖T x‖ ^ 2 = 4 * x 0 ^ 2 + 4 * s * x 0 * x 1 + (s ^ 2 + 1) * x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hTx : (T x).ofLp = upperTriangA t ω *ᵥ x.ofLp := Matrix.ofLp_toEuclideanCLM _ x
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change (T x).ofLp 0 ^ 2 + (T x).ofLp 1 ^ 2 = _
    rw [hTx]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, upperTriangA_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, s]
    change (2 * x 0 + (t : ℝ) * x 1) ^ 2 + (0 * x 0 + -1 * x 1) ^ 2 = _
    ring
  have hx_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hle : ‖T‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun x ↦ ?_
    have hdiff : M ^ 2 * ‖x‖ ^ 2 - ‖T x‖ ^ 2 =
        (Real.sqrt (lam - 4) * x 0 - Real.sqrt (lam - (s ^ 2 + 1)) * x 1) ^ 2 := by
      rw [hM2, hx_sq, hmulVec_sq, sub_sq, mul_pow, mul_pow, Real.sq_sqrt hlam4,
        Real.sq_sqrt hlams]
      have hcross :
          2 * (Real.sqrt (lam - 4) * x 0) * (Real.sqrt (lam - (s ^ 2 + 1)) * x 1) =
            4 * s * x 0 * x 1 := by
        calc 2 * (Real.sqrt (lam - 4) * x 0) * (Real.sqrt (lam - (s ^ 2 + 1)) * x 1)
            = 2 * (Real.sqrt (lam - 4) * Real.sqrt (lam - (s ^ 2 + 1))) * x 0 * x 1 := by ring
          _ = 4 * s * x 0 * x 1 := by rw [hsq_prod]; ring
      rw [hcross]; ring
    have hsq_le : ‖T x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      have : 0 ≤ (Real.sqrt (lam - 4) * x 0 - Real.sqrt (lam - (s ^ 2 + 1)) * x 1) ^ 2 :=
        sq_nonneg _
      nlinarith [hdiff]
    nlinarith [norm_nonneg (T x), mul_nonneg hM0 (norm_nonneg x)]
  have hge : M ≤ ‖T‖ := by
    let v : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 ![Real.sqrt (lam - (s ^ 2 + 1)), Real.sqrt (lam - 4)]
    have hv0 : v 0 = Real.sqrt (lam - (s ^ 2 + 1)) := rfl
    have hv1 : v 1 = Real.sqrt (lam - 4) := rfl
    have hv_sq : ‖v‖ ^ 2 = R := by
      rw [hx_sq, hv0, hv1, Real.sq_sqrt hlams, Real.sq_sqrt hlam4]; dsimp only [lam]; ring
    have hv_pos : 0 < ‖v‖ := by
      by_contra h; push Not at h
      have : ‖v‖ = 0 := le_antisymm h (norm_nonneg v)
      rw [this, zero_pow (by norm_num)] at hv_sq; linarith
    have hAv_eq : ‖T v‖ = M * ‖v‖ := by
      have hsq_eq : ‖T v‖ ^ 2 = (M * ‖v‖) ^ 2 := by
        rw [hmulVec_sq, mul_pow, hM2, hx_sq, hv0, hv1, Real.sq_sqrt hlam4, Real.sq_sqrt hlams]
        have hcross :
            4 * s * Real.sqrt (lam - (s ^ 2 + 1)) * Real.sqrt (lam - 4) = 8 * s ^ 2 := by
          calc 4 * s * Real.sqrt (lam - (s ^ 2 + 1)) * Real.sqrt (lam - 4)
              = 4 * s * (Real.sqrt (lam - 4) * Real.sqrt (lam - (s ^ 2 + 1))) := by ring
            _ = 8 * s ^ 2 := by rw [hsq_prod]; ring
        rw [hcross]; dsimp only [lam]
        have hsub :
            (4 * ((s ^ 2 + R + 5) / 2 - (s ^ 2 + 1)) + 8 * s ^ 2 +
                (s ^ 2 + 1) * ((s ^ 2 + R + 5) / 2 - 4)) -
              (s ^ 2 + R + 5) / 2 *
                ((s ^ 2 + R + 5) / 2 - (s ^ 2 + 1) + ((s ^ 2 + R + 5) / 2 - 4)) =
            (D - R ^ 2) / 2 := by
          dsimp only [D]; ring
        rw [hR2, sub_self, zero_div] at hsub
        linarith
      nlinarith [norm_nonneg (T v), mul_nonneg hM0 (norm_nonneg v)]
    have hbound := T.le_opNorm v
    rw [hAv_eq] at hbound
    exact le_of_mul_le_mul_right hbound hv_pos
  exact le_antisymm hle hge

end UpperTriangularMagnus

end Papers.arxiv_2001_01098

end
end
