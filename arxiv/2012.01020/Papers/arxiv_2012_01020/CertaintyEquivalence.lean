module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jalal Arabneydi and Amir G. Aghdam,
   "A Certainty Equivalence Result in Team-Optimal Control of Mean-Field Coupled Markov Chains",
   arXiv:2012.01020 (v1), https://arxiv.org/abs/2012.01020v1. Original paper copyright (c) 2020
   Jalal Arabneydi and Amir G. Aghdam, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2012_01020.Concentration
public import Papers.arxiv_2012_01020.DynamicProgramming

/-!
# Certainty Equivalence and Finite-Population Optimality Gap

Formalization of Section III (Lemma 6 and Theorem 1) and Appendix A of Jalal Arabneydi and
Amir G. Aghdam, *"A Certainty Equivalence Result in Team-Optimal Control of Mean-Field Coupled
Markov Chains"* (`arXiv:2012.01020v1`).

Under mean-field Lipschitz continuity (`MeanFieldModel.IsMeanFieldLipschitz`), we establish:
1. The backward-induction value-function approximation bound between the finite-population
   mean-field sharing dynamic program `MeanFieldModel.mfsV` and the deterministic mean-field
   dynamic program `MeanFieldModel.hatV`.
2. The `O(1 / √n)` gap between the optimal finite-population mean-field sharing cost `J^*` and the
   deterministic initial value `\hat{V}_1(\mathbb{P}(x_1))` (Step 1 of Theorem 1).
3. The forward-trajectory concentration bound between the empirical mean-field path under any
   decentralized strategy and its deterministic mean-field trajectory, together with the resulting
   `O(1 / √n)` performance evaluation gap (Step 2 of Theorem 1).
4. The `O(1 / √n)` certainty-equivalence optimality theorem
   for offline decentralized strategies synthesized from any Bellman minimizer selector `\psi_t`,
   along trajectories attaining `MeanFieldModel.IsHatVArgmin`, and for the canonical strategy
   `MeanFieldModel.certaintyEquivStrategy`.

## Main declarations

- **Value-function approximation (Lemma 6 & Appendix A)**:
  `MeanFieldModel.exists_abs_mfsV_sub_hatV_le`,
  `MeanFieldModel.valueDiffLipConst`,
  `MeanFieldModel.valueDiffRateConst`,
  `MeanFieldModel.abs_mfsV_sub_hatV_le`,
  `MeanFieldModel.isBigO_abs_mfsV_sub_hatV`.
- **Step 1: Optimal MFS cost vs. deterministic value**:
  `MeanFieldModel.exists_abs_popOptimalMFSCost_sub_hatV_le`,
  `MeanFieldModel.optimalGapConst`,
  `MeanFieldModel.optimalGapConst_pos`,
  `MeanFieldModel.abs_popOptimalMFSCost_sub_hatV_le`,
  `MeanFieldModel.IsPopulationRealization.abs_optimalMFSCost_sub_hatV_le`,
  `MeanFieldModel.exists_abs_optimalMFSCost_sub_hatV_le`.
- **Step 2: Trajectory concentration and decentralized cost evaluation**:
  `MeanFieldModel.trajGapConst`,
  `IsPopulationRealization.integral_norm_decentralizedMeanFieldPath_sub_detMeanFieldPath_le`,
  `MeanFieldModel.exists_integral_norm_decentralizedMeanFieldPath_sub_detMeanFieldPath_le`,
  `MeanFieldModel.decentralizedCostGapConst`,
  `MeanFieldModel.IsPopulationRealization.abs_decentralizedCost_sub_sum_hatC_le`,
  `MeanFieldModel.abs_popDecentralizedCost_sub_sum_hatC_le`,
  `MeanFieldModel.IsPopulationRealization.abs_decentralizedCost_sub_hatV_le`,
  `MeanFieldModel.abs_popDecentralizedCost_sub_hatV_le`,
  `MeanFieldModel.exists_abs_decentralizedCost_sub_hatV_le`.
- **Offline selector synthesis and Theorem 1**:
  `MeanFieldModel.strategyMeanFieldFromSelector`,
  `MeanFieldModel.strategyFromSelector`,
  `MeanFieldModel.detMeanFieldPath_strategyFromSelector`,
  `MeanFieldModel.isHatVArgmin_strategyFromSelector`,
  `MeanFieldModel.certaintyEquivGapConst`,
  `MeanFieldModel.abs_decentralizedCost_sub_optimalMFSCost_le`,
  `MeanFieldModel.certaintyEquivalence_isBigO`,
  `MeanFieldModel.abs_decentralizedCost_strategyFromSelector_sub_optimalMFSCost_le`,
  `MeanFieldModel.certaintyEquivalence_selector_isBigO`,
  `MeanFieldModel.isBigO_decentralizedCost_strategyFromSelector_sub_optimalMFSCost`,
  `MeanFieldModel.abs_decentralizedCost_certaintyEquivStrategy_sub_optimalMFSCost_le`,
  `MeanFieldModel.certaintyEquivalence_canonical_isBigO`.

## Source correspondence

- Section III,  and Appendix A:
  `MeanFieldModel.exists_abs_mfsV_sub_hatV_le`, `MeanFieldModel.valueDiffLipConst`,
  `MeanFieldModel.valueDiffRateConst`, `MeanFieldModel.abs_mfsV_sub_hatV_le`,
  `MeanFieldModel.isBigO_abs_mfsV_sub_hatV`.
- Section III, `\eqref{eq:approximate-optimal-strategy}` and :
  `MeanFieldModel.strategyMeanFieldFromSelector`, `MeanFieldModel.strategyFromSelector`,
  `MeanFieldModel.certaintyEquivalence_selector_isBigO`,
  `MeanFieldModel.abs_decentralizedCost_strategyFromSelector_sub_optimalMFSCost_le`,
  `MeanFieldModel.certaintyEquivalence_isBigO`,
  `MeanFieldModel.certaintyEquivalence_canonical_isBigO`.
- Section III, `\eqref{eq:error-performance-inequality}`–`\eqref{eq:hat j- hat v- 2}`:
  `MeanFieldModel.exists_abs_optimalMFSCost_sub_hatV_le`,
  `MeanFieldModel.exists_integral_norm_decentralizedMeanFieldPath_sub_detMeanFieldPath_le`,
  `MeanFieldModel.IsPopulationRealization.abs_decentralizedCost_sub_hatV_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory PaperLib
open scoped Asymptotics

namespace Papers.arxiv_2012_01020

/-! ### Private Integrability and Asymptotic Helpers -/

private lemma integrable_comp_fintype {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite α] (f : Ω → α)
    (hf : ∀ a : α, MeasurableSet {ω | f ω = a}) (φ : α → ℝ) :
    Integrable (fun ω ↦ φ (f ω)) P := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hEq : (fun ω ↦ φ (f ω)) =
      fun ω ↦ ∑ a : α, ({ω' | f ω' = a}).indicator (fun _ ↦ φ a) ω := by
    ext ω; simp [Set.indicator_apply]
  rw [hEq]
  exact integrable_finsetSum _ fun a _ ↦ (integrable_const (μ := P) (φ a)).indicator (hf a)

private lemma isBigO_const_div_sqrt {C : ℝ} (hC : 0 ≤ C) :
    (fun n : ℕ ↦ C / Real.sqrt n) =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n := by
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  rw [Real.norm_of_nonneg (div_nonneg hC hsn), Real.norm_of_nonneg (div_nonneg zero_le_one hsn),
    div_eq_mul_one_div]

/-! ### Value-Function Difference Bound (Lemma 6 & Appendix A) -/

section ValueFunctionDifference

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Backward-induction approximation bound between the finite-population mean-field sharing value
function `M.mfsV` and the deterministic mean-field value function `M.hatV`. -/
theorem MeanFieldModel.exists_abs_mfsV_sub_hatV_le
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz) :
    ∃ K₅ C₅ : Fin (T + 1) → ℝ,
      (∀ k, 0 < K₅ k) ∧ (∀ k, 0 ≤ C₅ k) ∧
      ∀ {n : ℕ} (hn : 0 < n) (k : Fin (T + 1)),
        ∀ m ∈ empiricalSimplex X n,
        ∀ z ∈ ProbabilityTheory.discreteSimplex X,
          |M.mfsV hn k m - M.hatV k z| ≤ K₅ k * ‖m - z‖ + C₅ k / Real.sqrt n := by
  let K₅ : Fin (T + 1) → ℝ := Fin.reverseInduction (motive := fun _ ↦ ℝ) 1
    (fun t Kt1 ↦ M.hatCLipConst hLip t + Kt1 * M.hatFLipConst hLip t)
  let C₅ : Fin (T + 1) → ℝ := Fin.reverseInduction (motive := fun _ ↦ ℝ) 0
    (fun t Ct1 ↦ Ct1 + K₅ t.succ * ((Fintype.card X : ℝ) / 2))
  have hK₅_last : K₅ (Fin.last T) = 1 := by simp [K₅]
  have hK₅_cast : ∀ t : Fin T,
      K₅ t.castSucc = M.hatCLipConst hLip t + K₅ t.succ * M.hatFLipConst hLip t := fun t ↦ by
    simp [K₅]
  have hC₅_last : C₅ (Fin.last T) = 0 := by simp [C₅]
  have hC₅_cast : ∀ t : Fin T,
      C₅ t.castSucc = C₅ t.succ + K₅ t.succ * ((Fintype.card X : ℝ) / 2) := fun t ↦ by
    simp [C₅]
  have hK₅_pos : ∀ k : Fin (T + 1), 0 < K₅ k := fun k ↦ by
    induction k using Fin.reverseInduction with
    | last => rw [hK₅_last]; exact zero_lt_one
    | cast t ih =>
      rw [hK₅_cast]
      have hC := M.hatCLipConst_pos hLip t
      have hF := M.hatFLipConst_pos hLip t
      positivity
  have hC₅_nonneg : ∀ k : Fin (T + 1), 0 ≤ C₅ k := fun k ↦ by
    induction k using Fin.reverseInduction with
    | last => rw [hC₅_last]
    | cast t ih =>
      rw [hC₅_cast]
      have hK := (hK₅_pos t.succ).le
      positivity
  refine ⟨K₅, C₅, hK₅_pos, hC₅_nonneg, fun {n} hn k ↦ ?_⟩
  induction k using Fin.reverseInduction with
  | last =>
    intro m _ z _
    rw [M.mfsV_last, M.hatV_last, sub_self, abs_zero, hK₅_last, hC₅_last, one_mul, zero_div,
      add_zero]
    exact norm_nonneg _
  | cast t ih =>
    intro m hm z hz
    rw [hK₅_cast, hC₅_cast]
    refine M.abs_mfsV_sub_hatV_castSucc_le hn t hm z fun γ ↦ ?_
    have hm_cube : m ∈ unitCube X :=
      discreteSimplex_subset_unitCube (empiricalSimplex_subset_discreteSimplex hm)
    have hz_cube : z ∈ unitCube X := discreteSimplex_subset_unitCube hz
    have hc : |M.hatC t m γ - M.hatC t z γ| ≤ M.hatCLipConst hLip t * ‖m - z‖ :=
      M.abs_hatC_sub_le hLip t γ hm_cube hz_cube
    let z' : X → ℝ := M.hatF t z γ
    have hz' : z' ∈ ProbabilityTheory.discreteSimplex X := M.hatF_mem_discreteSimplex t hz γ
    have hcond : |M.condExpNext hn t m hm γ (M.mfsV hn t.succ) - M.hatV t.succ z'| ≤
        K₅ t.succ * M.condExpNext hn t m hm γ (fun m' ↦ ‖m' - z'‖) +
          C₅ t.succ / Real.sqrt n := by
      calc |M.condExpNext hn t m hm γ (M.mfsV hn t.succ) - M.hatV t.succ z'|
          ≤ M.condExpNext hn t m hm γ
              (fun m' ↦ K₅ t.succ * ‖m' - z'‖ + C₅ t.succ / Real.sqrt n) :=
            M.abs_condExpNext_sub_const_le hn t m hm γ (M.mfsV hn t.succ) (M.hatV t.succ z')
              (fun m' hm' ↦ ih m' hm' z' hz')
        _ = K₅ t.succ * M.condExpNext hn t m hm γ (fun m' ↦ ‖m' - z'‖) +
              C₅ t.succ / Real.sqrt n := by
            rw [M.condExpNext_add, M.condExpNext_const_mul, M.condExpNext_const]
    have hstep : M.condExpNext hn t m hm γ (fun m' ↦ ‖m' - z'‖) ≤
        M.hatFLipConst hLip t * ‖m - z‖ + (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by
      rw [M.condExpNext_def]
      simpa only [z', empiricalDist_canonStateVec hn hm] using
        M.sum_transProb_norm_empiricalDist_sub_hatF_z_le hLip hn t
          (canonStateVec hn hm) hz_cube γ
    have hK_nonneg : 0 ≤ K₅ t.succ := (hK₅_pos t.succ).le
    calc |(M.hatC t m γ + M.condExpNext hn t m hm γ (M.mfsV hn t.succ)) -
            (M.hatC t z γ + M.hatV t.succ z')|
        = |(M.hatC t m γ - M.hatC t z γ) +
            (M.condExpNext hn t m hm γ (M.mfsV hn t.succ) - M.hatV t.succ z')| := by ring_nf
      _ ≤ |M.hatC t m γ - M.hatC t z γ| +
            |M.condExpNext hn t m hm γ (M.mfsV hn t.succ) - M.hatV t.succ z'| := abs_add_le _ _
      _ ≤ M.hatCLipConst hLip t * ‖m - z‖ +
            (K₅ t.succ * M.condExpNext hn t m hm γ (fun m' ↦ ‖m' - z'‖) +
              C₅ t.succ / Real.sqrt n) := add_le_add hc hcond
      _ ≤ M.hatCLipConst hLip t * ‖m - z‖ +
            (K₅ t.succ * (M.hatFLipConst hLip t * ‖m - z‖ +
              (Fintype.card X : ℝ) / (2 * Real.sqrt n)) +
              C₅ t.succ / Real.sqrt n) := by gcongr
      _ = (M.hatCLipConst hLip t + K₅ t.succ * M.hatFLipConst hLip t) * ‖m - z‖ +
            (C₅ t.succ + K₅ t.succ * ((Fintype.card X : ℝ) / 2)) / Real.sqrt n := by
          simp only [div_eq_mul_inv, mul_inv]
          ring

/-- Chosen positive Lipschitz constant $K^5_k$ comparing `M.mfsV` and `M.hatV` under
`M.IsMeanFieldLipschitz`. -/
noncomputable def MeanFieldModel.valueDiffLipConst (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) : Fin (T + 1) → ℝ :=
  (M.exists_abs_mfsV_sub_hatV_le hLip).choose

/-- Chosen nonnegative `1 / √n` rate constant comparing `M.mfsV` and `M.hatV` under
`M.IsMeanFieldLipschitz`. -/
noncomputable def MeanFieldModel.valueDiffRateConst (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) : Fin (T + 1) → ℝ :=
  (M.exists_abs_mfsV_sub_hatV_le hLip).choose_spec.choose

/-- `M.valueDiffLipConst hLip k` is strictly positive for every `k : Fin (T + 1)`. -/
theorem MeanFieldModel.valueDiffLipConst_pos (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) (k : Fin (T + 1)) :
    0 < M.valueDiffLipConst hLip k :=
  (M.exists_abs_mfsV_sub_hatV_le hLip).choose_spec.choose_spec.1 k

/-- `M.valueDiffRateConst hLip k` is nonnegative for every `k : Fin (T + 1)`. -/
theorem MeanFieldModel.valueDiffRateConst_nonneg (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) (k : Fin (T + 1)) :
    0 ≤ M.valueDiffRateConst hLip k :=
  (M.exists_abs_mfsV_sub_hatV_le hLip).choose_spec.choose_spec.2.1 k

/-- Uniform non-asymptotic approximation bound between `M.mfsV` on `empiricalSimplex X n` (`0 < n`)
and `M.hatV` on `ProbabilityTheory.discreteSimplex X`. -/
theorem MeanFieldModel.abs_mfsV_sub_hatV_le (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) {n : ℕ} (hn : 0 < n) (k : Fin (T + 1))
    {m : X → ℝ} (hm : m ∈ empiricalSimplex X n)
    {z : X → ℝ} (hz : z ∈ ProbabilityTheory.discreteSimplex X) :
    |M.mfsV hn k m - M.hatV k z| ≤
      M.valueDiffLipConst hLip k * ‖m - z‖ + M.valueDiffRateConst hLip k / Real.sqrt n :=
  (M.exists_abs_mfsV_sub_hatV_le hLip).choose_spec.choose_spec.2.2 hn k m hm z hz

/-- Asymptotic `O(1 / √n)` formulation of  at any step
`t : Fin T`, uniform over all `m ∈ empiricalSimplex X n` and `z ∈ discreteSimplex X`. -/
theorem MeanFieldModel.isBigO_abs_mfsV_sub_hatV
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz) (t : Fin T) :
    ∃ K₅ : ℝ, 0 < K₅ ∧ ∃ r : ℕ → ℝ,
      (r =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧
      ∀ {n : ℕ} (hn : 0 < n),
        ∀ m ∈ empiricalSimplex X n,
        ∀ z ∈ ProbabilityTheory.discreteSimplex X,
          |M.mfsV hn t.castSucc m - M.hatV t.castSucc z| ≤ K₅ * ‖m - z‖ + r n :=
  ⟨M.valueDiffLipConst hLip t.castSucc, M.valueDiffLipConst_pos hLip t.castSucc,
    fun n ↦ M.valueDiffRateConst hLip t.castSucc / Real.sqrt n,
    isBigO_const_div_sqrt (M.valueDiffRateConst_nonneg hLip t.castSucc),
    fun hn _ hm _ hz ↦ M.abs_mfsV_sub_hatV_le hLip hn t.castSucc hm hz⟩

end ValueFunctionDifference

/-! ### Step 1: Optimal Finite-Population MFS Cost vs. Deterministic Initial Value -/

section OptimalCostGap

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Non-asymptotic `O(1 / √n)` bound between the canonical optimal MFS cost `M.popOptimalMFSCost n`
and the deterministic value `M.hatV 0 M.initLaw` (`\eqref{eq:error-performance-inequality}`). -/
theorem MeanFieldModel.exists_abs_popOptimalMFSCost_sub_hatV_le
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {n : ℕ}, 0 < n → |M.popOptimalMFSCost n - M.hatV 0 M.initLaw| ≤ C₁ / Real.sqrt n := by
  let C₁ : ℝ :=
    M.valueDiffLipConst hLip 0 * ((Fintype.card X : ℝ) / 2) + M.valueDiffRateConst hLip 0 + 1
  have hK₀ : 0 < M.valueDiffLipConst hLip 0 := M.valueDiffLipConst_pos hLip 0
  have hR₀ : 0 ≤ M.valueDiffRateConst hLip 0 := M.valueDiffRateConst_nonneg hLip 0
  refine ⟨C₁, by positivity, fun {n} hn ↦ ?_⟩
  let P := M.canonicalMeasure n
  have hCan := M.isPopulationRealization_canonical n
  have hP : IsProbabilityMeasure P := hCan.isProbabilityMeasure
  have hIntV : Integrable (fun ω ↦ M.mfsV hn 0 (empiricalDist (canonicalInit ω))) P :=
    integrable_comp_fintype canonicalInit hCan.measurableSet_xInit_eq
      (fun xs ↦ M.mfsV hn 0 (empiricalDist xs))
  have hIntConst : Integrable (fun _ : CanonicalSampleSpace X W n T ↦ M.hatV 0 M.initLaw) P :=
    integrable_const _
  have hIntNorm : Integrable (fun ω ↦ ‖empiricalDist (canonicalInit ω) - M.initLaw‖) P :=
    integrable_comp_fintype canonicalInit hCan.measurableSet_xInit_eq
      (fun xs ↦ ‖empiricalDist xs - M.initLaw‖)
  calc |M.popOptimalMFSCost n - M.hatV 0 M.initLaw|
      = |(∫ ω, M.mfsV hn 0 (empiricalDist (canonicalInit ω)) ∂P) -
          ∫ (_ω : CanonicalSampleSpace X W n T), M.hatV 0 M.initLaw ∂P| := by
        rw [M.popOptimalMFSCost_eq_integral_mfsV hn, integral_const, probReal_univ, smul_eq_mul,
          one_mul]
    _ = |∫ ω, (M.mfsV hn 0 (empiricalDist (canonicalInit ω)) - M.hatV 0 M.initLaw) ∂P| := by
        rw [← integral_sub hIntV hIntConst]
    _ ≤ ∫ ω, |M.mfsV hn 0 (empiricalDist (canonicalInit ω)) - M.hatV 0 M.initLaw| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, (M.valueDiffLipConst hLip 0 * ‖empiricalDist (canonicalInit ω) - M.initLaw‖ +
          M.valueDiffRateConst hLip 0 / Real.sqrt n) ∂P := by
        refine integral_mono (hIntV.sub hIntConst).abs
          ((hIntNorm.const_mul _).add (integrable_const _)) fun ω ↦ ?_
        exact M.abs_mfsV_sub_hatV_le hLip hn 0
          (empiricalDist_mem_empiricalSimplex hn (canonicalInit ω)) M.initLaw_mem_discreteSimplex
    _ = M.valueDiffLipConst hLip 0 * (∫ ω, ‖empiricalDist (canonicalInit ω) - M.initLaw‖ ∂P) +
          M.valueDiffRateConst hLip 0 / Real.sqrt n := by
        rw [integral_add (hIntNorm.const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ M.valueDiffLipConst hLip 0 * ((Fintype.card X : ℝ) / (2 * Real.sqrt n)) +
          M.valueDiffRateConst hLip 0 / Real.sqrt n := by
        have hK₀_le : 0 ≤ M.valueDiffLipConst hLip 0 := hK₀.le
        have hInit := hCan.integral_norm_initMeanField_sub_le hn
        gcongr
    _ = (M.valueDiffLipConst hLip 0 * ((Fintype.card X : ℝ) / 2) +
          M.valueDiffRateConst hLip 0) / Real.sqrt n := by
        simp only [div_eq_mul_inv, mul_inv]
        ring
    _ ≤ C₁ / Real.sqrt n := by
        gcongr
        dsimp only [C₁]
        linarith

/-- Chosen positive `1 / √n` rate constant bounding `|J^* - \hat{V}_1(\mathbb{P}(x_1))|` under
`M.IsMeanFieldLipschitz`. -/
noncomputable def MeanFieldModel.optimalGapConst (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) : ℝ :=
  (M.exists_abs_popOptimalMFSCost_sub_hatV_le hLip).choose

/-- `M.optimalGapConst hLip` is strictly positive. -/
theorem MeanFieldModel.optimalGapConst_pos (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) :
    0 < M.optimalGapConst hLip :=
  (M.exists_abs_popOptimalMFSCost_sub_hatV_le hLip).choose_spec.1

/-- Canonical-realization bound `|M.popOptimalMFSCost n - M.hatV 0 M.initLaw| ≤ C₁ / √n` for
`0 < n`. -/
theorem MeanFieldModel.abs_popOptimalMFSCost_sub_hatV_le (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) {n : ℕ} (hn : 0 < n) :
    |M.popOptimalMFSCost n - M.hatV 0 M.initLaw| ≤ M.optimalGapConst hLip / Real.sqrt n :=
  (M.exists_abs_popOptimalMFSCost_sub_hatV_le hLip).choose_spec.2 hn

/-- Realization-independent bound `|M.optimalMFSCost P xInit noise - M.hatV 0 M.initLaw| ≤ C₁ / √n`
on any population realization `hReal` (`0 < n`). -/
theorem MeanFieldModel.IsPopulationRealization.abs_optimalMFSCost_sub_hatV_le
    {M : MeanFieldModel X U W T} [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n) :
    |M.optimalMFSCost P xInit noise - M.hatV 0 M.initLaw| ≤
      M.optimalGapConst hLip / Real.sqrt n := by
  rw [hReal.optimalMFSCost_eq_popOptimalMFSCost]
  exact M.abs_popOptimalMFSCost_sub_hatV_le hLip hn

universe u in
/-- Existence of a realization-independent positive constant `C₁` such that
`|M.optimalMFSCost P xInit noise - M.hatV 0 M.initLaw| ≤ C₁ / √n` across all population sizes
`n > 0` and realizations `hReal`. -/
theorem MeanFieldModel.exists_abs_optimalMFSCost_sub_hatV_le
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {n : ℕ}, 0 < n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
        (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W),
        M.IsPopulationRealization n P xInit noise →
        |M.optimalMFSCost P xInit noise - M.hatV 0 M.initLaw| ≤ C₁ / Real.sqrt n := by
  refine ⟨M.optimalGapConst hLip, M.optimalGapConst_pos hLip, ?_⟩
  intro n hn Ω _ P xInit noise hReal
  exact hReal.abs_optimalMFSCost_sub_hatV_le hLip hn

end OptimalCostGap

/-! ### Step 2: Forward-Trajectory Concentration and Decentralized Cost Evaluation -/

section DecentralizedCostGap

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Forward-recursively defined `1 / √n` trajectory concentration constant bounding
$\mathbb{E}[\|\hat{m}_k - z_k\|_\infty]$ uniformly over decentralized strategies `γ`
(`\eqref{eq:hat j- hat v- 2}`). -/
noncomputable def MeanFieldModel.trajGapConst (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) : Fin (T + 1) → ℝ :=
  Fin.induction ((Fintype.card X : ℝ) / 2 + 1)
    (fun t Ct ↦ M.hatFLipConst hLip t * Ct + (Fintype.card X : ℝ) / 2)

lemma MeanFieldModel.trajGapConst_def (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) :
    M.trajGapConst hLip = Fin.induction ((Fintype.card X : ℝ) / 2 + 1)
      (fun t Ct ↦ M.hatFLipConst hLip t * Ct + (Fintype.card X : ℝ) / 2) := rfl

@[simp]
theorem MeanFieldModel.trajGapConst_zero (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) :
    M.trajGapConst hLip 0 = (Fintype.card X : ℝ) / 2 + 1 := by
  simp [MeanFieldModel.trajGapConst]

@[simp]
theorem MeanFieldModel.trajGapConst_succ (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) (t : Fin T) :
    M.trajGapConst hLip t.succ =
      M.hatFLipConst hLip t * M.trajGapConst hLip t.castSucc + (Fintype.card X : ℝ) / 2 := by
  simp [MeanFieldModel.trajGapConst]

/-- `M.trajGapConst hLip k` is strictly positive at every step `k : Fin (T + 1)`. -/
theorem MeanFieldModel.trajGapConst_pos (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) (k : Fin (T + 1)) :
    0 < M.trajGapConst hLip k := by
  induction k using Fin.induction with
  | zero => rw [M.trajGapConst_zero]; positivity
  | succ t ih =>
    rw [M.trajGapConst_succ]
    have hF := M.hatFLipConst_pos hLip t
    positivity

namespace MeanFieldModel.IsPopulationRealization

/-- Forward-trajectory mean-field concentration bound: under any decentralized strategy `γ` and any
population realization `hReal` (`0 < n`), the expected supremum-norm deviation between the empirical
mean-field path and `M.detMeanFieldPath γ` at step `k` is at most `M.trajGapConst hLip k / √n`
(`\eqref{eq:hat j- hat v- 2}`). -/
theorem integral_norm_decentralizedMeanFieldPath_sub_detMeanFieldPath_le
    {M : MeanFieldModel X U W T} (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    (γ : DecentralizedStrategy X U T) (k : Fin (T + 1)) :
    ∫ ω, ‖M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) k -
        M.detMeanFieldPath γ k‖ ∂P ≤
      M.trajGapConst hLip k / Real.sqrt n := by
  induction k using Fin.induction with
  | zero =>
    simp only [M.decentralizedMeanFieldPath_apply, M.decentralizedStatePath_zero,
      M.detMeanFieldPath_zero, M.trajGapConst_zero]
    calc ∫ ω, ‖empiricalDist (xInit ω) - M.initLaw‖ ∂P
        ≤ (Fintype.card X : ℝ) / (2 * Real.sqrt n) :=
          hReal.integral_norm_initMeanField_sub_le hn
      _ = ((Fintype.card X : ℝ) / 2) / Real.sqrt n := by
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ ≤ ((Fintype.card X : ℝ) / 2 + 1) / Real.sqrt n := by
          gcongr
          linarith
  | succ t ih =>
    rw [M.detMeanFieldPath_succ, M.trajGapConst_succ]
    have hz : M.detMeanFieldPath γ t.castSucc ∈ unitCube X :=
      M.detMeanFieldPath_mem_unitCube γ t.castSucc
    have hF_nonneg : 0 ≤ M.hatFLipConst hLip t := (M.hatFLipConst_pos hLip t).le
    calc ∫ ω, ‖M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.succ -
            M.hatF t (M.detMeanFieldPath γ t.castSucc) (γ t)‖ ∂P
        ≤ M.hatFLipConst hLip t *
            (∫ ω, ‖M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc -
              M.detMeanFieldPath γ t.castSucc‖ ∂P) +
            (Fintype.card X : ℝ) / (2 * Real.sqrt n) :=
          hReal.integral_norm_decentralizedMeanFieldPath_succ_sub_le hLip hn t hz γ
      _ ≤ M.hatFLipConst hLip t * (M.trajGapConst hLip t.castSucc / Real.sqrt n) +
            (Fintype.card X : ℝ) / (2 * Real.sqrt n) := by gcongr
      _ = (M.hatFLipConst hLip t * M.trajGapConst hLip t.castSucc +
            (Fintype.card X : ℝ) / 2) / Real.sqrt n := by
          simp only [div_eq_mul_inv, mul_inv]
          ring

end MeanFieldModel.IsPopulationRealization

universe u in
/-- Existence of positive trajectory-deviation constants `C_traj : Fin (T + 1) → ℝ` independent of
`n`, `γ`, and the probability space (`\eqref{eq:hat j- hat v- 2}`). -/
theorem MeanFieldModel.exists_integral_norm_decentralizedMeanFieldPath_sub_detMeanFieldPath_le
    (M : MeanFieldModel X U W T) (hLip : M.IsMeanFieldLipschitz) :
    ∃ C_traj : Fin (T + 1) → ℝ, (∀ k, 0 < C_traj k) ∧
      ∀ (γ : DecentralizedStrategy X U T) {n : ℕ}, 0 < n →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
        (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W),
        M.IsPopulationRealization n P xInit noise →
        ∀ k : Fin (T + 1),
          ∫ ω, ‖M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) k -
              M.detMeanFieldPath γ k‖ ∂P ≤
            C_traj k / Real.sqrt n := by
  refine ⟨M.trajGapConst hLip, M.trajGapConst_pos hLip, ?_⟩
  intro γ n hn Ω _ P xInit noise hReal k
  exact hReal.integral_norm_decentralizedMeanFieldPath_sub_detMeanFieldPath_le hLip hn γ k

/-- Positive `1 / √n` rate constant bounding the gap between `M.decentralizedCost` and the
deterministic cumulative cost along `M.detMeanFieldPath` uniformly over all decentralized
strategies `γ` (`\eqref{eq:hat j- hat v- 1}`). -/
noncomputable def MeanFieldModel.decentralizedCostGapConst (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) : ℝ :=
  (∑ t : Fin T, M.hatCLipConst hLip t * M.trajGapConst hLip t.castSucc) + 1

lemma MeanFieldModel.decentralizedCostGapConst_def (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) :
    M.decentralizedCostGapConst hLip =
      (∑ t : Fin T, M.hatCLipConst hLip t * M.trajGapConst hLip t.castSucc) + 1 := rfl

/-- `M.decentralizedCostGapConst hLip` is strictly positive. -/
theorem MeanFieldModel.decentralizedCostGapConst_pos (M : MeanFieldModel X U W T)
    (hLip : M.IsMeanFieldLipschitz) :
    0 < M.decentralizedCostGapConst hLip := by
  rw [M.decentralizedCostGapConst_def]
  have hsum : 0 ≤ ∑ t : Fin T, M.hatCLipConst hLip t * M.trajGapConst hLip t.castSucc :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (M.hatCLipConst_pos hLip t).le
      (M.trajGapConst_pos hLip t.castSucc).le
  linarith

/-- Uniform `O(1 / √n)` evaluation bound between the finite-population decentralized cost of any
strategy `γ` and its deterministic cumulative cost along `M.detMeanFieldPath γ`
(`\eqref{eq:hat j- hat v- 1}`). -/
theorem MeanFieldModel.IsPopulationRealization.abs_decentralizedCost_sub_sum_hatC_le
    {M : MeanFieldModel X U W T} (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    (γ : DecentralizedStrategy X U T) :
    |M.decentralizedCost P xInit noise γ -
        ∑ t : Fin T, M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t)| ≤
      M.decentralizedCostGapConst hLip / Real.sqrt n := by
  have hP : IsProbabilityMeasure P := hReal.isProbabilityMeasure
  let g := DecentralizedStrategy.toMFSStrategy γ
  rw [hReal.decentralizedCost_eq_sum_integral_hatC hn γ, ← Finset.sum_sub_distrib]
  have hterm : ∀ t : Fin T,
      |(∫ ω, M.hatC t
            (M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc) (γ t) ∂P) -
          M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t)| ≤
        M.hatCLipConst hLip t * (M.trajGapConst hLip t.castSucc / Real.sqrt n) := fun t ↦ by
    have hmeas_path : ∀ xs : Fin n → X,
        MeasurableSet {ω | M.decentralizedStatePath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc =
          xs} := by
      simp_rw [M.decentralizedStatePath_def]
      exact hReal.measurableSet_mfsStatePath_eq g t.castSucc
    have hIntC : Integrable (fun ω ↦ M.hatC t
        (M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc) (γ t)) P := by
      simp_rw [M.decentralizedMeanFieldPath_apply]
      exact integrable_comp_fintype _ hmeas_path (fun xs ↦ M.hatC t (empiricalDist xs) (γ t))
    have hIntConst :
        Integrable (fun _ : Ω ↦ M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t)) P :=
      integrable_const _
    have hIntNorm : Integrable (fun ω ↦
        ‖M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc -
          M.detMeanFieldPath γ t.castSucc‖) P := by
      simp_rw [M.decentralizedMeanFieldPath_apply]
      exact integrable_comp_fintype _ hmeas_path
        (fun xs ↦ ‖empiricalDist xs - M.detMeanFieldPath γ t.castSucc‖)
    have hz : M.detMeanFieldPath γ t.castSucc ∈ unitCube X :=
      M.detMeanFieldPath_mem_unitCube γ t.castSucc
    have hK₄ : 0 ≤ M.hatCLipConst hLip t := (M.hatCLipConst_pos hLip t).le
    calc |(∫ ω, M.hatC t
              (M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc) (γ t) ∂P) -
            M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t)|
        = |(∫ ω, M.hatC t
              (M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc) (γ t) ∂P) -
            ∫ (_ω : Ω), M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t) ∂P| := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ = |∫ ω, (M.hatC t
              (M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc) (γ t) -
            M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t)) ∂P| := by
          rw [← integral_sub hIntC hIntConst]
      _ ≤ ∫ ω, |M.hatC t
              (M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc) (γ t) -
            M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, M.hatCLipConst hLip t *
            ‖M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc -
              M.detMeanFieldPath γ t.castSucc‖ ∂P := by
          refine integral_mono (hIntC.sub hIntConst).abs (hIntNorm.const_mul _) fun ω ↦ ?_
          rw [M.decentralizedMeanFieldPath_apply]
          exact M.abs_hatC_sub_le hLip t (γ t) (empiricalDist_mem_unitCube _) hz
      _ = M.hatCLipConst hLip t *
            ∫ ω, ‖M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc -
              M.detMeanFieldPath γ t.castSucc‖ ∂P :=
          integral_const_mul _ _
      _ ≤ M.hatCLipConst hLip t * (M.trajGapConst hLip t.castSucc / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left
            (hReal.integral_norm_decentralizedMeanFieldPath_sub_detMeanFieldPath_le
              hLip hn γ t.castSucc) hK₄
  calc |∑ t : Fin T,
          ((∫ ω, M.hatC t
              (M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc) (γ t) ∂P) -
            M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t))|
      ≤ ∑ t : Fin T,
          |(∫ ω, M.hatC t
              (M.decentralizedMeanFieldPath γ (xInit ω) (fun s ↦ noise s ω) t.castSucc) (γ t) ∂P) -
            M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : Fin T, M.hatCLipConst hLip t * (M.trajGapConst hLip t.castSucc / Real.sqrt n) :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = (∑ t : Fin T, M.hatCLipConst hLip t * M.trajGapConst hLip t.castSucc) / Real.sqrt n := by
        simp_rw [← mul_div_assoc]
        rw [← Finset.sum_div]
    _ ≤ M.decentralizedCostGapConst hLip / Real.sqrt n := by
        rw [M.decentralizedCostGapConst_def]
        gcongr
        linarith

/-- Canonical-realization specialization of `abs_decentralizedCost_sub_sum_hatC_le`. -/
theorem MeanFieldModel.abs_popDecentralizedCost_sub_sum_hatC_le
    (M : MeanFieldModel X U W T) (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} (hn : 0 < n) (γ : DecentralizedStrategy X U T) :
    |M.popDecentralizedCost n γ -
        ∑ t : Fin T, M.hatC t (M.detMeanFieldPath γ t.castSucc) (γ t)| ≤
      M.decentralizedCostGapConst hLip / Real.sqrt n := by
  rw [M.popDecentralizedCost_def]
  exact (M.isPopulationRealization_canonical n).abs_decentralizedCost_sub_sum_hatC_le hLip hn γ

/-- For any decentralized strategy `γ` attaining `M.IsHatVArgmin` along `M.detMeanFieldPath γ`,
`|M.decentralizedCost P xInit noise γ - M.hatV 0 M.initLaw| ≤ C₂ / √n`
(`\eqref{eq:hat j- hat v- 1}`–`\eqref{eq:hat j- hat v- 2}`). -/
theorem MeanFieldModel.IsPopulationRealization.abs_decentralizedCost_sub_hatV_le
    {M : MeanFieldModel X U W T} (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xInit : Ω → Fin n → X} {noise : Fin T → Ω → Fin n → W}
    (hReal : M.IsPopulationRealization n P xInit noise) (hn : 0 < n)
    {γ : DecentralizedStrategy X U T}
    (hOpt : ∀ t : Fin T, M.IsHatVArgmin t (M.detMeanFieldPath γ t.castSucc) (γ t)) :
    |M.decentralizedCost P xInit noise γ - M.hatV 0 M.initLaw| ≤
      M.decentralizedCostGapConst hLip / Real.sqrt n := by
  rw [M.hatV_zero_eq_sum_hatC hOpt]
  exact hReal.abs_decentralizedCost_sub_sum_hatC_le hLip hn γ

/-- Canonical-realization bound `|M.popDecentralizedCost n γ - M.hatV 0 M.initLaw| ≤ C₂ / √n` for
any decentralized strategy `γ` attaining `M.IsHatVArgmin` along `M.detMeanFieldPath γ`. -/
theorem MeanFieldModel.abs_popDecentralizedCost_sub_hatV_le
    (M : MeanFieldModel X U W T) (hLip : M.IsMeanFieldLipschitz) {n : ℕ} (hn : 0 < n)
    {γ : DecentralizedStrategy X U T}
    (hOpt : ∀ t : Fin T, M.IsHatVArgmin t (M.detMeanFieldPath γ t.castSucc) (γ t)) :
    |M.popDecentralizedCost n γ - M.hatV 0 M.initLaw| ≤
      M.decentralizedCostGapConst hLip / Real.sqrt n := by
  rw [M.popDecentralizedCost_def]
  exact (M.isPopulationRealization_canonical n).abs_decentralizedCost_sub_hatV_le hLip hn hOpt

universe u in
/-- Existence of a positive constant `C₂` independent of `n`, `γ`, and the realization such that
`|M.decentralizedCost P xInit noise γ - M.hatV 0 M.initLaw| ≤ C₂ / √n` whenever `γ` attains
`M.IsHatVArgmin` along `M.detMeanFieldPath γ`. -/
theorem MeanFieldModel.exists_abs_decentralizedCost_sub_hatV_le
    (M : MeanFieldModel X U W T) (hLip : M.IsMeanFieldLipschitz) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {γ : DecentralizedStrategy X U T},
        (∀ t : Fin T, M.IsHatVArgmin t (M.detMeanFieldPath γ t.castSucc) (γ t)) →
        ∀ {n : ℕ}, 0 < n →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
          (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W),
          M.IsPopulationRealization n P xInit noise →
          |M.decentralizedCost P xInit noise γ - M.hatV 0 M.initLaw| ≤ C₂ / Real.sqrt n := by
  refine ⟨M.decentralizedCostGapConst hLip, M.decentralizedCostGapConst_pos hLip, ?_⟩
  intro γ hOpt n hn Ω _ P xInit noise hReal
  exact hReal.abs_decentralizedCost_sub_hatV_le hLip hn hOpt

end DecentralizedCostGap

/-! ### Offline Selector Synthesis and Main Certainty Equivalence Theorem (Theorem 1) -/

section CertaintyEquivalence

variable {X U W : Type*} [Fintype X] [Fintype U] [MeasurableSpace W] {T : ℕ}

/-- Offline deterministic mean-field trajectory $z_0 = \mathbb{P}(x_1)$,
$z_{t+1} = \hat{f}_t(z_t, \psi_t(z_t))$ induced by a local policy selector
$\psi : \mathrm{Fin}\,T \to (\mathcal{X} \to \mathbb{R}) \to (\mathcal{X} \to \mathcal{U})$
(`\eqref{eq:z-dynamics}`, `\eqref{eq:approximate-optimal-strategy}`). -/
noncomputable def MeanFieldModel.strategyMeanFieldFromSelector (M : MeanFieldModel X U W T)
    (ψ : Fin T → (X → ℝ) → (X → U)) : Fin (T + 1) → X → ℝ :=
  Fin.induction M.initLaw fun t z ↦ M.hatF t z (ψ t z)

lemma MeanFieldModel.strategyMeanFieldFromSelector_def (M : MeanFieldModel X U W T)
    (ψ : Fin T → (X → ℝ) → (X → U)) :
    M.strategyMeanFieldFromSelector ψ =
      Fin.induction M.initLaw fun t z ↦ M.hatF t z (ψ t z) := rfl

@[simp, grind =]
theorem MeanFieldModel.strategyMeanFieldFromSelector_zero (M : MeanFieldModel X U W T)
    (ψ : Fin T → (X → ℝ) → (X → U)) :
    M.strategyMeanFieldFromSelector ψ 0 = M.initLaw := by
  simp [MeanFieldModel.strategyMeanFieldFromSelector]

@[simp, grind =]
theorem MeanFieldModel.strategyMeanFieldFromSelector_succ (M : MeanFieldModel X U W T)
    (ψ : Fin T → (X → ℝ) → (X → U)) (t : Fin T) :
    M.strategyMeanFieldFromSelector ψ t.succ =
      M.hatF t (M.strategyMeanFieldFromSelector ψ t.castSucc)
        (ψ t (M.strategyMeanFieldFromSelector ψ t.castSucc)) := by
  simp [MeanFieldModel.strategyMeanFieldFromSelector]

/-- At every step `k`, `M.strategyMeanFieldFromSelector ψ k` belongs to
`ProbabilityTheory.discreteSimplex X`. -/
theorem MeanFieldModel.strategyMeanFieldFromSelector_mem_discreteSimplex
    (M : MeanFieldModel X U W T) (ψ : Fin T → (X → ℝ) → (X → U)) (k : Fin (T + 1)) :
    M.strategyMeanFieldFromSelector ψ k ∈ ProbabilityTheory.discreteSimplex X := by
  induction k using Fin.induction with
  | zero => simpa using M.initLaw_mem_discreteSimplex
  | succ t ih => simpa using M.hatF_mem_discreteSimplex t ih _

/-- Offline fully decentralized strategy $g_t(x) = \psi_t(z_t)(x)$ synthesized from a local policy
selector `ψ` (`\eqref{eq:approximate-optimal-strategy}`). -/
noncomputable def MeanFieldModel.strategyFromSelector (M : MeanFieldModel X U W T)
    (ψ : Fin T → (X → ℝ) → (X → U)) : DecentralizedStrategy X U T :=
  fun t x ↦ ψ t (M.strategyMeanFieldFromSelector ψ t.castSucc) x

lemma MeanFieldModel.strategyFromSelector_def (M : MeanFieldModel X U W T)
    (ψ : Fin T → (X → ℝ) → (X → U)) :
    M.strategyFromSelector ψ =
      fun t x ↦ ψ t (M.strategyMeanFieldFromSelector ψ t.castSucc) x := rfl

@[simp, grind =]
lemma MeanFieldModel.strategyFromSelector_apply (M : MeanFieldModel X U W T)
    (ψ : Fin T → (X → ℝ) → (X → U)) (t : Fin T) (x : X) :
    M.strategyFromSelector ψ t x =
      ψ t (M.strategyMeanFieldFromSelector ψ t.castSucc) x := rfl

/-- The deterministic mean-field trajectory induced by `M.strategyFromSelector ψ` equals
`M.strategyMeanFieldFromSelector ψ`. -/
@[simp]
theorem MeanFieldModel.detMeanFieldPath_strategyFromSelector (M : MeanFieldModel X U W T)
    (ψ : Fin T → (X → ℝ) → (X → U)) :
    M.detMeanFieldPath (M.strategyFromSelector ψ) = M.strategyMeanFieldFromSelector ψ := by
  funext k
  induction k using Fin.induction with
  | zero => simp
  | succ t ih =>
    rw [M.detMeanFieldPath_succ, M.strategyMeanFieldFromSelector_succ, ih,
      M.strategyFromSelector_def]

/-- Whenever `ψ t z` attains `M.IsHatVArgmin t z` for every `z ∈ discreteSimplex X`, the offline
strategy `M.strategyFromSelector ψ` attains `M.IsHatVArgmin` along its deterministic mean-field
trajectory at every step `t`. -/
theorem MeanFieldModel.isHatVArgmin_strategyFromSelector (M : MeanFieldModel X U W T)
    {ψ : Fin T → (X → ℝ) → (X → U)}
    (hψ : ∀ (t : Fin T), ∀ z ∈ ProbabilityTheory.discreteSimplex X,
      M.IsHatVArgmin t z (ψ t z))
    (t : Fin T) :
    M.IsHatVArgmin t (M.detMeanFieldPath (M.strategyFromSelector ψ) t.castSucc)
      (M.strategyFromSelector ψ t) := by
  rw [M.detMeanFieldPath_strategyFromSelector, M.strategyFromSelector_def]
  exact hψ t _ (M.strategyMeanFieldFromSelector_mem_discreteSimplex ψ t.castSucc)

/-- Specializing `M.strategyMeanFieldFromSelector` to `M.optDetPolicy` recovers
`M.certaintyEquivMeanFieldPath`. -/
@[simp]
theorem MeanFieldModel.strategyMeanFieldFromSelector_optDetPolicy
    (M : MeanFieldModel X U W T) [Nonempty U] :
    M.strategyMeanFieldFromSelector M.optDetPolicy = M.certaintyEquivMeanFieldPath := by
  funext k
  induction k using Fin.induction with
  | zero => rw [M.strategyMeanFieldFromSelector_zero, M.certaintyEquivMeanFieldPath_zero]
  | succ t ih => rw [M.strategyMeanFieldFromSelector_succ, M.certaintyEquivMeanFieldPath_succ, ih]

/-- Specializing `M.strategyFromSelector` to `M.optDetPolicy` recovers
`M.certaintyEquivStrategy`. -/
@[simp]
theorem MeanFieldModel.strategyFromSelector_optDetPolicy
    (M : MeanFieldModel X U W T) [Nonempty U] :
    M.strategyFromSelector M.optDetPolicy = M.certaintyEquivStrategy := by
  funext t x
  rw [M.strategyFromSelector_apply, M.strategyMeanFieldFromSelector_optDetPolicy,
    M.certaintyEquivStrategy_apply]

/-- Combined positive `1 / √n` certainty-equivalence error constant `C₁ + C₂` independent of `n`,
the selector `ψ`, and the probability space. -/
noncomputable def MeanFieldModel.certaintyEquivGapConst (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) : ℝ :=
  M.optimalGapConst hLip + M.decentralizedCostGapConst hLip

lemma MeanFieldModel.certaintyEquivGapConst_def (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) :
    M.certaintyEquivGapConst hLip =
      M.optimalGapConst hLip + M.decentralizedCostGapConst hLip := rfl

/-- `M.certaintyEquivGapConst hLip` is strictly positive. -/
theorem MeanFieldModel.certaintyEquivGapConst_pos (M : MeanFieldModel X U W T) [Nonempty U]
    (hLip : M.IsMeanFieldLipschitz) :
    0 < M.certaintyEquivGapConst hLip :=
  add_pos (M.optimalGapConst_pos hLip) (M.decentralizedCostGapConst_pos hLip)

/-- Explicit `C / √n` certainty-equivalence optimality bound for any decentralized strategy `γ`
attaining `M.IsHatVArgmin` along `M.detMeanFieldPath γ`. -/
theorem MeanFieldModel.abs_decentralizedCost_sub_optimalMFSCost_le
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    {γ : DecentralizedStrategy X U T}
    (hOpt : ∀ t : Fin T, M.IsHatVArgmin t (M.detMeanFieldPath γ t.castSucc) (γ t))
    {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W)
    (hReal : M.IsPopulationRealization n P xInit noise) :
    |M.decentralizedCost P xInit noise γ - M.optimalMFSCost P xInit noise| ≤
      M.certaintyEquivGapConst hLip / Real.sqrt n := by
  have h1 := hReal.abs_optimalMFSCost_sub_hatV_le hLip hn
  have h2 := hReal.abs_decentralizedCost_sub_hatV_le hLip hn hOpt
  calc |M.decentralizedCost P xInit noise γ - M.optimalMFSCost P xInit noise|
      = |(M.decentralizedCost P xInit noise γ - M.hatV 0 M.initLaw) -
          (M.optimalMFSCost P xInit noise - M.hatV 0 M.initLaw)| := by ring_nf
    _ ≤ |M.decentralizedCost P xInit noise γ - M.hatV 0 M.initLaw| +
          |M.optimalMFSCost P xInit noise - M.hatV 0 M.initLaw| := abs_sub _ _
    _ ≤ M.decentralizedCostGapConst hLip / Real.sqrt n +
          M.optimalGapConst hLip / Real.sqrt n := add_le_add h2 h1
    _ = M.certaintyEquivGapConst hLip / Real.sqrt n := by
        rw [M.certaintyEquivGapConst_def, add_comm, add_div]

/-- Any decentralized strategy `γ` attaining `M.IsHatVArgmin` along `M.detMeanFieldPath γ` is an
approximate solution `M.IsProblemSolution` with error `M.certaintyEquivGapConst hLip / √n` for
every `0 < n`. -/
theorem MeanFieldModel.isProblemSolution_of_isHatVArgmin
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    {γ : DecentralizedStrategy X U T}
    (hOpt : ∀ t : Fin T, M.IsHatVArgmin t (M.detMeanFieldPath γ t.castSucc) (γ t))
    {n : ℕ} (hn : 0 < n) :
    M.IsProblemSolution n γ (M.certaintyEquivGapConst hLip / Real.sqrt n) := by
  have hCan := M.isPopulationRealization_canonical n
  exact (hCan.isProblemSolution_iff γ _).mpr
    (M.abs_decentralizedCost_sub_optimalMFSCost_le hLip hOpt hn _ _ _ hCan)

/-- Trajectory-argmin `O(1 / √n)` certainty-equivalence theorem: any decentralized strategy `γ`
attaining `M.IsHatVArgmin` along `M.detMeanFieldPath γ` solves the finite-population team problem
within an `O(1 / √n)` optimality gap. -/
theorem MeanFieldModel.certaintyEquivalence_isBigO
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    {γ : DecentralizedStrategy X U T}
    (hOpt : ∀ t : Fin T, M.IsHatVArgmin t (M.detMeanFieldPath γ t.castSucc) (γ t)) :
    ∃ ε : ℕ → ℝ,
      (ε =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧
      ∀ {n : ℕ}, 0 < n → M.IsProblemSolution n γ (ε n) :=
  ⟨fun n ↦ M.certaintyEquivGapConst hLip / Real.sqrt n,
    isBigO_const_div_sqrt (M.certaintyEquivGapConst_pos hLip).le,
    fun hn ↦ M.isProblemSolution_of_isHatVArgmin hLip hOpt hn⟩

/-- Explicit `C / √n` certainty-equivalence bound for the offline strategy
`M.strategyFromSelector ψ` induced by any Bellman minimizer selector `ψ` on
`ProbabilityTheory.discreteSimplex X`, with `C > 0` independent of `n`, `ψ`, and the realization. -/
theorem MeanFieldModel.abs_decentralizedCost_strategyFromSelector_sub_optimalMFSCost_le
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    (ψ : Fin T → (X → ℝ) → (X → U))
    (hψ : ∀ (t : Fin T), ∀ z ∈ ProbabilityTheory.discreteSimplex X,
      M.IsHatVArgmin t z (ψ t z))
    {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W)
    (hReal : M.IsPopulationRealization n P xInit noise) :
    |M.decentralizedCost P xInit noise (M.strategyFromSelector ψ) -
        M.optimalMFSCost P xInit noise| ≤
      M.certaintyEquivGapConst hLip / Real.sqrt n :=
  M.abs_decentralizedCost_sub_optimalMFSCost_le hLip
    (M.isHatVArgmin_strategyFromSelector hψ) hn P xInit noise hReal

/-- Main certainty-equivalence theorem in exact selector form: under `M.IsMeanFieldLipschitz`,
for any Bellman minimizer
selector `ψ` on `ProbabilityTheory.discreteSimplex X`, the offline decentralized strategy
`M.strategyFromSelector ψ` achieves `M.IsProblemSolution` with error `ε(n) = O(1 / √n)`. -/
theorem MeanFieldModel.certaintyEquivalence_selector_isBigO
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    (ψ : Fin T → (X → ℝ) → (X → U))
    (hψ : ∀ (t : Fin T), ∀ z ∈ ProbabilityTheory.discreteSimplex X,
      M.IsHatVArgmin t z (ψ t z)) :
    ∃ ε : ℕ → ℝ,
      (ε =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧
      ∀ {n : ℕ}, 0 < n → M.IsProblemSolution n (M.strategyFromSelector ψ) (ε n) :=
  M.certaintyEquivalence_isBigO hLip (M.isHatVArgmin_strategyFromSelector hψ)

/-- Direct asymptotic `O(1 / √n)` optimality gap for `M.strategyFromSelector ψ` along any sequence
of population realizations `(Ω k, P k, xInit k, noise k)`. -/
theorem MeanFieldModel.isBigO_decentralizedCost_strategyFromSelector_sub_optimalMFSCost
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    (ψ : Fin T → (X → ℝ) → (X → U))
    (hψ : ∀ (t : Fin T), ∀ z ∈ ProbabilityTheory.discreteSimplex X,
      M.IsHatVArgmin t z (ψ t z))
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    (xInit : ∀ k, Ω k → Fin k → X) (noise : ∀ k, Fin T → Ω k → Fin k → W)
    (hReal : ∀ k, M.IsPopulationRealization k (P k) (xInit k) (noise k)) :
    (fun n : ℕ ↦
      M.decentralizedCost (P n) (xInit n) (noise n) (M.strategyFromSelector ψ) -
        M.optimalMFSCost (P n) (xInit n) (noise n))
      =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n := by
  refine Asymptotics.IsBigO.of_bound (M.certaintyEquivGapConst hLip) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg n)),
    ← mul_div_assoc, mul_one]
  exact M.abs_decentralizedCost_strategyFromSelector_sub_optimalMFSCost_le hLip ψ hψ hn
    (P n) (xInit n) (noise n) (hReal n)

/-- Explicit `C / √n` certainty-equivalence optimality bound for the canonical offline strategy
`M.certaintyEquivStrategy`. -/
theorem MeanFieldModel.abs_decentralizedCost_certaintyEquivStrategy_sub_optimalMFSCost_le
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz)
    {n : ℕ} (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (xInit : Ω → Fin n → X) (noise : Fin T → Ω → Fin n → W)
    (hReal : M.IsPopulationRealization n P xInit noise) :
    |M.decentralizedCost P xInit noise M.certaintyEquivStrategy -
        M.optimalMFSCost P xInit noise| ≤
      M.certaintyEquivGapConst hLip / Real.sqrt n :=
  M.abs_decentralizedCost_sub_optimalMFSCost_le hLip
    M.isHatVArgmin_certaintyEquivStrategy hn P xInit noise hReal

/-- Unconditional canonical certainty-equivalence theorem:
assuming only `[Nonempty U]` and `M.IsMeanFieldLipschitz`, the canonical offline strategy
`M.certaintyEquivStrategy` solves the finite-population team problem within an `O(1 / √n)`
optimality gap. -/
theorem MeanFieldModel.certaintyEquivalence_canonical_isBigO
    (M : MeanFieldModel X U W T) [Nonempty U] (hLip : M.IsMeanFieldLipschitz) :
    ∃ ε : ℕ → ℝ,
      (ε =O[Filter.atTop] fun n : ℕ ↦ 1 / Real.sqrt n) ∧
      ∀ {n : ℕ}, 0 < n → M.IsProblemSolution n M.certaintyEquivStrategy (ε n) :=
  M.certaintyEquivalence_isBigO hLip M.isHatVArgmin_certaintyEquivStrategy

end CertaintyEquivalence

end Papers.arxiv_2012_01020
