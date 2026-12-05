module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichang He, Bo Zhao, Zheng Zhang, "Active
   Sampling for Accelerated MRI with Low-Rank Tensors", arXiv:2012.12496 (v2, updated
   2021-05-22), https://arxiv.org/abs/2012.12496. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12496.TensorCompletion

/-!
# Query-by-Committee Active Tensor Sampling, Error–Variance Identity, and Pattern Constraints

Formalizes Section III (`active_strategy.tex`) of Zichang He,
Bo Zhao, and Zheng Zhang, *Active Sampling for Accelerated MRI with Low-Rank Tensors*
(`arXiv:2012.12496v2`):

1. **Query-by-Committee elementwise greedy selection**:
   mode-unfolding committee `{X_i}_{i=1}^d` and greedy acquisition `Ω ← Ω ∪ argmax_ξ u(ξ)`
   (`exists_max_elementUtility`, `greedyElementUpdate`).
2. **Predictive variance and error–variance decomposition (`active_strategy.tex:16-71`)**:
   - Eq. (3): data-consistent mode-`k` approximation `modeApproxTensor`,
     exact agreement with `T` on `Ω`, and consensus under split feasibility.
   - Eq. (4): committee expectation `committeeMeanTensor` (with ADMM
     uniform weights `uniformModeWeights`), residual `modeDiffTensor`, Hadamard product
     `hadamardProd`, and predictive variance tensor `predictiveVarianceTensor`, proving
     nonnegativity, exact vanishing on `Ω` (`predictiveVarianceTensor_of_mem`), and vanishing at
     full sampling (`predictiveVarianceTensor_eq_zero_of_univ`).
   - **Lemma 1 (Eq. 5, `active_strategy.tex:56-68`)**:
     `totalEnsembleError_eq_sum_sub_totalPredictiveVariance`, proving
     `μ_rec = ∑_{k=1}^d w_k μ_k - μ` whenever `∑_{k=1}^d w_k = 1`, together with the ensemble
     error-reduction inequality `totalEnsembleError_le_sum_modeApproxError`.
3. **Leverage scores and four greedy utility strategies (`active_strategy.tex:73-213`)**:
   - Eqs. (6)–(8) (left/right leverage scores, and
     `\label{eq:lev_measure}`): `modeElemLeverageScore` and `tensorLeverageUtility` via thin SVD
     leverage scores.
   - Max-normalization `normalizeUtility` and Methods 1–4 (`utilityVar`, `utilityLev`,
     `utilityVarAddLev`, `utilityVarMulLev`), proving nonnegativity, upper bounds (`≤ 2` and
     `≤ 1`), and vanishing of `Var` and `Var × Lev` on observed entries.
4. **Sampling under pattern constraints (`\label{sec:pattern_sample}`,
   `active_strategy.tex:215-232`)**:
   - Eq. (9): additive pattern utility
     `patternUtility u pat = ∑_{ξ ∈ pat} u(ξ)`, singleton degeneration (`patternUtility_singleton`),
     Cartesian fiber specialization `fiberPatternUtility` (`fiberPatternUtility_eq_colSum`),
     greedy pattern selection (`exists_max_patternUtility`), and batch top-`P` pattern selection
     (`exists_max_batchPatternUtility`).

## Main declarations

- `Papers.arxiv_2012_12496.exists_max_elementUtility`,
  `Papers.arxiv_2012_12496.greedyElementUpdate`.
- `Papers.arxiv_2012_12496.modeApproxTensor`,
  `Papers.arxiv_2012_12496.modeApproxTensor_of_mem`,
  `Papers.arxiv_2012_12496.modeApproxTensor_of_not_mem`,
  `Papers.arxiv_2012_12496.modeApproxTensor_eq_of_isFeasibleSplit`,
  `Papers.arxiv_2012_12496.uniformModeWeights`,
  `Papers.arxiv_2012_12496.committeeMeanTensor`,
  `Papers.arxiv_2012_12496.modeDiffTensor`,
  `Papers.arxiv_2012_12496.hadamardProd`,
  `Papers.arxiv_2012_12496.predictiveVarianceTensor`,
  `Papers.arxiv_2012_12496.predictiveVarianceTensor_nonneg`,
  `Papers.arxiv_2012_12496.predictiveVarianceTensor_of_mem`,
  `Papers.arxiv_2012_12496.predictiveVarianceTensor_eq_zero_iff`.
- `Papers.arxiv_2012_12496.totalPredictiveVariance`,
  `Papers.arxiv_2012_12496.totalPredictiveVariance_eq_sum_sq_frobeniusNorm`,
  `Papers.arxiv_2012_12496.modeApproxError`,
  `Papers.arxiv_2012_12496.totalEnsembleError`,
  `Papers.arxiv_2012_12496.totalEnsembleError_eq_sum_sub_totalPredictiveVariance`,
  `Papers.arxiv_2012_12496.totalEnsembleError_le_sum_modeApproxError`,
  `Papers.arxiv_2012_12496.totalEnsembleError_eq_zero_of_univ`.
- `Papers.arxiv_2012_12496.modeElemLeverageScore`,
  `Papers.arxiv_2012_12496.tensorLeverageUtility`,
  `Papers.arxiv_2012_12496.gridMaxValue`,
  `Papers.arxiv_2012_12496.normalizeUtility`,
  `Papers.arxiv_2012_12496.utilityVar`,
  `Papers.arxiv_2012_12496.utilityLev`,
  `Papers.arxiv_2012_12496.utilityVarAddLev`,
  `Papers.arxiv_2012_12496.utilityVarMulLev`.
- `Papers.arxiv_2012_12496.patternUtility`,
  `Papers.arxiv_2012_12496.patternUtility_singleton`,
  `Papers.arxiv_2012_12496.fiberPatternUtility`,
  `Papers.arxiv_2012_12496.fiberPatternUtility_eq_colSum`,
  `Papers.arxiv_2012_12496.exists_max_patternUtility`,
  `Papers.arxiv_2012_12496.batchPatternUtility`,
  `Papers.arxiv_2012_12496.exists_max_batchPatternUtility`.

## Source correspondence

- `active_strategy.tex`, Section `\label{sec:active_strategy}`:
  Subsection `\label{sec:element_sample}`, Eq. (3), Eq. (4), Lemma 1 (Eq. 5), Eq. (6)
  (left/right leverage scores), Eq. (7), Eq. (8), Methods 1–4
  (`active_strategy.tex:195-213`), Subsection `\label{sec:pattern_sample}`, and Eq. (9).
-/

public section

namespace Papers.arxiv_2012_12496

/-! ### 1. Query-by-Committee elementwise selection -/

section ElementSelection

/-- Existence of a utility-maximizing candidate entry `ξ* ∈ cand` for the greedy Query-by-Committee
rule `Ω ← Ω ∪ argmax_ξ u(ξ)` (`active_strategy.tex:12`). -/
theorem exists_max_elementUtility {d : ℕ} {n : Fin d → ℕ} (u : CoordTensor n)
    {cand : Finset ((j : Fin d) → Fin (n j))} (hcand : cand.Nonempty) :
    ∃ ξ_star ∈ cand, ∀ ξ ∈ cand, u ξ ≤ u ξ_star :=
  Finset.exists_max_image cand u hcand

/-- Greedy elementwise observation update `Ω ∪ {ξ}` (`active_strategy.tex:12`). -/
def greedyElementUpdate {d : ℕ} {n : Fin d → ℕ}
    (Ω : Finset ((j : Fin d) → Fin (n j))) (ξ : (j : Fin d) → Fin (n j)) :
    Finset ((j : Fin d) → Fin (n j)) :=
  insert ξ Ω

/-- Definitional expansion of `greedyElementUpdate`. -/
theorem greedyElementUpdate_def {d : ℕ} {n : Fin d → ℕ}
    (Ω : Finset ((j : Fin d) → Fin (n j))) (ξ : (j : Fin d) → Fin (n j)) :
    greedyElementUpdate Ω ξ = insert ξ Ω := by rfl

end ElementSelection

/-! ### 2. Predictive variance and error–variance decomposition (Eqs. 3–4 & Lemma 1, Eq. 5) -/

section PredictiveVariance

variable {d : ℕ} {n : Fin d → ℕ}

/-- Data-consistent mode-`k` low-rank approximation tensor `M̃_k` (Eq. (3)): obtained by folding
`X_k` along mode `k` and enforcing consistency
`M̃_k(Ω) ← T(Ω)` on observed entries. -/
noncomputable def modeApproxTensor (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (k : Fin d) : CoordTensor n :=
  fun ξ ↦ if ξ ∈ Ω then T ξ else modeFold k (X k) ξ

/-- Definitional expansion of `modeApproxTensor`. -/
theorem modeApproxTensor_def (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (k : Fin d) :
    modeApproxTensor Ω T X k = fun ξ ↦ if ξ ∈ Ω then T ξ else modeFold k (X k) ξ := by rfl

/-- On observed indices `ξ ∈ Ω`, every mode approximation `M̃_k(ξ)` equals `T(ξ)`. -/
@[simp, grind =]
theorem modeApproxTensor_of_mem {Ω : Finset ((j : Fin d) → Fin (n j))} (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (k : Fin d) {ξ : (j : Fin d) → Fin (n j)}
    (hξ : ξ ∈ Ω) :
    modeApproxTensor Ω T X k ξ = T ξ := by
  simp [modeApproxTensor_def, hξ]

/-- On unobserved indices `ξ ∉ Ω`, `M̃_k(ξ)` equals `Fold_k(X_k)(ξ)`. -/
@[simp, grind =]
theorem modeApproxTensor_of_not_mem {Ω : Finset ((j : Fin d) → Fin (n j))} (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (k : Fin d) {ξ : (j : Fin d) → Fin (n j)}
    (hξ : ξ ∉ Ω) :
    modeApproxTensor Ω T X k ξ = modeFold k (X k) ξ := by
  simp [modeApproxTensor_def, hξ]

/-- Under the splitting feasibility constraints `X_k = M_{(k)}` and `M_Ω = T_Ω`, every mode
approximation `M̃_k` equals `M`. -/
theorem modeApproxTensor_eq_of_isFeasibleSplit {Ω : Finset ((j : Fin d) → Fin (n j))}
    {T : CoordTensor n} {X : (k : Fin d) → ModeMatrix n k} {M : CoordTensor n}
    (hfeas : IsFeasibleSplitTensorCompletion Ω T X M) (k : Fin d) :
    modeApproxTensor Ω T X k = M := by
  rw [isFeasibleSplitTensorCompletion_def, isFeasibleTensorCompletion_def] at hfeas
  ext ξ
  by_cases hξ : ξ ∈ Ω
  · rw [modeApproxTensor_of_mem T X k hξ, hfeas.2 ξ hξ]
  · rw [modeApproxTensor_of_not_mem T X k hξ, hfeas.1 k, modeFold_modeUnfold]

/-- When all entries are observed (`Ω = Finset.univ`), every mode approximation equals `T`. -/
@[simp, grind =]
theorem modeApproxTensor_eq_target_of_univ (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (k : Fin d) :
    modeApproxTensor Finset.univ T X k = T := by
  ext ξ
  exact modeApproxTensor_of_mem T X k (Finset.mem_univ ξ)

/-- Uniform ADMM committee weights `w_i = 1 / d` (`active_strategy.tex:48`). -/
noncomputable def uniformModeWeights (d : ℕ) : Fin d → ℝ :=
  fun _ ↦ 1 / (d : ℝ)

/-- Definitional expansion of `uniformModeWeights`. -/
theorem uniformModeWeights_def (d : ℕ) :
    uniformModeWeights d = fun _ ↦ 1 / (d : ℝ) := by rfl

/-- Uniform mode weights are nonnegative. -/
theorem uniformModeWeights_nonneg (d : ℕ) (k : Fin d) :
    0 ≤ uniformModeWeights d k := by
  rw [uniformModeWeights_def]
  exact div_nonneg zero_le_one (Nat.cast_nonneg d)

/-- Uniform mode weights sum to `1` whenever `0 < d`. -/
theorem sum_uniformModeWeights {d : ℕ} (hd : 0 < d) :
    ∑ k : Fin d, uniformModeWeights d k = 1 := by
  simp only [uniformModeWeights_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne')

/-- Committee expectation `𝔼[M̃] = ∑_{k=1}^d w_k M̃_k` (`active_strategy.tex:49`). -/
noncomputable def committeeMeanTensor (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) : CoordTensor n :=
  fun ξ ↦ ∑ k : Fin d, w k * modeApproxTensor Ω T X k ξ

/-- Definitional expansion of `committeeMeanTensor`. -/
theorem committeeMeanTensor_def (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) :
    committeeMeanTensor w Ω T X = fun ξ ↦ ∑ k : Fin d, w k * modeApproxTensor Ω T X k ξ := by rfl

/-- Entrywise evaluation of `committeeMeanTensor`. -/
@[simp, grind =]
theorem committeeMeanTensor_apply (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (ξ : (j : Fin d) → Fin (n j)) :
    committeeMeanTensor w Ω T X ξ = ∑ k : Fin d, w k * modeApproxTensor Ω T X k ξ := by rfl

/-- When `∑_k w_k = 1`, the committee mean `𝔼[M̃]` reproduces `T` on all observed indices `ξ ∈ Ω`.
-/
theorem committeeMeanTensor_of_mem {w : Fin d → ℝ} (hw : ∑ k : Fin d, w k = 1)
    {Ω : Finset ((j : Fin d) → Fin (n j))} (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) {ξ : (j : Fin d) → Fin (n j)} (hξ : ξ ∈ Ω) :
    committeeMeanTensor w Ω T X ξ = T ξ := by
  simp only [committeeMeanTensor_apply, modeApproxTensor_of_mem T X _ hξ, ← Finset.sum_mul, hw,
    one_mul]

/-- Mode-`k` committee difference tensor `ΔM_k = M̃_k - 𝔼[M̃]` (Eq. (4)).
-/
noncomputable def modeDiffTensor (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (k : Fin d) : CoordTensor n :=
  fun ξ ↦ modeApproxTensor Ω T X k ξ - committeeMeanTensor w Ω T X ξ

/-- Definitional expansion of `modeDiffTensor`. -/
theorem modeDiffTensor_def (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (k : Fin d) :
    modeDiffTensor w Ω T X k =
      fun ξ ↦ modeApproxTensor Ω T X k ξ - committeeMeanTensor w Ω T X ξ := by rfl

/-- Entrywise evaluation of `modeDiffTensor`. -/
@[simp, grind =]
theorem modeDiffTensor_apply (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (k : Fin d) (ξ : (j : Fin d) → Fin (n j)) :
    modeDiffTensor w Ω T X k ξ =
      modeApproxTensor Ω T X k ξ - committeeMeanTensor w Ω T X ξ := by rfl

/-- Hadamard (elementwise) product `(A ∘ B)(ξ) = A(ξ) * B(ξ)` (`active_strategy.tex:45`). -/
def hadamardProd (A B : CoordTensor n) : CoordTensor n :=
  fun ξ ↦ A ξ * B ξ

/-- Definitional expansion of `hadamardProd`. -/
theorem hadamardProd_def (A B : CoordTensor n) :
    hadamardProd A B = fun ξ ↦ A ξ * B ξ := by rfl

/-- Entrywise evaluation of `hadamardProd`. -/
@[simp, grind =]
theorem hadamardProd_apply (A B : CoordTensor n) (ξ : (j : Fin d) → Fin (n j)) :
    hadamardProd A B ξ = A ξ * B ξ := by rfl

/-- Predictive variance tensor `V = ∑_{k=1}^d w_k (ΔM_k ∘ ΔM_k)`
(Eq. (4)). -/
noncomputable def predictiveVarianceTensor (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) : CoordTensor n :=
  fun ξ ↦ ∑ k : Fin d, w k * hadamardProd (modeDiffTensor w Ω T X k) (modeDiffTensor w Ω T X k) ξ

/-- Definitional expansion of `predictiveVarianceTensor`. -/
theorem predictiveVarianceTensor_def (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) :
    predictiveVarianceTensor w Ω T X =
      fun ξ ↦ ∑ k : Fin d,
        w k * hadamardProd (modeDiffTensor w Ω T X k) (modeDiffTensor w Ω T X k) ξ := by rfl

/-- Entrywise evaluation of `predictiveVarianceTensor`. -/
@[simp, grind =]
theorem predictiveVarianceTensor_apply (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (ξ : (j : Fin d) → Fin (n j)) :
    predictiveVarianceTensor w Ω T X ξ =
      ∑ k : Fin d,
        w k * hadamardProd (modeDiffTensor w Ω T X k) (modeDiffTensor w Ω T X k) ξ := by rfl

/-- Entrywise nonnegativity of the predictive variance tensor when `∀ k, 0 ≤ w k`. -/
theorem predictiveVarianceTensor_nonneg {w : Fin d → ℝ} (hw : ∀ k : Fin d, 0 ≤ w k)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (ξ : (j : Fin d) → Fin (n j)) :
    0 ≤ predictiveVarianceTensor w Ω T X ξ := by
  simp only [predictiveVarianceTensor_apply, hadamardProd_apply]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [← sq]
  exact mul_nonneg (hw k) (sq_nonneg _)

/-- On every observed index `ξ ∈ Ω`, all mode approximations agree with `T` and hence the
predictive variance vanishes: `V(ξ) = 0` whenever `∑_k w_k = 1`. -/
theorem predictiveVarianceTensor_of_mem {w : Fin d → ℝ} (hw : ∑ k : Fin d, w k = 1)
    {Ω : Finset ((j : Fin d) → Fin (n j))} (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) {ξ : (j : Fin d) → Fin (n j)} (hξ : ξ ∈ Ω) :
    predictiveVarianceTensor w Ω T X ξ = 0 := by
  simp only [predictiveVarianceTensor_apply, hadamardProd_apply, modeDiffTensor_apply,
    modeApproxTensor_of_mem T X _ hξ, committeeMeanTensor_of_mem hw T X hξ, sub_self, mul_zero,
    Finset.sum_const_zero]

/-- Under full sampling `Ω = Finset.univ` and `∑_k w_k = 1`, the predictive variance tensor is
identically zero (`active_strategy.tex:69`). -/
theorem predictiveVarianceTensor_eq_zero_of_univ {w : Fin d → ℝ} (hw : ∑ k : Fin d, w k = 1)
    (T : CoordTensor n) (X : (k : Fin d) → ModeMatrix n k) :
    predictiveVarianceTensor w Finset.univ T X = 0 := by
  ext ξ
  exact predictiveVarianceTensor_of_mem hw T X (Finset.mem_univ ξ)

/-- Under split feasibility `X_k = M_{(k)}` and `M_Ω = T_Ω` with `∑_k w_k = 1`, all committee
members agree with `M` and the predictive variance tensor vanishes identically. -/
theorem predictiveVarianceTensor_eq_zero_of_isFeasibleSplit {w : Fin d → ℝ}
    (hw : ∑ k : Fin d, w k = 1) {Ω : Finset ((j : Fin d) → Fin (n j))} {T : CoordTensor n}
    {X : (k : Fin d) → ModeMatrix n k} {M : CoordTensor n}
    (hfeas : IsFeasibleSplitTensorCompletion Ω T X M) :
    predictiveVarianceTensor w Ω T X = 0 := by
  ext ξ
  have hmean : committeeMeanTensor w Ω T X ξ = M ξ := by
    simp only [committeeMeanTensor_apply, modeApproxTensor_eq_of_isFeasibleSplit hfeas,
      ← Finset.sum_mul, hw, one_mul]
  simp only [predictiveVarianceTensor_apply, hadamardProd_apply, modeDiffTensor_apply,
    modeApproxTensor_eq_of_isFeasibleSplit hfeas, hmean, sub_self, mul_zero,
    Finset.sum_const_zero, Pi.zero_apply]

/-- Characterization of zero predictive variance at entry `ξ`: when `∀ k, 0 ≤ w k`,
`V(ξ) = 0` if and only if every positive-weight committee member agrees with `𝔼[M̃](ξ)`. -/
theorem predictiveVarianceTensor_eq_zero_iff {w : Fin d → ℝ} (hw : ∀ k : Fin d, 0 ≤ w k)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (ξ : (j : Fin d) → Fin (n j)) :
    predictiveVarianceTensor w Ω T X ξ = 0 ↔
      ∀ k : Fin d, w k ≠ 0 → modeApproxTensor Ω T X k ξ = committeeMeanTensor w Ω T X ξ := by
  simp only [predictiveVarianceTensor_apply, hadamardProd_apply, modeDiffTensor_apply]
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ w k * ((modeApproxTensor Ω T X k ξ - committeeMeanTensor w Ω T X ξ) *
        (modeApproxTensor Ω T X k ξ - committeeMeanTensor w Ω T X ξ)) := by
    intro k _
    rw [← sq]
    exact mul_nonneg (hw k) (sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  refine ⟨fun h k hwk ↦ ?_, fun h k _ ↦ ?_⟩
  · have hk := mul_eq_zero.mp (h k (Finset.mem_univ k))
    have hmul : (modeApproxTensor Ω T X k ξ - committeeMeanTensor w Ω T X ξ) *
        (modeApproxTensor Ω T X k ξ - committeeMeanTensor w Ω T X ξ) = 0 :=
      hk.resolve_left hwk
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hmul)
  · by_cases hwk : w k = 0
    · simp [hwk]
    · simp [h k hwk]

/-- Total predictive variance `μ = ‖vec(V)‖_1 = ∑_ξ V(ξ)` (`active_strategy.tex:57-58`). -/
noncomputable def totalPredictiveVariance (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) : ℝ :=
  ∑ ξ : (j : Fin d) → Fin (n j), predictiveVarianceTensor w Ω T X ξ

/-- Definitional expansion of `totalPredictiveVariance`. -/
theorem totalPredictiveVariance_def (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) :
    totalPredictiveVariance w Ω T X =
      ∑ ξ : (j : Fin d) → Fin (n j), predictiveVarianceTensor w Ω T X ξ := by rfl

/-- Total predictive variance equals the weighted sum of squared Frobenius norms of the
committee residuals: `μ = ∑_{k=1}^d w_k ‖ΔM_k‖_F²` (`active_strategy.tex:58`). -/
theorem totalPredictiveVariance_eq_sum_sq_frobeniusNorm (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) :
    totalPredictiveVariance w Ω T X =
      ∑ k : Fin d, w k * tensorFrobeniusNorm (modeDiffTensor w Ω T X k) ^ 2 := by
  simp only [totalPredictiveVariance_def, predictiveVarianceTensor_apply, hadamardProd_apply,
    tensorFrobeniusNorm_def, Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]

/-- Nonnegativity of `totalPredictiveVariance` when `∀ k, 0 ≤ w k`. -/
theorem totalPredictiveVariance_nonneg {w : Fin d → ℝ} (hw : ∀ k : Fin d, 0 ≤ w k)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) :
    0 ≤ totalPredictiveVariance w Ω T X :=
  Finset.sum_nonneg fun ξ _ ↦ predictiveVarianceTensor_nonneg hw Ω T X ξ

/-- Mode-`k` squared approximation error `μ_k = ‖M - M̃_k‖_F²` (`active_strategy.tex:58`). -/
noncomputable def modeApproxError (M : CoordTensor n) (Ω : Finset ((j : Fin d) → Fin (n j)))
    (T : CoordTensor n) (X : (k : Fin d) → ModeMatrix n k) (k : Fin d) : ℝ :=
  tensorFrobeniusNorm (M - modeApproxTensor Ω T X k) ^ 2

/-- Definitional expansion of `modeApproxError`. -/
theorem modeApproxError_def (M : CoordTensor n) (Ω : Finset ((j : Fin d) → Fin (n j)))
    (T : CoordTensor n) (X : (k : Fin d) → ModeMatrix n k) (k : Fin d) :
    modeApproxError M Ω T X k = tensorFrobeniusNorm (M - modeApproxTensor Ω T X k) ^ 2 := by
  rfl

/-- Total ensemble reconstruction error `μ_rec = ‖M - 𝔼[M̃]‖_F²` (`active_strategy.tex:58`). -/
noncomputable def totalEnsembleError (M : CoordTensor n) (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) : ℝ :=
  tensorFrobeniusNorm (M - committeeMeanTensor w Ω T X) ^ 2

/-- Definitional expansion of `totalEnsembleError`. -/
theorem totalEnsembleError_def (M : CoordTensor n) (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) :
    totalEnsembleError M w Ω T X =
      tensorFrobeniusNorm (M - committeeMeanTensor w Ω T X) ^ 2 := by rfl

/-- **Error–variance decomposition (`active_strategy.tex:56-63`, Lemma 1, Eq. 5)**:
for normalized committee weights `∑_{k=1}^d w_k = 1`, the ensemble reconstruction error
satisfies `μ_rec = ∑_{k=1}^d w_k μ_k - μ`. -/
theorem totalEnsembleError_eq_sum_sub_totalPredictiveVariance (M : CoordTensor n)
    {w : Fin d → ℝ} (hw : ∑ k : Fin d, w k = 1)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) :
    totalEnsembleError M w Ω T X =
      (∑ k : Fin d, w k * modeApproxError M Ω T X k) - totalPredictiveVariance w Ω T X := by
  simp only [totalEnsembleError_def, modeApproxError_def,
    totalPredictiveVariance_eq_sum_sq_frobeniusNorm, tensorFrobeniusNorm_def,
    Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def, Pi.sub_apply, modeDiffTensor_apply]
  have hsum_k :
      (∑ k : Fin d, w k * ∑ ξ : (j : Fin d) → Fin (n j),
        (M ξ - modeApproxTensor Ω T X k ξ) * (M ξ - modeApproxTensor Ω T X k ξ)) -
      (∑ k : Fin d, w k * ∑ ξ : (j : Fin d) → Fin (n j),
        (modeApproxTensor Ω T X k ξ - committeeMeanTensor w Ω T X ξ) *
          (modeApproxTensor Ω T X k ξ - committeeMeanTensor w Ω T X ξ)) =
      ∑ ξ : (j : Fin d) → Fin (n j), ∑ k : Fin d,
        w k * ((M ξ - modeApproxTensor Ω T X k ξ) ^ 2 -
          (modeApproxTensor Ω T X k ξ - committeeMeanTensor w Ω T X ξ) ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_sub, sq]
  rw [hsum_k]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  set m : ℝ := M ξ
  set mbar : ℝ := committeeMeanTensor w Ω T X ξ
  have hentry : ∀ k : Fin d,
      w k * ((m - modeApproxTensor Ω T X k ξ) ^ 2 -
        (modeApproxTensor Ω T X k ξ - mbar) ^ 2) =
      w k * ((m - mbar) * (m - mbar)) +
        2 * (m - mbar) * (w k * mbar - w k * modeApproxTensor Ω T X k ξ) := by
    intro k
    ring
  simp_rw [hentry, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  have hmbar : (∑ k : Fin d, w k * modeApproxTensor Ω T X k ξ) = mbar := by rfl
  rw [hmbar]
  ring

/-- **Ensemble error-reduction bound**: when `∀ k, 0 ≤ w k` and `∑_k w_k = 1`, the ensemble
reconstruction error never exceeds the weighted average of the individual mode errors:
`μ_rec ≤ ∑_{k=1}^d w_k μ_k`. -/
theorem totalEnsembleError_le_sum_modeApproxError (M : CoordTensor n)
    {w : Fin d → ℝ} (hw_nonneg : ∀ k : Fin d, 0 ≤ w k) (hw_sum : ∑ k : Fin d, w k = 1)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) :
    totalEnsembleError M w Ω T X ≤ ∑ k : Fin d, w k * modeApproxError M Ω T X k := by
  rw [totalEnsembleError_eq_sum_sub_totalPredictiveVariance M hw_sum Ω T X]
  linarith [totalPredictiveVariance_nonneg hw_nonneg Ω T X]

/-- Under full sampling `Ω = Finset.univ` with `∑_k w_k = 1`, both the total predictive variance
and the ensemble reconstruction error against `T` vanish (`active_strategy.tex:69`). -/
theorem totalEnsembleError_eq_zero_of_univ {w : Fin d → ℝ} (hw : ∑ k : Fin d, w k = 1)
    (T : CoordTensor n) (X : (k : Fin d) → ModeMatrix n k) :
    totalPredictiveVariance w Finset.univ T X = 0 ∧
      totalEnsembleError T w Finset.univ T X = 0 := by
  have hvar : totalPredictiveVariance w Finset.univ T X = 0 := by
    simp only [totalPredictiveVariance_def, predictiveVarianceTensor_eq_zero_of_univ hw T X,
      Pi.zero_apply, Finset.sum_const_zero]
  refine ⟨hvar, ?_⟩
  rw [totalEnsembleError_eq_sum_sub_totalPredictiveVariance T hw Finset.univ T X, hvar]
  simp [modeApproxError_def, tensorFrobeniusNorm_def]

end PredictiveVariance

/-! ### 3. Leverage scores and four greedy utility strategies (`active_strategy.tex:73-213`) -/

section LeverageAndStrategies

variable {d : ℕ} {n : Fin d → ℕ}

/-- Element-level leverage score `ℓ_k(i, j) = l_k(i) * r_k(j)` of entry `(i, j)` in mode-`k`
matrix `A : ModeMatrix n k` (Eq. (7)). -/
noncomputable def modeElemLeverageScore (k : Fin d) (A : ModeMatrix n k)
    (i : Fin (n k)) (j : (j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ :=
  Matrix.matrixElemLeverageScore A i j

/-- Definitional expansion of `modeElemLeverageScore`. -/
theorem modeElemLeverageScore_def (k : Fin d) (A : ModeMatrix n k)
    (i : Fin (n k)) (j : (j : {j : Fin d // j ≠ k}) → Fin (n j)) :
    modeElemLeverageScore k A i j = Matrix.matrixElemLeverageScore A i j := by rfl

/-- Mode-averaged tensor leverage score `L = ∑_{k=1}^d w_k Fold_k(ℓ_k)`
(Eq. (8)). -/
noncomputable def tensorLeverageUtility (w : Fin d → ℝ)
    (X : (k : Fin d) → ModeMatrix n k) : CoordTensor n :=
  Matrix.tensorLeverageScore w X

/-- Definitional expansion of `tensorLeverageUtility`. -/
theorem tensorLeverageUtility_def (w : Fin d → ℝ)
    (X : (k : Fin d) → ModeMatrix n k) :
    tensorLeverageUtility w X = Matrix.tensorLeverageScore w X := by rfl

/-- Global maximum entry of a coordinate tensor `U : CoordTensor n` (totalized to `0` when some
mode dimension `n j` is `0`). -/
noncomputable def gridMaxValue (U : CoordTensor n) : ℝ :=
  if h : ∀ j : Fin d, 0 < n j then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨fun j ↦ ⟨0, h j⟩⟩) U
  else 0

/-- Definitional expansion of `gridMaxValue`. -/
theorem gridMaxValue_def (U : CoordTensor n) :
    gridMaxValue U =
      if h : ∀ j : Fin d, 0 < n j then
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨fun j ↦ ⟨0, h j⟩⟩) U
      else 0 := by rfl

/-- Every entry `U ξ` is bounded above by `gridMaxValue U`. -/
theorem le_gridMaxValue (U : CoordTensor n) (ξ : (j : Fin d) → Fin (n j)) :
    U ξ ≤ gridMaxValue U := by
  have hpos : ∀ j : Fin d, 0 < n j := fun j ↦ (ξ j).pos
  rw [gridMaxValue_def]
  split_ifs
  exact Finset.le_sup' U (Finset.mem_univ ξ)

/-- If `U` is entrywise nonnegative, then `0 ≤ gridMaxValue U`. -/
theorem gridMaxValue_nonneg {U : CoordTensor n} (hU : ∀ ξ, 0 ≤ U ξ) :
    0 ≤ gridMaxValue U := by
  by_cases h : ∀ j : Fin d, 0 < n j
  · exact (hU fun j ↦ ⟨0, h j⟩).trans (le_gridMaxValue U _)
  · rw [gridMaxValue_def]
    split_ifs
    exact le_rfl

/-- On any nonempty grid (`∀ j, 0 < n j`), `gridMaxValue U` is attained at some multi-index `ξ`.
-/
theorem exists_eq_gridMaxValue (U : CoordTensor n) (h : ∀ j : Fin d, 0 < n j) :
    ∃ ξ : (j : Fin d) → Fin (n j), U ξ = gridMaxValue U := by
  rw [gridMaxValue_def]
  split_ifs
  obtain ⟨ξ, _, hξ⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨fun j ↦ ⟨0, h j⟩⟩) U
  exact ⟨ξ, hξ.symm⟩

/-- Max-normalization `U / max_ξ U(ξ)` (guarded to `0` when `gridMaxValue U ≤ 0`), scaling
nonnegative utility tensors into `[0, 1]` for Methods 3 & 4 (`active_strategy.tex:207`). -/
noncomputable def normalizeUtility (U : CoordTensor n) : CoordTensor n :=
  if 0 < gridMaxValue U then fun ξ ↦ U ξ / gridMaxValue U else 0

/-- Definitional expansion of `normalizeUtility`. -/
theorem normalizeUtility_def (U : CoordTensor n) :
    normalizeUtility U =
      if 0 < gridMaxValue U then fun ξ ↦ U ξ / gridMaxValue U else 0 := by rfl

/-- Max-normalization preserves entrywise nonnegativity. -/
theorem normalizeUtility_nonneg {U : CoordTensor n} (hU : ∀ ξ, 0 ≤ U ξ)
    (ξ : (j : Fin d) → Fin (n j)) :
    0 ≤ normalizeUtility U ξ := by
  rw [normalizeUtility_def]
  split_ifs with hmax
  · exact div_nonneg (hU ξ) hmax.le
  · rfl

/-- Every entry of `normalizeUtility U` is bounded above by `1`. -/
theorem normalizeUtility_le_one (U : CoordTensor n) (ξ : (j : Fin d) → Fin (n j)) :
    normalizeUtility U ξ ≤ 1 := by
  rw [normalizeUtility_def]
  split_ifs with hmax
  · exact (div_le_one hmax).mpr (le_gridMaxValue U ξ)
  · exact zero_le_one

/-- Whenever `U` has at least one strictly positive entry, `normalizeUtility U` attains `1`. -/
theorem exists_normalizeUtility_eq_one {U : CoordTensor n}
    (hpos : ∃ ξ : (j : Fin d) → Fin (n j), 0 < U ξ) :
    ∃ ξ : (j : Fin d) → Fin (n j), normalizeUtility U ξ = 1 := by
  rcases hpos with ⟨ξ₀, hξ₀⟩
  have hmax_pos : 0 < gridMaxValue U := lt_of_lt_of_le hξ₀ (le_gridMaxValue U ξ₀)
  obtain ⟨ξ, hξ⟩ := exists_eq_gridMaxValue U fun j ↦ (ξ₀ j).pos
  refine ⟨ξ, ?_⟩
  simp [normalizeUtility_def, hmax_pos, hξ, div_self hmax_pos.ne']

/-- **Method 1 (`Var`)** (`active_strategy.tex:199-200`): predictive variance utility `u = V`. -/
noncomputable def utilityVar (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) : CoordTensor n :=
  predictiveVarianceTensor w Ω T X

/-- **Method 2 (`Lev`)** (`active_strategy.tex:203-204`): mode-averaged leverage score utility
`u = L`. -/
noncomputable def utilityLev (w : Fin d → ℝ)
    (X : (k : Fin d) → ModeMatrix n k) : CoordTensor n :=
  tensorLeverageUtility w X

/-- **Method 3 (`Var + Lev`)** (`active_strategy.tex:207`): sum of normalized predictive variance
and normalized leverage scores. -/
noncomputable def utilityVarAddLev (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) : CoordTensor n :=
  normalizeUtility (utilityVar w Ω T X) + normalizeUtility (utilityLev w X)

/-- **Method 4 (`Var × Lev`)** (`active_strategy.tex:207`): Hadamard product of normalized
predictive variance and normalized leverage scores. -/
noncomputable def utilityVarMulLev (w : Fin d → ℝ)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) : CoordTensor n :=
  hadamardProd (normalizeUtility (utilityVar w Ω T X)) (normalizeUtility (utilityLev w X))

/-- Definitional expansions and bounds for Methods 1–4. -/
theorem utilityVar_def (w : Fin d → ℝ) (Ω : Finset ((j : Fin d) → Fin (n j)))
    (T : CoordTensor n) (X : (k : Fin d) → ModeMatrix n k) :
    utilityVar w Ω T X = predictiveVarianceTensor w Ω T X := by rfl

theorem utilityLev_def (w : Fin d → ℝ) (X : (k : Fin d) → ModeMatrix n k) :
    utilityLev w X = tensorLeverageUtility w X := by rfl

theorem utilityVarAddLev_def (w : Fin d → ℝ) (Ω : Finset ((j : Fin d) → Fin (n j)))
    (T : CoordTensor n) (X : (k : Fin d) → ModeMatrix n k) :
    utilityVarAddLev w Ω T X =
      normalizeUtility (utilityVar w Ω T X) + normalizeUtility (utilityLev w X) := by rfl

theorem utilityVarMulLev_def (w : Fin d → ℝ) (Ω : Finset ((j : Fin d) → Fin (n j)))
    (T : CoordTensor n) (X : (k : Fin d) → ModeMatrix n k) :
    utilityVarMulLev w Ω T X =
      hadamardProd (normalizeUtility (utilityVar w Ω T X)) (normalizeUtility (utilityLev w X)) := by
  rfl

/-- All four active sampling utilities are entrywise nonnegative when `∀ k, 0 ≤ w k`. -/
theorem utilityStrategies_nonneg {w : Fin d → ℝ} (hw : ∀ k : Fin d, 0 ≤ w k)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (ξ : (j : Fin d) → Fin (n j)) :
    0 ≤ utilityVar w Ω T X ξ ∧
    0 ≤ utilityLev w X ξ ∧
    0 ≤ utilityVarAddLev w Ω T X ξ ∧
    0 ≤ utilityVarMulLev w Ω T X ξ := by
  have h1 : ∀ η, 0 ≤ utilityVar w Ω T X η := predictiveVarianceTensor_nonneg hw Ω T X
  have h2 : ∀ η, 0 ≤ utilityLev w X η := Matrix.tensorLeverageScore_nonneg hw X
  refine ⟨h1 ξ, h2 ξ, ?_, ?_⟩
  · exact add_nonneg (normalizeUtility_nonneg h1 ξ) (normalizeUtility_nonneg h2 ξ)
  · exact mul_nonneg (normalizeUtility_nonneg h1 ξ) (normalizeUtility_nonneg h2 ξ)

/-- Normalized hybrid utilities satisfy `utilityVarAddLev ≤ 2` and `utilityVarMulLev ≤ 1`. -/
theorem utilityVarAddLev_le_two_and_mul_le_one {w : Fin d → ℝ} (hw : ∀ k : Fin d, 0 ≤ w k)
    (Ω : Finset ((j : Fin d) → Fin (n j))) (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) (ξ : (j : Fin d) → Fin (n j)) :
    utilityVarAddLev w Ω T X ξ ≤ 2 ∧ utilityVarMulLev w Ω T X ξ ≤ 1 := by
  have h1 : ∀ η, 0 ≤ utilityVar w Ω T X η := predictiveVarianceTensor_nonneg hw Ω T X
  have h2 : ∀ η, 0 ≤ utilityLev w X η := Matrix.tensorLeverageScore_nonneg hw X
  refine ⟨?_, ?_⟩
  · calc utilityVarAddLev w Ω T X ξ
        = normalizeUtility (utilityVar w Ω T X) ξ + normalizeUtility (utilityLev w X) ξ := by
          rw [utilityVarAddLev_def]; rfl
      _ ≤ 1 + 1 := add_le_add (normalizeUtility_le_one _ ξ) (normalizeUtility_le_one _ ξ)
      _ = 2 := by norm_num
  · calc utilityVarMulLev w Ω T X ξ
        = normalizeUtility (utilityVar w Ω T X) ξ * normalizeUtility (utilityLev w X) ξ := by
          rw [utilityVarMulLev_def]; rfl
      _ ≤ 1 * 1 := mul_le_mul (normalizeUtility_le_one _ ξ) (normalizeUtility_le_one _ ξ)
          (normalizeUtility_nonneg h2 ξ) zero_le_one
      _ = 1 := mul_one 1

/-- Both `Var` and `Var × Lev` vanish on observed entries `ξ ∈ Ω` whenever `∑_k w_k = 1`. -/
theorem utilityVar_and_mul_of_mem {w : Fin d → ℝ} (hw : ∑ k : Fin d, w k = 1)
    {Ω : Finset ((j : Fin d) → Fin (n j))} (T : CoordTensor n)
    (X : (k : Fin d) → ModeMatrix n k) {ξ : (j : Fin d) → Fin (n j)} (hξ : ξ ∈ Ω) :
    utilityVar w Ω T X ξ = 0 ∧ utilityVarMulLev w Ω T X ξ = 0 := by
  have hv : utilityVar w Ω T X ξ = 0 := predictiveVarianceTensor_of_mem hw T X hξ
  refine ⟨hv, ?_⟩
  simp only [utilityVarMulLev_def, hadamardProd_apply, normalizeUtility_def]
  split_ifs with hmax1 hmax2 <;> simp [hv]

end LeverageAndStrategies

/-! ### 4. Sampling under pattern constraints (`\label{sec:pattern_sample}`, Eq. 9) -/

section PatternSampling

variable {d : ℕ} {n : Fin d → ℕ}

/-- Pattern-wise utility `u(Π) = ∑_{ξ ∈ Π} u(ξ)` summing an elementwise utility measure `u` over
all indices in a scan pattern `pat` (Eq. (9)). -/
def patternUtility (u : CoordTensor n) (pat : Finset ((j : Fin d) → Fin (n j))) : ℝ :=
  ∑ ξ ∈ pat, u ξ

/-- Definitional expansion of `patternUtility`. -/
theorem patternUtility_def (u : CoordTensor n) (pat : Finset ((j : Fin d) → Fin (n j))) :
    patternUtility u pat = ∑ ξ ∈ pat, u ξ := by rfl

/-- Nonnegativity of `patternUtility` when `u` is entrywise nonnegative. -/
theorem patternUtility_nonneg {u : CoordTensor n} (hu : ∀ ξ, 0 ≤ u ξ)
    (pat : Finset ((j : Fin d) → Fin (n j))) :
    0 ≤ patternUtility u pat :=
  Finset.sum_nonneg fun ξ _ ↦ hu ξ

/-- **Degeneration to element-wise measurement (`active_strategy.tex:229`)**: for a singleton
pattern `pat = {ξ}`, `patternUtility u {ξ} = u ξ`. -/
@[simp, grind =]
theorem patternUtility_singleton (u : CoordTensor n) (ξ : (j : Fin d) → Fin (n j)) :
    patternUtility u {ξ} = u ξ := by
  simp [patternUtility_def]

/-- Additivity of `patternUtility` across disjoint scan patterns. -/
theorem patternUtility_union_of_disjoint (u : CoordTensor n)
    {pat₁ pat₂ : Finset ((j : Fin d) → Fin (n j))} (hdisj : Disjoint pat₁ pat₂) :
    patternUtility u (pat₁ ∪ pat₂) = patternUtility u pat₁ + patternUtility u pat₂ := by
  simp only [patternUtility_def]
  exact Finset.sum_union hdisj

/-- Cartesian $k$-space fiber utility (`numerical_result.tex:41`): pattern utility along the
mode-`k` fiber `Matrix.modeFiber k c` obtained by fixing all coordinates except mode `k` to `c`. -/
def fiberPatternUtility (u : CoordTensor n) (k : Fin d)
    (c : (j : {j : Fin d // j ≠ k}) → Fin (n j)) : ℝ :=
  patternUtility u (Matrix.modeFiber k c)

/-- Definitional expansion of `fiberPatternUtility`. -/
theorem fiberPatternUtility_def (u : CoordTensor n) (k : Fin d)
    (c : (j : {j : Fin d // j ≠ k}) → Fin (n j)) :
    fiberPatternUtility u k c = patternUtility u (Matrix.modeFiber k c) := by rfl

/-- The utility of mode-`k` fiber `c` equals the `c`-th column sum of `modeUnfold k u`. -/
theorem fiberPatternUtility_eq_colSum (u : CoordTensor n) (k : Fin d)
    (c : (j : {j : Fin d // j ≠ k}) → Fin (n j)) :
    fiberPatternUtility u k c = ∑ i : Fin (n k), modeUnfold k u i c := by
  rw [fiberPatternUtility_def, patternUtility_def]
  simp_rw [modeUnfold_def]
  exact Matrix.sum_modeFiber_eq_colSum k c u

/-- Summing `fiberPatternUtility` over all mode-`k` fibers recovers the total grid utility
`∑_ξ u(ξ)`. -/
theorem sum_fiberPatternUtility_eq_sum (u : CoordTensor n) (k : Fin d) :
    (∑ c : (j : {j : Fin d // j ≠ k}) → Fin (n j), fiberPatternUtility u k c) =
      ∑ ξ : (j : Fin d) → Fin (n j), u ξ := by
  simp only [fiberPatternUtility_def, patternUtility_def]
  rw [← Finset.sum_biUnion (fun c₁ _ c₂ _ hne ↦
    Matrix.pairwiseDisjoint_modeFiber k (Set.mem_univ c₁) (Set.mem_univ c₂) hne),
    Matrix.biUnion_modeFiber]

/-- Existence of a pattern-utility-maximizing candidate pattern `i* ∈ cand` for the greedy pattern
rule `Ω ← Ω ∪ argmax_{Π_i} u(Π_i)` (`active_strategy.tex:228`). -/
theorem exists_max_patternUtility {ι : Type*} (u : CoordTensor n)
    (pat : ι → Finset ((j : Fin d) → Fin (n j))) {cand : Finset ι} (hcand : cand.Nonempty) :
    ∃ i_star ∈ cand, ∀ i ∈ cand, patternUtility u (pat i) ≤ patternUtility u (pat i_star) :=
  Finset.exists_max_image cand (fun i ↦ patternUtility u (pat i)) hcand

/-- Batch utility `∑_{i ∈ B} u(Π_i)` of a batch `B` of scan patterns (`active_strategy.tex:231`).
-/
def batchPatternUtility {ι : Type*} (u : CoordTensor n)
    (pat : ι → Finset ((j : Fin d) → Fin (n j))) (B : Finset ι) : ℝ :=
  ∑ i ∈ B, patternUtility u (pat i)

/-- Definitional expansion of `batchPatternUtility`. -/
theorem batchPatternUtility_def {ι : Type*} (u : CoordTensor n)
    (pat : ι → Finset ((j : Fin d) → Fin (n j))) (B : Finset ι) :
    batchPatternUtility u pat B = ∑ i ∈ B, patternUtility u (pat i) := by rfl

/-- **Existence of an optimal top-`P` pattern batch (`active_strategy.tex:231`)**: whenever
`P ≤ cand.card`, there exists a `P`-element subset `B* ⊆ cand` maximizing `batchPatternUtility`
over all `P`-pattern batches in `cand`. -/
theorem exists_max_batchPatternUtility {ι : Type*} (u : CoordTensor n)
    (pat : ι → Finset ((j : Fin d) → Fin (n j))) {cand : Finset ι} {P : ℕ}
    (hP : P ≤ cand.card) :
    ∃ B_star ∈ cand.powersetCard P, ∀ B ∈ cand.powersetCard P,
      batchPatternUtility u pat B ≤ batchPatternUtility u pat B_star :=
  Finset.exists_max_image (cand.powersetCard P) (batchPatternUtility u pat)
    (Finset.powersetCard_nonempty.mpr hP)

end PatternSampling

end Papers.arxiv_2012_12496
