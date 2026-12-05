module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad M. Baharloo, Jalal Arabneydi, Amir
   G. Aghdam, "MinMax Mean-Field Team Approach for a Leader-Follower Network: A Saddle-Point
   Strategy", arXiv:2012.02838, https://arxiv.org/abs/2012.02838. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02838.RiccatiAlgebra
public import Papers.arxiv_2012_02838.OrthogonalDecomposition

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.Integration

/-!
# Intermittent Mean-Field Sharing: Statistical Assumptions and Estimation Error

Formalization of Assumptions 2 & 3, the empirical mean-field
variance identity, and the $O(1/n)$ IMFS estimation error bound in Baharloo, Arabneydi, and
Aghdam (`arXiv:2012.02838`):

- **Statistical and population-invariance assumptions (`AssumpFollowerIID`,
  `AssumpPopulationInvariant`)**: follower initial states $(x^i_0)_{i=1}^n$ are pairwise
  uncorrelated $L^2$ vectors with common mean $m_1$ and covariance $\Sigma_{x,1}$; follower noises
  $(w^i_t)_{i=1}^n$ are pairwise uncorrelated zero-mean $L^2$ vectors with covariance $\Sigma_w(t)$,
  independent of initial states and past noises; and all system/cost matrices and follower
  moment parameters are independent of the population size $n$.
- **Empirical mean variance (`integral_dotProduct_meanField_sub_eq_trace_div`)**:
  $\mathbb{E}[\|\bar{Y} - m\|_2^2] = n^{-1}\mathrm{tr}(\Sigma)$ for $n$ pairwise uncorrelated
  $L^2$ random vectors with common mean $m$ and covariance $\Sigma$.
- **IMFS estimation error recurrence and $O(1/n)$ bound (`imfs_estimation_error_recurrence`,
  `imfs_estimation_error_secondMoment_bound`)**: along any closed-loop trajectory driven by
  `sys.imfsApproxStrategy γ n`, the estimation error $e_t = \hat{m}_t - \bar{x}_t$ resets to $0$
  when $z_t = \bar{x}_t$ and propagates linearly via $(A_t + S_t + B_t \breve{L}_t) e_t -
  \bar{w}_t$ when $z_t = \mathtt{blank}$, yielding $\mathbb{E}[\|e_t\|_2^2] \le
  C_{\mathrm{err}}(t)/n$ with $n$-independent $C_{\mathrm{err}}(t) \ge 0$.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PrimitiveHistory`, `primitiveHistoryVal`, `primitiveHistoryAt`, `AssumpFollowerIID`,
  `AssumpPopulationInvariant`.
- `integral_dotProduct_meanField_sub_eq_trace_div`.
- `imfsClosedLoopTrajectory`, `imfs_estimation_error_recurrence`, `imfsErrorBoundSeq`,
  `imfsErrorBoundSeq_nonneg`, `imfs_estimation_error_secondMoment_bound`.

## Source correspondence

Compiled source `final_conf.tex` (`arXiv:2012.02838`):
- Section II: IMFS information structure (lines 140–147).
- Section III: Assumption 2 (lines 271–273), Assumption 3 (lines 275–277), estimator recursion
  (lines 280–284), and the $O(1/n)$ estimation error bound (lines 285–297).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2012_02838

open Matrix ProbabilityTheory MeasureTheory

/-! ### Section 1: Matrix norm, covariance sum, and $L^2$ helpers -/

section MatrixNormAndLpHelpers

private lemma meanField_const {n d : ℕ} [NeZero n] (c : Fin d → ℝ) :
    meanField (fun _ : Fin n ↦ c) = c := by
  ext k
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [meanField_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]

private lemma imfsApproxStrategy_follower_eq {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (mhat : Fin T → Fin ℓx → ℝ)
    (t : Fin T) (i : Fin n) (xi : Fin ℓx → ℝ) (zt : IMFSObservation ℓx) (x0 : Fin ℓx → ℝ) :
    (sys.imfsApproxStrategy γ n mhat).follower t i xi zt x0 =
      sys.devGain γ t *ᵥ xi + sys.augGain21 γ t *ᵥ x0 +
        (sys.augGain22 γ t - sys.devGain γ t) *ᵥ mhat t := rfl

/-- Sum of absolute values of all entries of a real matrix. -/
def entryAbsSum {m k : Type*} [Fintype m] [Fintype k] (M : Matrix m k ℝ) : ℝ :=
  ∑ i : m, ∑ j : k, |M i j|

lemma entryAbsSum_nonneg {m k : Type*} [Fintype m] [Fintype k] (M : Matrix m k ℝ) :
    0 ≤ entryAbsSum M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma dotProduct_mulVec_le_entryAbsSum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : v ⬝ᵥ (M *ᵥ v) ≤ entryAbsSum M * (v ⬝ᵥ v) := by
  have hv_nonneg : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k)
  have hprod : ∀ i j : Fin d, |v i * v j| ≤ v ⬝ᵥ v := fun i j ↦ by
    have hsq : |v i| * |v j| ≤ (|v i| ^ 2 + |v j| ^ 2) / 2 := by
      nlinarith [sq_nonneg (|v i| - |v j|)]
    have hi : |v i| ^ 2 ≤ v ⬝ᵥ v := by
      rw [sq_abs, sq]
      exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (v k)) (Finset.mem_univ i)
    have hj : |v j| ^ 2 ≤ v ⬝ᵥ v := by
      rw [sq_abs, sq]
      exact Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (v k)) (Finset.mem_univ j)
    rw [abs_mul]; linarith
  have hpt : v ⬝ᵥ (M *ᵥ v) = ∑ i : Fin d, ∑ j : Fin d, M i j * (v i * v j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt, entryAbsSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ by
    calc M i j * (v i * v j) ≤ |M i j * (v i * v j)| := le_abs_self _
      _ = |M i j| * |v i * v j| := abs_mul _ _
      _ ≤ |M i j| * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_left (hprod i j) (abs_nonneg _)

lemma dotProduct_self_mulVec_le {d₁ d₂ : ℕ} (F : Matrix (Fin d₁) (Fin d₂) ℝ)
    (v : Fin d₂ → ℝ) : (F *ᵥ v) ⬝ᵥ (F *ᵥ v) ≤ entryAbsSum (Fᵀ * F) * (v ⬝ᵥ v) := by
  have heq : (F *ᵥ v) ⬝ᵥ (F *ᵥ v) = v ⬝ᵥ ((Fᵀ * F) *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v Fᵀ (F *ᵥ v), Matrix.vecMul_transpose]
  rw [heq]; exact dotProduct_mulVec_le_entryAbsSum (Fᵀ * F) v

private lemma memLp_finset_sum_coord {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | @insert a s ha ih =>
    have hpt : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hpt]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma memLp_meanField {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} {Y : Fin n → Ω → Fin d → ℝ}
    (hY : ∀ i k, MemLp (fun ω ↦ Y i ω k) 2 μ) (k : Fin d) :
    MemLp (fun ω ↦ meanField (fun i ↦ Y i ω) k) 2 μ :=
  (memLp_finset_sum_coord Finset.univ fun i _ ↦ hY i k).const_mul (n : ℝ)⁻¹

lemma memLp_deviation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} {Y : Fin n → Ω → Fin d → ℝ}
    (hY : ∀ i k, MemLp (fun ω ↦ Y i ω k) 2 μ) (i : Fin n) (k : Fin d) :
    MemLp (fun ω ↦ deviation (fun j ↦ Y j ω) i k) 2 μ :=
  (hY i k).sub (memLp_meanField hY k)

private lemma memLp_mulVec_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ) {X : Ω → Fin d₂ → ℝ}
    (hX : ∀ j, MemLp (fun ω ↦ X ω j) 2 μ) (r : Fin d₁) :
    MemLp (fun ω ↦ (M *ᵥ X ω) r) 2 μ :=
  memLp_finset_sum_coord Finset.univ fun j _ ↦ (hX j).const_mul (M r j)

lemma memLp_sumElim {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d₁ d₂ : ℕ} {X : Ω → Fin d₁ → ℝ} {Y : Ω → Fin d₂ → ℝ}
    (hX : ∀ k, MemLp (fun ω ↦ X ω k) 2 μ) (hY : ∀ k, MemLp (fun ω ↦ Y ω k) 2 μ)
    (idx : Fin d₁ ⊕ Fin d₂) : MemLp (fun ω ↦ Sum.elim (X ω) (Y ω) idx) 2 μ := by
  cases idx with | inl k => exact hX k | inr k => exact hY k

lemma integrable_dotProduct_mulVec {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (M : Matrix ι ι ℝ) {X Y : Ω → ι → ℝ}
    (hX : ∀ r, MemLp (fun ω ↦ X ω r) 2 μ) (hY : ∀ c, MemLp (fun ω ↦ Y ω c) 2 μ) :
    Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ Y ω)) μ := by
  have hpt : (fun ω ↦ X ω ⬝ᵥ (M *ᵥ Y ω)) =
      fun ω ↦ ∑ r : ι, ∑ c : ι, M r c * (X ω r * Y ω c) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun c _ ↦ ((hX r).integrable_mul (hY c)).const_mul (M r c)

lemma integrable_dotProduct_self {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {X : Ω → ι → ℝ} (hX : ∀ r, MemLp (fun ω ↦ X ω r) 2 μ) :
    Integrable (fun ω ↦ X ω ⬝ᵥ X ω) μ := by
  classical
  simpa only [Matrix.one_mulVec] using integrable_dotProduct_mulVec (1 : Matrix ι ι ℝ) hX hX

private lemma vecCov_smul_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ) (X : Ω → ι → ℝ) : vecCov μ (fun ω ↦ c • X ω) = (c * c) • vecCov μ X := by
  ext i j
  simp only [vecCov_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring

private lemma isVecUncorrelated_finset_sum_right {Ω ι α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ι → ℝ} {Y : α → Ω → ι → ℝ}
    (hX : ∀ k, MemLp (fun ω ↦ X ω k) 2 μ) (s : Finset α)
    (hY : ∀ i ∈ s, ∀ k, MemLp (fun ω ↦ Y i ω k) 2 μ)
    (hUncorr : ∀ i ∈ s, IsVecUncorrelated μ X (Y i)) :
    IsVecUncorrelated μ X (fun ω ↦ ∑ i ∈ s, Y i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro r c; simp only [Finset.sum_empty, Pi.zero_apply]; exact covariance_const_right 0
  | @insert a s ha ih =>
    have hpt : (fun ω ↦ ∑ i ∈ insert a s, Y i ω) = fun ω ↦ Y a ω + ∑ i ∈ s, Y i ω := by
      ext ω k; simp [Finset.sum_insert ha]
    rw [hpt]
    exact isVecUncorrelated_add_right hX (hY a (Finset.mem_insert_self a s))
      (fun k ↦ by
        simp only [Finset.sum_apply]
        exact memLp_finset_sum_coord s fun i hi ↦ hY i (Finset.mem_insert_of_mem hi) k)
      (hUncorr a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hUncorr i (Finset.mem_insert_of_mem hi)))

private lemma vecCov_finset_sum_of_pairwise_uncorr {Ω ι α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset α) {Y : α → Ω → ι → ℝ}
    (hY : ∀ i ∈ s, ∀ k, MemLp (fun ω ↦ Y i ω k) 2 μ)
    (hUncorr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsVecUncorrelated μ (Y i) (Y j)) :
    vecCov μ (fun ω ↦ ∑ i ∈ s, Y i ω) = ∑ i ∈ s, vecCov μ (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext r c; simp only [vecCov_apply, Finset.sum_empty, Pi.zero_apply]
    exact covariance_const_right 0
  | @insert a s ha ih =>
    have hpt : (fun ω ↦ ∑ i ∈ insert a s, Y i ω) = fun ω ↦ Y a ω + ∑ i ∈ s, Y i ω := by
      ext ω k; simp [Finset.sum_insert ha]
    rw [hpt, Finset.sum_insert ha]
    have hSumLp : ∀ k, MemLp (fun ω ↦ (∑ i ∈ s, Y i ω) k) 2 μ := fun k ↦ by
      simp only [Finset.sum_apply]
      exact memLp_finset_sum_coord s fun i hi ↦ hY i (Finset.mem_insert_of_mem hi) k
    have hUncorr_as : IsVecUncorrelated μ (Y a) (fun ω ↦ ∑ i ∈ s, Y i ω) :=
      isVecUncorrelated_finset_sum_right (hY a (Finset.mem_insert_self a s)) s
        (fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hUncorr a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h_eq ↦ ha (h_eq ▸ hi)))
    rw [vecCov_add_of_isVecUncorrelated (hY a (Finset.mem_insert_self a s)) hSumLp hUncorr_as,
      ih (fun i hi ↦ hY i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦ hUncorr i (Finset.mem_insert_of_mem hi)
          j (Finset.mem_insert_of_mem hj) hij)]

end MatrixNormAndLpHelpers

/-! ### Section 2: Assumptions 2 & 3 and empirical mean-field variance -/

section AssumptionsAndEmpiricalVariance

/-- Primitive shock history up to stage $k \in \{0, \dots, T\}$, consisting of initial states
$(x^0_0, x^{1:n}_0)$ and past process noises $(w^0_s, w^{1:n}_s)_{s < k}$. -/
abbrev PrimitiveHistory (ℓx n k : ℕ) :=
  (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ×
    (Fin k → (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ))

/-- Deterministic primitive shock history at stage $t \in \{0, \dots, T\}$. -/
@[expose] def primitiveHistoryVal {ℓx n T : ℕ}
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ)
    (t : Fin (T + 1)) : PrimitiveHistory ℓx n t.1 :=
  (x₀Init, xInit,
    fun s : Fin t.1 ↦
      (w₀ ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_of_lt_succ t.2)⟩,
       w ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_of_lt_succ t.2)⟩))

/-- Evaluation of `PrimitiveHistory` at stage $t$ and sample point $\omega$. -/
@[expose] def primitiveHistoryAt {Ω : Type*} {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (t : Fin (T + 1)) (ω : Ω) :
    PrimitiveHistory ℓx n t.1 :=
  primitiveHistoryVal (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω) t

/-- Assumption 2 (`final_conf.tex:271-273`): the follower initial states
$(x^i_0)_{i=1}^n$ are pairwise uncorrelated coordinatewise $L^2$ random vectors with common mean
$m_1$ and covariance $\Sigma_{x,1}$; the follower local noises $(w^i_t)_{i=1}^n$ are pairwise
uncorrelated zero-mean coordinatewise $L^2$ random vectors with common covariance $\Sigma_w(t)$;
and the stage-$t$ noises $(w^0_t, w_t)$ are independent of initial states and past noises. -/
structure AssumpFollowerIID {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (m₁ : Fin ℓx → ℝ) («Σx₁» : Matrix (Fin ℓx) (Fin ℓx) ℝ)
    («Σw» : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ) : Prop where
  x₀Init_memLp : ∀ k, MemLp (fun ω ↦ x₀Init ω k) 2 μ
  xInit_memLp : ∀ i k, MemLp (fun ω ↦ xInit ω i k) 2 μ
  w₀_memLp : ∀ t k, MemLp (fun ω ↦ w₀ t ω k) 2 μ
  w_memLp : ∀ t i k, MemLp (fun ω ↦ w t ω i k) 2 μ
  xInit_mean : ∀ i, vecMean μ (fun ω ↦ xInit ω i) = m₁
  xInit_cov : ∀ i, vecCov μ (fun ω ↦ xInit ω i) = «Σx₁»
  xInit_pairwise_uncorr : ∀ i j : Fin n, i ≠ j →
    IsVecUncorrelated μ (fun ω ↦ xInit ω i) (fun ω ↦ xInit ω j)
  w₀_mean : ∀ t, vecMean μ (w₀ t) = 0
  w_mean : ∀ t i, vecMean μ (fun ω ↦ w t ω i) = 0
  w_cov : ∀ t i, vecCov μ (fun ω ↦ w t ω i) = «Σw» t
  w_pairwise_uncorr : ∀ (t : Fin T) (i j : Fin n), i ≠ j →
    IsVecUncorrelated μ (fun ω ↦ w t ω i) (fun ω ↦ w t ω j)
  noise_indep_past : ∀ t : Fin T,
    IndepFun (fun ω ↦ (w₀ t ω, w t ω))
      (primitiveHistoryAt x₀Init xInit w₀ w t.castSucc) μ

/-- Assumption 3 (`final_conf.tex:275-277`): all system dynamics and cost
matrices `sys`, follower initial mean `m₁`, follower initial covariance `Σx₁`, and follower stage
noise covariances `Σw` are independent of the number of followers $n$. -/
def AssumpPopulationInvariant {ℓx ℓu T : ℕ}
    (sysFamily : ℕ → LeaderFollowerParams ℓx ℓu T)
    (m₁Family : ℕ → Fin ℓx → ℝ)
    («Σx₁Family» : ℕ → Matrix (Fin ℓx) (Fin ℓx) ℝ)
    («ΣwFamily» : ℕ → Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ) : Prop :=
  ∃ (sys : LeaderFollowerParams ℓx ℓu T) (m₁ : Fin ℓx → ℝ)
    («Σx₁» : Matrix (Fin ℓx) (Fin ℓx) ℝ) («Σw» : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ),
    ∀ n : ℕ, sysFamily n = sys ∧ m₁Family n = m₁ ∧
      «Σx₁Family» n = «Σx₁» ∧ «ΣwFamily» n = «Σw»

/-- Unfolding characterization of `AssumpPopulationInvariant`. -/
theorem assumpPopulationInvariant_iff {ℓx ℓu T : ℕ}
    {sysFamily : ℕ → LeaderFollowerParams ℓx ℓu T}
    {m₁Family : ℕ → Fin ℓx → ℝ}
    {«Σx₁Family» : ℕ → Matrix (Fin ℓx) (Fin ℓx) ℝ}
    {«ΣwFamily» : ℕ → Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ} :
    AssumpPopulationInvariant sysFamily m₁Family «Σx₁Family» «ΣwFamily» ↔
      ∃ (sys : LeaderFollowerParams ℓx ℓu T) (m₁ : Fin ℓx → ℝ)
        («Σx₁» : Matrix (Fin ℓx) (Fin ℓx) ℝ) («Σw» : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ),
        ∀ n : ℕ, sysFamily n = sys ∧ m₁Family n = m₁ ∧
          «Σx₁Family» n = «Σx₁» ∧ «ΣwFamily» n = «Σw» := Iff.rfl

/-- Empirical mean-field second-moment identity: for $n \ge 1$ pairwise uncorrelated coordinatewise
$L^2$ random vectors $Y_0, \dots, Y_{n-1}$ with common mean $m$ and common covariance $\Sigma$,
$\mathbb{E}[\|\bar{Y} - m\|_2^2] = n^{-1}\mathrm{tr}(\Sigma)$. -/
theorem integral_dotProduct_meanField_sub_eq_trace_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n d : ℕ} [NeZero n]
    {Y : Fin n → Ω → Fin d → ℝ} {m : Fin d → ℝ} {«Σ» : Matrix (Fin d) (Fin d) ℝ}
    (hLp : ∀ i : Fin n, ∀ k : Fin d, MemLp (fun ω ↦ Y i ω k) 2 μ)
    (hMean : ∀ i : Fin n, vecMean μ (Y i) = m)
    (hCov : ∀ i : Fin n, vecCov μ (Y i) = «Σ»)
    (hUncorr : ∀ i j : Fin n, i ≠ j → IsVecUncorrelated μ (Y i) (Y j)) :
    ∫ ω, (meanField (fun i ↦ Y i ω) - m) ⬝ᵥ (meanField (fun i ↦ Y i ω) - m) ∂μ =
      (n : ℝ)⁻¹ * «Σ».trace := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let Ybar : Ω → Fin d → ℝ := fun ω ↦ meanField (fun i ↦ Y i ω)
  have hYbar_mean : vecMean μ Ybar = m :=
    vecMean_ensembleMean (NeZero.ne n) (fun i k ↦ (hLp i k).integrable one_le_two) hMean
  have hquad := integral_sub_vecMean_dotProduct_mulVec
    (1 : Matrix (Fin d) (Fin d) ℝ) (memLp_meanField hLp)
  simp only [Matrix.one_mulVec, Matrix.one_mul] at hquad
  have hYbar_mean' : (vecMean μ fun ω ↦ meanField fun i ↦ Y i ω) = m := hYbar_mean
  rw [hYbar_mean'] at hquad
  have hYbar_eq : Ybar = fun ω ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, Y i ω := by
    ext ω k; simp [Ybar, meanField_apply, Finset.sum_apply]
  have hcov_sum : vecCov μ (fun ω ↦ ∑ i : Fin n, Y i ω) = (n : ℝ) • «Σ» := by
    rw [vecCov_finset_sum_of_pairwise_uncorr Finset.univ (fun i _ ↦ hLp i)
      (fun i _ j _ hij ↦ hUncorr i j hij)]
    simp only [hCov, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hcov_Ybar : vecCov μ Ybar = (n : ℝ)⁻¹ • «Σ» := by
    rw [hYbar_eq, vecCov_smul_real, hcov_sum, smul_smul]; congr 1
    calc (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * (n : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * (n : ℝ)) := by ring
      _ = (n : ℝ)⁻¹ := by rw [inv_mul_cancel₀ hn, mul_one]
  change ∫ ω, (Ybar ω - m) ⬝ᵥ (Ybar ω - m) ∂μ = (vecCov μ Ybar).trace at hquad
  rw [hquad, hcov_Ybar, Matrix.trace_smul, smul_eq_mul]

end AssumptionsAndEmpiricalVariance

/-! ### Section 3: IMFS estimation error recurrence and $O(1/n)$ second-moment bound -/

section IMFSEstimationError

/-- Joint closed-loop state and mean-field estimate trajectory
$(x^0_t, x^{1:n}_t, \hat{m}_t)_{t=0}^T$ under `sys.imfsApproxStrategy γ n`, deterministic
observation schedule `obs : Fin (T + 1) → Bool`, and disturbances `(d₀, d)`. -/
noncomputable def imfsClosedLoopTrajectory {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    Fin (T + 1) → (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) × (Fin ℓx → ℝ) :=
  Fin.induction
    (x₀Init, xInit, if obs 0 then meanField xInit else m₁)
    fun t prev ↦
      let u0t := sys.augGain11 γ t *ᵥ prev.1 + sys.augGain12 γ t *ᵥ prev.2.2
      let ut := fun i ↦
        sys.devGain γ t *ᵥ prev.2.1 i + sys.augGain21 γ t *ᵥ prev.1 +
          (sys.augGain22 γ t - sys.devGain γ t) *ᵥ prev.2.2
      let x0Next := sys.A₀ t *ᵥ prev.1 + sys.B₀ t *ᵥ u0t + sys.S₀ t *ᵥ meanField prev.2.1 +
        d₀ t + w₀ t
      let xNext := fun i ↦
        sys.A t *ᵥ prev.2.1 i + sys.B t *ᵥ ut i + sys.S t *ᵥ meanField prev.2.1 +
          sys.E t *ᵥ prev.1 + d t i + w t i
      (x0Next, xNext,
        if obs t.succ then meanField xNext
        else (sys.A t + sys.S t + sys.B t * sys.augGain22 γ t) *ᵥ prev.2.2 +
          (sys.B t * sys.augGain21 γ t + sys.E t) *ᵥ prev.1 + meanField (d t))

@[simp, grind =]
lemma imfsClosedLoopTrajectory_zero {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w 0 =
      (x₀Init, xInit, if obs 0 then meanField xInit else m₁) := Fin.induction_zero _ _

@[simp, grind =]
lemma imfsClosedLoopTrajectory_succ {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) (t : Fin T) :
    imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w t.succ =
      let prev := imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w t.castSucc
      let u0t := sys.augGain11 γ t *ᵥ prev.1 + sys.augGain12 γ t *ᵥ prev.2.2
      let ut := fun i ↦
        sys.devGain γ t *ᵥ prev.2.1 i + sys.augGain21 γ t *ᵥ prev.1 +
          (sys.augGain22 γ t - sys.devGain γ t) *ᵥ prev.2.2
      let x0Next := sys.A₀ t *ᵥ prev.1 + sys.B₀ t *ᵥ u0t + sys.S₀ t *ᵥ meanField prev.2.1 +
        d₀ t + w₀ t
      let xNext := fun i ↦
        sys.A t *ᵥ prev.2.1 i + sys.B t *ᵥ ut i + sys.S t *ᵥ meanField prev.2.1 +
          sys.E t *ᵥ prev.1 + d t i + w t i
      (x0Next, xNext,
        if obs t.succ then meanField xNext
        else (sys.A t + sys.S t + sys.B t * sys.augGain22 γ t) *ᵥ prev.2.2 +
          (sys.B t * sys.augGain21 γ t + sys.E t) *ᵥ prev.1 + meanField (d t)) :=
  Fin.induction_succ _ _ t

/-- Exact IMFS estimation error recurrence (Section III, lines 283–287): along any closed-loop
trajectory driven by `sys.imfsApproxStrategy γ n`, the estimation error
$e_t = \hat{m}_t - \bar{x}_t$ satisfies $e_0 = 0$ if $z_0 = \bar{x}_0$ and
$e_0 = m_1 - \bar{x}_0$ if $z_0 = \mathtt{blank}$, and
$e_{t+1} = 0$ if $z_{t+1} = \bar{x}_{t+1}$ and
$e_{t+1} = (A_t + S_t + B_t \breve{L}_t) e_t - \bar{w}_t$ if $z_{t+1} = \mathtt{blank}$. -/
theorem imfs_estimation_error_recurrence {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (m₁ : Fin ℓx → ℝ) (z : Fin (T + 1) → IMFSObservation ℓx)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ)
    (x₀ : Fin (T + 1) → Fin ℓx → ℝ) (x : Fin (T + 1) → Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Fin ℓu → ℝ) (u : Fin T → Fin n → Fin ℓu → ℝ)
    (htraj : ∀ k, (x₀ k, x k) = coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w k)
    (hz : ∀ k v, z k = some v → v = meanField (x k))
    (hu : ∀ (t : Fin T) (i : Fin n),
      u t i = (sys.imfsApproxStrategy γ n
        (fun s ↦ sys.imfsMeanEstimate γ m₁ z x₀ (fun r ↦ meanField (d r)) s.castSucc)).follower
        t i (x t.castSucc i) (z t.castSucc) (x₀ t.castSucc)) :
    let mhat := sys.imfsMeanEstimate γ m₁ z x₀ (fun r ↦ meanField (d r))
    let e : Fin (T + 1) → Fin ℓx → ℝ := fun k ↦ mhat k - meanField (x k)
    e 0 = (if (z 0).isSome then 0 else m₁ - meanField (x 0)) ∧
      ∀ t : Fin T,
        e t.succ =
          if (z t.succ).isSome then 0
          else (sys.A t + sys.S t + sys.B t * sys.devGain γ t) *ᵥ e t.castSucc -
            meanField (w t) := by
  dsimp only
  set mhat := sys.imfsMeanEstimate γ m₁ z x₀ (fun r ↦ meanField (d r))
  refine ⟨?_, fun t ↦ ?_⟩
  · simp only [mhat, LeaderFollowerParams.imfsMeanEstimate_zero]
    cases h0 : z 0 with | none => simp | some v => simp [hz 0 v h0]
  · simp only [mhat, LeaderFollowerParams.imfsMeanEstimate_succ]
    cases hs : z t.succ with
    | some v => simp [hz t.succ v hs]
    | none =>
      simp only [Option.getD_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      have hx_succ : meanField (x t.succ) =
          meanField (coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.succ).2 := by
        rw [← htraj t.succ]
      have hubar : meanField (u t) =
          sys.devGain γ t *ᵥ meanField (x t.castSucc) +
            sys.augGain21 γ t *ᵥ x₀ t.castSucc +
            (sys.augGain22 γ t - sys.devGain γ t) *ᵥ mhat t.castSucc := by
        have h1 : u t = (fun i ↦ sys.devGain γ t *ᵥ x t.castSucc i) +
            (fun _ ↦ sys.augGain21 γ t *ᵥ x₀ t.castSucc +
              (sys.augGain22 γ t - sys.devGain γ t) *ᵥ mhat t.castSucc) := by
          ext i k; rw [hu t i, imfsApproxStrategy_follower_eq]; simp [Pi.add_apply, add_assoc]
        rw [h1, meanField_add, ← mulVec_meanField, meanField_const, ← add_assoc]
      rw [hx_succ, meanField_coupledTrajectory_succ]
      rw [← congrArg Prod.snd (htraj t.castSucc), ← congrArg Prod.fst (htraj t.castSucc), hubar]
      simp only [Matrix.mulVec_add, Matrix.add_mulVec, Matrix.mulVec_sub, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec]
      dsimp only [mhat]
      abel

lemma imfsClosedLoopTrajectory_coupled_and_estimate {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    let traj := imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w
    let x₀ : Fin (T + 1) → Fin ℓx → ℝ := fun k ↦ (traj k).1
    let x : Fin (T + 1) → Fin n → Fin ℓx → ℝ := fun k ↦ (traj k).2.1
    let mhat : Fin (T + 1) → Fin ℓx → ℝ := fun k ↦ (traj k).2.2
    let z : Fin (T + 1) → IMFSObservation ℓx :=
      fun k ↦ if obs k then some (meanField (x k)) else none
    let u₀ : Fin T → Fin ℓu → ℝ := fun t ↦
      (sys.imfsApproxStrategy γ n (fun s ↦ mhat s.castSucc)).leader
        t (x₀ t.castSucc) (z t.castSucc)
    let u : Fin T → Fin n → Fin ℓu → ℝ := fun t i ↦
      (sys.imfsApproxStrategy γ n (fun s ↦ mhat s.castSucc)).follower
        t i (x t.castSucc i) (z t.castSucc) (x₀ t.castSucc)
    (∀ k, (x₀ k, x k) = coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w k) ∧
      mhat = sys.imfsMeanEstimate γ m₁ z x₀ (fun r ↦ meanField (d r)) := by
  dsimp only
  set traj := imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w
  set x₀ : Fin (T + 1) → Fin ℓx → ℝ := fun k ↦ (traj k).1
  set x : Fin (T + 1) → Fin n → Fin ℓx → ℝ := fun k ↦ (traj k).2.1
  set mhat : Fin (T + 1) → Fin ℓx → ℝ := fun k ↦ (traj k).2.2
  set z : Fin (T + 1) → IMFSObservation ℓx :=
    fun k ↦ if obs k then some (meanField (x k)) else none
  refine ⟨fun k ↦ ?_, funext fun k ↦ ?_⟩
  · induction k using Fin.induction with
    | zero => simp [traj]
    | succ t ih =>
      simp only [traj, imfsClosedLoopTrajectory_succ, coupledTrajectory_succ]
      rw [← congrArg Prod.fst ih, ← congrArg Prod.snd ih]; rfl
  · induction k using Fin.induction with
    | zero =>
      rw [LeaderFollowerParams.imfsMeanEstimate_zero]
      simp only [mhat, traj, imfsClosedLoopTrajectory_zero, z]; cases obs 0 <;> rfl
    | succ t ih =>
      rw [LeaderFollowerParams.imfsMeanEstimate_succ, ← ih]
      simp only [mhat, traj, imfsClosedLoopTrajectory_succ, z]; cases obs t.succ <;> rfl

/-- Explicit $n$-independent sequence bounding $n\,\mathbb{E}[\|e_t\|_2^2]$ for the IMFS
estimation error $e_t = \hat{m}_t - \bar{x}_t$. -/
noncomputable def imfsErrorBoundSeq {ℓx ℓu T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    («Σx₁» : Matrix (Fin ℓx) (Fin ℓx) ℝ) («Σw» : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ) :
    Fin (T + 1) → ℝ :=
  Fin.induction (max 0 «Σx₁».trace) fun t prev ↦
    let F := sys.A t + sys.S t + sys.B t * sys.devGain γ t
    entryAbsSum (Fᵀ * F) * prev + max 0 («Σw» t).trace

lemma imfsErrorBoundSeq_nonneg {ℓx ℓu T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    («Σx₁» : Matrix (Fin ℓx) (Fin ℓx) ℝ) («Σw» : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ)
    (t : Fin (T + 1)) : 0 ≤ imfsErrorBoundSeq sys γ «Σx₁» «Σw» t := by
  induction t using Fin.induction with
  | zero => simp [imfsErrorBoundSeq]
  | succ t ih =>
    simp only [imfsErrorBoundSeq, Fin.induction_succ]
    exact add_nonneg (mul_nonneg (entryAbsSum_nonneg _) ih) (le_max_left 0 _)

/-- IMFS estimation error expressed directly as a measurable function of the primitive shock
history up to stage $k$. -/
noncomputable def imfsErrorFromHistory {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool) :
    (k : Fin (T + 1)) → PrimitiveHistory ℓx n k.1 → Fin ℓx → ℝ :=
  Fin.induction (fun h ↦ if obs 0 then 0 else m₁ - meanField h.2.1) fun t prev h ↦
    if obs t.succ then 0
    else (sys.A t + sys.S t + sys.B t * sys.devGain γ t) *ᵥ
      prev (h.1, h.2.1, fun s : Fin t.1 ↦ h.2.2 s.castSucc) -
      meanField (h.2.2 (Fin.last t.1)).2

private lemma measurable_imfsErrorFromHistory {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool) (k : Fin (T + 1)) :
    Measurable (imfsErrorFromHistory (n := n) sys γ m₁ obs k) := by
  induction k using Fin.induction with
  | zero =>
    simp only [imfsErrorFromHistory, Fin.induction_zero]
    cases obs 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine measurable_pi_iff.mpr fun r ↦ ?_; simp only [Pi.sub_apply, meanField_apply]; fun_prop
    · exact measurable_const
  | succ t ih =>
    let prevFn := imfsErrorFromHistory (n := n) sys γ m₁ obs t.castSucc
    have hm : Measurable (fun h : PrimitiveHistory ℓx n (t.1 + 1) ↦
        prevFn (h.1, h.2.1, fun s : Fin t.1 ↦ h.2.2 s.castSucc)) :=
      ih.comp (by fun_prop)
    have hm_coord : ∀ c, Measurable (fun h : PrimitiveHistory ℓx n (t.1 + 1) ↦
        prevFn (h.1, h.2.1, fun s : Fin t.1 ↦ h.2.2 s.castSucc) c) :=
      measurable_pi_iff.mp hm
    change Measurable (fun h : PrimitiveHistory ℓx n (t.1 + 1) ↦
      if obs t.succ then 0
      else (sys.A t + sys.S t + sys.B t * sys.devGain γ t) *ᵥ
        prevFn (h.1, h.2.1, fun s : Fin t.1 ↦ h.2.2 s.castSucc) -
        meanField (h.2.2 (Fin.last t.1)).2)
    cases obs t.succ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine measurable_pi_iff.mpr fun r ↦ ?_
      simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, meanField_apply]
      refine (Finset.measurable_sum Finset.univ fun c _ ↦ (hm_coord c).const_mul _).sub ?_
      refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_mul _
      have hw : Measurable (fun h : PrimitiveHistory ℓx n (t.1 + 1) ↦
          (h.2.2 (Fin.last t.1)).2) :=
        measurable_snd.comp ((measurable_pi_iff.mp (measurable_snd.comp measurable_snd)) _)
      exact measurable_pi_iff.mp ((measurable_pi_iff.mp hw) i) r
    · exact measurable_const

lemma imfsErrorFromHistory_eq {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (m₁ : Fin ℓx → ℝ) (obs : Fin (T + 1) → Bool)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) (k : Fin (T + 1)) :
    let traj := imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w
    (traj k).2.2 - meanField (traj k).2.1 =
      imfsErrorFromHistory sys γ m₁ obs k (primitiveHistoryVal x₀Init xInit w₀ w k) := by
  dsimp only
  have hce := imfsClosedLoopTrajectory_coupled_and_estimate sys γ m₁ obs x₀Init xInit d₀ d w₀ w
  dsimp only at hce
  have hrec := imfs_estimation_error_recurrence sys γ m₁
    (fun r ↦ if obs r then
      some (meanField (imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w r).2.1)
    else none)
    x₀Init xInit d₀ d w₀ w
    (fun r ↦ (imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w r).1)
    (fun r ↦ (imfsClosedLoopTrajectory sys γ m₁ obs x₀Init xInit d₀ d w₀ w r).2.1)
    _ _ hce.1
    (fun r v hv ↦ by cases hobs : obs r <;> simp [hobs] at hv; exact hv.symm)
    (fun _ _ ↦ by rw [← hce.2])
  rw [← hce.2] at hrec
  dsimp only at hrec
  induction k using Fin.induction with
  | zero =>
    rw [hrec.1]
    simp only [imfsErrorFromHistory, Fin.induction_zero, primitiveHistoryVal]
    cases obs 0 <;> rfl
  | succ t ih =>
    rw [hrec.2 t, ih]
    simp only [imfsErrorFromHistory, Fin.induction_succ, primitiveHistoryVal]
    cases obs t.succ <;> rfl

/-- $O(1/n)$ second-moment bound on the IMFS estimation error (Section III, lines 285–297): under
Assumptions 2 and 3, there exists an $n$-independent sequence $C_{\mathrm{err}}(t) \ge 0$ such
that $\mathbb{E}[\|e_t\|_2^2] \le C_{\mathrm{err}}(t) / n$ for every $n \ge 1$ and every
$t \in \{0, \dots, T\}$. -/
theorem imfs_estimation_error_secondMoment_bound {ℓx ℓu T : ℕ} (γ : ℝ)
    (sysFamily : ℕ → LeaderFollowerParams ℓx ℓu T) (m₁Family : ℕ → Fin ℓx → ℝ)
    («Σx₁Family» : ℕ → Matrix (Fin ℓx) (Fin ℓx) ℝ)
    («ΣwFamily» : ℕ → Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ)
    (hPopInv : AssumpPopulationInvariant sysFamily m₁Family «Σx₁Family» «ΣwFamily») :
    ∃ C_err : Fin (T + 1) → ℝ, (∀ t, 0 ≤ C_err t) ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : ℕ) [NeZero n] (obs : Fin (T + 1) → Bool)
        (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
        (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
        (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ),
        AssumpFollowerIID μ x₀Init xInit w₀ w (m₁Family n) («Σx₁Family» n) («ΣwFamily» n) →
        ∀ t : Fin (T + 1),
          let traj := fun ω ↦
            imfsClosedLoopTrajectory (sysFamily n) γ (m₁Family n) obs
              (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω)
          let e : Ω → Fin ℓx → ℝ := fun ω ↦ (traj ω t).2.2 - meanField (traj ω t).2.1
          ∫ ω, e ω ⬝ᵥ e ω ∂μ ≤ C_err t / (n : ℝ) := by
  obtain ⟨sys, m₁, «Σx₁», «Σw», hEq⟩ := hPopInv
  refine ⟨imfsErrorBoundSeq sys γ «Σx₁» «Σw», imfsErrorBoundSeq_nonneg sys γ «Σx₁» «Σw», ?_⟩
  intro Ω _ μ _ n _ obs x₀Init xInit d₀ d w₀ w hIID t
  obtain ⟨hsys, hm₁, «hΣx₁», «hΣw»⟩ := hEq n
  rw [hsys, hm₁]; rw [hm₁, «hΣx₁», «hΣw»] at hIID
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let eOf : Fin (T + 1) → Ω → Fin ℓx → ℝ := fun k ω ↦
    imfsErrorFromHistory sys γ m₁ obs k (primitiveHistoryAt x₀Init xInit w₀ w k ω)
  have he_Lp : ∀ k r, MemLp (fun ω ↦ eOf k ω r) 2 μ := by
    intro k; induction k using Fin.induction with
    | zero =>
      intro r
      simp only [eOf, imfsErrorFromHistory, Fin.induction_zero, primitiveHistoryAt,
        primitiveHistoryVal]
      cases obs 0
      · exact (memLp_const (m₁ r)).sub (memLp_meanField hIID.xInit_memLp r)
      · exact MemLp.zero
    | succ s ih =>
      intro r
      simp only [eOf, imfsErrorFromHistory, Fin.induction_succ, primitiveHistoryAt,
        primitiveHistoryVal]
      cases obs s.succ
      · exact (memLp_mulVec_coord _ ih r).sub (memLp_meanField (hIID.w_memLp s) r)
      · exact MemLp.zero
  have hmain : ∀ k,
      ∫ ω, eOf k ω ⬝ᵥ eOf k ω ∂μ ≤ imfsErrorBoundSeq sys γ «Σx₁» «Σw» k / (n : ℝ) := by
    intro k; induction k using Fin.induction with
    | zero =>
      simp only [eOf, imfsErrorFromHistory, Fin.induction_zero, primitiveHistoryAt,
        primitiveHistoryVal, imfsErrorBoundSeq]
      cases obs 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hswap : ∀ ω, (m₁ - meanField (xInit ω)) ⬝ᵥ (m₁ - meanField (xInit ω)) =
            (meanField (fun i ↦ xInit ω i) - m₁) ⬝ᵥ (meanField (fun i ↦ xInit ω i) - m₁) :=
          fun ω ↦ by
            rw [← neg_sub (meanField (xInit ω)) m₁, neg_dotProduct, dotProduct_neg, neg_neg]
        simp_rw [hswap]
        rw [integral_dotProduct_meanField_sub_eq_trace_div hIID.xInit_memLp hIID.xInit_mean
          hIID.xInit_cov hIID.xInit_pairwise_uncorr, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (le_max_right 0 _) (inv_nonneg.mpr hn_pos.le)
      · simp only [↓reduceIte, dotProduct_zero, integral_zero]
        exact div_nonneg (le_max_left 0 _) hn_pos.le
    | succ s ih =>
      simp only [imfsErrorBoundSeq, Fin.induction_succ]
      have hsucc_pt : ∀ ω, eOf s.succ ω = if obs s.succ then 0
          else (sys.A s + sys.S s + sys.B s * sys.devGain γ s) *ᵥ eOf s.castSucc ω +
            (-meanField (w s ω)) := fun ω ↦ by
        simp only [eOf, imfsErrorFromHistory, Fin.induction_succ, primitiveHistoryAt,
          primitiveHistoryVal]
        cases obs s.succ <;> simp [sub_eq_add_neg]
      simp_rw [hsucc_pt]
      cases obs s.succ
      · simp only [Bool.false_eq_true, ↓reduceIte]
        let F := sys.A s + sys.S s + sys.B s * sys.devGain γ s
        let X : Ω → Fin ℓx → ℝ := fun ω ↦ F *ᵥ eOf s.castSucc ω
        let W : Ω → Fin ℓx → ℝ := fun ω ↦ -meanField (w s ω)
        have hXLp : ∀ r, MemLp (fun ω ↦ X ω r) 2 μ := memLp_mulVec_coord F (he_Lp s.castSucc)
        have hWLp : ∀ r, MemLp (fun ω ↦ W ω r) 2 μ :=
          fun r ↦ (memLp_meanField (hIID.w_memLp s) r).neg
        have hIndep : IndepFun X W μ := by
          have hf1 : Measurable (fun h : PrimitiveHistory ℓx n s.1 ↦
              F *ᵥ imfsErrorFromHistory sys γ m₁ obs s.castSucc h) := by
            have := measurable_imfsErrorFromHistory (n := n) sys γ m₁ obs s.castSucc
            have hm_coord : ∀ c, Measurable (fun h : PrimitiveHistory ℓx n s.1 ↦
                imfsErrorFromHistory (n := n) sys γ m₁ obs s.castSucc h c) :=
              measurable_pi_iff.mp this
            refine measurable_pi_iff.mpr fun r ↦ ?_
            simp only [Matrix.mulVec, dotProduct]; fun_prop
          have hf2 : Measurable (fun p : (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ↦
              -meanField p.2) := by
            refine measurable_pi_iff.mpr fun r ↦ ?_
            simp only [Pi.neg_apply, meanField_apply]; fun_prop
          exact (hIID.noise_indep_past s).symm.comp hf1 hf2
        have hWMean : vecMean μ W = 0 := by
          have hm0 := vecMean_ensembleMean (NeZero.ne n)
            (fun i k ↦ (hIID.w_memLp s i k).integrable one_le_two) (hIID.w_mean s)
          ext r; simp only [W, vecMean_apply, Pi.neg_apply, Pi.zero_apply]
          rw [integral_neg, show ∫ ω, meanField (fun i ↦ w s ω i) r ∂μ = 0 by
            simpa [vecMean_apply] using congrFun hm0 r, neg_zero]
        have hadd := integral_add_quadForm_of_indepFun_zeroMean hXLp hWLp hIndep hWMean
          (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ)
        simp only [Matrix.one_mulVec, Matrix.one_mul] at hadd
        have hWquad : (vecCov μ W).trace = (n : ℝ)⁻¹ * («Σw» s).trace := by
          have hW0 := integral_sub_vecMean_dotProduct_mulVec
            (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ) hWLp
          simp only [hWMean, sub_zero, Matrix.one_mulVec, Matrix.one_mul] at hW0; rw [← hW0]
          have hneg : ∀ ω, W ω ⬝ᵥ W ω =
              (meanField (fun i ↦ w s ω i) - 0) ⬝ᵥ (meanField (fun i ↦ w s ω i) - 0) :=
            fun ω ↦ by simp [W]
          simp_rw [hneg]
          exact integral_dotProduct_meanField_sub_eq_trace_div (hIID.w_memLp s) (hIID.w_mean s)
            (hIID.w_cov s) (hIID.w_pairwise_uncorr s)
        have hXbound : ∫ ω, X ω ⬝ᵥ X ω ∂μ ≤
            entryAbsSum (Fᵀ * F) * (imfsErrorBoundSeq sys γ «Σx₁» «Σw» s.castSucc / (n : ℝ)) := by
          calc ∫ ω, X ω ⬝ᵥ X ω ∂μ
              ≤ ∫ ω, entryAbsSum (Fᵀ * F) * (eOf s.castSucc ω ⬝ᵥ eOf s.castSucc ω) ∂μ :=
                integral_mono (integrable_dotProduct_self hXLp)
                  ((integrable_dotProduct_self (he_Lp s.castSucc)).const_mul _)
                  fun ω ↦ dotProduct_self_mulVec_le F (eOf s.castSucc ω)
            _ = entryAbsSum (Fᵀ * F) * ∫ ω, eOf s.castSucc ω ⬝ᵥ eOf s.castSucc ω ∂μ :=
                integral_const_mul _ _
            _ ≤ entryAbsSum (Fᵀ * F) * (imfsErrorBoundSeq sys γ «Σx₁» «Σw» s.castSucc / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left ih (entryAbsSum_nonneg _)
        rw [hadd, hWquad]
        have hW_le : (n : ℝ)⁻¹ * («Σw» s).trace ≤ max 0 («Σw» s).trace / (n : ℝ) := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (le_max_right 0 _) (inv_nonneg.mpr hn_pos.le)
        calc (∫ ω, X ω ⬝ᵥ X ω ∂μ) + (n : ℝ)⁻¹ * («Σw» s).trace
            ≤ entryAbsSum (Fᵀ * F) * (imfsErrorBoundSeq sys γ «Σx₁» «Σw» s.castSucc / (n : ℝ)) +
                max 0 («Σw» s).trace / (n : ℝ) := add_le_add hXbound hW_le
          _ = (entryAbsSum (Fᵀ * F) * imfsErrorBoundSeq sys γ «Σx₁» «Σw» s.castSucc +
                max 0 («Σw» s).trace) / (n : ℝ) := by ring
      · simp only [↓reduceIte, dotProduct_zero, integral_zero]
        exact div_nonneg (add_nonneg (mul_nonneg (entryAbsSum_nonneg _)
          (imfsErrorBoundSeq_nonneg sys γ «Σx₁» «Σw» s.castSucc)) (le_max_left 0 _)) hn_pos.le
  dsimp only
  simp_rw [fun ω ↦ imfsErrorFromHistory_eq sys γ m₁ obs
    (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) t]
  exact hmain t

end IMFSEstimationError

end Papers.arxiv_2012_02838
