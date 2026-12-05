module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yuting Wei, Yuejie Chi, Yuxin Chen,
   "Breaking the Sample Size Barrier in Model-Based Reinforcement Learning with a Generative
   Model", arXiv:2005.12900 (v8), https://arxiv.org/abs/2005.12900. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_12900.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Resolvent Properties and Variance-Energy Bounds

Formalization under standard Lean axioms of the elementary resolvent properties and variance
bounds from Li, Wei, Chi, and Chen (`arXiv:2005.12900v8`):

- `lemma_basic_properties_resolvent`, `lemma_basic_properties_I_gammaP_state`, and
  `lemma_basic_properties_I_gammaP_stateAction`: Neumann series, entrywise nonnegativity, `ℓ₁`
  row-sum bound, unit row-sum identity, and monotonicity for `(I - γ T)⁻¹` (Lemma 10).
- `neumannSeriesMatrix_le_two_mul_neumannSeriesMatrix_sq`:
  `‖(I - γ T)⁻¹ v‖_∞ ≤ 2 ‖(I - γ² T)⁻¹ v‖_∞`.
- `sum_mul_sqrt_le_sqrt_sum_mul` and `neumannSeriesMatrix_sqrt_le`: discrete Jensen inequality for
  `Real.sqrt` applied to `(1 - γ) (I - γ T)⁻¹`.
- `lemma_varP_V_bound`: instance-dependent bound
  `‖(I - γ P_π)⁻¹ √(Var_{P_π}(V))‖_∞ ≤ (4 / (γ √(1 - γ))) ‖V‖_∞` (Lemma 11).
- `neumannSeriesMatrix_sq_mulVec_varVec_le`, `neumannSeriesMatrix_sqrt_varVec_le`, and
  `azar_varP_V_bound`: sharp variance-energy bound and Azar et al. baseline bound.

## Source correspondence

`preliminary.tex` (Lemma 10) and `vhat-bound.tex` (Lemma 11) in `arXiv:2005.12900v8`.
-/

public section
noncomputable section

namespace Papers.arxiv_2005_12900

open Finset Matrix ProbabilityTheory ProbabilityTheory.MarkovDecisionProcess

section BasicResolventProperties

/-- Elementary properties (a)-(e) of the discounted resolvent `(1 - γ • T)⁻¹` for a
row-stochastic matrix `T` and `0 < γ < 1`. -/
theorem lemma_basic_properties_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsStochasticMatrix T) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ i j, (1 - γ • T)⁻¹ i j = ∑' n : ℕ, ((γ • T) ^ n) i j) ∧
    (∀ i j, 0 ≤ (1 - γ • T)⁻¹ i j) ∧
    (∀ i, ∑ j, |(1 - γ • T)⁻¹ i j| ≤ 1 / (1 - γ)) ∧
    ((1 - γ) • ((1 - γ • T)⁻¹ *ᵥ fun _ ↦ 1) = fun _ ↦ 1) ∧
    (∀ r₁ r₂ : ι → ℝ, (∀ i, 0 ≤ r₁ i) → (∀ i, r₁ i ≤ r₂ i) →
      ∀ i, 0 ≤ ((1 - γ • T)⁻¹ *ᵥ r₁) i ∧
        ((1 - γ • T)⁻¹ *ᵥ r₁) i ≤ ((1 - γ • T)⁻¹ *ᵥ r₂) i) := by
  rw [inv_one_sub_smul_eq_neumannSeriesMatrix hT hγ0.le hγ1]
  have hst := hT.isSubstochastic
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [neumannSeriesMatrix_apply]
    refine tsum_congr fun n ↦ ?_
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
  · intro i j
    exact neumannSeriesMatrix_nonneg hst hγ0.le i j
  · intro i
    calc
      ∑ j, |neumannSeriesMatrix T γ i j|
        = ∑ j, neumannSeriesMatrix T γ i j :=
            Finset.sum_congr rfl fun j _ ↦
              abs_of_nonneg (neumannSeriesMatrix_nonneg hst hγ0.le i j)
      _ ≤ (1 - γ)⁻¹ := rowSum_neumannSeriesMatrix_le hst hγ0.le hγ1 i
      _ = 1 / (1 - γ) := (one_div _).symm
  · ext i
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_one]
    rw [rowSum_neumannSeriesMatrix_eq hT hγ0.le hγ1 i, mul_inv_cancel₀ h1γ.ne']
  · intro r₁ r₂ hr₁ hle i
    exact ⟨neumannSeriesMatrix_mulVec_nonneg hst hγ0.le hr₁ i,
      neumannSeriesMatrix_mulVec_mono hst hγ0.le hle i⟩

/-- Lemma `lemma:basic-properties-I-gammaP` (`preliminary.tex`) for the policy-induced
state transition matrix `P_π = stateMatrix kernel π`. -/
theorem lemma_basic_properties_I_gammaP_state {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (π : S → A) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ i j, (1 - γ • stateMatrix kernel π)⁻¹ i j =
      ∑' n : ℕ, ((γ • stateMatrix kernel π) ^ n) i j) ∧
    (∀ i j, 0 ≤ (1 - γ • stateMatrix kernel π)⁻¹ i j) ∧
    (∀ i, ∑ j, |(1 - γ • stateMatrix kernel π)⁻¹ i j| ≤ 1 / (1 - γ)) ∧
    ((1 - γ) • ((1 - γ • stateMatrix kernel π)⁻¹ *ᵥ fun _ ↦ 1) = fun _ ↦ 1) ∧
    (∀ r₁ r₂ : S → ℝ, (∀ i, 0 ≤ r₁ i) → (∀ i, r₁ i ≤ r₂ i) →
      ∀ i, 0 ≤ ((1 - γ • stateMatrix kernel π)⁻¹ *ᵥ r₁) i ∧
        ((1 - γ • stateMatrix kernel π)⁻¹ *ᵥ r₁) i ≤
          ((1 - γ • stateMatrix kernel π)⁻¹ *ᵥ r₂) i) :=
  lemma_basic_properties_resolvent (isStochasticMatrix_stateMatrix kernel π) hγ0 hγ1

/-- Lemma `lemma:basic-properties-I-gammaP` (`preliminary.tex`) for the policy-induced
state-action transition matrix `P^π = stateActionMatrix kernel π`. -/
theorem lemma_basic_properties_I_gammaP_stateAction {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (kernel : S × A → PMF S) (π : S → A)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∀ i j, (1 - γ • stateActionMatrix kernel π)⁻¹ i j =
      ∑' n : ℕ, ((γ • stateActionMatrix kernel π) ^ n) i j) ∧
    (∀ i j, 0 ≤ (1 - γ • stateActionMatrix kernel π)⁻¹ i j) ∧
    (∀ i, ∑ j, |(1 - γ • stateActionMatrix kernel π)⁻¹ i j| ≤ 1 / (1 - γ)) ∧
    ((1 - γ) • ((1 - γ • stateActionMatrix kernel π)⁻¹ *ᵥ fun _ ↦ 1) = fun _ ↦ 1) ∧
    (∀ r₁ r₂ : S × A → ℝ, (∀ i, 0 ≤ r₁ i) → (∀ i, r₁ i ≤ r₂ i) →
      ∀ i, 0 ≤ ((1 - γ • stateActionMatrix kernel π)⁻¹ *ᵥ r₁) i ∧
        ((1 - γ • stateActionMatrix kernel π)⁻¹ *ᵥ r₁) i ≤
          ((1 - γ • stateActionMatrix kernel π)⁻¹ *ᵥ r₂) i) :=
  lemma_basic_properties_resolvent (isStochasticMatrix_stateActionMatrix kernel π) hγ0 hγ1

end BasicResolventProperties

section ResolventComparisonAndJensen

private lemma vecInfNorm_of_isEmpty {ι : Type*} [IsEmpty ι] (v : ι → ℝ) :
    vecInfNorm v = 0 :=
  Real.iSup_of_isEmpty _

/-- Resolvent comparison inequality (`vhat-bound.tex:340`): for any row-stochastic matrix `T`,
`0 ≤ γ < 1`, and vector `v`, `‖(I - γ T)⁻¹ v‖_∞ ≤ 2 ‖(I - γ² T)⁻¹ v‖_∞`. -/
theorem neumannSeriesMatrix_le_two_mul_neumannSeriesMatrix_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsStochasticMatrix T) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (v : ι → ℝ) :
    vecInfNorm (neumannSeriesMatrix T γ *ᵥ v) ≤
      2 * vecInfNorm (neumannSeriesMatrix T (γ ^ 2) *ᵥ v) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · rw [vecInfNorm_of_isEmpty, vecInfNorm_of_isEmpty, mul_zero]
  let u : ι → ℝ := neumannSeriesMatrix T γ *ᵥ v
  let z : ι → ℝ := neumannSeriesMatrix T (γ ^ 2) *ᵥ v
  have hst := hT.isSubstochastic
  have hγ2_nonneg : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ2_lt_one : γ ^ 2 < 1 := by nlinarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γ2 : 0 < 1 - γ ^ 2 := sub_pos.mpr hγ2_lt_one
  have hu_eq : (1 - γ • T) *ᵥ u = v := by
    rw [show u = neumannSeriesMatrix T γ *ᵥ v from rfl, mulVec_mulVec,
      one_sub_smul_mul_neumannSeriesMatrix hT hγ0 hγ1, one_mulVec]
  have hid_mat : (1 - γ ^ 2 • T) = (1 - γ • T) + (γ * (1 - γ)) • T := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hu_sq : (1 - γ ^ 2 • T) *ᵥ u = v + (γ * (1 - γ)) • (T *ᵥ u) := by
    rw [hid_mat, add_mulVec, hu_eq, smul_mulVec]
  have hsub : u - z = (γ * (1 - γ)) • (neumannSeriesMatrix T (γ ^ 2) *ᵥ (T *ᵥ u)) := by
    have hmul : neumannSeriesMatrix T (γ ^ 2) *ᵥ ((1 - γ ^ 2 • T) *ᵥ u) = u := by
      rw [mulVec_mulVec, neumannSeriesMatrix_mul_one_sub_smul hT hγ2_nonneg hγ2_lt_one, one_mulVec]
    have hrhs : neumannSeriesMatrix T (γ ^ 2) *ᵥ (v + (γ * (1 - γ)) • (T *ᵥ u)) =
        z + (γ * (1 - γ)) • (neumannSeriesMatrix T (γ ^ 2) *ᵥ (T *ᵥ u)) := by
      rw [mulVec_add, mulVec_smul]
    rw [hu_sq] at hmul
    rw [hmul] at hrhs
    exact (eq_sub_of_add_eq' hrhs.symm).symm
  have hTu : ∀ i : ι, |(T *ᵥ u) i| ≤ vecInfNorm u := by
    intro i
    calc
      |(T *ᵥ u) i|
        = |∑ j : ι, T i j * u j| := rfl
      _ ≤ ∑ j : ι, |T i j * u j| := abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, T i j * |u j| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hT.1 i j)]
      _ ≤ ∑ j : ι, T i j * vecInfNorm u :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (abs_apply_le_vecInfNorm u j) (hT.1 i j)
      _ = (∑ j : ι, T i j) * vecInfNorm u := (Finset.sum_mul _ _ _).symm
      _ = vecInfNorm u := by rw [hT.2 i, one_mul]
  have hdiff : vecInfNorm (u - z) ≤ (1 / 2 : ℝ) * vecInfNorm u := by
    refine vecInfNorm_le fun i ↦ ?_
    rw [hsub, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (mul_nonneg hγ0 h1γ.le)]
    have hres :=
      abs_neumannSeriesMatrix_mulVec_le hst hγ2_nonneg hγ2_lt_one (vecInfNorm_nonneg u) hTu i
    calc
      γ * (1 - γ) * |(neumannSeriesMatrix T (γ ^ 2) *ᵥ (T *ᵥ u)) i|
        ≤ γ * (1 - γ) * (vecInfNorm u / (1 - γ ^ 2)) :=
            mul_le_mul_of_nonneg_left hres (mul_nonneg hγ0 h1γ.le)
      _ = (γ / (1 + γ)) * vecInfNorm u := by
            have hfac : 1 - γ ^ 2 = (1 - γ) * (1 + γ) := by ring
            rw [hfac]
            field_simp [h1γ.ne']
      _ ≤ (1 / 2 : ℝ) * vecInfNorm u := by
            refine mul_le_mul_of_nonneg_right ?_ (vecInfNorm_nonneg u)
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
  have htri : vecInfNorm u ≤ vecInfNorm (u - z) + vecInfNorm z := by
    have heq : u = (u - z) + z := by ext i; simp
    conv_lhs => rw [heq]
    exact vecInfNorm_add_le (u - z) z
  linarith

/-- Discrete Jensen inequality for `Real.sqrt`: for probability weights `w j ≥ 0`,
`∑ j, w j = 1`, and nonnegative `f j ≥ 0`, `∑ j, w j * √(f j) ≤ √(∑ j, w j * f j)`. -/
lemma sum_mul_sqrt_le_sqrt_sum_mul {ι : Type*} [Fintype ι] {w f : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (hf : ∀ j, 0 ≤ f j) :
    ∑ j, w j * Real.sqrt (f j) ≤ Real.sqrt (∑ j, w j * f j) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun j ↦ Real.sqrt (w j)) (fun j ↦ Real.sqrt (w j) * Real.sqrt (f j))
  have hlhs : (∑ j : ι, Real.sqrt (w j) * (Real.sqrt (w j) * Real.sqrt (f j))) =
      ∑ j : ι, w j * Real.sqrt (f j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hw j)]
  have hrhs1 : ∑ j : ι, Real.sqrt (w j) ^ 2 = 1 := by
    calc
      ∑ j : ι, Real.sqrt (w j) ^ 2
        = ∑ j : ι, w j := Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hw j)
      _ = 1 := hw1
  have hrhs2 : ∑ j : ι, (Real.sqrt (w j) * Real.sqrt (f j)) ^ 2 = ∑ j : ι, w j * f j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hw j), Real.sq_sqrt (hf j)]
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- Normalized resolvent Jensen inequality (`vhat-bound.tex:339`): for row-stochastic `T`,
`0 ≤ γ < 1`, and `f ≥ 0`,
`‖(I - γ T)⁻¹ √f‖_∞ ≤ (1 / √(1 - γ)) √(‖(I - γ T)⁻¹ f‖_∞)`. -/
theorem neumannSeriesMatrix_sqrt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsStochasticMatrix T) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ι → ℝ} (hf : ∀ j, 0 ≤ f j) :
    vecInfNorm (neumannSeriesMatrix T γ *ᵥ fun j ↦ Real.sqrt (f j)) ≤
      (1 / Real.sqrt (1 - γ)) * Real.sqrt (vecInfNorm (neumannSeriesMatrix T γ *ᵥ f)) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · rw [vecInfNorm_of_isEmpty, vecInfNorm_of_isEmpty, Real.sqrt_zero, mul_zero]
  have hst := hT.isSubstochastic
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsqrt1γ : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr h1γ
  refine vecInfNorm_le fun i ↦ ?_
  have hnn : 0 ≤ (neumannSeriesMatrix T γ *ᵥ fun j ↦ Real.sqrt (f j)) i :=
    neumannSeriesMatrix_mulVec_nonneg hst hγ0 (fun j ↦ Real.sqrt_nonneg (f j)) i
  rw [abs_of_nonneg hnn]
  let w : ι → ℝ := fun j ↦ (1 - γ) * neumannSeriesMatrix T γ i j
  have hw : ∀ j, 0 ≤ w j := fun j ↦ mul_nonneg h1γ.le (neumannSeriesMatrix_nonneg hst hγ0 i j)
  have hw1 : ∑ j : ι, w j = 1 := by
    simp only [w, ← Finset.mul_sum]
    rw [rowSum_neumannSeriesMatrix_eq hT hγ0 hγ1 i, mul_inv_cancel₀ h1γ.ne']
  have hjensen := sum_mul_sqrt_le_sqrt_sum_mul hw hw1 hf
  have hleft : ∑ j : ι, w j * Real.sqrt (f j) =
      (1 - γ) * (neumannSeriesMatrix T γ *ᵥ fun j ↦ Real.sqrt (f j)) i := by
    simp only [w, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
  have hright : ∑ j : ι, w j * f j = (1 - γ) * (neumannSeriesMatrix T γ *ᵥ f) i := by
    simp only [w, mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
  rw [hleft, hright] at hjensen
  have hfi : (neumannSeriesMatrix T γ *ᵥ f) i ≤ vecInfNorm (neumannSeriesMatrix T γ *ᵥ f) :=
    (le_abs_self _).trans (abs_apply_le_vecInfNorm (neumannSeriesMatrix T γ *ᵥ f) i)
  have hsqrt_le : Real.sqrt ((1 - γ) * (neumannSeriesMatrix T γ *ᵥ f) i) ≤
      Real.sqrt (1 - γ) * Real.sqrt (vecInfNorm (neumannSeriesMatrix T γ *ᵥ f)) := by
    calc
      Real.sqrt ((1 - γ) * (neumannSeriesMatrix T γ *ᵥ f) i)
        ≤ Real.sqrt ((1 - γ) * vecInfNorm (neumannSeriesMatrix T γ *ᵥ f)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfi h1γ.le)
      _ = Real.sqrt (1 - γ) * Real.sqrt (vecInfNorm (neumannSeriesMatrix T γ *ᵥ f)) :=
            Real.sqrt_mul h1γ.le _
  have hmul : (1 - γ) * (neumannSeriesMatrix T γ *ᵥ fun j ↦ Real.sqrt (f j)) i ≤
      Real.sqrt (1 - γ) * Real.sqrt (vecInfNorm (neumannSeriesMatrix T γ *ᵥ f)) :=
    hjensen.trans hsqrt_le
  have hdiv : (neumannSeriesMatrix T γ *ᵥ fun j ↦ Real.sqrt (f j)) i ≤
      (Real.sqrt (1 - γ) * Real.sqrt (vecInfNorm (neumannSeriesMatrix T γ *ᵥ f))) / (1 - γ) :=
    (le_div_iff₀ h1γ).2 (by linarith)
  have heq_rhs :
      (Real.sqrt (1 - γ) * Real.sqrt (vecInfNorm (neumannSeriesMatrix T γ *ᵥ f))) / (1 - γ) =
        (1 / Real.sqrt (1 - γ)) * Real.sqrt (vecInfNorm (neumannSeriesMatrix T γ *ᵥ f)) := by
    have hinv : Real.sqrt (1 - γ) / (1 - γ) = 1 / Real.sqrt (1 - γ) := by
      rw [div_eq_div_iff h1γ.ne' hsqrt1γ.ne', one_mul, Real.mul_self_sqrt h1γ.le]
    rw [mul_div_right_comm, hinv]
  exact hdiv.trans_eq heq_rhs

end ResolventComparisonAndJensen

section VarianceBounds

/-- Fundamental variance-resolvent identity for `V = (I - γ P_π)⁻¹ r_π`:
`W_s - V_s² = γ² ((I - γ² P_π)⁻¹ Var_{P_π}(V))_s`, where
`W = (I - γ² P_π)⁻¹ (2 V ∘ r_π - r_π ∘ r_π)`. -/
lemma neumannSeriesMatrix_sq_mulVec_varVec_eq {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (π : S → A) {rπ : S → ℝ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {V : S → ℝ} (hV : V = neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ rπ) (s : S) :
    (neumannSeriesMatrix (stateMatrix kernel π) (γ ^ 2) *ᵥ
        (fun s' ↦ 2 * V s' * rπ s' - rπ s' ^ 2)) s - V s ^ 2 =
      γ ^ 2 * (neumannSeriesMatrix (stateMatrix kernel π) (γ ^ 2) *ᵥ
        varVec (stateMatrix kernel π) V) s := by
  let Pπ := stateMatrix kernel π
  have hPπ := isStochasticMatrix_stateMatrix kernel π
  have hγ2_nonneg : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ2_lt_one : γ ^ 2 < 1 := by nlinarith
  have hbell : (1 - γ • Pπ) *ᵥ V = rπ := by
    rw [hV, mulVec_mulVec, one_sub_smul_mul_neumannSeriesMatrix hPπ hγ0.le hγ1, one_mulVec]
  have hbell_s : ∀ s' : S, γ * (Pπ *ᵥ V) s' = V s' - rπ s' := by
    intro s'
    have hs := congr_fun hbell s'
    rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs
    linarith
  have hvar_vec : γ ^ 2 • varVec Pπ V =
      -((1 - γ ^ 2 • Pπ) *ᵥ fun s' ↦ V s' ^ 2) +
        fun s' ↦ 2 * V s' * rπ s' - rπ s' ^ 2 := by
    ext s'
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, sub_mulVec, one_mulVec,
      smul_mulVec, Pi.sub_apply]
    have hv : varVec Pπ V s' = (Pπ *ᵥ fun u ↦ V u ^ 2) s' - ((Pπ *ᵥ V) s') ^ 2 := rfl
    have hPV := hbell_s s'
    rw [hv]
    calc
      γ ^ 2 * ((Pπ *ᵥ fun u ↦ V u ^ 2) s' - (Pπ *ᵥ V) s' ^ 2)
        = γ ^ 2 * (Pπ *ᵥ fun u ↦ V u ^ 2) s' - (γ * (Pπ *ᵥ V) s') ^ 2 := by ring
      _ = γ ^ 2 * (Pπ *ᵥ fun u ↦ V u ^ 2) s' - (V s' - rπ s') ^ 2 := by rw [hPV]
      _ = -(V s' ^ 2 - γ ^ 2 * (Pπ *ᵥ fun u ↦ V u ^ 2) s') + (2 * V s' * rπ s' - rπ s' ^ 2) := by
            ring
  have hres := congrArg (fun v ↦ neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ v) hvar_vec
  have hid : neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ ((1 - γ ^ 2 • Pπ) *ᵥ fun s' ↦ V s' ^ 2) =
      fun s' ↦ V s' ^ 2 := by
    rw [mulVec_mulVec, neumannSeriesMatrix_mul_one_sub_smul hPπ hγ2_nonneg hγ2_lt_one, one_mulVec]
  rw [mulVec_smul, mulVec_add, mulVec_neg, hid] at hres
  have hs := congr_fun hres s
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply] at hs
  linarith

/-- Lemma `lemma:VarP-V-bound` (`vhat-bound.tex:35-45, 326-371`): for any policy `π`,
nonnegative state reward `r_π ≥ 0`, `0 < γ < 1`, and `V = (I - γ P_π)⁻¹ r_π`,
`‖(I - γ P_π)⁻¹ √(Var_{P_π}(V))‖_∞ ≤ (4 / (γ √(1 - γ))) ‖V‖_∞`. -/
theorem lemma_varP_V_bound {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (π : S → A) {rπ : S → ℝ} (hrπ : ∀ s, 0 ≤ rπ s)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {V : S → ℝ}
    (hV : V = neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ rπ) :
    vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
      fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) V s)) ≤
      4 / (γ * Real.sqrt (1 - γ)) * vecInfNorm V := by
  rcases isEmpty_or_nonempty S with hEmpty | hNe
  · rw [vecInfNorm_of_isEmpty, vecInfNorm_of_isEmpty, mul_zero]
  let Pπ := stateMatrix kernel π
  have hPπ := isStochasticMatrix_stateMatrix kernel π
  have hst := hPπ.isSubstochastic
  have hγ2_nonneg : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ2_lt_one : γ ^ 2 < 1 := by nlinarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hV_nonneg : ∀ s : S, 0 ≤ V s := fun s ↦ by
    rw [hV]
    exact neumannSeriesMatrix_mulVec_nonneg hst hγ0.le hrπ s
  have hbound_sq :
      vecInfNorm (neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ varVec Pπ V) ≤
        2 * vecInfNorm V ^ 2 / γ ^ 2 := by
    refine vecInfNorm_le fun s ↦ ?_
    have hnn : 0 ≤ (neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ varVec Pπ V) s :=
      neumannSeriesMatrix_mulVec_nonneg hst hγ2_nonneg (varVec_stateMatrix_nonneg kernel π V) s
    rw [abs_of_nonneg hnn, le_div_iff₀ (sq_pos_of_pos hγ0), mul_comm _ (γ ^ 2)]
    have heq := neumannSeriesMatrix_sq_mulVec_varVec_eq kernel π hγ0 hγ1 hV s
    have hmono1 :
        (neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ (fun s' ↦ 2 * V s' * rπ s' - rπ s' ^ 2)) s ≤
          (neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ (fun s' ↦ 2 * vecInfNorm V * rπ s')) s := by
      refine neumannSeriesMatrix_mulVec_mono hst hγ2_nonneg (fun s' ↦ ?_) s
      have hVs' : V s' ≤ vecInfNorm V := (le_abs_self _).trans (abs_apply_le_vecInfNorm V s')
      have h1 : 2 * V s' * rπ s' ≤ 2 * vecInfNorm V * rπ s' := by
        nlinarith [hrπ s']
      linarith [sq_nonneg (rπ s')]
    have hmono2 :
        (neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ (fun s' ↦ 2 * vecInfNorm V * rπ s')) s ≤
          (neumannSeriesMatrix Pπ γ *ᵥ (fun s' ↦ 2 * vecInfNorm V * rπ s')) s := by
      refine Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_right ?_ ?_
      · exact neumannSeriesMatrix_sq_le hst hγ0.le hγ1 s s'
      · exact mul_nonneg (mul_nonneg (by norm_num) (vecInfNorm_nonneg V)) (hrπ s')
    have hmulV : (neumannSeriesMatrix Pπ γ *ᵥ (fun s' ↦ 2 * vecInfNorm V * rπ s')) s =
        2 * vecInfNorm V * V s := by
      have hrhs : (fun s' ↦ 2 * vecInfNorm V * rπ s') = (2 * vecInfNorm V) • rπ := rfl
      rw [hrhs, mulVec_smul, ← hV, Pi.smul_apply, smul_eq_mul]
    have hVs : 2 * vecInfNorm V * V s ≤ 2 * vecInfNorm V ^ 2 := by
      have hle : V s ≤ vecInfNorm V := (le_abs_self _).trans (abs_apply_le_vecInfNorm V s)
      nlinarith [vecInfNorm_nonneg V]
    linarith [sq_nonneg (V s)]
  have h1 := neumannSeriesMatrix_sqrt_le hPπ hγ0.le hγ1 (varVec_stateMatrix_nonneg kernel π V)
  have h2 := neumannSeriesMatrix_le_two_mul_neumannSeriesMatrix_sq hPπ hγ0.le hγ1 (varVec Pπ V)
  have hsqrt2 : Real.sqrt (vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ varVec Pπ V)) ≤
      2 * vecInfNorm V / γ := by
    have hle : vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ varVec Pπ V) ≤
        (2 * vecInfNorm V / γ) ^ 2 := by
      calc
        vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ varVec Pπ V)
          ≤ 2 * vecInfNorm (neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ varVec Pπ V) := h2
        _ ≤ 2 * (2 * vecInfNorm V ^ 2 / γ ^ 2) := by linarith
        _ = (2 * vecInfNorm V / γ) ^ 2 := by ring
    calc
      Real.sqrt (vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ varVec Pπ V))
        ≤ Real.sqrt ((2 * vecInfNorm V / γ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = 2 * vecInfNorm V / γ :=
          Real.sqrt_sq (div_nonneg (mul_nonneg (by norm_num) (vecInfNorm_nonneg V)) hγ0.le)
  have hsqrt1γ : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr h1γ
  calc
    vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ fun s ↦ Real.sqrt (varVec Pπ V s))
      ≤ (1 / Real.sqrt (1 - γ)) *
          Real.sqrt (vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ varVec Pπ V)) := h1
    _ ≤ (1 / Real.sqrt (1 - γ)) * (2 * vecInfNorm V / γ) :=
          mul_le_mul_of_nonneg_left hsqrt2 (by positivity)
    _ = (2 / (γ * Real.sqrt (1 - γ))) * vecInfNorm V := by ring
    _ ≤ (4 / (γ * Real.sqrt (1 - γ))) * vecInfNorm V := by
          refine mul_le_mul_of_nonneg_right ?_ (vecInfNorm_nonneg V)
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- Sharp quadratic variance-energy bound: for `0 ≤ r_π ≤ M`, `0 < γ < 1`, and
`V = (I - γ P_π)⁻¹ r_π`, `((I - γ² P_π)⁻¹ Var_{P_π}(V))_s ≤ (M / (1 - γ))² / (4 γ²)`. -/
theorem neumannSeriesMatrix_sq_mulVec_varVec_le {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (π : S → A) {rπ : S → ℝ}
    (hrπ0 : ∀ s, 0 ≤ rπ s) {M : ℝ} (hrπM : ∀ s, rπ s ≤ M)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {V : S → ℝ}
    (hV : V = neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ rπ) (s : S) :
    (neumannSeriesMatrix (stateMatrix kernel π) (γ ^ 2) *ᵥ varVec (stateMatrix kernel π) V) s ≤
      (M / (1 - γ)) ^ 2 / (4 * γ ^ 2) := by
  let Pπ := stateMatrix kernel π
  have hPπ := isStochasticMatrix_stateMatrix kernel π
  have hst := hPπ.isSubstochastic
  have hγ2_nonneg : 0 ≤ γ ^ 2 := sq_nonneg γ
  have hγ2_lt_one : γ ^ 2 < 1 := by nlinarith
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hM : 0 ≤ M := (hrπ0 s).trans (hrπM s)
  let B : ℝ := M / (1 - γ)
  let W : S → ℝ := neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ fun s' ↦ 2 * V s' * rπ s' - rπ s' ^ 2
  have hV_nonneg : ∀ s' : S, 0 ≤ V s' := fun s' ↦ by
    rw [hV]
    exact neumannSeriesMatrix_mulVec_nonneg hst hγ0.le hrπ0 s'
  have hV_le : ∀ s' : S, V s' ≤ B := fun s' ↦ by
    have hrabs : ∀ u : S, |rπ u| ≤ M := fun u ↦ by
      rw [abs_of_nonneg (hrπ0 u)]
      exact hrπM u
    have habs := abs_neumannSeriesMatrix_mulVec_le hst hγ0.le hγ1 hM hrabs s'
    rw [← hV] at habs
    exact (le_abs_self _).trans habs
  have hbell : (1 - γ • Pπ) *ᵥ V = rπ := by
    rw [hV, mulVec_mulVec, one_sub_smul_mul_neumannSeriesMatrix hPπ hγ0.le hγ1, one_mulVec]
  have hW_id : (1 - γ ^ 2 • Pπ) *ᵥ W = fun s' ↦ 2 * V s' * rπ s' - rπ s' ^ 2 := by
    dsimp only [W]
    rw [mulVec_mulVec, one_sub_smul_mul_neumannSeriesMatrix hPπ hγ2_nonneg hγ2_lt_one, one_mulVec]
  have hdiff_nonneg : ∀ s' : S, 0 ≤ ((1 - γ ^ 2 • Pπ) *ᵥ fun u ↦ B * V u - W u) s' := by
    intro s'
    have hBV : ((1 - γ ^ 2 • Pπ) *ᵥ fun u ↦ B * V u) s' =
        B * V s' - γ ^ 2 * B * (Pπ *ᵥ V) s' := by
      simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have heq : (fun u ↦ B * V u) = B • V := rfl
      rw [heq, mulVec_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hV_eq : V s' = rπ s' + γ * (Pπ *ᵥ V) s' := by
      have hs := congr_fun hbell s'
      simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hs
      linarith
    have hM_eq : M = (1 - γ) * B := (mul_div_cancel₀ M h1γ.ne').symm
    have hsub_eq : ((1 - γ ^ 2 • Pπ) *ᵥ fun u ↦ B * V u - W u) s' =
        rπ s' * (B - V s') + γ * (M - rπ s') * (Pπ *ᵥ V) s' := by
      have hlin : ((1 - γ ^ 2 • Pπ) *ᵥ fun u ↦ B * V u - W u) s' =
          ((1 - γ ^ 2 • Pπ) *ᵥ fun u ↦ B * V u) s' - ((1 - γ ^ 2 • Pπ) *ᵥ W) s' := by
        have heq : (fun u ↦ B * V u - W u) = (fun u ↦ B * V u) - W := rfl
        rw [heq, mulVec_sub, Pi.sub_apply]
      have hW_s' : ((1 - γ ^ 2 • Pπ) *ᵥ W) s' = 2 * V s' * rπ s' - rπ s' ^ 2 := by
        rw [hW_id]
      rw [hlin, hBV, hW_s', hV_eq, hM_eq]
      ring
    have hPV_nonneg : 0 ≤ (Pπ *ᵥ V) s' :=
      Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (hV_nonneg u)
    rw [hsub_eq]
    exact add_nonneg (mul_nonneg (hrπ0 s') (sub_nonneg.mpr (hV_le s')))
      (mul_nonneg (mul_nonneg hγ0.le (sub_nonneg.mpr (hrπM s'))) hPV_nonneg)
  have hW_le : W s ≤ B * V s := by
    have hres := neumannSeriesMatrix_mulVec_nonneg hst hγ2_nonneg hdiff_nonneg s
    rw [mulVec_mulVec, neumannSeriesMatrix_mul_one_sub_smul hPπ hγ2_nonneg hγ2_lt_one,
      one_mulVec] at hres
    linarith
  have heq := neumannSeriesMatrix_sq_mulVec_varVec_eq kernel π hγ0 hγ1 hV s
  have hquad : B * V s - V s ^ 2 ≤ B ^ 2 / 4 := by
    nlinarith [sq_nonneg (V s - B / 2)]
  have hmul_le : γ ^ 2 * (neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ varVec Pπ V) s ≤ B ^ 2 / 4 := by
    linarith
  rw [le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hγ0))]
  calc
    (neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ varVec Pπ V) s * (4 * γ ^ 2)
      = 4 * (γ ^ 2 * (neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ varVec Pπ V) s) := by ring
    _ ≤ 4 * (B ^ 2 / 4) := by linarith
    _ = (M / (1 - γ)) ^ 2 := by ring

/-- Sharp variance-energy bound (`neumannSeriesMatrix_sqrt_varVec_le`): for `0 ≤ r_π ≤ M`,
`0 < γ < 1`, and `V = (I - γ P_π)⁻¹ r_π`,
`‖(I - γ P_π)⁻¹ √(Var_{P_π}(V))‖_∞ ≤ M / (√2 γ (1 - γ)^{3/2})`. -/
theorem neumannSeriesMatrix_sqrt_varVec_le {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (π : S → A) {rπ : S → ℝ}
    (hrπ0 : ∀ s, 0 ≤ rπ s) {M : ℝ} (hM : 0 ≤ M) (hrπM : ∀ s, rπ s ≤ M)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {V : S → ℝ}
    (hV : V = neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ rπ) :
    vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
      fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) V s)) ≤
      M / (Real.sqrt 2 * γ * ((1 - γ) * Real.sqrt (1 - γ))) := by
  rcases isEmpty_or_nonempty S with hEmpty | hNe
  · rw [vecInfNorm_of_isEmpty]
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity
  let Pπ := stateMatrix kernel π
  have hPπ := isStochasticMatrix_stateMatrix kernel π
  have hst := hPπ.isSubstochastic
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsqrt1γ : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr h1γ
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_norm :
      vecInfNorm (neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ varVec Pπ V) ≤
        (M / (1 - γ)) ^ 2 / (4 * γ ^ 2) := by
    refine vecInfNorm_le fun s ↦ ?_
    have hnn :=
      neumannSeriesMatrix_mulVec_nonneg hst (sq_nonneg γ) (varVec_stateMatrix_nonneg kernel π V) s
    rw [abs_of_nonneg hnn]
    exact neumannSeriesMatrix_sq_mulVec_varVec_le kernel π hrπ0 hrπM hγ0 hγ1 hV s
  have h1 := neumannSeriesMatrix_sqrt_le hPπ hγ0.le hγ1 (varVec_stateMatrix_nonneg kernel π V)
  have h2 := neumannSeriesMatrix_le_two_mul_neumannSeriesMatrix_sq hPπ hγ0.le hγ1 (varVec Pπ V)
  have hsqrt_bound :
      Real.sqrt (vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ varVec Pπ V)) ≤
        (M / (1 - γ)) / (Real.sqrt 2 * γ) := by
    have hle : vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ varVec Pπ V) ≤
        ((M / (1 - γ)) / (Real.sqrt 2 * γ)) ^ 2 := by
      calc
        vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ varVec Pπ V)
          ≤ 2 * vecInfNorm (neumannSeriesMatrix Pπ (γ ^ 2) *ᵥ varVec Pπ V) := h2
        _ ≤ 2 * ((M / (1 - γ)) ^ 2 / (4 * γ ^ 2)) := by linarith
        _ = ((M / (1 - γ)) / (Real.sqrt 2 * γ)) ^ 2 := by
              rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
              field_simp [hγ0.ne', h1γ.ne']
              ring
    calc
      Real.sqrt (vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ varVec Pπ V))
        ≤ Real.sqrt (((M / (1 - γ)) / (Real.sqrt 2 * γ)) ^ 2) := Real.sqrt_le_sqrt hle
      _ = (M / (1 - γ)) / (Real.sqrt 2 * γ) := Real.sqrt_sq (by positivity)
  calc
    vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ fun s ↦ Real.sqrt (varVec Pπ V s))
      ≤ (1 / Real.sqrt (1 - γ)) *
          Real.sqrt (vecInfNorm (neumannSeriesMatrix Pπ γ *ᵥ varVec Pπ V)) := h1
    _ ≤ (1 / Real.sqrt (1 - γ)) * ((M / (1 - γ)) / (Real.sqrt 2 * γ)) :=
          mul_le_mul_of_nonneg_left hsqrt_bound (by positivity)
    _ = M / (Real.sqrt 2 * γ * ((1 - γ) * Real.sqrt (1 - γ))) := by
          field_simp [hsqrt1γ.ne', h1γ.ne', hsqrt2.ne', hγ0.ne']

/-- Azar et al. (`eq:Azar-bound`, `vhat-bound.tex:27`) variance bound: for `0 ≤ r_π ≤ M`,
`0 < γ < 1`, and `V = (I - γ P_π)⁻¹ r_π`,
`‖(I - γ P_π)⁻¹ √(Var_{P_π}(V))‖_∞ ≤ (2 log 2 / (γ (1 - γ)^{3/2})) M`. -/
theorem azar_varP_V_bound {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (π : S → A) {rπ : S → ℝ}
    (hrπ0 : ∀ s, 0 ≤ rπ s) {M : ℝ} (hM : 0 ≤ M) (hrπM : ∀ s, rπ s ≤ M)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {V : S → ℝ}
    (hV : V = neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ rπ) :
    vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
      fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) V s)) ≤
      (2 * Real.log 2 / (γ * ((1 - γ) * Real.sqrt (1 - γ)))) * M := by
  have hsharp := neumannSeriesMatrix_sqrt_varVec_le kernel π hrπ0 hM hrπM hγ0 hγ1 hV
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hsqrt1γ : 0 < Real.sqrt (1 - γ) := Real.sqrt_pos.mpr h1γ
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlog2 : (1 / Real.sqrt 2 : ℝ) ≤ 2 * Real.log 2 := by
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hinv : (1 / Real.sqrt 2 : ℝ) ≤ 1 := div_le_one_of_le₀ hsq2 (by positivity)
    have hlt := Real.log_two_gt_d9
    linarith
  calc
    vecInfNorm (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
        fun s ↦ Real.sqrt (varVec (stateMatrix kernel π) V s))
      ≤ M / (Real.sqrt 2 * γ * ((1 - γ) * Real.sqrt (1 - γ))) := hsharp
    _ = (1 / Real.sqrt 2 : ℝ) * (M / (γ * ((1 - γ) * Real.sqrt (1 - γ)))) := by
          field_simp [hsqrt2.ne', hγ0.ne', h1γ.ne', hsqrt1γ.ne']
    _ ≤ (2 * Real.log 2) * (M / (γ * ((1 - γ) * Real.sqrt (1 - γ)))) :=
          mul_le_mul_of_nonneg_right hlog2 (by positivity)
    _ = (2 * Real.log 2 / (γ * ((1 - γ) * Real.sqrt (1 - γ)))) * M := by ring

end VarianceBounds

end Papers.arxiv_2005_12900
end
