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

public import Papers.arxiv_2011_09465.DNML

/-!
# Theory for Making Reliable Alarms: Error Probabilities for Change Detection

This module formalizes Section 4.1 of Shintaro Fukushima and Kenji Yamanishi,
*Detecting Hierarchical Changes in Latent Variable Models* (`arXiv:2011.09465v1`), in Lean with
standard axioms:
- Alternative split-window product distribution (`LatentVariableModel.altJointDist`), Type I and
  Type II error probabilities (`typeIErrorProb`, `typeIIErrorProb`), and Type I error upper bound
  (`typeIErrorUpperBound`, `typeIErrorProb_le_typeIErrorUpperBound`).
- Bhattacharyya discrepancy (`bhattacharyyaCoeff`, `bhattacharyyaDiscrepancy`), penalty term
  (`typeIIPenaltyTerm`), penalized and unpenalized DNML distributions (`mdlPenalizedDnmlDist`,
  `unpenalizedDnmlDist`), Type II error upper bounds (`typeIIErrorProb_le_exp_bound_mdlPenalized`,
  `typeIIErrorProb_le_exp_bound_unpenalized`), and
  `exists_counterexample_typeII_unpenalized_without_modelLen`.

## Main declarations

- `Papers.arxiv_2011_09465.LatentVariableModel.altJointDist`,
  `Papers.arxiv_2011_09465.typeIErrorProb`, `Papers.arxiv_2011_09465.typeIIErrorProb`.
- `Papers.arxiv_2011_09465.typeIErrorUpperBound`,
  `Papers.arxiv_2011_09465.typeIErrorProb_le_typeIErrorUpperBound`.
- `Papers.arxiv_2011_09465.typeIIPenaltyTerm`,
  `Papers.arxiv_2011_09465.bhattacharyyaDiscrepancy`,
  `Papers.arxiv_2011_09465.mdlPenalizedDnmlDist`, `Papers.arxiv_2011_09465.unpenalizedDnmlDist`,
  `Papers.arxiv_2011_09465.typeIIErrorProb_le_exp_bound_mdlPenalized`,
  `Papers.arxiv_2011_09465.typeIIErrorProb_le_exp_bound_unpenalized`.
- `Papers.arxiv_2011_09465.exists_counterexample_typeII_unpenalized_without_modelLen`.

## Source correspondence

- `4_Theory_for_Making_Reliable_Alarms.tex`:
  Section 4.1 (`theorem:error_probabilities_for_dnml_change_test`, `eq:type1`, `eq:type2`).

## Formalization notes

In `arXiv:2011.09465v1`, Theorem 4.1 (`eq:type2`) defines $f_{\mathrm{NML}}$ with
$-\min_M L_{\mathrm{NML}}(x, z; M)$ without $+ L(M)$; when $+ L(M)$ is included
(`mdlPenalizedDnmlDist`) and $L(M)$ satisfies Kraft's inequality, $Z_{\mathrm{MDL}} \le 1$ and
(`eq:type2`) holds (`typeIIErrorProb_le_exp_bound_mdlPenalized`), whereas omitting $+ L(M)$
without adding $\log Z_{\mathrm{DNML}}$ can fail even under exact i.i.d. $2h$-window product
coupling and $\epsilon > 0$ (`exists_counterexample_typeII_unpenalized_without_modelLen`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2011_09465

/-! ### Section 4.1: Hypothesis Testing, Alternative Distribution, and Error Probabilities -/

section HypothesisTestingAndErrorProbs

variable {Xh Zh : Type*} [Fintype Xh] [Fintype Zh] {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- Alternative hypothesis split-window joint product distribution on
$(X_h \times X_h) \times (Z_h \times Z_h)$. -/
def LatentVariableModel.altJointDist (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂)
    (xz : (Xh × Xh) × (Zh × Zh)) : ℝ :=
  Lhalf.jointDist m₁ θ₁₁ θ₁₂ (xz.1.1, xz.2.1) * Lhalf.jointDist m₂ θ₂₁ θ₂₂ (xz.1.2, xz.2.2)

/-- Unfolding formula for `LatentVariableModel.altJointDist`. -/
lemma LatentVariableModel.altJointDist_def (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) :
    Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ = fun xz : (Xh × Xh) × (Zh × Zh) ↦
      Lhalf.jointDist m₁ θ₁₁ θ₁₂ (xz.1.1, xz.2.1) * Lhalf.jointDist m₂ θ₂₁ θ₂₂ (xz.1.2, xz.2.2) :=
  rfl

/-- Pointwise evaluation of `LatentVariableModel.altJointDist`. -/
@[simp, grind =]
lemma LatentVariableModel.altJointDist_apply (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂)
    (xz : (Xh × Xh) × (Zh × Zh)) :
    Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz =
      Lhalf.jointDist m₁ θ₁₁ θ₁₂ (xz.1.1, xz.2.1) * Lhalf.jointDist m₂ θ₂₁ θ₂₂ (xz.1.2, xz.2.2) :=
  rfl

/-- Pointwise evaluation of `LatentVariableModel.altJointDist` on $((x^-, x^+), (z^-, z^+))$. -/
@[simp, grind =]
lemma LatentVariableModel.altJointDist_mk (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ((xMinus, xPlus), (zMinus, zPlus)) =
      Lhalf.jointDist m₁ θ₁₁ θ₁₂ (xMinus, zMinus) * Lhalf.jointDist m₂ θ₂₁ θ₂₂ (xPlus, zPlus) := rfl

/-- Every coordinate of `LatentVariableModel.altJointDist` is nonnegative. -/
lemma LatentVariableModel.altJointDist_nonneg (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂)
    (xz : (Xh × Xh) × (Zh × Zh)) :
    0 ≤ Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz :=
  mul_nonneg (Lhalf.jointDist_nonneg m₁ θ₁₁ θ₁₂ (xz.1.1, xz.2.1))
    (Lhalf.jointDist_nonneg m₂ θ₂₁ θ₂₂ (xz.1.2, xz.2.2))

/-- The alternative hypothesis split-window joint product distribution sums to $1$. -/
lemma LatentVariableModel.sum_altJointDist_eq_one (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) :
    ∑ xz : (Xh × Xh) × (Zh × Zh), Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz = 1 := by
  have hsum1 : ∑ x₁ : Xh, ∑ z₁ : Zh, Lhalf.jointDist m₁ θ₁₁ θ₁₂ (x₁, z₁) = 1 := by
    rw [← Fintype.sum_prod_type]; exact Lhalf.sum_jointDist_eq_one m₁ θ₁₁ θ₁₂
  have hsum2 : ∑ x₂ : Xh, ∑ z₂ : Zh, Lhalf.jointDist m₂ θ₂₁ θ₂₂ (x₂, z₂) = 1 := by
    rw [← Fintype.sum_prod_type]; exact Lhalf.sum_jointDist_eq_one m₂ θ₂₁ θ₂₂
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, LatentVariableModel.altJointDist_mk]
  calc
    (∑ x₁ : Xh, ∑ x₂ : Xh, ∑ z₁ : Zh, ∑ z₂ : Zh,
        Lhalf.jointDist m₁ θ₁₁ θ₁₂ (x₁, z₁) * Lhalf.jointDist m₂ θ₂₁ θ₂₂ (x₂, z₂))
      = ∑ x₁ : Xh, ∑ z₁ : Zh, ∑ x₂ : Xh, ∑ z₂ : Zh,
          Lhalf.jointDist m₁ θ₁₁ θ₁₂ (x₁, z₁) * Lhalf.jointDist m₂ θ₂₁ θ₂₂ (x₂, z₂) := by
        refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_comm
    _ = ∑ x₁ : Xh, ∑ z₁ : Zh, Lhalf.jointDist m₁ θ₁₁ θ₁₂ (x₁, z₁) * 1 := by
        refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun z₁ _ ↦ ?_
        simp_rw [← Finset.mul_sum]; rw [hsum2]
    _ = 1 := by simp only [mul_one]; exact hsum1

/-- For any model pair $(m_1, m_2)$ and parameters, `Lhalf.altJointDist` is a probability
distribution. -/
lemma LatentVariableModel.isProbDist_altJointDist (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) :
    ProbabilityTheory.IsProbDist (Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂) :=
  ⟨Lhalf.altJointDist_nonneg m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂,
    Lhalf.sum_altJointDist_eq_one m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂⟩

/-- Every coordinate of `LatentVariableModel.altJointDist` is at most $1$. -/
lemma LatentVariableModel.altJointDist_le_one (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂)
    (xz : (Xh × Xh) × (Zh × Zh)) :
    Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz ≤ 1 :=
  (Lhalf.isProbDist_altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂).le_one xz

/-- Upper bound on the alternative joint distribution in terms of half-window total parametric
complexities and DNML code-lengths. -/
lemma LatentVariableModel.altJointDist_le_totalParamComplexity_mul_exp_neg [Nonempty Zh]
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂)
    (xz : (Xh × Xh) × (Zh × Zh)) :
    Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz ≤
      (Lhalf.totalParamComplexity m₁ * Lhalf.totalParamComplexity m₂) *
        (Real.exp (-Lhalf.dnmlCodeLength m₁ xz.1.1 xz.2.1) *
          Real.exp (-Lhalf.dnmlCodeLength m₂ xz.1.2 xz.2.2)) := by
  have : Nonempty Xh := ⟨xz.1.1⟩
  rw [altJointDist_apply,
    show (Lhalf.totalParamComplexity m₁ * Lhalf.totalParamComplexity m₂) *
        (Real.exp (-Lhalf.dnmlCodeLength m₁ xz.1.1 xz.2.1) *
          Real.exp (-Lhalf.dnmlCodeLength m₂ xz.1.2 xz.2.2)) =
      (Lhalf.totalParamComplexity m₁ * Real.exp (-Lhalf.dnmlCodeLength m₁ xz.1.1 xz.2.1)) *
        (Lhalf.totalParamComplexity m₂ * Real.exp (-Lhalf.dnmlCodeLength m₂ xz.1.2 xz.2.2)) by
      ring]
  exact mul_le_mul
    (Lhalf.jointDist_le_totalParamComplexity_mul_exp_neg m₁ θ₁₁ θ₁₂ xz.1.1 xz.2.1)
    (Lhalf.jointDist_le_totalParamComplexity_mul_exp_neg m₂ θ₂₁ θ₂₂ xz.1.2 xz.2.2)
    (Lhalf.jointDist_nonneg m₂ θ₂₁ θ₂₂ (xz.1.2, xz.2.2))
    (mul_nonneg (le_of_lt (Lhalf.totalParamComplexity_pos m₁)) (le_of_lt (Real.exp_pos _)))

/-- Decidability instance for the MDL threshold test `mdlTest Φ ε`. -/
noncomputable instance instDecidableMdlTest (Φ ε : ℝ) : Decidable (mdlTest Φ ε) :=
  inferInstanceAs (Decidable (ε < Φ))

/-- Type I error probability $\delta_1$: probability under $H_0$ that $\Phi_t > \epsilon$. -/
noncomputable def typeIErrorProb [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (m₀ : M) (θ₀₁ : Θ₁ m₀) (θ₀₂ : Θ₂ m₀) (ε : ℝ) : ℝ :=
  ∑ xz : (Xh × Xh) × (Zh × Zh),
    if mdlTest (dnmlChangeStat h Lfull Lhalf modelLen pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2) ε
    then Lfull.jointDist m₀ θ₀₁ θ₀₂ xz else 0

/-- Unfolding formula for `typeIErrorProb`. -/
lemma typeIErrorProb_def [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (m₀ : M) (θ₀₁ : Θ₁ m₀) (θ₀₂ : Θ₂ m₀) (ε : ℝ) :
    typeIErrorProb h Lfull Lhalf modelLen pairLen m₀ θ₀₁ θ₀₂ ε =
      ∑ xz : (Xh × Xh) × (Zh × Zh),
        if mdlTest (dnmlChangeStat h Lfull Lhalf modelLen pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2) ε
        then Lfull.jointDist m₀ θ₀₁ θ₀₂ xz else 0 := rfl

/-- Expression of `typeIErrorProb` as a sum over the filtered alarm event. -/
lemma typeIErrorProb_eq_sum_filter [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (m₀ : M) (θ₀₁ : Θ₁ m₀) (θ₀₂ : Θ₂ m₀) (ε : ℝ) :
    typeIErrorProb h Lfull Lhalf modelLen pairLen m₀ θ₀₁ θ₀₂ ε =
      ∑ xz ∈ Finset.univ.filter (fun xz : (Xh × Xh) × (Zh × Zh) ↦
        mdlTest (dnmlChangeStat h Lfull Lhalf modelLen pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2) ε),
        Lfull.jointDist m₀ θ₀₁ θ₀₂ xz := by
  rw [typeIErrorProb_def, ← Finset.sum_filter]

/-- The Type I error probability $\delta_1$ is nonnegative. -/
lemma typeIErrorProb_nonneg [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (m₀ : M) (θ₀₁ : Θ₁ m₀) (θ₀₂ : Θ₂ m₀) (ε : ℝ) :
    0 ≤ typeIErrorProb h Lfull Lhalf modelLen pairLen m₀ θ₀₁ θ₀₂ ε := by
  rw [typeIErrorProb_def]; refine Finset.sum_nonneg fun xz _ ↦ ?_
  split_ifs
  · exact Lfull.jointDist_nonneg m₀ θ₀₁ θ₀₂ xz
  · exact le_rfl

/-- The Type I error probability $\delta_1$ is at most $1$. -/
lemma typeIErrorProb_le_one [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ) (m₀ : M) (θ₀₁ : Θ₁ m₀) (θ₀₂ : Θ₂ m₀) (ε : ℝ) :
    typeIErrorProb h Lfull Lhalf modelLen pairLen m₀ θ₀₁ θ₀₂ ε ≤ 1 := by
  rw [typeIErrorProb_def, ← Lfull.sum_jointDist_eq_one m₀ θ₀₁ θ₀₂]
  refine Finset.sum_le_sum fun xz _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact Lfull.jointDist_nonneg m₀ θ₀₁ θ₀₂ xz

/-- Type II error probability $\delta_2$: probability under $H_1$ that
$\neg (\Phi_t > \epsilon)$. -/
noncomputable def typeIIErrorProb [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) (ε : ℝ) : ℝ :=
  ∑ xz : (Xh × Xh) × (Zh × Zh),
    if ¬ mdlTest (dnmlChangeStat h Lfull Lhalf modelLen pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2) ε
    then Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz else 0

/-- Unfolding formula for `typeIIErrorProb`. -/
lemma typeIIErrorProb_def [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) (ε : ℝ) :
    typeIIErrorProb h Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε =
      ∑ xz : (Xh × Xh) × (Zh × Zh),
        if ¬ mdlTest (dnmlChangeStat h Lfull Lhalf modelLen pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2) ε
        then Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz else 0 := rfl

/-- Expression of `typeIIErrorProb` as a sum over the filtered acceptance event. -/
lemma typeIIErrorProb_eq_sum_filter [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) (ε : ℝ) :
    typeIIErrorProb h Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε =
      ∑ xz ∈ Finset.univ.filter (fun xz : (Xh × Xh) × (Zh × Zh) ↦
        ¬ mdlTest (dnmlChangeStat h Lfull Lhalf modelLen pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2) ε),
        Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz := by
  rw [typeIIErrorProb_def, ← Finset.sum_filter]

/-- Expression of `typeIIErrorProb` using the inequality condition $\Phi_t(xz) \le \epsilon$. -/
lemma typeIIErrorProb_eq_sum_ite_le [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) (ε : ℝ) :
    typeIIErrorProb h Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε =
      ∑ xz : (Xh × Xh) × (Zh × Zh),
        if dnmlChangeStat h Lfull Lhalf modelLen pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2 ≤ ε
        then Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz else 0 := by
  rw [typeIIErrorProb_def]
  refine Finset.sum_congr rfl fun xz _ ↦ ?_
  simp only [mdlTest_iff, not_lt]

/-- The Type II error probability $\delta_2$ is nonnegative. -/
lemma typeIIErrorProb_nonneg [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) (ε : ℝ) :
    0 ≤ typeIIErrorProb h Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε := by
  rw [typeIIErrorProb_eq_sum_ite_le]; refine Finset.sum_nonneg fun xz _ ↦ ?_
  split_ifs
  · exact Lhalf.altJointDist_nonneg m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz
  · exact le_rfl

/-- The Type II error probability $\delta_2$ is at most $1$. -/
lemma typeIIErrorProb_le_one [Fintype M] [Nonempty M] (h : ℕ)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) (ε : ℝ) :
    typeIIErrorProb h Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε ≤ 1 := by
  rw [typeIIErrorProb_eq_sum_ite_le, ← Lhalf.sum_altJointDist_eq_one m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂]
  refine Finset.sum_le_sum fun xz _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact Lhalf.altJointDist_nonneg m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz

end HypothesisTestingAndErrorProbs

/-! ### Section 4.1 (cont.): Type I Error Probability Upper Bound -/

section TypeIErrorBound

variable {Xh Zh : Type*} [Fintype Xh] [Fintype Zh] {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- Exponential upper bound on the Type I error probability (`eq:type1`):
$\exp\left(-2h \left(\epsilon - \frac{\log C(M_0^*) + L(M_0^*)}{2h}\right)\right)$. -/
noncomputable def typeIErrorUpperBound [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) (ε : ℝ) : ℝ :=
  Real.exp (-2 * (h : ℝ) *
    (ε - (Real.log (Lfull.totalParamComplexity m₀) + modelLen m₀) / (2 * (h : ℝ))))

/-- Unfolding formula for `typeIErrorUpperBound`. -/
lemma typeIErrorUpperBound_def [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) (ε : ℝ) :
    typeIErrorUpperBound h Lfull modelLen m₀ ε =
      Real.exp (-2 * (h : ℝ) *
        (ε - (Real.log (Lfull.totalParamComplexity m₀) + modelLen m₀) / (2 * (h : ℝ)))) := rfl

/-- The Type I error upper bound is strictly positive. -/
lemma typeIErrorUpperBound_pos [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) (ε : ℝ) :
    0 < typeIErrorUpperBound h Lfull modelLen m₀ ε := Real.exp_pos _

/-- The Type I error upper bound is nonnegative. -/
lemma typeIErrorUpperBound_nonneg [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) (ε : ℝ) :
    0 ≤ typeIErrorUpperBound h Lfull modelLen m₀ ε :=
  le_of_lt (typeIErrorUpperBound_pos h Lfull modelLen m₀ ε)

/-- For $h > 0$, the Type I error upper bound simplifies to
$C(M_0^*) \exp(L(M_0^*) - 2h\epsilon)$. -/
lemma typeIErrorUpperBound_eq_mul_exp [Nonempty Xh] [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) (ε : ℝ) :
    typeIErrorUpperBound h Lfull modelLen m₀ ε =
      Lfull.totalParamComplexity m₀ * Real.exp (modelLen m₀ - 2 * (h : ℝ) * ε) := by
  have hh2 : (2 * (h : ℝ)) ≠ 0 := by positivity
  have hexp :
      -2 * (h : ℝ) *
        (ε - (Real.log (Lfull.totalParamComplexity m₀) + modelLen m₀) / (2 * (h : ℝ))) =
      Real.log (Lfull.totalParamComplexity m₀) + (modelLen m₀ - 2 * (h : ℝ) * ε) := by
    field_simp [hh2]; ring
  rw [typeIErrorUpperBound_def, hexp, Real.exp_add,
    Real.exp_log (Lfull.totalParamComplexity_pos m₀)]

/-- Pointwise bound on $\exp(-\min_{m_1, m_2} \{L_{\mathrm{DNML}}(x^-, z^-; m_1) +
L_{\mathrm{DNML}}(x^+, z^+; m_2) + L(m_1, m_2)\})$ by the sum over all model pairs
$(m_1, m_2) \in M \times M$. -/
lemma exp_neg_minPairTotalLen_le_sum [Fintype M] [Nonempty M]
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) (pairLen : M → M → ℝ)
    (xMinus xPlus : Xh) (zMinus zPlus : Zh) :
    Real.exp (-minPairTotalLen (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
        xMinus xPlus zMinus zPlus) ≤
      ∑ p : M × M,
        Real.exp (-pairLen p.1 p.2) *
          (Real.exp (-Lhalf.dnmlCodeLength p.1 xMinus zMinus) *
            Real.exp (-Lhalf.dnmlCodeLength p.2 xPlus zPlus)) := by
  obtain ⟨m₁, m₂, hm⟩ :=
    exists_eq_minPairTotalLen (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
      xMinus xPlus zMinus zPlus
  rw [← hm]
  have hterm :
      Real.exp (-(Lhalf.dnmlCodeLength m₁ xMinus zMinus +
          Lhalf.dnmlCodeLength m₂ xPlus zPlus + pairLen m₁ m₂)) =
        Real.exp (-pairLen (m₁, m₂).1 (m₁, m₂).2) *
          (Real.exp (-Lhalf.dnmlCodeLength (m₁, m₂).1 xMinus zMinus) *
            Real.exp (-Lhalf.dnmlCodeLength (m₁, m₂).2 xPlus zPlus)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [hterm]
  exact Finset.single_le_sum
    (f := fun p : M × M ↦ Real.exp (-pairLen p.1 p.2) *
      (Real.exp (-Lhalf.dnmlCodeLength p.1 xMinus zMinus) *
        Real.exp (-Lhalf.dnmlCodeLength p.2 xPlus zPlus)))
    (fun _ _ ↦ by positivity) (Finset.mem_univ (m₁, m₂))

/-- When `pairLen` satisfies Kraft's inequality on $M \times M$, the sum of
$\exp(-\min_{m_1, m_2} \{L_{\mathrm{DNML}}(x^-, z^-; m_1) +
L_{\mathrm{DNML}}(x^+, z^+; m_2) + L(m_1, m_2)\})$ over all $(x, z)$ is at most $1$. -/
lemma sum_exp_neg_minPairTotalLen_le_one [Fintype M] [Nonempty M]
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂) {pairLen : M → M → ℝ}
    (hPairKraft : IsKraftCodeLength (fun p : M × M ↦ pairLen p.1 p.2)) :
    ∑ xz : (Xh × Xh) × (Zh × Zh),
      Real.exp (-minPairTotalLen (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
        xz.1.1 xz.1.2 xz.2.1 xz.2.2) ≤ 1 := by
  have hprod : ∀ p : M × M,
      ∑ xz : (Xh × Xh) × (Zh × Zh),
        (Real.exp (-Lhalf.dnmlCodeLength p.1 xz.1.1 xz.2.1) *
          Real.exp (-Lhalf.dnmlCodeLength p.2 xz.1.2 xz.2.2)) ≤ 1 := by
    intro p
    have hfactor :
        ∑ xz : (Xh × Xh) × (Zh × Zh),
          (Real.exp (-Lhalf.dnmlCodeLength p.1 xz.1.1 xz.2.1) *
            Real.exp (-Lhalf.dnmlCodeLength p.2 xz.1.2 xz.2.2)) =
        (∑ x₁ : Xh, ∑ z₁ : Zh, Real.exp (-Lhalf.dnmlCodeLength p.1 x₁ z₁)) *
          (∑ x₂ : Xh, ∑ z₂ : Zh, Real.exp (-Lhalf.dnmlCodeLength p.2 x₂ z₂)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor]
    calc
      (∑ x₁ : Xh, ∑ z₁ : Zh, Real.exp (-Lhalf.dnmlCodeLength p.1 x₁ z₁)) *
          (∑ x₂ : Xh, ∑ z₂ : Zh, Real.exp (-Lhalf.dnmlCodeLength p.2 x₂ z₂))
        ≤ 1 * 1 :=
        mul_le_mul (Lhalf.sum_exp_neg_dnmlCodeLength_le_one p.1)
          (Lhalf.sum_exp_neg_dnmlCodeLength_le_one p.2)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_of_lt (Real.exp_pos _))
          zero_le_one
      _ = 1 := mul_one 1
  calc
    ∑ xz : (Xh × Xh) × (Zh × Zh),
        Real.exp (-minPairTotalLen (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
          xz.1.1 xz.1.2 xz.2.1 xz.2.2)
      ≤ ∑ xz : (Xh × Xh) × (Zh × Zh), ∑ p : M × M,
          Real.exp (-pairLen p.1 p.2) *
            (Real.exp (-Lhalf.dnmlCodeLength p.1 xz.1.1 xz.2.1) *
              Real.exp (-Lhalf.dnmlCodeLength p.2 xz.1.2 xz.2.2)) :=
      Finset.sum_le_sum fun xz _ ↦
        exp_neg_minPairTotalLen_le_sum Lhalf pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2
    _ = ∑ p : M × M, Real.exp (-pairLen p.1 p.2) *
          ∑ xz : (Xh × Xh) × (Zh × Zh),
            (Real.exp (-Lhalf.dnmlCodeLength p.1 xz.1.1 xz.2.1) *
              Real.exp (-Lhalf.dnmlCodeLength p.2 xz.1.2 xz.2.2)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.mul_sum]
    _ ≤ ∑ p : M × M, Real.exp (-pairLen p.1 p.2) * 1 :=
      Finset.sum_le_sum fun p _ ↦
        mul_le_mul_of_nonneg_left (hprod p) (le_of_lt (Real.exp_pos _))
    _ ≤ 1 := by simp only [mul_one]; exact hPairKraft.sum_exp_neg_le_one

/-- Factored exponential bound on the Type I error probability: for $h > 0$ and any split-window
model-pair code-length `pairLen` satisfying Kraft's inequality,
$\delta_1 \le C(M_0^*) \exp(L(M_0^*) - 2h\epsilon)$. -/
theorem typeIErrorProb_le_exp_bound [Fintype M] [Nonempty M] [Nonempty Zh]
    {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) {pairLen : M → M → ℝ}
    (hPairKraft : IsKraftCodeLength (fun p : M × M ↦ pairLen p.1 p.2))
    (m₀ : M) (θ₀₁ : Θ₁ m₀) (θ₀₂ : Θ₂ m₀) (ε : ℝ) :
    typeIErrorProb h Lfull Lhalf modelLen pairLen m₀ θ₀₁ θ₀₂ ε ≤
      Lfull.totalParamComplexity m₀ * Real.exp (modelLen m₀ - 2 * (h : ℝ) * ε) := by
  rcases isEmpty_or_nonempty Xh with hXh | hXh
  · have hC : 0 ≤ Lfull.totalParamComplexity m₀ := by
      rw [LatentVariableModel.totalParamComplexity_def]
      refine mul_nonneg ?_ (le_of_lt (Lfull.latentParamComplexity_pos m₀))
      obtain ⟨z₀⟩ := ‹Nonempty Zh›
      refine le_trans ?_ (Lfull.condParamComplexity_le_maxCondParamComplexity m₀ (z₀, z₀))
      rw [LatentVariableModel.condParamComplexity_def]
      simp
    rw [typeIErrorProb_def]; simp only [Fintype.sum_empty]
    exact mul_nonneg hC (le_of_lt (Real.exp_pos _))
  · have hh_pos : (0 : ℝ) < 2 * (h : ℝ) := by positivity
    have hC0 : 0 < Lfull.totalParamComplexity m₀ := Lfull.totalParamComplexity_pos m₀
    have hpt : ∀ xz : (Xh × Xh) × (Zh × Zh),
        (if mdlTest (dnmlChangeStat h Lfull Lhalf modelLen pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2) ε
          then Lfull.jointDist m₀ θ₀₁ θ₀₂ xz else 0) ≤
        (Lfull.totalParamComplexity m₀ * Real.exp (modelLen m₀ - 2 * (h : ℝ) * ε)) *
          Real.exp (-minPairTotalLen (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
            xz.1.1 xz.1.2 xz.2.1 xz.2.2) := by
      intro xz
      split_ifs with htest
      · rw [mdlTest_iff, dnmlChangeStat_def, ← mul_sub, one_div_mul_eq_div,
          lt_div_iff₀ hh_pos] at htest
        have hmin :=
          minSingleTotalLen_le (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen xz.1 xz.2 m₀
        have hexp :
            Real.exp (-Lfull.dnmlCodeLength m₀ xz.1 xz.2) ≤
              Real.exp (modelLen m₀ - 2 * (h : ℝ) * ε) *
                Real.exp (-minPairTotalLen (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
                  xz.1.1 xz.1.2 xz.2.1 xz.2.2) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        calc
          Lfull.jointDist m₀ θ₀₁ θ₀₂ xz
            ≤ Lfull.totalParamComplexity m₀ * Real.exp (-Lfull.dnmlCodeLength m₀ xz.1 xz.2) :=
            Lfull.jointDist_le_totalParamComplexity_mul_exp_neg m₀ θ₀₁ θ₀₂ xz.1 xz.2
          _ ≤ Lfull.totalParamComplexity m₀ *
                (Real.exp (modelLen m₀ - 2 * (h : ℝ) * ε) *
                  Real.exp (-minPairTotalLen (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
                    xz.1.1 xz.1.2 xz.2.1 xz.2.2)) :=
            mul_le_mul_of_nonneg_left hexp (le_of_lt hC0)
          _ = (Lfull.totalParamComplexity m₀ * Real.exp (modelLen m₀ - 2 * (h : ℝ) * ε)) *
                Real.exp (-minPairTotalLen (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
                  xz.1.1 xz.1.2 xz.2.1 xz.2.2) := by ring
      · positivity
    calc
      typeIErrorProb h Lfull Lhalf modelLen pairLen m₀ θ₀₁ θ₀₂ ε
        ≤ ∑ xz : (Xh × Xh) × (Zh × Zh),
            (Lfull.totalParamComplexity m₀ * Real.exp (modelLen m₀ - 2 * (h : ℝ) * ε)) *
              Real.exp (-minPairTotalLen (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
                xz.1.1 xz.1.2 xz.2.1 xz.2.2) := by
        rw [typeIErrorProb_def]; exact Finset.sum_le_sum fun xz _ ↦ hpt xz
      _ = (Lfull.totalParamComplexity m₀ * Real.exp (modelLen m₀ - 2 * (h : ℝ) * ε)) *
            ∑ xz : (Xh × Xh) × (Zh × Zh),
              Real.exp (-minPairTotalLen (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
                xz.1.1 xz.1.2 xz.2.1 xz.2.2) := by rw [← Finset.mul_sum]
      _ ≤ (Lfull.totalParamComplexity m₀ * Real.exp (modelLen m₀ - 2 * (h : ℝ) * ε)) * 1 :=
        mul_le_mul_of_nonneg_left (sum_exp_neg_minPairTotalLen_le_one Lhalf hPairKraft)
          (by positivity)
      _ = Lfull.totalParamComplexity m₀ * Real.exp (modelLen m₀ - 2 * (h : ℝ) * ε) := mul_one _

/-- Type I error probability bound (`eq:type1`): for $h > 0$ and any split-window model-pair
code-length `pairLen` satisfying Kraft's inequality,
$\delta_1 \le \exp\left(-2h \left(\epsilon - \frac{\log C(M_0^*) + L(M_0^*)}{2h}\right)\right)$. -/
theorem typeIErrorProb_le_typeIErrorUpperBound [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) {pairLen : M → M → ℝ}
    (hPairKraft : IsKraftCodeLength (fun p : M × M ↦ pairLen p.1 p.2))
    (m₀ : M) (θ₀₁ : Θ₁ m₀) (θ₀₂ : Θ₂ m₀) (ε : ℝ) :
    typeIErrorProb h Lfull Lhalf modelLen pairLen m₀ θ₀₁ θ₀₂ ε ≤
      typeIErrorUpperBound h Lfull modelLen m₀ ε := by
  rw [typeIErrorUpperBound_eq_mul_exp hh]
  exact typeIErrorProb_le_exp_bound hh Lfull Lhalf modelLen hPairKraft m₀ θ₀₁ θ₀₂ ε

end TypeIErrorBound

/-! ### Section 4.1 (cont.): Bhattacharyya Discrepancy and Type II Error Bound -/

section TypeIIErrorBound

variable {Xh Zh : Type*} [Fintype Xh] [Fintype Zh] {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- Type II penalty term
$\ell(M_1^*, M_2^*, \epsilon) = \log(C(M_1^*) C(M_2^*)) + L(M_1^*, M_2^*) + 2h\epsilon$. -/
noncomputable def typeIIPenaltyTerm [Nonempty Zh]
    (h : ℕ) (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (pairLen : M → M → ℝ) (m₁ m₂ : M) (ε : ℝ) : ℝ :=
  Real.log (Lhalf.totalParamComplexity m₁ * Lhalf.totalParamComplexity m₂) +
    pairLen m₁ m₂ + 2 * (h : ℝ) * ε

/-- Unfolding formula for `typeIIPenaltyTerm`. -/
lemma typeIIPenaltyTerm_def [Nonempty Zh]
    (h : ℕ) (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (pairLen : M → M → ℝ) (m₁ m₂ : M) (ε : ℝ) :
    typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε =
      Real.log (Lhalf.totalParamComplexity m₁ * Lhalf.totalParamComplexity m₂) +
        pairLen m₁ m₂ + 2 * (h : ℝ) * ε := rfl

/-- Logarithmic decomposition of `typeIIPenaltyTerm`. -/
lemma typeIIPenaltyTerm_eq_add_log [Nonempty Xh] [Nonempty Zh]
    (h : ℕ) (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (pairLen : M → M → ℝ) (m₁ m₂ : M) (ε : ℝ) :
    typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε =
      Real.log (Lhalf.totalParamComplexity m₁) + Real.log (Lhalf.totalParamComplexity m₂) +
        pairLen m₁ m₂ + 2 * (h : ℝ) * ε := by
  rw [typeIIPenaltyTerm_def,
    Real.log_mul (ne_of_gt (Lhalf.totalParamComplexity_pos m₁))
      (ne_of_gt (Lhalf.totalParamComplexity_pos m₂))]

/-- Exponential identity for `typeIIPenaltyTerm`. -/
lemma exp_typeIIPenaltyTerm [Nonempty Xh] [Nonempty Zh]
    (h : ℕ) (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (pairLen : M → M → ℝ) (m₁ m₂ : M) (ε : ℝ) :
    Real.exp (typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε) =
      (Lhalf.totalParamComplexity m₁ * Lhalf.totalParamComplexity m₂) *
        Real.exp (pairLen m₁ m₂ + 2 * (h : ℝ) * ε) := by
  rw [typeIIPenaltyTerm_def, add_assoc, Real.exp_add,
    Real.exp_log (mul_pos (Lhalf.totalParamComplexity_pos m₁) (Lhalf.totalParamComplexity_pos m₂))]

/-- Bhattacharyya affinity coefficient $\sum_{w \in W} (p(w) q(w))^{1/2}$. -/
noncomputable def bhattacharyyaCoeff {W : Type*} [Fintype W] (p q : W → ℝ) : ℝ :=
  ∑ w : W, (p w * q w) ^ ((1 : ℝ) / 2)

/-- Unfolding formula for `bhattacharyyaCoeff`. -/
lemma bhattacharyyaCoeff_def {W : Type*} [Fintype W] (p q : W → ℝ) :
    bhattacharyyaCoeff p q = ∑ w : W, (p w * q w) ^ ((1 : ℝ) / 2) := rfl

/-- The Bhattacharyya coefficient of two nonnegative functions is nonnegative. -/
lemma bhattacharyyaCoeff_nonneg {W : Type*} [Fintype W] {p q : W → ℝ}
    (hp : ∀ w : W, 0 ≤ p w) (hq : ∀ w : W, 0 ≤ q w) :
    0 ≤ bhattacharyyaCoeff p q :=
  Finset.sum_nonneg fun w _ ↦ Real.rpow_nonneg (mul_nonneg (hp w) (hq w)) ((1 : ℝ) / 2)

/-- Whenever $p > 0$ everywhere and $q$ is a probability distribution,
`bhattacharyyaCoeff p q > 0`. -/
lemma bhattacharyyaCoeff_pos {W : Type*} [Fintype W] {p q : W → ℝ}
    (hp : ∀ w : W, 0 < p w) (hq : ProbabilityTheory.IsProbDist q) :
    0 < bhattacharyyaCoeff p q := by
  obtain ⟨w₀, hw₀⟩ := hq.exists_pos
  refine lt_of_lt_of_le (Real.rpow_pos_of_pos (mul_pos (hp w₀) hw₀) ((1 : ℝ) / 2)) ?_
  rw [bhattacharyyaCoeff_def]
  exact Finset.single_le_sum (f := fun w : W ↦ (p w * q w) ^ ((1 : ℝ) / 2))
    (fun w _ ↦ Real.rpow_nonneg (mul_nonneg (le_of_lt (hp w)) (hq.nonneg w)) ((1 : ℝ) / 2))
    (Finset.mem_univ w₀)

/-- Rényi-1/2 (Bhattacharyya) discrepancy per sample
$d(p, q) = -\frac{1}{n} \log \sum_w (p(w) q(w))^{1/2}$. -/
noncomputable def bhattacharyyaDiscrepancy {W : Type*} [Fintype W] (n : ℕ) (p q : W → ℝ) : ℝ :=
  -(1 / (n : ℝ)) * Real.log (bhattacharyyaCoeff p q)

/-- Unfolding formula for `bhattacharyyaDiscrepancy`. -/
lemma bhattacharyyaDiscrepancy_def {W : Type*} [Fintype W] (n : ℕ) (p q : W → ℝ) :
    bhattacharyyaDiscrepancy n p q = -(1 / (n : ℝ)) * Real.log (bhattacharyyaCoeff p q) := rfl

/-- Normalization constant $Z_{\mathrm{MDL}}$ of the penalized MDL-DNML distribution. -/
noncomputable def mdlPenalizedDnmlNormSum [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (modelLen : M → ℝ) : ℝ :=
  ∑ xz : (Xh × Xh) × (Zh × Zh),
    Real.exp (-minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen xz.1 xz.2)

/-- Unfolding formula for `mdlPenalizedDnmlNormSum`. -/
lemma mdlPenalizedDnmlNormSum_def [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (modelLen : M → ℝ) :
    mdlPenalizedDnmlNormSum Lfull modelLen =
      ∑ xz : (Xh × Xh) × (Zh × Zh),
        Real.exp (-minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen xz.1 xz.2) :=
  rfl

/-- On nonempty domains $X_h$ and $Z_h$, `mdlPenalizedDnmlNormSum` is strictly positive. -/
lemma mdlPenalizedDnmlNormSum_pos [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (modelLen : M → ℝ) :
    0 < mdlPenalizedDnmlNormSum Lfull modelLen := by
  rw [mdlPenalizedDnmlNormSum_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- When `modelLen` satisfies Kraft's inequality on $M$, $Z_{\mathrm{MDL}} \le 1$. -/
lemma mdlPenalizedDnmlNormSum_le_one [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    {modelLen : M → ℝ} (hModelKraft : IsKraftCodeLength modelLen) :
    mdlPenalizedDnmlNormSum Lfull modelLen ≤ 1 := by
  have hpt : ∀ xz : (Xh × Xh) × (Zh × Zh),
      Real.exp (-minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen xz.1 xz.2) ≤
        ∑ m : M, Real.exp (-modelLen m) * Real.exp (-Lfull.dnmlCodeLength m xz.1 xz.2) := by
    intro xz
    obtain ⟨m, hm⟩ :=
      exists_eq_minSingleTotalLen (fun x z m' ↦ Lfull.dnmlCodeLength m' x z) modelLen xz.1 xz.2
    rw [← hm, neg_add, add_comm (-Lfull.dnmlCodeLength m xz.1 xz.2), Real.exp_add]
    exact Finset.single_le_sum
      (f := fun m' : M ↦ Real.exp (-modelLen m') * Real.exp (-Lfull.dnmlCodeLength m' xz.1 xz.2))
      (fun _ _ ↦ by positivity) (Finset.mem_univ m)
  calc
    mdlPenalizedDnmlNormSum Lfull modelLen
      ≤ ∑ xz : (Xh × Xh) × (Zh × Zh), ∑ m : M,
          Real.exp (-modelLen m) * Real.exp (-Lfull.dnmlCodeLength m xz.1 xz.2) := by
      rw [mdlPenalizedDnmlNormSum_def]; exact Finset.sum_le_sum fun xz _ ↦ hpt xz
    _ = ∑ m : M, Real.exp (-modelLen m) *
          ∑ xz : (Xh × Xh) × (Zh × Zh), Real.exp (-Lfull.dnmlCodeLength m xz.1 xz.2) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]
    _ ≤ ∑ m : M, Real.exp (-modelLen m) * 1 := by
      refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
      rw [Fintype.sum_prod_type]; exact Lfull.sum_exp_neg_dnmlCodeLength_le_one m
    _ ≤ 1 := by simp only [mul_one]; exact hModelKraft.sum_exp_neg_le_one

/-- Penalized MDL-DNML distribution $f_{\mathrm{DNML,MDL}}(x, z)$. -/
noncomputable def mdlPenalizedDnmlDist [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (xz : (Xh × Xh) × (Zh × Zh)) : ℝ :=
  Real.exp (-minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen xz.1 xz.2) /
    mdlPenalizedDnmlNormSum Lfull modelLen

/-- Unfolding formula for `mdlPenalizedDnmlDist`. -/
lemma mdlPenalizedDnmlDist_def [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (modelLen : M → ℝ) :
    mdlPenalizedDnmlDist Lfull modelLen = fun xz : (Xh × Xh) × (Zh × Zh) ↦
      Real.exp (-minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen xz.1 xz.2) /
        mdlPenalizedDnmlNormSum Lfull modelLen := rfl

/-- Pointwise evaluation of `mdlPenalizedDnmlDist`. -/
@[simp, grind =]
lemma mdlPenalizedDnmlDist_apply [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (xz : (Xh × Xh) × (Zh × Zh)) :
    mdlPenalizedDnmlDist Lfull modelLen xz =
      Real.exp (-minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen xz.1 xz.2) /
        mdlPenalizedDnmlNormSum Lfull modelLen := rfl

/-- Every coordinate of `mdlPenalizedDnmlDist` is strictly positive on nonempty domains. -/
lemma mdlPenalizedDnmlDist_pos [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (xz : (Xh × Xh) × (Zh × Zh)) :
    0 < mdlPenalizedDnmlDist Lfull modelLen xz :=
  div_pos (Real.exp_pos _) (mdlPenalizedDnmlNormSum_pos Lfull modelLen)

/-- Every coordinate of `mdlPenalizedDnmlDist` is nonnegative on nonempty domains. -/
lemma mdlPenalizedDnmlDist_nonneg [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (xz : (Xh × Xh) × (Zh × Zh)) :
    0 ≤ mdlPenalizedDnmlDist Lfull modelLen xz :=
  le_of_lt (mdlPenalizedDnmlDist_pos Lfull modelLen xz)

/-- On nonempty domains $X_h$ and $Z_h$, `mdlPenalizedDnmlDist` sums to $1$. -/
lemma sum_mdlPenalizedDnmlDist_eq_one [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (modelLen : M → ℝ) :
    ∑ xz : (Xh × Xh) × (Zh × Zh), mdlPenalizedDnmlDist Lfull modelLen xz = 1 := by
  simp only [mdlPenalizedDnmlDist_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (mdlPenalizedDnmlNormSum_pos Lfull modelLen))

/-- On nonempty domains $X_h$ and $Z_h$, `mdlPenalizedDnmlDist` is a probability distribution. -/
lemma isProbDist_mdlPenalizedDnmlDist [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (modelLen : M → ℝ) :
    ProbabilityTheory.IsProbDist (mdlPenalizedDnmlDist Lfull modelLen) :=
  ⟨mdlPenalizedDnmlDist_nonneg Lfull modelLen, sum_mdlPenalizedDnmlDist_eq_one Lfull modelLen⟩

/-- Minimum unpenalized single-model DNML code-length
$\min_{m \in M} L_{\mathrm{DNML}}(x, z; m)$. -/
noncomputable def minUnpenalizedDnmlLen [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (x : Xh × Xh) (z : Zh × Zh) : ℝ :=
  minSingleTotalLen (fun x' z' m ↦ Lfull.dnmlCodeLength m x' z') (fun _ ↦ 0) x z

/-- Unfolding formula for `minUnpenalizedDnmlLen`. -/
lemma minUnpenalizedDnmlLen_def [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) (x : Xh × Xh) (z : Zh × Zh) :
    minUnpenalizedDnmlLen Lfull x z =
      minSingleTotalLen (fun x' z' m ↦ Lfull.dnmlCodeLength m x' z') (fun _ ↦ 0) x z := rfl

/-- For every model $m \in M$,
$\min_{m'} L_{\mathrm{DNML}}(x, z; m') \le L_{\mathrm{DNML}}(x, z; m)$. -/
lemma minUnpenalizedDnmlLen_le [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (x : Xh × Xh) (z : Zh × Zh) (m : M) :
    minUnpenalizedDnmlLen Lfull x z ≤ Lfull.dnmlCodeLength m x z := by
  simpa [minUnpenalizedDnmlLen_def] using
    minSingleTotalLen_le (fun x' z' m' ↦ Lfull.dnmlCodeLength m' x' z') (fun _ ↦ 0) x z m

/-- When `modelLen` is nonnegative, `minUnpenalizedDnmlLen ≤ minSingleTotalLen`. -/
lemma minUnpenalizedDnmlLen_le_minSingleTotalLen [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    {modelLen : M → ℝ} (hnonneg : ∀ m : M, 0 ≤ modelLen m) (x : Xh × Xh) (z : Zh × Zh) :
    minUnpenalizedDnmlLen Lfull x z ≤
      minSingleTotalLen (fun x' z' m ↦ Lfull.dnmlCodeLength m x' z') modelLen x z := by
  rw [le_minSingleTotalLen_iff]
  exact fun m ↦ le_trans (minUnpenalizedDnmlLen_le Lfull x z m) (le_add_of_nonneg_right (hnonneg m))

/-- Normalization constant $Z_{\mathrm{DNML}}$ of the unpenalized minimum-DNML distribution. -/
noncomputable def unpenalizedDnmlNormSum [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) : ℝ :=
  ∑ xz : (Xh × Xh) × (Zh × Zh), Real.exp (-minUnpenalizedDnmlLen Lfull xz.1 xz.2)

/-- Unfolding formula for `unpenalizedDnmlNormSum`. -/
lemma unpenalizedDnmlNormSum_def [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) :
    unpenalizedDnmlNormSum Lfull =
      ∑ xz : (Xh × Xh) × (Zh × Zh), Real.exp (-minUnpenalizedDnmlLen Lfull xz.1 xz.2) := rfl

/-- On nonempty domains $X_h$ and $Z_h$, $1 \le Z_{\mathrm{DNML}}$. -/
lemma one_le_unpenalizedDnmlNormSum [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) :
    1 ≤ unpenalizedDnmlNormSum Lfull := by
  obtain ⟨m₀⟩ := ‹Nonempty M›
  rw [← Lfull.sum_prod_exp_neg_dnmlCodeLength_eq_one m₀, unpenalizedDnmlNormSum_def]
  exact Finset.sum_le_sum fun xz _ ↦
    Real.exp_le_exp.mpr (neg_le_neg (minUnpenalizedDnmlLen_le Lfull xz.1 xz.2 m₀))

/-- On nonempty domains $X_h$ and $Z_h$, $0 < Z_{\mathrm{DNML}}$. -/
lemma unpenalizedDnmlNormSum_pos [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) :
    0 < unpenalizedDnmlNormSum Lfull :=
  lt_of_lt_of_le zero_lt_one (one_le_unpenalizedDnmlNormSum Lfull)

/-- Unpenalized minimum-DNML distribution $f_{\mathrm{DNML}}(x, z)$. -/
noncomputable def unpenalizedDnmlDist [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (xz : (Xh × Xh) × (Zh × Zh)) : ℝ :=
  Real.exp (-minUnpenalizedDnmlLen Lfull xz.1 xz.2) / unpenalizedDnmlNormSum Lfull

/-- Unfolding formula for `unpenalizedDnmlDist`. -/
lemma unpenalizedDnmlDist_def [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) :
    unpenalizedDnmlDist Lfull = fun xz : (Xh × Xh) × (Zh × Zh) ↦
      Real.exp (-minUnpenalizedDnmlLen Lfull xz.1 xz.2) / unpenalizedDnmlNormSum Lfull := rfl

/-- Pointwise evaluation of `unpenalizedDnmlDist`. -/
@[simp, grind =]
lemma unpenalizedDnmlDist_apply [Fintype M] [Nonempty M]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (xz : (Xh × Xh) × (Zh × Zh)) :
    unpenalizedDnmlDist Lfull xz =
      Real.exp (-minUnpenalizedDnmlLen Lfull xz.1 xz.2) / unpenalizedDnmlNormSum Lfull := rfl

/-- Every coordinate of `unpenalizedDnmlDist` is strictly positive on nonempty domains. -/
lemma unpenalizedDnmlDist_pos [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (xz : (Xh × Xh) × (Zh × Zh)) :
    0 < unpenalizedDnmlDist Lfull xz :=
  div_pos (Real.exp_pos _) (unpenalizedDnmlNormSum_pos Lfull)

/-- Every coordinate of `unpenalizedDnmlDist` is nonnegative on nonempty domains. -/
lemma unpenalizedDnmlDist_nonneg [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (xz : (Xh × Xh) × (Zh × Zh)) :
    0 ≤ unpenalizedDnmlDist Lfull xz :=
  le_of_lt (unpenalizedDnmlDist_pos Lfull xz)

/-- On nonempty domains $X_h$ and $Z_h$, `unpenalizedDnmlDist` sums to $1$. -/
lemma sum_unpenalizedDnmlDist_eq_one [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) :
    ∑ xz : (Xh × Xh) × (Zh × Zh), unpenalizedDnmlDist Lfull xz = 1 := by
  simp only [unpenalizedDnmlDist_apply, ← Finset.sum_div]
  exact div_self (ne_of_gt (unpenalizedDnmlNormSum_pos Lfull))

/-- On nonempty domains $X_h$ and $Z_h$, `unpenalizedDnmlDist` is a probability distribution. -/
lemma isProbDist_unpenalizedDnmlDist [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh]
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂) :
    ProbabilityTheory.IsProbDist (unpenalizedDnmlDist Lfull) :=
  ⟨unpenalizedDnmlDist_nonneg Lfull, sum_unpenalizedDnmlDist_eq_one Lfull⟩

/-- Helper lemma: for $a, c, d \ge 0$, if $a \le c \cdot d$, then
$a \le c^{1/2} (d \cdot a)^{1/2}$. -/
private lemma le_rpow_half_mul_rpow_half {a c d : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : a ≤ c * d) :
    a ≤ c ^ ((1 : ℝ) / 2) * (d * a) ^ ((1 : ℝ) / 2) := by
  have hsq : a ^ (2 : ℝ) ≤ c * (d * a) := by
    have h2 : a ^ (2 : ℝ) = a * a := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    rw [h2, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h ha
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg ha 2) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_mul ha, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
    Real.mul_rpow hc (mul_nonneg hd ha)] at hrpow
  exact hrpow

/-- Pointwise bound on `altJointDist` on the non-alarm event $\neg (\Phi_t > \epsilon)$:
for $h > 0$,
$f(xz; M_1 \ast M_2) \le \exp(\ell(M_1^*, M_2^*, \epsilon))
  \exp(-\min_m \{L_{\mathrm{DNML}}(xz; m) + L(m)\})$. -/
lemma altJointDist_le_exp_typeIIPenaltyTerm_mul_exp_neg_minSingleTotalLen
    [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂)
    (ε : ℝ) (xz : (Xh × Xh) × (Zh × Zh))
    (htest : ¬ mdlTest
      (dnmlChangeStat h Lfull Lhalf modelLen pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2) ε) :
    Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz ≤
      Real.exp (typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε) *
        Real.exp (-minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen
          xz.1 xz.2) := by
  have hh_pos : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  have hC1 : 0 < Lhalf.totalParamComplexity m₁ := Lhalf.totalParamComplexity_pos m₁
  have hC2 : 0 < Lhalf.totalParamComplexity m₂ := Lhalf.totalParamComplexity_pos m₂
  rw [mdlTest_iff, not_lt, dnmlChangeStat_def, ← mul_sub, one_div_mul_eq_div,
    div_le_iff₀ hh_pos] at htest
  have hpair :=
    minPairTotalLen_le (fun x z m ↦ Lhalf.dnmlCodeLength m x z) pairLen
      xz.1.1 xz.1.2 xz.2.1 xz.2.2 m₁ m₂
  have hexp :
      Real.exp (-Lhalf.dnmlCodeLength m₁ xz.1.1 xz.2.1) *
          Real.exp (-Lhalf.dnmlCodeLength m₂ xz.1.2 xz.2.2) ≤
        Real.exp (pairLen m₁ m₂ + 2 * (h : ℝ) * ε) *
          Real.exp (-minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen
            xz.1 xz.2) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc
    Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz
      ≤ (Lhalf.totalParamComplexity m₁ * Lhalf.totalParamComplexity m₂) *
          (Real.exp (-Lhalf.dnmlCodeLength m₁ xz.1.1 xz.2.1) *
            Real.exp (-Lhalf.dnmlCodeLength m₂ xz.1.2 xz.2.2)) :=
      Lhalf.altJointDist_le_totalParamComplexity_mul_exp_neg m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz
    _ ≤ (Lhalf.totalParamComplexity m₁ * Lhalf.totalParamComplexity m₂) *
          (Real.exp (pairLen m₁ m₂ + 2 * (h : ℝ) * ε) *
            Real.exp (-minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen
              xz.1 xz.2)) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.exp (typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε) *
          Real.exp (-minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen
            xz.1 xz.2) := by
      rw [exp_typeIIPenaltyTerm]; ring

/-- Master Bhattacharyya upper bound on `typeIIErrorProb` for any strictly positive reference
distribution `p` and factor `Z > 0` dominating $\exp(-\min_m \{L_{\mathrm{DNML}} + L\})$. -/
private lemma typeIIErrorProb_le_exp_bound_of_dom
    [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh] {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) (ε : ℝ)
    {p : (Xh × Xh) × (Zh × Zh) → ℝ} (hp : ∀ xz, 0 < p xz) {Z : ℝ} (hZ : 0 < Z)
    (hdom : ∀ xz : (Xh × Xh) × (Zh × Zh),
      Real.exp (-minSingleTotalLen (fun x z m ↦ Lfull.dnmlCodeLength m x z) modelLen xz.1 xz.2) ≤
        Z * p xz) :
    typeIIErrorProb h Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε ≤
      Real.exp (-(n : ℝ) *
        (bhattacharyyaDiscrepancy n p (Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂) -
          (typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε + Real.log Z) / (2 * (n : ℝ)))) := by
  have hBpos : 0 < bhattacharyyaCoeff p (Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂) :=
    bhattacharyyaCoeff_pos hp (Lhalf.isProbDist_altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂)
  have hpt : ∀ xz : (Xh × Xh) × (Zh × Zh),
      (if dnmlChangeStat h Lfull Lhalf modelLen pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2 ≤ ε
        then Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz else 0) ≤
      (Real.exp (typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε + Real.log Z)) ^ ((1 : ℝ) / 2) *
        (p xz * Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz) ^ ((1 : ℝ) / 2) := by
    intro xz
    split_ifs with htest
    · have h1 :=
        altJointDist_le_exp_typeIIPenaltyTerm_mul_exp_neg_minSingleTotalLen
          hh Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε xz
          (not_lt.mpr htest ∘ mdlTest_iff.mp)
      have h3 :
          Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz ≤
            Real.exp (typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε + Real.log Z) * p xz := by
        rw [Real.exp_add, Real.exp_log hZ, mul_assoc]
        exact le_trans h1 (mul_le_mul_of_nonneg_left (hdom xz) (le_of_lt (Real.exp_pos _)))
      exact le_rpow_half_mul_rpow_half (Lhalf.altJointDist_nonneg m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz)
        (le_of_lt (Real.exp_pos _)) (le_of_lt (hp xz)) h3
    · exact mul_nonneg (Real.rpow_nonneg (le_of_lt (Real.exp_pos _)) _)
        (Real.rpow_nonneg (mul_nonneg (le_of_lt (hp xz))
          (Lhalf.altJointDist_nonneg m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ xz)) _)
  have hsum :
      typeIIErrorProb h Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε ≤
        (Real.exp (typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε + Real.log Z)) ^ ((1 : ℝ) / 2) *
          bhattacharyyaCoeff p (Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂) := by
    rw [typeIIErrorProb_eq_sum_ite_le, bhattacharyyaCoeff_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun xz _ ↦ hpt xz
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  have hn2_ne : 2 * (n : ℝ) ≠ 0 := by positivity
  have hrhs :
      (Real.exp (typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε + Real.log Z)) ^ ((1 : ℝ) / 2) *
          bhattacharyyaCoeff p (Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂) =
        Real.exp (-(n : ℝ) *
          (bhattacharyyaDiscrepancy n p (Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂) -
            (typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε + Real.log Z) / (2 * (n : ℝ)))) := by
    rw [← Real.exp_mul, ← Real.exp_log hBpos, ← Real.exp_add, bhattacharyyaDiscrepancy_def]
    congr 1; field_simp [hn_ne, hn2_ne]; ring
  rwa [← hrhs]

/-- General normalization-explicit Type II error probability bound for `mdlPenalizedDnmlDist`:
$\delta_2 \le \exp\left(-n \left(d(f_{\mathrm{DNML,MDL}}, f_{M_{1 \ast 2}}) -
  \frac{\ell(M_1^*, M_2^*, \epsilon) + \log Z_{\mathrm{MDL}}}{2n}\right)\right)$. -/
theorem typeIIErrorProb_le_exp_bound_mdlPenalized_with_normSum
    [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh] {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) (pairLen : M → M → ℝ)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) (ε : ℝ) :
    typeIIErrorProb h Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε ≤
      Real.exp (-(n : ℝ) *
        (bhattacharyyaDiscrepancy n (mdlPenalizedDnmlDist Lfull modelLen)
            (Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂) -
          (typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε +
            Real.log (mdlPenalizedDnmlNormSum Lfull modelLen)) / (2 * (n : ℝ)))) := by
  refine typeIIErrorProb_le_exp_bound_of_dom hh hn Lfull Lhalf modelLen pairLen
    m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε (mdlPenalizedDnmlDist_pos Lfull modelLen)
    (mdlPenalizedDnmlNormSum_pos Lfull modelLen) fun xz ↦ ?_
  rw [mdlPenalizedDnmlDist_apply,
    mul_div_cancel₀ _ (ne_of_gt (mdlPenalizedDnmlNormSum_pos Lfull modelLen))]

/-- Theorem 4.1 Part 2 (`eq:type2`): for $h > 0$, $n > 0$, and any single-model code-length
`modelLen` satisfying Kraft's inequality, the Type II error probability $\delta_2$ satisfies
$\delta_2 \le \exp\left(-n \left(d(f_{\mathrm{DNML,MDL}}, f_{M_{1 \ast 2}}) -
  \frac{\ell(M_1^*, M_2^*, \epsilon)}{2n}\right)\right)$. -/
theorem typeIIErrorProb_le_exp_bound_mdlPenalized
    [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh] {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    {modelLen : M → ℝ} (hModelKraft : IsKraftCodeLength modelLen) (pairLen : M → M → ℝ)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) (ε : ℝ) :
    typeIIErrorProb h Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε ≤
      Real.exp (-(n : ℝ) *
        (bhattacharyyaDiscrepancy n (mdlPenalizedDnmlDist Lfull modelLen)
            (Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂) -
          typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε / (2 * (n : ℝ)))) := by
  refine le_trans
    (typeIIErrorProb_le_exp_bound_mdlPenalized_with_normSum hh hn Lfull Lhalf modelLen pairLen
      m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε) (Real.exp_le_exp.mpr ?_)
  have hlog : Real.log (mdlPenalizedDnmlNormSum Lfull modelLen) ≤ 0 :=
    Real.log_nonpos (le_of_lt (mdlPenalizedDnmlNormSum_pos Lfull modelLen))
      (mdlPenalizedDnmlNormSum_le_one Lfull hModelKraft)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn2_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hdiv := (div_le_div_iff_of_pos_right hn2_pos).mpr
    (show typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε +
      Real.log (mdlPenalizedDnmlNormSum Lfull modelLen) ≤
      typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε by linarith)
  nlinarith

/-- Normalization-explicit Type II error probability bound for `unpenalizedDnmlDist`:
$\delta_2 \le \exp\left(-n \left(d(f_{\mathrm{DNML}}, f_{M_{1 \ast 2}}) -
  \frac{\ell(M_1^*, M_2^*, \epsilon) + \log Z_{\mathrm{DNML}}}{2n}\right)\right)$. -/
theorem typeIIErrorProb_le_exp_bound_unpenalized
    [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh] {h n : ℕ} (hh : 0 < h) (hn : 0 < n)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    {modelLen : M → ℝ} (hModelNonneg : ∀ m : M, 0 ≤ modelLen m) (pairLen : M → M → ℝ)
    (m₁ : M) (θ₁₁ : Θ₁ m₁) (θ₁₂ : Θ₂ m₁) (m₂ : M) (θ₂₁ : Θ₁ m₂) (θ₂₂ : Θ₂ m₂) (ε : ℝ) :
    typeIIErrorProb h Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε ≤
      Real.exp (-(n : ℝ) *
        (bhattacharyyaDiscrepancy n (unpenalizedDnmlDist Lfull)
            (Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂) -
          (typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε +
            Real.log (unpenalizedDnmlNormSum Lfull)) / (2 * (n : ℝ)))) := by
  refine typeIIErrorProb_le_exp_bound_of_dom hh hn Lfull Lhalf modelLen pairLen
    m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε (unpenalizedDnmlDist_pos Lfull)
    (unpenalizedDnmlNormSum_pos Lfull) fun xz ↦ ?_
  rw [unpenalizedDnmlDist_apply, mul_div_cancel₀ _ (ne_of_gt (unpenalizedDnmlNormSum_pos Lfull))]
  exact Real.exp_le_exp.mpr
    (neg_le_neg (minUnpenalizedDnmlLen_le_minSingleTotalLen Lfull hModelNonneg xz.1 xz.2))

/-- Concrete half-window latent variable model on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ with
two models $m \in \mathrm{Fin}\,2$: parameter $\theta_1 = 0$ is a point mass at $x = m$ and
$\theta_1 = 1$ is uniform on $\mathrm{Fin}\,2$, while the latent distribution is uniform. -/
private noncomputable def iidHalfCounterexampleLVM :
    LatentVariableModel (Fin 2) (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  condDist := fun m θ₁ _ x ↦ if θ₁ = 0 then (if x = m then 1 else 0) else (1 : ℝ) / 2
  latentDist := fun _ _ _ ↦ (1 : ℝ) / 2
  isProbDist_condDist := fun m θ₁ _ ↦ by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ by split_ifs <;> norm_num, ?_⟩
    fin_cases m <;> fin_cases θ₁ <;> simp
  isProbDist_latentDist := fun _ _ ↦ by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩
  mleCond := fun m x _ ↦ if x = m then 0 else 1
  mleLatent := fun _ _ ↦ 0
  le_mleCond := fun m x _ θ₁ ↦ by
    fin_cases m <;> fin_cases x <;> fin_cases θ₁ <;> simp <;> norm_num
  le_mleLatent := fun _ _ _ ↦ le_rfl
  mleCond_pos := fun m x _ ↦ by
    fin_cases m <;> fin_cases x <;> simp
  mleLatent_pos := fun _ _ ↦ by norm_num

/-- Exact i.i.d. 2-sample product full-window latent variable model induced by
`iidHalfCounterexampleLVM`. -/
private noncomputable def iidFullCounterexampleLVM :
    LatentVariableModel (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2)
      (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  condDist := fun m θ₁ z x ↦
    iidHalfCounterexampleLVM.condDist m θ₁ z.1 x.1 *
      iidHalfCounterexampleLVM.condDist m θ₁ z.2 x.2
  latentDist := fun m θ₂ z ↦
    iidHalfCounterexampleLVM.latentDist m θ₂ z.1 *
      iidHalfCounterexampleLVM.latentDist m θ₂ z.2
  isProbDist_condDist := fun m θ₁ z ↦ by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun x ↦ mul_nonneg (iidHalfCounterexampleLVM.condDist_nonneg m θ₁ z.1 x.1)
      (iidHalfCounterexampleLVM.condDist_nonneg m θ₁ z.2 x.2), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, iidHalfCounterexampleLVM.sum_condDist_eq_one, mul_one]
    exact iidHalfCounterexampleLVM.sum_condDist_eq_one m θ₁ z.1
  isProbDist_latentDist := fun m θ₂ ↦ by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun z ↦ mul_nonneg (iidHalfCounterexampleLVM.latentDist_nonneg m θ₂ z.1)
      (iidHalfCounterexampleLVM.latentDist_nonneg m θ₂ z.2), ?_⟩
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, iidHalfCounterexampleLVM.sum_latentDist_eq_one, mul_one]
    exact iidHalfCounterexampleLVM.sum_latentDist_eq_one m θ₂
  mleCond := fun m x _ ↦ if x = (m, m) then 0 else 1
  mleLatent := fun _ _ ↦ 0
  le_mleCond := fun m x _ θ₁ ↦ by
    rcases x with ⟨x₁, x₂⟩
    fin_cases m <;> fin_cases x₁ <;> fin_cases x₂ <;> fin_cases θ₁ <;>
      dsimp [iidHalfCounterexampleLVM] <;> simp <;> norm_num
  le_mleLatent := fun _ _ _ ↦ le_rfl
  mleCond_pos := fun m x _ ↦ by
    rcases x with ⟨x₁, x₂⟩
    fin_cases m <;> fin_cases x₁ <;> fin_cases x₂ <;>
      dsimp [iidHalfCounterexampleLVM] <;> simp
  mleLatent_pos := fun _ _ ↦ by
    dsimp [iidHalfCounterexampleLVM]; norm_num

private lemma iidHalfCounterexampleLVM_condParamComplexity (m z : Fin 2) :
    iidHalfCounterexampleLVM.condParamComplexity m z = 3 / 2 := by
  rw [LatentVariableModel.condParamComplexity_def]
  fin_cases m <;> simp [iidHalfCounterexampleLVM, Fin.sum_univ_two] <;> norm_num

private lemma iidHalfCounterexampleLVM_latentParamComplexity (m : Fin 2) :
    iidHalfCounterexampleLVM.latentParamComplexity m = 1 :=
  iidHalfCounterexampleLVM.sum_latentDist_eq_one m 0

private lemma iidHalfCounterexampleLVM_totalParamComplexity (m : Fin 2) :
    iidHalfCounterexampleLVM.totalParamComplexity m = 3 / 2 := by
  rw [LatentVariableModel.totalParamComplexity_def, LatentVariableModel.maxCondParamComplexity_def]
  simp [iidHalfCounterexampleLVM_condParamComplexity,
    iidHalfCounterexampleLVM_latentParamComplexity]

private lemma iidHalfCounterexampleLVM_dnmlDist (m x z : Fin 2) :
    iidHalfCounterexampleLVM.dnmlDist m (x, z) = if x = m then (1 : ℝ) / 3 else 1 / 6 := by
  rw [LatentVariableModel.dnmlDist_mk, LatentVariableModel.condNmlDist_apply,
    LatentVariableModel.latentNmlDist_apply, iidHalfCounterexampleLVM_condParamComplexity,
    iidHalfCounterexampleLVM_latentParamComplexity]
  fin_cases m <;> fin_cases x <;> dsimp [iidHalfCounterexampleLVM] <;> simp <;> norm_num

private lemma iidHalfCounterexampleLVM_dnmlCodeLength (m x z : Fin 2) :
    iidHalfCounterexampleLVM.dnmlCodeLength m x z =
      if x = m then Real.log 3 else Real.log 6 := by
  rw [iidHalfCounterexampleLVM.dnmlCodeLength_eq_neg_log_dnmlDist,
    iidHalfCounterexampleLVM_dnmlDist]
  split_ifs
  · rw [one_div, Real.log_inv, neg_neg]
  · rw [one_div, Real.log_inv, neg_neg]

private lemma iidFullCounterexampleLVM_condParamComplexity (m : Fin 2) (z : Fin 2 × Fin 2) :
    iidFullCounterexampleLVM.condParamComplexity m z = 7 / 4 := by
  rw [LatentVariableModel.condParamComplexity_def, Fintype.sum_prod_type]
  fin_cases m <;> simp [iidFullCounterexampleLVM, iidHalfCounterexampleLVM, Fin.sum_univ_two] <;>
    norm_num

private lemma iidFullCounterexampleLVM_latentParamComplexity (m : Fin 2) :
    iidFullCounterexampleLVM.latentParamComplexity m = 1 :=
  iidFullCounterexampleLVM.sum_latentDist_eq_one m 0

private lemma iidFullCounterexampleLVM_dnmlDist (m : Fin 2)
    (xz : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :
    iidFullCounterexampleLVM.dnmlDist m xz =
      if xz.1 = (m, m) then (1 : ℝ) / 7 else 1 / 28 := by
  rcases xz with ⟨⟨x₁, x₂⟩, z⟩
  rw [LatentVariableModel.dnmlDist_mk, LatentVariableModel.condNmlDist_apply,
    LatentVariableModel.latentNmlDist_apply, iidFullCounterexampleLVM_condParamComplexity,
    iidFullCounterexampleLVM_latentParamComplexity]
  fin_cases m <;> fin_cases x₁ <;> fin_cases x₂ <;>
    dsimp [iidFullCounterexampleLVM, iidHalfCounterexampleLVM] <;> simp <;> norm_num

private lemma iidFullCounterexampleLVM_dnmlCodeLength (m : Fin 2)
    (x : Fin 2 × Fin 2) (z : Fin 2 × Fin 2) :
    iidFullCounterexampleLVM.dnmlCodeLength m x z =
      if x = (m, m) then Real.log 7 else Real.log 28 := by
  rw [iidFullCounterexampleLVM.dnmlCodeLength_eq_neg_log_dnmlDist,
    iidFullCounterexampleLVM_dnmlDist]
  split_ifs
  · rw [one_div, Real.log_inv, neg_neg]
  · rw [one_div, Real.log_inv, neg_neg]

private lemma iidFullCounterexampleLVM_exp_neg_minUnpenalized
    (x : Fin 2 × Fin 2) (z : Fin 2 × Fin 2) :
    Real.exp (-minUnpenalizedDnmlLen iidFullCounterexampleLVM x z) =
      if x = (0, 0) ∨ x = (1, 1) then (1 : ℝ) / 7 else 1 / 28 := by
  have hmin : minUnpenalizedDnmlLen iidFullCounterexampleLVM x z =
      if x = (0, 0) ∨ x = (1, 1) then Real.log 7 else Real.log 28 := by
    have hlog7_le : Real.log 7 ≤ Real.log 28 := Real.log_le_log (by norm_num) (by norm_num)
    apply le_antisymm
    · split_ifs with h
      · rcases h with rfl | rfl
        · simpa [iidFullCounterexampleLVM_dnmlCodeLength] using
            minUnpenalizedDnmlLen_le iidFullCounterexampleLVM (0, 0) z 0
        · simpa [iidFullCounterexampleLVM_dnmlCodeLength] using
            minUnpenalizedDnmlLen_le iidFullCounterexampleLVM (1, 1) z 1
      · have hle := minUnpenalizedDnmlLen_le iidFullCounterexampleLVM x z 0
        rw [iidFullCounterexampleLVM_dnmlCodeLength] at hle
        have hx0 : x ≠ (0, 0) := fun h0 ↦ h (Or.inl h0)
        simpa [hx0] using hle
    · rw [minUnpenalizedDnmlLen_def, le_minSingleTotalLen_iff]
      intro m
      rw [add_zero, iidFullCounterexampleLVM_dnmlCodeLength]
      rcases x with ⟨x₁, x₂⟩
      fin_cases m <;> fin_cases x₁ <;> fin_cases x₂ <;> simp [hlog7_le]
  rw [hmin]
  split_ifs
  · rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  · rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

private lemma iidFullCounterexampleLVM_unpenalizedDnmlNormSum :
    unpenalizedDnmlNormSum iidFullCounterexampleLVM = 10 / 7 := by
  rw [unpenalizedDnmlNormSum_def]
  simp_rw [iidFullCounterexampleLVM_exp_neg_minUnpenalized]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp; norm_num

/-- Counterexample showing that if $f_{\mathrm{NML}}$ in Theorem 4.1 (`eq:type2`) is defined
using the unpenalized minimum DNML code-length $\min_M L_{\mathrm{DNML}}(x, z; M)$ without $+ L(M)$
in the exponent (and without $+\log Z_{\mathrm{DNML}}$ in $\ell$), the literal right-hand side of
(`eq:type2`) can be strictly smaller than the Type II error probability $\delta_2$, even under
all standing hypotheses of the paper ($h > 0$, $n > 0$, $\epsilon > 0$, $M_1^\ast \neq M_2^\ast$,
exact i.i.d. $2h$-window product coupling of `Lfull` and `Lhalf`, and Kraft's inequality for both
$L(M)$ and $L(M_1, M_2)$). -/
theorem exists_counterexample_typeII_unpenalized_without_modelLen :
    ∃ (Lfull : LatentVariableModel (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2)
        (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (Lhalf : LatentVariableModel (Fin 2) (Fin 2) (Fin 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2))
      (h n : ℕ) (modelLen : Fin 2 → ℝ) (pairLen : Fin 2 → Fin 2 → ℝ)
      (m₁ m₂ : Fin 2) (θ₁₁ θ₁₂ θ₂₁ θ₂₂ : Fin 2) (ε : ℝ),
      0 < h ∧ 0 < n ∧ 0 < ε ∧ m₁ ≠ m₂ ∧
      (∀ m θ₁ z x, Lfull.condDist m θ₁ z x =
        Lhalf.condDist m θ₁ z.1 x.1 * Lhalf.condDist m θ₁ z.2 x.2) ∧
      (∀ m θ₂ z, Lfull.latentDist m θ₂ z =
        Lhalf.latentDist m θ₂ z.1 * Lhalf.latentDist m θ₂ z.2) ∧
      IsKraftCodeLength modelLen ∧
      IsKraftCodeLength (fun p : Fin 2 × Fin 2 ↦ pairLen p.1 p.2) ∧
      Real.exp (-(n : ℝ) *
        (bhattacharyyaDiscrepancy n (unpenalizedDnmlDist Lfull)
            (Lhalf.altJointDist m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂) -
          typeIIPenaltyTerm h Lhalf pairLen m₁ m₂ ε / (2 * (n : ℝ)))) <
        typeIIErrorProb h Lfull Lhalf modelLen pairLen m₁ θ₁₁ θ₁₂ m₂ θ₂₁ θ₂₂ ε := by
  let Lfull := iidFullCounterexampleLVM
  let Lhalf := iidHalfCounterexampleLVM
  let modelLen : Fin 2 → ℝ := fun m ↦ if m = 0 then Real.log (4 / 3) else Real.log 4
  let pairLen : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ Real.log (Fintype.card (Fin 2 × Fin 2))
  let ε : ℝ := (1 / 2 : ℝ) * Real.log (28 / 27)
  have hML0 : modelLen 0 = Real.log (4 / 3) := rfl
  have hML1 : modelLen 1 = Real.log 4 := rfl
  have hε_pos : 0 < ε := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨Lfull, Lhalf, 1, 1, modelLen, pairLen, 0, 1, 0, 0, 0, 0, ε,
    Nat.one_pos, Nat.one_pos, hε_pos, by decide,
    fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    ?_, isKraftCodeLength_const_log_card (Fin 2 × Fin 2), ?_⟩
  · rw [isKraftCodeLength_iff]
    refine ⟨fun m ↦ ?_, ?_⟩
    · fin_cases m
      · exact Real.log_nonneg (by norm_num)
      · exact Real.log_nonneg (by norm_num)
    · rw [Fin.sum_univ_two, hML0, hML1, Real.exp_neg, Real.exp_neg,
        Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
      norm_num
  · have hpairLen : ∀ m₁ m₂ : Fin 2, pairLen m₁ m₂ = Real.log 4 := by
      intro _ _
      have hcard : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by simp
      change Real.log (Fintype.card (Fin 2 × Fin 2) : ℝ) = Real.log 4
      rw [hcard]
    have halt : ∀ xz : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        Lhalf.altJointDist 0 0 0 1 0 0 xz = if xz.1 = (0, 1) then (1 : ℝ) / 4 else 0 := by
      intro ⟨⟨x₁, x₂⟩, _⟩
      fin_cases x₁ <;> fin_cases x₂
      · simp [Lhalf, iidHalfCounterexampleLVM]
      · simp [Lhalf, iidHalfCounterexampleLVM]; norm_num
      · simp [Lhalf, iidHalfCounterexampleLVM]
      · simp [Lhalf, iidHalfCounterexampleLVM]
    have hminSingle : ∀ z : Fin 2 × Fin 2,
        minSingleTotalLen (fun x' z' m ↦ Lfull.dnmlCodeLength m x' z') modelLen (0, 1) z =
          Real.log 28 + Real.log (4 / 3) := by
      intro z
      apply le_antisymm
      · have h := minSingleTotalLen_le (fun x' z' m ↦ Lfull.dnmlCodeLength m x' z')
          modelLen (0, 1) z 0
        simpa [Lfull, iidFullCounterexampleLVM_dnmlCodeLength, modelLen] using h
      · rw [le_minSingleTotalLen_iff]
        intro m
        rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) m with rfl | rfl
        · dsimp only [Lfull]
          rw [iidFullCounterexampleLVM_dnmlCodeLength, hML0]
          have hne : ((0 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
          simp only [eq_false hne, ↓reduceIte, le_refl]
        · dsimp only [Lfull]
          rw [iidFullCounterexampleLVM_dnmlCodeLength, hML1]
          have hne : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 1) := by decide
          simp only [eq_false hne, ↓reduceIte]
          linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4 / 3)
            (by norm_num : (4 / 3 : ℝ) ≤ 4)]
    have hminPair : ∀ z₁ z₂ : Fin 2,
        minPairTotalLen (fun x' z' m ↦ Lhalf.dnmlCodeLength m x' z') pairLen 0 1 z₁ z₂ =
          Real.log 3 + Real.log 3 + Real.log 4 := by
      intro z₁ z₂
      have hlog3_le : Real.log 3 ≤ Real.log 6 := Real.log_le_log (by norm_num) (by norm_num)
      apply le_antisymm
      · have h := minPairTotalLen_le (fun x' z' m ↦ Lhalf.dnmlCodeLength m x' z')
          pairLen 0 1 z₁ z₂ 0 1
        simpa [Lhalf, iidHalfCounterexampleLVM_dnmlCodeLength, hpairLen] using h
      · rw [le_minPairTotalLen_iff]
        intro m₁ m₂
        rw [hpairLen m₁ m₂]
        fin_cases m₁ <;> fin_cases m₂ <;>
          simp [Lhalf, iidHalfCounterexampleLVM_dnmlCodeLength] <;> linarith
    have hstat : ∀ z₁ z₂ : Fin 2,
        dnmlChangeStat 1 Lfull Lhalf modelLen pairLen 0 1 z₁ z₂ = ε := by
      intro z₁ z₂
      rw [dnmlChangeStat_def, hminSingle (z₁, z₂), hminPair z₁ z₂]
      dsimp [ε]
      have hlog : Real.log 28 + Real.log (4 / 3) - (Real.log 3 + Real.log 3 + Real.log 4) =
          Real.log (28 / 27) := by
        rw [← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_div (by norm_num) (by norm_num)]
        congr 1; norm_num
      push_cast
      linarith
    have hδ₂ : typeIIErrorProb 1 Lfull Lhalf modelLen pairLen 0 0 0 1 0 0 ε = 1 := by
      rw [typeIIErrorProb_def]
      have hterm : ∀ xz : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
          (if ¬ mdlTest (dnmlChangeStat 1 Lfull Lhalf modelLen pairLen
              xz.1.1 xz.1.2 xz.2.1 xz.2.2) ε
            then Lhalf.altJointDist 0 0 0 1 0 0 xz else 0) =
            if xz.1 = (0, 1) then (1 : ℝ) / 4 else 0 := by
        intro ⟨⟨x₁, x₂⟩, ⟨z₁, z₂⟩⟩
        rw [halt ((x₁, x₂), (z₁, z₂))]
        by_cases hx : (x₁, x₂) = (0, 1)
        · rcases Prod.mk.inj hx with ⟨rfl, rfl⟩
          simp [hstat z₁ z₂, mdlTest_iff]
        · simp [hx]
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp; norm_num
    have hdist01 : ∀ z : Fin 2 × Fin 2, unpenalizedDnmlDist Lfull ((0, 1), z) = 1 / 40 := by
      intro z
      rw [unpenalizedDnmlDist_apply, iidFullCounterexampleLVM_exp_neg_minUnpenalized,
        iidFullCounterexampleLVM_unpenalizedDnmlNormSum]
      have hne : ¬ (((0 : Fin 2), (1 : Fin 2)) = (0, 0) ∨ ((0 : Fin 2), (1 : Fin 2)) = (1, 1)) := by
        decide
      simp only [eq_false hne, ↓reduceIte]
      norm_num
    have hB :
        bhattacharyyaCoeff (unpenalizedDnmlDist Lfull) (Lhalf.altJointDist 0 0 0 1 0 0) =
          4 * ((1 : ℝ) / 160) ^ ((1 : ℝ) / 2) := by
      rw [bhattacharyyaCoeff_def]
      have hterm : ∀ xz : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
          (unpenalizedDnmlDist Lfull xz * Lhalf.altJointDist 0 0 0 1 0 0 xz) ^ ((1 : ℝ) / 2) =
            if xz.1 = (0, 1) then ((1 : ℝ) / 160) ^ ((1 : ℝ) / 2) else 0 := by
        intro ⟨x, z⟩
        rw [halt (x, z)]
        dsimp only
        by_cases hx : x = (0, 1)
        · subst hx
          simp only [↓reduceIte, hdist01 z]
          congr 1; norm_num
        · simp only [eq_false hx, ↓reduceIte, mul_zero]
          exact Real.zero_rpow (by norm_num)
      simp_rw [hterm]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      simp; ring
    have hlogB :
        Real.log (bhattacharyyaCoeff (unpenalizedDnmlDist Lfull)
            (Lhalf.altJointDist 0 0 0 1 0 0)) =
          (1 / 2 : ℝ) * Real.log (1 / 10) := by
      rw [hB, Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)),
        Real.log_rpow (by norm_num)]
      have hlog4 : Real.log (4 : ℝ) = (1 / 2 : ℝ) * Real.log 16 := by
        rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        push_cast; ring
      rw [hlog4, ← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
      congr 2; norm_num
    have hℓ : typeIIPenaltyTerm 1 Lhalf pairLen 0 1 ε = Real.log (28 / 3) := by
      rw [typeIIPenaltyTerm_def]
      dsimp only [Lhalf, ε]
      rw [iidHalfCounterexampleLVM_totalParamComplexity 0,
        iidHalfCounterexampleLVM_totalParamComplexity 1, hpairLen 0 1]
      push_cast
      rw [show 2 * (1 : ℝ) * (1 / 2 * Real.log (28 / 27)) = Real.log (28 / 27) by ring,
        ← Real.log_mul (by norm_num) (by norm_num),
        ← Real.log_mul (by norm_num) (by norm_num)]
      congr 1; norm_num
    rw [hδ₂, bhattacharyyaDiscrepancy_def, hlogB, hℓ, Real.exp_lt_one_iff]
    have hexp :
        -((1 : ℕ) : ℝ) *
          (-(1 / ((1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * Real.log (1 / 10)) -
            Real.log (28 / 3) / (2 * ((1 : ℕ) : ℝ))) =
        (1 / 2 : ℝ) * Real.log (14 / 15) := by
      push_cast
      have hmul : Real.log (1 / 10 : ℝ) + Real.log (28 / 3 : ℝ) = Real.log (14 / 15 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        congr 1; norm_num
      linarith
    rw [hexp]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

end TypeIIErrorBound

end Papers.arxiv_2011_09465
