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

public import Papers.arxiv_2011_09465.ReliableAlarms

/-!
# Model-Change Threshold Selection and Confidence Guarantees

This module formalizes Section 4.2 of Shintaro Fukushima and Kenji Yamanishi,
*Detecting Hierarchical Changes in Latent Variable Models* (`arXiv:2011.09465v1`), in Lean with
standard axioms:

- Literal threshold formula from Section 4.2 (`eq:threshold_inequality_for_model`):
  $\frac{\log C(M_0^*) + \log L(M_0^*) - \log \delta}{2h}$ (`paperLiteralModelThreshold`,
  `estimatedPaperLiteralModelThreshold`).
- Sharp repaired threshold formula obtained by inverting the Type I error upper bound (`eq:type1`):
  $\frac{\log C(M_0^*) + L(M_0^*) - \log \delta}{2h}$ (`repairedModelThreshold`,
  `estimatedRepairedModelThreshold`).
- Necessary and sufficient threshold equivalence
  (`repairedModelThreshold_le_iff_typeIErrorUpperBound_le`) and Type I confidence guarantee
  (`typeIErrorProb_le_of_repairedModelThreshold`).
- Explicit counterexample (`exists_counterexample_paperLiteralModelThreshold`) showing that
  choosing $\epsilon$ at `paperLiteralModelThreshold` can violate $\delta_1 \le \delta$ under all
  standing assumptions.

## Main declarations

- `Papers.arxiv_2011_09465.paperLiteralModelThreshold`,
  `Papers.arxiv_2011_09465.repairedModelThreshold`.
- `Papers.arxiv_2011_09465.estimatedPaperLiteralModelThreshold`,
  `Papers.arxiv_2011_09465.estimatedRepairedModelThreshold`.
- `Papers.arxiv_2011_09465.repairedModelThreshold_le_iff_typeIErrorUpperBound_le`,
  `Papers.arxiv_2011_09465.typeIErrorProb_le_of_repairedModelThreshold`.
- `Papers.arxiv_2011_09465.exists_counterexample_paperLiteralModelThreshold`.

## Source correspondence

- `4_Theory_for_Making_Reliable_Alarms.tex`:
  Section 4.2 (`eq:threshold_inequality_for_model`, lines 198--241).

## Formalization notes

In `arXiv:2011.09465v1`, Section 4.2 (`eq:threshold_inequality_for_model`) writes
$+\log L(M_0^*)$ instead of $+L(M_0^*)$; with $+L(M_0^*)$ (`repairedModelThreshold`), the bound
guarantees $\delta_1 \le \delta$ (`typeIErrorProb_le_of_repairedModelThreshold`), whereas
$+\log L(M_0^*)$ can violate $\delta_1 \le \delta$
(`exists_counterexample_paperLiteralModelThreshold`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2011_09465

/-! ### Section 4.2: Choosing Threshold Parameters and Confidence Guarantees -/

section ThresholdSelection

variable {Xh Zh : Type*} [Fintype Xh] [Fintype Zh] {M : Type*} {Θ₁ Θ₂ : M → Type*}

/-- The literal threshold formula from Section 4.2 (`eq:threshold_inequality_for_model`):
$\frac{\log C(M_0^*) + \log L(M_0^*) - \log \delta}{2h}$. -/
noncomputable def paperLiteralModelThreshold [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) (δ : ℝ) : ℝ :=
  (Real.log (Lfull.totalParamComplexity m₀) + Real.log (modelLen m₀) - Real.log δ) / (2 * (h : ℝ))

/-- Unfolding formula for `paperLiteralModelThreshold`. -/
lemma paperLiteralModelThreshold_def [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) (δ : ℝ) :
    paperLiteralModelThreshold h Lfull modelLen m₀ δ =
      (Real.log (Lfull.totalParamComplexity m₀) + Real.log (modelLen m₀) - Real.log δ) /
        (2 * (h : ℝ)) := rfl

/-- The sharp repaired threshold formula obtained by inverting the Type I error upper bound
(`eq:type1`): $\frac{\log C(M_0^*) + L(M_0^*) - \log \delta}{2h}$. -/
noncomputable def repairedModelThreshold [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) (δ : ℝ) : ℝ :=
  (Real.log (Lfull.totalParamComplexity m₀) + modelLen m₀ - Real.log δ) / (2 * (h : ℝ))

/-- Unfolding formula for `repairedModelThreshold`. -/
lemma repairedModelThreshold_def [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) (δ : ℝ) :
    repairedModelThreshold h Lfull modelLen m₀ δ =
      (Real.log (Lfull.totalParamComplexity m₀) + modelLen m₀ - Real.log δ) / (2 * (h : ℝ)) := rfl

/-- Plug-in literal threshold substituting the DNML model estimator $\hat{M}_t$ for the unknown true
null model $M_0^*$ (Section 4.2, lines 236--241). -/
noncomputable def estimatedPaperLiteralModelThreshold [Fintype M] [Nonempty M] [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (x : Xh × Xh) (z : Zh × Zh) (δ : ℝ) : ℝ :=
  paperLiteralModelThreshold h Lfull modelLen (Lfull.dnmlModelEstimator modelLen x z) δ

/-- Unfolding formula for `estimatedPaperLiteralModelThreshold`. -/
lemma estimatedPaperLiteralModelThreshold_def [Fintype M] [Nonempty M] [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (x : Xh × Xh) (z : Zh × Zh) (δ : ℝ) :
    estimatedPaperLiteralModelThreshold h Lfull modelLen x z δ =
      paperLiteralModelThreshold h Lfull modelLen (Lfull.dnmlModelEstimator modelLen x z) δ := rfl

/-- Plug-in repaired threshold substituting the DNML model estimator $\hat{M}_t$ for the unknown
true null model $M_0^*$. -/
noncomputable def estimatedRepairedModelThreshold [Fintype M] [Nonempty M] [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (x : Xh × Xh) (z : Zh × Zh) (δ : ℝ) : ℝ :=
  repairedModelThreshold h Lfull modelLen (Lfull.dnmlModelEstimator modelLen x z) δ

/-- Unfolding formula for `estimatedRepairedModelThreshold`. -/
lemma estimatedRepairedModelThreshold_def [Fintype M] [Nonempty M] [Nonempty Zh]
    (h : ℕ) (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (x : Xh × Xh) (z : Zh × Zh) (δ : ℝ) :
    estimatedRepairedModelThreshold h Lfull modelLen x z δ =
      repairedModelThreshold h Lfull modelLen (Lfull.dnmlModelEstimator modelLen x z) δ := rfl

/-- Exact equivalence: for $h > 0$ and $\delta > 0$, the threshold $\epsilon$ satisfies
$\epsilon \ge \frac{\log C(M_0^*) + L(M_0^*) - \log \delta}{2h}$ if and only if the Type I error
upper bound in (`eq:type1`) is at most $\delta$. -/
theorem repairedModelThreshold_le_iff_typeIErrorUpperBound_le [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) :
    repairedModelThreshold h Lfull modelLen m₀ δ ≤ ε ↔
      typeIErrorUpperBound h Lfull modelLen m₀ ε ≤ δ := by
  have hh2 : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  have hh2_ne : 2 * (h : ℝ) ≠ 0 := ne_of_gt hh2
  rw [repairedModelThreshold_def, typeIErrorUpperBound_def, div_le_iff₀ hh2,
    ← Real.exp_log hδ, Real.exp_le_exp, Real.exp_log hδ]
  have halg :
      -2 * (h : ℝ) *
        (ε - (Real.log (Lfull.totalParamComplexity m₀) + modelLen m₀) / (2 * (h : ℝ))) =
      Real.log (Lfull.totalParamComplexity m₀) + modelLen m₀ - ε * (2 * (h : ℝ)) := by
    field_simp [hh2_ne]; ring
  rw [halg]; constructor <;> intro h1 <;> linarith

/-- Evaluating `typeIErrorUpperBound` at `repairedModelThreshold` yields $\delta$ exactly. -/
lemma typeIErrorUpperBound_repairedModelThreshold [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) {δ : ℝ} (hδ : 0 < δ) :
    typeIErrorUpperBound h Lfull modelLen m₀
      (repairedModelThreshold h Lfull modelLen m₀ δ) = δ := by
  have hh2_ne : 2 * (h : ℝ) ≠ 0 := by positivity
  rw [typeIErrorUpperBound_def, repairedModelThreshold_def]
  have halg :
      -2 * (h : ℝ) *
        ((Real.log (Lfull.totalParamComplexity m₀) + modelLen m₀ - Real.log δ) / (2 * (h : ℝ)) -
          (Real.log (Lfull.totalParamComplexity m₀) + modelLen m₀) / (2 * (h : ℝ))) =
      Real.log δ := by field_simp [hh2_ne]; ring
  rw [halg, Real.exp_log hδ]

/-- If $\epsilon \ge \mathrm{repairedModelThreshold}$, then `typeIErrorUpperBound` is at most
$\delta$. -/
theorem typeIErrorUpperBound_le_of_repairedModelThreshold [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (modelLen : M → ℝ) (m₀ : M) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ}
    (hε : repairedModelThreshold h Lfull modelLen m₀ δ ≤ ε) :
    typeIErrorUpperBound h Lfull modelLen m₀ ε ≤ δ :=
  (repairedModelThreshold_le_iff_typeIErrorUpperBound_le hh Lfull modelLen m₀ hδ ε).mp hε

/-- Sharp repaired threshold guarantee: for $h > 0$, $\delta > 0$, any model-pair code-length
`pairLen` satisfying Kraft's inequality, and any threshold
$\epsilon \ge \frac{\log C(M_0^*) + L(M_0^*) - \log \delta}{2h}$, the Type I error probability
satisfies $\delta_1 \le \delta$. -/
theorem typeIErrorProb_le_of_repairedModelThreshold
    [Fintype M] [Nonempty M] [Nonempty Xh] [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    (Lhalf : LatentVariableModel Xh Zh M Θ₁ Θ₂)
    (modelLen : M → ℝ) {pairLen : M → M → ℝ}
    (hPairKraft : IsKraftCodeLength (fun p : M × M ↦ pairLen p.1 p.2))
    (m₀ : M) (θ₀₁ : Θ₁ m₀) (θ₀₂ : Θ₂ m₀) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ}
    (hε : repairedModelThreshold h Lfull modelLen m₀ δ ≤ ε) :
    typeIErrorProb h Lfull Lhalf modelLen pairLen m₀ θ₀₁ θ₀₂ ε ≤ δ :=
  le_trans (typeIErrorProb_le_typeIErrorUpperBound hh Lfull Lhalf modelLen hPairKraft m₀ θ₀₁ θ₀₂ ε)
    (typeIErrorUpperBound_le_of_repairedModelThreshold hh Lfull modelLen m₀ hδ hε)

/-- For every $h > 0$ and $L(M_0^*) > 0$, `paperLiteralModelThreshold` is strictly smaller than
`repairedModelThreshold`. -/
lemma paperLiteralModelThreshold_lt_repairedModelThreshold [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    {modelLen : M → ℝ} {m₀ : M} (hL : 0 < modelLen m₀) (δ : ℝ) :
    paperLiteralModelThreshold h Lfull modelLen m₀ δ <
      repairedModelThreshold h Lfull modelLen m₀ δ := by
  have hh2 : (0 : ℝ) < 2 * (h : ℝ) := by positivity
  rw [paperLiteralModelThreshold_def, repairedModelThreshold_def, div_lt_div_iff_of_pos_right hh2]
  linarith [Real.log_le_sub_one_of_pos hL]

/-- For every $h > 0$, $\delta > 0$, and $L(M_0^*) > 0$, evaluating `typeIErrorUpperBound` at
`paperLiteralModelThreshold` yields a value strictly greater than $\delta$. -/
theorem lt_typeIErrorUpperBound_paperLiteralModelThreshold [Nonempty Zh] {h : ℕ} (hh : 0 < h)
    (Lfull : LatentVariableModel (Xh × Xh) (Zh × Zh) M Θ₁ Θ₂)
    {modelLen : M → ℝ} {m₀ : M} (hL : 0 < modelLen m₀) {δ : ℝ} (hδ : 0 < δ) :
    δ < typeIErrorUpperBound h Lfull modelLen m₀
      (paperLiteralModelThreshold h Lfull modelLen m₀ δ) := by
  by_contra! hle
  have h1 :=
    (repairedModelThreshold_le_iff_typeIErrorUpperBound_le hh Lfull modelLen m₀ hδ
      (paperLiteralModelThreshold h Lfull modelLen m₀ δ)).mpr hle
  linarith [paperLiteralModelThreshold_lt_repairedModelThreshold hh Lfull hL δ]

/-- Uniform latent variable model on a nonempty finite observation domain $X$ and latent domain $Z$
with $C(m) = 1$ and $L_{\mathrm{DNML}}(x, z; m) = \log(|X| \cdot |Z|)$. -/
private noncomputable def uniformConstLVM (X Z M : Type*) [Fintype X] [Fintype Z]
    [Nonempty X] [Nonempty Z] :
    LatentVariableModel X Z M (fun _ ↦ Unit) (fun _ ↦ Unit) where
  condDist := fun _ _ _ _ ↦ 1 / (Fintype.card X : ℝ)
  latentDist := fun _ _ _ ↦ 1 / (Fintype.card Z : ℝ)
  isProbDist_condDist := fun _ _ _ ↦ by
    have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    exact ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun _ ↦ by positivity, by simp [div_eq_inv_mul, ne_of_gt hX]⟩
  isProbDist_latentDist := fun _ _ ↦ by
    have hZ : (0 : ℝ) < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
    exact ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun _ ↦ by positivity, by simp [div_eq_inv_mul, ne_of_gt hZ]⟩
  mleCond := fun _ _ _ ↦ ()
  mleLatent := fun _ _ ↦ ()
  le_mleCond := fun _ _ _ _ ↦ le_rfl
  le_mleLatent := fun _ _ _ ↦ le_rfl
  mleCond_pos := fun _ _ _ ↦ by
    have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity
  mleLatent_pos := fun _ _ ↦ by
    have hZ : (0 : ℝ) < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
    positivity

private lemma uniformConstLVM_totalParamComplexity (X Z M : Type*) [Fintype X] [Fintype Z]
    [Nonempty X] [Nonempty Z] (m : M) :
    (uniformConstLVM X Z M).totalParamComplexity m = 1 := by
  have hcond : ∀ z : Z, (uniformConstLVM X Z M).condParamComplexity m z = 1 :=
    fun z ↦ (uniformConstLVM X Z M).sum_condDist_eq_one m () z
  have hlat : (uniformConstLVM X Z M).latentParamComplexity m = 1 :=
    (uniformConstLVM X Z M).sum_latentDist_eq_one m ()
  rw [LatentVariableModel.totalParamComplexity_def, LatentVariableModel.maxCondParamComplexity_def]
  simp [hcond, hlat]

private lemma uniformConstLVM_dnmlCodeLength (X Z M : Type*) [Fintype X] [Fintype Z]
    [Nonempty X] [Nonempty Z] (m : M) (x : X) (z : Z) :
    (uniformConstLVM X Z M).dnmlCodeLength m x z =
      Real.log (Fintype.card X) + Real.log (Fintype.card Z) := by
  have hcond : (uniformConstLVM X Z M).condParamComplexity m z = 1 :=
    (uniformConstLVM X Z M).sum_condDist_eq_one m () z
  have hlat : (uniformConstLVM X Z M).latentParamComplexity m = 1 :=
    (uniformConstLVM X Z M).sum_latentDist_eq_one m ()
  rw [LatentVariableModel.dnmlCodeLength_def, LatentVariableModel.condNmlCodeLength_def,
    LatentVariableModel.latentNmlCodeLength_def, hcond, hlat, Real.log_one, add_zero, add_zero]
  simp [uniformConstLVM]

/-- Counterexample demonstrating that choosing the threshold $\epsilon$ equal to
`paperLiteralModelThreshold` (as specified in Section 4.2, Eq. `eq:threshold_inequality_for_model`
and line 241) fails to bound both `typeIErrorUpperBound` and the actual Type I error probability
$\delta_1$ (`typeIErrorProb`) by $\delta$, even when all standing paper assumptions hold ($h > 0$,
$0 < \delta < 1$, `IsKraftCodeLength modelLen`, `IsKraftCodeLength pairLen`, and
$0 < L(M_0^*)$). -/
theorem exists_counterexample_paperLiteralModelThreshold :
    ∃ (Lfull : LatentVariableModel (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2)
        (fun _ ↦ Unit) (fun _ ↦ Unit))
      (Lhalf : LatentVariableModel (Fin 2) (Fin 2) (Fin 2)
        (fun _ ↦ Unit) (fun _ ↦ Unit))
      (h : ℕ) (modelLen : Fin 2 → ℝ) (pairLen : Fin 2 → Fin 2 → ℝ)
      (m₀ : Fin 2) (θ₀₁ θ₀₂ : Unit) (δ : ℝ),
      0 < h ∧ 0 < δ ∧ δ < 1 ∧ 0 < modelLen m₀ ∧
      IsKraftCodeLength modelLen ∧
      IsKraftCodeLength (fun p : Fin 2 × Fin 2 ↦ pairLen p.1 p.2) ∧
      δ < typeIErrorUpperBound h Lfull modelLen m₀
        (paperLiteralModelThreshold h Lfull modelLen m₀ δ) ∧
      δ < typeIErrorProb h Lfull Lhalf modelLen pairLen m₀ θ₀₁ θ₀₂
        (paperLiteralModelThreshold h Lfull modelLen m₀ δ) := by
  let Lfull := uniformConstLVM (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2)
  let Lhalf := uniformConstLVM (Fin 2) (Fin 2) (Fin 2)
  let modelLen : Fin 2 → ℝ := fun _ ↦ Real.exp 3
  let pairLen : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
  let δ : ℝ := Real.exp (-1)
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h := mul_le_mul hexp1 hexp1 (by norm_num) (le_of_lt (Real.exp_pos 1))
    rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at h; linarith
  have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
    have h := mul_le_mul hexp2 hexp1 (by norm_num) (le_of_lt (Real.exp_pos 2))
    rw [← Real.exp_add, show (2 : ℝ) + 1 = 3 by norm_num] at h; linarith
  have hexp_neg2 : Real.exp (-2) ≤ (1 : ℝ) / 4 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]; linarith
  refine ⟨Lfull, Lhalf, 1, modelLen, pairLen, 0, (), (), δ,
    Nat.one_pos, Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num),
    Real.exp_pos 3, ?_, ?_, ?_, ?_⟩
  · rw [isKraftCodeLength_iff]
    refine ⟨fun _ ↦ le_of_lt (Real.exp_pos 3), ?_⟩
    have hle : Real.exp (-Real.exp 3) ≤ (1 : ℝ) / 4 :=
      le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_neg2
    rw [Fin.sum_univ_two]; dsimp [modelLen]; linarith
  · rw [isKraftCodeLength_iff]
    refine ⟨fun _ ↦ by norm_num, ?_⟩
    rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_two, pairLen]; linarith
  · exact lt_typeIErrorUpperBound_paperLiteralModelThreshold
      Nat.one_pos Lfull (Real.exp_pos 3) (Real.exp_pos (-1))
  · have hε : paperLiteralModelThreshold 1 Lfull modelLen 0 δ = 2 := by
      rw [paperLiteralModelThreshold_def,
        uniformConstLVM_totalParamComplexity (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2) 0]
      dsimp [modelLen, δ]
      rw [Real.log_one, Real.log_exp 3, Real.log_exp (-1)]; norm_num
    have hfull_len : ∀ m x z, Lfull.dnmlCodeLength m x z = Real.log 16 := by
      intro m x z
      rw [uniformConstLVM_dnmlCodeLength (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Fin 2) m x z]
      have hcard : (Fintype.card (Fin 2 × Fin 2) : ℝ) = 4 := by simp
      rw [hcard, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hhalf_len : ∀ m x z, Lhalf.dnmlCodeLength m x z = Real.log 4 := by
      intro m x z
      rw [uniformConstLVM_dnmlCodeLength (Fin 2) (Fin 2) (Fin 2) m x z]
      have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
      rw [hcard, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hminSingle : ∀ x z,
        minSingleTotalLen (fun x' z' m ↦ Lfull.dnmlCodeLength m x' z') modelLen x z =
          Real.log 16 + Real.exp 3 := by
      intro x z; apply le_antisymm
      · simpa [hfull_len, modelLen] using
          minSingleTotalLen_le (fun x' z' m ↦ Lfull.dnmlCodeLength m x' z') modelLen x z 0
      · rw [le_minSingleTotalLen_iff]; intro m; simp [hfull_len, modelLen]
    have hminPair : ∀ x₁ x₂ z₁ z₂,
        minPairTotalLen (fun x' z' m ↦ Lhalf.dnmlCodeLength m x' z') pairLen x₁ x₂ z₁ z₂ =
          Real.log 16 + 2 := by
      intro x₁ x₂ z₁ z₂
      have hlog4 : Real.log 4 + Real.log 4 = Real.log 16 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      apply le_antisymm
      · have h :=
          minPairTotalLen_le (fun x' z' m ↦ Lhalf.dnmlCodeLength m x' z') pairLen x₁ x₂ z₁ z₂ 0 0
        simpa [hhalf_len, pairLen, hlog4] using h
      · rw [le_minPairTotalLen_iff]; intro m₁ m₂; simp [hhalf_len, pairLen, hlog4]
    have hstat : ∀ xz : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        paperLiteralModelThreshold 1 Lfull modelLen 0 δ <
          dnmlChangeStat 1 Lfull Lhalf modelLen pairLen xz.1.1 xz.1.2 xz.2.1 xz.2.2 := by
      intro xz; rw [hε, dnmlChangeStat_def, hminSingle, hminPair]; push_cast; linarith
    have hδ₁ :
        typeIErrorProb 1 Lfull Lhalf modelLen pairLen 0 () ()
          (paperLiteralModelThreshold 1 Lfull modelLen 0 δ) = 1 := by
      rw [typeIErrorProb_def, ← Lfull.sum_jointDist_eq_one 0 () ()]
      refine Finset.sum_congr rfl fun xz _ ↦ ?_
      split_ifs with hcond
      · rfl
      · exact absurd (mdlTest_iff.mpr (hstat xz)) hcond
    rw [hδ₁]
    exact Real.exp_lt_one_iff.mpr (by norm_num)

end ThresholdSelection

end Papers.arxiv_2011_09465
