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

/-!
# State-Action-Absorbing MDPs and Leave-One-Row-Out Decoupling

Formalization of the `(s, a)`-absorbing MDP decoupling argument in Li, Wei, Chi, and Chen
(`arXiv:2005.12900v8`), Section 6 (`analysis_planning.tex`, Lemma 3 and Lemma 4) and
Appendix B (`unique.tex`):

- `lem_abs_to_normal_QV`: setting `u⋆ = r(s, a) + γ (P V⋆)_{s,a} - γ V⋆(s)` makes the
  `(s, a)`-absorbing MDP `M_{s,a,u⋆}` share the exact same optimal value and Q-functions `V⋆, Q⋆`
  as the original MDP `M` (Lemma 3).
- `abs_optQFn_sub_abs_le`: `(1 - γ)⁻¹`-Lipschitz continuity of `Q⋆_{s,a,u}` with respect to `u`.
- Positive reward scaling invariance (`optValueFn_smul`, `optQFn_smul`, `optPolicy_smul`,
  `separationEvent_smul`).
- `lem_unique` and `lem_unique_of_bound`: under optimal-action separation `B_ω`, the optimal
  policy `π⋆` coincides with `π⋆_{s,a,u₀}` for a grid point `u₀` in the `ε`-net `coverNet`
  (Lemma 4).
- `genModelMeasure_absNet_bernstein_bound_of_selector` and `genModelMeasure_absNet_bernstein_bound`:
  leave-one-row-out Bernstein union bound on `genModelMeasure` across all state-action pairs
  `(s, a)`, net points `u ∈ U`, and expansion depths `l ≤ logCutoff γ` for any deterministic
  absorbing-MDP policy selector (covering both perturbed planning and conservative planning).

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2005_12900

open Finset Matrix MeasureTheory ProbabilityTheory ProbabilityTheory.MarkovDecisionProcess

section AbsorbingEquivalence

private lemma sum_pmf_pure_toReal_mul {S : Type*} [Fintype S] (s : S) (V : S → ℝ) :
    ∑ s' : S, ((PMF.pure s : PMF S) s').toReal * V s' = V s := by
  classical
  have hterm : ∀ s' : S,
      ((PMF.pure s : PMF S) s').toReal * V s' = if s' = s then V s' else 0 := by
    intro s'
    rw [PMF.pure_apply]
    by_cases hs : s' = s
    · subst hs
      simp
    · simp [hs]
  simp_rw [hterm]
  simp

private lemma bellmanOptOp_apply_eq {S A : Type*} [Fintype S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (V : S → ℝ) (s : S) :
    bellmanOptOp kernel r γ V s =
      ⨆ a : A, r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * V s' :=
  rfl

lemma optValueFn_zero_reward {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optValueFn kernel (0 : S × A → ℝ) γ = 0 := by
  symm
  refine eq_optValueFn_of_fixedPoint kernel 0 hγ0 hγ1 ?_
  ext s
  rw [bellmanOptOp_apply_eq]
  simp

lemma optQFn_zero_reward {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optQFn kernel (0 : S × A → ℝ) γ = 0 := by
  ext ⟨s, a⟩
  simp [optQFn_apply, optValueFn_zero_reward kernel hγ0 hγ1]

lemma optValueFn_nonneg_of_nonneg {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) {r : S × A → ℝ} (hr : ∀ p, 0 ≤ r p)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (s : S) :
    0 ≤ optValueFn kernel r γ s := by
  have h := optValueFn_mono_reward kernel (r₁ := 0) (r₂ := r) hr hγ0 hγ1 s
  simpa [optValueFn_zero_reward kernel hγ0 hγ1] using h

lemma optQFn_nonneg_of_nonneg {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) {r : S × A → ℝ} (hr : ∀ p, 0 ≤ r p)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (p : S × A) :
    0 ≤ optQFn kernel r γ p := by
  have h := optQFn_mono_reward kernel (r₁ := 0) (r₂ := r) hr hγ0 hγ1 p
  simpa [optQFn_zero_reward kernel hγ0 hγ1] using h

lemma abs_optValueFn_le {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {M : ℝ} (hM : 0 ≤ M) (hr : ∀ p, |r p| ≤ M) (s : S) :
    |optValueFn kernel r γ s| ≤ M / (1 - γ) := by
  have h := abs_optValueFn_sub_le kernel r 0 hγ0 hγ1 hM
    (fun p ↦ by simpa using hr p) s
  simpa [optValueFn_zero_reward kernel hγ0 hγ1] using h

lemma abs_optQFn_le {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {M : ℝ} (hM : 0 ≤ M) (hr : ∀ p, |r p| ≤ M) (p : S × A) :
    |optQFn kernel r γ p| ≤ M / (1 - γ) := by
  have h := abs_optQFn_sub_le kernel r 0 hγ0 hγ1 hM
    (fun q ↦ by simpa using hr q) p
  simpa [optQFn_zero_reward kernel hγ0 hγ1] using h

/-- **Lemma 3 (`arXiv:2005.12900v8`, `analysis_planning.tex`)**:
setting `u⋆ = r(s, a) + γ (P V⋆)_{s,a} - γ V⋆(s)` makes the `(s, a)`-absorbing MDP
`M_{s,a,u⋆}` have the exact same optimal value and Q-functions as the original MDP. -/
theorem lem_abs_to_normal_QV {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) (a : A) :
    let uStar :=
      r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * optValueFn kernel r γ s' -
        γ * optValueFn kernel r γ s
    optValueFn (absKernel kernel s a) (absReward r s a uStar) γ = optValueFn kernel r γ ∧
      optQFn (absKernel kernel s a) (absReward r s a uStar) γ = optQFn kernel r γ := by
  intro uStar
  have hbell_entry : ∀ s' : S, ∀ a' : A,
      absReward r s a uStar (s', a') +
          γ * ∑ s'' : S, (absKernel kernel s a (s', a') s'').toReal * optValueFn kernel r γ s'' =
        optQFn kernel r γ (s', a') := by
    intro s' a'
    by_cases hpa : (s', a') = (s, a)
    · rcases Prod.ext_iff.mp hpa with ⟨hs, ha⟩
      subst hs
      subst ha
      rw [absReward_self, absKernel_self, sum_pmf_pure_toReal_mul, optQFn_apply]
      dsimp only [uStar]
      ring
    · rw [absReward_ne r hpa uStar, absKernel_ne kernel hpa, optQFn_apply]
  have hfixed :
      bellmanOptOp (absKernel kernel s a) (absReward r s a uStar) γ (optValueFn kernel r γ) =
        optValueFn kernel r γ := by
    ext s'
    rw [bellmanOptOp_apply_eq]
    have hcongr : (fun a' : A ↦ absReward r s a uStar (s', a') +
        γ * ∑ s'' : S, (absKernel kernel s a (s', a') s'').toReal * optValueFn kernel r γ s'') =
        fun a' : A ↦ optQFn kernel r γ (s', a') := by
      funext a'
      exact hbell_entry s' a'
    rw [hcongr, ← optValueFn_eq_iSup_optQFn kernel r hγ0 hγ1 s']
  have hV :
      optValueFn (absKernel kernel s a) (absReward r s a uStar) γ = optValueFn kernel r γ :=
    (eq_optValueFn_of_fixedPoint (absKernel kernel s a) (absReward r s a uStar) hγ0 hγ1
      hfixed).symm
  refine ⟨hV, ?_⟩
  ext ⟨s', a'⟩
  rw [optQFn_apply, hV]
  exact hbell_entry s' a'

/-- For nonnegative bounded rewards `0 ≤ r ≤ M`, the absorbing reward
`u⋆ = r(s, a) + γ (P V⋆)_{s,a} - γ V⋆(s)` satisfies `|u⋆| ≤ M / (1 - γ)`. -/
lemma abs_uStar_le {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) {r : S × A → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hr0 : ∀ p, 0 ≤ r p) (hrM : ∀ p, r p ≤ M) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) (a : A) :
    |r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * optValueFn kernel r γ s' -
        γ * optValueFn kernel r γ s| ≤ M / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hr_abs : ∀ p, |r p| ≤ M := fun p ↦ abs_of_nonneg (hr0 p) |>.symm ▸ hrM p
  have hV0 : 0 ≤ optValueFn kernel r γ s := optValueFn_nonneg_of_nonneg kernel hr0 hγ0 hγ1 s
  have hVM : optValueFn kernel r γ s ≤ M / (1 - γ) :=
    (abs_le.mp (abs_optValueFn_le kernel r hγ0 hγ1 hM hr_abs s)).2
  have hQ0 : 0 ≤ optQFn kernel r γ (s, a) := optQFn_nonneg_of_nonneg kernel hr0 hγ0 hγ1 (s, a)
  have hQM : optQFn kernel r γ (s, a) ≤ M / (1 - γ) :=
    (abs_le.mp (abs_optQFn_le kernel r hγ0 hγ1 hM hr_abs (s, a))).2
  have hu_eq :
      r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * optValueFn kernel r γ s' -
        γ * optValueFn kernel r γ s = optQFn kernel r γ (s, a) - γ * optValueFn kernel r γ s := by
    rw [optQFn_apply]
  rw [hu_eq, abs_le]
  constructor
  · have hmul : γ * (M / (1 - γ)) ≤ M / (1 - γ) :=
      mul_le_of_le_one_left (div_nonneg hM h1γ.le) hγ1.le
    have hmulV : γ * optValueFn kernel r γ s ≤ γ * (M / (1 - γ)) :=
      mul_le_mul_of_nonneg_left hVM hγ0
    linarith
  · have hmul0 : 0 ≤ γ * optValueFn kernel r γ s := mul_nonneg hγ0 hV0
    linarith

/-- Lipschitz continuity of `Q⋆_{s,a,u}` in the absorbing reward `u`:
`‖Q⋆_{s,a,u₁} - Q⋆_{s,a,u₂}‖_∞ ≤ |u₁ - u₂| / (1 - γ)`. -/
lemma abs_optQFn_sub_abs_le {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) (a : A) (u₁ u₂ : ℝ) (p : S × A) :
    |optQFn (absKernel kernel s a) (absReward r s a u₁) γ p -
        optQFn (absKernel kernel s a) (absReward r s a u₂) γ p| ≤ |u₁ - u₂| / (1 - γ) := by
  refine abs_optQFn_sub_le (absKernel kernel s a) (absReward r s a u₁) (absReward r s a u₂)
    hγ0 hγ1 (abs_nonneg (u₁ - u₂)) (fun q ↦ ?_) p
  by_cases hq : q = (s, a)
  · subst hq
    simp
  · rw [absReward_ne r hq u₁, absReward_ne r hq u₂, sub_self, abs_zero]
    exact abs_nonneg _

end AbsorbingEquivalence

section PositiveScaling

private lemma mul_iSup_of_nonneg {A : Type*} [Finite A] [Nonempty A] {c : ℝ} (hc : 0 ≤ c)
    (f : A → ℝ) :
    c * (⨆ a : A, f a) = ⨆ a : A, c * f a := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · simp
  · apply le_antisymm
    · rw [← le_div_iff₀' hpos]
      refine ciSup_le fun a ↦ ?_
      rw [le_div_iff₀' hpos]
      exact le_ciSup (Finite.bddAbove_range fun b : A ↦ c * f b) a
    · exact ciSup_le fun a ↦
        mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range f) a) hc

lemma bellmanOptOp_smul {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) {c : ℝ} (hc : 0 ≤ c) (V : S → ℝ) :
    bellmanOptOp kernel (c • r) γ (c • V) = c • bellmanOptOp kernel r γ V := by
  ext s
  rw [bellmanOptOp_apply_eq, Pi.smul_apply, smul_eq_mul, bellmanOptOp_apply_eq]
  have hterm : (fun a : A ↦ (c • r) (s, a) +
        γ * ∑ s' : S, (kernel (s, a) s').toReal * (c • V) s') =
      fun a : A ↦ c * (r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * V s') := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ s' : S, (kernel (s, a) s').toReal * (c * V s') =
        c * ∑ s' : S, (kernel (s, a) s').toReal * V s' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      ring
    rw [hsum]
    ring
  rw [hterm, ← mul_iSup_of_nonneg hc]

lemma optValueFn_smul {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {c : ℝ} (hc : 0 ≤ c) :
    optValueFn kernel (c • r) γ = c • optValueFn kernel r γ := by
  symm
  refine eq_optValueFn_of_fixedPoint kernel (c • r) hγ0 hγ1 ?_
  rw [bellmanOptOp_smul kernel r γ hc, optValueFn_fixedPoint kernel r hγ0 hγ1]

lemma optQFn_smul {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {c : ℝ} (hc : 0 ≤ c) :
    optQFn kernel (c • r) γ = c • optQFn kernel r γ := by
  ext ⟨s, a⟩
  simp only [optQFn_apply, Pi.smul_apply, smul_eq_mul, optValueFn_smul kernel r hγ0 hγ1 hc]
  have hsum : ∑ s' : S, (kernel (s, a) s').toReal * (c * optValueFn kernel r γ s') =
      c * ∑ s' : S, (kernel (s, a) s').toReal * optValueFn kernel r γ s' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    ring
  rw [hsum]
  ring

private lemma valueFn_def_eq {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (π : S → A) :
    valueFn kernel r γ π = neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ policyReward r π :=
  rfl

lemma valueFn_smul {S A : Type*} [Fintype S] [DecidableEq S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (π : S → A) (c : ℝ) :
    valueFn kernel (c • r) γ π = c • valueFn kernel r γ π := by
  have hrew : policyReward (c • r) π = c • policyReward r π := by
    ext s
    simp [policyReward_apply]
  rw [valueFn_def_eq, valueFn_def_eq, hrew, mulVec_smul]

private lemma optPolicy_def_eq {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (s : S) :
    optPolicy kernel r γ s =
      Classical.choose (Finset.exists_max_image (Finset.univ : Finset A)
        (fun a ↦ optQFn kernel r γ (s, a)) Finset.univ_nonempty) :=
  rfl

lemma optPolicy_smul {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {c : ℝ} (hc : 0 < c) :
    optPolicy kernel (c • r) γ = optPolicy kernel r γ := by
  ext s
  rw [optPolicy_def_eq, optPolicy_def_eq]
  have hpred :
      (fun a : A ↦ a ∈ (Finset.univ : Finset A) ∧
          ∀ b ∈ (Finset.univ : Finset A),
            optQFn kernel (c • r) γ (s, b) ≤ optQFn kernel (c • r) γ (s, a)) =
        (fun a : A ↦ a ∈ (Finset.univ : Finset A) ∧
          ∀ b ∈ (Finset.univ : Finset A),
            optQFn kernel r γ (s, b) ≤ optQFn kernel r γ (s, a)) := by
    funext a
    apply propext
    simp only [optQFn_smul kernel r hγ0 hγ1 hc.le, Pi.smul_apply, smul_eq_mul]
    exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, fun b hb ↦ (mul_le_mul_iff_right₀ hc).mp (h b hb)⟩,
      fun ⟨ha, h⟩ ↦ ⟨ha, fun b hb ↦ mul_le_mul_of_nonneg_left (h b hb) hc.le⟩⟩
  congr 1

lemma separationEvent_smul {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {c : ℝ} (hc : 0 < c) (ω : ℝ) :
    separationEvent kernel (c • r) γ (c * ω) ↔ separationEvent kernel r γ ω := by
  constructor
  · intro h s a hne
    have hne' : a ≠ optPolicy kernel (c • r) γ s := by
      rwa [optPolicy_smul kernel r hγ0 hγ1 hc]
    have hs := h s a hne'
    rw [optPolicy_smul kernel r hγ0 hγ1 hc, optQFn_smul kernel r hγ0 hγ1 hc.le] at hs
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub] at hs
    exact (mul_le_mul_iff_right₀ hc).mp hs
  · intro h s a hne
    rw [optPolicy_smul kernel r hγ0 hγ1 hc] at hne ⊢
    have hs := h s a hne
    rw [optQFn_smul kernel r hγ0 hγ1 hc.le]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hs hc.le

lemma absReward_smul {S A : Type*} [DecidableEq S] [DecidableEq A]
    (r : S × A → ℝ) (s : S) (a : A) (c u : ℝ) :
    absReward (c • r) s a (c * u) = c • absReward r s a u := by
  ext ⟨s', a'⟩
  by_cases h : (s', a') = (s, a)
  · rcases Prod.ext_iff.mp h with ⟨hs, ha⟩
    subst hs
    subst ha
    simp
  · simp only [Pi.smul_apply, smul_eq_mul, absReward_ne _ h]

end PositiveScaling

section PolicyUniqueness

/-- **Lemma 4 (`arXiv:2005.12900v8`, `analysis_planning.tex`)**:
under the gap separation event `separationEvent kernel r γ ω` (`ω > 0`) for rewards `r ∈ [0, 1]`,
for every `(s, a) ∈ S × A` there is an `ε`-net point `u₀ ∈ coverNet ((1 - γ) * ω / 4) γ` such
that `optPolicy kernel r γ = optPolicy (absKernel kernel s a) (absReward r s a u₀) γ`. -/
theorem lem_unique {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) {r : S × A → ℝ} (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p, r p ≤ 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ω : ℝ} (hω : 0 < ω)
    (hsep : separationEvent kernel r γ ω) (s : S) (a : A) :
    ∃ u₀ ∈ coverNet ((1 - γ) * ω / 4) γ,
      optPolicy kernel r γ = optPolicy (absKernel kernel s a) (absReward r s a u₀) γ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hε : 0 < (1 - γ) * ω / 4 := by positivity
  let uStar :=
    r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * optValueFn kernel r γ s' -
      γ * optValueFn kernel r γ s
  have huStar : |uStar| ≤ 1 / (1 - γ) :=
    abs_uStar_le kernel zero_le_one hr0 hr1 hγ0 hγ1 s a
  rcases exists_mem_coverNet_abs_sub_le hε hγ1 huStar with ⟨u₀, hu₀_mem, hu₀_close⟩
  refine ⟨u₀, hu₀_mem, ?_⟩
  have hQ_eq := (lem_abs_to_normal_QV kernel r hγ0 hγ1 s a).2
  have hQ_close : ∀ p : S × A,
      |optQFn kernel r γ p -
          optQFn (absKernel kernel s a) (absReward r s a u₀) γ p| ≤ ω / 4 := by
    intro p
    rw [← hQ_eq]
    calc
      |optQFn (absKernel kernel s a) (absReward r s a uStar) γ p -
          optQFn (absKernel kernel s a) (absReward r s a u₀) γ p|
        ≤ |uStar - u₀| / (1 - γ) :=
            abs_optQFn_sub_abs_le kernel r hγ0 hγ1 s a uStar u₀ p
      _ ≤ ((1 - γ) * ω / 4) / (1 - γ) :=
            div_le_div_of_nonneg_right hu₀_close h1γ.le
      _ = ω / 4 := by
            field_simp [h1γ.ne']
  symm
  refine eq_optPolicy_of_strict_gap hγ0 hγ1 fun s' a₂ hne ↦ ?_
  have hgap := hsep s' a₂ hne
  have h1 := (abs_le.mp (hQ_close (s', optPolicy kernel r γ s'))).2
  have h2 := (abs_le.mp (hQ_close (s', a₂))).1
  linarith

/-- Scaled version of `lem_unique` for nonnegative rewards bounded by `M > 0`:
`0 ≤ r p ≤ M`. The covering net `coverNet ((1 - γ) * ω / (4 * M)) γ` is scaled by `M`. -/
theorem lem_unique_of_bound {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) {r : S × A → ℝ} {M : ℝ} (hM : 0 < M)
    (hr0 : ∀ p, 0 ≤ r p) (hrM : ∀ p, r p ≤ M)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {ω : ℝ} (hω : 0 < ω)
    (hsep : separationEvent kernel r γ ω) (s : S) (a : A) :
    ∃ u₀ ∈ coverNet ((1 - γ) * ω / (4 * M)) γ,
      optPolicy kernel r γ = optPolicy (absKernel kernel s a) (absReward r s a (M * u₀)) γ := by
  have hMinv : 0 < M⁻¹ := inv_pos.mpr hM
  let r' : S × A → ℝ := M⁻¹ • r
  have hr'0 : ∀ p, 0 ≤ r' p := fun p ↦ mul_nonneg hMinv.le (hr0 p)
  have hr'1 : ∀ p, r' p ≤ 1 := fun p ↦ by
    change M⁻¹ * r p ≤ 1
    calc
      M⁻¹ * r p ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hrM p) hMinv.le
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hω' : 0 < ω / M := div_pos hω hM
  have hsep' : separationEvent kernel r' γ (ω / M) := by
    have hmul : ω / M = M⁻¹ * ω := by rw [div_eq_mul_inv, mul_comm]
    rw [hmul]
    exact (separationEvent_smul kernel r hγ0 hγ1 hMinv ω).mpr hsep
  rcases lem_unique kernel hr'0 hr'1 hγ0 hγ1 hω' hsep' s a with ⟨u₀, hu₀_mem, hpol⟩
  have hnet_eq : (1 - γ) * (ω / M) / 4 = (1 - γ) * ω / (4 * M) := by ring
  rw [hnet_eq] at hu₀_mem
  refine ⟨u₀, hu₀_mem, ?_⟩
  rw [optPolicy_smul kernel r hγ0 hγ1 hMinv] at hpol
  rw [hpol]
  have hr_rew : absReward r s a (M * u₀) = M • absReward r' s a u₀ := by
    have hr_id : r = M • r' := by
      ext p
      simp only [r', Pi.smul_apply, smul_eq_mul]
      field_simp [hM.ne']
    conv_lhs => rw [hr_id]
    exact absReward_smul r' s a M u₀
  rw [hr_rew, optPolicy_smul (absKernel kernel s a) (absReward r' s a u₀) hγ0 hγ1 hM]

end PolicyUniqueness

section LeaveOneRowOutBernstein

private lemma rowGenMeasure_def_eq {S A : Type*} [MeasurableSpace S]
    (kernel : S × A → PMF S) (N : ℕ) (p₀ : S × A) :
    rowGenMeasure kernel N p₀ = Measure.pi fun (_ : Fin N) ↦ (kernel p₀).toMeasure :=
  rfl

private lemma recombineGenSample_self_eq {S A : Type*} [DecidableEq S] [DecidableEq A] {N : ℕ}
    (p₀ : S × A) (r : Fin N → S) (rest : {q : S × A // q ≠ p₀} → Fin N → S) :
    recombineGenSample p₀ r rest p₀ = r := by
  change (if h : p₀ = p₀ then r else rest ⟨p₀, h⟩) = r
  split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma recombineGenSample_ne_eq {S A : Type*} [DecidableEq S] [DecidableEq A] {N : ℕ}
    (p₀ : S × A) (r : Fin N → S) (rest : {q : S × A // q ≠ p₀} → Fin N → S)
    {q : S × A} (hq : q ≠ p₀) :
    recombineGenSample p₀ r rest q = rest ⟨q, hq⟩ := by
  change (if h : q = p₀ then r else rest ⟨q, h⟩) = rest ⟨q, hq⟩
  split_ifs with h
  · exact absurd h hq
  · rfl

private lemma iIndepFun_rowGenMeasure {S A : Type*} [MeasurableSpace S]
    (kernel : S × A → PMF S) (N : ℕ) (p₀ : S × A) :
    iIndepFun (fun (i : Fin N) (r_row : Fin N → S) ↦ r_row i) (rowGenMeasure kernel N p₀) := by
  have hprob : IsProbabilityMeasure (rowGenMeasure kernel N p₀) := by
    rw [rowGenMeasure_def_eq]
    infer_instance
  have hmeas : ∀ i : Fin N,
      AEMeasurable (fun r_row : Fin N → S ↦ r_row i) (rowGenMeasure kernel N p₀) :=
    fun i ↦ (measurable_pi_apply i).aemeasurable
  refine (iIndepFun_iff_map_fun_eq_pi_map hmeas).mpr ?_
  have hmap : (rowGenMeasure kernel N p₀).map (fun (r_row : Fin N → S) (i : Fin N) ↦ r_row i) =
      rowGenMeasure kernel N p₀ :=
    Measure.map_id
  have hpi : rowGenMeasure kernel N p₀ =
      Measure.pi (fun i : Fin N ↦ (rowGenMeasure kernel N p₀).map (fun r_row ↦ r_row i)) := by
    rw [rowGenMeasure_def_eq]
    congr 1
    funext i
    exact (measurePreserving_eval (fun _ : Fin N ↦ (kernel p₀).toMeasure) i).map_eq.symm
  exact hmap.trans hpi

private lemma absKernel_empKernel_recombine_eq {S A : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq A] {N : ℕ} (hN : 0 < N) (s₀ : S) (a₀ : A)
    (r_row : Fin N → S) (rest : {q : S × A // q ≠ (s₀, a₀)} → Fin N → S) :
    absKernel (empKernel hN (recombineGenSample (s₀, a₀) r_row rest)) s₀ a₀ =
      absKernel (empKernel hN (recombineGenSample (s₀, a₀) (fun _ ↦ s₀) rest)) s₀ a₀ := by
  ext ⟨s', a'⟩ s''
  by_cases h : (s', a') = (s₀, a₀)
  · rcases Prod.ext_iff.mp h with ⟨hs, ha⟩
    subst hs
    subst ha
    simp only [absKernel_self]
  · rw [absKernel_ne _ h, absKernel_ne _ h]
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    rw [empKernel_toReal, empKernel_toReal]
    rw [recombineGenSample_ne_eq _ _ _ h, recombineGenSample_ne_eq _ _ _ h]

/-- **Generalized leave-one-row-out Bernstein union bound (`arXiv:2005.12900v8`, `unique.tex` and
`decouple-no-perturb.tex`)**: for any deterministic policy selector `sel` mapping an MDP
`(kernel', r')` to a policy `S → A` and any finite set of absorbing rewards `U : Finset ℝ`, with
`genModelMeasure kernel N`-probability at least `1 - δ`, simultaneously for all
`(s₀, a₀) ∈ S × A`, `u ∈ U`, and `l ≤ logCutoff γ`, letting
`π := sel (absKernel (empKernel hN ω) s₀ a₀) (absReward r s₀ a₀ u)`, the empirical-minus-true row
discrepancy at `(s₀, a₀)` against `iterValue kernel r γ π l` satisfies the variance-adaptive
Bernstein bound with log factor `β₁`. -/
theorem genModelMeasure_absNet_bernstein_bound_of_selector {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (kernel : S × A → PMF S) {r : S × A → ℝ} (hr : ∀ p, 0 ≤ r p)
    {γ : ℝ} (hγ0 : 0 ≤ γ) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (U : Finset ℝ) (sel : (S × A → PMF S) → (S × A → ℝ) → S → A) :
    let m : ℕ := logCutoff γ
    let β₁ : ℝ := 2 * Real.log (4 * ((m : ℝ) + 1) * (U.card : ℝ) *
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / δ)
    1 - δ ≤ (genModelMeasure kernel N).real
      {ω : GenSample S A N |
        ∀ s₀ : S, ∀ a₀ : A, ∀ u ∈ U, ∀ l ≤ m,
          let π := sel (absKernel (empKernel hN ω) s₀ a₀) (absReward r s₀ a₀ u)
          let V := iterValue kernel r γ π l
          |∑ s' : S, ((empKernel hN ω (s₀, a₀) s').toReal - (kernel (s₀, a₀) s').toReal) * V s'| ≤
            Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix kernel) V (s₀, a₀)) +
              β₁ * vecInfNorm V / (N : ℝ)} := by
  intro m β₁
  have hprob : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  by_cases hδ1 : 1 < δ
  · exact le_trans (by linarith) measureReal_nonneg
  push Not at hδ1
  by_cases hS : IsEmpty S
  · have hgood : {ω : GenSample S A N |
        ∀ s₀ : S, ∀ a₀ : A, ∀ u ∈ U, ∀ l ≤ m,
          let π := sel (absKernel (empKernel hN ω) s₀ a₀) (absReward r s₀ a₀ u)
          let V := iterValue kernel r γ π l
          |∑ s' : S, ((empKernel hN ω (s₀, a₀) s').toReal - (kernel (s₀, a₀) s').toReal) * V s'| ≤
            Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix kernel) V (s₀, a₀)) +
              β₁ * vecInfNorm V / (N : ℝ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro s₀
      exact hS.elim s₀
    rw [hgood, measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  rw [not_isEmpty_iff] at hS
  by_cases hA : IsEmpty A
  · have hgood : {ω : GenSample S A N |
        ∀ s₀ : S, ∀ a₀ : A, ∀ u ∈ U, ∀ l ≤ m,
          let π := sel (absKernel (empKernel hN ω) s₀ a₀) (absReward r s₀ a₀ u)
          let V := iterValue kernel r γ π l
          |∑ s' : S, ((empKernel hN ω (s₀, a₀) s').toReal - (kernel (s₀, a₀) s').toReal) * V s'| ≤
            Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix kernel) V (s₀, a₀)) +
              β₁ * vecInfNorm V / (N : ℝ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro _ a₀
      exact hA.elim a₀
    rw [hgood, measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  rw [not_isEmpty_iff] at hA
  by_cases hU : U = ∅
  · subst hU
    have hgood : {ω : GenSample S A N |
        ∀ s₀ : S, ∀ a₀ : A, ∀ u ∈ (∅ : Finset ℝ), ∀ l ≤ m,
          let π := sel (absKernel (empKernel hN ω) s₀ a₀) (absReward r s₀ a₀ u)
          let V := iterValue kernel r γ π l
          |∑ s' : S, ((empKernel hN ω (s₀, a₀) s').toReal - (kernel (s₀, a₀) s').toReal) * V s'| ≤
            Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix kernel) V (s₀, a₀)) +
              β₁ * vecInfNorm V / (N : ℝ)} = Set.univ := by
      ext ω
      simp
    rw [hgood, measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  have hU_ne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU
  let K : ℝ := ((m : ℝ) + 1) * (U.card : ℝ) * (Fintype.card S : ℝ) * (Fintype.card A : ℝ)
  have hK_pos : 0 < K := by
    have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
    have h3 : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h4 : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hK_ge_one : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have h2 : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU_ne.card_pos
    have h3 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos (α := S)
    have h4 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
  let t : ℝ := Real.log (4 * K / δ)
  have ht_pos : 0 ≤ t := by
    have harg : 1 ≤ 4 * K / δ := by
      rw [one_le_div hδ]
      linarith
    exact Real.log_nonneg harg
  have hβ_eq : β₁ = 2 * t := by
    dsimp only [β₁, t, K]
    ring_nf
  let Bad : (S × A) × ℝ × ℕ → Set (GenSample S A N) := fun ⟨⟨s₀, a₀⟩, u, l⟩ ↦
    {ω : GenSample S A N |
      let π := sel (absKernel (empKernel hN ω) s₀ a₀) (absReward r s₀ a₀ u)
      let V := iterValue kernel r γ π l
      Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix kernel) V (s₀, a₀)) +
        β₁ * vecInfNorm V / (N : ℝ) <
      |∑ s' : S, ((empKernel hN ω (s₀, a₀) s').toReal - (kernel (s₀, a₀) s').toReal) * V s'|}
  have hBad_le : ∀ p : S × A, ∀ u ∈ U, ∀ l ≤ m,
      (genModelMeasure kernel N).real (Bad (p, u, l)) ≤ δ / (2 * K) := by
    intro ⟨s₀, a₀⟩ u hu l hl
    refine (genModelMeasure_real_le_of_row_slice_le kernel N (s₀, a₀) MeasurableSet.of_discrete
      (by positivity) fun rest ↦ ?_)
    let ω₀ : GenSample S A N := recombineGenSample (s₀, a₀) (fun _ ↦ s₀) rest
    let π₀ : S → A := sel (absKernel (empKernel hN ω₀) s₀ a₀) (absReward r s₀ a₀ u)
    let V₀ : S → ℝ := iterValue kernel r γ π₀ l
    have hrow_eq : ∀ r_row : Fin N → S,
        sel (absKernel (empKernel hN (recombineGenSample (s₀, a₀) r_row rest)) s₀ a₀)
          (absReward r s₀ a₀ u) = π₀ := by
      intro r_row
      rw [absKernel_empKernel_recombine_eq hN s₀ a₀ r_row rest]
    have hslice_sub :
        {r_row : Fin N → S | recombineGenSample (s₀, a₀) r_row rest ∈ Bad ((s₀, a₀), u, l)} ⊆
          {r_row : Fin N → S |
            Real.sqrt (2 * pmfVar (kernel (s₀, a₀)) V₀ * t / (N : ℝ)) +
              vecInfNorm V₀ * t / (N : ℝ) <
            |∑ s' : S,
              (empiricalProb (fun (i : Fin N) (r' : Fin N → S) ↦ r' i) r_row s' -
                (kernel (s₀, a₀) s').toReal) * V₀ s'|} := by
      intro r_row hr_row
      simp only [Set.mem_ofPred_eq, Bad] at hr_row ⊢
      have hπr : sel (absKernel (empKernel hN (recombineGenSample (s₀, a₀) r_row rest)) s₀ a₀)
          (absReward r s₀ a₀ u) = π₀ := hrow_eq r_row
      have hVr : iterValue kernel r γ
          (sel (absKernel (empKernel hN (recombineGenSample (s₀, a₀) r_row rest)) s₀ a₀)
            (absReward r s₀ a₀ u)) l = V₀ := by
        rw [hπr]
      rw [hVr] at hr_row
      have hemp : ∀ s' : S,
          (empKernel hN (recombineGenSample (s₀, a₀) r_row rest) (s₀, a₀) s').toReal =
            empiricalProb (fun (i : Fin N) (r' : Fin N → S) ↦ r' i) r_row s' := by
        intro s'
        rw [empKernel_toReal, recombineGenSample_self_eq, empiricalProb_apply, empiricalProb_apply]
      simp_rw [hemp] at hr_row
      have hsqrt : Real.sqrt (2 * pmfVar (kernel (s₀, a₀)) V₀ * t / (N : ℝ)) =
          Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix kernel) V₀ (s₀, a₀)) := by
        rw [← varVec_eq_pmfVar kernel V₀ (s₀, a₀), hβ_eq]
        have hrew : 2 * varVec (kernelMatrix kernel) V₀ (s₀, a₀) * t / (N : ℝ) =
            (2 * t / (N : ℝ)) * varVec (kernelMatrix kernel) V₀ (s₀, a₀) := by ring
        rw [hrew, Real.sqrt_mul (by positivity)]
      have hlin : vecInfNorm V₀ * t / (N : ℝ) ≤ β₁ * vecInfNorm V₀ / (N : ℝ) := by
        rw [hβ_eq]
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        rw [div_le_div_iff_of_pos_right hN_pos]
        nlinarith [vecInfNorm_nonneg V₀, ht_pos]
      linarith
    have hprob_row : IsProbabilityMeasure (rowGenMeasure kernel N (s₀, a₀)) := by
      rw [rowGenMeasure_def_eq]
      infer_instance
    have hbern := measureReal_abs_empiricalExpect_sub_gt_le_of_nonneg
      (α := S) hN (kernel (s₀, a₀)) (iIndepFun_rowGenMeasure kernel N (s₀, a₀))
      (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ (kernel (s₀, a₀)).toMeasure) i).map_eq)
      (vecInfNorm_nonneg V₀)
      (fun s' ↦ iterValue_nonneg kernel hr hγ0 π₀ l s')
      (fun s' ↦ (le_abs_self (V₀ s')).trans (abs_apply_le_vecInfNorm V₀ s'))
      ht_pos
    have hexp : 2 * Real.exp (-t) = δ / (2 * K) := by
      have harg_pos : 0 < 4 * K / δ := by positivity
      rw [show -t = -Real.log (4 * K / δ) from rfl, Real.exp_neg, Real.exp_log harg_pos]
      field_simp [hK_pos.ne', hδ.ne']
      ring
    exact (measureReal_mono hslice_sub (measure_ne_top _ _)).trans (hbern.trans_eq hexp)
  let idx : Finset ((S × A) × ℝ × ℕ) :=
    (Finset.univ : Finset (S × A)) ×ˢ (U ×ˢ Finset.range (m + 1))
  let Good : Set (GenSample S A N) :=
    {ω : GenSample S A N |
      ∀ s₀ : S, ∀ a₀ : A, ∀ u ∈ U, ∀ l ≤ m,
        let π := sel (absKernel (empKernel hN ω) s₀ a₀) (absReward r s₀ a₀ u)
        let V := iterValue kernel r γ π l
        |∑ s' : S, ((empKernel hN ω (s₀, a₀) s').toReal - (kernel (s₀, a₀) s').toReal) * V s'| ≤
          Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix kernel) V (s₀, a₀)) +
            β₁ * vecInfNorm V / (N : ℝ)}
  have hcompl : Goodᶜ ⊆ ⋃ x ∈ idx, Bad x := by
    intro ω hω
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    rcases hω with ⟨s₀, a₀, u, hu, l, hl, hlt⟩
    refine Set.mem_iUnion₂.mpr ⟨((s₀, a₀), u, l), ?_, ?_⟩
    · simp only [idx, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      exact ⟨hu, Nat.lt_succ_of_le hl⟩
    · exact hlt
  have hunion_le : (genModelMeasure kernel N).real Goodᶜ ≤ δ := by
    calc
      (genModelMeasure kernel N).real Goodᶜ
        ≤ (genModelMeasure kernel N).real (⋃ x ∈ idx, Bad x) :=
            measureReal_mono hcompl (measure_ne_top _ _)
      _ ≤ ∑ x ∈ idx, (genModelMeasure kernel N).real (Bad x) :=
            measureReal_biUnion_finset_le idx Bad
      _ ≤ ∑ _x ∈ idx, (δ / (2 * K)) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            rcases x with ⟨p, u, l⟩
            simp only [idx, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hx
            exact hBad_le p u hx.1 l (Nat.lt_succ_iff.mp hx.2)
      _ = (idx.card : ℝ) * (δ / (2 * K)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = K * (δ / (2 * K)) := by
            have hcard : (idx.card : ℝ) = K := by
              simp only [idx, Finset.card_product, Finset.card_univ, Fintype.card_prod,
                Finset.card_range, K]
              push_cast
              ring
            rw [hcard]
      _ = δ / 2 := by
            field_simp [hK_pos.ne']
      _ ≤ δ := by linarith
  have hGood_eq : (genModelMeasure kernel N).real Good =
      1 - (genModelMeasure kernel N).real Goodᶜ := by
    rw [measureReal_compl MeasurableSet.of_discrete]
    simp [measureReal_def]
  change 1 - δ ≤ (genModelMeasure kernel N).real Good
  rw [hGood_eq]
  linarith

/-- **Leave-one-row-out Bernstein union bound (`arXiv:2005.12900v8`, `unique.tex`)**:
for any finite set of absorbing rewards `U : Finset ℝ`, with `genModelMeasure kernel N`-probability
at least `1 - δ`, simultaneously for all `(s₀, a₀) ∈ S × A`, `u ∈ U`, and `l ≤ logCutoff γ`,
letting `π_{s₀,a₀,u}(ω) := optPolicy (absKernel (empKernel hN ω) s₀ a₀) (absReward r s₀ a₀ u) γ`,
the empirical-minus-true row discrepancy at `(s₀, a₀)` against `iterValue kernel r γ π_{s₀,a₀,u} l`
satisfies the variance-adaptive Bernstein bound with log factor `β₁`. -/
theorem genModelMeasure_absNet_bernstein_bound {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (kernel : S × A → PMF S) {r : S × A → ℝ} (hr : ∀ p, 0 ≤ r p)
    {γ : ℝ} (hγ0 : 0 ≤ γ) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (U : Finset ℝ) :
    let m : ℕ := logCutoff γ
    let β₁ : ℝ := 2 * Real.log (4 * ((m : ℝ) + 1) * (U.card : ℝ) *
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) / δ)
    1 - δ ≤ (genModelMeasure kernel N).real
      {ω : GenSample S A N |
        ∀ s₀ : S, ∀ a₀ : A, ∀ u ∈ U, ∀ l ≤ m,
          let π := optPolicy (absKernel (empKernel hN ω) s₀ a₀) (absReward r s₀ a₀ u) γ
          let V := iterValue kernel r γ π l
          |∑ s' : S, ((empKernel hN ω (s₀, a₀) s').toReal - (kernel (s₀, a₀) s').toReal) * V s'| ≤
            Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix kernel) V (s₀, a₀)) +
              β₁ * vecInfNorm V / (N : ℝ)} :=
  genModelMeasure_absNet_bernstein_bound_of_selector kernel hr hγ0 hN hδ U
    (fun k' r' ↦ optPolicy k' r' γ)

/-- Specialization of `genModelMeasure_absNet_bernstein_bound` using `lem_unique_of_bound`:
on the intersection of the Bernstein union bound event and
`separationEvent (empKernel hN ω) r γ ω_gap`, for `π := optPolicy (empKernel hN ω) r γ`, every
state `s₀ : S` and depth `l ≤ logCutoff γ` satisfies the empirical-minus-true state-matrix
inequality with `varVec (stateMatrix kernel π)`. -/
lemma abs_stateMatrix_sub_mulVec_iterValue_le_of_separation {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) {r : S × A → ℝ} {M : ℝ} (hM : 0 < M)
    (hr0 : ∀ p, 0 ≤ r p) (hrM : ∀ p, r p ≤ M)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {N : ℕ} (hN : 0 < N)
    {ω_gap β₁ : ℝ} (hω_gap : 0 < ω_gap)
    (ω : GenSample S A N)
    (hsep : separationEvent (empKernel hN ω) r γ ω_gap)
    (hbern : ∀ s₀ : S, ∀ a₀ : A, ∀ u ∈ (coverNet ((1 - γ) * ω_gap / (4 * M)) γ).image
        (fun x ↦ M * x), ∀ l ≤ logCutoff γ,
      let π := optPolicy (absKernel (empKernel hN ω) s₀ a₀) (absReward r s₀ a₀ u) γ
      let V := iterValue kernel r γ π l
      |∑ s' : S, ((empKernel hN ω (s₀, a₀) s').toReal - (kernel (s₀, a₀) s').toReal) * V s'| ≤
        Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (kernelMatrix kernel) V (s₀, a₀)) +
          β₁ * vecInfNorm V / (N : ℝ))
    (s₀ : S) {l : ℕ} (hl : l ≤ logCutoff γ) :
    let π := optPolicy (empKernel hN ω) r γ
    let V := iterValue kernel r γ π l
    |((stateMatrix (empKernel hN ω) π - stateMatrix kernel π) *ᵥ V) s₀| ≤
      Real.sqrt (β₁ / (N : ℝ)) * Real.sqrt (varVec (stateMatrix kernel π) V s₀) +
        β₁ * vecInfNorm V / (N : ℝ) := by
  intro π V
  rcases lem_unique_of_bound (empKernel hN ω) hM hr0 hrM hγ0 hγ1 hω_gap hsep s₀ (π s₀) with
    ⟨u₀, hu₀_mem, hpol⟩
  have hu_img : M * u₀ ∈ (coverNet ((1 - γ) * ω_gap / (4 * M)) γ).image (fun x ↦ M * x) :=
    Finset.mem_image_of_mem _ hu₀_mem
  have hb := hbern s₀ (π s₀) (M * u₀) hu_img l hl
  dsimp only at hb
  change optPolicy (empKernel hN ω) r γ =
      optPolicy (absKernel (empKernel hN ω) s₀ (π s₀)) (absReward r s₀ (π s₀) (M * u₀)) γ at hpol
  rw [← hpol] at hb
  have hrow : ((stateMatrix (empKernel hN ω) π - stateMatrix kernel π) *ᵥ V) s₀ =
      ∑ s' : S, ((empKernel hN ω (s₀, π s₀) s').toReal - (kernel (s₀, π s₀) s').toReal) * V s' := by
    simp only [mulVec, dotProduct, Matrix.sub_apply, stateMatrix_apply, sub_mul]
  rw [hrow, varVec_stateMatrix_eq kernel π V s₀]
  exact hb

end LeaveOneRowOutBernstein

end Papers.arxiv_2005_12900

end
