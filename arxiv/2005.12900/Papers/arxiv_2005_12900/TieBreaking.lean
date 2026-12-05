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
# Reward Perturbation and Tie-Breaking Lemma

Formalization of the random reward perturbation tie-breaking argument in Li, Wei, Chi, and Chen
(`arXiv:2005.12900v8`), Section 6 (`analysis_planning.tex`, Lemma 6) and
Appendix B (`perturbation.tex`):

- Phase transition characterization (`phaseTransition_threshold`): fixing all rewards except
  `r(s, a₁) = τ`, there is a sharp threshold `τ_th = sInf S_hit` below which `π_τ^*(s) ≠ a₁`
  and `V_τ^*` is constant, and above which `a₁` is uniquely optimal at state `s`.
- Lebesgue measure bounds on `I_{1,ω}` (`volume ≤ 2ω`) and `I_{2,ω}` (`volume ≤ ω / (1 - γ)`),
  yielding `volume I_{0,ω} ≤ 3ω / (1 - γ)`.
- `lem_tie_breaking_single`: with `perturbedRewardMeasure S A ξ`-probability at least `1 - δ`,
  every distinct pair `(a₁, a₂)` at every state `s` has `|Q_p^*(s, a₁) - Q_p^*(s, a₂)|` strictly
  larger than `ξ * δ * (1 - γ) / (3 * |S| * |A|^2)`.
- `lem_tie_breaking`, `lem_tie_breaking_empirical`, and `lem_tie_breaking_joint`: optimal-policy
  gap separation for `M_p` (under `perturbedRewardMeasure`), for `M̂_p` at fixed empirical samples
  `ω`, and jointly under `jointMeasure kernel N ξ` (Lemma 6).

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2005_12900

open Finset Matrix MeasureTheory ProbabilityTheory ProbabilityTheory.MarkovDecisionProcess

section PhaseTransition

private lemma bellmanOptOp_apply_eq' {S A : Type*} [Fintype S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) (γ : ℝ) (V : S → ℝ) (s : S) :
    bellmanOptOp kernel r γ V s =
      ⨆ a : A, r (s, a) + γ * ∑ s' : S, (kernel (s, a) s').toReal * V s' :=
  rfl

private lemma optValueFn_zero_reward' {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    optValueFn kernel (0 : S × A → ℝ) γ = 0 := by
  symm
  refine eq_optValueFn_of_fixedPoint kernel 0 hγ0 hγ1 ?_
  ext s
  rw [bellmanOptOp_apply_eq']
  simp

private lemma abs_optValueFn_le' {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {M : ℝ} (hM : 0 ≤ M) (hr : ∀ p, |r p| ≤ M) (s : S) :
    |optValueFn kernel r γ s| ≤ M / (1 - γ) := by
  have h := abs_optValueFn_sub_le kernel r 0 hγ0 hγ1 hM
    (fun p ↦ by simpa using hr p) s
  simpa [optValueFn_zero_reward' kernel hγ0 hγ1] using h

private lemma policyReward_update_eq_of_ne {S A : Type*} [DecidableEq S] [DecidableEq A]
    (r : S × A → ℝ) (s : S) (a₁ : A) (τ₁ τ₂ : ℝ) {π : S → A} (hπ : π s ≠ a₁) :
    policyReward (Function.update r (s, a₁) τ₁) π =
      policyReward (Function.update r (s, a₁) τ₂) π := by
  ext s'
  simp only [policyReward_apply]
  have hne₁ : (s', π s') ≠ (s, a₁) := by
    intro h
    cases h
    exact hπ rfl
  rw [Function.update_of_ne hne₁, Function.update_of_ne hne₁]

private lemma S_hit_nonempty {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) (a₁ : A) :
    {τ : ℝ | optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) =
      optValueFn kernel (Function.update r (s, a₁) τ) γ s}.Nonempty := by
  classical
  cases nonempty_fintype A
  let M₀ : ℝ := ∑ q : S × A, |r q|
  have hM₀_nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hr_bound : ∀ q : S × A, |r q| ≤ M₀ := fun q ↦
    Finset.single_le_sum (fun p _ ↦ abs_nonneg (r p)) (Finset.mem_univ q)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let τ : ℝ := (1 + γ) * M₀ / (1 - γ) + 1
  refine ⟨τ, ?_⟩
  by_contra hne_hit
  have hlt : optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) <
      optValueFn kernel (Function.update r (s, a₁) τ) γ s :=
    lt_of_le_of_ne
      (optQFn_le_optValueFn kernel (Function.update r (s, a₁) τ) hγ0 hγ1 s a₁) hne_hit
  let π := optPolicy kernel (Function.update r (s, a₁) τ) γ
  have hπ_ne : π s ≠ a₁ := by
    intro heq
    have hopt := optValueFn_eq_optQFn_optPolicy kernel (Function.update r (s, a₁) τ) hγ0 hγ1 s
    change optValueFn kernel (Function.update r (s, a₁) τ) γ s =
      optQFn kernel (Function.update r (s, a₁) τ) γ (s, π s) at hopt
    rw [heq] at hopt
    linarith
  have hrew : policyReward (Function.update r (s, a₁) τ) π = policyReward r π := by
    ext s'
    simp only [policyReward_apply]
    have hne' : (s', π s') ≠ (s, a₁) := by
      intro h
      rcases Prod.ext_iff.mp h with ⟨hs, ha⟩
      exact hπ_ne ((congr_arg π hs).symm.trans ha)
    rw [Function.update_of_ne hne']
  have hV_eq : optValueFn kernel (Function.update r (s, a₁) τ) γ = valueFn kernel r γ π := by
    rw [← valueFn_optPolicy_eq_optValueFn kernel (Function.update r (s, a₁) τ) hγ0 hγ1]
    change neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
        policyReward (Function.update r (s, a₁) τ) π =
      neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ policyReward r π
    rw [hrew]
  have hV_bound : ∀ s' : S, |optValueFn kernel (Function.update r (s, a₁) τ) γ s'| ≤
      M₀ / (1 - γ) := fun s' ↦ by
    rw [hV_eq]
    exact abs_valueFn_le kernel r hγ0 hγ1 hM₀_nonneg hr_bound π s'
  have hsum_ge : -(M₀ / (1 - γ)) ≤
      ∑ s' : S, (kernel (s, a₁) s').toReal *
        optValueFn kernel (Function.update r (s, a₁) τ) γ s' := by
    calc
      -(M₀ / (1 - γ))
        = ∑ s' : S, (kernel (s, a₁) s').toReal * (-(M₀ / (1 - γ))) := by
            rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
      _ ≤ ∑ s' : S, (kernel (s, a₁) s').toReal *
            optValueFn kernel (Function.update r (s, a₁) τ) γ s' := by
            refine Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (abs_le.mp (hV_bound s')).1 ENNReal.toReal_nonneg
  have hQ_ge : M₀ / (1 - γ) + 1 ≤ optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) := by
    rw [optQFn_apply, Function.update_self]
    have hmul : -(γ * (M₀ / (1 - γ))) ≤
        γ * ∑ s' : S, (kernel (s, a₁) s').toReal *
          optValueFn kernel (Function.update r (s, a₁) τ) γ s' := by
      have h := mul_le_mul_of_nonneg_left hsum_ge hγ0
      linarith
    have hτ_diff : τ - γ * (M₀ / (1 - γ)) = M₀ / (1 - γ) + 1 := by
      dsimp only [τ]
      field_simp [h1γ.ne']
      ring
    linarith
  have hVs_le : optValueFn kernel (Function.update r (s, a₁) τ) γ s ≤ M₀ / (1 - γ) :=
    (abs_le.mp (hV_bound s)).2
  linarith

private lemma S_hit_bddBelow {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) {a₁ a₂ : A} (hne : a₁ ≠ a₂) :
    BddBelow {τ : ℝ | optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) =
      optValueFn kernel (Function.update r (s, a₁) τ) γ s} := by
  classical
  cases nonempty_fintype A
  let M₀ : ℝ := ∑ q : S × A, |r q|
  have hM₀_nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hr_bound : ∀ q : S × A, |r q| ≤ M₀ := fun q ↦
    Finset.single_le_sum (fun p _ ↦ abs_nonneg (r p)) (Finset.mem_univ q)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  refine ⟨-((1 + γ) * M₀ / (1 - γ)), fun τ hτ ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hτ
  by_cases hτM : M₀ < τ
  · have hneg : -((1 + γ) * M₀ / (1 - γ)) ≤ 0 :=
      Left.neg_nonpos_iff.mpr (by positivity)
    linarith
  push Not at hτM
  let π_no : S → A := fun _ ↦ a₂
  have hrew_no : policyReward (Function.update r (s, a₁) τ) π_no = policyReward r π_no := by
    ext s'
    simp only [policyReward_apply]
    have hne' : (s', π_no s') ≠ (s, a₁) := by
      intro h
      rcases Prod.ext_iff.mp h with ⟨_, ha⟩
      exact hne ha.symm
    rw [Function.update_of_ne hne']
  have hV_no : valueFn kernel (Function.update r (s, a₁) τ) γ π_no = valueFn kernel r γ π_no := by
    change neumannSeriesMatrix (stateMatrix kernel π_no) γ *ᵥ
        policyReward (Function.update r (s, a₁) τ) π_no =
      neumannSeriesMatrix (stateMatrix kernel π_no) γ *ᵥ policyReward r π_no
    rw [hrew_no]
  have hlo : -(M₀ / (1 - γ)) ≤ optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) := by
    have h1 : -(M₀ / (1 - γ)) ≤ valueFn kernel r γ π_no s :=
      (abs_le.mp (abs_valueFn_le kernel r hγ0 hγ1 hM₀_nonneg hr_bound π_no s)).1
    have h2 : valueFn kernel r γ π_no s =
        qFn kernel (Function.update r (s, a₁) τ) γ π_no (s, a₂) := by
      rw [← hV_no]
      have hq := qFn_apply_policy kernel (Function.update r (s, a₁) τ) hγ0 hγ1 π_no s
      simpa [π_no] using hq.symm
    have h3 : qFn kernel (Function.update r (s, a₁) τ) γ π_no (s, a₂) ≤
        optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₂) :=
      qFn_le_optQFn kernel (Function.update r (s, a₁) τ) hγ0 hγ1 π_no (s, a₂)
    have h4 : optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₂) ≤
        optValueFn kernel (Function.update r (s, a₁) τ) γ s :=
      optQFn_le_optValueFn kernel (Function.update r (s, a₁) τ) hγ0 hγ1 s a₂
    linarith
  have hr_le_M : ∀ q : S × A, Function.update r (s, a₁) τ q ≤ M₀ := by
    intro q
    by_cases hq : q = (s, a₁)
    · subst hq
      simpa using hτM
    · rw [Function.update_of_ne hq]
      exact (le_abs_self (r q)).trans (hr_bound q)
  have hV_le : ∀ s' : S,
      optValueFn kernel (Function.update r (s, a₁) τ) γ s' ≤ M₀ / (1 - γ) := by
    intro s'
    calc
      optValueFn kernel (Function.update r (s, a₁) τ) γ s'
        ≤ optValueFn kernel (fun _ ↦ M₀) γ s' :=
            optValueFn_mono_reward kernel hr_le_M hγ0 hγ1 s'
      _ ≤ M₀ / (1 - γ) :=
            (abs_le.mp (abs_optValueFn_le' kernel (fun _ ↦ M₀) hγ0 hγ1 hM₀_nonneg
              (fun _ ↦ abs_of_nonneg hM₀_nonneg |>.le) s')).2
  have hsum_le :
      ∑ s' : S, (kernel (s, a₁) s').toReal *
          optValueFn kernel (Function.update r (s, a₁) τ) γ s' ≤ M₀ / (1 - γ) := by
    calc
      ∑ s' : S, (kernel (s, a₁) s').toReal *
          optValueFn kernel (Function.update r (s, a₁) τ) γ s'
        ≤ ∑ s' : S, (kernel (s, a₁) s').toReal * (M₀ / (1 - γ)) :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hV_le s') ENNReal.toReal_nonneg
      _ = M₀ / (1 - γ) := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
  have hhi : optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) ≤
      τ + γ * (M₀ / (1 - γ)) := by
    rw [optQFn_apply, Function.update_self]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hsum_le hγ0) τ
  have hcomb : -(M₀ / (1 - γ)) ≤ τ + γ * (M₀ / (1 - γ)) := hlo.trans hhi
  have hid : -((1 + γ) * M₀ / (1 - γ)) = -(M₀ / (1 - γ)) - γ * (M₀ / (1 - γ)) := by
    field_simp [h1γ.ne']
    ring
  linarith

private lemma hit_upward_strict {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) (a₁ : A) {τ₀ τ : ℝ}
    (hτ₀ : optQFn kernel (Function.update r (s, a₁) τ₀) γ (s, a₁) =
      optValueFn kernel (Function.update r (s, a₁) τ₀) γ s)
    (hlt : τ₀ < τ) :
    ∀ a : A, a ≠ a₁ →
      optQFn kernel (Function.update r (s, a₁) τ) γ (s, a) <
        optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) := by
  classical
  cases nonempty_fintype A
  intro a ha_ne
  by_contra hnot
  push Not at hnot
  have hle_V : optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) ≤
      optValueFn kernel (Function.update r (s, a₁) τ) γ s :=
    optQFn_le_optValueFn kernel (Function.update r (s, a₁) τ) hγ0 hγ1 s a₁
  have hπ_exists : ∃ π' : S → A, π' s ≠ a₁ ∧
      ∀ s' : S, optQFn kernel (Function.update r (s, a₁) τ) γ (s', π' s') =
        optValueFn kernel (Function.update r (s, a₁) τ) γ s' := by
    let π := optPolicy kernel (Function.update r (s, a₁) τ) γ
    by_cases hπs : π s = a₁
    · refine ⟨Function.update π s a, ?_, fun s' ↦ ?_⟩
      · simpa using ha_ne
      · by_cases hs' : s' = s
        · rw [hs', Function.update_self]
          have hopt := optValueFn_eq_optQFn_optPolicy kernel (Function.update r (s, a₁) τ)
            hγ0 hγ1 s
          change optValueFn kernel (Function.update r (s, a₁) τ) γ s =
            optQFn kernel (Function.update r (s, a₁) τ) γ (s, π s) at hopt
          rw [hπs] at hopt
          have hle_a := optQFn_le_optValueFn kernel (Function.update r (s, a₁) τ) hγ0 hγ1 s a
          linarith
        · rw [Function.update_of_ne hs']
          exact (optValueFn_eq_optQFn_optPolicy kernel (Function.update r (s, a₁) τ)
            hγ0 hγ1 s').symm
    · refine ⟨π, hπs, fun s' ↦ ?_⟩
      exact (optValueFn_eq_optQFn_optPolicy kernel (Function.update r (s, a₁) τ)
        hγ0 hγ1 s').symm
  rcases hπ_exists with ⟨π', hπ'_ne, hπ'_opt⟩
  have hfixed :
      (1 - γ • stateMatrix kernel π') *ᵥ optValueFn kernel (Function.update r (s, a₁) τ) γ =
        policyReward (Function.update r (s, a₁) τ) π' := by
    ext s'
    rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hq := hπ'_opt s'
    rw [optQFn_apply] at hq
    simp only [policyReward_apply, mulVec, dotProduct, stateMatrix_apply]
    linarith
  have hPπ' := isStochasticMatrix_stateMatrix kernel π'
  have hV_val : optValueFn kernel (Function.update r (s, a₁) τ) γ =
      valueFn kernel (Function.update r (s, a₁) τ) γ π' := by
    change optValueFn kernel (Function.update r (s, a₁) τ) γ =
      neumannSeriesMatrix (stateMatrix kernel π') γ *ᵥ policyReward (Function.update r (s, a₁) τ) π'
    rw [← hfixed, mulVec_mulVec, neumannSeriesMatrix_mul_one_sub_smul hPπ' hγ0 hγ1, one_mulVec]
  have hrew_eq : policyReward (Function.update r (s, a₁) τ) π' =
      policyReward (Function.update r (s, a₁) τ₀) π' :=
    policyReward_update_eq_of_ne r s a₁ τ τ₀ hπ'_ne
  have hV_le_τ₀ : ∀ s' : S,
      optValueFn kernel (Function.update r (s, a₁) τ) γ s' ≤
        optValueFn kernel (Function.update r (s, a₁) τ₀) γ s' := by
    intro s'
    have h1 : optValueFn kernel (Function.update r (s, a₁) τ) γ s' =
        valueFn kernel (Function.update r (s, a₁) τ₀) γ π' s' := by
      rw [hV_val]
      change (neumannSeriesMatrix (stateMatrix kernel π') γ *ᵥ
          policyReward (Function.update r (s, a₁) τ) π') s' =
        (neumannSeriesMatrix (stateMatrix kernel π') γ *ᵥ
          policyReward (Function.update r (s, a₁) τ₀) π') s'
      rw [hrew_eq]
    rw [h1]
    exact valueFn_le_optValueFn kernel (Function.update r (s, a₁) τ₀) hγ0 hγ1 π' s'
  have hr_mono : ∀ p : S × A,
      Function.update r (s, a₁) τ₀ p ≤ Function.update r (s, a₁) τ p := by
    intro p
    by_cases hp : p = (s, a₁)
    · subst hp
      simpa using hlt.le
    · rw [Function.update_of_ne hp, Function.update_of_ne hp]
  have hV_eq : ∀ s' : S,
      optValueFn kernel (Function.update r (s, a₁) τ) γ s' =
        optValueFn kernel (Function.update r (s, a₁) τ₀) γ s' := fun s' ↦
    le_antisymm (hV_le_τ₀ s') (optValueFn_mono_reward kernel hr_mono hγ0 hγ1 s')
  have hQ_eq : optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) =
      (τ - τ₀) + optQFn kernel (Function.update r (s, a₁) τ₀) γ (s, a₁) := by
    rw [optQFn_apply, optQFn_apply, Function.update_self, Function.update_self]
    simp_rw [hV_eq]
    ring
  rw [hQ_eq, hτ₀, ← hV_eq s] at hle_V
  linarith

private lemma S_hit_isClosed {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) (a₁ : A) :
    IsClosed {τ : ℝ | optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) =
      optValueFn kernel (Function.update r (s, a₁) τ) γ s} := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let g : ℝ → ℝ := fun τ ↦
    optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) -
      optValueFn kernel (Function.update r (s, a₁) τ) γ s
  have hlip : LipschitzWith ⟨2 / (1 - γ), by positivity⟩ g := by
    refine LipschitzWith.of_dist_le_mul fun τ₁ τ₂ ↦ ?_
    have hr_diff : ∀ p : S × A,
        |Function.update r (s, a₁) τ₁ p - Function.update r (s, a₁) τ₂ p| ≤ |τ₁ - τ₂| := by
      intro p
      by_cases hp : p = (s, a₁)
      · subst hp
        simp
      · rw [Function.update_of_ne hp, Function.update_of_ne hp, sub_self, abs_zero]
        exact abs_nonneg _
    have hQ := abs_optQFn_sub_le kernel (Function.update r (s, a₁) τ₁)
      (Function.update r (s, a₁) τ₂) hγ0 hγ1 (abs_nonneg (τ₁ - τ₂)) hr_diff (s, a₁)
    have hV := abs_optValueFn_sub_le kernel (Function.update r (s, a₁) τ₁)
      (Function.update r (s, a₁) τ₂) hγ0 hγ1 (abs_nonneg (τ₁ - τ₂)) hr_diff s
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : g τ₁ - g τ₂ =
        (optQFn kernel (Function.update r (s, a₁) τ₁) γ (s, a₁) -
            optQFn kernel (Function.update r (s, a₁) τ₂) γ (s, a₁)) -
          (optValueFn kernel (Function.update r (s, a₁) τ₁) γ s -
            optValueFn kernel (Function.update r (s, a₁) τ₂) γ s) := by
      dsimp only [g]
      ring
    rw [hsub]
    calc
      |_ - _| ≤ |optQFn kernel (Function.update r (s, a₁) τ₁) γ (s, a₁) -
            optQFn kernel (Function.update r (s, a₁) τ₂) γ (s, a₁)| +
          |optValueFn kernel (Function.update r (s, a₁) τ₁) γ s -
            optValueFn kernel (Function.update r (s, a₁) τ₂) γ s| := abs_sub _ _
      _ ≤ |τ₁ - τ₂| / (1 - γ) + |τ₁ - τ₂| / (1 - γ) := add_le_add hQ hV
      _ = 2 / (1 - γ) * |τ₁ - τ₂| := by ring
  have hset : {τ : ℝ | optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) =
      optValueFn kernel (Function.update r (s, a₁) τ) γ s} = g ⁻¹' {0} := by
    ext τ
    simp [g, sub_eq_zero]
  rw [hset]
  exact isClosed_singleton.preimage hlip.continuous

/-- **Phase transition threshold (`arXiv:2005.12900v8`, `perturbation.tex`)**:
fixing all entries of `r` except `(s, a₁)`, let
`S_hit = {τ | Q_τ^*(s, a₁) = V_τ^*(s)}` and `τ_th = sInf S_hit`. Then `τ_th ∈ S_hit`,
`π_τ^*(s) ≠ a₁` and `V_τ^*` is constant on `(-∞, τ_th)`, while `a₁` is uniquely optimal at `s`
for all `τ > τ_th`. -/
theorem phaseTransition_threshold {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) {a₁ a₂ : A} (hne : a₁ ≠ a₂) :
    let S_hit := {τ : ℝ | optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) =
      optValueFn kernel (Function.update r (s, a₁) τ) γ s}
    let τ_th := sInf S_hit
    S_hit.Nonempty ∧ BddBelow S_hit ∧ τ_th ∈ S_hit ∧
      (∀ τ : ℝ, τ < τ_th →
        optPolicy kernel (Function.update r (s, a₁) τ) γ s ≠ a₁ ∧
        optValueFn kernel (Function.update r (s, a₁) τ) γ =
          optValueFn kernel (Function.update r (s, a₁) (τ_th - 1)) γ) ∧
      (∀ τ : ℝ, τ_th < τ →
        (∀ a : A, a ≠ a₁ →
          optQFn kernel (Function.update r (s, a₁) τ) γ (s, a) <
            optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁)) ∧
        optPolicy kernel (Function.update r (s, a₁) τ) γ s = a₁ ∧ τ ∈ S_hit) := by
  intro S_hit τ_th
  have hne_set : S_hit.Nonempty := S_hit_nonempty kernel r hγ0 hγ1 s a₁
  have hbdd : BddBelow S_hit := S_hit_bddBelow kernel r hγ0 hγ1 s hne
  have hclosed : IsClosed S_hit := S_hit_isClosed kernel r hγ0 hγ1 s a₁
  have hmem : τ_th ∈ S_hit := hclosed.csInf_mem hne_set hbdd
  refine ⟨hne_set, hbdd, hmem, ?_, ?_⟩
  · have hconst : ∀ τ : ℝ, τ < τ_th → ∀ τ' : ℝ,
        optPolicy kernel (Function.update r (s, a₁) τ) γ s ≠ a₁ ∧
        ∀ s' : S, optValueFn kernel (Function.update r (s, a₁) τ) γ s' ≤
          optValueFn kernel (Function.update r (s, a₁) τ') γ s' := by
      intro τ hlt τ'
      have hnot_mem : τ ∉ S_hit := notMem_of_lt_csInf hlt hbdd
      have hπ_ne : optPolicy kernel (Function.update r (s, a₁) τ) γ s ≠ a₁ := by
        intro heq
        apply hnot_mem
        simp only [S_hit, Set.mem_ofPred_eq]
        have hopt := optValueFn_eq_optQFn_optPolicy kernel (Function.update r (s, a₁) τ) hγ0 hγ1 s
        rw [heq] at hopt
        exact hopt.symm
      refine ⟨hπ_ne, fun s' ↦ ?_⟩
      let π := optPolicy kernel (Function.update r (s, a₁) τ) γ
      have h1 : optValueFn kernel (Function.update r (s, a₁) τ) γ s' =
          valueFn kernel (Function.update r (s, a₁) τ) γ π s' :=
        (congr_fun (valueFn_optPolicy_eq_optValueFn kernel
          (Function.update r (s, a₁) τ) hγ0 hγ1) s').symm
      have h2 : valueFn kernel (Function.update r (s, a₁) τ) γ π s' =
          valueFn kernel (Function.update r (s, a₁) τ') γ π s' := by
        change (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
            policyReward (Function.update r (s, a₁) τ) π) s' =
          (neumannSeriesMatrix (stateMatrix kernel π) γ *ᵥ
            policyReward (Function.update r (s, a₁) τ') π) s'
        rw [policyReward_update_eq_of_ne r s a₁ τ τ' hπ_ne]
      rw [h1, h2]
      exact valueFn_le_optValueFn kernel (Function.update r (s, a₁) τ') hγ0 hγ1 π s'
    intro τ hlt
    refine ⟨(hconst τ hlt τ).1, ?_⟩
    ext s'
    exact le_antisymm ((hconst τ hlt (τ_th - 1)).2 s')
      ((hconst (τ_th - 1) (by linarith) τ).2 s')
  · intro τ hgt
    have hstrict := hit_upward_strict kernel r hγ0 hγ1 s a₁ hmem hgt
    have hpol : optPolicy kernel (Function.update r (s, a₁) τ) γ s = a₁ := by
      by_contra hne_pol
      have hlt := hstrict (optPolicy kernel (Function.update r (s, a₁) τ) γ s) hne_pol
      have hopt := optValueFn_eq_optQFn_optPolicy kernel (Function.update r (s, a₁) τ) hγ0 hγ1 s
      have hle := optQFn_le_optValueFn kernel (Function.update r (s, a₁) τ) hγ0 hγ1 s a₁
      linarith
    refine ⟨hstrict, hpol, ?_⟩
    simp only [S_hit, Set.mem_ofPred_eq]
    have hopt := optValueFn_eq_optQFn_optPolicy kernel (Function.update r (s, a₁) τ) hγ0 hγ1 s
    rw [hpol] at hopt
    exact hopt.symm

end PhaseTransition

section MeasureBounds

private lemma stateActionMatrix_mulVec_eq {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq A] (kernel : S × A → PMF S) (π : S → A) (Q : S × A → ℝ) (p : S × A) :
    (stateActionMatrix kernel π *ᵥ Q) p =
      ∑ s'' : S, (kernel p s'').toReal * Q (s'', π s'') := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s'' _ ↦ ?_
  have hterm : ∀ a'' : A,
      stateActionMatrix kernel π p (s'', a'') * Q (s'', a'') =
        if a'' = π s'' then (kernel p s'').toReal * Q (s'', π s'') else 0 := by
    intro a''
    rw [stateActionMatrix_apply]
    split_ifs with ha
    · dsimp only at ha
      rw [ha]
    · simp
  simp_rw [hterm]
  simp

private lemma volume_tieBreak_I0_le {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (s : S) {a₁ a₂ : A} (hne : a₁ ≠ a₂) {ω : ℝ} (hω : 0 ≤ ω) :
    volume {τ : ℝ | |optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) -
        optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₂)| ≤ ω} ≤
      ENNReal.ofReal (3 * ω / (1 - γ)) := by
  classical
  cases nonempty_fintype A
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpt := phaseTransition_threshold kernel r hγ0 hγ1 s hne
  rcases hpt with ⟨hne_hit, hbdd_hit, hτ_th_mem, hbelow, habove⟩
  let S_hit := {τ : ℝ | optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) =
    optValueFn kernel (Function.update r (s, a₁) τ) γ s}
  let τ_th := sInf S_hit
  let I₀ : Set ℝ := {τ : ℝ | |optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) -
    optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₂)| ≤ ω}
  let I₁ : Set ℝ := {τ : ℝ | τ < τ_th} ∩ I₀
  let I₂ : Set ℝ := {τ : ℝ | τ_th ≤ τ} ∩ I₀
  have hI₀_sub : I₀ ⊆ I₁ ∪ I₂ := by
    intro τ hτ
    rcases lt_or_ge τ τ_th with hlt | hge
    · exact Or.inl ⟨hlt, hτ⟩
    · exact Or.inr ⟨hge, hτ⟩
  have hI₁_vol : volume I₁ ≤ ENNReal.ofReal (2 * ω) := by
    let V_ref := optValueFn kernel (Function.update r (s, a₁) (τ_th - 1)) γ
    let C₁ : ℝ := γ * ∑ s' : S, (kernel (s, a₁) s').toReal * V_ref s'
    let C₂ : ℝ := r (s, a₂) + γ * ∑ s' : S, (kernel (s, a₂) s').toReal * V_ref s'
    have hI₁_sub : I₁ ⊆ Set.Icc (C₂ - C₁ - ω) (C₂ - C₁ + ω) := by
      intro τ ⟨hlt, hI₀⟩
      have hV_eq := (hbelow τ hlt).2
      have hQ₁ : optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₁) = τ + C₁ := by
        rw [optQFn_apply, Function.update_self, hV_eq]
      have hQ₂ : optQFn kernel (Function.update r (s, a₁) τ) γ (s, a₂) = C₂ := by
        have hne_pair : (s, a₂) ≠ (s, a₁) := by
          intro h
          exact hne (Prod.ext_iff.mp h).2.symm
        rw [optQFn_apply, Function.update_of_ne hne_pair, hV_eq]
      simp only [Set.mem_ofPred_eq, I₀, hQ₁, hQ₂] at hI₀
      rw [abs_le] at hI₀
      refine ⟨by linarith, by linarith⟩
    calc
      volume I₁ ≤ volume (Set.Icc (C₂ - C₁ - ω) (C₂ - C₁ + ω)) := measure_mono hI₁_sub
      _ = ENNReal.ofReal (C₂ - C₁ + ω - (C₂ - C₁ - ω)) := Real.volume_Icc
      _ = ENNReal.ofReal (2 * ω) := by ring_nf
  have hI₂_vol : volume I₂ ≤ ENNReal.ofReal (ω / (1 - γ)) := by
    by_cases hI₂_ne : I₂.Nonempty
    · have hdiam : ∀ τ₁ ∈ I₂, ∀ τ₂ ∈ I₂, τ₁ ≤ τ₂ → τ₂ - τ₁ ≤ ω / (1 - γ) := by
        intro τ₁ ⟨hτ₁_ge, hτ₁_I₀⟩ τ₂ ⟨hτ₂_ge, hτ₂_I₀⟩ h12
        simp only [Set.mem_ofPred_eq] at hτ₁_ge hτ₂_ge
        have hτ₁_hit : τ₁ ∈ S_hit := by
          rcases eq_or_lt_of_le hτ₁_ge with rfl | hgt
          · exact hτ_th_mem
          · exact (habove τ₁ hgt).2.2
        have hτ₂_hit : τ₂ ∈ S_hit := by
          rcases eq_or_lt_of_le hτ₂_ge with rfl | hgt
          · exact hτ_th_mem
          · exact (habove τ₂ hgt).2.2
        let r₁ := Function.update r (s, a₁) τ₁
        let r₂ := Function.update r (s, a₁) τ₂
        let π₀ := optPolicy kernel r₂ γ
        let π' := Function.update π₀ s a₁
        let π₂ := Function.update π₀ s a₂
        have hπ'_opt : ∀ s' : S, optQFn kernel r₂ γ (s', π' s') = optValueFn kernel r₂ γ s' := by
          intro s'
          dsimp only [π']
          by_cases hs' : s' = s
          · rw [hs', Function.update_self]
            exact hτ₂_hit
          · rw [Function.update_of_ne hs']
            exact (optValueFn_eq_optQFn_optPolicy kernel r₂ hγ0 hγ1 s').symm
        have hQ₂_eq : (1 - γ • stateActionMatrix kernel π') *ᵥ optQFn kernel r₂ γ = r₂ := by
          ext ⟨s', a'⟩
          rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            stateActionMatrix_mulVec_eq]
          simp_rw [hπ'_opt]
          rw [optQFn_apply]
          ring
        have hdiff_mat : ∀ p : S × A,
            ((stateActionMatrix kernel π' - stateActionMatrix kernel π₂) *ᵥ
              optQFn kernel r₂ γ) p =
              (kernel p s).toReal * (optQFn kernel r₂ γ (s, a₁) - optQFn kernel r₂ γ (s, a₂)) := by
          intro p
          rw [sub_mulVec, Pi.sub_apply, stateActionMatrix_mulVec_eq, stateActionMatrix_mulVec_eq,
            ← Finset.sum_sub_distrib]
          have hterm : ∀ s'' : S,
              (kernel p s'').toReal * optQFn kernel r₂ γ (s'', π' s'') -
                (kernel p s'').toReal * optQFn kernel r₂ γ (s'', π₂ s'') =
                if s'' = s then
                  (kernel p s).toReal * (optQFn kernel r₂ γ (s, a₁) - optQFn kernel r₂ γ (s, a₂))
                else 0 := by
            intro s''
            by_cases hs'' : s'' = s
            · subst hs''
              simp only [π', π₂, Function.update_self, ↓reduceIte]
              ring
            · simp only [π', π₂, Function.update_of_ne hs'', hs'', ↓reduceIte, sub_self]
          simp_rw [hterm]
          simp
        have hdiff_bound : ∀ p : S × A,
            |((stateActionMatrix kernel π' - stateActionMatrix kernel π₂) *ᵥ
              optQFn kernel r₂ γ) p| ≤ ω := by
          intro p
          rw [hdiff_mat p, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          have hp_le_one : (kernel p s).toReal ≤ 1 :=
            (Finset.single_le_sum (fun s' _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ s)).trans_eq
              (sum_pmf_toReal (kernel p))
          have hI₀_le : |optQFn kernel r₂ γ (s, a₁) - optQFn kernel r₂ γ (s, a₂)| ≤ ω := hτ₂_I₀
          calc
            (kernel p s).toReal * |optQFn kernel r₂ γ (s, a₁) - optQFn kernel r₂ γ (s, a₂)|
              ≤ 1 * ω := mul_le_mul hp_le_one hI₀_le (abs_nonneg _) zero_le_one
            _ = ω := one_mul ω
        have hq₂_eq : (1 - γ • stateActionMatrix kernel π₂) *ᵥ qFn kernel r₂ γ π₂ = r₂ := by
          have h := qFn_eq_reward_add_qFn kernel r₂ hγ0 hγ1 π₂
          ext p
          rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hp := congr_fun h p
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp
          linarith
        have hres_eq :
            (1 - γ • stateActionMatrix kernel π₂) *ᵥ (optQFn kernel r₂ γ - qFn kernel r₂ γ π₂) =
              γ • ((stateActionMatrix kernel π' - stateActionMatrix kernel π₂) *ᵥ
                optQFn kernel r₂ γ) := by
          rw [mulVec_sub, hq₂_eq]
          conv_lhs => rhs; rw [← hQ₂_eq]
          ext p
          simp only [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hP₂ := isStochasticMatrix_stateActionMatrix kernel π₂
        have hst₂ := hP₂.isSubstochastic
        have hvec_eq : optQFn kernel r₂ γ - qFn kernel r₂ γ π₂ =
            neumannSeriesMatrix (stateActionMatrix kernel π₂) γ *ᵥ
              (γ • ((stateActionMatrix kernel π' - stateActionMatrix kernel π₂) *ᵥ
                optQFn kernel r₂ γ)) := by
          calc
            optQFn kernel r₂ γ - qFn kernel r₂ γ π₂
              = 1 *ᵥ (optQFn kernel r₂ γ - qFn kernel r₂ γ π₂) := (one_mulVec _).symm
            _ = (neumannSeriesMatrix (stateActionMatrix kernel π₂) γ *
                  (1 - γ • stateActionMatrix kernel π₂)) *ᵥ
                    (optQFn kernel r₂ γ - qFn kernel r₂ γ π₂) := by
                  rw [neumannSeriesMatrix_mul_one_sub_smul hP₂ hγ0 hγ1]
            _ = neumannSeriesMatrix (stateActionMatrix kernel π₂) γ *ᵥ
                  ((1 - γ • stateActionMatrix kernel π₂) *ᵥ
                    (optQFn kernel r₂ γ - qFn kernel r₂ γ π₂)) := (mulVec_mulVec _ _ _).symm
            _ = _ := by rw [hres_eq]
        have hQ₂_q₂ :
            |optQFn kernel r₂ γ (s, a₂) - qFn kernel r₂ γ π₂ (s, a₂)| ≤ γ * ω / (1 - γ) := by
          have h := abs_neumannSeriesMatrix_mulVec_le hst₂ hγ0 hγ1 (mul_nonneg hγ0 hω)
            (v := γ • ((stateActionMatrix kernel π' - stateActionMatrix kernel π₂) *ᵥ
              optQFn kernel r₂ γ))
            (fun p ↦ by
              rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hγ0]
              exact mul_le_mul_of_nonneg_left (hdiff_bound p) hγ0)
            (s, a₂)
          simpa [← hvec_eq] using h
        have hπ₂_ne : π₂ s ≠ a₁ := by
          simpa [π₂] using hne.symm
        have hq₂_eq_q₁ : qFn kernel r₂ γ π₂ (s, a₂) = qFn kernel r₁ γ π₂ (s, a₂) := by
          have hne_pair : (s, a₂) ≠ (s, a₁) := by
            intro h
            exact hne (Prod.ext_iff.mp h).2.symm
          have hrew : policyReward r₂ π₂ = policyReward r₁ π₂ :=
            policyReward_update_eq_of_ne r s a₁ τ₂ τ₁ hπ₂_ne
          have hV_eq : valueFn kernel r₂ γ π₂ = valueFn kernel r₁ γ π₂ := by
            change neumannSeriesMatrix (stateMatrix kernel π₂) γ *ᵥ policyReward r₂ π₂ =
              neumannSeriesMatrix (stateMatrix kernel π₂) γ *ᵥ policyReward r₁ π₂
            rw [hrew]
          rw [qFn_apply kernel r₂ hγ0 hγ1 π₂ s a₂, qFn_apply kernel r₁ hγ0 hγ1 π₂ s a₂]
          dsimp only [r₁, r₂]
          rw [Function.update_of_ne hne_pair, Function.update_of_ne hne_pair, hV_eq]
        have hQ₂_le_Q₁ :
            optQFn kernel r₂ γ (s, a₂) ≤ optQFn kernel r₁ γ (s, a₂) + γ * ω / (1 - γ) := by
          have h1 := (abs_le.mp hQ₂_q₂).2
          have h2 : qFn kernel r₁ γ π₂ (s, a₂) ≤ optQFn kernel r₁ γ (s, a₂) :=
            qFn_le_optQFn kernel r₁ hγ0 hγ1 π₂ (s, a₂)
          linarith
        have hr_mono : ∀ p : S × A, r₁ p ≤ r₂ p := by
          intro p
          by_cases hp : p = (s, a₁)
          · subst hp
            simpa [r₁, r₂] using h12
          · simp [r₁, r₂, Function.update_of_ne hp]
        have hQ₁_mono : τ₂ - τ₁ ≤ optQFn kernel r₂ γ (s, a₁) - optQFn kernel r₁ γ (s, a₁) := by
          rw [optQFn_apply, optQFn_apply]
          dsimp only [r₁, r₂]
          rw [Function.update_self, Function.update_self]
          have hsum_le :
              ∑ s' : S, (kernel (s, a₁) s').toReal * optValueFn kernel r₁ γ s' ≤
                ∑ s' : S, (kernel (s, a₁) s').toReal * optValueFn kernel r₂ γ s' :=
            Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left
              (optValueFn_mono_reward kernel hr_mono hγ0 hγ1 s') ENNReal.toReal_nonneg
          linarith [mul_le_mul_of_nonneg_left hsum_le hγ0]
        have hτ₁_le : optQFn kernel r₁ γ (s, a₂) ≤ optQFn kernel r₁ γ (s, a₁) := by
          have h := optQFn_le_optValueFn kernel r₁ hγ0 hγ1 s a₂
          have hhit : optQFn kernel r₁ γ (s, a₁) = optValueFn kernel r₁ γ s := hτ₁_hit
          linarith
        have hτ₂_gap : optQFn kernel r₂ γ (s, a₁) - optQFn kernel r₂ γ (s, a₂) ≤ ω :=
          (abs_le.mp hτ₂_I₀).2
        have hsum_ineq : τ₂ - τ₁ ≤ ω + γ * ω / (1 - γ) := by linarith
        have hid : ω + γ * ω / (1 - γ) = ω / (1 - γ) := by
          field_simp [h1γ.ne']
          ring
        linarith
      have hI₂_sub : I₂ ⊆ Set.Icc (sInf I₂) (sInf I₂ + ω / (1 - γ)) := by
        intro τ hτ
        have hbdd_I₂ : BddBelow I₂ := ⟨τ_th, fun x hx ↦ hx.1⟩
        refine ⟨csInf_le hbdd_I₂ hτ, ?_⟩
        have hle_sInf : τ - ω / (1 - γ) ≤ sInf I₂ := by
          refine le_csInf hI₂_ne fun τ₁ hτ₁ ↦ ?_
          rcases le_or_gt τ₁ τ with h12 | h21
          · have hd := hdiam τ₁ hτ₁ τ hτ h12
            linarith
          · have hω_nonneg : 0 ≤ ω / (1 - γ) := div_nonneg hω h1γ.le
            linarith
        linarith
      calc
        volume I₂ ≤ volume (Set.Icc (sInf I₂) (sInf I₂ + ω / (1 - γ))) := measure_mono hI₂_sub
        _ = ENNReal.ofReal (sInf I₂ + ω / (1 - γ) - sInf I₂) := Real.volume_Icc
        _ = ENNReal.ofReal (ω / (1 - γ)) := by ring_nf
    · rw [Set.not_nonempty_iff_eq_empty.mp hI₂_ne, measure_empty]
      exact bot_le
  have hsum_vol : ENNReal.ofReal (2 * ω) + ENNReal.ofReal (ω / (1 - γ)) ≤
      ENNReal.ofReal (3 * ω / (1 - γ)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2ω : 2 * ω ≤ 2 * ω / (1 - γ) := by
      rw [le_div_iff₀ h1γ]
      nlinarith [mul_nonneg (show 0 ≤ 2 * ω by linarith) hγ0]
    have h3ω : 3 * ω / (1 - γ) = 2 * ω / (1 - γ) + ω / (1 - γ) := by ring
    linarith
  calc
    volume I₀ ≤ volume (I₁ ∪ I₂) := measure_mono hI₀_sub
    _ ≤ volume I₁ + volume I₂ := measure_union_le I₁ I₂
    _ ≤ ENNReal.ofReal (2 * ω) + ENNReal.ofReal (ω / (1 - γ)) := add_le_add hI₁_vol hI₂_vol
    _ ≤ ENNReal.ofReal (3 * ω / (1 - γ)) := hsum_vol

end MeasureBounds

section TieBreakingMain

private lemma continuous_optQFn_perturbedReward {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (p : S × A) :
    Continuous (fun ζ : PertSample S A ↦ optQFn kernel (perturbedReward r ζ) γ p) := by
  cases nonempty_fintype A
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hlip : LipschitzWith ⟨(1 - γ)⁻¹, by positivity⟩
      (fun ζ : PertSample S A ↦ optQFn kernel (perturbedReward r ζ) γ p) := by
    refine LipschitzWith.of_dist_le_mul fun ζ₁ ζ₂ ↦ ?_
    have hr_diff : ∀ q : S × A,
        |perturbedReward r ζ₁ q - perturbedReward r ζ₂ q| ≤ dist ζ₁ ζ₂ := by
      intro q
      change |(r q + ζ₁ q) - (r q + ζ₂ q)| ≤ dist ζ₁ ζ₂
      have hsub : (r q + ζ₁ q) - (r q + ζ₂ q) = ζ₁ q - ζ₂ q := by ring
      rw [hsub, ← Real.dist_eq]
      exact dist_le_pi_dist ζ₁ ζ₂ q
    have hQ := abs_optQFn_sub_le kernel (perturbedReward r ζ₁) (perturbedReward r ζ₂)
      hγ0 hγ1 dist_nonneg hr_diff p
    rw [Real.dist_eq]
    change |optQFn kernel (perturbedReward r ζ₁) γ p - optQFn kernel (perturbedReward r ζ₂) γ p| ≤
      (1 - γ)⁻¹ * dist ζ₁ ζ₂
    simpa [div_eq_mul_inv, mul_comm] using hQ
  exact hlip.continuous

private lemma measurableSet_tieBreak_single_bad {S A : Type*} [Fintype S] [Finite A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ω : ℝ) :
    MeasurableSet {ζ : PertSample S A |
      ¬ ∀ s : S, ∀ a₁ a₂ : A, a₁ ≠ a₂ →
        ω < |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
          optQFn kernel (perturbedReward r ζ) γ (s, a₂)|} := by
  have hclosed : ∀ s : S, ∀ a₁ a₂ : A, MeasurableSet {ζ : PertSample S A |
      |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
        optQFn kernel (perturbedReward r ζ) γ (s, a₂)| ≤ ω} := fun s a₁ a₂ ↦ by
    have hcont : Continuous (fun ζ : PertSample S A ↦
        |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
          optQFn kernel (perturbedReward r ζ) γ (s, a₂)|) :=
      ((continuous_optQFn_perturbedReward kernel r hγ0 hγ1 (s, a₁)).sub
        (continuous_optQFn_perturbedReward kernel r hγ0 hγ1 (s, a₂))).abs
    exact isClosed_Iic.preimage hcont |>.measurableSet
  have heq : {ζ : PertSample S A |
      ¬ ∀ s : S, ∀ a₁ a₂ : A, a₁ ≠ a₂ →
        ω < |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
          optQFn kernel (perturbedReward r ζ) γ (s, a₂)|} =
      ⋃ s : S, ⋃ a₁ : A, ⋃ a₂ : A, ⋃ (_ : a₁ ≠ a₂),
        {ζ : PertSample S A |
          |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
            optQFn kernel (perturbedReward r ζ) γ (s, a₂)| ≤ ω} := by
    ext ζ
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun a₁ ↦
    MeasurableSet.iUnion fun a₂ ↦ MeasurableSet.iUnion fun _ ↦ hclosed s a₁ a₂

private lemma measurableSet_tieBreak_policy_good {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ω : ℝ} (hω : 0 ≤ ω) :
    MeasurableSet {ζ : PertSample S A |
      ∀ s : S, ∀ a : A, a ≠ optPolicy kernel (perturbedReward r ζ) γ s →
        ω < optQFn kernel (perturbedReward r ζ) γ (s, optPolicy kernel (perturbedReward r ζ) γ s) -
          optQFn kernel (perturbedReward r ζ) γ (s, a)} := by
  have heq : {ζ : PertSample S A |
      ∀ s : S, ∀ a : A, a ≠ optPolicy kernel (perturbedReward r ζ) γ s →
        ω < optQFn kernel (perturbedReward r ζ) γ (s, optPolicy kernel (perturbedReward r ζ) γ s) -
          optQFn kernel (perturbedReward r ζ) γ (s, a)} =
      ⋂ s : S, ⋃ a₁ : A, ⋂ a : A, ⋂ (_ : a ≠ a₁),
        {ζ : PertSample S A |
          ω < optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
            optQFn kernel (perturbedReward r ζ) γ (s, a)} := by
    ext ζ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro h s
      exact ⟨optPolicy kernel (perturbedReward r ζ) γ s, fun a ha ↦ h s a ha⟩
    · intro h s a ha
      have hpol : optPolicy kernel (perturbedReward r ζ) γ = fun s' ↦
          Classical.choose (h s') := by
        refine eq_optPolicy_of_strict_gap hγ0 hγ1 fun s' b hb ↦ ?_
        have hlt := (Classical.choose_spec (h s')) b hb
        linarith
      have hs_eq : optPolicy kernel (perturbedReward r ζ) γ s = Classical.choose (h s) :=
        congr_fun hpol s
      rw [hs_eq] at ha ⊢
      exact (Classical.choose_spec (h s)) a ha
  rw [heq]
  refine MeasurableSet.iInter fun s ↦ MeasurableSet.iUnion fun a₁ ↦
    MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun _ ↦ ?_
  have hcont : Continuous (fun ζ : PertSample S A ↦
      optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
        optQFn kernel (perturbedReward r ζ) γ (s, a)) :=
    (continuous_optQFn_perturbedReward kernel r hγ0 hγ1 (s, a₁)).sub
      (continuous_optQFn_perturbedReward kernel r hγ0 hγ1 (s, a))
  exact isOpen_Ioi.preimage hcont |>.measurableSet

private lemma tieBreak_single_bad_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) :
    let ω := ξ * δ * (1 - γ) / (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2)
    (perturbedRewardMeasure S A ξ).real {ζ : PertSample S A |
      ¬ ∀ s : S, ∀ a₁ a₂ : A, a₁ ≠ a₂ →
        ω < |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
          optQFn kernel (perturbedReward r ζ) γ (s, a₂)|} ≤ δ := by
  classical
  intro ω
  have hprob : IsProbabilityMeasure (perturbedRewardMeasure S A ξ) :=
    isProbabilityMeasure_perturbedRewardMeasure S A hξ
  by_cases hS : IsEmpty S
  · have hemp : {ζ : PertSample S A |
        ¬ ∀ s : S, ∀ a₁ a₂ : A, a₁ ≠ a₂ →
          ω < |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
            optQFn kernel (perturbedReward r ζ) γ (s, a₂)|} = ∅ := by
      ext ζ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro s
      exact hS.elim s
    rw [hemp, measureReal_empty]
    exact hδ.le
  rw [not_isEmpty_iff] at hS
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : (0 : ℝ) < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hω_nonneg : 0 ≤ ω := by
    dsimp only [ω]
    positivity
  let BadPair : S × A × A → Set (PertSample S A) := fun ⟨s, a₁, a₂⟩ ↦
    {ζ : PertSample S A |
      |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
        optQFn kernel (perturbedReward r ζ) γ (s, a₂)| ≤ ω}
  have hBadPair_meas : ∀ x : S × A × A, MeasurableSet (BadPair x) := by
    rintro ⟨s, a₁, a₂⟩
    have hcont : Continuous (fun ζ : PertSample S A ↦
        |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
          optQFn kernel (perturbedReward r ζ) γ (s, a₂)|) :=
      ((continuous_optQFn_perturbedReward kernel r hγ0 hγ1 (s, a₁)).sub
        (continuous_optQFn_perturbedReward kernel r hγ0 hγ1 (s, a₂))).abs
    exact isClosed_Iic.preimage hcont |>.measurableSet
  have hBadPair_le : ∀ x ∈ (Finset.univ : Finset (S × A × A)).filter (fun y ↦ y.2.1 ≠ y.2.2),
      (perturbedRewardMeasure S A ξ).real (BadPair x) ≤
        δ / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2) := by
    rintro ⟨s, a₁, a₂⟩ hx
    have hne : a₁ ≠ a₂ := (Finset.mem_filter.mp hx).2
    refine (perturbedRewardMeasure_real_le_of_slice_le hξ (s, a₁) (hBadPair_meas ⟨s, a₁, a₂⟩)
      (by positivity) fun ζ ↦ ?_)
    let r' : S × A → ℝ := perturbedReward r ζ
    have hupd : ∀ z : ℝ, perturbedReward r (Function.update ζ (s, a₁) z) =
        Function.update r' (s, a₁) (r (s, a₁) + z) := by
      intro z
      ext ⟨s', a'⟩
      by_cases hp : (s', a') = (s, a₁)
      · rcases Prod.ext_iff.mp hp with ⟨rfl, rfl⟩
        change r (s', a') + Function.update ζ (s', a') z (s', a') =
          Function.update r' (s', a') (r (s', a') + z) (s', a')
        simp
      · change r (s', a') + Function.update ζ (s, a₁) z (s', a') =
          Function.update r' (s, a₁) (r (s, a₁) + z) (s', a')
        rw [Function.update_of_ne hp, Function.update_of_ne hp]
        rfl
    let I₀ : Set ℝ :=
      {τ : ℝ | |optQFn kernel (Function.update r' (s, a₁) τ) γ (s, a₁) -
        optQFn kernel (Function.update r' (s, a₁) τ) γ (s, a₂)| ≤ ω}
    have hslice_eq :
        {z : ℝ | Function.update ζ (s, a₁) z ∈ BadPair (s, a₁, a₂)} =
          {z : ℝ | r (s, a₁) + z ∈ I₀} := by
      ext z
      simp only [Set.mem_ofPred_eq, BadPair, I₀, hupd z]
    rw [hslice_eq]
    have hvol := volume_tieBreak_I0_le kernel r' hγ0 hγ1 s hne hω_nonneg
    have hpre := uniformMeasure_real_preimage_add_le hξ (r (s, a₁)) I₀ (by positivity) hvol
    have hrate : (3 * ω / (1 - γ)) / ξ =
        δ / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2) := by
      dsimp only [ω]
      field_simp [hξ.ne', h1γ.ne', hS_pos.ne', hA_pos.ne']
    exact hpre.trans_eq hrate
  let idx := (Finset.univ : Finset (S × A × A)).filter (fun y ↦ y.2.1 ≠ y.2.2)
  have hsub : {ζ : PertSample S A |
      ¬ ∀ s : S, ∀ a₁ a₂ : A, a₁ ≠ a₂ →
        ω < |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
          optQFn kernel (perturbedReward r ζ) γ (s, a₂)|} ⊆
      ⋃ x ∈ idx, BadPair x := by
    intro ζ hζ
    simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hζ
    rcases hζ with ⟨s, a₁, a₂, hne, hle⟩
    refine Set.mem_iUnion₂.mpr ⟨(s, a₁, a₂), ?_, hle⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  calc
    (perturbedRewardMeasure S A ξ).real {ζ : PertSample S A |
        ¬ ∀ s : S, ∀ a₁ a₂ : A, a₁ ≠ a₂ →
          ω < |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
            optQFn kernel (perturbedReward r ζ) γ (s, a₂)|}
      ≤ (perturbedRewardMeasure S A ξ).real (⋃ x ∈ idx, BadPair x) :=
          measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x ∈ idx, (perturbedRewardMeasure S A ξ).real (BadPair x) :=
          measureReal_biUnion_finset_le idx BadPair
    _ ≤ ∑ _x ∈ idx, (δ / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2)) :=
          Finset.sum_le_sum hBadPair_le
    _ = (idx.card : ℝ) * (δ / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2) *
          (δ / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard_le : idx.card ≤ Fintype.card S * (Fintype.card A) ^ 2 := by
            calc
              idx.card ≤ (Finset.univ : Finset (S × A × A)).card := Finset.card_filter_le _ _
              _ = Fintype.card S * (Fintype.card A) ^ 2 := by
                    simp [Fintype.card_prod, sq]
          exact_mod_cast hcard_le
    _ = δ := by
          field_simp [hS_pos.ne', hA_pos.ne']

/-- **Stronger all-pairs tie-breaking (`arXiv:2005.12900v8`, `perturbation.tex`)**:
under `perturbedRewardMeasure S A ξ` (`ξ > 0`), with probability at least `1 - δ`, every state
`s` and every pair of distinct actions `a₁ ≠ a₂` satisfy
`|Q_p^*(s, a₁) - Q_p^*(s, a₂)| > ξ δ (1 - γ) / (3 |S| |A|^2)`. -/
theorem lem_tie_breaking_single {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) :
    let ω := ξ * δ * (1 - γ) / (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2)
    1 - δ ≤ (perturbedRewardMeasure S A ξ).real {ζ : PertSample S A |
      ∀ s : S, ∀ a₁ a₂ : A, a₁ ≠ a₂ →
        ω < |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
          optQFn kernel (perturbedReward r ζ) γ (s, a₂)|} := by
  intro ω
  have hprob : IsProbabilityMeasure (perturbedRewardMeasure S A ξ) :=
    isProbabilityMeasure_perturbedRewardMeasure S A hξ
  let Good := {ζ : PertSample S A |
    ∀ s : S, ∀ a₁ a₂ : A, a₁ ≠ a₂ →
      ω < |optQFn kernel (perturbedReward r ζ) γ (s, a₁) -
        optQFn kernel (perturbedReward r ζ) γ (s, a₂)|}
  have hmeas_bad : MeasurableSet Goodᶜ :=
    measurableSet_tieBreak_single_bad kernel r hγ0 hγ1 ω
  have hmeas_good : MeasurableSet Good := MeasurableSet.of_compl hmeas_bad
  have hbad : (perturbedRewardMeasure S A ξ).real Goodᶜ ≤ δ :=
    tieBreak_single_bad_le kernel r hγ0 hγ1 hξ hδ
  have hgood_eq : (perturbedRewardMeasure S A ξ).real Good =
      1 - (perturbedRewardMeasure S A ξ).real Goodᶜ := by
    rw [measureReal_compl hmeas_good]
    simp [measureReal_def]
  change 1 - δ ≤ (perturbedRewardMeasure S A ξ).real Good
  rw [hgood_eq]
  linarith

/-- **Lemma 6 for the true MDP (`arXiv:2005.12900v8`, `analysis_planning.tex:260-271`)**:
under `perturbedRewardMeasure S A ξ` (`ξ > 0`), with probability at least `1 - δ`, the perturbed
optimal policy `π_p^*` has a strict Q-value gap exceeding
`ξ δ (1 - γ) / (3 |S| |A|^2)` at every state `s` and suboptimal action `a ≠ π_p^*(s)`. -/
theorem lem_tie_breaking {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) :
    let ω := ξ * δ * (1 - γ) / (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2)
    1 - δ ≤ (perturbedRewardMeasure S A ξ).real {ζ : PertSample S A |
      ∀ s : S, ∀ a : A, a ≠ optPolicy kernel (perturbedReward r ζ) γ s →
        ω < optQFn kernel (perturbedReward r ζ) γ (s, optPolicy kernel (perturbedReward r ζ) γ s) -
          optQFn kernel (perturbedReward r ζ) γ (s, a)} := by
  intro ω
  have hprob : IsProbabilityMeasure (perturbedRewardMeasure S A ξ) :=
    isProbabilityMeasure_perturbedRewardMeasure S A hξ
  have hsingle := lem_tie_breaking_single kernel r hγ0 hγ1 hξ hδ
  refine hsingle.trans (measureReal_mono (fun ζ hζ ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq] at hζ ⊢
  intro s a ha
  have hstrict := hζ s (optPolicy kernel (perturbedReward r ζ) γ s) a ha.symm
  have hle : optQFn kernel (perturbedReward r ζ) γ (s, a) ≤
      optQFn kernel (perturbedReward r ζ) γ (s, optPolicy kernel (perturbedReward r ζ) γ s) := by
    rw [← optValueFn_eq_optQFn_optPolicy kernel (perturbedReward r ζ) hγ0 hγ1 s]
    exact optQFn_le_optValueFn kernel (perturbedReward r ζ) hγ0 hγ1 s a
  rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hstrict

/-- **Lemma 6 for fixed empirical sample `ω` (`arXiv:2005.12900v8`)**:
identical optimal-action gap separation bound for the empirical perturbed MDP
`M̂_p = (S, A, empKernel hN ω, r + ζ, γ)` under `perturbedRewardMeasure S A ξ`. -/
theorem lem_tie_breaking_empirical {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S]
    (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {N : ℕ} (hN : 0 < N) (ω_gen : GenSample S A N) {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) :
    let ω := ξ * δ * (1 - γ) / (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2)
    1 - δ ≤ (perturbedRewardMeasure S A ξ).real {ζ : PertSample S A |
      ∀ s : S, ∀ a : A, a ≠ optPolicy (empKernel hN ω_gen) (perturbedReward r ζ) γ s →
        ω < optQFn (empKernel hN ω_gen) (perturbedReward r ζ) γ
            (s, optPolicy (empKernel hN ω_gen) (perturbedReward r ζ) γ s) -
          optQFn (empKernel hN ω_gen) (perturbedReward r ζ) γ (s, a)} :=
  lem_tie_breaking (empKernel hN ω_gen) r hγ0 hγ1 hξ hδ

private lemma measurableSet_genProd {S A : Type*} [Finite S] [Finite A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {N : ℕ}
    {E : Set (GenSample S A N × PertSample S A)}
    (hslice : ∀ ω : GenSample S A N, MeasurableSet (Prod.mk ω ⁻¹' E)) :
    MeasurableSet E := by
  have heq : E = ⋃ ω : GenSample S A N, ({ω} ×ˢ (Prod.mk ω ⁻¹' E)) := by
    ext ⟨ω, ζ⟩
    simp [Set.mem_prod]
  rw [heq]
  exact MeasurableSet.iUnion fun ω ↦ (MeasurableSet.singleton ω).prod (hslice ω)

/-- **Joint-measure Lemma 6 for the empirical MDP (`arXiv:2005.12900v8`)**:
under `jointMeasure kernel N ξ` (`ξ > 0`), with probability at least `1 - δ`, the empirical
perturbed optimal policy `π̂_p^*` satisfies the strict Q-value gap exceeding
`ξ δ (1 - γ) / (3 |S| |A|^2)` at every state `s` and suboptimal action `a ≠ π̂_p^*(s)`. -/
theorem lem_tie_breaking_joint {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [DecidableEq S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (kernel : S × A → PMF S) (r : S × A → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {N : ℕ} (hN : 0 < N) {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 < δ) :
    let ω := ξ * δ * (1 - γ) / (3 * (Fintype.card S : ℝ) * (Fintype.card A : ℝ) ^ 2)
    1 - δ ≤ (jointMeasure kernel N ξ).real {x : GenSample S A N × PertSample S A |
      ∀ s : S, ∀ a : A, a ≠ optPolicy (empKernel hN x.1) (perturbedReward r x.2) γ s →
        ω < optQFn (empKernel hN x.1) (perturbedReward r x.2) γ
            (s, optPolicy (empKernel hN x.1) (perturbedReward r x.2) γ s) -
          optQFn (empKernel hN x.1) (perturbedReward r x.2) γ (s, a)} := by
  intro ω
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hω_nonneg : 0 ≤ ω := by
    dsimp only [ω]
    positivity
  have hprob_gen : IsProbabilityMeasure (genModelMeasure kernel N) :=
    isProbabilityMeasure_genModelMeasure kernel N
  have hprob_pert : IsProbabilityMeasure (perturbedRewardMeasure S A ξ) :=
    isProbabilityMeasure_perturbedRewardMeasure S A hξ
  have hprob_joint : IsProbabilityMeasure (jointMeasure kernel N ξ) :=
    isProbabilityMeasure_jointMeasure kernel N hξ
  let Good : Set (GenSample S A N × PertSample S A) :=
    {x : GenSample S A N × PertSample S A |
      ∀ s : S, ∀ a : A, a ≠ optPolicy (empKernel hN x.1) (perturbedReward r x.2) γ s →
        ω < optQFn (empKernel hN x.1) (perturbedReward r x.2) γ
            (s, optPolicy (empKernel hN x.1) (perturbedReward r x.2) γ s) -
          optQFn (empKernel hN x.1) (perturbedReward r x.2) γ (s, a)}
  let BadSingle : Set (GenSample S A N × PertSample S A) :=
    {x : GenSample S A N × PertSample S A |
      ¬ ∀ s : S, ∀ a₁ a₂ : A, a₁ ≠ a₂ →
        ω < |optQFn (empKernel hN x.1) (perturbedReward r x.2) γ (s, a₁) -
          optQFn (empKernel hN x.1) (perturbedReward r x.2) γ (s, a₂)|}
  have hBadSingle_meas : MeasurableSet BadSingle :=
    measurableSet_genProd fun ω_gen ↦
      measurableSet_tieBreak_single_bad (empKernel hN ω_gen) r hγ0 hγ1 ω
  have hGood_meas : MeasurableSet Good :=
    measurableSet_genProd fun ω_gen ↦
      measurableSet_tieBreak_policy_good (empKernel hN ω_gen) r hγ0 hγ1 hω_nonneg
  have hBadSingle_le : (jointMeasure kernel N ξ).real BadSingle ≤ δ := by
    change ((genModelMeasure kernel N).prod (perturbedRewardMeasure S A ξ)).real BadSingle ≤ δ
    refine measureReal_prod_le_of_forall_slice_le (genModelMeasure kernel N)
      (perturbedRewardMeasure S A ξ) hBadSingle_meas hδ.le fun ω_gen ↦ ?_
    exact tieBreak_single_bad_le (empKernel hN ω_gen) r hγ0 hγ1 hξ hδ
  have hcompl_sub : Goodᶜ ⊆ BadSingle := by
    intro ⟨ω_gen, ζ⟩ hmem
    simp only [Good, BadSingle, Set.mem_compl_iff, Set.mem_ofPred_eq] at hmem ⊢
    intro hall
    apply hmem
    intro s a ha
    have hstrict := hall s (optPolicy (empKernel hN ω_gen) (perturbedReward r ζ) γ s) a ha.symm
    have hle : optQFn (empKernel hN ω_gen) (perturbedReward r ζ) γ (s, a) ≤
        optQFn (empKernel hN ω_gen) (perturbedReward r ζ) γ
          (s, optPolicy (empKernel hN ω_gen) (perturbedReward r ζ) γ s) := by
      rw [← optValueFn_eq_optQFn_optPolicy (empKernel hN ω_gen) (perturbedReward r ζ) hγ0 hγ1 s]
      exact optQFn_le_optValueFn (empKernel hN ω_gen) (perturbedReward r ζ) hγ0 hγ1 s a
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hstrict
  have hbad_le : (jointMeasure kernel N ξ).real Goodᶜ ≤ δ :=
    (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans hBadSingle_le
  have hgood_eq : (jointMeasure kernel N ξ).real Good =
      1 - (jointMeasure kernel N ξ).real Goodᶜ := by
    rw [measureReal_compl hGood_meas]
    simp [measureReal_def]
  change 1 - δ ≤ (jointMeasure kernel N ξ).real Good
  rw [hgood_eq]
  linarith

end TieBreakingMain

end Papers.arxiv_2005_12900

end
