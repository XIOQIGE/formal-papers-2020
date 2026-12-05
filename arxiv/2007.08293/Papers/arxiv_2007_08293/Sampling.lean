module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Andreas Göbel, Martin S.
   Krejca, Marcus Pappik, "Polymer Dynamics via Cliques: New Conditions for Approximations",
   arXiv:2007.08293, https://arxiv.org/abs/2007.08293, DOI:
   https://doi.org/10.1016/j.tcs.2022.11.035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Probabilistic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2007_08293.Defs
public import Papers.arxiv_2007_08293.PolymerDynamics
public import TauCeti.Probability.MarkovChain.Simulation

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2007_08293.Truncation

/-!
# Gibbs Sampling and Clique Self-Reducibility Identities

Formalization of `thm:sampling` (`introduction.tex:143-157`, `appendix.tex:517-546`) and the
clique-based self-reducibility identities (`algorithmic.tex:121-158`) of *Polymer Dynamics via
Cliques: New Conditions for Approximations* (`arXiv:2007.08293`), proved under standard Lean
axioms.

## Main declarations

- Gibbs sampling (`thm:sampling`): `cliqueAlgStep`, `cliqueDynamicsStepCount`,
  `cliqueDynamicsAlg`, `measurable_cliqueDynamicsAlg_out`, `cliqueDynamicsAlg_map_eq`,
  `aemeasurable_cliqueDynamicsAlg_out`, `sampling_from_gibbs_explicit`, `gibbsSamplerAlg`,
  `sampling_from_gibbs`.
- Self-reducibility identities (`algorithmic.tex:121-158`): `selfReducibility_prod_eq`,
  `selfReducibilityRatio_bounds`, `measureReal_restricted_prefix_eq`, `prefixIndicator`,
  `hatSigma`, `approxPartitionEstimator`.

## Source correspondence

- `content/introduction.tex`: lines 143–157 (`thm:sampling`).
- `content/algorithmic.tex`: lines 121–158.
- `content/appendix.tex`: lines 517–546.

## Formalization Notes

None for the results in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2007_08293

/-! ### 0. Shared Polynomial and Measure Helpers -/

section Helpers

/-- Monotonicity of evaluation for natural-coefficient polynomials. -/
lemma nat_poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

/-- Both `m` and `⌈1 / ε⌉` are bounded by `m * ⌈1 / ε⌉` for `0 < m` and `0 < ε`. -/
lemma le_mul_ceil_inv {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    m ≤ m * Nat.ceil (1 / ε) ∧ Nat.ceil (1 / ε) ≤ m * Nat.ceil (1 / ε) := by
  have h1 : 1 ≤ Nat.ceil (1 / ε) := Nat.one_le_ceil_iff.mpr (one_div_pos.mpr hε)
  exact ⟨Nat.le_mul_of_pos_right m h1, Nat.le_mul_of_pos_left (Nat.ceil (1 / ε)) hm⟩

private lemma log_one_add_half_div_ge_local {m : ℕ} (hm : 0 < m) :
    1 / (3 * (m : ℝ)) ≤ Real.log (1 + 1 / (2 * (m : ℝ))) := by
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := Real.log_le_sub_one_of_pos
    (one_div_pos.mpr (by positivity : 0 < 1 + 1 / (2 * (m : ℝ))))
  rw [one_div, Real.log_inv,
    show (1 + 1 / (2 * (m : ℝ)))⁻¹ - 1 = -(1 / (2 * (m : ℝ) + 1)) by field_simp; ring] at hlog
  linarith [one_div_le_one_div_of_le (by positivity : 0 < 2 * (m : ℝ) + 1)
    (by linarith : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ))]

/-- If `Measure.map f μ = ν` with `ν` a discrete probability measure assigning positive mass to
every point, then `f` is a.e.-measurable. -/
lemma aemeasurable_of_map_eq_prob_of_pos {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure Ω} {ν : Measure α} [IsProbabilityMeasure ν]
    (hpos : ∀ a : α, 0 < ν {a}) {f : Ω → α} (hf : Measure.map f μ = ν) :
    AEMeasurable f μ := by
  rcases subsingleton_or_nontrivial α with _ | _
  · have hm : Measurable f := fun s _ ↦ by
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨y, hy⟩
      · simp
      · have hs : s = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun z ↦ (Subsingleton.elim z y).symm ▸ hy
        rw [hs]
        simp
    exact hm.aemeasurable
  · by_contra hnot
    have hμ0 : μ ≠ 0 := fun h0 ↦ by
      have h1 : ν Set.univ = 1 := measure_univ
      rw [← hf, h0, Measure.map_zero] at h1
      simp at h1
    have : Nonempty α := Measure.nonempty_of_not_aemeasurable hnot
    have hdir : Measure.map f μ = Measure.dirac Classical.ofNonempty :=
      Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ0
    let a0 : α := Classical.ofNonempty
    obtain ⟨b, hb⟩ := exists_ne a0
    have hdisj : Disjoint ({a0} : Set α) {b} := Set.disjoint_singleton.mpr hb.symm
    have hsum_le : ν {a0} + ν {b} ≤ 1 := by
      rw [← measure_union hdisj (measurableSet_singleton b)]
      exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have ha0_eq : ν {a0} = 1 := by
      rw [← hf, hdir, Measure.dirac_apply_of_mem (Set.mem_singleton _)]
    rw [ha0_eq] at hsum_le
    exact (lt_irrefl (1 : ℝ≥0∞))
      (lt_of_lt_of_le (ENNReal.lt_add_right ENNReal.one_ne_top (hpos b).ne') hsum_le)

/-- Every map whose pushforward is `(uniformFinPMF m hm).toMeasure` is a.e.-measurable. -/
lemma aemeasurable_drawClique_of_law {ΩStep : Type*} [MeasurableSpace ΩStep]
    {μ : Measure ΩStep} {m : ℕ} (hm : 0 < m) {drawClique : ΩStep → Fin m}
    (hdraw : Measure.map drawClique μ = (uniformFinPMF m hm).toMeasure) :
    AEMeasurable drawClique μ :=
  aemeasurable_of_map_eq_prob_of_pos (fun i ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i), uniformFinPMF_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top m)) hdraw

/-- Every map whose pushforward is `restrictedGibbsMeasure P B` is a.e.-measurable. -/
lemma aemeasurable_innerSampler_of_law {C ΩStep : Type*} [MeasurableSpace ΩStep]
    {μ : Measure ΩStep} (P : PolymerModel C) (B : Set C)
    {inner : ΩStep → RestrictedFamily P B}
    (hinner : Measure.map inner μ = restrictedGibbsMeasure P B) :
    AEMeasurable inner μ :=
  aemeasurable_of_map_eq_prob_of_pos (fun Γ ↦ by
    rw [restrictedGibbsMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton Γ),
      restrictedGibbsPMF_apply, ENNReal.ofReal_pos]
    exact div_pos (familyWeight_pos P Γ.toPolymerFamily) (restrictedPartitionFunction_pos P B))
    hinner

private lemma ae_all_fin_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {P : Fin n → Ω → Prop} :
    (∀ᵐ ω ∂μ, ∀ i : Fin n, P i ω) ↔ ∀ i : Fin n, ∀ᵐ ω ∂μ, P i ω :=
  ae_all_iff

private lemma ae_all_lt_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {μ : Measure Ω}
    {P : ℕ → Ω → Prop} :
    (∀ᵐ ω ∂μ, ∀ k ≤ n, P k ω) ↔ ∀ k ≤ n, ∀ᵐ ω ∂μ, P k ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hiff : ∀ ω, (∀ k ≤ n + 1, P k ω) ↔ (∀ k ≤ n, P k ω) ∧ P (n + 1) ω := fun ω ↦
      ⟨fun h ↦ ⟨fun k hk ↦ h k (hk.trans (Nat.le_succ n)), h (n + 1) le_rfl⟩,
       fun ⟨h1, h2⟩ k hk ↦ (Nat.le_succ_iff.mp hk).elim (h1 k) (fun h ↦ h ▸ h2)⟩
    simp_rw [hiff, eventually_and, ih]
    exact ⟨fun ⟨h1, h2⟩ k hk ↦ (Nat.le_succ_iff.mp hk).elim (h1 k) (fun h ↦ h ▸ h2),
      fun h ↦ ⟨fun k hk ↦ h k (hk.trans (Nat.le_succ n)), h (n + 1) le_rfl⟩⟩

end Helpers

/-! ### 1. Sampling from the Gibbs Distribution (`thm:sampling`) -/

section GibbsSampling

variable {C : Type*}

/-- One randomized transition step of polymer clique dynamics driven by a pair
`(u₁, u₂) : ΩStep × ΩStep` drawing clique index `i = drawClique u₁` and restricted family
`Γ' = innerSampler i u₂`. -/
noncomputable def cliqueAlgStep (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (drawClique : ΩStep → Fin m) (Γ : PolymerFamily P) (p : ΩStep × ΩStep) :
    PolymerFamily P :=
  let i := drawClique p.1
  cliqueStepTarget P (Λ.clique i) Γ (innerSampler i p.2)

lemma cliqueAlgStep_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) {ΩStep : Type*}
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (drawClique : ΩStep → Fin m) (Γ : PolymerFamily P) (p : ΩStep × ΩStep) :
    cliqueAlgStep P Λ innerSampler drawClique Γ p =
      cliqueStepTarget P (Λ.clique (drawClique p.1)) Γ
        (innerSampler (drawClique p.1) p.2) := by rfl

/-- Explicit polynomial upper bound on `kernelMixingTime (cliqueDynamicsKernel P Λ)` in terms of
clique-cover size `m`, `zMax` upper bound `Z`, log-potential bound `A` (`e^{-A} ≤ f ≤ e^A`), and
target error `ε ∈ (0, 1]`. -/
noncomputable def cliqueDynamicsStepCount (m : ℕ) (Z : ℝ) (A : ℕ) (ε : ℝ) : ℕ :=
  27 * m ^ 3 * Nat.ceil (max 1 Z) *
    (2 * m ^ 2 * Nat.ceil (max 1 Z) ^ 2 + 2 * A + 2) ^ 2 * Nat.ceil (1 / ε)

lemma cliqueDynamicsStepCount_def (m : ℕ) (Z : ℝ) (A : ℕ) (ε : ℝ) :
    cliqueDynamicsStepCount m Z A ε =
      27 * m ^ 3 * Nat.ceil (max 1 Z) *
        (2 * m ^ 2 * Nat.ceil (max 1 Z) ^ 2 + 2 * A + 2) ^ 2 * Nat.ceil (1 / ε) := by rfl

/-- Explicit `ProbAlg` running `steps ε` steps of `cliqueAlgStep` from `∅` at cost `stepTime` per
step. -/
noncomputable def cliqueDynamicsAlg (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (steps : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → ℕ) (stepTime : ℕ) :
    Computability.ProbAlg {ε : ℝ // 0 < ε ∧ ε ≤ 1} (ℕ → ΩStep × ΩStep) (PolymerFamily P) where
  out ε ω :=
    randomizedChain (fun _ ↦ (∅ : PolymerFamily P))
      (cliqueAlgStep P Λ innerSampler ops.drawClique) ω (steps ε)
  time ε _ := steps ε * stepTime

@[simp]
lemma cliqueDynamicsAlg_out (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (steps : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → ℕ) (stepTime : ℕ)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) (ω : ℕ → ΩStep × ΩStep) :
    (cliqueDynamicsAlg P Λ ops innerSampler steps stepTime).out ε ω =
      randomizedChain (fun _ ↦ (∅ : PolymerFamily P))
        (cliqueAlgStep P Λ innerSampler ops.drawClique) ω (steps ε) := by rfl

@[simp]
lemma cliqueDynamicsAlg_time (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (steps : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → ℕ) (stepTime : ℕ)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) (ω : ℕ → ΩStep × ΩStep) :
    (cliqueDynamicsAlg P Λ ops innerSampler steps stepTime).time ε ω =
      steps ε * stepTime := by rfl

/-- Joint measurability of `Function.uncurry (cliqueAlgStep ...)` when `drawClique` and
`innerSampler` are measurable. -/
lemma measurable_uncurry_cliqueAlgStep (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) {ΩStep : Type*} [MeasurableSpace ΩStep]
    {innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i)}
    {drawClique : ΩStep → Fin m} (hdraw : Measurable drawClique)
    (hinner : ∀ i, Measurable (innerSampler i)) :
    Measurable (Function.uncurry (cliqueAlgStep P Λ innerSampler drawClique)) := by
  let _ : Countable C := P.countable
  refine measurable_to_countable' fun Γ'' ↦ ?_
  have hpre :
      (Function.uncurry (cliqueAlgStep P Λ innerSampler drawClique)) ⁻¹' {Γ''} =
        ⋃ (Γ : PolymerFamily P) (i : Fin m),
          {Γ} ×ˢ ((drawClique ⁻¹' {i}) ×ˢ
            {y : ΩStep | cliqueStepTarget P (Λ.clique i) Γ (innerSampler i y) = Γ''}) := by
    ext ⟨Γ, x, y⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.uncurry_apply_pair,
      cliqueAlgStep_def, Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred]
    constructor
    · intro h
      exact ⟨Γ, drawClique x, rfl, rfl, h⟩
    · rintro ⟨Γ', i, rfl, rfl, h⟩
      exact h
  rw [hpre]
  refine MeasurableSet.iUnion fun Γ ↦ MeasurableSet.iUnion fun i ↦ ?_
  refine (measurableSet_singleton Γ).prod ?_
  refine (hdraw (measurableSet_singleton i)).prod ?_
  have htarget :
      Measurable (fun y ↦ cliqueStepTarget P (Λ.clique i) Γ (innerSampler i y)) :=
    (measurable_of_countable (cliqueStepTarget P (Λ.clique i) Γ)).comp (hinner i)
  exact htarget (measurableSet_singleton Γ'')

/-- Measurability of `(cliqueDynamicsAlg ...).out ε` when `drawClique` and `innerSampler` are
measurable. -/
theorem measurable_cliqueDynamicsAlg_out (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    {innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i)}
    (hdraw : Measurable ops.drawClique) (hinner : ∀ i, Measurable (innerSampler i))
    (steps : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → ℕ) (stepTime : ℕ)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    Measurable ((cliqueDynamicsAlg P Λ ops innerSampler steps stepTime).out ε) := by
  refine (measurable_pi_apply (steps ε)).comp ?_
  exact measurable_randomizedChain measurable_const
    (measurable_uncurry_cliqueAlgStep P Λ hdraw hinner)

private lemma cliqueAlgStep_map_eq_kernel (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ρ : Measure ΩStep) [IsProbabilityMeasure ρ]
    {innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i)}
    {drawClique : ΩStep → Fin m} (hdraw_meas : Measurable drawClique)
    (hinner_meas : ∀ i, Measurable (innerSampler i))
    (hdraw_law : Measure.map drawClique ρ = (uniformFinPMF m Λ.pos).toMeasure)
    (hinner_law : ∀ i, Measure.map (innerSampler i) ρ = restrictedGibbsMeasure P (Λ.clique i))
    (Γ : PolymerFamily P) :
    (ρ.prod ρ).map (cliqueAlgStep P Λ innerSampler drawClique Γ) =
      cliqueDynamicsKernel P Λ Γ := by
  let _ : Countable C := P.countable
  refine Measure.ext_of_singleton fun Γ'' ↦ ?_
  have hstep_meas : Measurable (cliqueAlgStep P Λ innerSampler drawClique Γ) :=
    (measurable_uncurry_cliqueAlgStep P Λ hdraw_meas hinner_meas).comp
      (measurable_const.prodMk measurable_id)
  rw [Measure.map_apply hstep_meas (measurableSet_singleton Γ''),
    Measure.prod_apply (hstep_meas (measurableSet_singleton Γ''))]
  let h : Fin m → ℝ≥0∞ := fun i ↦
    ρ {y | cliqueStepTarget P (Λ.clique i) Γ (innerSampler i y) = Γ''}
  have h_eq : ∀ i : Fin m, h i = cliqueStepPMF P Λ i Γ Γ'' := fun i ↦ by
    have hcomp : Measurable (cliqueStepTarget P (Λ.clique i) Γ ∘ innerSampler i) :=
      (measurable_of_countable _).comp (hinner_meas i)
    have h1 :
        h i = (ρ.map (cliqueStepTarget P (Λ.clique i) Γ ∘ innerSampler i)) {Γ''} := by
      rw [Measure.map_apply hcomp (measurableSet_singleton Γ'')]
      rfl
    rw [h1, ← Measure.map_map (measurable_of_countable _) (hinner_meas i), hinner_law i,
      restrictedGibbsMeasure_def, PMF.toMeasure_map _ _ (measurable_of_countable _),
      ← cliqueStepPMF_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton Γ'')]
  have hpre_eq : ∀ x : ΩStep,
      ρ (Prod.mk x ⁻¹' (cliqueAlgStep P Λ innerSampler drawClique Γ ⁻¹' {Γ''})) =
        h (drawClique x) := fun x ↦ rfl
  have hcomp_draw : (fun x ↦ h (drawClique x)) = h ∘ drawClique := rfl
  simp_rw [hpre_eq]
  rw [hcomp_draw, lintegral_comp (measurable_of_countable h) hdraw_meas, hdraw_law,
    lintegral_fintype]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    uniformFinPMF_apply, h_eq]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, ← cliqueDynamicsPMF_apply,
    cliqueDynamicsKernel_apply_singleton]

/-- Exact distribution identity for `cliqueDynamicsAlg`: starting from `∅`, after `steps ε`
transitions under `Measure.infinitePi (fun _ ↦ ops.stepMeasure.prod ops.stepMeasure)`, the output
law equals `((cliqueDynamicsKernel P Λ) ^ steps ε) ∅` (without assuming `Measurable` on
`ops.drawClique` or `innerSampler`). -/
theorem cliqueDynamicsAlg_map_eq (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (hinner_law : ∀ i, Measure.map (innerSampler i) ops.stepMeasure =
      restrictedGibbsMeasure P (Λ.clique i))
    (steps : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → ℕ) (stepTime : ℕ)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ ops.stepMeasure.prod ops.stepMeasure)
    Measure.map ((cliqueDynamicsAlg P Λ ops innerSampler steps stepTime).out ε) μ =
      ((cliqueDynamicsKernel P Λ) ^ steps ε : Kernel _ _) ∅ := by
  intro μ
  let _ : IsProbabilityMeasure ops.stepMeasure := ops.stepMeasure_prob
  have hdraw_ae : AEMeasurable ops.drawClique ops.stepMeasure :=
    aemeasurable_drawClique_of_law Λ.pos ops.drawClique_law
  have hinner_ae : ∀ i, AEMeasurable (innerSampler i) ops.stepMeasure := fun i ↦
    aemeasurable_innerSampler_of_law P (Λ.clique i) (hinner_law i)
  let draw' : ΩStep → Fin m := hdraw_ae.mk ops.drawClique
  let inner' : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i) :=
    fun i ↦ (hinner_ae i).mk (innerSampler i)
  have hdraw_meas : Measurable draw' := hdraw_ae.measurable_mk
  have hinner_meas : ∀ i, Measurable (inner' i) := fun i ↦ (hinner_ae i).measurable_mk
  have hdraw_law' :
      Measure.map draw' ops.stepMeasure = (uniformFinPMF m Λ.pos).toMeasure := by
    rw [← ops.drawClique_law]
    exact (Measure.map_congr hdraw_ae.ae_eq_mk).symm
  have hinner_law' : ∀ i,
      Measure.map (inner' i) ops.stepMeasure = restrictedGibbsMeasure P (Λ.clique i) := fun i ↦ by
    rw [← hinner_law i]
    exact (Measure.map_congr (hinner_ae i).ae_eq_mk).symm
  let g : ΩStep × ΩStep → PolymerFamily P := fun _ ↦ ∅
  let f' : PolymerFamily P → ΩStep × ΩStep → PolymerFamily P :=
    cliqueAlgStep P Λ inner' draw'
  have hchain_law :
      HasLaw (fun ω (n : ℕ) ↦ randomizedChain g f' (fun k ↦ ω k) n)
        (markovChainLaw (Measure.dirac ∅) (cliqueDynamicsKernel P Λ)) μ :=
    hasLaw_randomizedChain measurable_const
      (measurable_uncurry_cliqueAlgStep P Λ hdraw_meas hinner_meas)
      (fun k ↦ measurable_pi_apply k)
      (iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id))
      (fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩)
      (Measure.dirac ∅) (cliqueDynamicsKernel P Λ) (by simp)
      (cliqueAlgStep_map_eq_kernel P Λ ops.stepMeasure hdraw_meas hinner_meas
        hdraw_law' hinner_law')
  have hpath_law :
      HasLaw (fun ω : ℕ → ΩStep × ΩStep ↦ randomizedChain g f' (fun k ↦ ω k) (steps ε))
        (((cliqueDynamicsKernel P Λ) ^ steps ε : Kernel _ _) ∘ₘ Measure.dirac ∅) μ :=
    HasLaw.eval_markovChainLaw (Measure.dirac ∅) (cliqueDynamicsKernel P Λ) hchain_law (steps ε)
  have hae_coord : ∀ k ≤ steps ε,
      ∀ᵐ ω ∂μ, draw' (ω k).1 = ops.drawClique (ω k).1 ∧
        ∀ i : Fin m, inner' i (ω k).2 = innerSampler i (ω k).2 := fun k _ ↦ by
    have heval : MeasurePreserving (fun ω : ℕ → ΩStep × ΩStep ↦ ω k)
        μ (ops.stepMeasure.prod ops.stepMeasure) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ops.stepMeasure.prod ops.stepMeasure) k
    have hfst : MeasurePreserving (fun ω : ℕ → ΩStep × ΩStep ↦ (ω k).1) μ ops.stepMeasure :=
      measurePreserving_fst.comp heval
    have hsnd : MeasurePreserving (fun ω : ℕ → ΩStep × ΩStep ↦ (ω k).2) μ ops.stepMeasure :=
      measurePreserving_snd.comp heval
    have hae1 : ∀ᵐ ω ∂μ, draw' (ω k).1 = ops.drawClique (ω k).1 :=
      hfst.quasiMeasurePreserving.ae hdraw_ae.ae_eq_mk.symm
    have hae2 : ∀ᵐ ω ∂μ, ∀ i : Fin m, inner' i (ω k).2 = innerSampler i (ω k).2 :=
      ae_all_fin_iff.mpr fun i ↦ hsnd.quasiMeasurePreserving.ae (hinner_ae i).ae_eq_mk.symm
    filter_upwards [hae1, hae2] with ω h1 h2 using ⟨h1, h2⟩
  have hae_all : ∀ᵐ ω ∂μ, ∀ k ≤ steps ε, draw' (ω k).1 = ops.drawClique (ω k).1 ∧
      ∀ i : Fin m, inner' i (ω k).2 = innerSampler i (ω k).2 :=
    ae_all_lt_iff.mpr hae_coord
  have hae_chain :
      (fun ω ↦ randomizedChain g f' (fun k ↦ ω k) (steps ε)) =ᵐ[μ]
        (cliqueDynamicsAlg P Λ ops innerSampler steps stepTime).out ε := by
    filter_upwards [hae_all] with ω hω
    have hrec : ∀ k ≤ steps ε,
        randomizedChain g f' (fun j ↦ ω j) k =
          randomizedChain g (cliqueAlgStep P Λ innerSampler ops.drawClique) ω k := by
      intro k hk
      induction k with
      | zero => simp only [randomizedChain_zero]
      | succ k ih =>
        rw [randomizedChain_succ, randomizedChain_succ,
          ih (Nat.le_trans (Nat.le_succ k) hk)]
        obtain ⟨h1, h2⟩ := hω (k + 1) hk
        dsimp only [f', cliqueAlgStep]
        rw [h1, h2 (ops.drawClique (ω (k + 1)).1)]
    exact hrec (steps ε) le_rfl
  rw [← Measure.map_congr hae_chain, hpath_law.map_eq, Measure.dirac_bind
    (Kernel.measurable _)]

/-- A.e.-measurability of `(cliqueDynamicsAlg ...).out ε` under `ops.drawClique_law` and
`hinner_law`. -/
theorem aemeasurable_cliqueDynamicsAlg_out (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (hinner_law : ∀ i, Measure.map (innerSampler i) ops.stepMeasure =
      restrictedGibbsMeasure P (Λ.clique i))
    (steps : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → ℕ) (stepTime : ℕ)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    AEMeasurable ((cliqueDynamicsAlg P Λ ops innerSampler steps stepTime).out ε)
      (Measure.infinitePi (fun _ : ℕ ↦ ops.stepMeasure.prod ops.stepMeasure)) := by
  let _ : IsProbabilityMeasure ops.stepMeasure := ops.stepMeasure_prob
  have hdraw_ae : AEMeasurable ops.drawClique ops.stepMeasure :=
    aemeasurable_drawClique_of_law Λ.pos ops.drawClique_law
  have hinner_ae : ∀ i, AEMeasurable (innerSampler i) ops.stepMeasure := fun i ↦
    aemeasurable_innerSampler_of_law P (Λ.clique i) (hinner_law i)
  let draw' : ΩStep → Fin m := hdraw_ae.mk ops.drawClique
  let inner' : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i) :=
    fun i ↦ (hinner_ae i).mk (innerSampler i)
  let μ := Measure.infinitePi (fun _ : ℕ ↦ ops.stepMeasure.prod ops.stepMeasure)
  have hae_coord : ∀ k ≤ steps ε,
      ∀ᵐ ω ∂μ, draw' (ω k).1 = ops.drawClique (ω k).1 ∧
        ∀ i : Fin m, inner' i (ω k).2 = innerSampler i (ω k).2 := fun k _ ↦ by
    have heval : MeasurePreserving (fun ω : ℕ → ΩStep × ΩStep ↦ ω k)
        μ (ops.stepMeasure.prod ops.stepMeasure) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ops.stepMeasure.prod ops.stepMeasure) k
    have hfst : MeasurePreserving (fun ω : ℕ → ΩStep × ΩStep ↦ (ω k).1) μ ops.stepMeasure :=
      measurePreserving_fst.comp heval
    have hsnd : MeasurePreserving (fun ω : ℕ → ΩStep × ΩStep ↦ (ω k).2) μ ops.stepMeasure :=
      measurePreserving_snd.comp heval
    filter_upwards [hfst.quasiMeasurePreserving.ae hdraw_ae.ae_eq_mk.symm,
      ae_all_fin_iff.mpr fun i ↦ hsnd.quasiMeasurePreserving.ae (hinner_ae i).ae_eq_mk.symm]
      with ω h1 h2 using ⟨h1, h2⟩
  have hae_chain :
      (fun ω ↦ randomizedChain (fun _ ↦ (∅ : PolymerFamily P))
          (cliqueAlgStep P Λ inner' draw') ω (steps ε)) =ᵐ[μ]
        (cliqueDynamicsAlg P Λ ops innerSampler steps stepTime).out ε := by
    filter_upwards [ae_all_lt_iff.mpr hae_coord] with ω hω
    have hrec : ∀ k ≤ steps ε,
        randomizedChain (fun _ ↦ (∅ : PolymerFamily P))
            (cliqueAlgStep P Λ inner' draw') ω k =
          randomizedChain (fun _ ↦ (∅ : PolymerFamily P))
            (cliqueAlgStep P Λ innerSampler ops.drawClique) ω k := by
      intro k hk
      induction k with
      | zero => simp only [randomizedChain_zero]
      | succ k ih =>
        rw [randomizedChain_succ, randomizedChain_succ,
          ih (Nat.le_trans (Nat.le_succ k) hk)]
        obtain ⟨h1, h2⟩ := hω (k + 1) hk
        dsimp only [cliqueAlgStep]
        rw [h1, h2 (ops.drawClique (ω (k + 1)).1)]
    exact hrec (steps ε) le_rfl
  have hm : Measurable (fun ω ↦ randomizedChain (fun _ ↦ (∅ : PolymerFamily P))
      (cliqueAlgStep P Λ inner' draw') ω (steps ε)) :=
    (measurable_pi_apply (steps ε)).comp (measurable_randomizedChain measurable_const
      (measurable_uncurry_cliqueAlgStep P Λ hdraw_ae.measurable_mk
        fun i ↦ (hinner_ae i).measurable_mk))
  exact hm.aemeasurable.congr hae_chain

/-- Comparison showing `cliqueDynamicsStepCount m Z A ε` dominates the exact threshold in
`markov_chain_mixing_isEpsApproxDist`. -/
lemma cliqueDynamicsStepCount_ge_mixing_bound (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) {A : ℕ} {Z ε : ℝ} (hz : zMax P Λ ≤ Z) (hε : ε ∈ Set.Ioc 0 1) :
    Nat.ceil (Real.exp 1 *
        ((Real.log (2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 *
            (Real.exp (A : ℝ) / Real.exp (-(A : ℝ)))) + 2 * Real.log 2) ^ 2 /
          ((Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (1 / ((m : ℝ) * zMax P Λ))))) *
        Nat.ceil (max 0 (Real.log (1 / ε))) ≤
      cliqueDynamicsStepCount m Z A ε := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Λ.pos
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast Λ.pos
  have hz_ge : 1 ≤ zMax P Λ := one_le_zMax P Λ
  have hz_pos : 0 < zMax P Λ := zMax_pos P Λ
  let Zn : ℕ := Nat.ceil (max 1 Z)
  have hZn_ge_1 : (1 : ℝ) ≤ Zn := by
    exact_mod_cast (Nat.one_le_ceil_iff.mpr (by linarith [le_max_left 1 Z] : 0 < max 1 Z))
  have hZn_ge_z : zMax P Λ ≤ Zn :=
    hz.trans ((le_max_right 1 Z).trans (Nat.le_ceil (max 1 Z)))
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hexp_ratio :
      Real.exp (A : ℝ) / Real.exp (-(A : ℝ)) = Real.exp (2 * (A : ℝ)) := by
    rw [Real.exp_neg, div_inv_eq_mul, ← Real.exp_add, two_mul]
  have hnum_arg_pos : 0 < 2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 := by positivity
  have h1m : 1 ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm_ge
  have h1z : 1 ≤ zMax P Λ ^ 2 := one_le_pow₀ hz_ge
  have hnum_arg_ge : 1 ≤ 2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 := by nlinarith
  have hnum_exp_ge : 1 ≤ Real.exp (2 * (A : ℝ)) :=
    Real.one_le_exp (by positivity)
  have hnum_ge : 1 ≤ 2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 * Real.exp (2 * (A : ℝ)) := by nlinarith
  have hlog_num_nn :
      0 ≤ Real.log (2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 *
        (Real.exp (A : ℝ) / Real.exp (-(A : ℝ)))) + 2 * Real.log 2 := by
    rw [hexp_ratio]
    linarith [Real.log_nonneg hnum_ge]
  have hlog_num_le :
      Real.log (2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 *
          (Real.exp (A : ℝ) / Real.exp (-(A : ℝ)))) + 2 * Real.log 2 ≤
        2 * (m : ℝ) ^ 2 * (Zn : ℝ) ^ 2 + 2 * (A : ℝ) + 2 := by
    rw [hexp_ratio, Real.log_mul hnum_arg_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hlog_mz := Real.log_le_sub_one_of_pos hnum_arg_pos
    have hz_sq : zMax P Λ ^ 2 ≤ (Zn : ℝ) ^ 2 :=
      pow_le_pow_left₀ hz_pos.le hZn_ge_z 2
    nlinarith
  have hnum_sq_le :
      (Real.log (2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 *
          (Real.exp (A : ℝ) / Real.exp (-(A : ℝ)))) + 2 * Real.log 2) ^ 2 ≤
        (2 * (m : ℝ) ^ 2 * (Zn : ℝ) ^ 2 + 2 * (A : ℝ) + 2) ^ 2 :=
    pow_le_pow_left₀ hlog_num_nn hlog_num_le 2
  have hlog_den := log_one_add_half_div_ge_local Λ.pos
  have hden_ge :
      1 / (9 * (m : ℝ) ^ 3 * (Zn : ℝ)) ≤
        (Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (1 / ((m : ℝ) * zMax P Λ)) := by
    have h1 : (1 / (3 * (m : ℝ))) ^ 2 ≤ (Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog_den 2
    have h2 : 1 / ((m : ℝ) * (Zn : ℝ)) ≤ 1 / ((m : ℝ) * zMax P Λ) :=
      one_div_le_one_div_of_le (mul_pos hm_pos hz_pos)
        (mul_le_mul_of_nonneg_left hZn_ge_z hm_pos.le)
    calc 1 / (9 * (m : ℝ) ^ 3 * (Zn : ℝ))
        = (1 / (3 * (m : ℝ))) ^ 2 * (1 / ((m : ℝ) * (Zn : ℝ))) := by field_simp; ring
      _ ≤ (Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (1 / ((m : ℝ) * zMax P Λ)) :=
        mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
  have hB_le :
      Real.exp 1 *
          ((Real.log (2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 *
              (Real.exp (A : ℝ) / Real.exp (-(A : ℝ)))) + 2 * Real.log 2) ^ 2 /
            ((Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (1 / ((m : ℝ) * zMax P Λ)))) ≤
        ((27 * m ^ 3 * Zn * (2 * m ^ 2 * Zn ^ 2 + 2 * A + 2) ^ 2 : ℕ) : ℝ) := by
    have hexp1_le : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hdiv_le :
        (Real.log (2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 *
            (Real.exp (A : ℝ) / Real.exp (-(A : ℝ)))) + 2 * Real.log 2) ^ 2 /
          ((Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (1 / ((m : ℝ) * zMax P Λ))) ≤
          9 * (m : ℝ) ^ 3 * (Zn : ℝ) *
            (2 * (m : ℝ) ^ 2 * (Zn : ℝ) ^ 2 + 2 * (A : ℝ) + 2) ^ 2 := by
      refine (div_le_div₀ (by positivity) hnum_sq_le (by positivity) hden_ge).trans_eq ?_
      field_simp
    push_cast
    calc Real.exp 1 * _ ≤ 3 * (9 * (m : ℝ) ^ 3 * (Zn : ℝ) *
            (2 * (m : ℝ) ^ 2 * (Zn : ℝ) ^ 2 + 2 * (A : ℝ) + 2) ^ 2) :=
          mul_le_mul hexp1_le hdiv_le (by positivity) (by norm_num)
      _ = _ := by ring
  have hceil_B :
      Nat.ceil (Real.exp 1 *
        ((Real.log (2 * (m : ℝ) ^ 2 * zMax P Λ ^ 2 *
            (Real.exp (A : ℝ) / Real.exp (-(A : ℝ)))) + 2 * Real.log 2) ^ 2 /
          ((Real.log (1 + 1 / (2 * (m : ℝ)))) ^ 2 * (1 / ((m : ℝ) * zMax P Λ))))) ≤
        27 * m ^ 3 * Zn * (2 * m ^ 2 * Zn ^ 2 + 2 * A + 2) ^ 2 :=
    Nat.ceil_le.mpr hB_le
  have hceil_eps : Nat.ceil (max 0 (Real.log (1 / ε))) ≤ Nat.ceil (1 / ε) := by
    refine Nat.ceil_mono (max_le (div_nonneg zero_le_one hε.1.le) ?_)
    linarith [Real.log_le_sub_one_of_pos (one_div_pos.mpr hε.1)]
  rw [cliqueDynamicsStepCount_def]
  exact Nat.mul_le_mul hceil_B hceil_eps

/-- Uniform polynomial upper bound on `cliqueDynamicsStepCount m Z A ε` in terms of
`m * Nat.ceil (1 / ε)` for all `1 ≤ m`, `Z ≤ pz.eval m`, `A ≤ pf.eval m`, and `ε ∈ (0, 1]`. -/
lemma cliqueDynamicsStepCount_le_poly (pz pf : Polynomial ℕ) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ}, 0 < m → ∀ {Z : ℝ} {A : ℕ},
      Z ≤ ((pz.eval m : ℕ) : ℝ) → A ≤ pf.eval m →
      ∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1},
        cliqueDynamicsStepCount m Z A ε.1 ≤ p.eval (m * Nat.ceil (1 / ε.1)) := by
  let pz' : Polynomial ℕ := 1 + pz
  let p : Polynomial ℕ :=
    Polynomial.C 27 * Polynomial.X ^ 3 * pz' *
      (Polynomial.C 2 * Polynomial.X ^ 2 * pz' ^ 2 + Polynomial.C 2 * pf + Polynomial.C 2) ^ 2 *
      Polynomial.X
  refine ⟨p, fun {m} hm {Z A} hz hA ε ↦ ?_⟩
  let K : ℕ := m * Nat.ceil (1 / ε.1)
  have ⟨hmK, hεK⟩ := le_mul_ceil_inv hm ε.2.1
  have hZ_nat : Nat.ceil (max 1 Z) ≤ pz'.eval K := by
    have h1 : Nat.ceil (max 1 Z) ≤ 1 + pz.eval m := by
      refine Nat.ceil_le.mpr ?_
      push_cast
      exact max_le (by exact_mod_cast Nat.le_add_right 1 (pz.eval m))
        (hz.trans (by exact_mod_cast Nat.le_add_left (pz.eval m) 1))
    refine h1.trans ?_
    have h2 : 1 + pz.eval m = pz'.eval m := by simp [pz']
    rw [h2]
    exact nat_poly_eval_mono pz' hmK
  have hA_K : A ≤ pf.eval K := hA.trans (nat_poly_eval_mono pf hmK)
  rw [cliqueDynamicsStepCount_def]
  simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_add]
  gcongr

/-- Parameterized Gibbs sampling theorem (`thm:sampling`): any `steps : {ε // 0 < ε ≤ 1} → ℕ`
above `cliqueDynamicsStepCount` produces an `ε`-approximate sample of `gibbsMeasure P` in time
`steps ε * stepTime`. -/
theorem sampling_from_gibbs_explicit (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {f : C → ℝ} (hf : SatisfiesPMC P f) {ΩStep : Type*} [MeasurableSpace ΩStep]
    (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (hinner_law : ∀ i, Measure.map (innerSampler i) ops.stepMeasure =
      restrictedGibbsMeasure P (Λ.clique i))
    {Z : ℝ} {A : ℕ} (hz : zMax P Λ ≤ Z)
    (hf_bnd : ∀ γ, Real.exp (-(A : ℝ)) ≤ f γ ∧ f γ ≤ Real.exp (A : ℝ))
    (steps : {ε : ℝ // 0 < ε ∧ ε ≤ 1} → ℕ)
    (hsteps : ∀ ε, cliqueDynamicsStepCount m Z A ε.1 ≤ steps ε) (stepTime : ℕ)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ ops.stepMeasure.prod ops.stepMeasure)
    IsEpsApproxDist (gibbsMeasure P)
      (Measure.map ((cliqueDynamicsAlg P Λ ops innerSampler steps stepTime).out ε) μ) ε.1 := by
  intro μ
  rw [cliqueDynamicsAlg_map_eq P Λ ops innerSampler hinner_law steps stepTime ε,
    isEpsApproxDist_iff, probTvDist_comm]
  exact isEpsApproxDist_iff.mp
    (markov_chain_mixing_isEpsApproxDist P Λ hf (Real.exp_pos (-(A : ℝ))) hf_bnd ε.2
      ((cliqueDynamicsStepCount_ge_mixing_bound P Λ hz ε.2).trans (hsteps ε)) ∅)

/-- Canonical Gibbs sampling algorithm (`thm:sampling`) running `kernelMixingTime` steps of
polymer clique dynamics from `∅`. -/
noncomputable def gibbsSamplerAlg (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i))
    (stepTime : ℕ) :
    Computability.ProbAlg {ε : ℝ // 0 < ε ∧ ε ≤ 1} (ℕ → ΩStep × ΩStep) (PolymerFamily P) :=
  cliqueDynamicsAlg P Λ ops innerSampler
    (fun ε ↦ kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε.1) stepTime

lemma gibbsSamplerAlg_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i)) (stepTime : ℕ) :
    gibbsSamplerAlg P Λ ops innerSampler stepTime =
      cliqueDynamicsAlg P Λ ops innerSampler
        (fun ε ↦ kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε.1) stepTime := by
  rfl

@[simp]
lemma gibbsSamplerAlg_out (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i)) (stepTime : ℕ)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) (ω : ℕ → ΩStep × ΩStep) :
    (gibbsSamplerAlg P Λ ops innerSampler stepTime).out ε ω =
      randomizedChain (fun _ ↦ (∅ : PolymerFamily P))
        (cliqueAlgStep P Λ innerSampler ops.drawClique) ω
        (kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε.1) := by rfl

@[simp]
lemma gibbsSamplerAlg_time (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep)
    (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i)) (stepTime : ℕ)
    (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) (ω : ℕ → ΩStep × ΩStep) :
    (gibbsSamplerAlg P Λ ops innerSampler stepTime).time ε ω =
      kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε.1 * stepTime := by rfl

/-- Uniform approximate Gibbs sampling theorem (`thm:sampling`, `introduction.tex:143-157`,
`appendix.tex:517-546`): given polynomial bounds `pf, pz, pi, po`, there exists a single polynomial
`q` such that for every polymer model `P`, clique cover `Λ`, bounded `SatisfiesPMC` potential `f`,
oracle `ops`, and exact clique sampler `innerSampler` meeting those bounds, `gibbsSamplerAlg`
produces an `ε`-approximate sample of `gibbsMeasure P` in time at most
`q.eval (m * ⌈1 / ε⌉)`. -/
theorem sampling_from_gibbs (pf pz pi po : Polynomial ℕ) :
    ∃ q : Polynomial ℕ, ∀ {C : Type*} (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
      {f : C → ℝ},
      SatisfiesPMC P f →
      (∀ γ, Real.exp (-((pf.eval m : ℕ) : ℝ)) ≤ f γ ∧ f γ ≤ Real.exp ((pf.eval m : ℕ) : ℝ)) →
      zMax P Λ ≤ ((pz.eval m : ℕ) : ℝ) →
      ∀ {ΩStep : Type*} [MeasurableSpace ΩStep] (ops : PolymerOracleAlg P Λ ΩStep),
        ops.primTime ≤ po.eval m →
        ∀ (innerSampler : ∀ i : Fin m, ΩStep → RestrictedFamily P (Λ.clique i)),
          (∀ i, Measure.map (innerSampler i) ops.stepMeasure =
            restrictedGibbsMeasure P (Λ.clique i)) →
          ∀ (innerTime : ℕ), innerTime ≤ pi.eval m →
            let μ := Measure.infinitePi (fun _ : ℕ ↦ ops.stepMeasure.prod ops.stepMeasure)
            let alg :=
              gibbsSamplerAlg P Λ ops innerSampler (innerTime + (m + 3) * ops.primTime)
            (∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1},
              IsEpsApproxDist (gibbsMeasure P) (Measure.map (alg.out ε) μ) ε.1) ∧
            (∀ (ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1}) (ω : ℕ → ΩStep × ΩStep),
              alg.time ε ω ≤ q.eval (m * Nat.ceil (1 / ε.1))) := by
  obtain ⟨ps, hps⟩ := cliqueDynamicsStepCount_le_poly pz pf
  let q : Polynomial ℕ := ps * (pi + (Polynomial.X + Polynomial.C 3) * po)
  refine ⟨q, ?_⟩
  intro C P m Λ f hf hpf hpz ΩStep _ ops hpo innerSampler hinner_law innerTime hpi
  let stepTime : ℕ := innerTime + (m + 3) * ops.primTime
  let alg := gibbsSamplerAlg P Λ ops innerSampler stepTime
  have hex : ∀ ε : {ε : ℝ // 0 < ε ∧ ε ≤ 1},
      ∃ t : ℕ, ∀ Γ : PolymerFamily P,
        probTvDist (((cliqueDynamicsKernel P Λ) ^ t : Kernel _ _) Γ) (gibbsMeasure P) ≤ ε.1 :=
    fun ε ↦ ⟨cliqueDynamicsStepCount m (zMax P Λ) (pf.eval m) ε.1, fun Γ ↦
      isEpsApproxDist_iff.mp
        (markov_chain_mixing_isEpsApproxDist P Λ hf (Real.exp_pos (-((pf.eval m : ℕ) : ℝ))) hpf
          ε.2 (cliqueDynamicsStepCount_ge_mixing_bound P Λ le_rfl ε.2) Γ)⟩
  refine ⟨fun ε ↦ ?_, fun ε ω ↦ ?_⟩
  · rw [gibbsSamplerAlg_def,
      cliqueDynamicsAlg_map_eq P Λ ops innerSampler hinner_law _ stepTime ε,
      isEpsApproxDist_iff, probTvDist_comm]
    exact probTvDist_kernelMixingTime_le (hex ε) ∅
  · have hmix_le :
        kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε.1 ≤
          cliqueDynamicsStepCount m ((pz.eval m : ℕ) : ℝ) (pf.eval m) ε.1 :=
      kernelMixingTime_le fun Γ ↦
        isEpsApproxDist_iff.mp
          (markov_chain_mixing_isEpsApproxDist P Λ hf (Real.exp_pos (-((pf.eval m : ℕ) : ℝ))) hpf
            ε.2 (cliqueDynamicsStepCount_ge_mixing_bound P Λ hpz ε.2) Γ)
    let K : ℕ := m * Nat.ceil (1 / ε.1)
    have hmK : m ≤ K := (le_mul_ceil_inv Λ.pos ε.2.1).1
    have hstep_le : stepTime ≤ (pi + (Polynomial.X + Polynomial.C 3) * po).eval K := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
        stepTime]
      exact Nat.add_le_add (hpi.trans (nat_poly_eval_mono pi hmK))
        (Nat.mul_le_mul (Nat.add_le_add_right hmK 3) (hpo.trans (nat_poly_eval_mono po hmK)))
    calc alg.time ε ω
        = kernelMixingTime (cliqueDynamicsKernel P Λ) (gibbsMeasure P) ε.1 * stepTime := rfl
      _ ≤ cliqueDynamicsStepCount m ((pz.eval m : ℕ) : ℝ) (pf.eval m) ε.1 * stepTime :=
          Nat.mul_le_mul_right _ hmix_le
      _ ≤ ps.eval K * (pi + (Polynomial.X + Polynomial.C 3) * po).eval K :=
          Nat.mul_le_mul (hps Λ.pos le_rfl le_rfl ε) hstep_le
      _ = q.eval K := by simp [q, Polynomial.eval_mul]

end GibbsSampling

/-! ### 2. Self-Reducibility Identities and Estimators (`algorithmic.tex:121-158`) -/

section SelfReducibilityIdentities

variable {C : Type*}

/-- Telescoping self-reducibility identity (`algorithmic.tex:130-133`):
`∏ i : Fin m, (selfReducibilityRatio P Λ i)⁻¹ = partitionFunction P`. -/
theorem selfReducibility_prod_eq (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) :
    ∏ i : Fin m, (selfReducibilityRatio P Λ i)⁻¹ = partitionFunction P := by
  have hpref : ∀ k ≤ m,
      ∏ i : Fin k,
        (restrictedPartitionFunction P (selfReducibilityPrefix Λ (i.1 + 1)) /
          restrictedPartitionFunction P (selfReducibilityPrefix Λ i.1)) =
        restrictedPartitionFunction P (selfReducibilityPrefix Λ k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk), mul_div_cancel₀ _
        (restrictedPartitionFunction_pos P _).ne']
  have h1 :
      (∏ i : Fin m, (selfReducibilityRatio P Λ i)⁻¹) =
        ∏ i : Fin m,
          (restrictedPartitionFunction P (selfReducibilityPrefix Λ (i.1 + 1)) /
            restrictedPartitionFunction P (selfReducibilityPrefix Λ i.1)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [selfReducibilityRatio_def, inv_div]
  rw [h1, hpref m le_rfl, selfReducibilityPrefix_univ, restrictedPartitionFunction_univ]

/-- Bounds `1 / zMax P Λ ≤ selfReducibilityRatio P Λ i ≤ 1` (`appendix.tex:554-555`). -/
theorem selfReducibilityRatio_bounds (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (i : Fin m) :
    1 / zMax P Λ ≤ selfReducibilityRatio P Λ i ∧ selfReducibilityRatio P Λ i ≤ 1 := by
  rw [selfReducibilityRatio_def]
  have hsub : selfReducibilityPrefix Λ i.1 ⊆ selfReducibilityPrefix Λ (i.1 + 1) := by
    rw [selfReducibilityPrefix_succ]
    exact Set.subset_union_left
  have hZ0 := restrictedPartitionFunction_pos P (selfReducibilityPrefix Λ i.1)
  have hZ1 := restrictedPartitionFunction_pos P (selfReducibilityPrefix Λ (i.1 + 1))
  have hzM := zMax_pos P Λ
  refine ⟨?_, div_le_one_of_le₀ (restrictedPartitionFunction_mono P hsub) hZ1.le⟩
  have hunion :
      restrictedPartitionFunction P (selfReducibilityPrefix Λ (i.1 + 1)) ≤
        restrictedPartitionFunction P (selfReducibilityPrefix Λ i.1) * zMax P Λ := by
    rw [selfReducibilityPrefix_succ]
    exact (restrictedPartitionFunction_union_le P _ _).trans
      (mul_le_mul_of_nonneg_left (le_zMax P Λ i) hZ0.le)
  rw [div_le_div_iff₀ hzM hZ1, one_mul]
  exact hunion

/-- Expectation identity (`eq:expectationOfIndicatorFunctionForApproximation`,
`algorithmic.tex:137-144`): the restricted Gibbs probability of landing in the previous prefix
`K_{i}` equals `selfReducibilityRatio P Λ i`. -/
theorem measureReal_restricted_prefix_eq (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (i : Fin m) :
    (restrictedGibbsMeasure P (selfReducibilityPrefix Λ (i.1 + 1))).real
        {Γ | (Γ.val : Set C) ⊆ selfReducibilityPrefix Λ i.1} =
      selfReducibilityRatio P Λ i := by
  let B₁ := selfReducibilityPrefix Λ i.1
  let B₂ := selfReducibilityPrefix Λ (i.1 + 1)
  let A : Set (RestrictedFamily P B₂) := {Γ | (Γ.val : Set C) ⊆ B₁}
  have hsub : B₁ ⊆ B₂ := by
    simp only [B₁, B₂, selfReducibilityPrefix_succ]
    exact Set.subset_union_left
  let φ : RestrictedFamily P B₁ → RestrictedFamily P B₂ :=
    fun Γ ↦ ⟨Γ.val, Γ.isFamily, Γ.subset.trans hsub⟩
  have hφ_inj : Function.Injective φ := fun Γ₁ Γ₂ h ↦ by
    ext1
    exact congrArg (RestrictedFamily.val (B := B₂)) h
  have hZ1 : 0 < restrictedPartitionFunction P B₁ := restrictedPartitionFunction_pos P B₁
  have hZ2 : 0 < restrictedPartitionFunction P B₂ := restrictedPartitionFunction_pos P B₂
  have hsum :
      HasSum (fun Γ : RestrictedFamily P B₁ ↦
        ENNReal.ofReal (familyWeight P Γ.toPolymerFamily / restrictedPartitionFunction P B₂))
        (ENNReal.ofReal (restrictedPartitionFunction P B₁ / restrictedPartitionFunction P B₂)) := by
    have hs := (summable_restrictedFamilyWeight P B₁).div_const (restrictedPartitionFunction P B₂)
    have htsum :
        ∑' Γ : RestrictedFamily P B₁,
          ENNReal.ofReal (familyWeight P Γ.toPolymerFamily / restrictedPartitionFunction P B₂) =
        ENNReal.ofReal (restrictedPartitionFunction P B₁ / restrictedPartitionFunction P B₂) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun Γ : RestrictedFamily P B₁ ↦
          div_nonneg (familyWeight_nonneg P Γ.toPolymerFamily) hZ2.le) hs,
        tsum_div_const, ← restrictedPartitionFunction_def P B₁]
    exact htsum ▸ CompleteLattice.summable.hasSum
  have hmeas_eq :
      restrictedGibbsMeasure P B₂ A =
        ENNReal.ofReal (restrictedPartitionFunction P B₁ / restrictedPartitionFunction P B₂) := by
    rw [restrictedGibbsMeasure_def, PMF.toMeasure_apply _ (MeasurableSet.of_discrete)]
    have htsum_eq :
        (∑' Γ : RestrictedFamily P B₂, A.indicator (fun x ↦ restrictedGibbsPMF P B₂ x) Γ) =
          ∑' Γ : RestrictedFamily P B₁,
            A.indicator (fun x ↦ restrictedGibbsPMF P B₂ x) (φ Γ) := by
      let f : RestrictedFamily P B₂ → ℝ≥0∞ := A.indicator (fun x ↦ restrictedGibbsPMF P B₂ x)
      have hf0 : ∀ Γ : RestrictedFamily P B₂, Γ ∉ Set.range φ → f Γ = 0 := fun Γ hΓ ↦ by
        refine Set.indicator_of_notMem (fun hA ↦ hΓ ?_) _
        exact ⟨⟨Γ.val, Γ.isFamily, hA⟩, by ext1; rfl⟩
      classical
      have heq_sum : ∀ Γ : RestrictedFamily P B₂,
          f Γ = ∑' Δ : RestrictedFamily P B₁, if φ Δ = Γ then f (φ Δ) else 0 := fun Γ ↦ by
        by_cases hΓ : Γ ∈ Set.range φ
        · rcases hΓ with ⟨Δ₀, rfl⟩
          rw [tsum_eq_single Δ₀ (fun Δ hΔ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hφ_inj h) hΔ),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · rw [hf0 Γ hΓ]
          symm
          exact tsum_eq_zero_iff.mpr fun Δ ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨Δ, h⟩ hΓ
      calc ∑' Γ, f Γ = ∑' Γ, ∑' Δ, (if φ Δ = Γ then f (φ Δ) else 0) := tsum_congr heq_sum
        _ = ∑' Δ, ∑' Γ, (if φ Δ = Γ then f (φ Δ) else 0) := tsum_comm
        _ = ∑' Δ, f (φ Δ) := tsum_congr fun Δ ↦ by
            rw [tsum_eq_single (φ Δ) (fun Γ hΓ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hΓ),
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [tsum_congr (fun Γ ↦ rfl)] at htsum_eq
    rw [htsum_eq]
    have hcongr :
        (fun Δ : RestrictedFamily P B₁ ↦
          A.indicator (fun x ↦ restrictedGibbsPMF P B₂ x) (φ Δ)) =
          fun Δ ↦ ENNReal.ofReal
            (familyWeight P Δ.toPolymerFamily / restrictedPartitionFunction P B₂) := by
      ext Δ
      have hmem : φ Δ ∈ A := Δ.subset
      rw [Set.indicator_of_mem hmem, restrictedGibbsPMF_apply, familyWeight_def, familyWeight_def]
      simp only [RestrictedFamily.toPolymerFamily_val, φ]
    rw [hcongr]
    exact hsum.tsum_eq
  rw [measureReal_def, hmeas_eq, ENNReal.toReal_ofReal (div_nonneg hZ1.le hZ2.le),
    ← selfReducibilityRatio_def]

/-- Indicator of membership in the previous prefix `K_i` on `RestrictedFamily P (K_{i+1})`. -/
noncomputable def prefixIndicator (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (i : Fin m) : RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1)) → ℝ :=
  {Γ | (Γ.val : Set C) ⊆ selfReducibilityPrefix Λ i.1}.indicator (fun _ ↦ 1)

lemma prefixIndicator_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m) :
    prefixIndicator P Λ i =
      {Γ | (Γ.val : Set C) ⊆ selfReducibilityPrefix Λ i.1}.indicator (fun _ ↦ 1) := by rfl

lemma prefixIndicator_mem {P : PolymerModel C} {m : ℕ} {Λ : CliqueCover P m} {i : Fin m}
    {Γ : RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1))}
    (h : (Γ.val : Set C) ⊆ selfReducibilityPrefix Λ i.1) :
    prefixIndicator P Λ i Γ = 1 :=
  Set.indicator_of_mem h _

lemma prefixIndicator_notMem {P : PolymerModel C} {m : ℕ} {Λ : CliqueCover P m} {i : Fin m}
    {Γ : RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1))}
    (h : ¬ (Γ.val : Set C) ⊆ selfReducibilityPrefix Λ i.1) :
    prefixIndicator P Λ i Γ = 0 :=
  Set.indicator_of_notMem h _

lemma measurable_prefixIndicator (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m) :
    Measurable (prefixIndicator P Λ i) := by
  let _ : Countable C := P.countable
  exact measurable_of_countable _

/-- Empirical prefix-fraction estimator `hatSigma i` from `s` samples of `X i j`. -/
noncomputable def hatSigma (P : PolymerModel C) {m s : ℕ} (Λ : CliqueCover P m) {Ω : Type*}
    (X : ∀ i : Fin m, Fin s → Ω → RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1)))
    (i : Fin m) (ω : Ω) : ℝ :=
  (s : ℝ)⁻¹ * ∑ j : Fin s, prefixIndicator P Λ i (X i j ω)

lemma hatSigma_def (P : PolymerModel C) {m s : ℕ} (Λ : CliqueCover P m) {Ω : Type*}
    (X : ∀ i : Fin m, Fin s → Ω → RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1)))
    (i : Fin m) (ω : Ω) :
    hatSigma P Λ X i ω = (s : ℝ)⁻¹ * ∑ j : Fin s, prefixIndicator P Λ i (X i j ω) := by rfl

/-- Self-reducibility partition function estimator `(∏ i : Fin m, hatSigma i)⁻¹`
(`algo:appx_prt`, `algorithmic.tex:151-158`). -/
noncomputable def approxPartitionEstimator (P : PolymerModel C) {m s : ℕ} (Λ : CliqueCover P m)
    {Ω : Type*}
    (X : ∀ i : Fin m, Fin s → Ω → RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1)))
    (ω : Ω) : ℝ :=
  (∏ i : Fin m, hatSigma P Λ X i ω)⁻¹

lemma approxPartitionEstimator_def (P : PolymerModel C) {m s : ℕ} (Λ : CliqueCover P m)
    {Ω : Type*}
    (X : ∀ i : Fin m, Fin s → Ω → RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1)))
    (ω : Ω) :
    approxPartitionEstimator P Λ X ω = (∏ i : Fin m, hatSigma P Λ X i ω)⁻¹ := by rfl

lemma aemeasurable_hatSigma (P : PolymerModel C) {m s : ℕ} (Λ : CliqueCover P m) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ∀ i : Fin m, Fin s → Ω → RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1))}
    (hX : ∀ i j, AEMeasurable (X i j) μ) (i : Fin m) :
    AEMeasurable (hatSigma P Λ X i) μ := by
  have heq : hatSigma P Λ X i = fun ω ↦ (s : ℝ)⁻¹ * ∑ j : Fin s, prefixIndicator P Λ i (X i j ω) :=
    rfl
  rw [heq]
  have hsum_eq :
      (∑ j : Fin s, fun ω ↦ prefixIndicator P Λ i (X i j ω)) =
        fun ω ↦ ∑ j : Fin s, prefixIndicator P Λ i (X i j ω) := by
    ext ω; simp
  have hsum : AEMeasurable (fun ω ↦ ∑ j : Fin s, prefixIndicator P Λ i (X i j ω)) μ := by
    rw [← hsum_eq]
    exact Finset.aemeasurable_sum (Finset.univ : Finset (Fin s)) fun j _ ↦
      (measurable_prefixIndicator P Λ i).comp_aemeasurable (hX i j)
  exact hsum.const_mul _

lemma measurable_hatSigma (P : PolymerModel C) {m s : ℕ} (Λ : CliqueCover P m) {Ω : Type*}
    [MeasurableSpace Ω]
    {X : ∀ i : Fin m, Fin s → Ω → RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1))}
    (hX : ∀ i j, Measurable (X i j)) (i : Fin m) :
    Measurable (hatSigma P Λ X i) := by
  have heq : hatSigma P Λ X i = fun ω ↦ (s : ℝ)⁻¹ * ∑ j : Fin s, prefixIndicator P Λ i (X i j ω) :=
    rfl
  rw [heq]
  refine Measurable.const_mul
    (Finset.measurable_sum (Finset.univ : Finset (Fin s)) fun j _ ↦ ?_) _
  exact (measurable_prefixIndicator P Λ i).comp (hX i j)

/-- A.e.-measurability of `approxPartitionEstimator`. -/
lemma aemeasurable_approxPartitionEstimator (P : PolymerModel C) {m s : ℕ} (Λ : CliqueCover P m)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ∀ i : Fin m, Fin s → Ω → RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1))}
    (hX : ∀ i j, AEMeasurable (X i j) μ) :
    AEMeasurable (approxPartitionEstimator P Λ X) μ := by
  have heq : approxPartitionEstimator P Λ X = fun ω ↦ (∏ i : Fin m, hatSigma P Λ X i ω)⁻¹ := rfl
  rw [heq]
  have hprod_eq :
      (∏ i : Fin m, hatSigma P Λ X i) = fun ω ↦ ∏ i : Fin m, hatSigma P Λ X i ω := by
    ext ω; simp
  have hprod : AEMeasurable (fun ω ↦ ∏ i : Fin m, hatSigma P Λ X i ω) μ := by
    rw [← hprod_eq]
    exact Finset.aemeasurable_prod (Finset.univ : Finset (Fin m)) fun i _ ↦
      aemeasurable_hatSigma P Λ hX i
  exact hprod.inv

/-- Measurability of `approxPartitionEstimator`. -/
lemma measurable_approxPartitionEstimator (P : PolymerModel C) {m s : ℕ} (Λ : CliqueCover P m)
    {Ω : Type*} [MeasurableSpace Ω]
    {X : ∀ i : Fin m, Fin s → Ω → RestrictedFamily P (selfReducibilityPrefix Λ (i.1 + 1))}
    (hX : ∀ i j, Measurable (X i j)) :
    Measurable (approxPartitionEstimator P Λ X) := by
  have heq : approxPartitionEstimator P Λ X = fun ω ↦ (∏ i : Fin m, hatSigma P Λ X i ω)⁻¹ := rfl
  rw [heq]
  exact (Finset.measurable_prod (Finset.univ : Finset (Fin m))
    fun i _ ↦ measurable_hatSigma P Λ hX i).inv

end SelfReducibilityIdentities

end Papers.arxiv_2007_08293
