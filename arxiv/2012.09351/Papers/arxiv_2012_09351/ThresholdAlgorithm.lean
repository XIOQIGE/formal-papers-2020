module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guidan Yao, Ahmed M. Bedewy, Ness B.
   Shroff, "Battle between Rate and Error in Minimizing Age of Information", arXiv:2012.09351
   (v1), https://arxiv.org/abs/2012.09351. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Basic
public import PaperLib.Optimization.Nonconvex.OneDimUnimodal.Search
public import Papers.arxiv_2012_09351.QuasiConvexity
public import Papers.arxiv_2012_09351.ThresholdAlgebra
public import Papers.arxiv_2012_09351.ThresholdOptimality

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1: Golden-Section Inner Search and Outer Bisection for Optimal AoI

This module formalizes Algorithm 1 (`Threshold-based Age-Optimal Policy`) and its
end-to-end exactness, finite-step termination, geometric bracket convergence, and optimal policy
synthesis for Guidan Yao, Ahmed M. Bedewy, and Ness B. Shroff, *"Battle between Rate and Error in
Minimizing Age of Information"* (`arXiv:2012.09351v1`).

## Main declarations

- `branchLowAfterCausalPolicy`, `avgCost_branchLowAfterCausalPolicy`: history-dependent causal
  realization of the two-branch integer threshold parameters $(m_1, k_1) \in \mathbb{N}^2$ achieving
  exact average cost $J_1(p_2^{m_1}, k_1, \beta)$ for all $m_1, k_1 \in \mathbb{N}$.
- `alg1InnerOptCost_eq_optAvgCost`, `alg1StepCost`, `alg1StepCost_eq_optAvgCost`,
  `alg1StepCost_nonneg_iff`: exactness of Algorithm 1's inner golden-section threshold search and
  single-iteration cost evaluation $J^* = p(\beta)$, together with the bisection sign test
  $0 \le J^* \iff \beta \le \bar{\Delta}^*$.
- `alg1OuterStep`, `alg1OuterIter`, `alg1OuterIter_bracket`, `alg1OuterIter_width`,
  `alg1NumIters`, `alg1Beta`, `alg1_terminates_and_accurate`, `tendsto_alg1OuterIter_fst`,
  `tendsto_alg1OuterIter_snd`, `tendsto_alg1OuterIter_midpoint`, `tendsto_alg1Beta`: outer
  bisection loop on $[\beta_{\min}, \beta_{\max}]$, bracket invariants, width halving, finite
  stopping accuracy, and convergence to $\bar{\Delta}^*$.
- `alg1_optPolicy_regime1`, `alg1_optPolicy_regime2`, `witness_alg1_convergence`: AoI optimality of
  the synthesized policies in both parameter regimes and a concrete non-vacuity witness at
  $(d_1, d_2, p_1, p_2) = (3, 2, 1/10, 3/5)$, $\varepsilon_1 = 1/10$.

## Source correspondence

- `structure_algo.tex` (Section 4.2, Algorithm 1 `\label{alg1}`
  lines 193–232 and Step (i)–(ii) analysis lines 402–425).
-/

public section

namespace Papers.arxiv_2012_09351

open Filter MeasureTheory ProbabilityTheory Topology

section BranchCausalPolicy

private def restrictPrefix {X : Type*} (n : ℕ) (h : Π _ : Finset.Iic (n + 1), X) :
    Π _ : Finset.Iic n, X :=
  fun i ↦ h ⟨i.1, Finset.mem_Iic.mpr (Nat.le_succ_of_le (Finset.mem_Iic.mp i.2))⟩

private def extPrefix {X : Type*} (n : ℕ) (h : Π _ : Finset.Iic n, X) (y : X) :
    Π _ : Finset.Iic (n + 1), X :=
  fun i ↦ if hi : i.1 ≤ n then h ⟨i.1, Finset.mem_Iic.mpr hi⟩ else y

private lemma extPrefix_frestrictLe {X : Type*} (n : ℕ) (ω : ℕ → X) :
    extPrefix n (Preorder.frestrictLe n ω) (ω (n + 1)) = Preorder.frestrictLe (n + 1) ω := by
  ext ⟨i, hi⟩
  dsimp only [extPrefix, Preorder.frestrictLe]
  split_ifs with hle
  · rfl
  · have hi_le : i ≤ n + 1 := Finset.mem_Iic.mp hi
    exact congrArg ω (by omega : n + 1 = i)

private lemma restrictPrefix_extPrefix {X : Type*} (n : ℕ) (h : Π _ : Finset.Iic n, X) (y : X) :
    restrictPrefix n (extPrefix n h y) = h := by
  ext ⟨i, hi⟩
  have hle : i ≤ n := Finset.mem_Iic.mp hi
  simp [restrictPrefix, extPrefix, hle]

private lemma extPrefix_last {X : Type*} (n : ℕ) (h : Π _ : Finset.Iic n, X) (y : X) :
    extPrefix n h y ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ = y := by
  simp [extPrefix]

private lemma extPrefix_prev {X : Type*} (n : ℕ) (h : Π _ : Finset.Iic n, X) (y : X) :
    extPrefix n h y ⟨n, Finset.mem_Iic.mpr (Nat.le_succ n)⟩ =
      h ⟨n, Finset.mem_Iic.mpr le_rfl⟩ := by
  simp [extPrefix]

private noncomputable def nextRemHigh (d₁ d₂ : ℝ) (m₁ k₁ prevR : ℕ) (u : Fin 2)
    (a' : AgeState d₁ d₂) : ℕ := by
  classical
  exact if a' = AgeState.ofDelay d₁ d₂ u then (if u = 0 then m₁ else m₁ + k₁) else prevR - 1

private noncomputable def remHighPrefix (d₁ d₂ : ℝ) (m₁ k₁ : ℕ) :
    (n : ℕ) → (Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) → ℕ
  | 0, _ => 0
  | n + 1, h =>
      nextRemHigh d₁ d₂ m₁ k₁ (remHighPrefix d₁ d₂ m₁ k₁ n (restrictPrefix n h))
        (h ⟨n, Finset.mem_Iic.mpr (Nat.le_succ n)⟩).2
        (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1

private lemma remHighPrefix_extPrefix (d₁ d₂ : ℝ) (m₁ k₁ n : ℕ)
    (h : Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) (y : AgeState d₁ d₂ × Fin 2) :
    remHighPrefix d₁ d₂ m₁ k₁ (n + 1) (extPrefix n h y) =
      nextRemHigh d₁ d₂ m₁ k₁ (remHighPrefix d₁ d₂ m₁ k₁ n h)
        (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 y.1 := by
  simp [remHighPrefix, restrictPrefix_extPrefix, extPrefix_prev, extPrefix_last]

private lemma remHighPrefix_le (d₁ d₂ : ℝ) (m₁ k₁ : ℕ) :
    ∀ (n : ℕ) (h : Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2),
      remHighPrefix d₁ d₂ m₁ k₁ n h ≤ m₁ + k₁
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
      dsimp only [remHighPrefix, nextRemHigh]
      split_ifs
      · exact Nat.le_add_right m₁ k₁
      · exact le_rfl
      · exact (Nat.sub_le _ 1).trans
          (remHighPrefix_le d₁ d₂ m₁ k₁ n (restrictPrefix n h))

/-- History-dependent causal policy realizing any integer threshold pair $(m_1, k_1) \in
\mathbb{N}^2$ in the low-after-threshold structure: when $m_1 = 0$ it coincides with
`constLowPolicy d₁ d₂`; when $m_1 \ge 1$ it tracks delivery events along the trajectory, taking up
to $m_1$ consecutive high-rate transmissions after a low-rate delivery and up to $m_1 + k_1$
consecutive high-rate transmissions after a high-rate delivery before switching to the low rate. -/
noncomputable def branchLowAfterCausalPolicy (d₁ d₂ : ℝ) (m₁ k₁ : ℕ) : CausalPolicy d₁ d₂ :=
  if m₁ = 0 then
    constLowPolicy d₁ d₂
  else
    { initRule := fun _ ↦ PMF.pure 0
      stepRule := fun n h a' ↦
        let r' := nextRemHigh d₁ d₂ m₁ k₁ (remHighPrefix d₁ d₂ m₁ k₁ n h)
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 a'
        PMF.pure (if 0 < r' then 1 else 0) }

private lemma integrable_prefix_fn {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (m : ℕ)
    (F : (Π _ : Finset.Iic m, AgeState d₁ d₂ × Fin 2) → ℝ) :
    Integrable (fun ω ↦ F (Preorder.frestrictLe m ω))
      (pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  have hd₁_pos : 0 < d₁ := hd₂.trans_le hd₁₂
  have hmeas : Measurable (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦
      F (Preorder.frestrictLe m ω)) :=
    (measurable_of_countable F).comp (Preorder.measurable_frestrictLe m)
  have hfin := AgeState.finite_le hd₁_pos hd₂ ((a₀ : ℝ) + (m : ℝ) * d₁)
  let Spair : Finset (AgeState d₁ d₂ × Fin 2) := hfin.toFinset ×ˢ Finset.univ
  let Spref : Finset (Π _ : Finset.Iic m, AgeState d₁ d₂ × Fin 2) :=
    Fintype.piFinset fun _ : Finset.Iic m ↦ Spair
  have ha₀_mem : (fun _ : Finset.Iic m ↦ (a₀, (0 : Fin 2))) ∈ Spref := by
    rw [Fintype.mem_piFinset]
    intro _
    refine Finset.mem_product.mpr ⟨hfin.mem_toFinset.mpr ?_, Finset.mem_univ _⟩
    have hdn : 0 ≤ (m : ℝ) * d₁ := mul_nonneg (Nat.cast_nonneg m) hd₁_pos.le
    change (a₀ : ℝ) ≤ (a₀ : ℝ) + (m : ℝ) * d₁
    linarith
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Spref.sup' ⟨_, ha₀_mem⟩ fun h ↦ ‖F h‖) ?_
  filter_upwards [ae_age_le hd₂.le hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀] with ω hω
  refine Finset.le_sup' (fun h ↦ ‖F h‖) (Fintype.mem_piFinset.mpr fun ⟨i, hi⟩ ↦ ?_)
  have hi_le : (i : ℝ) ≤ m := Nat.cast_le.mpr (Finset.mem_Iic.mp hi)
  have hmul : (i : ℝ) * d₁ ≤ (m : ℝ) * d₁ := mul_le_mul_of_nonneg_right hi_le hd₁_pos.le
  exact Finset.mem_product.mpr
    ⟨hfin.mem_toFinset.mpr ((hω.1 i).trans (by linarith)), Finset.mem_univ _⟩

private lemma integral_stepPMF_aux (d₁ d₂ p₁ p₂ : ℝ) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (π : CausalPolicy d₁ d₂) (n : ℕ)
    (h : Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2)
    (f : AgeState d₁ d₂ × Fin 2 → ℝ) :
    ∫ y, f y ∂(stepPMF d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n h).toMeasure =
      (1 - errProb p₁ p₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2) *
        (∑ u' : Fin 2, ((π.stepRule n h (AgeState.ofDelay d₁ d₂
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)) u').toReal *
          f (AgeState.ofDelay d₁ d₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2, u')) +
      errProb p₁ p₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 *
        (∑ u' : Fin 2, ((π.stepRule n h (AgeState.addDelay d₁ d₂
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2)) u').toReal *
          f (AgeState.addDelay d₁ d₂ (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).1
            (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2, u')) := by
  set cur := h ⟨n, Finset.mem_Iic.mpr le_rfl⟩
  set p := errProb p₁ p₂ cur.2
  have hp₀ := errProb_nonneg hp₁₀ hp₂₀ cur.2
  have hp₁ := errProb_le_one hp₁₁ hp₂₁ cur.2
  set a₁ := AgeState.ofDelay d₁ d₂ cur.2
  set a₂ := AgeState.addDelay d₁ d₂ cur.1 cur.2
  have hmap1 : Measurable (fun u' : Fin 2 ↦ (a₁, u')) := measurable_const.prodMk measurable_id
  have hmap2 : Measurable (fun u' : Fin 2 ↦ (a₂, u')) := measurable_const.prodMk measurable_id
  have _ : IsProbabilityMeasure ((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u'))) :=
    ⟨by rw [Measure.map_apply hmap1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure ((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u'))) :=
    ⟨by rw [Measure.map_apply hmap2 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hf₁ : Integrable f ((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u'))) := by
    rw [integrable_map_measure (measurable_of_countable f).aestronglyMeasurable hmap1.aemeasurable]
    exact Integrable.of_finite
  have hf₂ : Integrable f ((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u'))) := by
    rw [integrable_map_measure (measurable_of_countable f).aestronglyMeasurable hmap2.aemeasurable]
    exact Integrable.of_finite
  have hmeas : (stepPMF d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n h).toMeasure =
      ENNReal.ofReal (1 - p) • ((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u'))) +
      ENNReal.ofReal p • ((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u'))) := by
    ext s hs
    have hbind : stepPMF d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n h =
        (succPMF p hp₀ hp₁).bind (fun b ↦
          let a' := AgeState.step d₁ d₂ cur.1 cur.2 b
          (π.stepRule n h a').map fun u' ↦ (a', u')) := rfl
    have hsucc_t : succPMF p hp₀ hp₁ true = ENNReal.ofReal (1 - p) := rfl
    have hsucc_f : succPMF p hp₀ hp₁ false = ENNReal.ofReal p := rfl
    rw [hbind, PMF.toMeasure_bind_apply _ _ s hs, tsum_fintype, Fintype.sum_bool,
      hsucc_t, hsucc_f]
    simp only [add_apply, smul_apply, smul_eq_mul, AgeState.step_true, AgeState.step_false,
      cur, p, a₁, a₂]
    rw [(π.stepRule n h a₁).toMeasure_map _ hmap1, (π.stepRule n h a₂).toMeasure_map _ hmap2]
  rw [hmeas, integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
    (hf₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
  change (ENNReal.ofReal (1 - p)).toReal •
      (∫ x, f x ∂((π.stepRule n h a₁).toMeasure.map (fun u' ↦ (a₁, u')))) +
    (ENNReal.ofReal p).toReal •
      (∫ x, f x ∂((π.stepRule n h a₂).toMeasure.map (fun u' ↦ (a₂, u')))) = _
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁), ENNReal.toReal_ofReal hp₀,
    integral_map hmap1.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    integral_map hmap2.aemeasurable (measurable_of_countable f).aestronglyMeasurable,
    PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp only [smul_eq_mul, p, a₁, a₂]

private lemma integral_prefix_next_step {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1) (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1)
    (π : CausalPolicy d₁ d₂) (a₀ : AgeState d₁ d₂) (n : ℕ)
    (F : (Π _ : Finset.Iic (n + 1), AgeState d₁ d₂ × Fin 2) → ℝ) :
    ∫ ω, F (Preorder.frestrictLe (n + 1) ω)
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) =
      ∫ ω,
        (1 - errProb p₁ p₂ (ω n).2) *
          (∑ u' : Fin 2,
            ((π.stepRule n (Preorder.frestrictLe n ω)
              (AgeState.ofDelay d₁ d₂ (ω n).2)) u').toReal *
              F (extPrefix n (Preorder.frestrictLe n ω)
                (AgeState.ofDelay d₁ d₂ (ω n).2, u'))) +
        errProb p₁ p₂ (ω n).2 *
          (∑ u' : Fin 2,
            ((π.stepRule n (Preorder.frestrictLe n ω)
              (AgeState.addDelay d₁ d₂ (ω n).1 (ω n).2)) u').toReal *
              F (extPrefix n (Preorder.frestrictLe n ω)
                (AgeState.addDelay d₁ d₂ (ω n).1 (ω n).2, u')))
      ∂(pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀) := by
  let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀
  let κ := stepKernel d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π
  let g : (Π _ : ℕ, AgeState d₁ d₂ × Fin 2) →
      (Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) × (AgeState d₁ d₂ × Fin 2) :=
    fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))
  let Φ : (Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) × (AgeState d₁ d₂ × Fin 2) → ℝ :=
    fun p ↦ F (extPrefix n p.1 p.2)
  have hg : Measurable g :=
    (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hae_prod : AEStronglyMeasurable Φ (μ.map g) :=
    (measurable_of_countable _).aestronglyMeasurable
  have hcomp : μ.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) n) ⊗ₘ κ n =
      μ.map g :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hΦ_comp : Φ ∘ g = fun ω ↦ F (Preorder.frestrictLe (n + 1) ω) := by
    ext ω; exact congrArg F (extPrefix_frestrictLe n ω)
  have hΦ_eq : (fun ω ↦ Φ (g ω)) = fun ω ↦ F (Preorder.frestrictLe (n + 1) ω) := hΦ_comp
  have hint_prod : Integrable Φ (μ.map (Preorder.frestrictLe n) ⊗ₘ κ n) := by
    rw [hcomp, integrable_map_measure hae_prod hg.aemeasurable, hΦ_comp]
    exact integrable_prefix_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π a₀ (n + 1) F
  have h1 : ∫ ω, F (Preorder.frestrictLe (n + 1) ω) ∂μ =
      ∫ h, (∫ y, Φ (h, y) ∂(κ n h)) ∂(μ.map (Preorder.frestrictLe n)) := by
    rw [← Measure.integral_compProd hint_prod, hcomp, integral_map hg.aemeasurable hae_prod, hΦ_eq]
  have hae2 : AEStronglyMeasurable (fun h ↦ ∫ y, Φ (h, y) ∂(κ n h))
      (μ.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ AgeState d₁ d₂ × Fin 2) n)) :=
    (measurable_of_countable _).aestronglyMeasurable
  rw [h1, integral_map (Preorder.measurable_frestrictLe n).aemeasurable hae2]
  congr 1 with ω
  exact integral_stepPMF_aux d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π n
    (Preorder.frestrictLe n ω) (fun y ↦ Φ (Preorder.frestrictLe n ω, y))

private noncomputable def counterPot (d₁ d₂ p₁ p₂ β g h₂ : ℝ)
    (a : AgeState d₁ d₂) (R : ℕ) : ℝ :=
  let E₁ := d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2
  (∑ j ∈ Finset.range R,
      p₂ ^ j * ((((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) +
        (j : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂))) +
    p₂ ^ R * (d₁ / (1 - p₁) * ((a : ℝ) + (R : ℝ) * d₂ - d₁) + (E₁ - g) / (1 - p₁))

private lemma counterPot_succ_step {d₁ d₂ p₁ p₂ : ℝ} (β g h₂ : ℝ)
    (a : AgeState d₁ d₂) (r : ℕ) :
    g + counterPot d₁ d₂ p₁ p₂ β g h₂ a (r + 1) =
      instCost d₁ d₂ a 1 β +
        p₂ * counterPot d₁ d₂ p₁ p₂ β g h₂ (AgeState.addDelay d₁ d₂ a 1) r +
        (1 - p₂) * h₂ := by
  set a' := AgeState.addDelay d₁ d₂ a 1
  have ha' : (a' : ℝ) = (a : ℝ) + d₂ := by rw [AgeState.coe_addDelay, delay_one]
  have hsum : (∑ x ∈ Finset.range r,
      p₂ ^ (x + 1) * ((((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) +
        ((x + 1 : ℕ) : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂))) =
      p₂ * ∑ x ∈ Finset.range r,
        p₂ ^ x * ((((a' : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) +
          (x : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pow_succ, Nat.cast_add, Nat.cast_one, ha']
    ring
  dsimp only [counterPot]
  rw [Finset.sum_range_succ', pow_zero, CharP.cast_eq_zero, zero_mul, add_zero, one_mul, hsum,
    instCost_def, delay_one, ha', pow_succ, Nat.cast_add, Nat.cast_one]
  ring

private lemma counterPot_zero_step {d₁ d₂ p₁ p₂ : ℝ} (hp₁ : p₁ < 1) (β g h₂ : ℝ)
    (a : AgeState d₁ d₂) :
    g + counterPot d₁ d₂ p₁ p₂ β g h₂ a 0 =
      instCost d₁ d₂ a 0 β +
        p₁ * counterPot d₁ d₂ p₁ p₂ β g h₂ (AgeState.addDelay d₁ d₂ a 0) 0 := by
  have hp₁_ne : 1 - p₁ ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  dsimp only [counterPot]
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero, CharP.cast_eq_zero, zero_mul,
    add_zero, one_mul, zero_add, AgeState.coe_addDelay, delay_zero, instCost_def]
  field_simp [hp₁_ne]
  ring

private lemma counterPot_boundary_values {d₁ d₂ p₁ p₂ : ℝ} (hp₁_lt : p₁ < 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1) (m₁ k₁ : ℕ) (β : ℝ) :
    let g := avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β
    ∃ h₂ : ℝ,
      counterPot d₁ d₂ p₁ p₂ β g h₂ (AgeState.ofDelay d₁ d₂ 0) m₁ = 0 ∧
      counterPot d₁ d₂ p₁ p₂ β g h₂ (AgeState.ofDelay d₁ d₂ 1) (m₁ + k₁) = h₂ := by
  intro g
  have hp₁_ne : 1 - p₁ ≠ 0 := sub_ne_zero.mpr hp₁_lt.ne'
  have hp₂_ne : 1 - p₂ ≠ 0 := sub_ne_zero.mpr hp₂_lt.ne'
  have hp₂2_ne : (1 - p₂) ^ 2 ≠ 0 := pow_ne_zero 2 hp₂_ne
  set n := m₁ + k₁
  have hp₂n_pos : 0 < p₂ ^ n := pow_pos hp₂_pos n
  have h1pm_nn : 0 ≤ 1 - p₂ ^ m₁ := sub_nonneg.mpr (pow_le_one₀ hp₂₀ hp₂_lt.le)
  have hΔ_pos : 0 < 1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * p₂ ^ m₁ := by
    have heq : 1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * p₂ ^ m₁ =
        (1 - p₁) * (1 - p₂ ^ m₁) + (1 - p₂) * p₂ ^ n := by
      dsimp only [n]; rw [pow_add]; ring
    rw [heq]; nlinarith [sub_pos.mpr hp₁_lt, sub_pos.mpr hp₂_lt]
  have hΔ_ne := hΔ_pos.ne'
  let G0 : ℕ → ℝ := fun M ↦ ∑ j ∈ Finset.range M, p₂ ^ j
  let G1 : ℕ → ℝ := fun M ↦ ∑ j ∈ Finset.range M, (j : ℝ) * p₂ ^ j
  have hG0_eq : ∀ M : ℕ, G0 M = (1 - p₂ ^ M) / (1 - p₂) := fun M ↦ by
    refine eq_div_of_mul_eq hp₂_ne ?_
    induction M with
    | zero => simp [G0]
    | succ M ih =>
      dsimp only [G0] at ih ⊢
      rw [Finset.sum_range_succ, pow_succ', add_mul]
      linear_combination ih
  have hG1_eq : ∀ M : ℕ,
      G1 M = (p₂ - (M : ℝ) * p₂ ^ M + ((M : ℝ) - 1) * p₂ ^ (M + 1)) / (1 - p₂) ^ 2 := fun M ↦ by
    refine eq_div_of_mul_eq hp₂2_ne ?_
    induction M with
    | zero => simp [G1]
    | succ M ih =>
      dsimp only [G1] at ih ⊢
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul]
      have hp1 : p₂ ^ (M + 1) = p₂ * p₂ ^ M := pow_succ' p₂ M
      have hp2 : p₂ ^ (M + 1 + 1) = p₂ * p₂ * p₂ ^ M := by rw [pow_succ', pow_succ']; ring
      rw [hp1, hp2]
      linear_combination ih
  have hpot_geom : ∀ (a : AgeState d₁ d₂) (R : ℕ) (h₂ : ℝ),
      counterPot d₁ d₂ p₁ p₂ β g h₂ a R =
        (((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2 - g + (1 - p₂) * h₂) * G0 R +
          d₂ ^ 2 * G1 R +
          p₂ ^ R * (d₁ / (1 - p₁) * ((a : ℝ) + (R : ℝ) * d₂ - d₁) +
            (d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2 - g) / (1 - p₁)) := fun a R h₂ ↦ by
    dsimp only [counterPot, G0, G1]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  set E₁ := d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2
  set U₁ := ((d₁ - β) * d₂ + 1 / 2 * d₂ ^ 2) * G0 m₁ + d₂ ^ 2 * G1 m₁ +
    p₂ ^ m₁ * (d₁ / (1 - p₁) * (d₁ + (m₁ : ℝ) * d₂ - d₁) + E₁ / (1 - p₁))
  set U₂ := ((d₂ - β) * d₂ + 1 / 2 * d₂ ^ 2) * G0 n + d₂ ^ 2 * G1 n +
    p₂ ^ n * (d₁ / (1 - p₁) * (d₂ + (n : ℝ) * d₂ - d₁) + E₁ / (1 - p₁))
  set c₁ := (1 - p₂ ^ m₁) / (1 - p₂) + p₂ ^ m₁ / (1 - p₁)
  set c₂ := (1 - p₂ ^ n) / (1 - p₂) + p₂ ^ n / (1 - p₁)
  set h₂ := (U₂ - c₂ * g) / p₂ ^ n
  have hlog_pow : p₂ ^ m₁ * (Real.log (p₂ ^ m₁) / Real.log p₂) = (m₁ : ℝ) * p₂ ^ m₁ := by
    have hlog_ne : Real.log p₂ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hp₂_pos hp₂_lt.ne
    rw [Real.log_pow, mul_div_cancel_right₀ _ hlog_ne, mul_comm]
  have hg_rel : (1 - p₂ ^ m₁) * U₂ + p₂ ^ n * U₁ =
      ((1 - p₂ ^ m₁) * c₂ + p₂ ^ n * c₁) * g := by
    have hcoeff : (1 - p₂ ^ m₁) * c₂ + p₂ ^ n * c₁ =
        (1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * p₂ ^ m₁) / ((1 - p₁) * (1 - p₂)) := by
      dsimp only [c₁, c₂, n]; rw [pow_add]; field_simp [hp₁_ne, hp₂_ne]; ring
    rw [hcoeff]
    set numG := coeffA₁ d₁ d₂ p₁ p₂ k₁ * (p₂ ^ m₁) ^ 2 +
      coeffB₁ d₁ d₂ p₁ p₂ β k₁ * p₂ ^ m₁ + coeffC₁ d₂ p₁ p₂ β +
      coeffD₁ d₁ d₂ p₁ p₂ k₁ * p₂ ^ m₁ * (Real.log (p₂ ^ m₁) / Real.log p₂)
    have hg_eq : g = numG / (1 - p₁ + (-1 + p₁ + p₂ ^ k₁ * (1 - p₂)) * p₂ ^ m₁) := rfl
    rw [hg_eq, div_mul_div_comm, mul_comm _ numG, mul_div_mul_right numG _ hΔ_ne,
      eq_div_iff (mul_ne_zero hp₁_ne hp₂_ne)]
    dsimp only [numG]
    rw [mul_assoc (coeffD₁ d₁ d₂ p₁ p₂ k₁), hlog_pow]
    have hA₁ : coeffA₁ d₁ d₂ p₁ p₂ k₁ =
        p₂ ^ k₁ * (d₂ * (1 - p₁) - d₁ * (1 - p₂)) * (d₂ * ((k₁ : ℝ) + 1) - d₁) := rfl
    have hB₁ : coeffB₁ d₁ d₂ p₁ p₂ β k₁ =
        -coeffA₁ d₁ d₂ p₁ p₂ k₁ +
          p₂ ^ k₁ * (1 - p₂) * (1 / 2 * d₁ ^ 2 - β * d₁ + d₁ ^ 2 / (1 - p₁)) +
          (1 - p₁) * (β * d₂ - 1 / 2 * d₂ ^ 2 - d₂ ^ 2 / (1 - p₂)) := rfl
    have hC₁ : coeffC₁ d₂ p₁ p₂ β =
        (1 - p₁) * (1 / 2 * d₂ ^ 2 - β * d₂ + d₂ ^ 2 / (1 - p₂)) := rfl
    have hD₁ : coeffD₁ d₁ d₂ p₁ p₂ k₁ =
        (d₁ * (1 - p₂) - d₂ * (1 - p₁)) * d₂ * p₂ ^ k₁ := rfl
    dsimp only [U₁, U₂, E₁]
    rw [hB₁, hA₁, hC₁, hD₁, hG0_eq m₁, hG0_eq n, hG1_eq m₁, hG1_eq n]
    have hn_cast : (n : ℝ) = (m₁ : ℝ) + (k₁ : ℝ) := by dsimp only [n]; push_cast; rfl
    have hp2n_mul : p₂ ^ n = p₂ ^ m₁ * p₂ ^ k₁ := pow_add p₂ m₁ k₁
    have hp2m1 : p₂ ^ (m₁ + 1) = p₂ ^ m₁ * p₂ := pow_succ p₂ m₁
    have hp2n1 : p₂ ^ (n + 1) = p₂ ^ m₁ * p₂ ^ k₁ * p₂ := by rw [pow_succ, hp2n_mul]
    rw [hn_cast, hp2n_mul, hp2m1, hp2n1]
    field_simp [hp₁_ne, hp₂_ne, hp₂2_ne]
    ring
  refine ⟨h₂, ?_, ?_⟩
  · rw [hpot_geom, AgeState.coe_ofDelay, delay_zero]
    have hsub1 : ((d₁ - β) * d₂ + 1 / 2 * d₂ ^ 2 - g + (1 - p₂) * h₂) * G0 m₁ +
        d₂ ^ 2 * G1 m₁ +
        p₂ ^ m₁ * (d₁ / (1 - p₁) * (d₁ + (m₁ : ℝ) * d₂ - d₁) + (E₁ - g) / (1 - p₁)) =
        U₁ + (1 - p₂ ^ m₁) * h₂ - c₁ * g := by
      dsimp only [U₁, c₁]; rw [hG0_eq m₁]; field_simp [hp₁_ne, hp₂_ne]; ring
    rw [hsub1]
    dsimp only [h₂]
    have hdiv : U₁ + (1 - p₂ ^ m₁) * ((U₂ - c₂ * g) / p₂ ^ n) - c₁ * g =
        ((1 - p₂ ^ m₁) * U₂ + p₂ ^ n * U₁ - ((1 - p₂ ^ m₁) * c₂ + p₂ ^ n * c₁) * g) / p₂ ^ n := by
      field_simp [hp₂n_pos.ne']; ring
    rw [hdiv, hg_rel, sub_self, zero_div]
  · rw [hpot_geom, AgeState.coe_ofDelay, delay_one]
    have hsub2 : ((d₂ - β) * d₂ + 1 / 2 * d₂ ^ 2 - g + (1 - p₂) * h₂) * G0 n +
        d₂ ^ 2 * G1 n +
        p₂ ^ n * (d₁ / (1 - p₁) * (d₂ + (n : ℝ) * d₂ - d₁) + (E₁ - g) / (1 - p₁)) =
        U₂ + (1 - p₂ ^ n) * h₂ - c₂ * g := by
      dsimp only [U₂, c₂]; rw [hG0_eq n]; field_simp [hp₁_ne, hp₂_ne]; ring
    rw [hsub2]; dsimp only [h₂]; field_simp [hp₂n_pos.ne']; ring

private lemma counterPot_linear_bound {d₁ d₂ p₁ p₂ : ℝ} (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁)
    (hp₁ : p₁ < 1) (hp₂₀ : 0 ≤ p₂) (hp₂ : p₂ < 1) (β g h₂ : ℝ) (Kmax : ℕ) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (a : AgeState d₁ d₂) {R : ℕ}, R ≤ Kmax →
      |counterPot d₁ d₂ p₁ p₂ β g h₂ a R| ≤ C₁ * (a : ℝ) + C₀ := by
  have hd₁ : 0 ≤ d₁ := hd₂.le.trans hd₁₂
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁
  set E₁ := d₁ ^ 2 / (1 - p₁) - β * d₁ + 1 / 2 * d₁ ^ 2
  set C₁ := (Kmax : ℝ) * d₂ + d₁ / (1 - p₁)
  set A₀ := |β| * d₂ + 1 / 2 * d₂ ^ 2 + (Kmax : ℝ) * d₂ ^ 2 + |-g + (1 - p₂) * h₂|
  set B₀ := d₁ / (1 - p₁) * ((Kmax : ℝ) * d₂ + d₁) + |(E₁ - g) / (1 - p₁)|
  refine ⟨(Kmax : ℝ) * A₀ + B₀, C₁, by dsimp only [C₁]; positivity, fun a {R} hR ↦ ?_⟩
  have ha_nn := AgeState.nonneg hd₁ hd₂.le a
  have hR_real : (R : ℝ) ≤ Kmax := Nat.cast_le.mpr hR
  have hp_le1 : ∀ j : ℕ, p₂ ^ j ≤ 1 := fun j ↦ pow_le_one₀ hp₂₀ hp₂.le
  set tail := d₁ / (1 - p₁) * ((a : ℝ) + (R : ℝ) * d₂ - d₁) + (E₁ - g) / (1 - p₁)
  have htail_le : |p₂ ^ R * tail| ≤ d₁ / (1 - p₁) * (a : ℝ) + B₀ := by
    have habs : |(a : ℝ) + (R : ℝ) * d₂ - d₁| ≤ (a : ℝ) + (Kmax : ℝ) * d₂ + d₁ := by
      rw [abs_le]; constructor <;> nlinarith
    have h1 : |tail| ≤ d₁ / (1 - p₁) * (a : ℝ) + B₀ := by
      calc |tail|
        _ ≤ d₁ / (1 - p₁) * |(a : ℝ) + (R : ℝ) * d₂ - d₁| + |(E₁ - g) / (1 - p₁)| := by
          rw [← abs_of_nonneg (div_nonneg hd₁ h1p₁.le), ← abs_mul]; exact abs_add_le _ _
        _ ≤ d₁ / (1 - p₁) * ((a : ℝ) + (Kmax : ℝ) * d₂ + d₁) + |(E₁ - g) / (1 - p₁)| :=
          add_le_add (mul_le_mul_of_nonneg_left habs (div_nonneg hd₁ h1p₁.le)) le_rfl
        _ = d₁ / (1 - p₁) * (a : ℝ) + B₀ := by dsimp only [B₀]; ring
    rw [abs_mul, abs_of_nonneg (pow_nonneg hp₂₀ R)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp_le1 R)).trans h1
  have hsum_le : |∑ j ∈ Finset.range R,
      p₂ ^ j * ((((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) +
        (j : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂))| ≤
      (Kmax : ℝ) * (d₂ * (a : ℝ) + A₀) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range R,
        |p₂ ^ j * ((((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) +
          (j : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂))| ≤
          d₂ * (a : ℝ) + A₀ := fun j hj ↦ by
      have hj_le : (j : ℝ) ≤ Kmax := (Nat.cast_le.mpr (Finset.mem_range.mp hj).le).trans hR_real
      rw [abs_mul, abs_of_nonneg (pow_nonneg hp₂₀ j)]
      have hc : |((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2| ≤
          d₂ * (a : ℝ) + |β| * d₂ + 1 / 2 * d₂ ^ 2 := by
        have hβ1 : β ≤ |β| := le_abs_self β
        have hβ2 : -|β| ≤ β := neg_abs_le β
        have hd₂sq : 0 ≤ d₂ ^ 2 := sq_nonneg d₂
        rw [abs_le]
        constructor <;> nlinarith
      have hjsq : |(j : ℝ) * d₂ ^ 2| ≤ (Kmax : ℝ) * d₂ ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right hj_le (by positivity)
      have hsub : |(((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) +
          (j : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂)| ≤ d₂ * (a : ℝ) + A₀ := by
        have h2 := (abs_add_le ((((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) + (j : ℝ) * d₂ ^ 2)
          (-g + (1 - p₂) * h₂)).trans (add_le_add
            (abs_add_le (((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) ((j : ℝ) * d₂ ^ 2)) le_rfl)
        dsimp only [A₀]; linarith
      exact (mul_le_of_le_one_left (abs_nonneg _) (hp_le1 j)).trans hsub
    calc ∑ j ∈ Finset.range R,
          |p₂ ^ j * ((((a : ℝ) - β) * d₂ + 1 / 2 * d₂ ^ 2) +
            (j : ℝ) * d₂ ^ 2 + (-g + (1 - p₂) * h₂))|
      _ ≤ ∑ _j ∈ Finset.range R, (d₂ * (a : ℝ) + A₀) := Finset.sum_le_sum hterm
      _ = (R : ℝ) * (d₂ * (a : ℝ) + A₀) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (Kmax : ℝ) * (d₂ * (a : ℝ) + A₀) :=
        mul_le_mul_of_nonneg_right hR_real (by dsimp only [A₀]; positivity)
  dsimp only [counterPot]
  calc _ ≤ (Kmax : ℝ) * (d₂ * (a : ℝ) + A₀) + (d₁ / (1 - p₁) * (a : ℝ) + B₀) :=
        (abs_add_le _ _).trans (add_le_add hsum_le htail_le)
    _ = C₁ * (a : ℝ) + ((Kmax : ℝ) * A₀ + B₀) := by dsimp only [C₁]; ring

/-- For every integer pair $(m_1, k_1) \in \mathbb{N}^2$, the causal policy
`branchLowAfterCausalPolicy d₁ d₂ m₁ k₁` achieves exact long-run average cost
`avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β`. -/
theorem avgCost_branchLowAfterCausalPolicy {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_pos : 0 < p₂) (hp₂_lt : p₂ < 1)
    (m₁ k₁ : ℕ) (β : ℝ) :
    avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (branchLowAfterCausalPolicy d₁ d₂ m₁ k₁) β =
      avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β := by
  classical
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  by_cases hm₀ : m₁ = 0
  · subst hm₀
    have hpol0 : branchLowAfterCausalPolicy d₁ d₂ 0 k₁ = constLowPolicy d₁ d₂ := by
      simp [branchLowAfterCausalPolicy]
    rw [hpol0, pow_zero, avgCost_constLowPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁_lt β,
      avgCostLowAfter_one hp₁_lt hp₂_lt hp₂_pos k₁ β]
  · set π := branchLowAfterCausalPolicy d₁ d₂ m₁ k₁
    have hπ_init : ∀ a, π.initRule a = PMF.pure 0 := fun a ↦ by
      simp [π, branchLowAfterCausalPolicy, hm₀]
    have hπ_step : ∀ n h a', π.stepRule n h a' =
        PMF.pure (if 0 < nextRemHigh d₁ d₂ m₁ k₁ (remHighPrefix d₁ d₂ m₁ k₁ n h)
          (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 a' then 1 else 0) := fun n h a' ↦ by
      simp [π, branchLowAfterCausalPolicy, hm₀]
    let μ := pathMeasure d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0
    set g := avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ m₁) k₁ β
    obtain ⟨h₂, hh0, hh1⟩ :=
      counterPot_boundary_values (d₁ := d₁) (d₂ := d₂) hp₁_lt hp₂₀ hp₂_pos hp₂_lt m₁ k₁ β
    have hae_zero : ∀ᵐ ω ∂μ, ω 0 = (0, 0) := by
      let f0 : AgeState d₁ d₂ × Fin 2 → ℝ := fun q ↦ if q = (0, 0) then 0 else 1
      have hf0_nn : ∀ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2, 0 ≤ f0 (ω 0) :=
        fun ω ↦ by dsimp only [f0]; split_ifs <;> norm_num
      have hf0_int := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 0 f0
      have hint0 : ∫ ω, f0 (ω 0) ∂μ = 0 := by
        rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 f0, hπ_init]
        simp [f0]
      filter_upwards [(integral_eq_zero_iff_of_nonneg hf0_nn hf0_int).mp hint0] with ω hω
      dsimp only [f0, Pi.zero_apply] at hω
      by_contra hne
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hω
      exact one_ne_zero hω
    have hae_act : ∀ n : ℕ, ∀ᵐ ω ∂μ, (ω (n + 1)).2 =
        (if 0 < remHighPrefix d₁ d₂ m₁ k₁ (n + 1) (Preorder.frestrictLe (n + 1) ω)
          then 1 else 0) := fun n ↦ by
      let F : (Π _ : Finset.Iic (n + 1), AgeState d₁ d₂ × Fin 2) → ℝ := fun h ↦
        if (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).2 =
          (if 0 < remHighPrefix d₁ d₂ m₁ k₁ (n + 1) h then 1 else 0) then 0 else 1
      have hF_nn : ∀ ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2,
          0 ≤ F (Preorder.frestrictLe (n + 1) ω) :=
        fun ω ↦ by dsimp only [F]; split_ifs <;> norm_num
      have hF_int := integrable_prefix_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 (n + 1) F
      have hint0 : ∫ ω, F (Preorder.frestrictLe (n + 1) ω) ∂μ = 0 := by
        rw [integral_prefix_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 n F]
        have hzero : ∀ (h : Π _ : Finset.Iic n, AgeState d₁ d₂ × Fin 2) (a' : AgeState d₁ d₂),
            ∑ u' : Fin 2, ((π.stepRule n h a') u').toReal * F (extPrefix n h (a', u')) = 0 :=
          fun h a' ↦ by
            rw [hπ_step]
            refine Finset.sum_eq_zero fun u' _ ↦ ?_
            by_cases hu : u' = if 0 < nextRemHigh d₁ d₂ m₁ k₁ (remHighPrefix d₁ d₂ m₁ k₁ n h)
                (h ⟨n, Finset.mem_Iic.mpr le_rfl⟩).2 a' then 1 else 0
            · subst hu
              simp [F, extPrefix_last, remHighPrefix_extPrefix]
            · simp [PMF.pure_apply, hu]
        simp [hzero]
      filter_upwards [(integral_eq_zero_iff_of_nonneg hF_nn hF_int).mp hint0] with ω hω
      change (if (ω (n + 1)).2 =
          (if 0 < remHighPrefix d₁ d₂ m₁ k₁ (n + 1) (Preorder.frestrictLe (n + 1) ω)
            then 1 else 0) then (0 : ℝ) else 1) = 0 at hω
      by_cases heq : (ω (n + 1)).2 =
          if 0 < remHighPrefix d₁ d₂ m₁ k₁ (n + 1) (Preorder.frestrictLe (n + 1) ω)
            then 1 else 0
      · exact heq
      · simp [heq] at hω
    let Hpref : (m : ℕ) → (Π _ : Finset.Iic m, AgeState d₁ d₂ × Fin 2) → ℝ :=
      fun m h ↦ counterPot d₁ d₂ p₁ p₂ β g h₂ (h ⟨m, Finset.mem_Iic.mpr le_rfl⟩).1
        (remHighPrefix d₁ d₂ m₁ k₁ m h)
    have hint_H1 : ∫ ω, Hpref 1 (Preorder.frestrictLe 1 ω) ∂μ = 0 := by
      rw [integral_prefix_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 0 (Hpref 1)]
      have hae0 : (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦
          (1 - errProb p₁ p₂ (ω 0).2) *
            (∑ u' : Fin 2,
              ((π.stepRule 0 (Preorder.frestrictLe 0 ω)
                (AgeState.ofDelay d₁ d₂ (ω 0).2)) u').toReal *
                Hpref 1 (extPrefix 0 (Preorder.frestrictLe 0 ω)
                  (AgeState.ofDelay d₁ d₂ (ω 0).2, u'))) +
          errProb p₁ p₂ (ω 0).2 *
            (∑ u' : Fin 2,
              ((π.stepRule 0 (Preorder.frestrictLe 0 ω)
                (AgeState.addDelay d₁ d₂ (ω 0).1 (ω 0).2)) u').toReal *
                Hpref 1 (extPrefix 0 (Preorder.frestrictLe 0 ω)
                  (AgeState.addDelay d₁ d₂ (ω 0).1 (ω 0).2, u')))) =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hae_zero] with ω hω0
        have h0_fst : (ω 0).1 = 0 := congrArg Prod.fst hω0
        have h0_snd : (ω 0).2 = 0 := congrArg Prod.snd hω0
        have hadd0 : AgeState.addDelay d₁ d₂ 0 0 = AgeState.ofDelay d₁ d₂ 0 := by
          ext; rw [AgeState.coe_addDelay, AgeState.coe_zero, zero_add, AgeState.coe_ofDelay]
        have hval : ∀ u' : Fin 2, Hpref 1 (extPrefix 0 (Preorder.frestrictLe 0 ω)
            (AgeState.ofDelay d₁ d₂ 0, u')) = 0 := fun u' ↦ by
          dsimp only [Hpref]
          rw [extPrefix_last, remHighPrefix_extPrefix]
          change counterPot d₁ d₂ p₁ p₂ β g h₂ (AgeState.ofDelay d₁ d₂ 0)
            (nextRemHigh d₁ d₂ m₁ k₁ 0 (ω 0).2 (AgeState.ofDelay d₁ d₂ 0)) = 0
          rw [h0_snd]
          have hnr : nextRemHigh d₁ d₂ m₁ k₁ 0 0 (AgeState.ofDelay d₁ d₂ 0) = m₁ := by
            simp [nextRemHigh]
          rw [hnr, hh0]
        rw [h0_fst, h0_snd, hadd0]
        simp [hval]
      rw [integral_congr_ae hae0, integral_zero]
    have hsum_pure : ∀ (u0 : Fin 2) (c : ℝ),
        (∑ u' : Fin 2, ((PMF.pure u0) u').toReal * c) = c := fun u0 c ↦ by
      rw [← Finset.sum_mul]
      rcases Fin.exists_fin_two.mp ⟨u0, rfl⟩ with rfl | rfl <;>
        simp [Fin.sum_univ_two]
    have hstep_ge1 : ∀ k : ℕ,
        ∫ ω, Hpref (k + 1) (Preorder.frestrictLe (k + 1) ω) ∂μ =
          ∫ ω, instCost d₁ d₂ (ω (k + 1)).1 (ω (k + 1)).2 β ∂μ - g +
            ∫ ω, Hpref (k + 2) (Preorder.frestrictLe (k + 2) ω) ∂μ := fun k ↦ by
      set i := k + 1
      rw [integral_prefix_next_step hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 i (Hpref (i + 1))]
      have hae_eq : (fun ω : Π _ : ℕ, AgeState d₁ d₂ × Fin 2 ↦
          (1 - errProb p₁ p₂ (ω i).2) *
            (∑ u' : Fin 2,
              ((π.stepRule i (Preorder.frestrictLe i ω)
                (AgeState.ofDelay d₁ d₂ (ω i).2)) u').toReal *
                Hpref (i + 1) (extPrefix i (Preorder.frestrictLe i ω)
                  (AgeState.ofDelay d₁ d₂ (ω i).2, u'))) +
          errProb p₁ p₂ (ω i).2 *
            (∑ u' : Fin 2,
              ((π.stepRule i (Preorder.frestrictLe i ω)
                (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2)) u').toReal *
                Hpref (i + 1) (extPrefix i (Preorder.frestrictLe i ω)
                  (AgeState.addDelay d₁ d₂ (ω i).1 (ω i).2, u')))) =ᵐ[μ]
          fun ω ↦ Hpref i (Preorder.frestrictLe i ω) -
            (instCost d₁ d₂ (ω i).1 (ω i).2 β - g) := by
        filter_upwards [ae_age_le hd₂.le hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0, hae_act k] with ω hω_age hω_u
        have ha_pos : (0 : ℝ) < ((ω i).1 : ℝ) := hd₂.trans_le (hω_age.2 k)
        have hsum_pmf : ∀ (a' : AgeState d₁ d₂) (c : ℝ),
            (∑ u' : Fin 2, ((π.stepRule i (Preorder.frestrictLe i ω) a') u').toReal * c) = c :=
          fun a' c ↦ by rw [hπ_step]; exact hsum_pure _ c
        have hH_eval : ∀ (a' : AgeState d₁ d₂) (u' : Fin 2),
            Hpref (i + 1) (extPrefix i (Preorder.frestrictLe i ω) (a', u')) =
              counterPot d₁ d₂ p₁ p₂ β g h₂ a'
                (nextRemHigh d₁ d₂ m₁ k₁
                  (remHighPrefix d₁ d₂ m₁ k₁ i (Preorder.frestrictLe i ω)) (ω i).2 a') :=
          fun a' u' ↦ by dsimp only [Hpref]; rw [extPrefix_last, remHighPrefix_extPrefix]; rfl
        simp_rw [hH_eval, hsum_pmf]
        set r := remHighPrefix d₁ d₂ m₁ k₁ i (Preorder.frestrictLe i ω)
        have hadd_ne : ∀ u : Fin 2, AgeState.addDelay d₁ d₂ (ω i).1 u ≠ AgeState.ofDelay d₁ d₂ u :=
          fun u heq ↦ by
            have hc := congrArg (fun z : AgeState d₁ d₂ ↦ (z : ℝ)) heq
            rw [AgeState.coe_addDelay, AgeState.coe_ofDelay] at hc
            linarith
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · have hu0 : (ω i).2 = 0 := by rw [hω_u]; simp [hr0]
          have hnr_of : nextRemHigh d₁ d₂ m₁ k₁ r 0 (AgeState.ofDelay d₁ d₂ 0) = m₁ := by
            simp [nextRemHigh]
          have hnr_add : nextRemHigh d₁ d₂ m₁ k₁ r 0 (AgeState.addDelay d₁ d₂ (ω i).1 0) = 0 := by
            dsimp only [nextRemHigh]
            rw [ite_eq_right_iff.mpr fun c ↦ absurd c (hadd_ne 0), hr0]
          rw [hu0, errProb_zero, hnr_of, hnr_add, hh0]
          have hp := counterPot_zero_step (p₂ := p₂) hp₁_lt β g h₂ (ω i).1
          dsimp only [Hpref]; change _ = counterPot d₁ d₂ p₁ p₂ β g h₂ (ω i).1 r - _
          rw [hr0]; linarith
        · obtain ⟨r₀, hr₀⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
          have hu1 : (ω i).2 = 1 := by rw [hω_u]; simp [hr_pos]
          have hnr_of : nextRemHigh d₁ d₂ m₁ k₁ r 1 (AgeState.ofDelay d₁ d₂ 1) = m₁ + k₁ := by
            simp [nextRemHigh]
          have hnr_add : nextRemHigh d₁ d₂ m₁ k₁ r 1 (AgeState.addDelay d₁ d₂ (ω i).1 1) = r₀ := by
            dsimp only [nextRemHigh]
            rw [ite_eq_right_iff.mpr fun c ↦ absurd c (hadd_ne 1), hr₀]
            omega
          rw [hu1, errProb_one, hnr_of, hnr_add, hh1]
          have hp := counterPot_succ_step (p₁ := p₁) (p₂ := p₂) β g h₂ (ω i).1 r₀
          dsimp only [Hpref]; change _ = counterPot d₁ d₂ p₁ p₂ β g h₂ (ω i).1 r - _
          rw [hr₀]; linarith
      have hi_H := integrable_prefix_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 i (Hpref i)
      have hi_c := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 i
        (fun q ↦ instCost d₁ d₂ q.1 q.2 β)
      have hi_cg : Integrable (fun ω ↦ instCost d₁ d₂ (ω i).1 (ω i).2 β - g) μ :=
        hi_c.sub (integrable_const g)
      rw [integral_congr_ae hae_eq, integral_sub hi_H hi_cg,
        integral_sub hi_c (integrable_const g), integral_const, probReal_univ, one_smul]
      linarith
    have hc0 : ∫ ω, instCost d₁ d₂ (ω 0).1 (ω 0).2 β ∂μ = instCost d₁ d₂ 0 0 β := by
      rw [integral_init_step hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 (fun q ↦ instCost d₁ d₂ q.1 q.2 β), hπ_init]
      simp
    set s₀ := instCost d₁ d₂ 0 0 β - g
    have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ =
          (n : ℝ) * g + s₀ - ∫ ω, Hpref n (Preorder.frestrictLe n ω) ∂μ := fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction m with
      | zero =>
        rw [Nat.add_zero, Finset.range_one, Finset.sum_singleton, hc0, hint_H1]
        dsimp only [s₀]; push_cast; ring
      | succ m ih =>
        have hm1 : 1 ≤ 1 + m := Nat.le_add_right 1 m
        have heq_idx : 1 + (m + 1) = (1 + m) + 1 := by omega
        rw [heq_idx, Finset.sum_range_succ, ih hm1]
        have hs := hstep_ge1 m
        have h1 : m + 1 = 1 + m := by omega
        have h2 : m + 2 = (1 + m) + 1 := by omega
        rw [h1, h2] at hs
        push_cast; linarith
    obtain ⟨C₀, C₁, hC₁, hpot_bd⟩ := counterPot_linear_bound (d₁ := d₁) hd₂ hd₁₂ hp₁_lt hp₂₀
      hp₂_lt β g h₂ (m₁ + k₁)
    set K := C₁ * (d₁ / (1 - p₂)) + C₀
    have hbd_n : ∀ n : ℕ,
        |∫ ω, Hpref n (Preorder.frestrictLe n ω) ∂μ| ≤ K := fun n ↦ by
      have hi_H := integrable_prefix_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 n (Hpref n)
      have hi_a := integrable_step_fn hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ π 0 n (fun q ↦ (q.1 : ℝ))
      have hmono := integral_mono hi_H.norm ((hi_a.const_mul C₁).add (integrable_const C₀))
        fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact hpot_bd (ω n).1 (remHighPrefix_le d₁ d₂ m₁ k₁ n (Preorder.frestrictLe n ω))
      change ∫ ω, ‖Hpref n (Preorder.frestrictLe n ω)‖ ∂μ ≤
        ∫ ω, (C₁ * ((ω n).1 : ℝ) + C₀) ∂μ at hmono
      rw [integral_add (hi_a.const_mul C₁) (integrable_const C₀), integral_const_mul,
        integral_const, probReal_univ, one_smul] at hmono
      have hnorm : |∫ ω, Hpref n (Preorder.frestrictLe n ω) ∂μ| ≤
          ∫ ω, ‖Hpref n (Preorder.frestrictLe n ω)‖ ∂μ :=
        (Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _
      have hage := integral_age_le hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt π 0 n
      rw [AgeState.coe_zero, zero_add] at hage
      have hmul := mul_le_mul_of_nonneg_left hage hC₁
      dsimp only [K]; linarith
    let B := |s₀| + K
    have hdiff : ∀ n : ℕ, 1 ≤ n →
        |(1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ - g| ≤
          B / (n : ℝ) := fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [htele n hn, show (1 / (n : ℝ)) *
          ((n : ℝ) * g + s₀ - ∫ ω, Hpref n (Preorder.frestrictLe n ω) ∂μ) - g =
          (s₀ - ∫ ω, Hpref n (Preorder.frestrictLe n ω) ∂μ) / (n : ℝ) by
            field_simp [hn_pos.ne']; ring,
        abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right
        ((abs_sub _ _).trans (add_le_add le_rfl (hbd_n n))) hn_pos.le
    have ht0 : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have htend : Tendsto (fun n : ℕ ↦
        (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, ∫ ω, instCost d₁ d₂ (ω i).1 (ω i).2 β ∂μ)
        Filter.atTop (𝓝 g) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub ht0)
        (by simpa using ht0.const_add g)
        (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by linarith [(abs_le.mp (hdiff n hn)).1])
        (Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by linarith [(abs_le.mp (hdiff n hn)).2])
    exact htend.limsup_eq

end BranchCausalPolicy

section InnerAndStepExactness

private lemma lt_p₂_and_pos_of_reg {d₁ d₂ p₁ p₂ : ℝ} (hd₁₂ : d₂ ≤ d₁)
    (hp₁₀ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁)) :
    p₁ < p₂ ∧ 0 < p₂ := by
  have hp₁₂_lt : p₁ < p₂ := hp₁₂.lt_of_ne fun heq ↦ by
    rw [heq] at hreg
    exact absurd (lt_of_mul_lt_mul_right hreg (sub_pos.mpr hp₂_lt).le) (not_lt.mpr hd₁₂)
  exact ⟨hp₁₂_lt, hp₁₀.trans_lt hp₁₂_lt⟩

/-- In the low-after-threshold regime $d_1(1 - p_2) < d_2(1 - p_1)$ with $\beta \le \beta_{\max}$,
the inner golden-section threshold search `alg1InnerOptCost` computes the exact optimal average
cost `optAvgCost`. -/
theorem alg1InnerOptCost_eq_optAvgCost {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁)) {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) :
    alg1InnerOptCost d₁ d₂ p₁ p₂ β = optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  obtain ⟨hp₁₂_lt, hp₂_pos⟩ := lt_p₂_and_pos_of_reg hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg
  have hp₁_lt : p₁ < 1 := hp₁₂.trans_lt hp₂_lt
  obtain ⟨kOpt, _, mOpt, halg_eq, hmin⟩ :=
    exists_mem_Iic_isMin_alg1InnerOptCost hd₂ hd₁₂ hp₁₀ hp₁₂_lt hp₂_lt hreg hβ
  have hb := bddBelow_range_avgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β
  have hopt_le : optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β ≤
      alg1InnerOptCost d₁ d₂ p₁ p₂ β := by
    rw [halg_eq, ← avgCost_branchLowAfterCausalPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      hp₁₂ hp₂_pos hp₂_lt mOpt kOpt β]
    exact ciInf_le hb _
  obtain ⟨a₁Star, ha₁Star⟩ := theorem1_i_finite hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hreg β
  have halg_le : alg1InnerOptCost d₁ d₂ p₁ p₂ β ≤
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
    rw [← ha₁Star, halg_eq]
    by_cases ha : a₁Star < d₂
    · rw [avgCost_lowAfterThresholdPolicy_of_lt hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt ha β,
        ← avgCostLowAfter_one hp₁_lt hp₂_lt hp₂_pos 0 β, ← pow_zero p₂]
      exact hmin 0 (Finset.mem_Iic.mpr (Nat.zero_le _)) 0
    · rw [avgCost_lowAfterThresholdPolicy_of_ge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_pos hp₂_lt
        (not_lt.mp ha) β]
      exact hmin (intThresK₁ d₁ d₂ a₁Star)
        (Finset.mem_Iic.mpr (intThresK₁_le_floor hd₂ a₁Star)) (intThresM₁ d₁ d₂ a₁Star)
  exact le_antisymm halg_le hopt_le

/-- Single-iteration optimal average cost $J^*(\beta)$ evaluated inside the outer bisection loop
for candidate parameter $\beta$. -/
@[expose] noncomputable def alg1StepCost (d₁ d₂ p₁ p₂ β : ℝ) : ℝ :=
  if d₂ * (1 - p₁) ≤ d₁ * (1 - p₂) then
    avgCostHighAfter d₁ d₂ p₁ p₂ 0 0 β
  else
    alg1InnerOptCost d₁ d₂ p₁ p₂ β

/-- Unapplied definitional equality for `alg1StepCost`. -/
lemma alg1StepCost_def (d₁ d₂ p₁ p₂ β : ℝ) :
    alg1StepCost d₁ d₂ p₁ p₂ β =
      if d₂ * (1 - p₁) ≤ d₁ * (1 - p₂) then
        avgCostHighAfter d₁ d₂ p₁ p₂ 0 0 β
      else
        alg1InnerOptCost d₁ d₂ p₁ p₂ β := rfl

/-- Exactness of `alg1StepCost`: for every $\beta \le \beta_{\max}$, the inner cost evaluation
returns $p(\beta) = \inf_\pi J(\pi, \beta)$. -/
theorem alg1StepCost_eq_optAvgCost {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) :
    alg1StepCost d₁ d₂ p₁ p₂ β = optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ β := by
  rw [alg1StepCost_def]
  split_ifs with hreg
  · exact (theorem2_ii_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hreg hβ).1.symm
  · exact alg1InnerOptCost_eq_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
      (not_le.mp hreg) hβ

/-- Outer bisection sign criterion: for $\beta \le \beta_{\max}$,
$0 \le J^*(\beta) \iff \beta \le \bar{\Delta}^*$. -/
theorem alg1StepCost_nonneg_iff {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    {β : ℝ} (hβ : β ≤ betaMax d₁ d₂ p₁ p₂) :
    0 ≤ alg1StepCost d₁ d₂ p₁ p₂ β ↔
      β ≤ optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ := by
  rw [alg1StepCost_eq_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hβ,
    ← not_lt, ← not_lt (a := optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁),
    optAvgAge_lt_iff_optAvgCost_lt_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt β]

end InnerAndStepExactness

section OuterBisectionAndConvergence

/-- Single outer bisection step updating $(l, r)$ via the midpoint $\beta = (l + r) / 2$ and the
sign of `alg1StepCost`. -/
@[expose] noncomputable def alg1OuterStep (d₁ d₂ p₁ p₂ : ℝ) (lr : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact
    let β := (lr.1 + lr.2) / 2
    if 0 ≤ alg1StepCost d₁ d₂ p₁ p₂ β then (β, lr.2) else (lr.1, β)

/-- Iterated outer bisection bracket $(l_n, r_n)$ starting from $(\beta_{\min}, \beta_{\max})$. -/
@[expose] noncomputable def alg1OuterIter (d₁ d₂ p₁ p₂ : ℝ) (n : ℕ) : ℝ × ℝ :=
  (alg1OuterStep d₁ d₂ p₁ p₂)^[n] (betaMin d₂, betaMax d₁ d₂ p₁ p₂)

/-- Initial bracket of `alg1OuterIter` at $n = 0$. -/
@[simp, grind =] lemma alg1OuterIter_zero (d₁ d₂ p₁ p₂ : ℝ) :
    alg1OuterIter d₁ d₂ p₁ p₂ 0 = (betaMin d₂, betaMax d₁ d₂ p₁ p₂) := rfl

/-- Successor step of `alg1OuterIter`. -/
@[simp, grind =] lemma alg1OuterIter_succ (d₁ d₂ p₁ p₂ : ℝ) (n : ℕ) :
    alg1OuterIter d₁ d₂ p₁ p₂ (n + 1) =
      alg1OuterStep d₁ d₂ p₁ p₂ (alg1OuterIter d₁ d₂ p₁ p₂ n) :=
  Function.iterate_succ_apply' (alg1OuterStep d₁ d₂ p₁ p₂) n (betaMin d₂, betaMax d₁ d₂ p₁ p₂)

/-- Outer bisection bracket invariant: for every $n \in \mathbb{N}$,
$\beta_{\min} \le l_n \le \bar{\Delta}^* \le r_n \le \beta_{\max}$. -/
theorem alg1OuterIter_bracket {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) (n : ℕ) :
    betaMin d₂ ≤ (alg1OuterIter d₁ d₂ p₁ p₂ n).1 ∧
      (alg1OuterIter d₁ d₂ p₁ p₂ n).1 ≤ optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ∧
      optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ ≤ (alg1OuterIter d₁ d₂ p₁ p₂ n).2 ∧
      (alg1OuterIter d₁ d₂ p₁ p₂ n).2 ≤ betaMax d₁ d₂ p₁ p₂ := by
  induction n with
  | zero =>
    exact ⟨le_rfl, optAvgAge_ge_betaMin hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt,
      optAvgAge_le_betaMax hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt, le_rfl⟩
  | succ n ih =>
    rw [alg1OuterIter_succ]
    set lr := alg1OuterIter d₁ d₂ p₁ p₂ n
    set β := (lr.1 + lr.2) / 2
    have hβ_max : β ≤ betaMax d₁ d₂ p₁ p₂ := by dsimp only [β]; linarith [ih.1, ih.2.1, ih.2.2]
    dsimp only [alg1OuterStep]
    split_ifs with hsign
    · have hle := (alg1StepCost_nonneg_iff hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hβ_max).mp
        hsign
      exact ⟨by dsimp only [β]; linarith [ih.1, ih.2.1, ih.2.2.1], hle, ih.2.2.1, ih.2.2.2⟩
    · have hgt := not_le.mp ((alg1StepCost_nonneg_iff hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
        hβ_max).not.mp hsign)
      exact ⟨ih.1, ih.2.1, hgt.le, by dsimp only [β]; linarith [ih.2.1, ih.2.2.1, ih.2.2.2]⟩

/-- Exact geometric halving of the outer bisection bracket width:
$r_n - l_n = (\beta_{\max} - \beta_{\min}) / 2^n$. -/
theorem alg1OuterIter_width (d₁ d₂ p₁ p₂ : ℝ) (n : ℕ) :
    (alg1OuterIter d₁ d₂ p₁ p₂ n).2 - (alg1OuterIter d₁ d₂ p₁ p₂ n).1 =
      (betaMax d₁ d₂ p₁ p₂ - betaMin d₂) / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [alg1OuterIter_succ]
    dsimp only [alg1OuterStep]
    split_ifs <;>
    · rw [pow_succ, ← div_div, ← ih]; ring

private lemma exists_alg1OuterIter_width_le {ε₁ : ℝ} (hε : 0 < ε₁) (d₁ d₂ p₁ p₂ : ℝ) :
    ∃ n : ℕ, (alg1OuterIter d₁ d₂ p₁ p₂ n).2 - (alg1OuterIter d₁ d₂ p₁ p₂ n).1 ≤ ε₁ := by
  have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have ht : Tendsto (fun n : ℕ ↦ (betaMax d₁ d₂ p₁ p₂ - betaMin d₂) * (1 / 2 : ℝ) ^ n)
      Filter.atTop (𝓝 0) := by
    simpa using hpow0.const_mul (betaMax d₁ d₂ p₁ p₂ - betaMin d₂)
  obtain ⟨n, hn⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  refine ⟨n, ?_⟩
  rw [alg1OuterIter_width, div_eq_mul_inv, ← inv_pow, ← one_div]
  exact hn.le

/-- Stopping iteration count $N(\varepsilon_1) = \min\{n \in \mathbb{N} : r_n - l_n \le
\varepsilon_1\}$ of the outer bisection loop (totalized to `0` when $\varepsilon_1 \le 0$). -/
noncomputable def alg1NumIters (d₁ d₂ p₁ p₂ ε₁ : ℝ) : ℕ := by
  classical
  exact if hε : 0 < ε₁ then Nat.find (exists_alg1OuterIter_width_le hε d₁ d₂ p₁ p₂) else 0

/-- Output optimal-age estimate $\hat{\beta}(\varepsilon_1) = (l_N + r_N) / 2$ returned upon
termination of the outer bisection loop. -/
@[expose] noncomputable def alg1Beta (d₁ d₂ p₁ p₂ ε₁ : ℝ) : ℝ :=
  let lr := alg1OuterIter d₁ d₂ p₁ p₂ (alg1NumIters d₁ d₂ p₁ p₂ ε₁)
  (lr.1 + lr.2) / 2

/-- Finite termination and $\varepsilon_1$-accuracy of the outer bisection loop: for any tolerance
$\varepsilon_1 > 0$, the loop executes $N = \mathrm{alg1NumIters}$ iterations with
$r_k - l_k > \varepsilon_1$ for all $k < N$, terminates with $r_N - l_N \le \varepsilon_1$,
brackets $\bar{\Delta}^*$ within $\varepsilon_1$ at both endpoints, and achieves midpoint error
$|\hat{\beta}(\varepsilon_1) - \bar{\Delta}^*| \le \varepsilon_1 / 2$. -/
theorem alg1_terminates_and_accurate {d₁ d₂ p₁ p₂ ε₁ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hε : 0 < ε₁) :
    let N := alg1NumIters d₁ d₂ p₁ p₂ ε₁
    let lr := alg1OuterIter d₁ d₂ p₁ p₂ N
    let βStar := optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    (∀ k < N, ε₁ < (alg1OuterIter d₁ d₂ p₁ p₂ k).2 - (alg1OuterIter d₁ d₂ p₁ p₂ k).1) ∧
      lr.2 - lr.1 ≤ ε₁ ∧
      |lr.1 - βStar| ≤ ε₁ ∧
      |lr.2 - βStar| ≤ ε₁ ∧
      |alg1Beta d₁ d₂ p₁ p₂ ε₁ - βStar| ≤ ε₁ / 2 := by
  classical
  intro N lr βStar
  have hN_eq : N = Nat.find (exists_alg1OuterIter_width_le hε d₁ d₂ p₁ p₂) := by
    simp [N, alg1NumIters, hε]
  have hprev : ∀ k < N,
      ε₁ < (alg1OuterIter d₁ d₂ p₁ p₂ k).2 - (alg1OuterIter d₁ d₂ p₁ p₂ k).1 := fun k hk ↦ by
    rw [hN_eq] at hk
    exact not_le.mp (Nat.find_min (exists_alg1OuterIter_width_le hε d₁ d₂ p₁ p₂) hk)
  have hwidth : lr.2 - lr.1 ≤ ε₁ := by
    dsimp only [lr]; rw [hN_eq]
    exact Nat.find_spec (exists_alg1OuterIter_width_le hε d₁ d₂ p₁ p₂)
  have hbr := alg1OuterIter_bracket hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt N
  have hl_le : lr.1 ≤ βStar := hbr.2.1
  have hr_ge : βStar ≤ lr.2 := hbr.2.2.1
  refine ⟨hprev, hwidth, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  change |(lr.1 + lr.2) / 2 - βStar| ≤ ε₁ / 2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Geometric convergence of the lower bisection endpoint $l_n$ to $\bar{\Delta}^*$ as
$n \to \infty$. -/
theorem tendsto_alg1OuterIter_fst {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) :
    Tendsto (fun n : ℕ ↦ (alg1OuterIter d₁ d₂ p₁ p₂ n).1) Filter.atTop
      (𝓝 (optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁)) := by
  set βStar := optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
  have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hw : Tendsto (fun n : ℕ ↦ (betaMax d₁ d₂ p₁ p₂ - betaMin d₂) / (2 : ℝ) ^ n)
      Filter.atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ (betaMax d₁ d₂ p₁ p₂ - betaMin d₂) / (2 : ℝ) ^ n) =
        fun n : ℕ ↦ (betaMax d₁ d₂ p₁ p₂ - betaMin d₂) * (1 / 2 : ℝ) ^ n := by
      ext n; rw [div_eq_mul_inv, ← inv_pow, one_div]
    rw [hrew]
    simpa using hpow0.const_mul (betaMax d₁ d₂ p₁ p₂ - betaMin d₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hw) tendsto_const_nhds
    (Filter.Eventually.of_forall fun n ↦ ?_) (Filter.Eventually.of_forall fun n ↦ ?_)
  · have hbr := alg1OuterIter_bracket hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt n
    have hwid := alg1OuterIter_width d₁ d₂ p₁ p₂ n
    linarith [hbr.2.2.1]
  · exact (alg1OuterIter_bracket hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt n).2.1

/-- Geometric convergence of the upper bisection endpoint $r_n$ to $\bar{\Delta}^*$ as
$n \to \infty$. -/
theorem tendsto_alg1OuterIter_snd {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) :
    Tendsto (fun n : ℕ ↦ (alg1OuterIter d₁ d₂ p₁ p₂ n).2) Filter.atTop
      (𝓝 (optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁)) := by
  have hpow0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hw : Tendsto (fun n : ℕ ↦ (betaMax d₁ d₂ p₁ p₂ - betaMin d₂) / (2 : ℝ) ^ n)
      Filter.atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ (betaMax d₁ d₂ p₁ p₂ - betaMin d₂) / (2 : ℝ) ^ n) =
        fun n : ℕ ↦ (betaMax d₁ d₂ p₁ p₂ - betaMin d₂) * (1 / 2 : ℝ) ^ n := by
      ext n; rw [div_eq_mul_inv, ← inv_pow, one_div]
    rw [hrew]
    simpa using hpow0.const_mul (betaMax d₁ d₂ p₁ p₂ - betaMin d₂)
  have hsum := (tendsto_alg1OuterIter_fst hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt).add hw
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  linarith [alg1OuterIter_width d₁ d₂ p₁ p₂ n]

/-- Geometric convergence of the outer bisection midpoint $(l_n + r_n) / 2$ to $\bar{\Delta}^*$
as $n \to \infty$. -/
theorem tendsto_alg1OuterIter_midpoint {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) :
    Tendsto (fun n : ℕ ↦
        ((alg1OuterIter d₁ d₂ p₁ p₂ n).1 + (alg1OuterIter d₁ d₂ p₁ p₂ n).2) / 2)
      Filter.atTop (𝓝 (optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁)) := by
  have h := ((tendsto_alg1OuterIter_fst hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt).add
    (tendsto_alg1OuterIter_snd hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt)).div_const 2
  rwa [add_self_div_two] at h

/-- Convergence of the tolerance-indexed output `alg1Beta d₁ d₂ p₁ p₂ ε₁` to $\bar{\Delta}^*$ as
$\varepsilon_1 \to 0^+$. -/
theorem tendsto_alg1Beta {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1) :
    Tendsto (fun ε₁ : ℝ ↦ alg1Beta d₁ d₂ p₁ p₂ ε₁)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁)) := by
  set βStar := optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
  have hhalf : Tendsto (fun ε₁ : ℝ ↦ ε₁ / 2) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).div_const
      (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hhalf)
    (by simpa using hhalf.const_add βStar)
    (Filter.Eventually.mono (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
      fun ε₁ (hε : 0 < ε₁) ↦ ?_)
    (Filter.Eventually.mono (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))
      fun ε₁ (hε : 0 < ε₁) ↦ ?_)
  · have hacc := (alg1_terminates_and_accurate hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hε).2.2.2.2
    linarith [(abs_le.mp hacc).1]
  · have hacc := (alg1_terminates_and_accurate hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hε).2.2.2.2
    linarith [(abs_le.mp hacc).2]

end OuterBisectionAndConvergence

section OptimalPolicySynthesisAndWitness

/-- Optimal policy synthesis in Regime 1 ($d_1(1 - p_2) < d_2(1 - p_1)$): at $\beta =
\bar{\Delta}^*$, the integer threshold pair $(k_{\mathrm{opt}}, m_{\mathrm{opt}})$ attaining
`alg1InnerOptCost` yields an AoI-optimal policy `branchLowAfterCausalPolicy d₁ d₂ mOpt kOpt`
achieving $\bar{\Delta}(\pi) = \bar{\Delta}^*$. -/
theorem alg1_optPolicy_regime1 {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₁ * (1 - p₂) < d₂ * (1 - p₁)) :
    let βStar := optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    ∃ kOpt ∈ Finset.Iic ⌊d₁ / d₂⌋₊, ∃ mOpt : ℕ,
      alg1InnerOptCost d₁ d₂ p₁ p₂ βStar =
        avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) kOpt βStar ∧
      avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) kOpt βStar = 0 ∧
      avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
        (branchLowAfterCausalPolicy d₁ d₂ mOpt kOpt) = βStar := by
  intro βStar
  obtain ⟨hp₁₂_lt, hp₂_pos⟩ := lt_p₂_and_pos_of_reg hd₁₂ hp₁₀ hp₁₂ hp₂_lt hreg
  have hβ_max := optAvgAge_le_betaMax hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
  have hpStar := (optAvgAge_eq_iff_optAvgCost_eq_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    βStar).mp rfl
  obtain ⟨kOpt, hkOpt, mOpt, halg_eq, _⟩ :=
    exists_mem_Iic_isMin_alg1InnerOptCost hd₂ hd₁₂ hp₁₀ hp₁₂_lt hp₂_lt hreg hβ_max
  have hcost_opt : avgCostLowAfter d₁ d₂ p₁ p₂ (p₂ ^ mOpt) kOpt βStar =
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ βStar :=
    halg_eq.symm.trans (alg1InnerOptCost_eq_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
      hreg hβ_max)
  have hpol_cost : avgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
      (branchLowAfterCausalPolicy d₁ d₂ mOpt kOpt) βStar =
      optAvgCost d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ βStar :=
    (avgCost_branchLowAfterCausalPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_pos hp₂_lt
      mOpt kOpt βStar).trans hcost_opt
  exact ⟨kOpt, hkOpt, mOpt, halg_eq, hcost_opt.trans hpStar,
    (avgAge_eq_optAvgAge_iff_avgCost_eq_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
      βStar hpStar _).mpr hpol_cost⟩

/-- Optimal policy synthesis in Regime 2 ($d_2(1 - p_1) \le d_1(1 - p_2)$): the constant high-rate
policy `constHighPolicy d₁ d₂` achieves $\bar{\Delta}(\pi) = \bar{\Delta}^* =
(\frac{1}{1 - p_2} + \frac{1}{2}) d_2$ and $J^*(\bar{\Delta}^*) = 0$. -/
theorem alg1_optPolicy_regime2 {d₁ d₂ p₁ p₂ : ℝ}
    (hd₂ : 0 < d₂) (hd₁₂ : d₂ ≤ d₁) (hp₁₀ : 0 ≤ p₁) (hp₁₁ : p₁ ≤ 1)
    (hp₂₀ : 0 ≤ p₂) (hp₂₁ : p₂ ≤ 1) (hp₁₂ : p₁ ≤ p₂) (hp₂_lt : p₂ < 1)
    (hreg : d₂ * (1 - p₁) ≤ d₁ * (1 - p₂)) :
    let βStar := optAvgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁
    avgAge d₁ d₂ p₁ p₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ (constHighPolicy d₁ d₂) = βStar ∧
      βStar = (1 / (1 - p₂) + 1 / 2) * d₂ ∧
      alg1StepCost d₁ d₂ p₁ p₂ βStar = 0 := by
  intro βStar
  have h1 := (theorem1_ii_optAvgAge hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hreg).1
  have h2 := avgAge_constHighPolicy hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₂_lt
  have hβ_max := optAvgAge_le_betaMax hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
  have hpStar := (optAvgAge_eq_iff_optAvgCost_eq_zero hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt
    βStar).mp rfl
  exact ⟨h1, h1.symm.trans h2,
    (alg1StepCost_eq_optAvgCost hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hβ_max).trans hpStar⟩

/-- Concrete convergence and policy-synthesis witness at $(d_1, d_2, p_1, p_2) = (3, 2, 1/10, 3/5)$
and tolerance $\varepsilon_1 = 1/10$: the system lies strictly in the low-after-threshold regime,
the outer bisection terminates in $5$ iterations, estimates $\bar{\Delta}^*$ within $1/20$, and
synthesizes an AoI-optimal policy with $k_{\mathrm{opt}} \le 1$. -/
theorem witness_alg1_convergence :
    let hp₁₀ : (0 : ℝ) ≤ 1 / 10 := by norm_num
    let hp₁₁ : (1 / 10 : ℝ) ≤ 1 := by norm_num
    let hp₂₀ : (0 : ℝ) ≤ 3 / 5 := by norm_num
    let hp₂₁ : (3 / 5 : ℝ) ≤ 1 := by norm_num
    let βStar := optAvgAge 3 2 (1 / 10) (3 / 5) hp₁₀ hp₁₁ hp₂₀ hp₂₁
    (3 : ℝ) * (1 - 3 / 5) < 2 * (1 - 1 / 10) ∧
      alg1NumIters 3 2 (1 / 10) (3 / 5) (1 / 10) = 5 ∧
      |alg1Beta 3 2 (1 / 10) (3 / 5) (1 / 10) - βStar| ≤ 1 / 20 ∧
      ∃ kOpt ≤ 1, ∃ mOpt : ℕ,
        avgAge 3 2 (1 / 10) (3 / 5) hp₁₀ hp₁₁ hp₂₀ hp₂₁
          (branchLowAfterCausalPolicy 3 2 mOpt kOpt) = βStar := by
  classical
  intro hp₁₀ hp₁₁ hp₂₀ hp₂₁ βStar
  have hd₂ : (0 : ℝ) < 2 := by norm_num
  have hd₁₂ : (2 : ℝ) ≤ 3 := by norm_num
  have hp₁₂ : (1 / 10 : ℝ) ≤ 3 / 5 := by norm_num
  have hp₂_lt : (3 / 5 : ℝ) < 1 := by norm_num
  have hreg : (3 : ℝ) * (1 - 3 / 5) < 2 * (1 - 1 / 10) := by norm_num
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have hbmin : betaMin 2 = 3 := by rw [betaMin_def]; norm_num
  have hbmax : betaMax 3 2 (1 / 10) (3 / 5) = 29 / 6 := by
    rw [betaMax_def, min_eq_left] <;> norm_num
  have hN : alg1NumIters 3 2 (1 / 10) (3 / 5) (1 / 10) = 5 := by
    simp only [alg1NumIters, hε, ↓reduceDIte]
    refine (Nat.find_eq_iff (exists_alg1OuterIter_width_le hε 3 2 (1 / 10) (3 / 5))).mpr ⟨?_, ?_⟩
    · rw [alg1OuterIter_width, hbmax, hbmin]; norm_num
    · intro k hk
      rw [alg1OuterIter_width, hbmax, hbmin]
      have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 4 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [not_le, lt_div_iff₀ hpos]
      linarith
  have hacc := (alg1_terminates_and_accurate hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hε).2.2.2.2
  have hacc' : |alg1Beta 3 2 (1 / 10) (3 / 5) (1 / 10) - βStar| ≤ 1 / 20 := by
    linarith [show (1 / 10 : ℝ) / 2 = 1 / 20 by norm_num]
  obtain ⟨kOpt, hkOpt, mOpt, _, _, hopt⟩ :=
    alg1_optPolicy_regime1 hd₂ hd₁₂ hp₁₀ hp₁₁ hp₂₀ hp₂₁ hp₁₂ hp₂_lt hreg
  have hfl : ⌊(3 : ℝ) / 2⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  refine ⟨hreg, hN, hacc', kOpt, ?_, mOpt, hopt⟩
  have hk := Finset.mem_Iic.mp hkOpt
  rwa [hfl] at hk

end OptimalPolicySynthesisAndWitness

end Papers.arxiv_2012_09351
