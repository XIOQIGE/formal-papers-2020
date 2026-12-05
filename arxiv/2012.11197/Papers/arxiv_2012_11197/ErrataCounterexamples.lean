module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Shalev, Amichai Painsky, Irad
   Ben-Gal, "Neural Joint Entropy Estimation", arXiv:2012.11197 (v1),
   https://arxiv.org/abs/2012.11197v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11197.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Independence.InfinitePi

/-!
# Neural Joint Entropy Estimation: Errata Counterexamples

Counterexamples refuting three literal claims in `main.tex`
(`arXiv:2012.11197v1`) under all standing hypotheses of the paper (compact parameter hypercube
`paramBox _ 1`, binary target alphabet `a_y = 2 ≥ 2`, smooth `Real.sigmoid` activation, uniform
bounded log-loss over `paramBox _ 1 × Set.univ`, and correlated full-support i.i.d.
`Measure.infinitePi` joint processes with strictly positive conditional entropy).

## Main declarations

- Correlated full-support process: `correlated78PMF`, `correlated78Measure`,
  `correlated78IIDMeasure`, `correlated78IIDMeasure_cylinder`,
  `correlated78IIDMeasure_not_indepFun`, `condEntropyRVReal_correlated78IIDMeasure_eq`,
  `one_quarter_lt_condEntropyRVReal_correlated78IIDMeasure`,
  `condEntropyRVReal_correlated78IIDMeasure_lt_log_two_sub_quarter`,
  `condEntropyRVReal_correlated78IIDMeasure_pos`.
- Compact-box uniform log-loss bound for logistic sigmoid networks:
  `exists_uniformLogLossBound_paramBox_univ_sigmoid`.
- Finite-sample probability-1 cross-entropy counterexample: `counterexampleNet₀`,
  `counterexampleNet₀_def`, `counterexampleNet₀_toParam_mem_paramBox`,
  `classifierCE_counterexampleNet₀_eq`,
  `measure_abs_empiricalClassifierCE_sub_classifierCE_counterexampleNet₀_lt_one`,
  `lemma_estimate_counterexample`.
- Finite-sample and deterministic-`N` conditional-entropy counterexamples:
  `not_ae_abs_condEntropyRVReal_sub_empiricalClassifierCE_le`,
  `lemma_univariate_cond_entropy_counterexample`,
  `deterministic_N_cond_entropy_counterexample`.
- Global unboundedness of log-loss over `ℝ^k`: `global_unbounded_log_loss`,
  `not_isUniformLogLossBounded_univ`.

## Source correspondence (`main.tex`)

-  (`main.tex:383-390`): `counterexampleNet₀`,
  `classifierCE_counterexampleNet₀_eq`,
  `measure_abs_empiricalClassifierCE_sub_classifierCE_counterexampleNet₀_lt_one`,
  `lemma_estimate_counterexample`.
-  (`main.tex:396-402`):
  `not_ae_abs_condEntropyRVReal_sub_empiricalClassifierCE_le`,
  `lemma_univariate_cond_entropy_counterexample`.
- Strong consistency definition (`main.tex:311-317`):
  `deterministic_N_cond_entropy_counterexample`.
- Global bounded log-loss assumption (`main.tex:289`): `global_unbounded_log_loss`,
  `not_isUniformLogLossBounded_univ` (contrasting with
  `exists_uniformLogLossBound_paramBox_univ_sigmoid`).

## Formalization Notes

1. **Finite-sample probability-1 cross-entropy convergence (,
   `main.tex:383-390`)**: `main.tex:386-389` invokes the uniform law of large numbers (which
   gives convergence in probability) to claim that for any `\varepsilon > 0` and every
   `\theta \in \Theta`, there exists `n \ge N` such that
   `P(|\widehat{CE}_n(G_\theta(Y|\underline{X})) - CE(G_\theta(Y|\underline{X}))| \le`
   `\varepsilon/2) = 1`.
   On the correlated full-support binary i.i.d. process `correlated78IIDMeasure` with
   `\Theta = [-1, 1]^k`, logistic sigmoid activation, `a_y = 2`, and uniform bounded log-loss
   across `\Theta \times \mathbb{R}`, the network `counterexampleNet₀` achieves
   `\widehat{CE}_n = \log(1 + e) - 1` on the constant `Y = 0` cylinder of measure `2^{-n} > 0`
   (while `CE = \log(1 + e) - 1/2`), and `\widehat{CE}_0 = 0`, keeping the probability strictly
   below `1` for every `n`.
2. **Literal finite-sample and deterministic-`N` conditional-entropy consistency
   (, `main.tex:396-402`, and `main.tex:311-317`)**:
   `main.tex:398-401` asks for a single `n \ge N` and network satisfying
   `|H(Y|\underline{X}) - \widehat{CE}_n| \le \varepsilon` almost surely, and `main.tex:314-317`
   similarly places `N` and the network choice outside the `a.e.` quantifier. Under the
   `(7/16, 1/16, 1/16, 7/16)` binary i.i.d. law, `1/4 < H(Y|X) < \log 2 - 1/4`. For any
   dimension `d`, width `N_hid`, activation, encoding `\varphi`, and softmax network, every
   `n \ge 1` assigns positive measure `(7/16)^n` and `(1/16)^n` to the `(0,0)^n` and `(0,1)^n`
   cylinders; almost-sure `1/8`-accuracy would force both predicted conditional probabilities at
   `x = 0` to exceed `1/2`, contradicting `\sum_y G(y|0) = 1` (while `n = 0` gives
   `\widehat{CE}_0 = 0` and `H > 1/4 > 1/8`). Placing `N(\omega)` inside the `a.e.` quantifier
   resolves this discrepancy.
3. **Global log-loss boundedness over `\mathbb{R}^k` (`main.tex:289`)**: `main.tex:289` assumes
   `-\log(G_\theta(y|\underline{x})) \le \eta` for all `\underline{x}` and all
   `\theta \in \mathbb{R}^k`. While uniform boundedness holds on compact parameter sets
   `paramBox _ R`, over all `\theta \in \mathbb{R}^k` output logit biases make
   `-\log(G_\theta(y|\underline{x}))` arbitrarily large for every `d`, `N`, `a_y \ge 2`,
   activation, and input `x`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix Topology
open MeasureTheory ProbabilityTheory Filter

namespace Papers.arxiv_2012_11197

/-! ### Correlated Full-Support Process on `Fin 2 × Fin 2` -/

section CorrelatedProcess

/-- Correlated full-support probability mass function on `Fin 2 × Fin 2` with probabilities
`7 / 16` on `(0, 0)` and `(1, 1)` and `1 / 16` on `(0, 1)` and `(1, 0)`. -/
def correlated78PMF : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun p ↦ (((if p.1 = p.2 then (7 : ℕ) else 1 : ℕ) : ℝ≥0∞) / 16)) (by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    norm_cast
    rw [show (∑ p : Fin 2 × Fin 2, if p.1 = p.2 then (7 : ℕ) else 1) = 16 by decide]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

lemma correlated78PMF_def : correlated78PMF =
    PMF.ofFintype (fun p ↦ (((if p.1 = p.2 then (7 : ℕ) else 1 : ℕ) : ℝ≥0∞) / 16)) (by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      norm_cast
      rw [show (∑ p : Fin 2 × Fin 2, if p.1 = p.2 then (7 : ℕ) else 1) = 16 by decide]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)) := rfl

@[simp, grind =] lemma correlated78PMF_apply (p : Fin 2 × Fin 2) :
    correlated78PMF p = (((if p.1 = p.2 then (7 : ℕ) else 1 : ℕ) : ℝ≥0∞) / 16) := rfl

/-- Joint probability measure associated with `correlated78PMF`. -/
def correlated78Measure : Measure (Fin 2 × Fin 2) := correlated78PMF.toMeasure

lemma correlated78Measure_def : correlated78Measure = correlated78PMF.toMeasure := rfl

instance instIsProbabilityMeasureCorrelated78Measure :
    IsProbabilityMeasure correlated78Measure :=
  PMF.toMeasure.isProbabilityMeasure correlated78PMF

/-- Singleton measure evaluation for `correlated78Measure`. -/
lemma correlated78Measure_singleton (p : Fin 2 × Fin 2) :
    correlated78Measure {p} = (((if p.1 = p.2 then (7 : ℕ) else 1 : ℕ) : ℝ≥0∞) / 16) := by
  rw [correlated78Measure_def,
    correlated78PMF.toMeasure_apply_singleton p (measurableSet_singleton p),
    correlated78PMF_apply]

/-- Every point of `Fin 2 × Fin 2` has strictly positive `correlated78Measure` probability. -/
theorem correlated78Measure_pos (p : Fin 2 × Fin 2) : 0 < correlated78Measure {p} := by
  rw [correlated78Measure_singleton]
  split_ifs <;> norm_num

private lemma correlated78Measure_real_singleton (p : Fin 2 × Fin 2) :
    correlated78Measure.real {p} = if p.1 = p.2 then (7 : ℝ) / 16 else (1 : ℝ) / 16 := by
  rw [Measure.real, correlated78Measure_singleton]
  split_ifs <;> simp

/-- Second marginal singleton probability of `correlated78Measure` equals `1 / 2`. -/
lemma correlated78Measure_snd_singleton (y : Fin 2) :
    correlated78Measure.snd {y} = (1 : ℝ≥0∞) / 2 := by
  rw [Measure.snd_apply (measurableSet_singleton y)]
  have hpre : Prod.snd ⁻¹' ({y} : Set (Fin 2)) =
      ({(0, y)} ∪ {(1, y)} : Set (Fin 2 × Fin 2)) := by
    ext ⟨x, y'⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq]
    fin_cases x <;> simp
  rw [hpre, measure_union (by simp) (measurableSet_singleton _),
    correlated78Measure_singleton, correlated78Measure_singleton]
  fin_cases y <;>
    exact (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp (by
      rw [ENNReal.toReal_add]
      · simp_rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
        norm_num
      · finiteness
      · finiteness)

private lemma correlated78Measure_snd_real_singleton (y : Fin 2) :
    correlated78Measure.snd.real {y} = (1 : ℝ) / 2 := by
  rw [Measure.real, correlated78Measure_snd_singleton]
  norm_num

/-- `correlated78Measure` is invariant under coordinate swap `Prod.swap`. -/
lemma correlated78Measure_map_swap : correlated78Measure.map Prod.swap = correlated78Measure := by
  have hpmf : correlated78PMF.map Prod.swap = correlated78PMF := by
    ext p
    rw [PMF.map_apply, tsum_eq_single (p.2, p.1)]
    · simp [eq_comm]
    · intro q hq
      have hne : p ≠ Prod.swap q := fun h ↦ hq (by rw [h]; rfl)
      simp [hne]
  rw [correlated78Measure_def, PMF.toMeasure_map _ _ measurable_swap, hpmf]

/-- Canonical i.i.d. sequence measure `Measure.infinitePi (fun _ ↦ correlated78Measure)` on
`ℕ → Fin 2 × Fin 2`. -/
def correlated78IIDMeasure : Measure (ℕ → Fin 2 × Fin 2) :=
  Measure.infinitePi fun _ : ℕ ↦ correlated78Measure

lemma correlated78IIDMeasure_def :
    correlated78IIDMeasure = Measure.infinitePi fun _ : ℕ ↦ correlated78Measure := rfl

instance instIsProbabilityMeasureCorrelated78IIDMeasure :
    IsProbabilityMeasure correlated78IIDMeasure := by
  rw [correlated78IIDMeasure_def]
  infer_instance

/-- Cylinder measure formula for finite prefix events under `correlated78IIDMeasure`. -/
theorem correlated78IIDMeasure_cylinder (S : Set (Fin 2 × Fin 2)) (n : ℕ) :
    correlated78IIDMeasure {ω : ℕ → Fin 2 × Fin 2 | ∀ i < n, ω i ∈ S} =
      (correlated78Measure S) ^ n := by
  have hset : {ω : ℕ → Fin 2 × Fin 2 | ∀ i < n, ω i ∈ S} =
      (Finset.range n : Set ℕ).pi (fun _ ↦ S) := by
    ext ω
    simp
  rw [correlated78IIDMeasure_def, hset,
    Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete, Finset.prod_const,
    Finset.card_range]

private lemma correlated78IIDMeasure_eval0_map :
    correlated78IIDMeasure.map (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω 0) = correlated78Measure :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ correlated78Measure) 0

/-- Under `correlated78IIDMeasure`, the coordinates `(ω 0).1` and `(ω 0).2` are not independent.
-/
theorem correlated78IIDMeasure_not_indepFun :
    ¬ IndepFun (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω 0).1) (fun ω ↦ (ω 0).2)
      correlated78IIDMeasure := by
  intro hind
  have hinter := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
    {0} {0} (measurableSet_singleton 0) (measurableSet_singleton 0)
  have hmeas0 : Measurable (fun ω : ℕ → Fin 2 × Fin 2 ↦ ω 0) :=
    measurable_pi_apply (X := fun _ : ℕ ↦ Fin 2 × Fin 2) 0
  have h00 : correlated78IIDMeasure
      ((fun ω ↦ (ω 0).1) ⁻¹' {0} ∩ (fun ω ↦ (ω 0).2) ⁻¹' {0}) = (7 : ℝ≥0∞) / 16 := by
    have hpre : ((fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω 0).1) ⁻¹' {0} ∩
        (fun ω ↦ (ω 0).2) ⁻¹' {0}) = (fun ω ↦ ω 0) ⁻¹' {(0, 0)} := by
      ext ω
      simp [Prod.ext_iff]
    rw [hpre, ← Measure.map_apply hmeas0 (measurableSet_singleton (0, 0)),
      correlated78IIDMeasure_eval0_map, correlated78Measure_singleton]
    simp
  have hx0 : correlated78IIDMeasure ((fun ω ↦ (ω 0).1) ⁻¹' {0}) = (1 : ℝ≥0∞) / 2 := by
    have hpre : (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω 0).1) ⁻¹' {0} =
        (fun ω ↦ ω 0) ⁻¹' (Prod.fst ⁻¹' {0}) := rfl
    rw [hpre, ← Measure.map_apply hmeas0 MeasurableSet.of_discrete,
      correlated78IIDMeasure_eval0_map, ← Measure.fst_apply (measurableSet_singleton 0),
      ← Measure.snd_map_swap, correlated78Measure_map_swap, correlated78Measure_snd_singleton]
  have hy0 : correlated78IIDMeasure ((fun ω ↦ (ω 0).2) ⁻¹' {0}) = (1 : ℝ≥0∞) / 2 := by
    have hpre : (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω 0).2) ⁻¹' {0} =
        (fun ω ↦ ω 0) ⁻¹' (Prod.snd ⁻¹' {0}) := rfl
    rw [hpre, ← Measure.map_apply hmeas0 MeasurableSet.of_discrete,
      correlated78IIDMeasure_eval0_map, ← Measure.snd_apply (measurableSet_singleton 0),
      correlated78Measure_snd_singleton]
  rw [h00, hx0, hy0] at hinter
  have hinterr := congrArg ENNReal.toReal hinter
  norm_num at hinterr

/-- Exact formula `H(Y₀ | X₀) = (7/8) log (8/7) + (3/8) log 2` for `correlated78IIDMeasure`. -/
theorem condEntropyRVReal_correlated78IIDMeasure_eq :
    InformationTheory.condEntropyRVReal (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω 0).2)
      (fun ω ↦ (ω 0).1) correlated78IIDMeasure =
      (7 / 8 : ℝ) * Real.log (8 / 7) + (3 / 8 : ℝ) * Real.log 2 := by
  rw [InformationTheory.condEntropyRVReal_def]
  have hmap : correlated78IIDMeasure.map (fun ω : ℕ → Fin 2 × Fin 2 ↦ ((ω 0).2, (ω 0).1)) =
      correlated78Measure := by
    change correlated78IIDMeasure.map (Prod.swap ∘ fun ω : ℕ → Fin 2 × Fin 2 ↦ ω 0) =
      correlated78Measure
    rw [← Measure.map_map measurable_swap (measurable_pi_apply 0),
      correlated78IIDMeasure_eval0_map, correlated78Measure_map_swap]
  rw [hmap, InformationTheory.condEntropyReal_def, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [correlated78Measure_real_singleton, correlated78Measure_snd_real_singleton]
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  norm_num [hlog8]
  ring

/-- Lower bound `1 / 4 < H(Y₀ | X₀)` on `correlated78IIDMeasure`. -/
theorem one_quarter_lt_condEntropyRVReal_correlated78IIDMeasure :
    (1 / 4 : ℝ) < InformationTheory.condEntropyRVReal (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω 0).2)
      (fun ω ↦ (ω 0).1) correlated78IIDMeasure := by
  rw [condEntropyRVReal_correlated78IIDMeasure_eq]
  have h87 : 0 ≤ Real.log (8 / 7) := Real.log_nonneg (by norm_num)
  have hlog2 := Real.log_two_gt_d9
  linarith

/-- Strict upper bound `H(Y₀ | X₀) < log 2 - 1 / 4` on `correlated78IIDMeasure`. -/
theorem condEntropyRVReal_correlated78IIDMeasure_lt_log_two_sub_quarter :
    InformationTheory.condEntropyRVReal (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω 0).2)
      (fun ω ↦ (ω 0).1) correlated78IIDMeasure < Real.log 2 - 1 / 4 := by
  rw [condEntropyRVReal_correlated78IIDMeasure_eq]
  have h87 : Real.log (8 / 7) ≤ 8 / 7 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hlog2 := Real.log_two_gt_d9
  linarith

/-- Strict positivity `0 < H(Y₀ | X₀)` on `correlated78IIDMeasure`. -/
theorem condEntropyRVReal_correlated78IIDMeasure_pos :
    0 < InformationTheory.condEntropyRVReal (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω 0).2)
      (fun ω ↦ (ω 0).1) correlated78IIDMeasure :=
  lt_trans (by norm_num) one_quarter_lt_condEntropyRVReal_correlated78IIDMeasure

end CorrelatedProcess

/-! ### Uniform Log-Loss Boundedness on `paramBox` with `Real.sigmoid` -/

section SigmoidUniformBound

/-- For `Real.sigmoid`-activated softmax networks, a compact parameter hypercube `paramBox _ R`
(`0 ≤ R`) admits a finite uniform log-loss bound across all inputs `x ∈ Set.univ`. -/
theorem exists_uniformLogLossBound_paramBox_univ_sigmoid (d N a_y : ℕ) [NeZero a_y]
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ η : ℝ, IsUniformLogLossBounded (paramBox (SoftmaxClassifierNet.paramDim d N a_y) R)
      Set.univ (SoftmaxClassifierNet.paramProb d N a_y Real.sigmoid) η := by
  let B : ℝ := ((N : ℝ) + 1) * R
  have hB : 0 ≤ B := mul_nonneg (by positivity) hR
  refine ⟨Real.log (a_y : ℝ) + 2 * B, fun θ hθ x _ y ↦ ?_⟩
  let net := SoftmaxClassifierNet.ofParam d N a_y θ
  have hlogits : ∀ y' : Fin a_y, |net.logits Real.sigmoid x y'| ≤ B := fun y' ↦ by
    rw [SoftmaxClassifierNet.logits_apply]
    have hW₂ : ∀ k : Fin N, |net.W₂ y' k| ≤ R := fun k ↦ abs_le.mpr
      (hθ (SoftmaxClassifierNet.paramIndexEquiv d N a_y
        (Sum.inr (Sum.inr (Sum.inl (y', k))))) (Set.mem_univ _))
    have hb₂ : |net.b₂ y'| ≤ R := abs_le.mpr
      (hθ (SoftmaxClassifierNet.paramIndexEquiv d N a_y (Sum.inr (Sum.inr (Sum.inr y'))))
        (Set.mem_univ _))
    have hsig : ∀ k : Fin N,
        |Real.sigmoid ((net.W₁.mulVec x) k + net.b₁ k)| ≤ 1 := fun k ↦
      abs_le.mpr ⟨by linarith [Real.sigmoid_nonneg ((net.W₁.mulVec x) k + net.b₁ k)],
        Real.sigmoid_le_one _⟩
    have hsum : |∑ k : Fin N, net.W₂ y' k * Real.sigmoid ((net.W₁.mulVec x) k + net.b₁ k)| ≤
        (N : ℝ) * R := by
      calc |∑ k : Fin N, net.W₂ y' k * Real.sigmoid ((net.W₁.mulVec x) k + net.b₁ k)|
          ≤ ∑ k : Fin N, |net.W₂ y' k * Real.sigmoid ((net.W₁.mulVec x) k + net.b₁ k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin N, |net.W₂ y' k| * |Real.sigmoid ((net.W₁.mulVec x) k + net.b₁ k)| := by
            simp_rw [abs_mul]
        _ ≤ ∑ _k : Fin N, R * 1 := Finset.sum_le_sum fun k _ ↦
            mul_le_mul (hW₂ k) (hsig k) (abs_nonneg _) hR
        _ = (N : ℝ) * R := by simp
    calc |(∑ k : Fin N, net.W₂ y' k * Real.sigmoid ((net.W₁.mulVec x) k + net.b₁ k)) +
            net.b₂ y'|
        ≤ |∑ k : Fin N, net.W₂ y' k * Real.sigmoid ((net.W₁.mulVec x) k + net.b₁ k)| +
            |net.b₂ y'| := abs_add_le _ _
      _ ≤ (N : ℝ) * R + R := add_le_add hsum hb₂
      _ = B := by dsimp [B]; ring
  have hexp_sum : ∑ y' : Fin a_y, Real.exp (net.logits Real.sigmoid x y') ≤
      (a_y : ℝ) * Real.exp B := by
    calc ∑ y' : Fin a_y, Real.exp (net.logits Real.sigmoid x y')
        ≤ ∑ _y' : Fin a_y, Real.exp B :=
          Finset.sum_le_sum fun y' _ ↦ Real.exp_le_exp.mpr (abs_le.mp (hlogits y')).2
      _ = (a_y : ℝ) * Real.exp B := by simp
  have ha_pos : (0 : ℝ) < a_y := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne a_y))
  rw [SoftmaxClassifierNet.paramProb_def, SoftmaxClassifierNet.prob_def,
    Finset.log_softmax Finset.univ_nonempty, Finset.logSumExp_def]
  have hlog_sum : Real.log (∑ y' : Fin a_y, Real.exp (net.logits Real.sigmoid x y')) ≤
      Real.log (a_y : ℝ) + B := by
    calc Real.log (∑ y' : Fin a_y, Real.exp (net.logits Real.sigmoid x y'))
        ≤ Real.log ((a_y : ℝ) * Real.exp B) :=
          Real.log_le_log (Finset.sum_exp_pos Finset.univ_nonempty _) hexp_sum
      _ = Real.log (a_y : ℝ) + Real.log (Real.exp B) :=
          Real.log_mul ha_pos.ne' (Real.exp_pos B).ne'
      _ = Real.log (a_y : ℝ) + B := by rw [Real.log_exp]
  linarith [(abs_le.mp (hlogits y)).1]

end SigmoidUniformBound

/-! ### Counterexample 1: Finite-Sample Probability-1 Cross-Entropy Convergence -/

section LemmaEstimateCounterexample

/-- Explicit binary softmax classifier with `W₁ = 0`, `b₁ = 0`, `W₂ = 0`, `b₂ 0 = 1`, `b₂ 1 = 0`.
-/
def counterexampleNet₀ : SoftmaxClassifierNet 1 2 2 :=
  ⟨0, 0, 0, fun y ↦ if y = 0 then 1 else 0⟩

lemma counterexampleNet₀_def : counterexampleNet₀ =
    ⟨0, 0, 0, fun y ↦ if y = 0 then 1 else 0⟩ := rfl

/-- The parameter vector of `counterexampleNet₀` lies in the unit hypercube `paramBox _ 1`. -/
theorem counterexampleNet₀_toParam_mem_paramBox :
    counterexampleNet₀.toParam ∈ paramBox (SoftmaxClassifierNet.paramDim 1 2 2) 1 := by
  refine mem_paramBox_of_le fun idx ↦ ?_
  fin_cases idx
  all_goals first
    | (rw [show counterexampleNet₀.toParam _ = 0 from rfl]; norm_num)
    | (rw [show counterexampleNet₀.toParam _ = 1 from rfl]; norm_num)

/-- Log-loss of `counterexampleNet₀` at label `0` equals `log (1 + exp 1) - 1` for every input
and activation. -/
lemma neg_log_counterexampleNet₀_prob_zero (act : ℝ → ℝ) (x : Fin 1 → ℝ) :
    -Real.log (counterexampleNet₀.prob act x 0) = Real.log (1 + Real.exp 1) - 1 := by
  rw [SoftmaxClassifierNet.prob_def, Finset.log_softmax Finset.univ_nonempty,
    Finset.logSumExp_def, Fin.sum_univ_two]
  simp [counterexampleNet₀, add_comm]

/-- Log-loss of `counterexampleNet₀` at label `1` equals `log (1 + exp 1)` for every input and
activation. -/
lemma neg_log_counterexampleNet₀_prob_one (act : ℝ → ℝ) (x : Fin 1 → ℝ) :
    -Real.log (counterexampleNet₀.prob act x 1) = Real.log (1 + Real.exp 1) := by
  rw [SoftmaxClassifierNet.prob_def, Finset.log_softmax Finset.univ_nonempty,
    Finset.logSumExp_def, Fin.sum_univ_two]
  simp [counterexampleNet₀, add_comm]

/-- Population classifier cross-entropy of `counterexampleNet₀` under `correlated78IIDMeasure`
equals `log (1 + exp 1) - 1 / 2`. -/
theorem classifierCE_counterexampleNet₀_eq (act : ℝ → ℝ) (φ : Fin 2 → Fin 1 → ℝ) :
    classifierCE correlated78IIDMeasure (φ ∘ fun ω ↦ (ω 0).1) (fun ω ↦ (ω 0).2)
      (counterexampleNet₀.prob act) = Real.log (1 + Real.exp 1) - 1 / 2 := by
  rw [classifierCE_def]
  let g : Fin 2 × Fin 2 → ℝ := fun p ↦
    if p.2 = 0 then Real.log (1 + Real.exp 1) - 1 else Real.log (1 + Real.exp 1)
  have hint_eq : (fun ω : ℕ → Fin 2 × Fin 2 ↦
      -Real.log (counterexampleNet₀.prob act ((φ ∘ fun ω ↦ (ω 0).1) ω) (ω 0).2)) =
      fun ω ↦ g (ω 0) := by
    ext ω
    dsimp only [Function.comp_apply, g]
    by_cases h0 : (ω 0).2 = 0
    · simp [h0, neg_log_counterexampleNet₀_prob_zero]
    · have h1 : (ω 0).2 = 1 := by omega
      simp [h1, neg_log_counterexampleNet₀_prob_one]
  rw [hint_eq, ← integral_map
    (measurable_pi_apply (X := fun _ : ℕ ↦ Fin 2 × Fin 2) 0).aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, correlated78IIDMeasure_eval0_map,
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [smul_eq_mul, correlated78Measure_real_singleton, g]
  norm_num
  ring

/-- For every sample size `n : ℕ` (including `n = 0` and all `n ≥ 1`), at `ε = 1 / 2` and
`θ = counterexampleNet₀.toParam`, the event
`|CÊ_n(G_θ(Y|X)) - CE(G_θ(Y|X))| ≤ ε / 2` has probability strictly less than `1` (and does not
hold almost surely) under `correlated78IIDMeasure`. -/
theorem measure_abs_empiricalClassifierCE_sub_classifierCE_counterexampleNet₀_lt_one
    (φ : Fin 2 → Fin 1 → ℝ) (n : ℕ) :
    let θ := counterexampleNet₀.toParam
    let G := SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid θ
    let X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).1
    let Y : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).2
    correlated78IIDMeasure {ω | |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω) G n -
        classifierCE correlated78IIDMeasure (φ ∘ X 0) (Y 0) G| ≤ (1 / 2 : ℝ) / 2} < 1 ∧
      ¬ ∀ᵐ ω ∂correlated78IIDMeasure,
        |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω) G n -
          classifierCE correlated78IIDMeasure (φ ∘ X 0) (Y 0) G| ≤ (1 / 2 : ℝ) / 2 := by
  intro θ G X Y
  have hG_eq : G = counterexampleNet₀.prob Real.sigmoid := funext fun x ↦ funext fun y ↦ by
    rw [show G x y = SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid θ x y from rfl,
      SoftmaxClassifierNet.paramProb_def, SoftmaxClassifierNet.ofParam_toParam]
  have hce : classifierCE correlated78IIDMeasure (φ ∘ X 0) (Y 0) G =
      Real.log (1 + Real.exp 1) - 1 / 2 := by
    rw [hG_eq]
    exact classifierCE_counterexampleNet₀_eq Real.sigmoid φ
  rcases n with _ | m
  · have hlog1 : (1 : ℝ) < Real.log (1 + Real.exp 1) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (1 + Real.exp 1) := Real.log_lt_log (Real.exp_pos 1) (by linarith)
    have hempty : {ω : ℕ → Fin 2 × Fin 2 |
        |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω) G 0 -
          classifierCE correlated78IIDMeasure (φ ∘ X 0) (Y 0) G| ≤ (1 / 2 : ℝ) / 2} = ∅ := by
      ext ω
      simp only [empiricalClassifierCE_zero, hce, zero_sub, abs_neg, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_le]
      rw [abs_of_pos (by linarith)]
      linarith
    refine ⟨by rw [hempty, measure_empty]; norm_num, fun hae ↦ ?_⟩
    obtain ⟨ω, hω⟩ := hae.exists
    have hmem : ω ∈ {ω : ℕ → Fin 2 × Fin 2 |
        |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω) G 0 -
          classifierCE correlated78IIDMeasure (φ ∘ X 0) (Y 0) G| ≤ (1 / 2 : ℝ) / 2} := hω
    rw [hempty] at hmem
    exact hmem
  · let S : Set (Fin 2 × Fin 2) := {p : Fin 2 × Fin 2 | p.2 = 0}
    let C : Set (ℕ → Fin 2 × Fin 2) := {ω | ∀ i < m + 1, ω i ∈ S}
    have hS_meas : correlated78Measure S = (1 : ℝ≥0∞) / 2 := by
      change correlated78Measure (Prod.snd ⁻¹' ({0} : Set (Fin 2))) = (1 : ℝ≥0∞) / 2
      rw [← Measure.snd_apply (measurableSet_singleton 0), correlated78Measure_snd_singleton]
    have hC_meas : MeasurableSet C := by
      have hC_eq : C = (Finset.range (m + 1) : Set ℕ).pi (fun _ ↦ S) := by
        ext ω
        simp [C]
      rw [hC_eq]
      exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
    have hC_val : correlated78IIDMeasure C = ((1 : ℝ≥0∞) / 2) ^ (m + 1) := by
      rw [correlated78IIDMeasure_cylinder S (m + 1), hS_meas]
    have hC_pos : 0 < correlated78IIDMeasure C := by
      rw [hC_val]
      exact ENNReal.pow_pos (by norm_num) (m + 1)
    have hC_sub : {ω : ℕ → Fin 2 × Fin 2 |
        |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω) G (m + 1) -
          classifierCE correlated78IIDMeasure (φ ∘ X 0) (Y 0) G| ≤ (1 / 2 : ℝ) / 2} ⊆ Cᶜ := by
      intro ω hω hωC
      have hY0 : ∀ i < m + 1, Y i ω = 0 := fun i hi ↦ hωC i hi
      have hemp : empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω) G (m + 1) =
          Real.log (1 + Real.exp 1) - 1 := by
        rw [empiricalClassifierCE_def, hG_eq]
        have hsum : ∑ i ∈ Finset.range (m + 1),
            -Real.log (counterexampleNet₀.prob Real.sigmoid (φ (X i ω)) (Y i ω)) =
            ∑ _i ∈ Finset.range (m + 1), (Real.log (1 + Real.exp 1) - 1) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [hY0 i (Finset.mem_range.mp hi), neg_log_counterexampleNet₀_prob_zero]
        rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]
      rw [Set.mem_ofPred_eq, hemp, hce] at hω
      have hdiff : |(Real.log (1 + Real.exp 1) - 1) - (Real.log (1 + Real.exp 1) - 1 / 2)| =
          (1 / 2 : ℝ) := by
        rw [show (Real.log (1 + Real.exp 1) - 1) - (Real.log (1 + Real.exp 1) - 1 / 2) =
            -(1 / 2 : ℝ) by ring, abs_neg, abs_of_pos (by norm_num)]
      linarith
    have hlt : correlated78IIDMeasure {ω : ℕ → Fin 2 × Fin 2 |
        |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω) G (m + 1) -
          classifierCE correlated78IIDMeasure (φ ∘ X 0) (Y 0) G| ≤ (1 / 2 : ℝ) / 2} < 1 := by
      calc correlated78IIDMeasure {ω : ℕ → Fin 2 × Fin 2 |
            |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω) G (m + 1) -
              classifierCE correlated78IIDMeasure (φ ∘ X 0) (Y 0) G| ≤ (1 / 2 : ℝ) / 2}
          ≤ correlated78IIDMeasure Cᶜ := measure_mono hC_sub
        _ = 1 - correlated78IIDMeasure C := by
            rw [measure_compl hC_meas (measure_ne_top _ _), measure_univ]
        _ < 1 := ENNReal.sub_lt_self (by norm_num) (by norm_num) hC_pos.ne'
    refine ⟨hlt, fun hae ↦ ?_⟩
    have hsub_null : C ⊆ {ω : ℕ → Fin 2 × Fin 2 |
        ¬ |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω) G (m + 1) -
            classifierCE correlated78IIDMeasure (φ ∘ X 0) (Y 0) G| ≤ (1 / 2 : ℝ) / 2} :=
      fun ω hωC hωE ↦ hC_sub hωE hωC
    exact hC_pos.ne' (measure_mono_null hsub_null (ae_iff.mp hae))

/-- Explicit counterexample under all standing assumptions of `arXiv:2012.11197v1` (compact
`paramBox _ 1`, `a_y = 2`, smooth `Real.sigmoid`, uniform bounded log-loss across
`paramBox _ 1 × Set.univ`, and correlated full-support i.i.d. `Measure.infinitePi` process with
positive conditional entropy) refuting finite-sample probability-1 and almost-sure convergence
across sample sizes `n ≥ N`. -/
theorem lemma_estimate_counterexample :
    let Q := correlated78Measure
    let μ := correlated78IIDMeasure
    let X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).1
    let Y : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).2
    let φ : Fin 2 → Fin 1 → ℝ := fun u _ ↦ (u : ℝ)
    let Θ : Set (Fin (SoftmaxClassifierNet.paramDim 1 2 2) → ℝ) :=
      paramBox (SoftmaxClassifierNet.paramDim 1 2 2) 1
    IsProbabilityMeasure μ ∧
      (∀ p : Fin 2 × Fin 2, 0 < Q {p}) ∧
      (Pairwise fun i j ↦
        IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ) ∧
      (∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ) ∧
      0 < InformationTheory.condEntropyRVReal (Y 0) (X 0) μ ∧
      ¬ IndepFun (X 0) (Y 0) μ ∧
      IsCompact Θ ∧ Θ.Nonempty ∧ Θ.Nontrivial ∧
      ContDiff ℝ ⊤ Real.sigmoid ∧
      (∃ η : ℝ, IsUniformLogLossBounded Θ Set.univ
        (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid) η) ∧
      (∀ N : ℕ, ¬ ∀ ε > 0, ∀ θ ∈ Θ, ∃ n ≥ N,
        μ {ω | |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω)
            (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid θ) n -
          classifierCE μ (φ ∘ X 0) (Y 0)
            (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid θ)| ≤ ε / 2} = 1) ∧
      (¬ ∀ ε > 0, ∃ N : ℕ, ∀ θ ∈ Θ, ∃ n ≥ N,
        μ {ω | |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω)
            (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid θ) n -
          classifierCE μ (φ ∘ X 0) (Y 0)
            (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid θ)| ≤ ε / 2} = 1) ∧
      (∀ N : ℕ, ¬ ∀ ε > 0, ∀ θ ∈ Θ, ∃ n ≥ N, ∀ᵐ ω ∂μ,
        |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω)
            (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid θ) n -
          classifierCE μ (φ ∘ X 0) (Y 0)
            (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid θ)| ≤ ε / 2) ∧
      (¬ ∀ ε > 0, ∃ N : ℕ, ∀ θ ∈ Θ, ∃ n ≥ N, ∀ᵐ ω ∂μ,
        |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω)
            (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid θ) n -
          classifierCE μ (φ ∘ X 0) (Y 0)
            (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid θ)| ≤ ε / 2) := by
  intro Q μ X Y φ Θ
  have hΘ_nt : Θ.Nontrivial := ⟨0, mem_paramBox_of_le (R := 1) fun _ ↦ by norm_num,
    fun _ ↦ 1, mem_paramBox_of_le (R := 1) fun _ ↦ by norm_num,
    fun h ↦ by
      have := congrFun h ⟨0, by simp [SoftmaxClassifierNet.paramDim_def]⟩
      norm_num at this⟩
  have hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ :=
    fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ Q)).indepFun hij
  have hident : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ :=
    fun k ↦ Measure.identDistrib_eval_infinitePi Q k 0
  have hlt : ∀ n : ℕ, μ {ω | |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω)
      (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid counterexampleNet₀.toParam) n -
    classifierCE μ (φ ∘ X 0) (Y 0)
      (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid counterexampleNet₀.toParam)| ≤
      (1 / 2 : ℝ) / 2} < 1 :=
    fun n ↦ (measure_abs_empiricalClassifierCE_sub_classifierCE_counterexampleNet₀_lt_one φ n).1
  have hnae : ∀ n : ℕ, ¬ ∀ᵐ ω ∂μ, |empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω)
      (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid counterexampleNet₀.toParam) n -
    classifierCE μ (φ ∘ X 0) (Y 0)
      (SoftmaxClassifierNet.paramProb 1 2 2 Real.sigmoid counterexampleNet₀.toParam)| ≤
      (1 / 2 : ℝ) / 2 :=
    fun n ↦ (measure_abs_empiricalClassifierCE_sub_classifierCE_counterexampleNet₀_lt_one φ n).2
  refine ⟨instIsProbabilityMeasureCorrelated78IIDMeasure, correlated78Measure_pos,
    hindep, hident, condEntropyRVReal_correlated78IIDMeasure_pos,
    correlated78IIDMeasure_not_indepFun, isCompact_paramBox _ 1,
    nonempty_paramBox _ zero_le_one, hΘ_nt, NeuralNetwork.contDiff_sigmoid',
    exists_uniformLogLossBound_paramBox_univ_sigmoid 1 2 2 zero_le_one,
    fun N h ↦ ?_, fun h ↦ ?_, fun N h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, _, hn⟩ := h (1 / 2) (by norm_num)
      counterexampleNet₀.toParam counterexampleNet₀_toParam_mem_paramBox
    exact (hlt n).ne hn
  · obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
    obtain ⟨n, _, hn⟩ := hN counterexampleNet₀.toParam counterexampleNet₀_toParam_mem_paramBox
    exact (hlt n).ne hn
  · obtain ⟨n, _, hn⟩ := h (1 / 2) (by norm_num)
      counterexampleNet₀.toParam counterexampleNet₀_toParam_mem_paramBox
    exact hnae n hn
  · obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
    obtain ⟨n, _, hn⟩ := hN counterexampleNet₀.toParam counterexampleNet₀_toParam_mem_paramBox
    exact hnae n hn

end LemmaEstimateCounterexample

/-! ### Counterexample 2: Literal Finite-Sample and Deterministic-`N` Consistency -/

section CondEntropyCounterexamples

/-- Under `correlated78IIDMeasure`, for every input dimension `d`, hidden width `N_hid`,
activation `act`, encoding `φ`, classifier `net`, and sample size `n`, the empirical
cross-entropy cannot stay almost surely within `1 / 8` of `H(Y₀ | X₀)`. -/
theorem not_ae_abs_condEntropyRVReal_sub_empiricalClassifierCE_le (d N_hid : ℕ)
    (act : ℝ → ℝ) (φ : Fin 2 → Fin d → ℝ) (net : SoftmaxClassifierNet d N_hid 2) (n : ℕ) :
    ¬ ∀ᵐ ω ∂correlated78IIDMeasure,
      |InformationTheory.condEntropyRVReal (fun ω ↦ (ω 0).2) (fun ω ↦ (ω 0).1)
          correlated78IIDMeasure -
        empiricalClassifierCE (fun i ↦ φ (ω i).1) (fun i ↦ (ω i).2) (net.prob act) n| ≤
        1 / 8 := by
  intro hae
  set H := InformationTheory.condEntropyRVReal (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω 0).2)
    (fun ω ↦ (ω 0).1) correlated78IIDMeasure
  rcases n with _ | m
  · obtain ⟨ω, hω⟩ := hae.exists
    rw [empiricalClassifierCE_zero, sub_zero] at hω
    have hH_gt := one_quarter_lt_condEntropyRVReal_correlated78IIDMeasure
    have hH_le : H ≤ 1 / 8 := (abs_le.mp hω).2
    linarith
  · have hex_cyl : ∀ p₀ : Fin 2 × Fin 2, ∃ ω : ℕ → Fin 2 × Fin 2,
        (∀ i < m + 1, ω i = p₀) ∧
        |H - empiricalClassifierCE (fun i ↦ φ (ω i).1) (fun i ↦ (ω i).2)
          (net.prob act) (m + 1)| ≤ 1 / 8 := by
      intro p₀
      let C : Set (ℕ → Fin 2 × Fin 2) := {ω | ∀ i < m + 1, ω i ∈ ({p₀} : Set (Fin 2 × Fin 2))}
      have hC_pos : 0 < correlated78IIDMeasure C := by
        rw [correlated78IIDMeasure_cylinder {p₀} (m + 1)]
        exact ENNReal.pow_pos (correlated78Measure_pos p₀) (m + 1)
      by_contra! hnot
      have hsub : C ⊆ {ω : ℕ → Fin 2 × Fin 2 |
          ¬ |H - empiricalClassifierCE (fun i ↦ φ (ω i).1) (fun i ↦ (ω i).2)
            (net.prob act) (m + 1)| ≤ 1 / 8} :=
        fun ω hωC hle ↦ (hnot ω hωC).not_ge hle
      exact hC_pos.ne' (measure_mono_null hsub (ae_iff.mp hae))
    have hemp_const : ∀ (ω : ℕ → Fin 2 × Fin 2) (p₀ : Fin 2 × Fin 2),
        (∀ i < m + 1, ω i = p₀) →
        empiricalClassifierCE (fun i ↦ φ (ω i).1) (fun i ↦ (ω i).2) (net.prob act) (m + 1) =
          -Real.log (net.prob act (φ p₀.1) p₀.2) := by
      intro ω p₀ hω
      rw [empiricalClassifierCE_def]
      have hsum : ∑ i ∈ Finset.range (m + 1),
          -Real.log (net.prob act (φ (ω i).1) (ω i).2) =
          ∑ _i ∈ Finset.range (m + 1), -Real.log (net.prob act (φ p₀.1) p₀.2) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hω i (Finset.mem_range.mp hi)]
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (by positivity), one_mul]
    obtain ⟨ω₀, hω₀, hae₀⟩ := hex_cyl (0, 0)
    obtain ⟨ω₁, hω₁, hae₁⟩ := hex_cyl (0, 1)
    rw [hemp_const ω₀ (0, 0) hω₀] at hae₀
    rw [hemp_const ω₁ (0, 1) hω₁] at hae₁
    have hH_lt := condEntropyRVReal_correlated78IIDMeasure_lt_log_two_sub_quarter
    have h0_neg_log : -Real.log (net.prob act (φ 0) 0) < Real.log 2 := by
      linarith [(abs_le.mp hae₀).1]
    have h1_neg_log : -Real.log (net.prob act (φ 0) 1) < Real.log 2 := by
      linarith [(abs_le.mp hae₁).1]
    have h0_gt : (1 / 2 : ℝ) < net.prob act (φ 0) 0 := by
      have hexp := Real.exp_lt_exp.mpr (show -Real.log 2 < Real.log (net.prob act (φ 0) 0) by
        linarith)
      rw [Real.exp_neg, Real.exp_log two_pos, Real.exp_log (net.prob_pos act (φ 0) 0)] at hexp
      linarith
    have h1_gt : (1 / 2 : ℝ) < net.prob act (φ 0) 1 := by
      have hexp := Real.exp_lt_exp.mpr (show -Real.log 2 < Real.log (net.prob act (φ 0) 1) by
        linarith)
      rw [Real.exp_neg, Real.exp_log two_pos, Real.exp_log (net.prob_pos act (φ 0) 1)] at hexp
      linarith
    have hsum : net.prob act (φ 0) 0 + net.prob act (φ 0) 1 = 1 := by
      rw [← Fin.sum_univ_two]
      exact net.sum_prob_eq_one act (φ 0)
    linarith

/-- Disproof of literal finite-sample almost-sure consistency under all standing assumptions
on `correlated78IIDMeasure`: for every `(d, act, φ, N)`, no `n ≥ N` and neural network satisfy
`|H(Y₀ | X₀) - CÊ_n(G(Y | φ ∘ X))| ≤ 1 / 8` almost surely. -/
theorem lemma_univariate_cond_entropy_counterexample :
    let Q := correlated78Measure
    let μ := correlated78IIDMeasure
    let X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).1
    let Y : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).2
    let φ₀ : Fin 2 → Fin 1 → ℝ := fun u _ ↦ (u : ℝ)
    IsProbabilityMeasure μ ∧
      (∀ p : Fin 2 × Fin 2, 0 < Q {p}) ∧
      (Pairwise fun i j ↦
        IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ) ∧
      (∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ) ∧
      0 < InformationTheory.condEntropyRVReal (Y 0) (X 0) μ ∧
      ¬ IndepFun (X 0) (Y 0) μ ∧
      (∀ N_hid : ℕ, IsCompact (paramBox (SoftmaxClassifierNet.paramDim 1 N_hid 2) 1)) ∧
      ContDiff ℝ ⊤ Real.sigmoid ∧
      (∀ N_hid : ℕ, ∃ η : ℝ,
        IsUniformLogLossBounded (paramBox (SoftmaxClassifierNet.paramDim 1 N_hid 2) 1) Set.univ
          (SoftmaxClassifierNet.paramProb 1 N_hid 2 Real.sigmoid) η) ∧
      (∀ (d : ℕ) (act : ℝ → ℝ) (φ : Fin 2 → Fin d → ℝ) (N : ℕ),
        ¬ ∃ n ≥ N, ∃ (N_hid : ℕ) (net : SoftmaxClassifierNet d N_hid 2),
          ∀ᵐ ω ∂μ, |InformationTheory.condEntropyRVReal (Y 0) (X 0) μ -
            empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω) (net.prob act) n| ≤
            1 / 8) ∧
      (∀ N : ℕ, ¬ ∀ ε > 0, ∃ n ≥ N, ∃ (N_hid : ℕ)
          (θ : Fin (SoftmaxClassifierNet.paramDim 1 N_hid 2) → ℝ),
          θ ∈ paramBox (SoftmaxClassifierNet.paramDim 1 N_hid 2) 1 ∧
          ∀ᵐ ω ∂μ, |InformationTheory.condEntropyRVReal (Y 0) (X 0) μ -
            empiricalClassifierCE (fun i ↦ φ₀ (X i ω)) (fun i ↦ Y i ω)
              (SoftmaxClassifierNet.paramProb 1 N_hid 2 Real.sigmoid θ) n| ≤ ε) := by
  intro Q μ X Y φ₀
  have hindep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ :=
    fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ Q)).indepFun hij
  have hident : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ :=
    fun k ↦ Measure.identDistrib_eval_infinitePi Q k 0
  refine ⟨instIsProbabilityMeasureCorrelated78IIDMeasure, correlated78Measure_pos,
    hindep, hident, condEntropyRVReal_correlated78IIDMeasure_pos,
    correlated78IIDMeasure_not_indepFun, fun _ ↦ isCompact_paramBox _ 1,
    NeuralNetwork.contDiff_sigmoid',
    fun N_hid ↦ exists_uniformLogLossBound_paramBox_univ_sigmoid 1 N_hid 2 zero_le_one,
    fun d act φ N ⟨n, _, N_hid, net, hae⟩ ↦
      not_ae_abs_condEntropyRVReal_sub_empiricalClassifierCE_le d N_hid act φ net n hae,
    fun N h ↦ ?_⟩
  obtain ⟨n, _, N_hid, θ, _, hae⟩ := h (1 / 8) (by norm_num)
  exact not_ae_abs_condEntropyRVReal_sub_empiricalClassifierCE_le 1 N_hid Real.sigmoid φ₀
    (SoftmaxClassifierNet.ofParam 1 N_hid 2 θ) n hae

/-- Disproof of deterministic-`N` strong consistency (putting `N` and the network choice outside
the `a.e.` quantifier) under all standing assumptions on `correlated78IIDMeasure`, both for
classifier cross-entropy and for single-component `cnjeeEstimator`. -/
theorem deterministic_N_cond_entropy_counterexample :
    let Q := correlated78Measure
    let μ := correlated78IIDMeasure
    let X : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).1
    let Y : ℕ → (ℕ → Fin 2 × Fin 2) → Fin 2 := fun i ω ↦ (ω i).2
    let φ₀ : Fin 2 → Fin 1 → ℝ := fun u _ ↦ (u : ℝ)
    IsProbabilityMeasure μ ∧
      (∀ p : Fin 2 × Fin 2, 0 < Q {p}) ∧
      0 < InformationTheory.condEntropyRVReal (Y 0) (X 0) μ ∧
      ¬ IndepFun (X 0) (Y 0) μ ∧
      (∀ (d : ℕ) (act : ℝ → ℝ) (φ : Fin 2 → Fin d → ℝ),
        ¬ ∃ (N N_hid : ℕ) (net : SoftmaxClassifierNet d N_hid 2), ∀ n ≥ N,
          ∀ᵐ ω ∂μ, |InformationTheory.condEntropyRVReal (Y 0) (X 0) μ -
            empiricalClassifierCE (fun i ↦ φ (X i ω)) (fun i ↦ Y i ω) (net.prob act) n| ≤
            1 / 8) ∧
      (¬ ∀ ε > 0, ∀ δ > 0, ∀ C > 0, ∃ (N N_hid : ℕ)
          (θ : Fin (SoftmaxClassifierNet.paramDim 1 N_hid 2) → ℝ),
          θ ∈ paramBox (SoftmaxClassifierNet.paramDim 1 N_hid 2) 1 ∧
          ∀ n ≥ N, ∀ᵐ ω ∂μ, |InformationTheory.condEntropyRVReal (Y 0) (X 0) μ -
            empiricalClassifierCE (fun i ↦ φ₀ (X i ω)) (fun i ↦ Y i ω)
              (SoftmaxClassifierNet.paramProb 1 N_hid 2 Real.sigmoid θ) n| ≤ C * ε + δ) ∧
      (¬ ∀ ε > 0, ∀ δ > 0, ∀ C > 0, ∃ (N N_hid : ℕ)
          (θ : Fin (SoftmaxClassifierNet.paramDim 1 N_hid 2) → ℝ),
          θ ∈ paramBox (SoftmaxClassifierNet.paramDim 1 N_hid 2) 1 ∧
          ∀ n ≥ N, ∀ᵐ ω ∂μ, |InformationTheory.condEntropyRVReal (Y 0) (X 0) μ -
            cnjeeEstimator (d_x := 1) (d_y := 1) (a := fun _ ↦ 2)
              (fun _ x ↦ SoftmaxClassifierNet.paramProb 1 N_hid 2 Real.sigmoid θ
                (fun j : Fin 1 ↦ x ⟨j.1, by omega⟩))
              (fun i _ ↦ Y i ω) (fun i ↦ φ₀ (X i ω)) n| ≤ C * ε + δ) := by
  intro Q μ X Y φ₀
  refine ⟨instIsProbabilityMeasureCorrelated78IIDMeasure, correlated78Measure_pos,
    condEntropyRVReal_correlated78IIDMeasure_pos, correlated78IIDMeasure_not_indepFun,
    fun d act φ ⟨N, N_hid, net, hN⟩ ↦
      not_ae_abs_condEntropyRVReal_sub_empiricalClassifierCE_le d N_hid act φ net N
        (hN N le_rfl),
    fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨N, N_hid, θ, _, hN⟩ := h (1 / 16) (by norm_num) (1 / 16) (by norm_num) 1 (by norm_num)
    have h18 : ∀ᵐ ω ∂μ, |InformationTheory.condEntropyRVReal (Y 0) (X 0) μ -
        empiricalClassifierCE (fun i ↦ φ₀ (X i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb 1 N_hid 2 Real.sigmoid θ) N| ≤ 1 / 8 := by
      filter_upwards [hN N le_rfl] with ω hω
      linarith
    exact not_ae_abs_condEntropyRVReal_sub_empiricalClassifierCE_le 1 N_hid Real.sigmoid φ₀
      (SoftmaxClassifierNet.ofParam 1 N_hid 2 θ) N h18
  · obtain ⟨N, N_hid, θ, _, hN⟩ := h (1 / 16) (by norm_num) (1 / 16) (by norm_num) 1 (by norm_num)
    have hcnjee : ∀ ω, cnjeeEstimator (d_x := 1) (d_y := 1) (a := fun _ ↦ 2)
        (fun _ x ↦ SoftmaxClassifierNet.paramProb 1 N_hid 2 Real.sigmoid θ
          (fun j : Fin 1 ↦ x ⟨j.1, by omega⟩))
        (fun i _ ↦ Y i ω) (fun i ↦ φ₀ (X i ω)) N =
        empiricalClassifierCE (fun i ↦ φ₀ (X i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb 1 N_hid 2 Real.sigmoid θ) N := fun ω ↦ by
      rw [cnjeeEstimator_def, Fin.sum_univ_one]
      have harg : ∀ i, (fun j : Fin 1 ↦
          condPrefixFinReal (0 : Fin 1) (φ₀ (X i ω)) (fun _ ↦ Y i ω) ⟨j.1, by omega⟩) =
          φ₀ (X i ω) := fun i ↦ by
        ext j
        fin_cases j
        rfl
      simp only [empiricalClassifierCE_def]
      simp_rw [harg]
    have h18 : ∀ᵐ ω ∂μ, |InformationTheory.condEntropyRVReal (Y 0) (X 0) μ -
        empiricalClassifierCE (fun i ↦ φ₀ (X i ω)) (fun i ↦ Y i ω)
          (SoftmaxClassifierNet.paramProb 1 N_hid 2 Real.sigmoid θ) N| ≤ 1 / 8 := by
      filter_upwards [hN N le_rfl] with ω hω
      rw [← hcnjee ω]
      linarith
    exact not_ae_abs_condEntropyRVReal_sub_empiricalClassifierCE_le 1 N_hid Real.sigmoid φ₀
      (SoftmaxClassifierNet.ofParam 1 N_hid 2 θ) N h18

end CondEntropyCounterexamples

/-! ### Counterexample 3: Unboundedness of Log-Loss over Unrestricted Parameters `ℝ^k` -/

section GlobalLogLossCounterexample

/-- For every input dimension `d`, hidden width `N`, target alphabet size `a_y ≥ 2`, activation
`act`, input vector `x`, and bound `η`, there exist parameters `θ ∈ ℝ^{paramDim d N a_y}` and
label `y : Fin a_y` such that `η < -log (G_θ(y | x))`. -/
theorem global_unbounded_log_loss (d N a_y : ℕ) (ha : 2 ≤ a_y) (act : ℝ → ℝ)
    (x : Fin d → ℝ) (η : ℝ) :
    ∃ (θ : Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ) (y : Fin a_y),
      η < -Real.log (SoftmaxClassifierNet.paramProb d N a_y act θ x y) := by
  have hne : NeZero a_y := ⟨by omega⟩
  let y₀ : Fin a_y := ⟨0, by omega⟩
  let y₁ : Fin a_y := ⟨1, by omega⟩
  have hy01 : y₀ ≠ y₁ := fun h ↦ by
    have := congrArg Fin.val h
    simp [y₀, y₁] at this
  let net : SoftmaxClassifierNet d N a_y :=
    ⟨0, 0, 0, fun y ↦ if y = y₀ then 0 else max η 0 + 1⟩
  refine ⟨net.toParam, y₀, ?_⟩
  rw [SoftmaxClassifierNet.paramProb_def, SoftmaxClassifierNet.ofParam_toParam,
    SoftmaxClassifierNet.prob_def, Finset.log_softmax Finset.univ_nonempty, Finset.logSumExp_def]
  have hl0 : net.logits act x y₀ = 0 := by simp [net]
  have hl1 : net.logits act x y₁ = max η 0 + 1 := by simp [net, hy01.symm]
  have hpair_le : 1 + Real.exp (max η 0 + 1) ≤
      ∑ y' : Fin a_y, Real.exp (net.logits act x y') := by
    calc 1 + Real.exp (max η 0 + 1)
        = Real.exp (net.logits act x y₀) + Real.exp (net.logits act x y₁) := by
          rw [hl0, hl1, Real.exp_zero]
      _ = ∑ y' ∈ ({y₀, y₁} : Finset (Fin a_y)), Real.exp (net.logits act x y') :=
          (Finset.sum_pair (f := fun y' ↦ Real.exp (net.logits act x y')) hy01).symm
      _ ≤ ∑ y' : Fin a_y, Real.exp (net.logits act x y') :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  have hlog_gt : η < Real.log (∑ y' : Fin a_y, Real.exp (net.logits act x y')) := by
    calc η ≤ max η 0 := le_max_left η 0
      _ < max η 0 + 1 := lt_add_one _
      _ = Real.log (Real.exp (max η 0 + 1)) := (Real.log_exp _).symm
      _ < Real.log (1 + Real.exp (max η 0 + 1)) := Real.log_lt_log (Real.exp_pos _) (by linarith)
      _ ≤ Real.log (∑ y' : Fin a_y, Real.exp (net.logits act x y')) :=
          Real.log_le_log (by positivity) hpair_le
  linarith

/-- Negation of `IsUniformLogLossBounded Set.univ {x}` for every `d`, `N`, `a_y ≥ 2`, activation
`act`, input `x`, and candidate bound `η`. -/
theorem not_isUniformLogLossBounded_univ (d N a_y : ℕ) (ha : 2 ≤ a_y) (act : ℝ → ℝ)
    (x : Fin d → ℝ) (η : ℝ) :
    ¬ IsUniformLogLossBounded
        (Set.univ : Set (Fin (SoftmaxClassifierNet.paramDim d N a_y) → ℝ))
        {x} (SoftmaxClassifierNet.paramProb d N a_y act) η := by
  intro hbd
  obtain ⟨θ, y, hlt⟩ := global_unbounded_log_loss d N a_y ha act x η
  have hle := hbd θ (Set.mem_univ _) x (Set.mem_singleton _) y
  linarith

end GlobalLogLossCounterexample

end Papers.arxiv_2012_11197

end
