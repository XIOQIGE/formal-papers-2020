module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Griffiths, Christoph Koch, Matheus
   Secco, "Deviation probabilities for arithmetic progressions and irregular discrete
   structures", arXiv:2012.09280, https://arxiv.org/abs/2012.09280, DOI:
   https://doi.org/10.1214/23-ejp1012. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2012_09280.BinomialTail
public import Papers.arxiv_2012_09280.UniformMain

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2012_09280.ArithmeticHypergraphs
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Binomial Random Subset Central Limit Theorem (`thm:pworldclt`)

Formalization of Theorem 1.5 (`\label{thm:pworldclt}`) of Griffiths–Koch–Secco
(`arXiv:2012.09280`), via conditioning on `|B_p| = m` and characteristic-function convergence:

1. **Expectation conditioning decomposition**:
   `integral_setBernoulli_eq_sum_binomial_mul_uniformSubsetMeasure`, expressing expectations under
   `setBer((Set.univ : Set V), p)` as a binomial mixture of expectations under
   `uniformSubsetMeasure V m`.
2. **Binomial random subset CLT (`thm:pworldclt`)**: `bernoulliDev_clt`, deduced from
   `uniformDev_clt_nat`, `uniformMean_sub_pow_edgeWeightSum_le`, and
   `tendstoInDistribution_binomial_std` using `tendstoInDistribution_iff_tendsto_charFun`.
3. **Joint non-vacuity witness**: `bernoulliDev_clt_nonvacuous_witness`, instantiating
   `bernoulliDev_clt` on the irregular $3$-AP hypergraph `apHypergraph 3` with `p N = 1 / 3`.

## Main declarations

- `Papers.«arxiv-2012.09280».integral_setBernoulli_eq_sum_binomial_mul_uniformSubsetMeasure`
- `Papers.«arxiv-2012.09280».bernoulliDev_clt`
- `Papers.«arxiv-2012.09280».bernoulliDev_clt_nonvacuous_witness`

## Source correspondence

`irreg.tex`:
- Sec. 1 (`\label{thm:pworldclt}`, lines 548–563): `bernoulliDev_clt`.
-/

public section

namespace Papers.arxiv_2012_09280

open Filter MeasureTheory ProbabilityTheory TauCeti Asymptotics
open scoped BoundedContinuousFunction ENNReal Finset NNReal Topology

/-! ### 1. Binomial Mixture Identity for Expectations under `setBer` -/

section Mixture

private lemma measurableSingletonClass_set_bclt {V : Type*} [Finite V] :
    MeasurableSingletonClass (Set V) := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨fun S ↦ ?_⟩
  let T : Finset V := Finset.univ.filter (· ∈ S)
  have hTS : (T : Set V) = S := by ext v; simp [T]
  have heq : ({S} : Set (Set V)) = {A : Set V | (T : Set V) ⊆ A} ∩
      {A : Set V | Disjoint ((Tᶜ : Finset V) : Set V) A} := by
    rw [← hTS]
    ext A
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.subset_def,
      Set.disjoint_left, Finset.mem_coe, Finset.mem_compl]
    exact ⟨fun h ↦ h ▸ ⟨fun _ hx ↦ hx, fun _ hx hT ↦ hx hT⟩,
      fun ⟨h1, h2⟩ ↦ Set.ext fun v ↦ ⟨fun hv ↦ by_contra fun hvT ↦ h2 hvT hv, fun hv ↦ h1 v hv⟩⟩
  exact heq ▸ (ProbabilityTheory.measurableSet_subset_finset T).inter
    (ProbabilityTheory.measurableSet_disjoint_finset Tᶜ)

private lemma measurable_of_finite_set {V : Type*} [Finite V] {α : Type*} [MeasurableSpace α]
    (f : Set V → α) : Measurable f := by
  let _ : MeasurableSingletonClass (Set V) := measurableSingletonClass_set_bclt
  exact fun _ _ ↦ (Set.toFinite _).measurableSet

/-- Expectation binomial mixture identity: for any finite vertex type `V`, `p : unitInterval`,
and observable `f : Set V → E`, the Bochner integral under `setBer((Set.univ : Set V), p)` equals
the `binomial (Fintype.card V) p` mixture of integrals under `uniformSubsetMeasure V m`. -/
theorem integral_setBernoulli_eq_sum_binomial_mul_uniformSubsetMeasure
    {V : Type*} [Fintype V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (p : unitInterval) (f : Set V → E) :
    ∫ S, f S ∂setBer((Set.univ : Set V), p) =
      ∑ m ∈ Finset.range (Fintype.card V + 1),
        (ProbabilityTheory.binomial (Fintype.card V) p).real {m} •
          ∫ S, f S ∂uniformSubsetMeasure V m := by
  classical
  let _ : Fintype (Set V) := Fintype.ofFinite (Set V)
  let _ : MeasurableSingletonClass (Set V) := measurableSingletonClass_set_bclt
  rw [integral_fintype Integrable.of_finite]
  simp_rw [setBernoulli_univ_real_eq_sum_binomial_mul_uniformSubsetMeasure p, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  let _ : IsProbabilityMeasure (uniformSubsetMeasure V m) :=
    isProbabilityMeasure_uniformSubsetMeasure hm_le
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [smul_smul]

end Mixture

/-! ### 2. Characteristic Function Helpers and Moving-Argument Convergence -/

section CharFunHelpers

private lemma norm_exp_ofReal_mul_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    have hne : Complex.exp ((b : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hne]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) ?_
  have hre : (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1).re = Real.cos (a - b) - 1 := by
    rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1).im = Real.sin (a - b) := by
    rw [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, sub_zero]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hpy : Real.cos (a - b) ^ 2 + Real.sin (a - b) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hpy_half : Real.cos ((a - b) / 2) ^ 2 + Real.sin ((a - b) / 2) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hcos : 1 - Real.cos (a - b) = 2 * Real.sin ((a - b) / 2) ^ 2 := by
    have hd := Real.cos_two_mul ((a - b) / 2)
    rw [show 2 * ((a - b) / 2) = a - b by ring] at hd
    linarith [hpy_half]
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have hsin_sq : Real.sin ((a - b) / 2) ^ 2 ≤ ((a - b) / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs ((a - b) / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  have hid : (Real.cos (a - b) - 1) * (Real.cos (a - b) - 1) +
      Real.sin (a - b) * Real.sin (a - b) =
      2 * (1 - Real.cos (a - b)) - (1 - (Real.cos (a - b) ^ 2 + Real.sin (a - b) ^ 2)) := by ring
  have h4 : 4 * ((a - b) / 2) ^ 2 = (a - b) ^ 2 := by ring
  rw [sq_abs, hid, hpy, hcos]
  linarith [hsin_sq, h4]

private noncomputable def tailBump (k : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun (x : ℝ) ↦ min (1 : ℝ) (max 0 (|x| - (k : ℝ))),
      continuous_const.min (continuous_const.max (continuous_abs.sub continuous_const))⟩
    1 fun x y ↦ by
      dsimp only [ContinuousMap.coe_mk]
      have hx0 : 0 ≤ min (1 : ℝ) (max 0 (|x| - (k : ℝ))) := le_min zero_le_one (le_max_left _ _)
      have hx1 : min (1 : ℝ) (max 0 (|x| - (k : ℝ))) ≤ 1 := min_le_left _ _
      have hy0 : 0 ≤ min (1 : ℝ) (max 0 (|y| - (k : ℝ))) := le_min zero_le_one (le_max_left _ _)
      have hy1 : min (1 : ℝ) (max 0 (|y| - (k : ℝ))) ≤ 1 := min_le_left _ _
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩

private lemma tailBump_apply (k : ℕ) (x : ℝ) :
    tailBump k x = min 1 (max 0 (|x| - k)) := rfl

private lemma tendsto_integral_tailBump {ν : Measure ℝ} [IsProbabilityMeasure ν] :
    Tendsto (fun k : ℕ ↦ ∫ x, tailBump k x ∂ν) atTop (𝓝 0) := by
  have hzero : ∫ _x : ℝ, (0 : ℝ) ∂ν = 0 := integral_zero _ _
  rw [← hzero]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ (tailBump k).continuous.aestronglyMeasurable) (integrable_const _)
    (fun k ↦ .of_forall fun x ↦ by
      rw [tailBump_apply, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
      exact min_le_left _ _) (.of_forall fun x ↦ ?_)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Nat.ceil |x|, fun k hk ↦ ?_⟩)
  have hle : |x| ≤ (k : ℝ) := (Nat.le_ceil |x|).trans (Nat.cast_le.mpr hk)
  simp [tailBump_apply, sub_nonpos.mpr hle]

private lemma tendsto_charFun_moving {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {X : ∀ N, Ω N → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hconv : TendstoInDistribution X atTop Z P P')
    {t : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun N ↦ charFun ((P N).map (X N)) (t N)) atTop (𝓝 (charFun (P'.map Z) t₀)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have htb := tendsto_integral_tailBump (ν := P'.map Z)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htb.eventually (gt_mem_nhds (by positivity : 0 < δ / 8)))
  let K : ℝ := (k : ℝ) + 1
  have hbc : Tendsto (fun N ↦ ∫ ω, tailBump k (X N ω) ∂(P N)) atTop
      (𝓝 (∫ ω, tailBump k (Z ω) ∂P')) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hconv.forall_aemeasurable hconv.aemeasurable_limit).mp hconv (tailBump k)
  have hlim_val : ∫ ω, tailBump k (Z ω) ∂P' < δ / 8 := by
    rw [← integral_map hconv.aemeasurable_limit (tailBump k).continuous.aestronglyMeasurable]
    exact hk k le_rfl
  have hev_bump : ∀ᶠ N in atTop, ∫ ω, tailBump k (X N ω) ∂(P N) < δ / 6 :=
    hbc.eventually (gt_mem_nhds (hlim_val.trans (by linarith)))
  have hev_t : ∀ᶠ N in atTop, |t N - t₀| * K < δ / 3 := by
    have hmul : Tendsto (fun N ↦ |t N - t₀| * K) atTop (𝓝 0) := by
      simpa using (ht.sub_const t₀).abs.mul_const K
    exact hmul.eventually (gt_mem_nhds (by positivity))
  have hev_cf : ∀ᶠ N in atTop, ‖charFun ((P N).map (X N)) t₀ - charFun (P'.map Z) t₀‖ < δ / 3 := by
    simpa only [Complex.dist_eq] using
      (hconv.tendsto_charFun t₀).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < δ / 3))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_bump.and (hev_t.and hev_cf))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hbump, htd, hcf⟩ := hN₀ N hN
  have hX_meas : AEMeasurable (X N) (P N) := hconv.forall_aemeasurable N
  have hce : ∀ r : ℝ, Continuous fun x : ℝ ↦ Complex.exp ((r : ℂ) * (x : ℂ) * Complex.I) :=
    fun r ↦ Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)
  have hcf1 : charFun ((P N).map (X N)) (t N) =
      ∫ ω, Complex.exp ((t N : ℂ) * (X N ω : ℂ) * Complex.I) ∂(P N) := by
    rw [charFun_apply_real, integral_map hX_meas (hce (t N)).aestronglyMeasurable]
  have hcf0 : charFun ((P N).map (X N)) t₀ =
      ∫ ω, Complex.exp ((t₀ : ℂ) * (X N ω : ℂ) * Complex.I) ∂(P N) := by
    rw [charFun_apply_real, integral_map hX_meas (hce t₀).aestronglyMeasurable]
  have hint_t : Integrable (fun ω ↦ Complex.exp ((t N : ℂ) * (X N ω : ℂ) * Complex.I)) (P N) :=
    Integrable.of_bound
      ((hce (t N)).measurable.comp_aemeasurable hX_meas).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hint_0 : Integrable (fun ω ↦ Complex.exp ((t₀ : ℂ) * (X N ω : ℂ) * Complex.I)) (P N) :=
    Integrable.of_bound
      ((hce t₀).measurable.comp_aemeasurable hX_meas).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hpt : ∀ x : ℝ,
      ‖Complex.exp ((t N : ℂ) * (x : ℂ) * Complex.I) -
        Complex.exp ((t₀ : ℂ) * (x : ℂ) * Complex.I)‖ ≤
      |t N - t₀| * K + 2 * tailBump k x := fun x ↦ by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have htb_nn : 0 ≤ tailBump k x := by
      rw [tailBump_apply]; exact le_min zero_le_one (le_max_left _ _)
    rcases le_or_gt |x| K with hxK | hKx
    · have h1 := norm_exp_ofReal_mul_I_sub_le (t N * x) (t₀ * x)
      rw [show t N * x - t₀ * x = (t N - t₀) * x by ring, abs_mul] at h1
      exact h1.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hxK (abs_nonneg _))
        (by positivity))
    · have htb1 : tailBump k x = 1 := by
        rw [tailBump_apply, min_eq_left]
        exact le_max_of_le_right (by dsimp only [K] at hKx; linarith)
      have htri : ‖Complex.exp (((t N * x : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((t₀ * x : ℝ) : ℂ) * Complex.I)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by
          rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num)
      rw [htb1, mul_one]
      exact htri.trans (le_add_of_nonneg_of_le (by positivity) le_rfl)
  have hint_tb : Integrable (fun ω ↦ tailBump k (X N ω)) (P N) :=
    Integrable.of_bound
      ((tailBump k).continuous.measurable.comp_aemeasurable hX_meas).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by
        rw [tailBump_apply, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
        exact min_le_left _ _)
  have hint_rhs : Integrable (fun ω ↦ |t N - t₀| * K + 2 * tailBump k (X N ω)) (P N) :=
    (integrable_const _).add (hint_tb.const_mul 2)
  have hdiff_le : ‖charFun ((P N).map (X N)) (t N) - charFun ((P N).map (X N)) t₀‖ ≤
      |t N - t₀| * K + 2 * ∫ ω, tailBump k (X N ω) ∂(P N) := by
    rw [hcf1, hcf0, ← integral_sub hint_t hint_0]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (hint_t.sub hint_0).norm hint_rhs fun ω ↦ hpt (X N ω)).trans_eq ?_
    rw [integral_add (integrable_const _) (hint_tb.const_mul 2),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  rw [Complex.dist_eq]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (charFun ((P N).map (X N)) t₀) _).trans_lt
    (by linarith)

private lemma tendsto_charFun_sub_of_bounded {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {X : ∀ N, Ω N → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hconv : TendstoInDistribution X atTop Z P P')
    {t : ℕ → ℝ} {R : ℝ} (ht : ∀ᶠ N in atTop, |t N| ≤ R) :
    Tendsto (fun N ↦ charFun ((P N).map (X N)) (t N) - charFun (P'.map Z) (t N))
      atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  rw [← Filter.frequently_atTop] at hfreq
  have hfreq' : ∃ᶠ N in atTop, |t N| ≤ R ∧
      δ ≤ dist (charFun ((P N).map (X N)) (t N) - charFun (P'.map Z) (t N)) 0 :=
    (hfreq.and_eventually ht).mono fun N ⟨h2, h1⟩ ↦ ⟨h1, h2⟩
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq'
  have hmem : ∀ n, t (φ n) ∈ Set.Icc (-R) R := fun n ↦ abs_le.mp (hφ n).1
  obtain ⟨t₀, _, ψ, hψ_mono, ht_lim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hconv_sub : TendstoInDistribution (fun n ↦ X (φ (ψ n))) atTop Z
      (fun n ↦ P (φ (ψ n))) P' :=
    ⟨fun n ↦ hconv.forall_aemeasurable (φ (ψ n)), hconv.aemeasurable_limit,
      hconv.tendsto.comp (hφ_mono.comp hψ_mono).tendsto_atTop⟩
  have h1 := tendsto_charFun_moving hconv_sub ht_lim
  have h2 := tendsto_charFun_moving (tendstoInDistribution_const hconv.aemeasurable_limit) ht_lim
  have hzero : Tendsto (fun n ↦
      charFun ((P (φ (ψ n))).map (X (φ (ψ n)))) (t (φ (ψ n))) -
        charFun (P'.map Z) (t (φ (ψ n)))) atTop (𝓝 0) := by
    simpa only [sub_self, Function.comp_apply] using h1.sub h2
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hzero δ hδ
  have hbad := (hφ (ψ n)).2
  linarith [hn n le_rfl]

end CharFunHelpers

/-! ### 3. Binomial Moments and Chebyshev Tail -/

section BinomialChebyshev

private lemma sum_binomial_real_singleton (N : ℕ) (p : unitInterval) :
    ∑ m ∈ Finset.range (N + 1), (ProbabilityTheory.binomial N p).real {m} = 1 := by
  have hint := ProbabilityTheory.integral_binomial (n := N) (p := p) (fun _ ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at hint
  rw [Nat.range_succ_eq_Iic, hint]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ProbabilityTheory.binomial_real_singleton]

private lemma sum_binomial_mul_sq_sub (N : ℕ) (p : unitInterval) :
    ∑ m ∈ Finset.range (N + 1),
        (ProbabilityTheory.binomial N p).real {m} * ((m : ℝ) - (p : ℝ) * N) ^ 2 =
      (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  have h1 : ∫ m : ℕ, (m : ℝ) ∂ProbabilityTheory.binomial N p = (p : ℝ) * N :=
    ProbabilityTheory.integral_of_hasLaw_binomial (ProbabilityTheory.hasLaw_map (by fun_prop))
  have h2 : ∫ m : ℕ, (m : ℝ) ^ 2 ∂ProbabilityTheory.binomial N p =
      (p : ℝ) * (1 - (p : ℝ)) * N + ((p : ℝ) * N) ^ 2 := by
    have h := TauCeti.Probability.integral_sq_id_map_cast_binomial N p
    rwa [integral_map (by fun_prop) (by fun_prop)] at h
  have hexp : ∀ m : ℕ, ((m : ℝ) - (p : ℝ) * N) ^ 2 =
      (m : ℝ) ^ 2 - 2 * ((p : ℝ) * N) * (m : ℝ) + ((p : ℝ) * N) ^ 2 := fun _ ↦ by ring
  have hint_sq : ∫ m : ℕ, ((m : ℝ) - (p : ℝ) * N) ^ 2 ∂ProbabilityTheory.binomial N p =
      (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    simp_rw [hexp]
    rw [integral_add
        (ProbabilityTheory.integrable_binomial fun m : ℕ ↦
          (m : ℝ) ^ 2 - 2 * ((p : ℝ) * N) * (m : ℝ))
        (ProbabilityTheory.integrable_binomial _),
      integral_sub (ProbabilityTheory.integrable_binomial fun m : ℕ ↦ (m : ℝ) ^ 2)
        (ProbabilityTheory.integrable_binomial fun m : ℕ ↦ 2 * ((p : ℝ) * N) * (m : ℝ)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, h1, h2]
    ring
  rw [← hint_sq, ProbabilityTheory.integral_binomial, Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ProbabilityTheory.binomial_real_singleton, smul_eq_mul]

private lemma binomial_chebyshev_tail (N : ℕ) (p : unitInterval) {M : ℝ} (hM : 0 < M) :
    ∑ m ∈ (Finset.range (N + 1)).filter
        (fun m : ℕ ↦
          M * Real.sqrt ((N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) < |(m : ℝ) - (p : ℝ) * N|),
      (ProbabilityTheory.binomial N p).real {m} ≤ 1 / M ^ 2 := by
  set v : ℝ := (N : ℝ) * (p : ℝ) * (1 - (p : ℝ))
  set S : Finset ℕ := (Finset.range (N + 1)).filter
    (fun m : ℕ ↦ M * Real.sqrt v < |(m : ℝ) - (p : ℝ) * N|)
  have hv_nn : 0 ≤ v := mul_nonneg (mul_nonneg (Nat.cast_nonneg N) p.2.1) (sub_nonneg.mpr p.2.2)
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · have hsum0 : ∑ m ∈ Finset.range (N + 1),
        (ProbabilityTheory.binomial N p).real {m} * ((m : ℝ) - (p : ℝ) * N) ^ 2 = 0 := by
      rw [sum_binomial_mul_sq_sub]
      change v = 0
      exact hv0.symm
    have hterm0 : ∀ m ∈ S, (ProbabilityTheory.binomial N p).real {m} = 0 := fun m hm ↦ by
      have hm_rng : m ∈ Finset.range (N + 1) := (Finset.mem_filter.mp hm).1
      have hm_gt : M * Real.sqrt v < |(m : ℝ) - (p : ℝ) * N| := (Finset.mem_filter.mp hm).2
      have hsq_pos : 0 < ((m : ℝ) - (p : ℝ) * N) ^ 2 :=
        sq_pos_of_ne_zero (abs_pos.mp ((by positivity : 0 ≤ M * Real.sqrt v).trans_lt hm_gt))
      have hprod0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
        mul_nonneg measureReal_nonneg (sq_nonneg _))).mp hsum0 m hm_rng
      rcases mul_eq_zero.mp hprod0 with h0 | h0
      · exact h0
      · exact absurd h0 hsq_pos.ne'
    rw [Finset.sum_eq_zero hterm0]
    positivity
  · have hterm_le : ∀ m ∈ S, (M ^ 2 * v) * (ProbabilityTheory.binomial N p).real {m} ≤
        (ProbabilityTheory.binomial N p).real {m} * ((m : ℝ) - (p : ℝ) * N) ^ 2 := by
      intro m hm
      have hm_gt : M * Real.sqrt v < |(m : ℝ) - (p : ℝ) * N| := (Finset.mem_filter.mp hm).2
      have hsq_le : M ^ 2 * v ≤ ((m : ℝ) - (p : ℝ) * N) ^ 2 := by
        calc M ^ 2 * v = (M * Real.sqrt v) ^ 2 := by rw [mul_pow, Real.sq_sqrt hv_nn]
          _ ≤ |(m : ℝ) - (p : ℝ) * N| ^ 2 :=
              pow_le_pow_left₀ (by positivity) hm_gt.le 2
          _ = ((m : ℝ) - (p : ℝ) * N) ^ 2 := sq_abs _
      rw [mul_comm (M ^ 2 * v) _]
      exact mul_le_mul_of_nonneg_left hsq_le measureReal_nonneg
    have hchain : (M ^ 2 * v) * ∑ m ∈ S, (ProbabilityTheory.binomial N p).real {m} ≤ v := by
      calc (M ^ 2 * v) * ∑ m ∈ S, (ProbabilityTheory.binomial N p).real {m}
          = ∑ m ∈ S, (M ^ 2 * v) * (ProbabilityTheory.binomial N p).real {m} := Finset.mul_sum ..
        _ ≤ ∑ m ∈ S, (ProbabilityTheory.binomial N p).real {m} * ((m : ℝ) - (p : ℝ) * N) ^ 2 :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ m ∈ Finset.range (N + 1),
              (ProbabilityTheory.binomial N p).real {m} * ((m : ℝ) - (p : ℝ) * N) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              mul_nonneg measureReal_nonneg (sq_nonneg _)
        _ = v := sum_binomial_mul_sq_sub N p
    rw [le_div_iff₀ (sq_pos_of_pos hM)]
    have hmul : v * ((∑ m ∈ S, (ProbabilityTheory.binomial N p).real {m}) * M ^ 2) ≤ v * 1 := by
      linarith
    exact le_of_mul_le_mul_left hmul hv_pos

end BinomialChebyshev

/-! ### 4. Main Binomial Random Subset CLT (`thm:pworldclt`) -/

section MainCLT

private lemma charFun_gaussianReal_std (t : ℝ) :
    charFun ((gaussianReal 0 1).map id) t = Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [Measure.map_id, ProbabilityTheory.charFun_gaussianReal]
  congr 1
  push_cast
  ring

private noncomputable def bcltSigma1 (k : ℕ) (H : ∀ N, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (N : ℕ) : ℝ :=
  Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) *
    Real.sqrt (H N).degreeVariance * Real.sqrt N

private noncomputable def bcltSigma2 (k : ℕ) (H : ∀ N, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (N : ℕ) : ℝ :=
  Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) * (H N).avgDegree * Real.sqrt N

private noncomputable def bcltSigma (k : ℕ) (H : ∀ N, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (N : ℕ) : ℝ :=
  Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) *
    Real.sqrt ((H N).avgDegree ^ 2 + (H N).degreeVariance) * Real.sqrt N

private lemma avgDegree_nonneg_bclt {k : ℕ} {V : Type*} [Finite V]
    (H : WeightedUniformHypergraph k V) : 0 ≤ H.avgDegree := by
  let _ := Fintype.ofFinite V
  rw [WeightedUniformHypergraph.avgDegree_eq_mul_edgeWeightSum_div]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) H.edgeWeightSum_nonneg) (Nat.cast_nonneg _)

private lemma bcltSigma1_nonneg (k : ℕ) (H : ∀ N, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (N : ℕ) : 0 ≤ bcltSigma1 k H p N := by
  dsimp only [bcltSigma1]
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (p N).2.1 _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

private lemma bcltSigma2_nonneg (k : ℕ) (H : ∀ N, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (N : ℕ) : 0 ≤ bcltSigma2 k H p N := by
  dsimp only [bcltSigma2]
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (p N).2.1 _)) (avgDegree_nonneg_bclt (H N))) (Real.sqrt_nonneg _)

private lemma bcltSigma_nonneg (k : ℕ) (H : ∀ N, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (N : ℕ) : 0 ≤ bcltSigma k H p N := by
  dsimp only [bcltSigma]
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (p N).2.1 _)) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

private lemma bcltSigma1_sq_add_bcltSigma2_sq (k : ℕ)
    (H : ∀ N, WeightedUniformHypergraph k (Fin N)) (p : ℕ → unitInterval) (N : ℕ) :
    bcltSigma1 k H p N ^ 2 + bcltSigma2 k H p N ^ 2 = bcltSigma k H p N ^ 2 := by
  dsimp only [bcltSigma1, bcltSigma2, bcltSigma]
  have hvar : 0 ≤ (H N).degreeVariance := (H N).degreeVariance_nonneg
  have hsum : 0 ≤ (H N).avgDegree ^ 2 + (H N).degreeVariance := by positivity
  calc (Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) *
          Real.sqrt (H N).degreeVariance * Real.sqrt N) ^ 2 +
        (Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) *
          (H N).avgDegree * Real.sqrt N) ^ 2
      = (Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) * Real.sqrt N) ^ 2 *
          ((Real.sqrt (H N).degreeVariance) ^ 2 + (H N).avgDegree ^ 2) := by ring
    _ = (Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) * Real.sqrt N) ^ 2 *
          (Real.sqrt ((H N).avgDegree ^ 2 + (H N).degreeVariance)) ^ 2 := by
        rw [Real.sq_sqrt hvar, Real.sq_sqrt hsum, add_comm]
    _ = (Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) *
          Real.sqrt ((H N).avgDegree ^ 2 + (H N).degreeVariance) * Real.sqrt N) ^ 2 := by ring

private lemma bcltSigma2_le_bcltSigma (k : ℕ) (H : ∀ N, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (N : ℕ) : bcltSigma2 k H p N ≤ bcltSigma k H p N := by
  dsimp only [bcltSigma2, bcltSigma]
  have havg : 0 ≤ (H N).avgDegree := avgDegree_nonneg_bclt (H N)
  have hle : (H N).avgDegree ≤ Real.sqrt ((H N).avgDegree ^ 2 + (H N).degreeVariance) := by
    calc (H N).avgDegree = Real.sqrt ((H N).avgDegree ^ 2) := (Real.sqrt_sq havg).symm
      _ ≤ Real.sqrt ((H N).avgDegree ^ 2 + (H N).degreeVariance) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (H N).degreeVariance_nonneg)
  have h1 : 0 ≤ Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (p N).2.1 _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle h1) (Real.sqrt_nonneg _)

private lemma bcltSigma1_le_bcltSigma (k : ℕ) (H : ∀ N, WeightedUniformHypergraph k (Fin N))
    (p : ℕ → unitInterval) (N : ℕ) : bcltSigma1 k H p N ≤ bcltSigma k H p N := by
  dsimp only [bcltSigma1, bcltSigma]
  have hle : Real.sqrt (H N).degreeVariance ≤
      Real.sqrt ((H N).avgDegree ^ 2 + (H N).degreeVariance) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have h1 : 0 ≤ Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (p N).2.1 _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle h1) (Real.sqrt_nonneg _)

private lemma div_bcltSigma_mem_Icc {k : ℕ} {H : ∀ N, WeightedUniformHypergraph k (Fin N)}
    {p : ℕ → unitInterval} (r : ℕ → ℝ) (h0 : ∀ N, 0 ≤ r N)
    (hle : ∀ N, r N ≤ bcltSigma k H p N) (N : ℕ) :
    r N / bcltSigma k H p N ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le (bcltSigma_nonneg k H p N) with hσ0 | hσ_pos
  · simp [← hσ0]
  · exact ⟨div_nonneg (h0 N) hσ_pos.le, (div_le_one hσ_pos).mpr (hle N)⟩

private lemma bcltSigma1_pos_ev {k r : ℕ} {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c) :
    ∀ᶠ N in atTop, 0 < bcltSigma1 k H p N := by
  obtain ⟨c, hc, hpc⟩ := hp_ub
  filter_upwards [eventually_ge_atTop 1, hp_pos, hpc, hvar] with N hN1 hp0 hpN hvarN
  have hN_pos : (0 : ℝ) < N := by positivity
  have h1p : 0 < 1 - (p N : ℝ) := by linarith
  have hvar_pos : 0 < (H N).degreeVariance :=
    lt_of_lt_of_le (div_pos (pow_pos hN_pos _) hC) hvarN
  dsimp only [bcltSigma1]
  exact mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr h1p) (Real.rpow_pos_of_pos hp0 _))
    (Real.sqrt_pos.mpr hvar_pos)) (Real.sqrt_pos.mpr hN_pos)

private lemma hp_lb_to_log_div {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (p : ℕ → unitInterval)
    (hp_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (p N : ℝ)) :
    (fun N : ℕ ↦ Real.log N / N) =o[atTop] fun N ↦ (p N : ℝ) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hkr : (r : ℝ) ≤ k := by exact_mod_cast hrk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hp1 : ((r : ℝ) - 1) / ((k : ℝ) - 1) ≤ 1 := (div_le_one hk1).mpr (by linarith)
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  rw [Asymptotics.isLittleO_iff]
  intro δ hδ
  filter_upwards [Asymptotics.isLittleO_iff.mp hp_lb hδ, hlog_ge1,
    eventually_ge_atTop 1] with N hN hlog _
  have hN_pos : (0 : ℝ) < N := by positivity
  have hle_one : Real.log N / N ≤ 1 :=
    (div_le_one hN_pos).mpr ((Real.log_le_sub_one_of_pos hN_pos).trans (by linarith))
  have hx_pos : 0 < Real.log N / N := div_pos (by linarith) hN_pos
  have hpow : Real.log N / N ≤ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1)) := by
    conv_lhs => rw [← Real.rpow_one (Real.log N / N)]
    exact Real.rpow_le_rpow_of_exponent_ge hx_pos hle_one hp1
  rw [Real.norm_eq_abs, abs_of_nonneg hx_pos.le, Real.norm_eq_abs, abs_of_nonneg (p N).2.1]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (p N).2.1] at hN
  exact hpow.trans hN

private lemma tendsto_p_mul_nat_atTop {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (p : ℕ → unitInterval)
    (hp_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (p N : ℝ)) :
    Tendsto (fun N : ℕ ↦ (p N : ℝ) * N) atTop atTop := by
  have hlog_div := hp_lb_to_log_div hr hrk p hp_lb
  have hlog_ge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N : ℝ) :=
    tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have hle : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (p N : ℝ) * N := by
    filter_upwards [Asymptotics.isLittleO_iff.mp hlog_div one_pos, hlog_ge1,
      eventually_ge_atTop 1] with N hN hlog _
    have hN_pos : (0 : ℝ) < N := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hN_pos.le), Real.norm_eq_abs,
      abs_of_nonneg (p N).2.1, one_mul, div_le_iff₀ hN_pos] at hN
    exact hN
  exact tendsto_atTop_mono' atTop hle
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_nat_mul_p_one_sub_atTop {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (p : ℕ → unitInterval)
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (hp_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (p N : ℝ)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) atTop atTop := by
  obtain ⟨c, hc, hpc⟩ := hp_ub
  have hpm := tendsto_p_mul_nat_atTop hr hrk p hp_lb
  have h12 : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) * ((p N : ℝ) * N) ≤
      (N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)) := by
    filter_upwards [hpc] with N hpN
    have h1p : (1 / 2 : ℝ) ≤ 1 - (p N : ℝ) := by linarith
    have hnn : 0 ≤ (p N : ℝ) * N := mul_nonneg (p N).2.1 (Nat.cast_nonneg N)
    calc (1 / 2 : ℝ) * ((p N : ℝ) * N)
        ≤ (1 - (p N : ℝ)) * ((p N : ℝ) * N) := mul_le_mul_of_nonneg_right h1p hnn
      _ = (N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)) := by ring
  exact tendsto_atTop_mono' atTop h12 (hpm.const_mul_atTop (by norm_num))

private lemma good_seq_props {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (hp_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (p N : ℝ))
    {M : ℝ} (hM : 0 < M) (m : ℕ → ℕ)
    (hm_dev : ∀ᶠ N in atTop,
      |(m N : ℝ) - (p N : ℝ) * N| ≤ M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)))) :
    (∀ᶠ N in atTop, (m N : ℝ) / N ≤ 1 / 2) ∧
    ((fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N) ∧
    Tendsto (fun N : ℕ ↦
      (Real.sqrt (1 - (m N : ℝ) / N) * ((m N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) *
        Real.sqrt (H N).degreeVariance * Real.sqrt N) / bcltSigma1 k H p N)
      atTop (𝓝 1) := by
  obtain ⟨c, hc, hpc⟩ := hp_ub
  have hpm := tendsto_p_mul_nat_atTop hr hrk p hp_lb
  have hsqrt_pm : Tendsto (fun N : ℕ ↦ M / Real.sqrt ((p N : ℝ) * N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hpm)
  have hsqrt_N : Tendsto (fun N : ℕ ↦ M / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hratio_lim : Tendsto (fun N : ℕ ↦ ((m N : ℝ) / N) / (p N : ℝ)) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine eventually_atTop.mp ?_
    filter_upwards [eventually_ge_atTop 1, hp_pos, hm_dev,
      hsqrt_pm.eventually (gt_mem_nhds hε)] with N hN1 hp0 hdev hMlt
    have hN_pos : (0 : ℝ) < N := by positivity
    have hpm_pos : 0 < (p N : ℝ) * N := mul_pos hp0 hN_pos
    have hsqrt_pos : 0 < Real.sqrt ((p N : ℝ) * N) := Real.sqrt_pos.mpr hpm_pos
    have h1p : (N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)) ≤ (p N : ℝ) * N := by
      have : (N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)) = ((p N : ℝ) * N) * (1 - (p N : ℝ)) := by ring
      rw [this]
      exact mul_le_of_le_one_right hpm_pos.le (by linarith [(p N).2.1])
    have hsub : ((m N : ℝ) / N) / (p N : ℝ) - 1 =
        ((m N : ℝ) - (p N : ℝ) * N) / ((p N : ℝ) * N) := by
      field_simp [hN_pos.ne', hp0.ne']
    rw [Real.dist_eq, hsub, abs_div, abs_of_pos hpm_pos]
    calc |(m N : ℝ) - (p N : ℝ) * N| / ((p N : ℝ) * N)
        ≤ M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) / ((p N : ℝ) * N) :=
          div_le_div_of_nonneg_right hdev hpm_pos.le
      _ ≤ M * Real.sqrt ((p N : ℝ) * N) / ((p N : ℝ) * N) := by
          gcongr
      _ = M * Real.sqrt ((p N : ℝ) * N) /
            (Real.sqrt ((p N : ℝ) * N) * Real.sqrt ((p N : ℝ) * N)) := by
          rw [Real.mul_self_sqrt hpm_pos.le]
      _ = M / Real.sqrt ((p N : ℝ) * N) := by field_simp [hsqrt_pos.ne']
      _ < ε := hMlt
  have hdiff_lim : Tendsto (fun N : ℕ ↦ (m N : ℝ) / N - (p N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsqrt_N
    filter_upwards [eventually_ge_atTop 1, hm_dev] with N hN1 hdev
    have hN_pos : (0 : ℝ) < N := by positivity
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hv_le : (N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)) ≤ N := by
      have hp1 : (p N : ℝ) * (1 - (p N : ℝ)) ≤ 1 := by
        nlinarith [(p N).2.1, (p N).2.2]
      calc (N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)) = N * ((p N : ℝ) * (1 - (p N : ℝ))) := by ring
        _ ≤ N * 1 := mul_le_mul_of_nonneg_left hp1 hN_pos.le
        _ = N := mul_one _
    rw [Real.norm_eq_abs, show (m N : ℝ) / N - (p N : ℝ) = ((m N : ℝ) - (p N : ℝ) * N) / N by
      field_simp [hN_pos.ne'], abs_div, abs_of_pos hN_pos]
    calc |(m N : ℝ) - (p N : ℝ) * N| / N
        ≤ M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) / N :=
          div_le_div_of_nonneg_right hdev hN_pos.le
      _ ≤ M * Real.sqrt N / N := by gcongr
      _ = M * Real.sqrt N / (Real.sqrt N * Real.sqrt N) := by rw [Real.mul_self_sqrt hN_pos.le]
      _ = M / Real.sqrt N := by field_simp [hsqrt_pos.ne']
  have hm_ub : ∀ᶠ N in atTop, (m N : ℝ) / N ≤ 1 / 2 := by
    have hgap : 0 < 1 / 2 - c := sub_pos.mpr hc
    filter_upwards [hpc, hdiff_lim.eventually (Metric.ball_mem_nhds 0 hgap)] with N hpN hball
    rw [Real.dist_eq, sub_zero, abs_lt] at hball
    linarith [hball.2]
  have hm_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (m N : ℝ) / N := by
    have hhalf : ∀ᶠ N in atTop, (1 / 2 : ℝ) * (p N : ℝ) ≤ (m N : ℝ) / N := by
      filter_upwards [hp_pos, hratio_lim.eventually
        (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with N hp0 hball
      rw [Real.dist_eq, abs_lt] at hball
      have h1 : 1 / 2 ≤ ((m N : ℝ) / N) / (p N : ℝ) := by linarith [hball.1]
      exact (le_div_iff₀ hp0).mp h1
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [Asymptotics.isLittleO_iff.mp hp_lb (half_pos hδ), hhalf] with N hN hge
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (p N).2.1] at hN
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (m N : ℝ) / N)]
    exact hN.trans (by nlinarith)
  have h1m_lim : Tendsto (fun N : ℕ ↦ (1 - (m N : ℝ) / N) / (1 - (p N : ℝ))) atTop (𝓝 1) := by
    have hev : ∀ᶠ N in atTop,
        ‖(1 - (m N : ℝ) / N) / (1 - (p N : ℝ)) - 1‖ ≤ 2 * |(m N : ℝ) / N - (p N : ℝ)| := by
      filter_upwards [hpc] with N hpN
      have h1p : (1 / 2 : ℝ) ≤ 1 - (p N : ℝ) := by linarith
      have h1p_pos : 0 < 1 - (p N : ℝ) := by linarith
      rw [Real.norm_eq_abs, show (1 - (m N : ℝ) / N) / (1 - (p N : ℝ)) - 1 =
          -((m N : ℝ) / N - (p N : ℝ)) / (1 - (p N : ℝ)) by field_simp [h1p_pos.ne']; ring,
        abs_div, abs_neg, abs_of_pos h1p_pos]
      calc |(m N : ℝ) / N - (p N : ℝ)| / (1 - (p N : ℝ))
          ≤ |(m N : ℝ) / N - (p N : ℝ)| / (1 / 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) h1p
        _ = 2 * |(m N : ℝ) / N - (p N : ℝ)| := by ring
    exact tendsto_sub_nhds_zero_iff.mp
      (squeeze_zero_norm' hev (by simpa using hdiff_lim.abs.const_mul 2))
  have hpow_lim : Tendsto (fun N : ℕ ↦ (((m N : ℝ) / N) / (p N : ℝ)) ^ ((k : ℝ) - 1 / 2))
      atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((k : ℝ) - 1 / 2)) 1 :=
      Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
    simpa [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp hratio_lim
  have hsqrt_lim : Tendsto (fun N : ℕ ↦ Real.sqrt ((1 - (m N : ℝ) / N) / (1 - (p N : ℝ))))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp h1m_lim)
  have hprod_lim : Tendsto (fun N : ℕ ↦
      Real.sqrt ((1 - (m N : ℝ) / N) / (1 - (p N : ℝ))) *
        (((m N : ℝ) / N) / (p N : ℝ)) ^ ((k : ℝ) - 1 / 2)) atTop (𝓝 1) := by
    simpa using hsqrt_lim.mul hpow_lim
  refine ⟨hm_ub, hm_lb, hprod_lim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1, hp_pos, hpc, hvar, hm_ub,
    hratio_lim.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with
    N hN1 hp0 hpN hvarN hmub hball
  have hN_pos : (0 : ℝ) < N := by positivity
  have h1p_pos : 0 < 1 - (p N : ℝ) := by linarith
  have h1m_nn : 0 ≤ 1 - (m N : ℝ) / N := by linarith
  have hm_nn : 0 ≤ (m N : ℝ) / N := by positivity
  have hvar_pos : 0 < (H N).degreeVariance :=
    lt_of_lt_of_le (div_pos (pow_pos hN_pos _) hC) hvarN
  have hsqrt_var : Real.sqrt (H N).degreeVariance ≠ 0 := (Real.sqrt_pos.mpr hvar_pos).ne'
  have hsqrt_N_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hsqrt_1p_ne : Real.sqrt (1 - (p N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1p_pos).ne'
  have hp_rpow_ne : (p N : ℝ) ^ ((k : ℝ) - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hp0 _).ne'
  dsimp only [bcltSigma1]
  rw [Real.sqrt_div h1m_nn, Real.div_rpow hm_nn hp0.le]
  field_simp [hsqrt_1p_ne, hp_rpow_ne, hsqrt_var, hsqrt_N_ne]

private lemma good_uniform_clt_on_I {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (hp_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (p N : ℝ))
    {M : ℝ} (hM : 0 < M) (ξ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop,
      ∀ m ∈ (Finset.range (N + 1)).filter
          (fun m : ℕ ↦
            |(m : ℝ) - (p N : ℝ) * N| ≤ M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)))),
        ‖(∫ B, Complex.exp ((ξ : ℂ) *
              (((H N).uniformDev m B / bcltSigma k H p N : ℝ) : ℂ) * Complex.I)
            ∂uniformSubsetMeasure (Fin N) m) -
          Complex.exp (-(((ξ * (bcltSigma1 k H p N / bcltSigma k H p N)) ^ 2 / 2 : ℝ) : ℂ))‖ <
          δ := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ N in atTop, ∃ m ∈ (Finset.range (N + 1)).filter
      (fun m : ℕ ↦
        |(m : ℝ) - (p N : ℝ) * N| ≤ M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)))),
      δ ≤ ‖(∫ B, Complex.exp ((ξ : ℂ) *
              (((H N).uniformDev m B / bcltSigma k H p N : ℝ) : ℂ) * Complex.I)
            ∂uniformSubsetMeasure (Fin N) m) -
          Complex.exp (-(((ξ * (bcltSigma1 k H p N / bcltSigma k H p N)) ^ 2 / 2 : ℝ) : ℂ))‖ :=
    hnot.mono fun N hN ↦ by push Not at hN; exact hN
  obtain ⟨φ, hφ_mono, hφ⟩ := Filter.extraction_of_frequently_atTop hfreq
  let ms : ℕ → ℕ := fun j ↦ (hφ j).choose
  have hms : ∀ j, ms j ∈ (Finset.range (φ j + 1)).filter
      (fun m : ℕ ↦ |(m : ℝ) - (p (φ j) : ℝ) * (φ j)| ≤
        M * Real.sqrt ((φ j : ℝ) * (p (φ j) : ℝ) * (1 - (p (φ j) : ℝ)))) ∧
      δ ≤ ‖(∫ B, Complex.exp ((ξ : ℂ) *
              (((H (φ j)).uniformDev (ms j) B / bcltSigma k H p (φ j) : ℝ) : ℂ) * Complex.I)
            ∂uniformSubsetMeasure (Fin (φ j)) (ms j)) -
          Complex.exp (-(((ξ * (bcltSigma1 k H p (φ j) /
            bcltSigma k H p (φ j))) ^ 2 / 2 : ℝ) : ℂ))‖ :=
    fun j ↦ (hφ j).choose_spec
  classical
  let m_tilde : ℕ → ℕ := fun N ↦
    if h : ∃ j, φ j = N then ms h.choose else min (Nat.floor ((p N : ℝ) * N)) N
  have hm_le : ∀ N, m_tilde N ≤ N := fun N ↦ by
    dsimp only [m_tilde]
    split_ifs with h
    · have hmem := (hms h.choose).1
      rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, h.choose_spec] at hmem
      exact hmem.1
    · exact min_le_right _ _
  have hm_phi : ∀ j, m_tilde (φ j) = ms j := fun j ↦ by
    dsimp only [m_tilde]
    split_ifs with h
    · congr 1
      exact hφ_mono.injective h.choose_spec
    · exact False.elim (h ⟨j, rfl⟩)
  have hnp1p := tendsto_nat_mul_p_one_sub_atTop hr hrk p hp_ub hp_lb
  have hm_dev : ∀ᶠ N in atTop, |(m_tilde N : ℝ) - (p N : ℝ) * N| ≤
      M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) := by
    have hM1 : ∀ᶠ N : ℕ in atTop,
        (1 : ℝ) ≤ M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) :=
      tendsto_atTop.mp ((Real.tendsto_sqrt_atTop.comp hnp1p).const_mul_atTop hM) 1
    filter_upwards [hM1] with N hMN
    dsimp only [m_tilde]
    split_ifs with h
    · have hmem := (hms h.choose).1
      rw [Finset.mem_filter, h.choose_spec] at hmem
      exact hmem.2
    · have hfl_le : Nat.floor ((p N : ℝ) * N) ≤ N :=
        Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg N) (p N).2.2)
      rw [min_eq_left hfl_le]
      have h1 : (Nat.floor ((p N : ℝ) * N) : ℝ) ≤ (p N : ℝ) * N :=
        Nat.floor_le (mul_nonneg (p N).2.1 (Nat.cast_nonneg N))
      have h2 : (p N : ℝ) * N < (Nat.floor ((p N : ℝ) * N) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have habs : |(Nat.floor ((p N : ℝ) * N) : ℝ) - (p N : ℝ) * N| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      exact habs.trans hMN
  obtain ⟨hm_ub, hm_lb, hσ_ratio⟩ :=
    good_seq_props hr hrk hC H hvar p hp_pos hp_ub hp_lb hM m_tilde hm_dev
  let _ : ∀ N : ℕ, IsProbabilityMeasure (uniformSubsetMeasure (Fin N) (m_tilde N)) :=
    fun N ↦ isProbabilityMeasure_uniformSubsetMeasure (by simp [hm_le N])
  have hunif_clt := uniformDev_clt_nat hr hrk hC H hmax hvar m_tilde hm_le hm_lb hm_ub
  let α : ℕ → ℝ := fun N ↦ bcltSigma1 k H p N / bcltSigma k H p N
  have hα_mem : ∀ j, α (φ j) ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    div_bcltSigma_mem_Icc (bcltSigma1 k H p) (bcltSigma1_nonneg k H p)
      (bcltSigma1_le_bcltSigma k H p) (φ j)
  obtain ⟨α₀, _, ψ, hψ_mono, hα_lim⟩ := isCompact_Icc.tendsto_subseq hα_mem
  let σ₁_m : ℕ → ℝ := fun N ↦
    Real.sqrt (1 - (m_tilde N : ℝ) / N) * ((m_tilde N : ℝ) / N) ^ ((k : ℝ) - 1 / 2) *
      Real.sqrt (H N).degreeVariance * Real.sqrt N
  let X_unif : ∀ N : ℕ, Set (Fin N) → ℝ :=
    fun N B ↦ (H N).uniformDev (m_tilde N) B / σ₁_m N
  have hclt_sub : TendstoInDistribution (fun j ↦ X_unif (φ (ψ j))) atTop (id : ℝ → ℝ)
      (fun j ↦ uniformSubsetMeasure (Fin (φ (ψ j))) (m_tilde (φ (ψ j)))) (gaussianReal 0 1) :=
    ⟨fun j ↦ hunif_clt.forall_aemeasurable (φ (ψ j)), hunif_clt.aemeasurable_limit,
      hunif_clt.tendsto.comp (hφ_mono.comp hψ_mono).tendsto_atTop⟩
  have hσ1_pos := bcltSigma1_pos_ev hC H hvar p hp_pos hp_ub
  let t : ℕ → ℝ := fun j ↦ ξ * (σ₁_m (φ (ψ j)) / bcltSigma k H p (φ (ψ j)))
  have ht_lim : Tendsto t atTop (𝓝 (ξ * α₀)) := by
    have hcomp_ratio : Tendsto (fun j ↦ σ₁_m (φ (ψ j)) / bcltSigma1 k H p (φ (ψ j)))
        atTop (𝓝 1) := hσ_ratio.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have hprod : Tendsto (fun j ↦
        ξ * ((σ₁_m (φ (ψ j)) / bcltSigma1 k H p (φ (ψ j))) * α (φ (ψ j))))
        atTop (𝓝 (ξ * (1 * α₀))) := ((hcomp_ratio.mul hα_lim).const_mul ξ)
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [(hφ_mono.comp hψ_mono).tendsto_atTop.eventually hσ1_pos] with j hj
    have hj' : bcltSigma1 k H p (φ (ψ j)) ≠ 0 := hj.ne'
    dsimp only [t, α]
    rw [div_mul_div_cancel₀ hj']
  have hcf_mov := tendsto_charFun_moving hclt_sub ht_lim
  rw [charFun_gaussianReal_std] at hcf_mov
  have htarget_lim : Tendsto (fun j ↦ Complex.exp (-(((ξ * α (φ (ψ j))) ^ 2 / 2 : ℝ) : ℂ)))
      atTop (𝓝 (Complex.exp (-(((ξ * α₀) ^ 2 / 2 : ℝ) : ℂ)))) := by
    have harg : Tendsto (fun j ↦ -(((ξ * α (φ (ψ j))) ^ 2 / 2 : ℝ) : ℂ)) atTop
        (𝓝 (-(((ξ * α₀) ^ 2 / 2 : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (((hα_lim.const_mul ξ).pow 2).div_const 2)).neg
    exact Complex.continuous_exp.continuousAt.tendsto.comp harg
  have hdiff_zero : Tendsto (fun j ↦
      charFun ((uniformSubsetMeasure (Fin (φ (ψ j))) (m_tilde (φ (ψ j)))).map
        (X_unif (φ (ψ j)))) (t j) -
      Complex.exp (-(((ξ * α (φ (ψ j))) ^ 2 / 2 : ℝ) : ℂ))) atTop (𝓝 0) := by
    simpa only [sub_self] using hcf_mov.sub htarget_lim
  have hev_eq : ∀ᶠ j in atTop,
      charFun ((uniformSubsetMeasure (Fin (φ (ψ j))) (m_tilde (φ (ψ j)))).map
        (X_unif (φ (ψ j)))) (t j) =
      ∫ B, Complex.exp ((ξ : ℂ) * (((H (φ (ψ j))).uniformDev (ms (ψ j)) B /
        bcltSigma k H p (φ (ψ j)) : ℝ) : ℂ) * Complex.I)
        ∂uniformSubsetMeasure (Fin (φ (ψ j))) (ms (ψ j)) := by
    have hσm_pos : ∀ᶠ N in atTop, 0 < σ₁_m N := by
      filter_upwards [hσ1_pos,
        hσ_ratio.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))] with
        N hσ1 hratio
      rw [Real.dist_eq, abs_lt] at hratio
      have hgt : 1 / 2 < σ₁_m N / bcltSigma1 k H p N := by linarith [hratio.1]
      exact ((lt_div_iff₀ hσ1).mp hgt).trans_le' (by positivity)
    filter_upwards [(hφ_mono.comp hψ_mono).tendsto_atTop.eventually hσm_pos] with j hj_pos
    have hj' : σ₁_m (φ (ψ j)) ≠ 0 := hj_pos.ne'
    have hmeas : AEMeasurable (X_unif (φ (ψ j)))
        (uniformSubsetMeasure (Fin (φ (ψ j))) (m_tilde (φ (ψ j)))) :=
      (measurable_of_finite_set _).aemeasurable
    have hce : Continuous fun x : ℝ ↦ Complex.exp ((t j : ℂ) * (x : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)
    rw [charFun_apply_real, integral_map hmeas hce.aestronglyMeasurable]
    simp_rw [hm_phi (ψ j)]
    refine integral_congr_ae (.of_forall fun B ↦ ?_)
    refine congrArg Complex.exp (congrArg (· * Complex.I) ?_)
    dsimp only [X_unif, t]
    rw [hm_phi (ψ j), ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ?_
    rw [mul_assoc, mul_comm (_ / _), div_mul_div_cancel₀ hj']
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    ((eventually_atTop.mpr (Metric.tendsto_atTop.mp hdiff_zero δ hδ)).and hev_eq)
  have hgood : dist (∫ B, Complex.exp ((ξ : ℂ) * (((H (φ (ψ j₀))).uniformDev (ms (ψ j₀)) B /
        bcltSigma k H p (φ (ψ j₀)) : ℝ) : ℂ) * Complex.I)
        ∂uniformSubsetMeasure (Fin (φ (ψ j₀))) (ms (ψ j₀)) -
      Complex.exp (-(((ξ * α (φ (ψ j₀))) ^ 2 / 2 : ℝ) : ℂ))) 0 < δ := by
    rw [← (hj₀ j₀ le_rfl).2]
    exact (hj₀ j₀ le_rfl).1
  rw [dist_zero_right] at hgood
  have hbad := (hms (ψ j₀)).2
  linarith

private lemma linearization_bound_on_I {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (hp_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (p N : ℝ))
    {M : ℝ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop,
      ∀ m ∈ (Finset.range (N + 1)).filter
          (fun m : ℕ ↦
            |(m : ℝ) - (p N : ℝ) * N| ≤ M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)))),
        |((H N).uniformMean m - (p N : ℝ) ^ k * (H N).edgeWeightSum) / bcltSigma k H p N -
          (bcltSigma2 k H p N / bcltSigma k H p N) *
            (((m : ℝ) - (N : ℝ) * (p N : ℝ)) /
              Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))))| < δ := by
  obtain ⟨c, hc, hpc⟩ := hp_ub
  have hpm := tendsto_p_mul_nat_atTop hr hrk p hp_lb
  let K : ℝ := 2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * (1 + M ^ 2) * Real.sqrt 2
  have hK_nn : 0 ≤ K := by positivity
  have h_inv_lim : Tendsto (fun N : ℕ ↦ K / Real.sqrt ((p N : ℝ) * N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hpm)
  have hM_lim : Tendsto (fun N : ℕ ↦ M / Real.sqrt ((p N : ℝ) * N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hpm)
  filter_upwards [eventually_ge_atTop 1, hp_pos, hpc, hmax, hvar,
    (tendsto_atTop.mp hpm (2 * (k : ℝ))),
    hM_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    h_inv_lim.eventually (gt_mem_nhds hδ)] with
    N hN1 hp0 hpN hmaxN hvarN h2k hMhalf hKlt
  intro m hm_mem
  have hm_rng : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
  have hm_dev : |(m : ℝ) - (p N : ℝ) * N| ≤
      M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) :=
    (Finset.mem_filter.mp hm_mem).2
  have hN_pos : (0 : ℝ) < N := by positivity
  have h1p_ge : (1 / 2 : ℝ) ≤ 1 - (p N : ℝ) := by linarith
  have h1p_pos : 0 < 1 - (p N : ℝ) := by linarith
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hV1 : 1 ≤ Fintype.card (Fin N) := by simpa using hN1
  have he_pos : 0 < (H N).edgeWeightSum := by
    have hlb := (H N).div_mul_sq_le_edgeWeightSum_of_le_degreeVariance (r := r) (by omega) hrk hC
      hmaxN (by simpa only [Fintype.card_fin] using hvarN) hV1
    exact lt_of_lt_of_le (div_pos (pow_pos (Nat.cast_pos.mpr hV1) _)
      (mul_pos hk_pos (sq_pos_of_pos hC))) hlb
  have havg_eq : (H N).avgDegree = (k : ℝ) * (H N).edgeWeightSum / N := by
    rw [WeightedUniformHypergraph.avgDegree_eq_mul_edgeWeightSum_div, Fintype.card_fin]
  have havg_pos : 0 < (H N).avgDegree := by
    rw [havg_eq]; exact div_pos (mul_pos hk_pos he_pos) hN_pos
  have hσ2_pos : 0 < bcltSigma2 k H p N := by
    dsimp only [bcltSigma2]
    exact mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr h1p_pos) (Real.rpow_pos_of_pos hp0 _))
      havg_pos) (Real.sqrt_pos.mpr hN_pos)
  have hσ_pos : 0 < bcltSigma k H p N := lt_of_lt_of_le hσ2_pos (bcltSigma2_le_bcltSigma k H p N)
  have hp_rpow : (p N : ℝ) ^ ((k : ℝ) - 1 / 2) =
      (p N : ℝ) ^ (k - 1) * Real.sqrt (p N) := by
    have hexp : ((k : ℝ) - 1 / 2) = ((k - 1 : ℕ) : ℝ) + 1 / 2 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]; ring
    rw [hexp, Real.rpow_add hp0, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hZ_mul : bcltSigma2 k H p N *
      (((m : ℝ) - (N : ℝ) * (p N : ℝ)) / Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)))) =
      (k : ℝ) * ((m : ℝ) / N - (p N : ℝ)) * (p N : ℝ) ^ (k - 1) * (H N).edgeWeightSum := by
    have hsqrt_prod : Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) =
        Real.sqrt N * Real.sqrt (p N) * Real.sqrt (1 - (p N : ℝ)) := by
      rw [Real.sqrt_mul (mul_nonneg hN_pos.le (p N).2.1), Real.sqrt_mul hN_pos.le]
    have hsqrt_N_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hsqrt_p_ne : Real.sqrt (p N) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have hsqrt_1p_ne : Real.sqrt (1 - (p N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1p_pos).ne'
    dsimp only [bcltSigma2]
    rw [hp_rpow, havg_eq, hsqrt_prod]
    field_simp [hN_pos.ne', hsqrt_N_ne, hsqrt_p_ne, hsqrt_1p_ne]
  have hpm_pos : 0 < (p N : ℝ) * N := mul_pos hp0 hN_pos
  have hsqrt_pm_pos : 0 < Real.sqrt ((p N : ℝ) * N) := Real.sqrt_pos.mpr hpm_pos
  have hdev_ratio : |((m : ℝ) / N) - (p N : ℝ)| ≤ (p N : ℝ) / 2 := by
    have h1 : (N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)) ≤ (p N : ℝ) * N := by
      have : (N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)) = ((p N : ℝ) * N) * (1 - (p N : ℝ)) := by ring
      rw [this]
      exact mul_le_of_le_one_right hpm_pos.le (by linarith [(p N).2.1])
    rw [show (m : ℝ) / N - (p N : ℝ) = ((m : ℝ) - (p N : ℝ) * N) / N by
      field_simp [hN_pos.ne'], abs_div, abs_of_pos hN_pos]
    calc |(m : ℝ) - (p N : ℝ) * N| / N
        ≤ M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) / N :=
          div_le_div_of_nonneg_right hm_dev hN_pos.le
      _ ≤ M * Real.sqrt ((p N : ℝ) * N) / N := by gcongr
      _ = M * (Real.sqrt ((p N : ℝ) * N) * Real.sqrt ((p N : ℝ) * N)) /
            (N * Real.sqrt ((p N : ℝ) * N)) := by field_simp [hsqrt_pm_pos.ne']
      _ = M * ((p N : ℝ) * N) / (N * Real.sqrt ((p N : ℝ) * N)) := by
          rw [Real.mul_self_sqrt hpm_pos.le]
      _ = (M / Real.sqrt ((p N : ℝ) * N)) * (p N : ℝ) := by
          field_simp [hN_pos.ne', hsqrt_pm_pos.ne']
      _ ≤ (1 / 2) * (p N : ℝ) := mul_le_mul_of_nonneg_right hMhalf.le hp0.le
      _ = (p N : ℝ) / 2 := by ring
  have htaylor := uniformMean_sub_pow_edgeWeightSum_le (H N) hV1 (by simpa using hm_rng)
    (p N).2.1 (p N).2.2 (by simpa using h2k) (by simpa using hdev_ratio)
  rw [Fintype.card_fin] at htaylor
  have hsq_bound : ((m : ℝ) / N - (p N : ℝ)) ^ 2 ≤ M ^ 2 * (p N : ℝ) / N := by
    have hrew : ((m : ℝ) / N - (p N : ℝ)) ^ 2 = ((m : ℝ) - (p N : ℝ) * N) ^ 2 / N ^ 2 := by
      field_simp [hN_pos.ne']
    rw [hrew, ← sq_abs ((m : ℝ) - (p N : ℝ) * N)]
    have hsq1 : |(m : ℝ) - (p N : ℝ) * N| ^ 2 ≤
        M ^ 2 * ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) := by
      calc |(m : ℝ) - (p N : ℝ) * N| ^ 2
          ≤ (M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hm_dev 2
        _ = M ^ 2 * ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1p_le1 : 1 - (p N : ℝ) ≤ 1 := by linarith [(p N).2.1]
    calc |(m : ℝ) - (p N : ℝ) * N| ^ 2 / N ^ 2
        ≤ M ^ 2 * ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) / N ^ 2 := by gcongr
      _ ≤ M ^ 2 * ((N : ℝ) * (p N : ℝ) * 1) / N ^ 2 := by gcongr
      _ = M ^ 2 * (p N : ℝ) / N := by field_simp [hN_pos.ne']
  have hp_pow_eq : (p N : ℝ) * (p N : ℝ) ^ (k - 2) = (p N : ℝ) ^ (k - 1) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  have hnum_bound : |((H N).uniformMean m - (p N : ℝ) ^ k * (H N).edgeWeightSum) -
        (k : ℝ) * ((m : ℝ) / N - (p N : ℝ)) * (p N : ℝ) ^ (k - 1) * (H N).edgeWeightSum| ≤
      2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * (1 + M ^ 2) *
        ((p N : ℝ) ^ (k - 1) / N) * (H N).edgeWeightSum := by
    refine htaylor.trans ?_
    have hpar : (p N : ℝ) ^ (k - 1) / N + ((m : ℝ) / N - (p N : ℝ)) ^ 2 * (p N : ℝ) ^ (k - 2) ≤
        (1 + M ^ 2) * ((p N : ℝ) ^ (k - 1) / N) := by
      calc (p N : ℝ) ^ (k - 1) / N + ((m : ℝ) / N - (p N : ℝ)) ^ 2 * (p N : ℝ) ^ (k - 2)
          ≤ (p N : ℝ) ^ (k - 1) / N + (M ^ 2 * (p N : ℝ) / N) * (p N : ℝ) ^ (k - 2) := by gcongr
        _ = (p N : ℝ) ^ (k - 1) / N + M ^ 2 * (((p N : ℝ) * (p N : ℝ) ^ (k - 2)) / N) := by ring
        _ = (1 + M ^ 2) * ((p N : ℝ) ^ (k - 1) / N) := by rw [hp_pow_eq]; ring
    have hC_nn : 0 ≤ 2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k := by positivity
    calc 2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k *
          ((p N : ℝ) ^ (k - 1) / N + ((m : ℝ) / N - (p N : ℝ)) ^ 2 * (p N : ℝ) ^ (k - 2)) *
          (H N).edgeWeightSum
        ≤ 2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k *
            ((1 + M ^ 2) * ((p N : ℝ) ^ (k - 1) / N)) * (H N).edgeWeightSum :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpar hC_nn) he_pos.le
      _ = 2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * (1 + M ^ 2) *
            ((p N : ℝ) ^ (k - 1) / N) * (H N).edgeWeightSum := by ring
  have hrew_diff : ((H N).uniformMean m - (p N : ℝ) ^ k * (H N).edgeWeightSum) / bcltSigma k H p N -
      (bcltSigma2 k H p N / bcltSigma k H p N) *
        (((m : ℝ) - (N : ℝ) * (p N : ℝ)) / Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)))) =
      (((H N).uniformMean m - (p N : ℝ) ^ k * (H N).edgeWeightSum) -
        (k : ℝ) * ((m : ℝ) / N - (p N : ℝ)) * (p N : ℝ) ^ (k - 1) * (H N).edgeWeightSum) /
        bcltSigma k H p N := by
    rw [div_mul_eq_mul_div, hZ_mul, ← sub_div]
  have hsqrt_1p_lb : 1 / Real.sqrt (1 - (p N : ℝ)) ≤ Real.sqrt 2 := by
    have hsqrt_half : (1 / Real.sqrt 2 : ℝ) ≤ Real.sqrt (1 - (p N : ℝ)) := by
      calc (1 / Real.sqrt 2 : ℝ) = Real.sqrt (1 / 2) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
        _ ≤ Real.sqrt (1 - (p N : ℝ)) := Real.sqrt_le_sqrt h1p_ge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr h1p_pos)]
    calc (1 : ℝ) = Real.sqrt 2 * (1 / Real.sqrt 2) := by
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      _ ≤ Real.sqrt 2 * Real.sqrt (1 - (p N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_half (Real.sqrt_nonneg 2)
  have hden_eq : (2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * (1 + M ^ 2) *
        ((p N : ℝ) ^ (k - 1) / N) * (H N).edgeWeightSum) / bcltSigma2 k H p N =
      2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * (1 + M ^ 2) *
        ((1 / Real.sqrt (1 - (p N : ℝ))) * (1 / (k : ℝ))) / Real.sqrt ((p N : ℝ) * N) := by
    have hsqrt_pm_eq : Real.sqrt ((p N : ℝ) * N) = Real.sqrt (p N) * Real.sqrt N :=
      Real.sqrt_mul (p N).2.1 N
    have h1p_ne : Real.sqrt (1 - (p N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1p_pos).ne'
    have hp_k1_ne : (p N : ℝ) ^ (k - 1) ≠ 0 := (pow_pos hp0 _).ne'
    have hp_s_ne : Real.sqrt (p N) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have hN_s_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    dsimp only [bcltSigma2]
    rw [hp_rpow, havg_eq, hsqrt_pm_eq]
    field_simp [h1p_ne, hp_k1_ne, hp_s_ne, hk_pos.ne', he_pos.ne', hN_pos.ne', hN_s_ne]
  have hk_inv_le : (1 : ℝ) / (k : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hk1) hk_pos.le
  rw [hrew_diff, abs_div, abs_of_pos hσ_pos]
  calc |((H N).uniformMean m - (p N : ℝ) ^ k * (H N).edgeWeightSum) -
          (k : ℝ) * ((m : ℝ) / N - (p N : ℝ)) * (p N : ℝ) ^ (k - 1) * (H N).edgeWeightSum| /
        bcltSigma k H p N
      ≤ (2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * (1 + M ^ 2) *
          ((p N : ℝ) ^ (k - 1) / N) * (H N).edgeWeightSum) / bcltSigma k H p N :=
        div_le_div_of_nonneg_right hnum_bound hσ_pos.le
    _ ≤ (2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * (1 + M ^ 2) *
          ((p N : ℝ) ^ (k - 1) / N) * (H N).edgeWeightSum) / bcltSigma2 k H p N :=
        div_le_div_of_nonneg_left (by positivity) hσ2_pos (bcltSigma2_le_bcltSigma k H p N)
    _ = 2 * (k : ℝ) ^ 2 * (3 / 2 : ℝ) ^ k * (1 + M ^ 2) *
          ((1 / Real.sqrt (1 - (p N : ℝ))) * (1 / (k : ℝ))) / Real.sqrt ((p N : ℝ) * N) := hden_eq
    _ ≤ K / Real.sqrt ((p N : ℝ) * N) := by
        dsimp only [K]
        gcongr
        calc (1 / Real.sqrt (1 - (p N : ℝ))) * (1 / (k : ℝ))
            ≤ Real.sqrt 2 * 1 :=
              mul_le_mul hsqrt_1p_lb hk_inv_le (by positivity) (Real.sqrt_nonneg 2)
          _ = Real.sqrt 2 := mul_one _
    _ < δ := hKlt

/-- **Theorem 1.5 (`\label{thm:pworldclt}`, `irreg.tex:548–563`)**: central limit theorem for the
binomial random subset deviation `D^{H_N}(B_p)` under `setBer((Set.univ : Set (Fin N)), p N)`. -/
theorem bernoulliDev_clt {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {C : ℝ} (hC : 0 < C)
    (H : ∀ N : ℕ, WeightedUniformHypergraph k (Fin N))
    (hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree r ≤ C)
    (hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * r - 2) / C ≤ (H N).degreeVariance)
    (p : ℕ → unitInterval)
    (hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ))
    (hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c)
    (hp_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((r : ℝ) - 1) / ((k : ℝ) - 1))) =o[atTop]
      fun N ↦ (p N : ℝ)) :
    TendstoInDistribution
      (fun (N : ℕ) (B : Set (Fin N)) ↦
        (H N).bernoulliDev (p N) B /
          (Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((k : ℝ) - 1 / 2) *
            Real.sqrt ((H N).avgDegree ^ 2 + (H N).degreeVariance) * Real.sqrt N))
      atTop (id : ℝ → ℝ) (fun N ↦ setBer((Set.univ : Set (Fin N)), p N)) (gaussianReal 0 1) := by
  refine (tendstoInDistribution_iff_tendsto_charFun
    (fun N ↦ (measurable_of_finite_set _).aemeasurable) aemeasurable_id).mpr fun ξ ↦ ?_
  rw [charFun_gaussianReal_std, Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := Real.sqrt (16 / ε) + 1
  have hM : 0 < M := by positivity
  have hM_sq : 1 / M ^ 2 < ε / 16 := by
    have hlt : 16 / ε < M ^ 2 := by
      have hs0 : 0 ≤ Real.sqrt (16 / ε) := Real.sqrt_nonneg _
      calc 16 / ε = Real.sqrt (16 / ε) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < (Real.sqrt (16 / ε) + 1) ^ 2 := by nlinarith
        _ = M ^ 2 := rfl
    rw [div_lt_iff₀ (sq_pos_of_pos hM)]
    calc (1 : ℝ) = (ε / 16) * (16 / ε) := by field_simp [hε.ne']
      _ < (ε / 16) * M ^ 2 := mul_lt_mul_of_pos_left hlt (by positivity)
  let σ := bcltSigma k H p
  let α : ℕ → ℝ := fun N ↦ bcltSigma1 k H p N / σ N
  let β : ℕ → ℝ := fun N ↦ bcltSigma2 k H p N / σ N
  let Z_std : ℕ → ℕ → ℝ := fun N m ↦
    ((m : ℝ) - (N : ℝ) * (p N : ℝ)) / Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)))
  have hbin_clt := tendstoInDistribution_binomial_std
    (tendsto_nat_mul_p_one_sub_atTop hr hrk p hp_ub hp_lb)
  have hβ_bd : ∀ᶠ N in atTop, |ξ * β N| ≤ |ξ| := Eventually.of_forall fun N ↦ by
    have hmem := div_bcltSigma_mem_Icc (bcltSigma2 k H p) (bcltSigma2_nonneg k H p)
      (bcltSigma2_le_bcltSigma k H p) N
    rw [abs_mul, abs_of_nonneg hmem.1]
    exact mul_le_of_le_one_right (abs_nonneg ξ) hmem.2
  have hbin_cf := tendsto_charFun_sub_of_bounded hbin_clt hβ_bd
  have hbin_ev : ∀ᶠ N in atTop,
      ‖charFun ((ProbabilityTheory.binomial N (p N)).map (Z_std N)) (ξ * β N) -
        Complex.exp (-(((ξ * β N) ^ 2 / 2 : ℝ) : ℂ))‖ < ε / 4 := by
    have h := eventually_atTop.mpr (Metric.tendsto_atTop.mp hbin_cf (ε / 4) (by positivity))
    filter_upwards [h] with N hN
    simpa only [Complex.dist_eq, sub_zero, charFun_gaussianReal_std] using hN
  have hunif_ev := good_uniform_clt_on_I hr hrk hC H hmax hvar p hp_pos hp_ub hp_lb hM ξ
    (by positivity : 0 < ε / 8)
  have hlin_ev := linearization_bound_on_I hr hrk hC H hmax hvar p hp_pos hp_ub hp_lb hM
    (by positivity : 0 < (ε / 8) / (|ξ| + 1))
  have hσ_pos_ev : ∀ᶠ N in atTop, 0 < σ N :=
    (bcltSigma1_pos_ev hC H hvar p hp_pos hp_ub).mono fun N h ↦
      lt_of_lt_of_le h (bcltSigma1_le_bcltSigma k H p N)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hbin_ev.and (hunif_ev.and (hlin_ev.and hσ_pos_ev)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hbinN, hunifN, hlinN, hσN_pos⟩ := hN₀ N hN
  let Y : Set (Fin N) → ℝ := fun B ↦ (H N).bernoulliDev (p N) B / σ N
  let b : ℕ → ℝ := fun m ↦ (ProbabilityTheory.binomial N (p N)).real {m}
  let L_diff : ℕ → ℝ := fun m ↦
    ((H N).uniformMean m - (p N : ℝ) ^ k * (H N).edgeWeightSum) / σ N
  let φ : ℕ → ℂ := fun m ↦ ∫ B, Complex.exp ((ξ : ℂ) *
    (((H N).uniformDev m B / σ N : ℝ) : ℂ) * Complex.I) ∂uniformSubsetMeasure (Fin N) m
  let ψ : ℕ → ℂ := fun m ↦ Complex.exp ((ξ : ℂ) * (L_diff m : ℂ) * Complex.I)
  let c_α : ℂ := Complex.exp (-(((ξ * α N) ^ 2 / 2 : ℝ) : ℂ))
  let c_β : ℂ := Complex.exp (-(((ξ * β N) ^ 2 / 2 : ℝ) : ℂ))
  have hc_α_le : ‖c_α‖ ≤ 1 := by
    dsimp only [c_α]
    rw [show -(((ξ * α N) ^ 2 / 2 : ℝ) : ℂ) = (((-((ξ * α N) ^ 2 / 2) : ℝ) : ℂ)) by
      push_cast; rfl, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hαβ_sq : α N ^ 2 + β N ^ 2 = 1 := by
    dsimp only [α, β]
    rw [div_pow, div_pow, ← add_div, bcltSigma1_sq_add_bcltSigma2_sq,
      div_self (pow_ne_zero 2 hσN_pos.ne')]
  have hc_prod : c_α * c_β = Complex.exp (-((ξ ^ 2 / 2 : ℝ) : ℂ)) := by
    dsimp only [c_α, c_β]
    rw [← Complex.exp_add]
    congr 1
    have hid : (ξ * α N) ^ 2 / 2 + (ξ * β N) ^ 2 / 2 = ξ ^ 2 / 2 := by
      calc (ξ * α N) ^ 2 / 2 + (ξ * β N) ^ 2 / 2 = (ξ ^ 2 / 2) * (α N ^ 2 + β N ^ 2) := by ring
        _ = ξ ^ 2 / 2 := by rw [hαβ_sq, mul_one]
    calc -(((ξ * α N) ^ 2 / 2 : ℝ) : ℂ) + -(((ξ * β N) ^ 2 / 2 : ℝ) : ℂ)
        = -((((ξ * α N) ^ 2 / 2 + (ξ * β N) ^ 2 / 2 : ℝ) : ℂ)) := by push_cast; ring
      _ = -((ξ ^ 2 / 2 : ℝ) : ℂ) := by rw [hid]
  have hcf_eq : charFun ((setBer((Set.univ : Set (Fin N)), p N)).map Y) ξ =
      ∑ m ∈ Finset.range (N + 1), (b m : ℂ) * (ψ m * φ m) := by
    have hce : Continuous fun x : ℝ ↦ Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)
    rw [charFun_apply_real, integral_map (measurable_of_finite_set Y).aemeasurable
        hce.aestronglyMeasurable,
      integral_setBernoulli_eq_sum_binomial_mul_uniformSubsetMeasure (p N)
        (fun S ↦ Complex.exp ((ξ : ℂ) * (Y S : ℂ) * Complex.I)),
      Fintype.card_fin]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.real_smul]
    congr 1
    have hdecomp : ∀ S : Set (Fin N),
        Complex.exp ((ξ : ℂ) * (Y S : ℂ) * Complex.I) =
          ψ m * Complex.exp ((ξ : ℂ) * (((H N).uniformDev m S / σ N : ℝ) : ℂ) * Complex.I) := by
      intro S
      dsimp only [ψ]
      rw [← Complex.exp_add]
      congr 1
      have hY_eq : Y S = L_diff m + (H N).uniformDev m S / σ N := by
        dsimp only [Y, L_diff]
        rw [(H N).bernoulliDev_def, (H N).uniformDev_def]
        ring
      rw [hY_eq]
      push_cast
      ring
    simp_rw [hdecomp, integral_const_mul]
    dsimp only [φ]
  have hbin_cf_eq : charFun ((ProbabilityTheory.binomial N (p N)).map (Z_std N)) (ξ * β N) =
      ∑ m ∈ Finset.range (N + 1),
        (b m : ℂ) * Complex.exp ((ξ : ℂ) * ((β N * Z_std N m : ℝ) : ℂ) * Complex.I) := by
    have hce : Continuous fun x : ℝ ↦
        Complex.exp (((ξ * β N : ℝ) : ℂ) * (x : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const)
    rw [charFun_apply_real, integral_map (Measurable.of_discrete).aemeasurable
        hce.aestronglyMeasurable,
      ProbabilityTheory.integral_binomial, Nat.range_succ_eq_Iic]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← ProbabilityTheory.binomial_real_singleton, Complex.real_smul]
    congr 2
    push_cast
    ring
  let S_N : Finset ℕ := Finset.range (N + 1)
  let I_N : Finset ℕ := S_N.filter (fun m : ℕ ↦
    |(m : ℝ) - (p N : ℝ) * N| ≤ M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))))
  let J_N : Finset ℕ := S_N.filter (fun m : ℕ ↦
    M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ))) < |(m : ℝ) - (p N : ℝ) * N|)
  have hsplit : ∀ f : ℕ → ℂ, ∑ m ∈ S_N, f m = (∑ m ∈ I_N, f m) + ∑ m ∈ J_N, f m := by
    intro f
    have := (Finset.sum_filter_add_sum_filter_not S_N (fun m : ℕ ↦
      |(m : ℝ) - (p N : ℝ) * N| ≤ M * Real.sqrt ((N : ℝ) * (p N : ℝ) * (1 - (p N : ℝ)))) f).symm
    refine this.trans ?_
    congr 2
    ext m
    dsimp only [J_N]
    simp only [Finset.mem_filter, not_le]
  have hb_nn : ∀ m, 0 ≤ b m := fun _ ↦ measureReal_nonneg
  have hb_sum_I : ∑ m ∈ I_N, b m ≤ 1 := by
    calc ∑ m ∈ I_N, b m ≤ ∑ m ∈ S_N, b m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hb_nn _
      _ = 1 := sum_binomial_real_singleton N (p N)
  have hb_sum_J : ∑ m ∈ J_N, b m ≤ 1 / M ^ 2 := binomial_chebyshev_tail N (p N) hM
  have hψ_norm : ∀ m, ‖ψ m‖ = 1 := fun m ↦ by
    dsimp only [ψ]
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hφ_norm : ∀ m ∈ S_N, ‖φ m‖ ≤ 1 := fun m hm ↦ by
    have hm_le : m ≤ Fintype.card (Fin N) := by
      simpa only [S_N, Finset.mem_range, Nat.lt_succ_iff, Fintype.card_fin] using hm
    let _ : IsProbabilityMeasure (uniformSubsetMeasure (Fin N) m) :=
      isProbabilityMeasure_uniformSubsetMeasure hm_le
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    have h1 : ∀ B : Set (Fin N),
        ‖Complex.exp ((ξ : ℂ) * (((H N).uniformDev m B / σ N : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      fun B ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    simp_rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]
  let T₁ : ℂ := ∑ m ∈ S_N, (b m : ℂ) * (ψ m * φ m)
  let T₂ : ℂ := ∑ m ∈ S_N, (b m : ℂ) * (ψ m * c_α)
  let T₃ : ℂ := ∑ m ∈ S_N, (b m : ℂ) *
    (Complex.exp ((ξ : ℂ) * ((β N * Z_std N m : ℝ) : ℂ) * Complex.I) * c_α)
  let T₄ : ℂ := c_α * c_β
  have hT₁₂ : ‖T₁ - T₂‖ < ε / 4 := by
    have hdiff : T₁ - T₂ = ∑ m ∈ S_N, (b m : ℂ) * (ψ m * (φ m - c_α)) := by
      dsimp only [T₁, T₂]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hdiff, hsplit]
    refine (norm_add_le _ _).trans_lt ?_
    have hI : ‖∑ m ∈ I_N, (b m : ℂ) * (ψ m * (φ m - c_α))‖ ≤ ε / 8 := by
      calc ‖∑ m ∈ I_N, (b m : ℂ) * (ψ m * (φ m - c_α))‖
          ≤ ∑ m ∈ I_N, ‖(b m : ℂ) * (ψ m * (φ m - c_α))‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ I_N, b m * (ε / 8) := Finset.sum_le_sum fun m hm ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nn m),
              norm_mul, hψ_norm m, one_mul]
            exact mul_le_mul_of_nonneg_left (hunifN m hm).le (hb_nn m)
        _ = (∑ m ∈ I_N, b m) * (ε / 8) := (Finset.sum_mul ..).symm
        _ ≤ 1 * (ε / 8) := mul_le_mul_of_nonneg_right hb_sum_I (by positivity)
        _ = ε / 8 := one_mul _
    have hJ : ‖∑ m ∈ J_N, (b m : ℂ) * (ψ m * (φ m - c_α))‖ < ε / 8 := by
      calc ‖∑ m ∈ J_N, (b m : ℂ) * (ψ m * (φ m - c_α))‖
          ≤ ∑ m ∈ J_N, ‖(b m : ℂ) * (ψ m * (φ m - c_α))‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ J_N, b m * 2 := Finset.sum_le_sum fun m hm ↦ by
            have hmS := (Finset.mem_filter.mp hm).1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nn m),
              norm_mul, hψ_norm m, one_mul]
            exact mul_le_mul_of_nonneg_left
              ((norm_sub_le _ _).trans (by linarith [hφ_norm m hmS, hc_α_le])) (hb_nn m)
        _ = (∑ m ∈ J_N, b m) * 2 := (Finset.sum_mul ..).symm
        _ ≤ (1 / M ^ 2) * 2 := mul_le_mul_of_nonneg_right hb_sum_J (by norm_num)
        _ < (ε / 16) * 2 := mul_lt_mul_of_pos_right hM_sq (by norm_num)
        _ = ε / 8 := by ring
    linarith
  have hT₂₃ : ‖T₂ - T₃‖ < ε / 4 := by
    have hdiff : T₂ - T₃ = ∑ m ∈ S_N, (b m : ℂ) *
        ((ψ m - Complex.exp ((ξ : ℂ) * ((β N * Z_std N m : ℝ) : ℂ) * Complex.I)) * c_α) := by
      dsimp only [T₂, T₃]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hdiff, hsplit]
    refine (norm_add_le _ _).trans_lt ?_
    have hI : ‖∑ m ∈ I_N, (b m : ℂ) *
        ((ψ m - Complex.exp ((ξ : ℂ) * ((β N * Z_std N m : ℝ) : ℂ) * Complex.I)) * c_α)‖ ≤
        ε / 8 := by
      calc ‖∑ m ∈ I_N, _‖
          ≤ ∑ m ∈ I_N, ‖(b m : ℂ) *
              ((ψ m - Complex.exp ((ξ : ℂ) * ((β N * Z_std N m : ℝ) : ℂ) * Complex.I)) * c_α)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ I_N, b m * (ε / 8) := Finset.sum_le_sum fun m hm ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nn m), norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (hb_nn m)
            have hcexp_le : ‖ψ m -
                Complex.exp ((ξ : ℂ) * ((β N * Z_std N m : ℝ) : ℂ) * Complex.I)‖ ≤ ε / 8 := by
              dsimp only [ψ]
              rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
              refine (norm_exp_ofReal_mul_I_sub_le _ _).trans ?_
              rw [← mul_sub, abs_mul]
              have hlt1 := hlinN m hm
              have hξ_lt : |ξ| * |L_diff m - β N * Z_std N m| ≤
                  |ξ| * ((ε / 8) / (|ξ| + 1)) :=
                mul_le_mul_of_nonneg_left hlt1.le (abs_nonneg ξ)
              refine hξ_lt.trans ?_
              rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < |ξ| + 1)]
              nlinarith [abs_nonneg ξ]
            calc ‖ψ m - Complex.exp ((ξ : ℂ) * ((β N * Z_std N m : ℝ) : ℂ) * Complex.I)‖ * ‖c_α‖
                ≤ (ε / 8) * 1 := mul_le_mul hcexp_le hc_α_le (norm_nonneg _) (by positivity)
              _ = ε / 8 := mul_one _
        _ = (∑ m ∈ I_N, b m) * (ε / 8) := (Finset.sum_mul ..).symm
        _ ≤ 1 * (ε / 8) := mul_le_mul_of_nonneg_right hb_sum_I (by positivity)
        _ = ε / 8 := one_mul _
    have hJ : ‖∑ m ∈ J_N, (b m : ℂ) *
        ((ψ m - Complex.exp ((ξ : ℂ) * ((β N * Z_std N m : ℝ) : ℂ) * Complex.I)) * c_α)‖ <
        ε / 8 := by
      calc ‖∑ m ∈ J_N, _‖
          ≤ ∑ m ∈ J_N, ‖(b m : ℂ) *
              ((ψ m - Complex.exp ((ξ : ℂ) * ((β N * Z_std N m : ℝ) : ℂ) * Complex.I)) * c_α)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ J_N, b m * 2 := Finset.sum_le_sum fun m _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb_nn m), norm_mul]
            refine mul_le_mul_of_nonneg_left ?_ (hb_nn m)
            have hnorm2 : ‖Complex.exp ((ξ : ℂ) * ((β N * Z_std N m : ℝ) : ℂ) * Complex.I)‖ =
                1 := by
              rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
            calc ‖ψ m - Complex.exp ((ξ : ℂ) * ((β N * Z_std N m : ℝ) : ℂ) * Complex.I)‖ * ‖c_α‖
                ≤ (1 + 1) * 1 := mul_le_mul
                  ((norm_sub_le _ _).trans (by rw [hψ_norm m, hnorm2]))
                  hc_α_le (norm_nonneg _) (by norm_num)
              _ = 2 := by norm_num
        _ = (∑ m ∈ J_N, b m) * 2 := (Finset.sum_mul ..).symm
        _ ≤ (1 / M ^ 2) * 2 := mul_le_mul_of_nonneg_right hb_sum_J (by norm_num)
        _ < (ε / 16) * 2 := mul_lt_mul_of_pos_right hM_sq (by norm_num)
        _ = ε / 8 := by ring
    linarith
  have hT₃₄ : ‖T₃ - T₄‖ < ε / 4 := by
    have hT₃_eq : T₃ = c_α * charFun ((ProbabilityTheory.binomial N (p N)).map (Z_std N))
        (ξ * β N) := by
      dsimp only [T₃]
      rw [hbin_cf_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hT₃_eq, show c_α * charFun ((ProbabilityTheory.binomial N (p N)).map (Z_std N)) (ξ * β N) -
        T₄ = c_α * (charFun ((ProbabilityTheory.binomial N (p N)).map (Z_std N)) (ξ * β N) - c_β)
      by dsimp only [T₄]; ring, norm_mul]
    calc ‖c_α‖ * ‖charFun ((ProbabilityTheory.binomial N (p N)).map (Z_std N)) (ξ * β N) - c_β‖
        ≤ 1 * ‖charFun ((ProbabilityTheory.binomial N (p N)).map (Z_std N)) (ξ * β N) - c_β‖ :=
          mul_le_mul_of_nonneg_right hc_α_le (norm_nonneg _)
      _ = ‖charFun ((ProbabilityTheory.binomial N (p N)).map (Z_std N)) (ξ * β N) - c_β‖ :=
          one_mul _
      _ < ε / 4 := hbinN
  have htri13 : ‖T₁ - T₃‖ < ε / 2 :=
    (norm_sub_le_norm_sub_add_norm_sub T₁ T₂ T₃).trans_lt (by linarith)
  have htri14 : ‖T₁ - T₄‖ < 3 * ε / 4 :=
    (norm_sub_le_norm_sub_add_norm_sub T₁ T₃ T₄).trans_lt (by linarith)
  rw [Complex.dist_eq]
  calc ‖charFun ((setBer((Set.univ : Set (Fin N)), p N)).map Y) ξ -
          Complex.exp (-((ξ ^ 2 / 2 : ℝ) : ℂ))‖
      = ‖T₁ - T₄‖ := by rw [hcf_eq]; dsimp only [T₁, T₄]; rw [hc_prod]
    _ < 3 * ε / 4 := htri14
    _ < ε := by linarith

end MainCLT

/-! ### 5. Joint Non-Vacuity Witness for `thm:pworldclt` -/

section Witness

/-- **Joint non-vacuity witness for `bernoulliDev_clt`**: the irregular $3$-term arithmetic
progression hypergraph `apHypergraph 3` on `Fin N` with `k = 3`, `r = 2`, `C = 96`, and constant
probability `p N = 1 / 3` satisfies all hypotheses and the Gaussian CLT conclusion of
`bernoulliDev_clt`, with strictly positive asymptotic degree variance. -/
theorem bernoulliDev_clt_nonvacuous_witness :
    ∃ (H : ∀ N : ℕ, WeightedUniformHypergraph 3 (Fin N)) (p : ℕ → unitInterval),
      (∀ᶠ N : ℕ in atTop, 0 < (H N).degreeVariance) ∧
      (∀ᶠ N : ℕ in atTop, (H N).maxSetDegree 2 ≤ (96 : ℝ)) ∧
      (∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * 2 - 2) / (96 : ℝ) ≤ (H N).degreeVariance) ∧
      (∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ)) ∧
      (∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c) ∧
      ((fun N : ℕ ↦ (Real.log N / N) ^ (((2 : ℝ) - 1) / ((3 : ℝ) - 1))) =o[atTop]
        fun N ↦ (p N : ℝ)) ∧
      TendstoInDistribution
        (fun (N : ℕ) (B : Set (Fin N)) ↦
          (H N).bernoulliDev (p N) B /
            (Real.sqrt (1 - (p N : ℝ)) * (p N : ℝ) ^ ((3 : ℝ) - 1 / 2) *
              Real.sqrt ((H N).avgDegree ^ 2 + (H N).degreeVariance) * Real.sqrt N))
        atTop (id : ℝ → ℝ) (fun N ↦ setBer((Set.univ : Set (Fin N)), p N)) (gaussianReal 0 1) := by
  let H : ∀ N : ℕ, WeightedUniformHypergraph 3 (Fin N) := apHypergraph 3
  let p : ℕ → unitInterval := fun _ ↦ ⟨1 / 3, by norm_num, by norm_num⟩
  have hmax : ∀ᶠ N : ℕ in atTop, (H N).maxSetDegree 2 ≤ (96 : ℝ) :=
    Eventually.of_forall fun N ↦ (apHypergraph_maxSetDegree_two_le (by norm_num : 2 ≤ 3) N).trans
      (by norm_num)
  have hvar : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (2 * 2 - 2) / (96 : ℝ) ≤ (H N).degreeVariance := by
    have hdiv := degreeVariance_apHypergraph_div_tendsto (k := 3) (by norm_num)
    rw [thetaAP_three] at hdiv
    filter_upwards [eventually_ge_atTop 1,
      hdiv.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hN1 hge
    have hN_pos : (0 : ℝ) < N := by positivity
    have hden_pos : 0 < (1 / 48 : ℝ) * (N : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos] at hge
    simpa only [Nat.reduceMul, Nat.reduceSub, pow_two] using
      (show (N : ℝ) ^ 2 / 96 ≤ (H N).degreeVariance by nlinarith)
  have hvar_pos : ∀ᶠ N : ℕ in atTop, 0 < (H N).degreeVariance := by
    filter_upwards [eventually_ge_atTop 1, hvar] with N hN1 hN
    have hN_pos : (0 : ℝ) < N := by positivity
    exact lt_of_lt_of_le (by positivity) hN
  have hp_pos : ∀ᶠ N : ℕ in atTop, 0 < (p N : ℝ) :=
    Eventually.of_forall fun _ ↦ by dsimp only [p]; norm_num
  have hp_ub : ∃ c < (1 / 2 : ℝ), ∀ᶠ N : ℕ in atTop, (p N : ℝ) ≤ c :=
    ⟨1 / 3, by norm_num, Eventually.of_forall fun _ ↦ by dsimp only [p]; norm_num⟩
  have hp_lb : (fun N : ℕ ↦ (Real.log N / N) ^ (((2 : ℝ) - 1) / ((3 : ℝ) - 1))) =o[atTop]
      fun N ↦ (p N : ℝ) := by
    have hlog_div : Tendsto (fun N : ℕ ↦ Real.log N / N) atTop (𝓝 0) := by
      have ho := Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, id_def] using ho.tendsto_div_nhds_zero
    have hrpow : Tendsto (fun N : ℕ ↦ (Real.log N / N) ^ (((2 : ℝ) - 1) / ((3 : ℝ) - 1)))
        atTop (𝓝 0) := by
      have hexp : (((2 : ℝ) - 1) / ((3 : ℝ) - 1)) = 1 / 2 := by norm_num
      rw [hexp]
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        (hlog_div.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)))
    rw [Asymptotics.isLittleO_iff]
    intro δ hδ
    filter_upwards [hrpow.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < δ * (1 / 3)))]
      with N hN
    rw [Real.dist_eq, sub_zero] at hN
    dsimp only [p]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact hN.le
  have hclt := bernoulliDev_clt (k := 3) (r := 2) le_rfl (by norm_num) (C := 96)
    (by norm_num) H hmax hvar p hp_pos hp_ub hp_lb
  exact ⟨H, p, hvar_pos, hmax, hvar, hp_pos, hp_ub, hp_lb, hclt⟩

end Witness

end Papers.arxiv_2012_09280
