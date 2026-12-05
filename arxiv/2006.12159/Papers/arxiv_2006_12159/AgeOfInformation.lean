module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yida Wang, Shihao Yan, Weiwei Yang, Yueming
   Cai, "Covert Communications with Constrained Age of Information", arXiv:2006.12159 (v1),
   https://arxiv.org/abs/2006.12159. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Renewal.DefectiveRenewal.Kernel
public import PaperLib.Probability.Renewal.Reward.Basic
public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2006_12159.SystemModel
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Analysis of the Average Age of Information

This module formalizes Section III, Lemma 1 (Eqs. `(10)`–`(11)`),
Appendix A (Eq. `(27)`, `creation1.tex:420-431`), and Theorem 1 (Eqs. `(12)`–`(15)`,
`creation1.tex:203-225`) of Yida Wang, Shihao Yan, Weiwei Yang, and Yueming Cai,
*Covert Communications with Constrained Age of Information* (`arXiv:2006.12159v1`).

## Main declarations

- `Papers.arxiv_2006_12159.memLp_of_hasLaw_shiftedGeometric`,
  `Papers.arxiv_2006_12159.integral_of_hasLaw_shiftedGeometric`,
  `Papers.arxiv_2006_12159.variance_of_hasLaw_shiftedGeometric`,
  `Papers.arxiv_2006_12159.integral_sq_of_hasLaw_shiftedGeometric`: square-integrability, mean
  $1/p$, variance $(1-p)/p^2$, and second raw moment $(2-p)/p^2$ of a shifted geometric random
  variable $T = 1 + G$ with $G \sim \mathrm{Geom}(p)$ (`creation1.tex:430`).
- `Papers.arxiv_2006_12159.memLp_compoundRandomSum_shiftedGeometric`,
  `Papers.arxiv_2006_12159.integral_compoundRandomSum_shiftedGeometric`,
  `Papers.arxiv_2006_12159.integral_sq_compoundRandomSum_shiftedGeometric`,
  `Papers.arxiv_2006_12159.variance_compoundRandomSum_shiftedGeometric`: Lemma 1
  (Eqs. `(10)`–`(11)`) and Appendix A (Eq. `(27)`, `creation1.tex:420-431`), computing
  $\mathbb{E}[X_k] = 1/(pq)$ and $\mathbb{E}[X_k^2] = (2 - pq)/(pq)^2$ for a geometric compound
  sum of i.i.d. shifted geometric intervals.
- `Papers.arxiv_2006_12159.integral_aoiCycleArea_eq`,
  `Papers.arxiv_2006_12159.averageAoI_formula`,
  `Papers.arxiv_2006_12159.ae_tendsto_cumulativeAoI_div`,
  `Papers.arxiv_2006_12159.tendsto_integral_cumulativeAoI_div`,
  `Papers.arxiv_2006_12159.ae_tendsto_cumulativeAoI_div_shift_add_one`,
  `Papers.arxiv_2006_12159.tendsto_integral_cumulativeAoI_div_shift_add_one`: Theorem 1
  (Eqs. `(12)`–`(15)`), establishing the
  almost-sure and expected long-run average AoI $\overline{A} = 1/(pq)$ via renewal-reward
  sandwiching, including invariance under the initial $+1$ slot offset in $X_1$.
  Canonical infinite-product realizations are provided in `AoIInstantiation`.

## Source correspondence

- Sec. III, Lemma 1, Eqs. `(10)`–`(11)` and Appendix A Eq. `(27)`
  (`creation1.tex:189-195`, `420-431`): `memLp_of_hasLaw_shiftedGeometric`,
  `integral_of_hasLaw_shiftedGeometric`, `variance_of_hasLaw_shiftedGeometric`,
  `integral_sq_of_hasLaw_shiftedGeometric`, `memLp_compoundRandomSum_shiftedGeometric`,
  `integral_compoundRandomSum_shiftedGeometric`, `integral_sq_compoundRandomSum_shiftedGeometric`,
  `variance_compoundRandomSum_shiftedGeometric`.
- Sec. III, Theorem 1, Eqs. `(12)`, `(14)`, and `(15)` (`creation1.tex:203-225`):
  `integral_aoiCycleArea_eq`, `averageAoI_formula`, `ae_tendsto_cumulativeAoI_div`,
  `tendsto_integral_cumulativeAoI_div`, `ae_tendsto_cumulativeAoI_div_shift_add_one`,
  `tendsto_integral_cumulativeAoI_div_shift_add_one`.

## Implementation notes

In Eq. `(8)` (`creation1.tex:139`), the initial inter-decoding interval satisfies
$X_1 = \sum_{i=1}^{M_1} T_i + 1$ rather than $\sum_{i=1}^{M_1} T_i$ when $t'_0 = t_0 = 0$ and
$t'_1 - t_{M_1} = 1$. Both `ae_tendsto_cumulativeAoI_div_shift_add_one` and
`tendsto_integral_cumulativeAoI_div_shift_add_one` confirm that this single-slot initial offset
vanishes asymptotically, leaving $\overline{A} = 1/(pq)$ unchanged.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2006_12159

/-! ### Moments of Shifted Geometric Inter-Event Times -/

section ShiftedGeometric

/-- Pushing a `ℕ`-valued shifted geometric variable `U - 1 ~ geometricMeasure q` (`1 ≤ U`) forward
by `n ↦ (n : ℝ)` yields `HasLaw (fun ω ↦ (U ω : ℝ) - 1) ((geometricMeasure q).map Nat.cast) P`. -/
lemma hasLaw_sub_one_real_of_hasLaw_geometricMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : unitInterval} {U : Ω → ℕ} (hU_pos : ∀ ω, 1 ≤ U ω)
    (hU : HasLaw (fun ω ↦ U ω - 1) (geometricMeasure q) P) :
    HasLaw (fun ω ↦ (U ω : ℝ) - 1) ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) P := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) ((geometricMeasure q).map (Nat.cast : ℕ → ℝ))
      (geometricMeasure q) :=
    hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
  have hcomp := hcast.comp hU
  have heq : ((Nat.cast : ℕ → ℝ) ∘ fun ω ↦ U ω - 1) = fun ω ↦ (U ω : ℝ) - 1 := by
    funext ω
    rw [Function.comp_apply, Nat.cast_sub (hU_pos ω), Nat.cast_one]
  rwa [heq] at hcomp

/-- A shifted geometric random variable `T` (where `T - 1` has the real-cast geometric law with
nonzero parameter `p`) lies in `L²(P)`. -/
theorem memLp_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0) {T : Ω → ℝ}
    (hT : HasLaw (fun ω ↦ T ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P) :
    MemLp T 2 P := by
  have hnb : MemLp id 2 ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
    rw [geometricMeasure_eq_negativeBinomialMeasure_one p hp]
    exact memLp_id_map_cast_negativeBinomialMeasure 2
  have hsub : MemLp (fun ω ↦ T ω - 1) 2 P := hT.memLp hnb
  have heq : T = fun ω ↦ (T ω - 1) + 1 := by
    funext ω
    ring
  rw [heq]
  exact hsub.add (memLp_const 1)

/-- Almost surely, a shifted geometric random variable `T` satisfies `1 ≤ T ω`. -/
lemma ae_one_le_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : Ω → ℝ}
    (hT : HasLaw (fun ω ↦ T ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P) :
    ∀ᵐ ω ∂P, 1 ≤ T ω := by
  have hae : ∀ᵐ x ∂((geometricMeasure p).map (Nat.cast : ℕ → ℝ)), 0 ≤ x := by
    rw [ae_map_iff (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
      measurableSet_Ici]
    exact Eventually.of_forall fun n ↦ Nat.cast_nonneg n
  have hae' := (hT.ae_iff (p := fun x : ℝ ↦ 0 ≤ x) (by fun_prop)).2 hae
  filter_upwards [hae'] with ω hω
  linarith

/-- Almost surely, a shifted geometric random variable `T` is nonnegative. -/
lemma ae_nonneg_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : unitInterval} {T : Ω → ℝ}
    (hT : HasLaw (fun ω ↦ T ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P) :
    ∀ᵐ ω ∂P, 0 ≤ T ω := by
  filter_upwards [ae_one_le_of_hasLaw_shiftedGeometric hT] with ω hω
  linarith

/-- First moment of a shifted geometric random variable (`creation1.tex:430`):
$\mathbb{E}[T] = 1 / p$. -/
theorem integral_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0) {T : Ω → ℝ}
    (hT : HasLaw (fun ω ↦ T ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P) :
    ∫ ω, T ω ∂P = 1 / (p : ℝ) := by
  have hp_ne : (p : ℝ) ≠ 0 := fun h0 ↦ hp (Subtype.ext h0)
  have hint_sub : Integrable (fun ω ↦ T ω - 1) P :=
    (memLp_of_hasLaw_shiftedGeometric hp hT).integrable one_le_two |>.sub (integrable_const 1)
  have heq : T = fun ω ↦ (T ω - 1) + 1 := by
    funext ω
    ring
  rw [heq, integral_add hint_sub (integrable_const 1), integral_const, probReal_univ, one_smul,
    integral_of_hasLaw_map_cast_geometricMeasure hT]
  field_simp [hp_ne]
  ring

/-- Variance of a shifted geometric random variable: $\mathrm{Var}(T) = (1 - p) / p^2$. -/
theorem variance_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} {T : Ω → ℝ}
    (hT : HasLaw (fun ω ↦ T ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P) :
    variance T P = (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  have hae : AEStronglyMeasurable (fun ω ↦ T ω - 1) P := hT.aemeasurable.aestronglyMeasurable
  have heq : T = fun ω ↦ (T ω - 1) + 1 := by
    funext ω
    ring
  rw [heq, variance_add_const hae 1, variance_of_hasLaw_map_cast_geometricMeasure hT]

/-- Second raw moment of a shifted geometric random variable (`creation1.tex:430`):
$\mathbb{E}[T^2] = (2 - p) / p^2$. -/
theorem integral_sq_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0) {T : Ω → ℝ}
    (hT : HasLaw (fun ω ↦ T ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P) :
    ∫ ω, T ω ^ 2 ∂P = (2 - (p : ℝ)) / (p : ℝ) ^ 2 := by
  have hp_ne : (p : ℝ) ≠ 0 := fun h0 ↦ hp (Subtype.ext h0)
  have hLp : MemLp T 2 P := memLp_of_hasLaw_shiftedGeometric hp hT
  have hvar := variance_eq_sub hLp
  rw [variance_of_hasLaw_shiftedGeometric hT, integral_of_hasLaw_shiftedGeometric hp hT] at hvar
  have hsq : ∫ ω, T ω ^ 2 ∂P = (1 - (p : ℝ)) / (p : ℝ) ^ 2 + (1 / (p : ℝ)) ^ 2 := by
    linarith [show (∫ ω, (T ^ 2) ω ∂P) = ∫ ω, T ω ^ 2 ∂P from rfl]
  rw [hsq]
  field_simp [hp_ne]
  ring

end ShiftedGeometric

/-! ### Lemma 1 and Appendix A: Compound Geometric Sum Moments -/

section Lemma1

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcongr : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω
      rw [Finset.sum_insert ha]
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcongr : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω
      rw [Finset.sum_insert ha]
    rw [hcongr, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Variance of a finite sum of `n` pairwise independent identically distributed shifted geometric
random variables: $\mathrm{Var}(\sum_{i < n} T_i) = n (1 - p) / p^2$. -/
private lemma variance_sum_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0) {T : ℕ → Ω → ℝ}
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_law : ∀ i, HasLaw (fun ω ↦ T i ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (n : ℕ) :
    variance (fun ω ↦ ∑ i ∈ Finset.range n, T i ω) P = (n : ℝ) * ((1 - (p : ℝ)) / (p : ℝ) ^ 2) := by
  have hLp : ∀ i, MemLp (T i) 2 P := fun i ↦ memLp_of_hasLaw_shiftedGeometric hp (hT_law i)
  have hsum_fn : (fun ω ↦ ∑ i ∈ Finset.range n, T i ω) = ∑ i ∈ Finset.range n, T i := by
    funext ω
    simp
  rw [hsum_fn, variance_sum' fun i _ ↦ hLp i]
  have hdiag : ∀ i ∈ Finset.range n,
      ∑ j ∈ Finset.range n, cov[T i, T j; P] = (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · rw [covariance_self (hLp i).aemeasurable, variance_of_hasLaw_shiftedGeometric (hT_law i)]
    · intro j _ hji
      exact (hT_indep hji.symm).covariance_eq_zero (hLp i) (hLp j)
    · intro hnot
      exact absurd hi hnot
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Second raw moment of a finite sum of `n` pairwise independent shifted geometric random
variables: $\mathbb{E}[(\sum_{i < n} T_i)^2] = n (1 - p) / p^2 + (n / p)^2$. -/
private lemma integral_sq_sum_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : unitInterval} (hp : p ≠ 0) {T : ℕ → Ω → ℝ}
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_law : ∀ i, HasLaw (fun ω ↦ T i ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (n : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range n, T i ω) ^ 2 ∂P =
      (n : ℝ) * ((1 - (p : ℝ)) / (p : ℝ) ^ 2) + ((n : ℝ) * (1 / (p : ℝ))) ^ 2 := by
  have hLp_i : ∀ i, MemLp (T i) 2 P := fun i ↦ memLp_of_hasLaw_shiftedGeometric hp (hT_law i)
  have hsum_fn : (fun ω ↦ ∑ i ∈ Finset.range n, T i ω) = ∑ i ∈ Finset.range n, T i := by
    funext ω
    simp
  have hLp_sum : MemLp (fun ω ↦ ∑ i ∈ Finset.range n, T i ω) 2 P := by
    rw [hsum_fn]
    exact memLp_finsetSum' (Finset.range n) fun i _ ↦ hLp_i i
  have hint_sum : ∫ ω, ∑ i ∈ Finset.range n, T i ω ∂P = (n : ℝ) * (1 / (p : ℝ)) := by
    rw [integral_finset_sum_fun (Finset.range n) fun i _ ↦ (hLp_i i).integrable one_le_two]
    simp_rw [integral_of_hasLaw_shiftedGeometric hp (hT_law _)]
    simp
  have hvar := variance_eq_sub hLp_sum
  rw [variance_sum_shiftedGeometric hp hT_indep hT_law n, hint_sum] at hvar
  have hsq : ∫ ω, (∑ i ∈ Finset.range n, T i ω) ^ 2 ∂P =
      (n : ℝ) * ((1 - (p : ℝ)) / (p : ℝ) ^ 2) + ((n : ℝ) * (1 / (p : ℝ))) ^ 2 := by
    linarith [show (∫ ω, ((fun ω' ↦ ∑ i ∈ Finset.range n, T i ω') ^ 2) ω ∂P) =
      ∫ ω, (∑ i ∈ Finset.range n, T i ω) ^ 2 ∂P from rfl]
  exact hsq

/-- Measurability of `compoundRandomSum T U` when `U` and every `T i` are measurable. -/
private lemma measurable_compoundRandomSum {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hT : ∀ i, Measurable (T i)) {U : Ω → ℕ} (hU : Measurable U) :
    Measurable (compoundRandomSum T U) := by
  intro s hs
  have hpre : (compoundRandomSum T U) ⁻¹' s =
      ⋃ n : ℕ, ({ω | U ω = n} ∩ ((fun ω ↦ ∑ i ∈ Finset.range n, T i ω) ⁻¹' s)) := by
    ext ω
    simp only [mem_preimage, compoundRandomSum_apply, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨U ω, rfl, h⟩, fun ⟨_, hn, h⟩ ↦ hn ▸ h⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.inter (hU (measurableSet_singleton n)) ?_
  exact (Finset.measurable_sum (Finset.range n) fun i _ ↦ hT i) hs

/-- Factorization of the `ℝ≥0∞`-valued restricted integral of `ENNReal.ofReal (g ω)` on
`{ω | U ω = n}` when `U : Ω → ℕ` and `g : Ω → ℝ` are independent. -/
private lemma setLIntegral_ofReal_eq_mul_lintegral_ofReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℕ} {g : Ω → ℝ}
    (hU : Measurable U) (hg : Measurable g) (hind : IndepFun U g P) (n : ℕ) :
    ∫⁻ ω in {ω | U ω = n}, ENNReal.ofReal (g ω) ∂P =
      P {ω | U ω = n} * ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := by
  have hmeas_set : MeasurableSet {ω | U ω = n} := hU (measurableSet_singleton n)
  rw [← lintegral_indicator hmeas_set]
  let φ₁ : ℕ → ℝ≥0∞ := ({n} : Set ℕ).indicator 1
  let φ₂ : ℝ → ℝ≥0∞ := ENNReal.ofReal
  have hφ₁ : Measurable φ₁ := measurable_const.indicator (measurableSet_singleton n)
  have hφ₂ : Measurable φ₂ := ENNReal.measurable_ofReal
  have hprod_fn : {ω | U ω = n}.indicator (fun ω ↦ ENNReal.ofReal (g ω)) =
      fun ω ↦ φ₁ (U ω) * φ₂ (g ω) := by
    funext ω
    by_cases hUn : U ω = n <;> simp [φ₁, φ₂, hUn]
  have hpair : Measurable fun ω ↦ (U ω, g ω) := hU.prodMk hg
  have hmap : P.map (fun ω ↦ (U ω, g ω)) = (P.map U).prod (P.map g) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hg.aemeasurable).1 hind
  rw [hprod_fn]
  calc ∫⁻ ω, φ₁ (U ω) * φ₂ (g ω) ∂P
      = ∫⁻ z : ℕ × ℝ, φ₁ z.1 * φ₂ z.2 ∂P.map (fun ω ↦ (U ω, g ω)) :=
        (lintegral_map ((hφ₁.comp measurable_fst).mul (hφ₂.comp measurable_snd)) hpair).symm
    _ = ∫⁻ z : ℕ × ℝ, φ₁ z.1 * φ₂ z.2 ∂((P.map U).prod (P.map g)) := by rw [hmap]
    _ = (∫⁻ k, φ₁ k ∂P.map U) * (∫⁻ y, φ₂ y ∂P.map g) :=
        lintegral_prod_mul hφ₁.aemeasurable hφ₂.aemeasurable
    _ = P {ω | U ω = n} * ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := by
        rw [lintegral_indicator_one (measurableSet_singleton n),
          Measure.map_apply hU (measurableSet_singleton n), lintegral_map hφ₂ hg]
        rfl

/-- Total-probability decomposition of `∫⁻ ω, ENNReal.ofReal (g (U ω - 1) ω) ∂P` over the countable
partition `{ω | U ω = n + 1}` for a shifted geometric count `U ≥ 1` independent of `g`. -/
private lemma lintegral_ofReal_apply_shiftedCount_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {q : unitInterval} (hq : q ≠ 0) {U : Ω → ℕ}
    (hU_meas : Measurable U) (hU_pos : ∀ ω, 1 ≤ U ω)
    (hU_law : HasLaw (fun ω ↦ U ω - 1) (geometricMeasure q) P)
    {g : ℕ → Ω → ℝ} (hg_meas : ∀ n, Measurable (g n))
    (hg_ind : ∀ n, IndepFun U (g n) P)
    (hg_int : ∀ n, Integrable (g n) P)
    (hg_nonneg : ∀ n, 0 ≤ᵐ[P] g n)
    {c : ℕ → ℝ} (hc_eq : ∀ n, ∫ ω, g n ω ∂P = c n) (hc_nonneg : ∀ n, 0 ≤ c n)
    (hc_int : Integrable c (geometricMeasure q)) :
    ∫⁻ ω, ENNReal.ofReal (g (U ω - 1) ω) ∂P = ENNReal.ofReal (∫ n, c n ∂geometricMeasure q) := by
  have huniv : (univ : Set Ω) = ⋃ n : ℕ, {ω | U ω = n + 1} := by
    ext ω
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    exact ⟨U ω - 1, (Nat.sub_add_cancel (hU_pos ω)).symm⟩
  have hdisj : Pairwise fun m n : ℕ ↦ Disjoint {ω | U ω = m + 1} {ω | U ω = n + 1} := by
    intro m n hmn
    rw [disjoint_left]
    intro ω hm hn
    exact hmn (Nat.succ.inj (hm.symm.trans hn))
  have hmeas_part : ∀ n : ℕ, MeasurableSet {ω | U ω = n + 1} :=
    fun n ↦ hU_meas (measurableSet_singleton (n + 1))
  rw [← setLIntegral_univ, huniv, lintegral_iUnion hmeas_part hdisj]
  have hterm : ∀ n : ℕ,
      ∫⁻ ω in {ω | U ω = n + 1}, ENNReal.ofReal (g (U ω - 1) ω) ∂P =
        ENNReal.ofReal (((1 - (q : ℝ)) ^ n * (q : ℝ)) * c n) := by
    intro n
    have hcongr : ∫⁻ ω in {ω | U ω = n + 1}, ENNReal.ofReal (g (U ω - 1) ω) ∂P =
        ∫⁻ ω in {ω | U ω = n + 1}, ENNReal.ofReal (g n ω) ∂P := by
      refine setLIntegral_congr_fun (hmeas_part n) fun ω hω ↦ ?_
      rw [mem_ofPred_eq] at hω
      simp [hω]
    rw [hcongr, setLIntegral_ofReal_eq_mul_lintegral_ofReal hU_meas (hg_meas n) (hg_ind n) (n + 1)]
    have hset_eq : {ω | U ω = n + 1} = {ω | U ω - 1 = n} := by
      ext ω
      simp only [mem_ofPred_eq]
      have h1 := hU_pos ω
      omega
    have hprob : P {ω | U ω = n + 1} = ENNReal.ofReal ((1 - (q : ℝ)) ^ n * (q : ℝ)) := by
      rw [hset_eq, hU_law.measure_eq (measurableSet_singleton n)]
      change (geometricMeasure q) {n} = ENNReal.ofReal ((1 - (q : ℝ)) ^ n * (q : ℝ))
      rw [geometricMeasure_singleton hq n]
    rw [hprob, ← ofReal_integral_eq_lintegral_ofReal (hg_int n) (hg_nonneg n), hc_eq n,
      ← ENNReal.ofReal_mul (geometricMeasure_nonneg q n)]
  simp_rw [hterm]
  have hsum := hasSum_integral_geometricMeasure hq hc_int
  simp only [smul_eq_mul] at hsum
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ mul_nonneg (geometricMeasure_nonneg q n) (hc_nonneg n)) hsum.summable, hsum.tsum_eq]

/-- Integrability of `n ↦ ((n + 1 : ℕ) : ℝ)` and `n ↦ ((n + 1 : ℕ) : ℝ) ^ 2` against
`geometricMeasure q` for `q ≠ 0`. -/
private lemma integrable_succ_and_sq_geometricMeasure {q : unitInterval} (hq : q ≠ 0) :
    Integrable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) (geometricMeasure q) ∧
      Integrable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2) (geometricMeasure q) := by
  have hlaw : HasLaw (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) - 1)
      ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) (geometricMeasure q) := by
    have heq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) - 1) = (Nat.cast : ℕ → ℝ) := by
      funext n
      push_cast
      ring
    rw [heq]
    exact hasLaw_map (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable
  have hLp : MemLp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) 2 (geometricMeasure q) :=
    memLp_of_hasLaw_shiftedGeometric hq hlaw
  exact ⟨hLp.integrable one_le_two, (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp⟩

/-- **Lemma 1 (Second-Moment Square-Integrability)** (`creation1.tex:189-195`, Appendix A
`creation1.tex:420-431`): for a shifted geometric count $U \ge 1$ ($U - 1 \sim \mathrm{Geom}(q)$)
independent of pairwise independent shifted geometric intervals $T_i$ ($T_i - 1 \sim
\mathrm{Geom}(p)$), the compound random sum $X = \sum_{i=0}^{U-1} T_i$ lies in $L^2(P)$ and has
second raw moment $\mathbb{E}[X^2] = (2 - pq)/(pq)^2$. -/
theorem memLp_and_integral_sq_compoundRandomSum_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : unitInterval} (hp : p ≠ 0) (hq : q ≠ 0)
    {U : Ω → ℕ} (hU_meas : Measurable U) (hU_pos : ∀ ω, 1 ≤ U ω)
    (hU_law : HasLaw (fun ω ↦ U ω - 1) (geometricMeasure q) P)
    {T : ℕ → Ω → ℝ} (hT_meas : ∀ i, Measurable (T i))
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_law : ∀ i, HasLaw (fun ω ↦ T i ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hUT_indep : IndepFun U (fun ω i ↦ T i ω) P) :
    MemLp (compoundRandomSum T U) 2 P ∧
      ∫ ω, (compoundRandomSum T U ω) ^ 2 ∂P =
        (2 - (p : ℝ) * (q : ℝ)) / ((p : ℝ) * (q : ℝ)) ^ 2 := by
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hq_pos : 0 < (q : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hq)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hU_real_law : HasLaw (fun ω ↦ (U ω : ℝ) - 1)
      ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) P :=
    hasLaw_sub_one_real_of_hasLaw_geometricMeasure hU_pos hU_law
  have hU_int : ∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ∂geometricMeasure q = 1 / (q : ℝ) := by
    have h1 := integral_of_hasLaw_shiftedGeometric hq hU_real_law
    have hcomp := hU_law.integral_comp (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) (by fun_prop)
    have hfun : ((fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) ∘ fun ω ↦ U ω - 1) =
        fun ω ↦ (U ω : ℝ) := by
      funext ω
      simp only [Function.comp_apply]
      norm_cast
      rw [Nat.sub_add_cancel (hU_pos ω)]
    rw [hfun] at hcomp
    linarith
  have hU_sq : ∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 ∂geometricMeasure q =
      (2 - (q : ℝ)) / (q : ℝ) ^ 2 := by
    have h2 := integral_sq_of_hasLaw_shiftedGeometric hq hU_real_law
    have hcomp := hU_law.integral_comp (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2) (by fun_prop)
    have hfun : ((fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2) ∘ fun ω ↦ U ω - 1) =
        fun ω ↦ (U ω : ℝ) ^ 2 := by
      funext ω
      simp only [Function.comp_apply]
      norm_cast
      rw [Nat.sub_add_cancel (hU_pos ω)]
    rw [hfun] at hcomp
    linarith
  let g : ℕ → Ω → ℝ := fun n ω ↦ (∑ i ∈ Finset.range (n + 1), T i ω) ^ 2
  let c : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) * ((1 - (p : ℝ)) / (p : ℝ) ^ 2) +
      ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / (p : ℝ)) ^ 2
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    (Finset.measurable_sum (Finset.range (n + 1)) fun i _ ↦ hT_meas i).pow_const 2
  have hg_ind : ∀ n, IndepFun U (g n) P := by
    intro n
    let ψ : (ℕ → ℝ) → ℝ := fun f ↦ (∑ i ∈ Finset.range (n + 1), f i) ^ 2
    have hψ : Measurable ψ :=
      (Finset.measurable_sum (Finset.range (n + 1)) fun i _ ↦ measurable_pi_apply i).pow_const 2
    exact hUT_indep.comp measurable_id hψ
  have hg_int : ∀ n, Integrable (g n) P := by
    intro n
    have hLp_s : MemLp (fun ω ↦ ∑ i ∈ Finset.range (n + 1), T i ω) 2 P := by
      have hfn : (fun ω ↦ ∑ i ∈ Finset.range (n + 1), T i ω) =
          ∑ i ∈ Finset.range (n + 1), T i := by
        funext ω
        simp
      rw [hfn]
      exact memLp_finsetSum' (Finset.range (n + 1)) fun i _ ↦
        memLp_of_hasLaw_shiftedGeometric hp (hT_law i)
    exact (memLp_two_iff_integrable_sq hLp_s.aestronglyMeasurable).1 hLp_s
  have hg_nonneg : ∀ n, 0 ≤ᵐ[P] g n := fun _ ↦ Eventually.of_forall fun ω ↦ sq_nonneg _
  have hc_eq : ∀ n, ∫ ω, g n ω ∂P = c n := by
    intro n
    rw [integral_sq_sum_shiftedGeometric hp hT_indep hT_law (n + 1)]
    dsimp only [c]
    ring
  have hc_nonneg : ∀ n, 0 ≤ c n := by
    intro n
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
    dsimp only [c]
    positivity
  obtain ⟨hgeom1, hgeom2⟩ := integrable_succ_and_sq_geometricMeasure hq
  have hc_int : Integrable c (geometricMeasure q) :=
    (hgeom1.mul_const _).add (hgeom2.mul_const _)
  have hcomp_eq : ∀ ω, g (U ω - 1) ω = (compoundRandomSum T U ω) ^ 2 := fun ω ↦ by
    simp [g, compoundRandomSum_apply, Nat.sub_add_cancel (hU_pos ω)]
  have hlint := lintegral_ofReal_apply_shiftedCount_eq hq hU_meas hU_pos hU_law
    hg_meas hg_ind hg_int hg_nonneg hc_eq hc_nonneg hc_int
  simp_rw [hcomp_eq] at hlint
  have hmeas_sum : Measurable (compoundRandomSum T U) :=
    measurable_compoundRandomSum hT_meas hU_meas
  have hint_sq : Integrable (fun ω ↦ (compoundRandomSum T U ω) ^ 2) P := by
    rw [← lintegral_ofReal_ne_top_iff_integrable (hmeas_sum.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ sq_nonneg _), hlint]
    exact ENNReal.ofReal_ne_top
  have hLp : MemLp (compoundRandomSum T U) 2 P :=
    (memLp_two_iff_integrable_sq hmeas_sum.aestronglyMeasurable).2 hint_sq
  have hc_integral : ∫ n : ℕ, c n ∂geometricMeasure q =
      (2 - (p : ℝ) * (q : ℝ)) / ((p : ℝ) * (q : ℝ)) ^ 2 := by
    dsimp only [c]
    rw [integral_add (hgeom1.mul_const _) (hgeom2.mul_const _), integral_mul_const,
      integral_mul_const, hU_int, hU_sq]
    field_simp [hp_ne, hq_ne]
    ring
  refine ⟨hLp, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg _)
    (hmeas_sum.pow_const 2).aestronglyMeasurable, hlint, hc_integral,
    ENNReal.toReal_ofReal (by
      have hnum : 0 ≤ 2 - (p : ℝ) * (q : ℝ) := by nlinarith [p.2.1, p.2.2, q.2.1, q.2.2]
      positivity)]

/-- **Lemma 1 (Square-Integrability)** (`creation1.tex:189-195`): the compound geometric sum
$X_k = \sum_{i=0}^{U-1} T_i$ lies in $L^2(P)$. -/
theorem memLp_compoundRandomSum_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : unitInterval} (hp : p ≠ 0) (hq : q ≠ 0) {U : Ω → ℕ}
    (hU_meas : Measurable U) (hU_pos : ∀ ω, 1 ≤ U ω)
    (hU_law : HasLaw (fun ω ↦ U ω - 1) (geometricMeasure q) P)
    {T : ℕ → Ω → ℝ} (hT_meas : ∀ i, Measurable (T i))
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_law : ∀ i, HasLaw (fun ω ↦ T i ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hUT_indep : IndepFun U (fun ω i ↦ T i ω) P) :
    MemLp (compoundRandomSum T U) 2 P :=
  (memLp_and_integral_sq_compoundRandomSum_shiftedGeometric hp hq hU_meas hU_pos hU_law
    hT_meas hT_indep hT_law hUT_indep).1

/-- **Lemma 1, Second Moment** (Eq. `(11)`, Appendix A Eq. `(27)`,
`creation1.tex:194`, `420-431`): $\mathbb{E}[X_k^2] = (2 - pq)/(pq)^2$. -/
theorem integral_sq_compoundRandomSum_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p q : unitInterval} (hp : p ≠ 0) (hq : q ≠ 0)
    {U : Ω → ℕ} (hU_meas : Measurable U) (hU_pos : ∀ ω, 1 ≤ U ω)
    (hU_law : HasLaw (fun ω ↦ U ω - 1) (geometricMeasure q) P)
    {T : ℕ → Ω → ℝ} (hT_meas : ∀ i, Measurable (T i))
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_law : ∀ i, HasLaw (fun ω ↦ T i ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hUT_indep : IndepFun U (fun ω i ↦ T i ω) P) :
    ∫ ω, (compoundRandomSum T U ω) ^ 2 ∂P = (2 - (p : ℝ) * (q : ℝ)) / ((p : ℝ) * (q : ℝ)) ^ 2 :=
  (memLp_and_integral_sq_compoundRandomSum_shiftedGeometric hp hq hU_meas hU_pos hU_law
    hT_meas hT_indep hT_law hUT_indep).2

/-- **Lemma 1, First Moment** (Eq. `(10)`, Appendix A Eq. `(27)`,
`creation1.tex:191`, `422-430`): $\mathbb{E}[X_k] = 1/(pq)$. -/
theorem integral_compoundRandomSum_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : unitInterval} (hp : p ≠ 0) (hq : q ≠ 0) {U : Ω → ℕ}
    (hU_meas : Measurable U) (hU_pos : ∀ ω, 1 ≤ U ω)
    (hU_law : HasLaw (fun ω ↦ U ω - 1) (geometricMeasure q) P)
    {T : ℕ → Ω → ℝ} (hT_meas : ∀ i, Measurable (T i))
    (hT_law : ∀ i, HasLaw (fun ω ↦ T i ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hUT_indep : IndepFun U (fun ω i ↦ T i ω) P) :
    ∫ ω, compoundRandomSum T U ω ∂P = 1 / ((p : ℝ) * (q : ℝ)) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hq_pos : 0 < (q : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hq)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
  have hU_real_law : HasLaw (fun ω ↦ (U ω : ℝ) - 1)
      ((geometricMeasure q).map (Nat.cast : ℕ → ℝ)) P :=
    hasLaw_sub_one_real_of_hasLaw_geometricMeasure hU_pos hU_law
  have hU_int : ∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ∂geometricMeasure q = 1 / (q : ℝ) := by
    have h1 := integral_of_hasLaw_shiftedGeometric hq hU_real_law
    have hcomp := hU_law.integral_comp (f := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) (by fun_prop)
    have hfun : ((fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) ∘ fun ω ↦ U ω - 1) =
        fun ω ↦ (U ω : ℝ) := by
      funext ω
      simp only [Function.comp_apply]
      norm_cast
      rw [Nat.sub_add_cancel (hU_pos ω)]
    rw [hfun] at hcomp
    linarith
  let g : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ Finset.range (n + 1), T i ω
  let c : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * (1 / (p : ℝ))
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦
    Finset.measurable_sum (Finset.range (n + 1)) fun i _ ↦ hT_meas i
  have hg_ind : ∀ n, IndepFun U (g n) P := by
    intro n
    let ψ : (ℕ → ℝ) → ℝ := fun f ↦ ∑ i ∈ Finset.range (n + 1), f i
    have hψ : Measurable ψ :=
      Finset.measurable_sum (Finset.range (n + 1)) fun i _ ↦ measurable_pi_apply i
    exact hUT_indep.comp measurable_id hψ
  have hg_int : ∀ n, Integrable (g n) P := fun n ↦
    integrable_finset_sum_fun (Finset.range (n + 1)) fun i _ ↦
      (memLp_of_hasLaw_shiftedGeometric hp (hT_law i)).integrable one_le_two
  have hg_nonneg : ∀ n, 0 ≤ᵐ[P] g n := by
    intro n
    have hall : ∀ᵐ ω ∂P, ∀ i, 0 ≤ T i ω :=
      ae_all_iff.2 fun i ↦ ae_nonneg_of_hasLaw_shiftedGeometric (hT_law i)
    filter_upwards [hall] with ω hω
    exact Finset.sum_nonneg fun i _ ↦ hω i
  have hc_eq : ∀ n, ∫ ω, g n ω ∂P = c n := by
    intro n
    dsimp only [g, c]
    rw [integral_finset_sum_fun (Finset.range (n + 1)) fun i _ ↦
      (memLp_of_hasLaw_shiftedGeometric hp (hT_law i)).integrable one_le_two]
    simp_rw [integral_of_hasLaw_shiftedGeometric hp (hT_law _)]
    simp
  have hc_nonneg : ∀ n, 0 ≤ c n := fun n ↦ mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hc_int : Integrable c (geometricMeasure q) :=
    (integrable_succ_and_sq_geometricMeasure hq).1.mul_const _
  have hcomp_eq : ∀ ω, g (U ω - 1) ω = compoundRandomSum T U ω := fun ω ↦ by
    simp [g, compoundRandomSum_apply, Nat.sub_add_cancel (hU_pos ω)]
  have hlint := lintegral_ofReal_apply_shiftedCount_eq hq hU_meas hU_pos hU_law
    hg_meas hg_ind hg_int hg_nonneg hc_eq hc_nonneg hc_int
  simp_rw [hcomp_eq] at hlint
  have hsum_nonneg : 0 ≤ᵐ[P] compoundRandomSum T U := by
    have hall : ∀ᵐ ω ∂P, ∀ i, 0 ≤ T i ω :=
      ae_all_iff.2 fun i ↦ ae_nonneg_of_hasLaw_shiftedGeometric (hT_law i)
    filter_upwards [hall] with ω hω
    rw [compoundRandomSum_apply]
    exact Finset.sum_nonneg fun i _ ↦ hω i
  have hmeas_sum : Measurable (compoundRandomSum T U) :=
    measurable_compoundRandomSum hT_meas hU_meas
  have hc_integral : ∫ n : ℕ, c n ∂geometricMeasure q = 1 / ((p : ℝ) * (q : ℝ)) := by
    dsimp only [c]
    rw [integral_mul_const, hU_int]
    field_simp [hp_ne, hq_ne]
  rw [integral_eq_lintegral_of_nonneg_ae hsum_nonneg hmeas_sum.aestronglyMeasurable, hlint,
    hc_integral, ENNReal.toReal_ofReal (by positivity)]

/-- Variance of the compound geometric sum $X_k$: $\mathrm{Var}(X_k) = (1 - pq)/(pq)^2$. -/
theorem variance_compoundRandomSum_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : unitInterval} (hp : p ≠ 0) (hq : q ≠ 0) {U : Ω → ℕ}
    (hU_meas : Measurable U) (hU_pos : ∀ ω, 1 ≤ U ω)
    (hU_law : HasLaw (fun ω ↦ U ω - 1) (geometricMeasure q) P)
    {T : ℕ → Ω → ℝ} (hT_meas : ∀ i, Measurable (T i))
    (hT_indep : Pairwise fun i j ↦ IndepFun (T i) (T j) P)
    (hT_law : ∀ i, HasLaw (fun ω ↦ T i ω - 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) P)
    (hUT_indep : IndepFun U (fun ω i ↦ T i ω) P) :
    variance (compoundRandomSum T U) P = (1 - (p : ℝ) * (q : ℝ)) / ((p : ℝ) * (q : ℝ)) ^ 2 := by
  have hp_ne : (p : ℝ) ≠ 0 := fun h0 ↦ hp (Subtype.ext h0)
  have hq_ne : (q : ℝ) ≠ 0 := fun h0 ↦ hq (Subtype.ext h0)
  have hLp := memLp_compoundRandomSum_shiftedGeometric hp hq hU_meas hU_pos hU_law
    hT_meas hT_indep hT_law hUT_indep
  rw [variance_eq_sub hLp]
  change ∫ ω, (compoundRandomSum T U ω) ^ 2 ∂P - (∫ ω, compoundRandomSum T U ω ∂P) ^ 2 = _
  rw [integral_sq_compoundRandomSum_shiftedGeometric hp hq hU_meas hU_pos hU_law
    hT_meas hT_indep hT_law hUT_indep,
    integral_compoundRandomSum_shiftedGeometric hp hq hU_meas hU_pos hU_law
    hT_meas hT_law hUT_indep]
  field_simp [hp_ne, hq_ne]
  ring

end Lemma1

/-! ### Theorem 1: Long-Run Average Age of Information -/

section Theorem1

/-- Expected polygon area per renewal cycle (Eq. `(14)`, `creation1.tex:214`):
$\mathbb{E}[Q_k] = (\mathbb{E}[X_k^2] + \mathbb{E}[X_k]) / 2$. -/
theorem integral_aoiCycleArea_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX2 : Integrable (fun ω ↦ X ω ^ 2) P) (hX : Integrable X P) :
    ∫ ω, aoiCycleArea (X ω) ∂P = ((∫ ω, X ω ^ 2 ∂P) + ∫ ω, X ω ∂P) / 2 := by
  simp_rw [aoiCycleArea_def, div_eq_mul_inv]
  rw [integral_mul_const, integral_add hX2 hX]

/-- Expected cycle area for a shifted geometric duration with parameter $r \ne 0$. -/
theorem integral_aoiCycleArea_of_hasLaw_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : unitInterval} (hr : r ≠ 0) {X : Ω → ℝ}
    (hX : HasLaw (fun ω ↦ X ω - 1) ((geometricMeasure r).map (Nat.cast : ℕ → ℝ)) P) :
    ∫ ω, aoiCycleArea (X ω) ∂P = ((2 - (r : ℝ)) / (r : ℝ) ^ 2 + 1 / (r : ℝ)) / 2 := by
  have hLp : MemLp X 2 P := memLp_of_hasLaw_shiftedGeometric hr hX
  rw [integral_aoiCycleArea_eq ((memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp)
    (hLp.integrable one_le_two),
    integral_sq_of_hasLaw_shiftedGeometric hr hX, integral_of_hasLaw_shiftedGeometric hr hX]

/-- Algebraic simplification in Theorem 1 (Eq. `(15)`, `creation1.tex:224`):
$\frac{(2 - r)/r^2}{2 (1/r)} + \frac{1}{2} = \frac{1}{r}$. -/
theorem averageAoI_formula {r : ℝ} (hr : r ≠ 0) :
    ((2 - r) / r ^ 2) / (2 * (1 / r)) + 1 / 2 = 1 / r := by
  field_simp [hr]
  ring

/-- Product-parameter form of `averageAoI_formula` for $r = p q$
(Eq. `(15)`, `creation1.tex:224`). -/
theorem averageAoI_formula_mul {p q : unitInterval} (hp : p ≠ 0) (hq : q ≠ 0) :
    ((2 - (p : ℝ) * (q : ℝ)) / ((p : ℝ) * (q : ℝ)) ^ 2) /
        (2 * (1 / ((p : ℝ) * (q : ℝ)))) + 1 / 2 =
      1 / ((p : ℝ) * (q : ℝ)) := by
  have hp_ne : (p : ℝ) ≠ 0 := fun h0 ↦ hp (Subtype.ext h0)
  have hq_ne : (q : ℝ) ≠ 0 := fun h0 ↦ hq (Subtype.ext h0)
  exact averageAoI_formula (mul_ne_zero hp_ne hq_ne)

private lemma aoiCycleArea_nat_inj {a b : ℕ}
    (h : aoiCycleArea (a : ℝ) = aoiCycleArea (b : ℝ)) : a = b := by
  rw [aoiCycleArea_def, aoiCycleArea_def] at h
  have hdiff : ((a : ℝ) - (b : ℝ)) * ((a : ℝ) + (b : ℝ) + 1) = 0 := by linarith
  have hpos : (0 : ℝ) < (a : ℝ) + (b : ℝ) + 1 := by positivity
  have hab : (a : ℝ) = (b : ℝ) := sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right hpos.ne')
  exact Nat.cast_injective hab

private lemma decodingInterval_succ_eq {tDec : ℕ → ℕ} (hmono : StrictMono tDec) (h0 : tDec 0 = 0)
    (k : ℕ) :
    decodingInterval tDec (k + 1) = tDec (k + 1) - tDec k := by
  have hsum := sum_instantAoI_cycle hmono h0 k
  have hle : tDec k < tDec (k + 1) := hmono (Nat.lt_succ_self k)
  have hcongr : (∑ s ∈ Finset.Icc (tDec k + 1) (tDec (k + 1)), (instantAoI tDec s : ℝ)) =
      ∑ s ∈ Finset.Icc (tDec k + 1) (tDec (k + 1)), ((s - tDec k : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_Icc] at hs
    rw [instantAoI_of_mem_Ioc hmono h0 (by omega) hs.2]
  set d : ℕ := tDec (k + 1) - tDec k
  have hreindex : (∑ s ∈ Finset.Icc (tDec k + 1) (tDec (k + 1)), (s - tDec k : ℕ)) =
      ∑ j ∈ Finset.Icc 1 d, j := by
    refine Finset.sum_bij (fun s _ ↦ s - tDec k) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs ⊢
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      refine ⟨tDec k + j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  have hnat : ∑ j ∈ Finset.Icc 1 d, j = ∑ j ∈ Finset.range (d + 1), j := by
    have hsplit : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), zero_add]
  have htri := Finset.sum_range_id (d + 1)
  have hsum_nat : 2 * (∑ s ∈ Finset.Icc (tDec k + 1) (tDec (k + 1)), (s - tDec k : ℕ)) =
      d * (d + 1) := by
    rw [hreindex, hnat, htri]
    simp only [Nat.add_sub_cancel]
    have heven : 2 ∣ (d + 1) * d := Nat.even_mul_pred_self (d + 1) |>.two_dvd
    have := Nat.mul_div_cancel' heven
    linarith [mul_comm (d + 1) d]
  have hcast : (2 : ℝ) * ∑ s ∈ Finset.Icc (tDec k + 1) (tDec (k + 1)), ((s - tDec k : ℕ) : ℝ) =
      (d : ℝ) * ((d : ℝ) + 1) := by
    exact_mod_cast hsum_nat
  have harea : aoiCycleArea (decodingInterval tDec (k + 1) : ℝ) = aoiCycleArea (d : ℝ) := by
    rw [← hsum, hcongr, aoiCycleArea_def]
    linarith
  exact aoiCycleArea_nat_inj harea

/-- Measurability of `cumulativeAoI (tDec ·) m` when `tDec · j` is measurable for every `j`. -/
private lemma measurable_cumulativeAoI {Ω : Type*} [MeasurableSpace Ω] {tDec : Ω → ℕ → ℕ}
    (htDec : ∀ j, Measurable fun ω ↦ tDec ω j) (m : ℕ) :
    Measurable fun ω ↦ (cumulativeAoI (tDec ω) m : ℝ) := by
  refine (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp ?_
  simp_rw [cumulativeAoI_def, instantAoI_def, lastDecodingTime_def]
  refine Finset.measurable_sum (Finset.Icc 1 m) fun s _ ↦ measurable_const.sub ?_
  have hsup : ∀ k : ℕ, Measurable fun ω ↦
      ((Finset.range k).filter (fun j ↦ tDec ω j < s)).sup (fun j ↦ tDec ω j) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (fun ω ↦
          ((Finset.range (k + 1)).filter (fun j ↦ tDec ω j < s)).sup (fun j ↦ tDec ω j)) =
          fun ω ↦ if tDec ω k < s then
            max (((Finset.range k).filter (fun j ↦ tDec ω j < s)).sup (fun j ↦ tDec ω j))
              (tDec ω k)
          else ((Finset.range k).filter (fun j ↦ tDec ω j < s)).sup (fun j ↦ tDec ω j) := by
        funext ω
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hk
        · rw [Finset.sup_insert, sup_comm]
        · rfl
      rw [hstep]
      exact Measurable.ite (measurableSet_lt (htDec k) measurable_const)
        (ih.max (htDec k)) ih
  exact hsup (s + 1)

/-- Measurability of `tDec ω j` when `tDec ω 0 = 0`, `tDec ω` is strictly increasing, and each
interval `X k ω = decodingInterval (tDec ω) (k + 1)` is measurable. -/
private lemma measurable_tDec_of_decodingInterval {Ω : Type*} [MeasurableSpace Ω]
    {tDec : Ω → ℕ → ℕ} (hmono : ∀ ω, StrictMono (tDec ω)) (h0 : ∀ ω, tDec ω 0 = 0)
    {X : ℕ → Ω → ℝ≥0} (hX_meas : ∀ k, Measurable (X k))
    (hX : ∀ k ω, (X k ω : ℝ) = (decodingInterval (tDec ω) (k + 1) : ℝ)) (j : ℕ) :
    Measurable fun ω ↦ tDec ω j := by
  induction j with
  | zero =>
    simp [h0]
  | succ k ih =>
    have hstep : (fun ω ↦ tDec ω (k + 1)) =
        fun ω ↦ tDec ω k + decodingInterval (tDec ω) (k + 1) := by
      funext ω
      have hle : tDec ω k ≤ tDec ω (k + 1) := (hmono ω).monotone (Nat.le_succ k)
      rw [decodingInterval_succ_eq (hmono ω) (h0 ω) k]
      omega
    have hX_nat : Measurable fun ω ↦ decodingInterval (tDec ω) (k + 1) := by
      have hcast : ((Nat.cast : ℕ → ℝ) ∘ fun ω ↦ decodingInterval (tDec ω) (k + 1)) =
          fun ω ↦ (X k ω : ℝ) := by
        funext ω
        exact (hX k ω).symm
      exact MeasurableEmbedding.natCast.measurable_comp_iff.1
        (hcast ▸ (hX_meas k).coe_nnreal_real)
    rw [hstep]
    exact ih.add hX_nat

/-- Cycle-reward measurability, mutual independence, identical distribution, non-degeneracy, and
integrability induced by i.i.d. shifted geometric inter-decoding intervals. -/
private lemma renewalReward_hypotheses_of_shiftedGeometric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {pq : unitInterval} (hpq : pq ≠ 0)
    {X : ℕ → Ω → ℝ≥0} (hX_meas : ∀ k, Measurable (X k)) (hindepX : iIndepFun X P)
    (hidX : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX0 : HasLaw (fun ω ↦ (X 0 ω : ℝ) - 1) ((geometricMeasure pq).map (Nat.cast : ℕ → ℝ)) P) :
    let R : ℕ → Ω → ℝ := fun k ω ↦ aoiCycleArea (X k ω : ℝ)
    (∀ k, Measurable (R k)) ∧
      iIndepFun (fun k ω ↦ (X k ω, R k ω)) P ∧
      (∀ k, IdentDistrib (R k) (R 0) P P) ∧
      P {ω | X 0 ω = 0} < 1 ∧
      Integrable (fun ω ↦ (X 0 ω : ℝ)) P ∧
      Integrable (R 0) P ∧
      (∀ k ω, 0 ≤ R k ω) ∧
      (∫ ω, R 0 ω ∂P) / (∫ ω, (X 0 ω : ℝ) ∂P) = 1 / ((pq : ℝ)) := by
  intro R
  have hpq_ne : (pq : ℝ) ≠ 0 := fun h0 ↦ hpq (Subtype.ext h0)
  have harea_meas : Measurable aoiCycleArea := by
    rw [funext aoiCycleArea_def]
    fun_prop
  have hR_meas : ∀ k, Measurable (R k) := fun k ↦
    harea_meas.comp (measurable_coe_nnreal_real.comp (hX_meas k))
  have hindep : iIndepFun (fun k ω ↦ (X k ω, R k ω)) P :=
    hindepX.comp (fun _ x ↦ (x, aoiCycleArea (x : ℝ))) fun _ ↦
      measurable_id.prodMk (harea_meas.comp measurable_coe_nnreal_real)
  have hidR : ∀ k, IdentDistrib (R k) (R 0) P P := fun k ↦
    (hidX k).comp (harea_meas.comp measurable_coe_nnreal_real)
  have hLpX0 : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P := memLp_of_hasLaw_shiftedGeometric hpq hX0
  have hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P := hLpX0.integrable one_le_two
  have hzero : P {ω | X 0 ω = 0} < 1 := by
    have hae : ∀ᵐ ω ∂P, 1 ≤ (X 0 ω : ℝ) := ae_one_le_of_hasLaw_shiftedGeometric hX0
    have hnull : P {ω | X 0 ω = 0} = 0 := by
      refine measure_mono_null (t := {ω | ¬ (1 ≤ (X 0 ω : ℝ))}) (fun ω hω hle ↦ ?_) (ae_iff.1 hae)
      have hx0 : X 0 ω = 0 := hω
      simp only [hx0, NNReal.coe_zero] at hle
      linarith
    rw [hnull]
    exact zero_lt_one
  have hintR : Integrable (R 0) P := by
    have hfn : R 0 = fun ω ↦ ((X 0 ω : ℝ) ^ 2 + (X 0 ω : ℝ)) / 2 := by
      funext ω
      simp [R, aoiCycleArea_def]
    rw [hfn]
    exact (((memLp_two_iff_integrable_sq hLpX0.aestronglyMeasurable).1 hLpX0).add hintX).div_const 2
  have hnonnegR : ∀ k ω, 0 ≤ R k ω := fun k ω ↦ aoiCycleArea_nonneg (X k ω).coe_nonneg
  have hratio : (∫ ω, R 0 ω ∂P) / (∫ ω, (X 0 ω : ℝ) ∂P) = 1 / (pq : ℝ) := by
    dsimp only [R]
    rw [integral_aoiCycleArea_of_hasLaw_shiftedGeometric hpq hX0,
      integral_of_hasLaw_shiftedGeometric hpq hX0]
    have halg : (((2 - (pq : ℝ)) / (pq : ℝ) ^ 2 + 1 / (pq : ℝ)) / 2) / (1 / (pq : ℝ)) =
        ((2 - (pq : ℝ)) / (pq : ℝ) ^ 2) / (2 * (1 / (pq : ℝ))) + 1 / 2 := by
      field_simp [hpq_ne]
    rw [halg, averageAoI_formula hpq_ne]
  exact ⟨hR_meas, hindep, hidR, hzero, hintX, hintR, hnonnegR, hratio⟩

/-- **Theorem 1 (Almost-Sure Convergence, Continuous Horizon)** (Eqs. `(12)`, `(15)`,
`creation1.tex:203-225`): for i.i.d. shifted geometric inter-decoding intervals with
parameter $pq \ne 0$, the time-average AoI converges almost surely to $1/(pq)$. -/
theorem ae_tendsto_cumulativeAoI_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {pq : unitInterval} (hpq : pq ≠ 0)
    (tDec : Ω → ℕ → ℕ) (hmono : ∀ ω, StrictMono (tDec ω)) (h0 : ∀ ω, tDec ω 0 = 0)
    (X : ℕ → Ω → ℝ≥0) (hX_meas : ∀ k, Measurable (X k))
    (hindepX : iIndepFun X P) (hidX : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX : ∀ k ω, (X k ω : ℝ) = (decodingInterval (tDec ω) (k + 1) : ℝ))
    (hX0 : HasLaw (fun ω ↦ (X 0 ω : ℝ) - 1) ((geometricMeasure pq).map (Nat.cast : ℕ → ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (cumulativeAoI (tDec ω) ⌊(t : ℝ)⌋₊ : ℝ) / (t : ℝ)) atTop
      (𝓝 (1 / (pq : ℝ))) := by
  obtain ⟨_, hindep, hidR, hzero, hintX, hintR, _, hratio⟩ :=
    renewalReward_hypotheses_of_shiftedGeometric hpq hX_meas hindepX hidX hX0
  let R : ℕ → Ω → ℝ := fun k ω ↦ aoiCycleArea (X k ω : ℝ)
  have hindepR : iIndepFun R P := hindep.comp (fun _ p ↦ p.2) fun _ ↦ measurable_snd
  have hsand : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      completedRenewalReward X R t ω ≤ (cumulativeAoI (tDec ω) ⌊(t : ℝ)⌋₊ : ℝ) ∧
        (cumulativeAoI (tDec ω) ⌊(t : ℝ)⌋₊ : ℝ) ≤ inclusiveRenewalReward X R t ω :=
    Eventually.of_forall fun ω t ↦
      completedRenewalReward_le_cumulativeAoI_le_inclusiveRenewalReward tDec hmono h0 X hX R
        (fun _ _ ↦ rfl) t ω
  have hlim := ae_tendsto_sandwiched_renewalReward_div (fun _ _ hij ↦ hindepX.indepFun hij)
    hidX hzero hintX (fun _ _ hij ↦ hindepR.indepFun hij) hidR hintR hsand
  rwa [hratio] at hlim

/-- **Theorem 1 (Almost-Sure Convergence, Discrete Slot Horizon)** (Eq. `(15)`,
`creation1.tex:203-225`): along integer time slots $n \to \infty$,
$\frac{1}{n} \sum_{s=1}^n A(s) \to 1/(pq)$ almost surely. -/
theorem ae_tendsto_cumulativeAoI_div_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {pq : unitInterval} (hpq : pq ≠ 0)
    (tDec : Ω → ℕ → ℕ) (hmono : ∀ ω, StrictMono (tDec ω)) (h0 : ∀ ω, tDec ω 0 = 0)
    (X : ℕ → Ω → ℝ≥0) (hX_meas : ∀ k, Measurable (X k))
    (hindepX : iIndepFun X P) (hidX : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX : ∀ k ω, (X k ω : ℝ) = (decodingInterval (tDec ω) (k + 1) : ℝ))
    (hX0 : HasLaw (fun ω ↦ (X 0 ω : ℝ) - 1) ((geometricMeasure pq).map (Nat.cast : ℕ → ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (cumulativeAoI (tDec ω) n : ℝ) / (n : ℝ)) atTop
      (𝓝 (1 / (pq : ℝ))) := by
  filter_upwards [ae_tendsto_cumulativeAoI_div hpq tDec hmono h0 X hX_meas hindepX hidX hX hX0]
    with ω hω
  have hcomp := hω.comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ≥0) atTop atTop)
  refine hcomp.congr fun n ↦ ?_
  simp

/-- **Theorem 1 (Convergence in Expectation, Continuous Horizon)** (Eqs. `(12)`, `(15)`,
`creation1.tex:203-225`): $\mathbb{E}[\sum_{s=1}^{\lfloor t \rfloor} A(s)] / t \to 1/(pq)$.
-/
theorem tendsto_integral_cumulativeAoI_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {pq : unitInterval} (hpq : pq ≠ 0)
    (tDec : Ω → ℕ → ℕ) (hmono : ∀ ω, StrictMono (tDec ω)) (h0 : ∀ ω, tDec ω 0 = 0)
    (X : ℕ → Ω → ℝ≥0) (hX_meas : ∀ k, Measurable (X k))
    (hindepX : iIndepFun X P) (hidX : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX : ∀ k ω, (X k ω : ℝ) = (decodingInterval (tDec ω) (k + 1) : ℝ))
    (hX0 : HasLaw (fun ω ↦ (X 0 ω : ℝ) - 1) ((geometricMeasure pq).map (Nat.cast : ℕ → ℝ)) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, (cumulativeAoI (tDec ω) ⌊(t : ℝ)⌋₊ : ℝ) ∂P) / (t : ℝ)) atTop
      (𝓝 (1 / (pq : ℝ))) := by
  obtain ⟨hR_meas, hindep, hidR, hzero, hintX, hintR, hnonnegR, hratio⟩ :=
    renewalReward_hypotheses_of_shiftedGeometric hpq hX_meas hindepX hidX hX0
  let R : ℕ → Ω → ℝ := fun k ω ↦ aoiCycleArea (X k ω : ℝ)
  have htDec_meas : ∀ j, Measurable fun ω ↦ tDec ω j :=
    measurable_tDec_of_decodingInterval hmono h0 hX_meas hX
  have hWm : ∀ t : ℝ≥0, AEStronglyMeasurable (fun ω ↦ (cumulativeAoI (tDec ω) ⌊(t : ℝ)⌋₊ : ℝ)) P :=
    fun t ↦ (measurable_cumulativeAoI htDec_meas ⌊(t : ℝ)⌋₊).aestronglyMeasurable
  have hsand : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      completedRenewalReward X R t ω ≤ (cumulativeAoI (tDec ω) ⌊(t : ℝ)⌋₊ : ℝ) ∧
        (cumulativeAoI (tDec ω) ⌊(t : ℝ)⌋₊ : ℝ) ≤ inclusiveRenewalReward X R t ω :=
    Eventually.of_forall fun ω t ↦
      completedRenewalReward_le_cumulativeAoI_le_inclusiveRenewalReward tDec hmono h0 X hX R
        (fun _ _ ↦ rfl) t ω
  have hlim := tendsto_integral_sandwiched_renewalReward_div hX_meas hR_meas hindep hidX hidR hzero
    hintX hintR hnonnegR hWm hsand
  rwa [hratio] at hlim

/-- **Theorem 1 (Convergence in Expectation, Discrete Slot Horizon)** (Eq. `(15)`,
`creation1.tex:203-225`): $\frac{1}{n} \mathbb{E}[\sum_{s=1}^n A(s)] \to 1/(pq)$
as $n \to \infty$. -/
theorem tendsto_integral_cumulativeAoI_div_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {pq : unitInterval} (hpq : pq ≠ 0)
    (tDec : Ω → ℕ → ℕ) (hmono : ∀ ω, StrictMono (tDec ω)) (h0 : ∀ ω, tDec ω 0 = 0)
    (X : ℕ → Ω → ℝ≥0) (hX_meas : ∀ k, Measurable (X k))
    (hindepX : iIndepFun X P) (hidX : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX : ∀ k ω, (X k ω : ℝ) = (decodingInterval (tDec ω) (k + 1) : ℝ))
    (hX0 : HasLaw (fun ω ↦ (X 0 ω : ℝ) - 1) ((geometricMeasure pq).map (Nat.cast : ℕ → ℝ)) P) :
    Tendsto (fun n : ℕ ↦ (∫ ω, (cumulativeAoI (tDec ω) n : ℝ) ∂P) / (n : ℝ)) atTop
      (𝓝 (1 / (pq : ℝ))) := by
  have hcomp :=
    (tendsto_integral_cumulativeAoI_div hpq tDec hmono h0 X hX_meas hindepX hidX hX hX0).comp
      (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ≥0) atTop atTop)
  refine hcomp.congr fun n ↦ ?_
  simp

/-! #### Invariance under the Initial `+1` Decoding Offset -/

/-- Pathwise sandwiching of the `+1`-shifted decoding schedule `tDec'` (`tDec' 0 = 0`,
`tDec' (k + 1) = tDec (k + 1) + 1`, matching
`SystemModel.decodingInterval_one_eq_sum_txInterval_add_one`): for every `t : ℝ≥0` with `1 ≤ t`
and `ω`, `completedRenewalReward X R (t - 1) ω ≤ cumulativeAoI (tDec' ω) ⌊t⌋₊ ≤
inclusiveRenewalReward X R t ω + (X 0 ω + 1)`. -/
theorem cumulativeAoI_shift_add_one_sandwiched {Ω : Type*} (tDec tDec' : Ω → ℕ → ℕ)
    (hmono : ∀ ω, StrictMono (tDec ω)) (h0 : ∀ ω, tDec ω 0 = 0)
    (h0' : ∀ ω, tDec' ω 0 = 0) (hshift : ∀ ω k, tDec' ω (k + 1) = tDec ω (k + 1) + 1)
    (X : ℕ → Ω → ℝ≥0) (hX : ∀ k ω, (X k ω : ℝ) = (decodingInterval (tDec ω) (k + 1) : ℝ))
    (R : ℕ → Ω → ℝ) (hR : ∀ k ω, R k ω = aoiCycleArea (X k ω : ℝ))
    {t : ℝ≥0} (ht : 1 ≤ t) (ω : Ω) :
    completedRenewalReward X R (t - 1) ω ≤ (cumulativeAoI (tDec' ω) ⌊(t : ℝ)⌋₊ : ℝ) ∧
      (cumulativeAoI (tDec' ω) ⌊(t : ℝ)⌋₊ : ℝ) ≤
        inclusiveRenewalReward X R t ω + ((X 0 ω : ℝ) + 1) := by
  have hmono' : StrictMono (tDec' ω) := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · omega
    · rw [h0' ω, hshift ω b]
      omega
    · omega
    · rw [hshift ω a, hshift ω b]
      exact Nat.add_lt_add_right (hmono ω hab) 1
  have htDec'_le : ∀ j, tDec' ω j ≤ tDec ω j + 1 := by
    intro j
    rcases j with _ | j
    · rw [h0 ω, h0' ω]
      omega
    · rw [hshift ω j]
  have harr : ∀ n : ℕ, (arrival X n ω : ℝ) = (tDec ω n : ℝ) := by
    intro n
    induction n with
    | zero => simp [h0 ω]
    | succ m ih =>
      rw [arrival_succ, NNReal.coe_add, ih, hX m ω]
      have hle : tDec ω m ≤ tDec ω (m + 1) := (hmono ω).monotone (Nat.le_succ m)
      have hnat : tDec ω m + decodingInterval (tDec ω) (m + 1) = tDec ω (m + 1) := by
        rw [decodingInterval_succ_eq (hmono ω) (h0 ω) m]
        omega
      exact_mod_cast hnat
  have hnonexp : Tendsto (fun n ↦ arrival X n ω) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    rw [harr n]
    exact_mod_cast (hmono ω).id_le n
  set k₁ := renewalCountNat X (t - 1) ω
  have hbounds₁ := (renewalCountNat_eq_iff hnonexp).1 (rfl : k₁ = _)
  have hlow_real : (tDec ω k₁ : ℝ) ≤ ((t - 1 : ℝ≥0) : ℝ) := by
    rw [← harr k₁]
    exact hbounds₁.1
  have hlow_nat : tDec' ω k₁ ≤ ⌊(t : ℝ)⌋₊ := by
    have hfl : ((tDec ω k₁ + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      rw [NNReal.coe_sub ht, NNReal.coe_one] at hlow_real
      linarith
    have h1 : tDec ω k₁ + 1 ≤ ⌊(t : ℝ)⌋₊ := Nat.le_floor hfl
    exact (htDec'_le k₁).trans h1
  have hmono_low : (cumulativeAoI (tDec' ω) (tDec' ω k₁) : ℝ) ≤
      (cumulativeAoI (tDec' ω) ⌊(t : ℝ)⌋₊ : ℝ) := by
    have hsub : cumulativeAoI (tDec' ω) (tDec' ω k₁) ≤ cumulativeAoI (tDec' ω) ⌊(t : ℝ)⌋₊ := by
      rw [cumulativeAoI_def, cumulativeAoI_def]
      exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hlow_nat)
    exact_mod_cast hsub
  have hlow_rew : completedRenewalReward X R (t - 1) ω ≤
      (cumulativeAoI (tDec' ω) (tDec' ω k₁) : ℝ) := by
    rw [cumulativeAoI_at_decoding_eq_sum_aoiCycleArea hmono' (h0' ω) k₁,
      completedRenewalReward_def]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [hR m ω, hX m ω, aoiCycleArea_def, aoiCycleArea_def]
    have hd_le : (decodingInterval (tDec ω) (m + 1) : ℝ) ≤
        (decodingInterval (tDec' ω) (m + 1) : ℝ) := by
      have hnat : decodingInterval (tDec ω) (m + 1) ≤ decodingInterval (tDec' ω) (m + 1) := by
        rw [decodingInterval_succ_eq (hmono ω) (h0 ω) m,
          decodingInterval_succ_eq hmono' (h0' ω) m]
        rcases m with _ | m
        · rw [h0 ω, h0' ω, hshift ω 0]
          omega
        · rw [hshift ω (m + 1), hshift ω m]
          omega
      exact_mod_cast hnat
    have ha_nonneg : 0 ≤ (decodingInterval (tDec ω) (m + 1) : ℝ) := Nat.cast_nonneg _
    nlinarith
  set k := renewalCountNat X t ω
  have hbounds := (renewalCountNat_eq_iff hnonexp).1 (rfl : k = _)
  have hhigh_real : (t : ℝ) < (tDec ω (k + 1) : ℝ) := by
    rw [← harr (k + 1)]
    exact_mod_cast hbounds.2
  have hhigh_nat : ⌊(t : ℝ)⌋₊ ≤ tDec' ω (k + 1) := by
    have hfl : (⌊(t : ℝ)⌋₊ : ℝ) < (tDec ω (k + 1) : ℝ) :=
      (Nat.floor_le t.coe_nonneg).trans_lt hhigh_real
    have h1 : ⌊(t : ℝ)⌋₊ ≤ tDec ω (k + 1) := (Nat.cast_lt.1 hfl).le
    rw [hshift ω k]
    omega
  have hmono_cum' : (cumulativeAoI (tDec' ω) ⌊(t : ℝ)⌋₊ : ℝ) ≤
      (cumulativeAoI (tDec' ω) (tDec' ω (k + 1)) : ℝ) := by
    have hsub : cumulativeAoI (tDec' ω) ⌊(t : ℝ)⌋₊ ≤ cumulativeAoI (tDec' ω) (tDec' ω (k + 1)) := by
      rw [cumulativeAoI_def, cumulativeAoI_def]
      exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hhigh_nat)
    exact_mod_cast hsub
  have harea_split : (cumulativeAoI (tDec' ω) (tDec' ω (k + 1)) : ℝ) =
      inclusiveRenewalReward X R t ω + ((X 0 ω : ℝ) + 1) := by
    rw [cumulativeAoI_at_decoding_eq_sum_aoiCycleArea hmono' (h0' ω) (k + 1),
      Finset.sum_range_succ', inclusiveRenewalReward_def, Finset.sum_range_succ']
    have h0_interval : (decodingInterval (tDec' ω) 1 : ℝ) = (X 0 ω : ℝ) + 1 := by
      have hd0 : decodingInterval (tDec ω) 1 = tDec ω 1 := by
        rw [decodingInterval_succ_eq (hmono ω) (h0 ω) 0, h0 ω, Nat.sub_zero]
      have hd0' : decodingInterval (tDec' ω) 1 = tDec ω 1 + 1 := by
        rw [decodingInterval_succ_eq hmono' (h0' ω) 0, h0' ω, hshift ω 0, Nat.sub_zero]
      have hx0 : (X 0 ω : ℝ) = (tDec ω 1 : ℝ) := by
        rw [hX 0 ω, hd0]
      rw [hd0', Nat.cast_add, Nat.cast_one, hx0]
    have h0_area : aoiCycleArea (decodingInterval (tDec' ω) 1 : ℝ) =
        R 0 ω + ((X 0 ω : ℝ) + 1) := by
      rw [h0_interval, hR 0 ω, aoiCycleArea_def, aoiCycleArea_def]
      ring
    have htail : ∀ m ∈ Finset.range k,
        aoiCycleArea (decodingInterval (tDec' ω) (m + 1 + 1) : ℝ) = R (m + 1) ω := by
      intro m _
      have hd : decodingInterval (tDec' ω) (m + 1 + 1) = decodingInterval (tDec ω) (m + 1 + 1) := by
        rw [decodingInterval_succ_eq hmono' (h0' ω) (m + 1),
          decodingInterval_succ_eq (hmono ω) (h0 ω) (m + 1), hshift ω (m + 1), hshift ω m]
        omega
      rw [hd, hR (m + 1) ω, hX (m + 1) ω]
    rw [h0_area, Finset.sum_congr rfl htail]
    ring
  exact ⟨hlow_rew.trans hmono_low, hmono_cum'.trans_eq harea_split⟩

private lemma tendsto_shift_sub_one_div {f : ℝ≥0 → ℝ} {c : ℝ}
    (hf : Tendsto (fun t : ℝ≥0 ↦ f t / (t : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ≥0 ↦ f (t - 1) / (t : ℝ)) atTop (𝓝 c) := by
  have ht_sub : Tendsto (fun t : ℝ≥0 ↦ t - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    refine fun b ↦ ⟨b + 1, fun t ht ↦ ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_sub (le_add_self.trans ht), NNReal.coe_one]
    have hb : (b : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hratio_sub : Tendsto (fun t : ℝ≥0 ↦ ((t - 1 : ℝ≥0) : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ≥0 ↦ (1 : ℝ) - (t : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hcoe
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast ht)
    rw [NNReal.coe_sub ht, NNReal.coe_one, sub_div, div_self ht_pos.ne', one_div]
  have hmul := (hf.comp ht_sub).mul hratio_sub
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ≥0)] with t ht
  have hsub_ne : ((t - 1 : ℝ≥0) : ℝ) ≠ 0 := by
    have ht1 : 1 ≤ t := (by norm_num : (1 : ℝ≥0) ≤ 2).trans ht
    rw [NNReal.coe_sub ht1, NNReal.coe_one]
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  exact div_mul_div_cancel₀ hsub_ne

/-- **Theorem 1 (Almost-Sure Invariance under the Initial `+1` Decoding Offset)**
(`creation1.tex:139`, `creation1.tex:224`): shifting all positive decoding epochs by `+1`
(`tDec' ω (k + 1) = tDec ω (k + 1) + 1`, `tDec' ω 0 = 0`) leaves the almost-sure long-run average
AoI equal to $1/(pq)$. -/
theorem ae_tendsto_cumulativeAoI_div_shift_add_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {pq : unitInterval} (hpq : pq ≠ 0)
    (tDec tDec' : Ω → ℕ → ℕ) (hmono : ∀ ω, StrictMono (tDec ω)) (h0 : ∀ ω, tDec ω 0 = 0)
    (h0' : ∀ ω, tDec' ω 0 = 0) (hshift : ∀ ω k, tDec' ω (k + 1) = tDec ω (k + 1) + 1)
    (X : ℕ → Ω → ℝ≥0) (hX_meas : ∀ k, Measurable (X k))
    (hindepX : iIndepFun X P) (hidX : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX : ∀ k ω, (X k ω : ℝ) = (decodingInterval (tDec ω) (k + 1) : ℝ))
    (hX0 : HasLaw (fun ω ↦ (X 0 ω : ℝ) - 1) ((geometricMeasure pq).map (Nat.cast : ℕ → ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (cumulativeAoI (tDec' ω) ⌊(t : ℝ)⌋₊ : ℝ) / (t : ℝ)) atTop
      (𝓝 (1 / (pq : ℝ))) := by
  obtain ⟨_, hindep, hidR, hzero, hintX, hintR, _, hratio⟩ :=
    renewalReward_hypotheses_of_shiftedGeometric hpq hX_meas hindepX hidX hX0
  let R : ℕ → Ω → ℝ := fun k ω ↦ aoiCycleArea (X k ω : ℝ)
  have hindepR : iIndepFun R P := hindep.comp (fun _ p ↦ p.2) fun _ ↦ measurable_snd
  have hcomp := ae_tendsto_completedRenewalReward_div (fun _ _ hij ↦ hindepX.indepFun hij)
    hidX hzero hintX (fun _ _ hij ↦ hindepR.indepFun hij) hidR hintR
  have hinc := ae_tendsto_inclusiveRenewalReward_div (fun _ _ hij ↦ hindepX.indepFun hij)
    hidX hzero hintX (fun _ _ hij ↦ hindepR.indepFun hij) hidR hintR
  rw [hratio] at hcomp hinc
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  filter_upwards [hcomp, hinc] with ω hlow hhigh
  have hlow' := tendsto_shift_sub_one_div hlow
  have hinv : Tendsto (fun t : ℝ≥0 ↦ ((X 0 ω : ℝ) + 1) / (t : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hcoe.const_mul ((X 0 ω : ℝ) + 1)
  have hhigh' : Tendsto (fun t : ℝ≥0 ↦
      inclusiveRenewalReward X R t ω / (t : ℝ) + ((X 0 ω : ℝ) + 1) / (t : ℝ))
      atTop (𝓝 (1 / (pq : ℝ))) := by
    simpa only [add_zero] using hhigh.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow' hhigh' ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have hs := cumulativeAoI_shift_add_one_sandwiched tDec tDec' hmono h0 h0' hshift X hX R
      (fun _ _ ↦ rfl) ht ω
    exact div_le_div_of_nonneg_right hs.1 t.coe_nonneg
  · filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have hs := cumulativeAoI_shift_add_one_sandwiched tDec tDec' hmono h0 h0' hshift X hX R
      (fun _ _ ↦ rfl) ht ω
    rw [← add_div]
    exact div_le_div_of_nonneg_right hs.2 t.coe_nonneg

/-- **Theorem 1 (Expected-Value Invariance under the Initial `+1` Decoding Offset)**
(`creation1.tex:139`, `creation1.tex:224`): shifting all positive decoding epochs by `+1` leaves the
expected long-run average AoI equal to $1/(pq)$. -/
theorem tendsto_integral_cumulativeAoI_div_shift_add_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {pq : unitInterval} (hpq : pq ≠ 0)
    (tDec tDec' : Ω → ℕ → ℕ) (hmono : ∀ ω, StrictMono (tDec ω)) (h0 : ∀ ω, tDec ω 0 = 0)
    (h0' : ∀ ω, tDec' ω 0 = 0) (hshift : ∀ ω k, tDec' ω (k + 1) = tDec ω (k + 1) + 1)
    (X : ℕ → Ω → ℝ≥0) (hX_meas : ∀ k, Measurable (X k))
    (hindepX : iIndepFun X P) (hidX : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hX : ∀ k ω, (X k ω : ℝ) = (decodingInterval (tDec ω) (k + 1) : ℝ))
    (hX0 : HasLaw (fun ω ↦ (X 0 ω : ℝ) - 1) ((geometricMeasure pq).map (Nat.cast : ℕ → ℝ)) P) :
    Tendsto (fun t : ℝ≥0 ↦ (∫ ω, (cumulativeAoI (tDec' ω) ⌊(t : ℝ)⌋₊ : ℝ) ∂P) / (t : ℝ)) atTop
      (𝓝 (1 / (pq : ℝ))) := by
  obtain ⟨hR_meas, hindep, hidR, hzero, hintX, hintR, hnonnegR, hratio⟩ :=
    renewalReward_hypotheses_of_shiftedGeometric hpq hX_meas hindepX hidX hX0
  let R : ℕ → Ω → ℝ := fun k ω ↦ aoiCycleArea (X k ω : ℝ)
  have htDec_meas : ∀ j, Measurable fun ω ↦ tDec ω j :=
    measurable_tDec_of_decodingInterval hmono h0 hX_meas hX
  have htDec'_meas : ∀ j, Measurable fun ω ↦ tDec' ω j := by
    intro j
    rcases j with _ | j
    · simp [h0']
    · simpa [hshift] using (htDec_meas (j + 1)).add_const 1
  have hcomp := tendsto_integral_completedRenewalReward_div hX_meas hR_meas hindep hidX hidR hzero
    hintX hintR hnonnegR
  have hinc := tendsto_integral_inclusiveRenewalReward_div hX_meas hR_meas hindep hidX hidR hzero
    hintX hintR hnonnegR
  rw [hratio] at hcomp hinc
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hcomp' := tendsto_shift_sub_one_div hcomp
  have hint_extra : Integrable (fun ω ↦ (X 0 ω : ℝ) + 1) P := hintX.add (integrable_const 1)
  have hinv : Tendsto (fun t : ℝ≥0 ↦ (∫ ω, ((X 0 ω : ℝ) + 1) ∂P) / (t : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hcoe.const_mul (∫ ω, ((X 0 ω : ℝ) + 1) ∂P)
  have hhigh' : Tendsto (fun t : ℝ≥0 ↦
      (∫ ω, inclusiveRenewalReward X R t ω ∂P) / (t : ℝ) +
        (∫ ω, ((X 0 ω : ℝ) + 1) ∂P) / (t : ℝ)) atTop (𝓝 (1 / (pq : ℝ))) := by
    simpa only [add_zero] using hinc.add hinv
  have hint_W : ∀ t : ℝ≥0, 1 ≤ t →
      Integrable (fun ω ↦ (cumulativeAoI (tDec' ω) ⌊(t : ℝ)⌋₊ : ℝ)) P := by
    intro t ht
    refine ((integrable_inclusiveRenewalReward hX_meas hR_meas hindep hidX hidR hzero hintR
      hnonnegR t).add hint_extra).mono'
      (measurable_cumulativeAoI htDec'_meas ⌊(t : ℝ)⌋₊).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (cumulativeAoI_shift_add_one_sandwiched tDec tDec' hmono h0 h0' hshift X hX R
      (fun _ _ ↦ rfl) ht ω).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcomp' hhigh' ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have hmono_int := integral_mono
      (integrable_completedRenewalReward hX_meas hR_meas hindep hidX hidR hzero hintR hnonnegR
        (t - 1)) (hint_W t ht)
      fun ω ↦ (cumulativeAoI_shift_add_one_sandwiched tDec tDec' hmono h0 h0' hshift X hX R
        (fun _ _ ↦ rfl) ht ω).1
    exact div_le_div_of_nonneg_right hmono_int t.coe_nonneg
  · filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
    have hmono_int := integral_mono (hint_W t ht)
      ((integrable_inclusiveRenewalReward hX_meas hR_meas hindep hidX hidR hzero hintR hnonnegR
        t).add hint_extra)
      fun ω ↦ (cumulativeAoI_shift_add_one_sandwiched tDec tDec' hmono h0 h0' hshift X hX R
        (fun _ _ ↦ rfl) ht ω).2
    have hadd_int :
        ∫ x, (inclusiveRenewalReward X R t + fun ω ↦ (X 0 ω : ℝ) + 1) x ∂P =
          (∫ ω, inclusiveRenewalReward X R t ω ∂P) + ∫ ω, ((X 0 ω : ℝ) + 1) ∂P :=
      integral_add
        (integrable_inclusiveRenewalReward hX_meas hR_meas hindep hidX hidR hzero hintR hnonnegR t)
        hint_extra
    rw [hadd_int] at hmono_int
    rw [← add_div]
    exact div_le_div_of_nonneg_right hmono_int t.coe_nonneg

end Theorem1

end Papers.arxiv_2006_12159
