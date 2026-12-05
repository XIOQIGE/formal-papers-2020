module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Zhou, Ness Shroff, Adam Wierman,
   "Asymptotically Optimal Load Balancing in Large-scale Heterogeneous Systems with Multiple
   Dispatchers", arXiv:2002.08908 (v1), https://arxiv.org/abs/2002.08908v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_08908.Defs
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exogenous Arrival and Heterogeneous Service System Model

Probabilistic foundations for exogenous arrivals and heterogeneous offered services in
`arXiv:2002.08908v1` (Section 2.1), proved under standard Lean axioms:

* Measure-theoretic and marginal bridges (`pmfPi_toMeasure`, `measurePreserving_eval_pmfPi`,
  `pmfPi_map_eval`) identifying finite product `PMF.pi` distributions with
  `MeasureTheory.Measure.pi`, together with shared finite-support witness `PMF` helpers
  (`pmf_le_toMeasure_real`, `coinPMF`, `finsetRealPMF`).
* `LoadBalancingSystem`: exogenous arrival distribution `arrLaw`, independent heterogeneous
  service laws `servLaw`, positive arrival probability Eq. (1), light-tailed exponential MGF
  bounds , polynomial moment / `MemLp` consequences, means, variances, and
  capacity slack `ε = μ_Σ - λ_Σ`.

## Main declarations

* `Papers.arxiv_2002_08908.pmfPi_toMeasure`, `measurePreserving_eval_pmfPi`, `pmfPi_map_eval`,
  `pmf_le_toMeasure_real`, `coinPMF`, `coinPMF_def`, `coinPMF_apply`, `coinPMF_map_mem_support`,
  `coinPMF_map_apply_true`, `integral_coinPMF_map`, `coinPMF_map_measureReal_singleton`,
  `finsetRealPMF`, `finsetRealPMF_def`, `finsetRealPMF_apply`, `finsetRealPMF_pos`,
  `integral_finsetRealPMF`.
* `Papers.arxiv_2002_08908.totalArrival`, `LoadBalancingSystem`,
  `LoadBalancingSystem.arrivalMean`, `totalArrivalMean`, `totalArrivalVar`, `serviceMean`,
  `totalServiceMean`, `minServiceMean`, `maxServiceMean`, `serviceVar`, `totalServiceVar`, `slack`,
  `variance_sum_servLaw_eq`.

## Source correspondence

In `model.tex` (`arXiv:2002.08908v1`):
* `model.tex:8-14` (Arrivals & Eq. (1)): `totalArrival`, `LoadBalancingSystem.arrivalMean`,
  `totalArrivalMean`, `totalArrivalVar`, `arrivalMean_pos`, `totalArrivalMean_eq_sum`.
* `model.tex:16` (Service & capacity slack): `LoadBalancingSystem.serviceMean`,
  `totalServiceMean`, `serviceVar`, `totalServiceVar`, `slack`, `variance_sum_servLaw_eq`.
* `model.tex:31-37`: `LoadBalancingSystem.integrable_pow_totalArrival`,
  `memLp_totalArrival_two`, `integrable_pow_serv`, `memLp_serv_two`.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2002_08908

/-! ### 1. Product `PMF` bridges, witness `PMF` helpers, and exponential moments -/

section ProductPMF

/-- The measure induced by `PMF.pi p` agrees with the product measure `Measure.pi` of the
coordinate measures `(p i).toMeasure`. -/
@[simp] theorem pmfPi_toMeasure {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, Countable (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (p : ∀ i, PMF (α i)) :
    (PMF.pi p).toMeasure = Measure.pi fun i ↦ (p i).toMeasure := by
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.pi_singleton,
    PMF.pi_apply]
  exact Finset.prod_congr rfl fun i _ ↦
    (PMF.toMeasure_apply_singleton (p i) (f i) (measurableSet_singleton _)).symm

/-- Coordinate evaluation `Function.eval i` preserves measure from `(PMF.pi p).toMeasure` to
`(p i).toMeasure`. -/
theorem measurePreserving_eval_pmfPi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, Countable (α i)]
    [∀ i, MeasurableSingletonClass (α i)] (p : ∀ i, PMF (α i)) (i : ι) :
    MeasurePreserving (Function.eval i) (PMF.pi p).toMeasure (p i).toMeasure := by
  rw [pmfPi_toMeasure]
  exact measurePreserving_eval (fun j ↦ (p j).toMeasure) i

/-- Marginalizing a finite product distribution `PMF.pi p` onto coordinate `i` yields `p i`. -/
@[simp] theorem pmfPi_map_eval {ι : Type*} [Fintype ι] {α : ι → Type*}
    (p : ∀ i, PMF (α i)) (i : ι) : (PMF.pi p).map (· i) = p i := by
  classical
  ext y
  let e := Equiv.piSplitAt i α
  have hpi (x : α i) (g : ∀ j : {j : ι // j ≠ i}, α j) :
      PMF.pi p (e.symm (x, g)) = p i x * PMF.pi (fun j : {j : ι // j ≠ i} ↦ p j.1) g := by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [e]
    · rw [Finset.prod_subtype (p := fun j : ι ↦ j ≠ i) (Finset.univ.erase i) (fun _ ↦ by simp)]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [e, j.2]
  rw [PMF.map_apply, ← e.symm.tsum_eq, _root_.tsum_prod']
  have hinner (x : α i) :
      (∑' g : ∀ j : {j : ι // j ≠ i}, α j,
        if y = e.symm (x, g) i then PMF.pi p (e.symm (x, g)) else 0) =
      if x = y then p i x else 0 := by
    have hev (g : ∀ j : {j : ι // j ≠ i}, α j) : e.symm (x, g) i = x := by simp [e]
    simp_rw [hev, hpi]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, ENNReal.tsum_mul_left]
      rw [(PMF.pi (fun j : {j : ι // j ≠ i} ↦ p j.1)).tsum_coe, mul_one]
    · simp [hxy, Ne.symm hxy]
  simp_rw [hinner, tsum_ite_eq]

/-- Point-mass lower bound `(p a).toReal ≤ p.toMeasure.real s` for any `a ∈ s`. -/
theorem pmf_le_toMeasure_real {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) {s : Set α} {a : α} (ha : a ∈ s) : (p a).toReal ≤ p.toMeasure.real s := by
  rw [Measure.real_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((PMF.toMeasure_apply_singleton p a (measurableSet_singleton a)).symm ▸
      measure_mono fun _ h ↦ h ▸ ha)

/-- Two-point Bernoulli `PMF Bool` assigning probability `q` to `true` and `1 - q` to `false`. -/
noncomputable def coinPMF (q : ℝ) (hq0 : 0 ≤ q := by norm_num) (hq1 : q ≤ 1 := by norm_num) :
    PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then q else 1 - q)) (by
    simp only [Fintype.sum_bool, reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one])

/-- Definitional expansion of `coinPMF`. -/
theorem coinPMF_def (q : ℝ) (hq0 : 0 ≤ q := by norm_num) (hq1 : q ≤ 1 := by norm_num) :
    coinPMF q hq0 hq1 =
      PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then q else 1 - q)) (by
        simp only [Fintype.sum_bool, reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel,
          ENNReal.ofReal_one]) := by
  rfl

/-- Pointwise probability evaluation of `coinPMF`. -/
@[simp, grind =] theorem coinPMF_apply (q : ℝ) (hq0 : 0 ≤ q := by norm_num)
    (hq1 : q ≤ 1 := by norm_num) (b : Bool) :
    coinPMF q hq0 hq1 b = ENNReal.ofReal (if b then q else 1 - q) := by
  simp [coinPMF_def]

/-- Every mapped point `f b` lies in the support of `(coinPMF q _ _).map f` when `0 < q < 1`. -/
theorem coinPMF_map_mem_support {α : Type*} {q : ℝ} (f : Bool → α) (b : Bool)
    (hq0 : 0 < q := by norm_num) (hq1 : q < 1 := by norm_num) :
    f b ∈ ((coinPMF q hq0.le hq1.le).map f).support :=
  (PMF.mem_support_map_iff _ _ _).mpr ⟨b, by
    rw [PMF.mem_support_iff]; cases b <;> simp <;> linarith, rfl⟩

/-- Probability of `f true` under `(coinPMF q _ _).map f` when `f true ≠ f false`. -/
theorem coinPMF_map_apply_true {α : Type*} {q : ℝ} {f : Bool → α} (hne : f true ≠ f false)
    (hq0 : 0 ≤ q := by norm_num) (hq1 : q ≤ 1 := by norm_num) :
    ((coinPMF q hq0 hq1).map f) (f true) = ENNReal.ofReal q := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp [hne]

/-- Integrability and exact expectation under `(coinPMF q _ _).map f`. -/
theorem integral_coinPMF_map {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (q : ℝ) (f : Bool → α) (g : α → ℝ)
    (hq0 : 0 ≤ q := by norm_num) (hq1 : q ≤ 1 := by norm_num) :
    Integrable g ((coinPMF q hq0 hq1).map f).toMeasure ∧
      (∫ x, g x ∂((coinPMF q hq0 hq1).map f).toMeasure) =
        q * g (f true) + (1 - q) * g (f false) := by
  rw [← PMF.toMeasure_map _ _ Measurable.of_discrete]
  have hint : Integrable (fun b : Bool ↦ g (f b)) (coinPMF q hq0 hq1).toMeasure := .of_finite
  refine ⟨(integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
    Measurable.of_discrete.aemeasurable).mpr hint, ?_⟩
  rw [integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, integral_fintype hint, Fintype.sum_bool]
  simp [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]

/-- Real singleton probability under `(coinPMF q _ _).map f`. -/
theorem coinPMF_map_measureReal_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (q : ℝ) (f : Bool → α) (y : α)
    (hq0 : 0 ≤ q := by norm_num) (hq1 : q ≤ 1 := by norm_num) :
    ((coinPMF q hq0 hq1).map f).toMeasure.real {y} =
      (if f true = y then q else 0) + (if f false = y then 1 - q else 0) := by
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [coinPMF_apply]
  rw [ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
  simp [eq_comm, apply_ite ENNReal.toReal, ENNReal.toReal_ofReal hq0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]

/-- Finite-support real-weighted `PMF α` on `s : Finset α` with nonnegative weights summing to
`1`. -/
noncomputable def finsetRealPMF {α : Type*} [DecidableEq α] (s : Finset α) (r : α → ℝ)
    (hr0 : ∀ x ∈ s, 0 ≤ r x) (hr1 : ∑ x ∈ s, r x = 1) : PMF α :=
  PMF.ofFinset (fun x ↦ if x ∈ s then ENNReal.ofReal (r x) else 0) s
    (by simp [Finset.sum_ite_mem, ← ENNReal.ofReal_sum_of_nonneg hr0, hr1])
    fun _ h ↦ by simp [h]

/-- Definitional expansion of `finsetRealPMF`. -/
theorem finsetRealPMF_def {α : Type*} [DecidableEq α] (s : Finset α) (r : α → ℝ)
    (hr0 : ∀ x ∈ s, 0 ≤ r x) (hr1 : ∑ x ∈ s, r x = 1) :
    finsetRealPMF s r hr0 hr1 =
      PMF.ofFinset (fun x ↦ if x ∈ s then ENNReal.ofReal (r x) else 0) s
        (by simp [Finset.sum_ite_mem, ← ENNReal.ofReal_sum_of_nonneg hr0, hr1])
        fun _ h ↦ by simp [h] := by
  rfl

/-- Pointwise probability evaluation of `finsetRealPMF`. -/
@[simp, grind =] theorem finsetRealPMF_apply {α : Type*} [DecidableEq α] (s : Finset α)
    (r : α → ℝ) (hr0 : ∀ x ∈ s, 0 ≤ r x) (hr1 : ∑ x ∈ s, r x = 1) (x : α) :
    finsetRealPMF s r hr0 hr1 x = if x ∈ s then ENNReal.ofReal (r x) else 0 := by
  simp [finsetRealPMF_def]

/-- Positivity of `finsetRealPMF` at any point `x ∈ s` with strictly positive weight `r x > 0`. -/
theorem finsetRealPMF_pos {α : Type*} [DecidableEq α] {s : Finset α} {r : α → ℝ}
    (hr0 : ∀ x ∈ s, 0 ≤ r x) (hr1 : ∑ x ∈ s, r x = 1) {x : α} (hx : x ∈ s) (hrx : 0 < r x) :
    0 < finsetRealPMF s r hr0 hr1 x := by
  simp [hx, hrx]

/-- Integrability and exact expectation of any real-valued function under `finsetRealPMF`. -/
theorem integral_finsetRealPMF {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [DecidableEq α] (s : Finset α) (r : α → ℝ) (hr0 : ∀ x ∈ s, 0 ≤ r x)
    (hr1 : ∑ x ∈ s, r x = 1) (f : α → ℝ) :
    Integrable f (finsetRealPMF s r hr0 hr1).toMeasure ∧
      (∫ x, f x ∂(finsetRealPMF s r hr0 hr1).toMeasure) = ∑ x ∈ s, r x * f x := by
  let μ := (finsetRealPMF s r hr0 hr1).toMeasure
  have hae : ∀ᵐ x ∂μ, x ∈ s := by
    rw [ae_iff, show {x | ¬ x ∈ s} = (s : Set α)ᶜ from rfl,
      PMF.toMeasure_apply _ MeasurableSet.of_discrete, tsum_eq_zero_iff]
    intro x
    simp only [Set.indicator_apply, Set.mem_compl_iff, Finset.mem_coe]
    split_ifs with hx
    · rfl
    · simp [hx]
  have hfg : f =ᵐ[μ] fun y ↦ ∑ x ∈ s, ({x} : Set α).indicator (fun _ ↦ f x) y := by
    refine hae.mono fun y hy ↦ ?_
    simp only [Set.indicator_apply, Set.mem_singleton_iff]
    rw [Finset.sum_eq_single y (fun x _ h ↦ by simp [Ne.symm h]) (fun h ↦ absurd hy h)]
    simp
  have hi : ∀ x ∈ s, Integrable (({x} : Set α).indicator fun _ ↦ f x) μ :=
    fun _ _ ↦ (integrable_const _).indicator MeasurableSet.of_discrete
  refine ⟨(integrable_finsetSum _ hi).congr hfg.symm, (integral_congr_ae hfg).trans ?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  simp [hx, ENNReal.toReal_ofReal (hr0 x hx)]


/-- Polynomial domination `x ^ r ≤ (r! / θ ^ r) * exp (θ * x)` for `θ > 0` and `x ≥ 0`. -/
private lemma pow_le_factorial_div_pow_mul_exp {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) (r : ℕ) :
    x ^ r ≤ (r.factorial : ℝ) / θ ^ r * Real.exp (θ * x) := by
  have hθr : 0 < θ ^ r := pow_pos hθ r
  have hexp := Real.pow_div_factorial_le_exp (θ * x) (mul_nonneg hθ.le hx) r
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))] at hexp
  rw [div_mul_eq_mul_div, le_div_iff₀ hθr, mul_comm (x ^ r)]
  linarith

/-- Any random variable `X ≥ 0` with integrable `exp (θ * X)` (`θ > 0`) has integrable `r`-th
moments for all `r : ℕ`, bounded by `(r! / θ ^ r) * ∫ exp (θ * X)`. -/
private lemma integrable_pow_of_exp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX_meas : AEMeasurable X μ) (hX0 : ∀ᵐ ω ∂μ, 0 ≤ X ω) {θ D : ℝ} (hθ : 0 < θ)
    (hexp : Integrable (fun ω ↦ Real.exp (θ * X ω)) μ)
    (hD : (∫ ω, Real.exp (θ * X ω) ∂μ) ≤ D) (r : ℕ) :
    Integrable (fun ω ↦ X ω ^ r) μ ∧
      (∫ ω, X ω ^ r ∂μ) ≤ (r.factorial : ℝ) / θ ^ r * D := by
  let c : ℝ := (r.factorial : ℝ) / θ ^ r
  have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) (pow_pos hθ r).le
  have hdom : Integrable (fun ω ↦ c * Real.exp (θ * X ω)) μ := hexp.const_mul c
  have hle : ∀ᵐ ω ∂μ, ‖X ω ^ r‖ ≤ c * Real.exp (θ * X ω) := by
    filter_upwards [hX0] with ω hω
    rw [Real.norm_of_nonneg (pow_nonneg hω r)]
    exact pow_le_factorial_div_pow_mul_exp hθ hω r
  have hint : Integrable (fun ω ↦ X ω ^ r) μ :=
    hdom.mono' (hX_meas.pow_const r).aestronglyMeasurable hle
  refine ⟨hint, ?_⟩
  calc (∫ ω, X ω ^ r ∂μ)
      ≤ ∫ ω, c * Real.exp (θ * X ω) ∂μ :=
        integral_mono_ae hint hdom (hX0.mono fun ω hω ↦ pow_le_factorial_div_pow_mul_exp hθ hω r)
    _ = c * ∫ ω, Real.exp (θ * X ω) ∂μ := integral_const_mul c _
    _ ≤ c * D := mul_le_mul_of_nonneg_left hD hc0

end ProductPMF

/-! ### 2. Exogenous arrival and heterogeneous service model (`model.tex:8-37`) -/

section SystemModel

/-- Aggregate exogenous arrivals `A_Σ = ∑ m, a m` across `M` dispatchers (`model.tex:8`). -/
def totalArrival {M : ℕ} (a : Fin M → ℕ) : ℕ := ∑ m : Fin M, a m
lemma totalArrival_def {M : ℕ} (a : Fin M → ℕ) : totalArrival a = ∑ m : Fin M, a m := by rfl

@[simp, grind =] lemma totalArrival_zero {M : ℕ} : totalArrival (0 : Fin M → ℕ) = 0 := by
  simp [totalArrival_def]

theorem totalArrival_cast {M : ℕ} (a : Fin M → ℕ) :
    (totalArrival a : ℝ) = ∑ m : Fin M, (a m : ℝ) := by simp [totalArrival_def]

theorem le_totalArrival {M : ℕ} (a : Fin M → ℕ) (m : Fin M) : a m ≤ totalArrival a :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)

/-- Discrete-time heterogeneous multi-dispatcher load-balancing system (`model.tex:8-37`). -/
structure LoadBalancingSystem (M N : ℕ) where
  /-- Joint per-slot exogenous arrival distribution `(A^1(t), …, A^M(t))`. -/
  arrLaw : PMF (Fin M → ℕ)
  /-- Per-server offered service distributions `S_n(t)` (independent across `n`). -/
  servLaw : Fin N → PMF ℕ
  /-- Positive probability of zero total exogenous arrivals (`model.tex:8`). -/
  hZeroArr : 0 < arrLaw 0
  /-- Uniform positive arrival probability lower bound `p_0 > 0` (`model.tex:10`, Eq. (1)). -/
  p₀ : ℝ
  hp₀ : 0 < p₀
  hArrPos : ∀ m : Fin M, p₀ ≤ arrLaw.toMeasure.real {a | 0 < a m}
  /-- Exponential light-tail exponent `θ₁ > 0` for total exogenous arrivals. -/
  θ₁ : ℝ
  /-- Exponential light-tail exponent `θ₂ > 0` for per-server offered service. -/
  θ₂ : ℝ
  /-- Exponential MGF upper bound `D₁` for total exogenous arrivals. -/
  D₁ : ℝ
  /-- Exponential MGF upper bound `D₂` for per-server offered service. -/
  D₂ : ℝ
  hθ₁ : 0 < θ₁
  hθ₂ : 0 < θ₂
  hLightArr : Integrable (fun a ↦ Real.exp (θ₁ * (totalArrival a : ℝ))) arrLaw.toMeasure ∧
    (∫ a, Real.exp (θ₁ * (totalArrival a : ℝ)) ∂arrLaw.toMeasure) ≤ D₁
  hLightServ : ∀ n : Fin N, Integrable (fun s : ℕ ↦ Real.exp (θ₂ * (s : ℝ)))
      (servLaw n).toMeasure ∧
    (∫ s, Real.exp (θ₂ * (s : ℝ)) ∂(servLaw n).toMeasure) ≤ D₂
  /-- Positive mean service rate `μ_n > 0` at every server `n`. -/
  hServMeanPos : ∀ n : Fin N, 0 < ∫ s : ℕ, (s : ℝ) ∂(servLaw n).toMeasure

namespace LoadBalancingSystem

variable {M N : ℕ} (sys : LoadBalancingSystem M N)

theorem one_le_D₁ : 1 ≤ sys.D₁ := by
  have h1 : (1 : ℝ) = ∫ _a, (1 : ℝ) ∂sys.arrLaw.toMeasure := by simp
  have hle : (∫ _a, (1 : ℝ) ∂sys.arrLaw.toMeasure) ≤
      ∫ a, Real.exp (sys.θ₁ * (totalArrival a : ℝ)) ∂sys.arrLaw.toMeasure :=
    integral_mono (integrable_const 1) sys.hLightArr.1 fun a ↦
      Real.one_le_exp (mul_nonneg sys.hθ₁.le (Nat.cast_nonneg _))
  linarith [sys.hLightArr.2]

theorem one_le_D₂ [NeZero N] : 1 ≤ sys.D₂ := by
  let n0 : Fin N := ⟨0, NeZero.pos N⟩
  have h1 : (1 : ℝ) = ∫ _s, (1 : ℝ) ∂(sys.servLaw n0).toMeasure := by simp
  have hle : (∫ _s, (1 : ℝ) ∂(sys.servLaw n0).toMeasure) ≤
      ∫ s, Real.exp (sys.θ₂ * (s : ℝ)) ∂(sys.servLaw n0).toMeasure :=
    integral_mono (integrable_const 1) (sys.hLightServ n0).1 fun s ↦
      Real.one_le_exp (mul_nonneg sys.hθ₂.le (Nat.cast_nonneg _))
  linarith [(sys.hLightServ n0).2]

theorem integrable_pow_totalArrival (r : ℕ) :
    Integrable (fun a ↦ (totalArrival a : ℝ) ^ r) sys.arrLaw.toMeasure ∧
      (∫ a, (totalArrival a : ℝ) ^ r ∂sys.arrLaw.toMeasure) ≤
        (r.factorial : ℝ) / sys.θ₁ ^ r * sys.D₁ :=
  integrable_pow_of_exp_bound Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) sys.hθ₁ sys.hLightArr.1 sys.hLightArr.2 r

theorem integrable_totalArrival :
    Integrable (fun a ↦ (totalArrival a : ℝ)) sys.arrLaw.toMeasure := by
  simpa using (sys.integrable_pow_totalArrival 1).1

theorem integrable_arrival (m : Fin M) :
    Integrable (fun a : Fin M → ℕ ↦ (a m : ℝ)) sys.arrLaw.toMeasure :=
  sys.integrable_totalArrival.mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun a ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (le_totalArrival a m))

theorem memLp_totalArrival_two :
    MemLp (fun a ↦ (totalArrival a : ℝ)) 2 sys.arrLaw.toMeasure := by
  rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
  exact (sys.integrable_pow_totalArrival 2).1

theorem integrable_pow_serv (n : Fin N) (r : ℕ) :
    Integrable (fun s : ℕ ↦ (s : ℝ) ^ r) (sys.servLaw n).toMeasure ∧
      (∫ s : ℕ, (s : ℝ) ^ r ∂(sys.servLaw n).toMeasure) ≤
        (r.factorial : ℝ) / sys.θ₂ ^ r * sys.D₂ :=
  integrable_pow_of_exp_bound Measurable.of_discrete.aemeasurable
    (ae_of_all _ fun _ ↦ Nat.cast_nonneg _) sys.hθ₂ (sys.hLightServ n).1 (sys.hLightServ n).2 r

theorem integrable_serv (n : Fin N) :
    Integrable (fun s : ℕ ↦ (s : ℝ)) (sys.servLaw n).toMeasure := by
  simpa using (sys.integrable_pow_serv n 1).1

theorem memLp_serv_two (n : Fin N) :
    MemLp (fun s : ℕ ↦ (s : ℝ)) 2 (sys.servLaw n).toMeasure := by
  rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
  exact (sys.integrable_pow_serv n 2).1

/-- Mean arrival rate `λ_m = E[A^m]` at dispatcher `m` (`model.tex:12`). -/
noncomputable def arrivalMean (m : Fin M) : ℝ := ∫ a, (a m : ℝ) ∂sys.arrLaw.toMeasure
lemma arrivalMean_def (m : Fin M) : sys.arrivalMean m = ∫ a, (a m : ℝ) ∂sys.arrLaw.toMeasure := by
  rfl

/-- Total mean arrival rate `λ_Σ = E[A_Σ]` (`model.tex:8`). -/
noncomputable def totalArrivalMean : ℝ := ∫ a, (totalArrival a : ℝ) ∂sys.arrLaw.toMeasure
lemma totalArrivalMean_def :
    sys.totalArrivalMean = ∫ a, (totalArrival a : ℝ) ∂sys.arrLaw.toMeasure := by rfl

/-- Variance `σ_Σ^2 = Var(A_Σ)` of total exogenous arrivals (`model.tex:8`). -/
noncomputable def totalArrivalVar : ℝ :=
  variance (fun a ↦ (totalArrival a : ℝ)) sys.arrLaw.toMeasure
lemma totalArrivalVar_def :
    sys.totalArrivalVar = variance (fun a ↦ (totalArrival a : ℝ)) sys.arrLaw.toMeasure := by rfl

/-- Mean service rate `μ_n = E[S_n]` at server `n` (`model.tex:16`). -/
noncomputable def serviceMean (n : Fin N) : ℝ := ∫ s : ℕ, (s : ℝ) ∂(sys.servLaw n).toMeasure
lemma serviceMean_def (n : Fin N) :
    sys.serviceMean n = ∫ s : ℕ, (s : ℝ) ∂(sys.servLaw n).toMeasure := by rfl

theorem serviceMean_pos (n : Fin N) : 0 < sys.serviceMean n := sys.hServMeanPos n

/-- Total service capacity `μ_Σ = ∑ n, μ_n` (`model.tex:16`). -/
noncomputable def totalServiceMean : ℝ := ∑ n : Fin N, sys.serviceMean n
lemma totalServiceMean_def : sys.totalServiceMean = ∑ n : Fin N, sys.serviceMean n := by rfl

theorem totalServiceMean_pos [NeZero N] : 0 < sys.totalServiceMean :=
  Finset.sum_pos (fun n _ ↦ sys.serviceMean_pos n) ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩

/-- Minimum server capacity `μ_min = min_n μ_n` (`main.tex:59`, `proof.tex:137`). -/
noncomputable def minServiceMean [NeZero N] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty sys.serviceMean
lemma minServiceMean_def [NeZero N] :
    sys.minServiceMean = Finset.univ.inf' Finset.univ_nonempty sys.serviceMean := by rfl

theorem minServiceMean_pos [NeZero N] : 0 < sys.minServiceMean :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun n _ ↦ sys.serviceMean_pos n

theorem minServiceMean_le [NeZero N] (n : Fin N) : sys.minServiceMean ≤ sys.serviceMean n :=
  Finset.inf'_le _ (Finset.mem_univ n)

/-- Maximum server capacity `μ_max = max_n μ_n` (`proof.tex:49`). -/
noncomputable def maxServiceMean [NeZero N] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty sys.serviceMean
lemma maxServiceMean_def [NeZero N] :
    sys.maxServiceMean = Finset.univ.sup' Finset.univ_nonempty sys.serviceMean := by rfl

theorem le_maxServiceMean [NeZero N] (n : Fin N) : sys.serviceMean n ≤ sys.maxServiceMean :=
  Finset.le_sup' _ (Finset.mem_univ n)

theorem maxServiceMean_le_totalServiceMean [NeZero N] :
    sys.maxServiceMean ≤ sys.totalServiceMean :=
  Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦
    Finset.single_le_sum (fun j _ ↦ (sys.serviceMean_pos j).le) (Finset.mem_univ n)

/-- Service variance `ν_n^2 = Var(S_n)` at server `n` (`model.tex:16`). -/
noncomputable def serviceVar (n : Fin N) : ℝ :=
  variance (fun s : ℕ ↦ (s : ℝ)) (sys.servLaw n).toMeasure
lemma serviceVar_def (n : Fin N) :
    sys.serviceVar n = variance (fun s : ℕ ↦ (s : ℝ)) (sys.servLaw n).toMeasure := by rfl

/-- Total service variance `ν_Σ^2 = ∑ n, ν_n^2` (`model.tex:16`). -/
noncomputable def totalServiceVar : ℝ := ∑ n : Fin N, sys.serviceVar n
lemma totalServiceVar_def : sys.totalServiceVar = ∑ n : Fin N, sys.serviceVar n := by rfl

/-- Capacity slack `ε = μ_Σ - λ_Σ` (`model.tex:16, 53`). -/
noncomputable def slack : ℝ := sys.totalServiceMean - sys.totalArrivalMean
lemma slack_def : sys.slack = sys.totalServiceMean - sys.totalArrivalMean := by rfl

theorem totalArrivalMean_eq_sum : sys.totalArrivalMean = ∑ m : Fin M, sys.arrivalMean m := by
  rw [totalArrivalMean_def]
  simp_rw [totalArrival_cast]
  rw [integral_finsetSum _ fun m _ ↦ sys.integrable_arrival m]
  rfl

theorem arrivalMean_nonneg (m : Fin M) : 0 ≤ sys.arrivalMean m :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

theorem totalArrivalMean_nonneg : 0 ≤ sys.totalArrivalMean :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

theorem arrivalMean_pos (m : Fin M) : 0 < sys.arrivalMean m := by
  have hle : ({a : Fin M → ℕ | 0 < a m}.indicator (fun _ ↦ (1 : ℝ))) ≤ fun a ↦ (a m : ℝ) := by
    intro a; by_cases ha : 0 < a m
    · simp only [Set.mem_ofPred_eq, ha, Set.indicator_of_mem]; exact_mod_cast ha
    · simp [ha]
  have hint_ind : Integrable ({a : Fin M → ℕ | 0 < a m}.indicator fun _ ↦ (1 : ℝ))
      sys.arrLaw.toMeasure :=
    (integrable_const 1).indicator MeasurableSet.of_discrete
  have hint_le := integral_mono hint_ind (sys.integrable_arrival m) hle
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
    ← arrivalMean_def] at hint_le
  exact lt_of_lt_of_le sys.hp₀ ((sys.hArrPos m).trans hint_le)

/-- Positive mean service implies positive probability of offering at least one unit of service. -/
theorem exists_pos_servLaw (n : Fin N) : ∃ s : ℕ, 1 ≤ s ∧ 0 < sys.servLaw n s := by
  by_contra! hall
  have hae : (fun s : ℕ ↦ (s : ℝ)) =ᵐ[(sys.servLaw n).toMeasure] fun _ ↦ 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {s : ℕ | (s : ℝ) ≠ 0} ⊆ {s : ℕ | 1 ≤ s} := fun s hs ↦ by
      have : s ≠ 0 := fun h0 ↦ hs (by simp [h0])
      exact Nat.pos_of_ne_zero this
    refine measure_mono_null hsub ?_
    rw [show ({s : ℕ | 1 ≤ s} : Set ℕ) = id ⁻¹' {s : ℕ | 1 ≤ s} by rfl,
      ← tsum_measure_preimage_singleton (Set.to_countable _) (f := id)
        fun _ _ ↦ measurableSet_singleton _]
    have hterm (x : {s : ℕ | 1 ≤ s}) : (sys.servLaw n).toMeasure {x.1} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact nonpos_iff_eq_zero.mp (hall x.1 x.2)
    simp_rw [Set.preimage_id_eq, id_eq, hterm, tsum_zero]
  have h0 : sys.serviceMean n = 0 := by
    rw [serviceMean_def, integral_congr_ae hae, integral_zero]
  linarith [sys.serviceMean_pos n]

/-- Total variance of independent per-server offered services equals `totalServiceVar` (`ν_Σ^2`). -/
theorem variance_sum_servLaw_eq :
    variance (fun s : Fin N → ℕ ↦ ∑ n : Fin N, (s n : ℝ))
      (PMF.pi sys.servLaw).toMeasure = sys.totalServiceVar := by
  have hfn : (fun s : Fin N → ℕ ↦ ∑ n : Fin N, (s n : ℝ)) =
      ∑ n : Fin N, fun s : Fin N → ℕ ↦ (s n : ℝ) := by ext s; simp
  rw [hfn, pmfPi_toMeasure, totalServiceVar_def]
  have hv := ProbabilityTheory.variance_sum_pi (μ := fun n ↦ (sys.servLaw n).toMeasure)
    (X := fun _ s ↦ (s : ℝ)) (fun n ↦ sys.memLp_serv_two n)
  simpa [serviceVar_def] using hv

end LoadBalancingSystem

end SystemModel

end Papers.arxiv_2002_08908
