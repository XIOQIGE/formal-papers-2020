module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oxana A. Manita, Mark A. Peletier, Jacobus
   W. Portegies, Jaron Sanders, Albert Senen-Cerda, "Universal Approximation in Dropout Neural
   Networks", arXiv:2012.10351 (v1), https://arxiv.org/abs/2012.10351. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10351.NetworkDefs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.StrongLaw

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Probability, Convergence, and Function-Space Seminorm Helpers

Shared probability and functional-analytic infrastructure for `arxiv-2012.10351`:

* `continuousSubmodule`, `unitCube`, `compactSupSeminorm`, `unitCubeSupSeminorm`,
  `memLpSubmodule`, `memLpSeminorm`: canonical function submodules and seminorms for $C(K)$ and
  $L^r(\mu)$ on `EuclideanSpace ℝ (Fin d)`.
* `rpow_integral_lt_of_bound_of_prob_lt`, `tendsto_rpow_integral_of_tendsto_prob_of_bound`:
  elementary `L^q` convergence from convergence in probability and a uniform bound, bypassing
  `CompleteSpace` restrictions on general seminormed function spaces.
* `tendstoInMeasure_avg_of_iid`, `tendsto_prob_pi_avg`, `tendsto_rpow_integral_pi_avg`: weak laws
  of large numbers on abstract i.i.d. sequences and finite product spaces `Measure.pi`.
* `boolToReal`, `bernoulliBoolMeasure`, `bernoulliPiMeasure`: canonical product Bernoulli spaces
  taking exact values in `{0, 1}`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function Topology

namespace Papers.arxiv_2012_10351

/-! ### Function-Space Submodules and Seminorms -/

section FunctionSeminorms

/-- Submodule of continuous functions `EuclideanSpace ℝ (Fin d) → ℝ`. -/
def continuousSubmodule (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {f | Continuous f}
  zero_mem' := continuous_zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

@[simp]
theorem mem_continuousSubmodule_iff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    f ∈ continuousSubmodule d ↔ Continuous f := Iff.rfl

/-- Feedforward neural networks with continuous activations lie in `continuousSubmodule d`. -/
theorem FeedforwardNet.eval_mem_continuousSubmodule {d : ℕ} (net : FeedforwardNet d) :
    net.eval ∈ continuousSubmodule d :=
  net.continuous_eval

/-- The closed unit cube `[0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x.ofLp i ∈ Icc (0 : ℝ) 1}

theorem mem_unitCube_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ unitCube d ↔ ∀ i : Fin d, x.ofLp i ∈ Icc (0 : ℝ) 1 := Iff.rfl

theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have heq : unitCube d = (WithLp.equiv 2 (Fin d → ℝ)).symm ''
      (Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1) := by
    ext x
    simp only [unitCube, mem_image, mem_univ_pi, Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine ⟨x.ofLp, hx, ?_⟩
      rfl
    · rintro ⟨v, hv, rfl⟩
      exact hv
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

theorem unitCube_nonempty (d : ℕ) : (unitCube d).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Uniform supremum seminorm `‖f‖_K = sup_{x ∈ K} |f x|` on `continuousSubmodule d` for compact
`K`. -/
noncomputable def compactSupSeminorm {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : IsCompact K) : Seminorm ℝ (continuousSubmodule d) :=
  Seminorm.ofSMulLE
    (fun f ↦ sSup ((fun x ↦ |f.1 x|) '' K))
    (by
      by_cases hne : K.Nonempty
      · simp [hne.image_const]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        simp [hne])
    (fun f g ↦ by
      by_cases hne : K.Nonempty
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hfb : BddAbove ((fun x ↦ |f.1 x|) '' K) :=
          (hK.image f.2.abs).bddAbove
        have hgb : BddAbove ((fun x ↦ |g.1 x|) '' K) :=
          (hK.image g.2.abs).bddAbove
        calc |f.1 x + g.1 x|
            ≤ |f.1 x| + |g.1 x| := abs_add_le _ _
          _ ≤ sSup ((fun x ↦ |f.1 x|) '' K) + sSup ((fun x ↦ |g.1 x|) '' K) :=
              add_le_add (le_csSup hfb ⟨x, hx, rfl⟩) (le_csSup hgb ⟨x, hx, rfl⟩)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        simp [hne])
    (fun r f ↦ by
      by_cases hne : K.Nonempty
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hfb : BddAbove ((fun x ↦ |f.1 x|) '' K) :=
          (hK.image f.2.abs).bddAbove
        rw [Real.norm_eq_abs]
        calc |(r • f).1 x|
            = |r| * |f.1 x| := by simp [smul_eq_mul, abs_mul]
          _ ≤ |r| * sSup ((fun x ↦ |f.1 x|) '' K) :=
              mul_le_mul_of_nonneg_left (le_csSup hfb ⟨x, hx, rfl⟩) (abs_nonneg r)
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        simp [hne])

theorem compactSupSeminorm_apply {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (f : continuousSubmodule d) :
    compactSupSeminorm K hK f = sSup ((fun x ↦ |f.1 x|) '' K) := rfl

theorem abs_le_compactSupSeminorm {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (f : continuousSubmodule d) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    |f.1 x| ≤ compactSupSeminorm K hK f :=
  le_csSup (hK.image f.2.abs).bddAbove ⟨x, hx, rfl⟩

theorem compactSupSeminorm_le_of_forall {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) (f : continuousSubmodule d) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x ∈ K, |f.1 x| ≤ C) :
    compactSupSeminorm K hK f ≤ C := by
  by_cases hne : K.Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hbd x hx
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simpa [compactSupSeminorm_apply, hne] using hC

/-- Supremum seminorm on the closed unit cube `[0, 1]^d`. -/
noncomputable def unitCubeSupSeminorm (d : ℕ) : Seminorm ℝ (continuousSubmodule d) :=
  compactSupSeminorm (unitCube d) (isCompact_unitCube d)

theorem unitCubeSupSeminorm_apply {d : ℕ} (f : continuousSubmodule d) :
    unitCubeSupSeminorm d f = sSup ((fun x ↦ |f.1 x|) '' unitCube d) := rfl

/-- Submodule of `L^r(μ)` functions `EuclideanSpace ℝ (Fin d) → ℝ`. -/
def memLpSubmodule {d : ℕ} (r : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {f | MemLp f r μ}
  zero_mem' := MemLp.zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

@[simp]
theorem mem_memLpSubmodule_iff {d : ℕ} {r : ℝ≥0∞} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    f ∈ memLpSubmodule r μ ↔ MemLp f r μ := Iff.rfl

theorem continuous_mem_memLpSubmodule {d : ℕ} {r : ℝ≥0∞}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ_supp : IsCompact μ.support)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    f ∈ memLpSubmodule r μ := by
  obtain ⟨C, hC⟩ := hμ_supp.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.measurable.aestronglyMeasurable C ?_
  have hae : ∀ᵐ x ∂μ, x ∈ μ.support := ae_iff.mpr μ.measure_compl_support
  filter_upwards [hae] with x hx
  exact hC x hx

/-- `L^r(μ)` seminorm `(∫ |f|^r dμ)^{1/r}` on `memLpSubmodule r μ` for `1 ≤ r`. -/
noncomputable def memLpSeminorm {d : ℕ} {r : ℝ≥0∞} (hr1 : 1 ≤ r)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Seminorm ℝ (memLpSubmodule r μ) :=
  Seminorm.ofSMulLE
    (fun f ↦ (eLpNorm f.1 r μ).toReal)
    (by simp)
    (fun f g ↦ by
      have h1 : eLpNorm (f.1 + g.1) r μ ≤ eLpNorm f.1 r μ + eLpNorm g.1 r μ :=
        eLpNorm_add_le hr1
      have hne : eLpNorm f.1 r μ + eLpNorm g.1 r μ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨f.2.eLpNorm_ne_top, g.2.eLpNorm_ne_top⟩
      have hle := ENNReal.toReal_mono hne h1
      rwa [ENNReal.toReal_add f.2.eLpNorm_ne_top g.2.eLpNorm_ne_top] at hle)
    (fun c f ↦ by
      rw [show (c • f).1 = c • f.1 from rfl, eLpNorm_const_smul,
        ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c),
        Real.norm_eq_abs])

theorem memLpSeminorm_apply {d : ℕ} {r : ℝ≥0∞} (hr1 : 1 ≤ r)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (f : memLpSubmodule r μ) :
    memLpSeminorm hr1 μ f = (eLpNorm f.1 r μ).toReal := rfl

end FunctionSeminorms

/-! ### Bounded `L^q` Convergence from Convergence in Probability -/

section LqConvergence

/-- If `0 ≤ Y ω ≤ R` everywhere and `P {ω | ε / 2 < Y ω} < (ε / (4 * R)) ^ q` with `R > 0`,
`ε > 0`, `1 ≤ q`, then `(∫ ω, (Y ω) ^ q ∂P) ^ (1 / q) < ε`. -/
theorem rpow_integral_lt_of_bound_of_prob_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hY_nonneg : ∀ ω, 0 ≤ Y ω) {R ε q : ℝ} (hR : 0 < R) (hε : 0 < ε) (hq : 1 ≤ q)
    (hY_bd : ∀ ω, Y ω ≤ R)
    (hprob : P.real {ω | ε / 2 < Y ω} < (ε / (4 * R)) ^ q) :
    (∫ ω, (Y ω) ^ q ∂P) ^ (1 / q) < ε := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let S : Set Ω := {ω | ε / 2 < Y ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hY_meas
  have hYq_meas : Measurable (fun ω ↦ (Y ω) ^ q) := hY_meas.pow_const q
  have hYq_bd : ∀ ω, ‖(Y ω) ^ q‖ ≤ R ^ q := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hY_nonneg ω) q)]
    exact Real.rpow_le_rpow (hY_nonneg ω) (hY_bd ω) hq_pos.le
  have hYq_int : Integrable (fun ω ↦ (Y ω) ^ q) P :=
    Integrable.of_bound hYq_meas.aestronglyMeasurable (R ^ q) (Eventually.of_forall hYq_bd)
  have hsplit : ∫ ω, (Y ω) ^ q ∂P =
      (∫ ω in S, (Y ω) ^ q ∂P) + ∫ ω in Sᶜ, (Y ω) ^ q ∂P :=
    (integral_add_compl hS_meas hYq_int).symm
  have hS_int : ∫ ω in S, (Y ω) ^ q ∂P ≤ R ^ q * P.real S := by
    calc ∫ ω in S, (Y ω) ^ q ∂P
        ≤ ∫ _ in S, R ^ q ∂P := by
          refine setIntegral_mono_on hYq_int.integrableOn (integrableOn_const) hS_meas fun ω _ ↦ ?_
          exact Real.rpow_le_rpow (hY_nonneg ω) (hY_bd ω) hq_pos.le
      _ = P.real S * R ^ q := by rw [setIntegral_const, smul_eq_mul]
      _ = R ^ q * P.real S := mul_comm _ _
  have hSc_int : ∫ ω in Sᶜ, (Y ω) ^ q ∂P ≤ (ε / 2) ^ q := by
    calc ∫ ω in Sᶜ, (Y ω) ^ q ∂P
        ≤ ∫ _ in Sᶜ, (ε / 2) ^ q ∂P := by
          refine setIntegral_mono_on hYq_int.integrableOn integrableOn_const hS_meas.compl
            fun ω hω ↦ ?_
          have hle : Y ω ≤ ε / 2 := not_lt.mp hω
          exact Real.rpow_le_rpow (hY_nonneg ω) hle hq_pos.le
      _ = P.real Sᶜ * (ε / 2) ^ q := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (ε / 2) ^ q :=
          mul_le_mul_of_nonneg_right
            (measureReal_mono (subset_univ _) |>.trans_eq (by simp [measureReal_def]))
            (Real.rpow_nonneg (half_pos hε).le q)
      _ = (ε / 2) ^ q := one_mul _
  have hsum_lt : ∫ ω, (Y ω) ^ q ∂P < ε ^ q := by
    rw [hsplit]
    have h1 : R ^ q * P.real S < (ε / 4) ^ q := by
      calc R ^ q * P.real S
          < R ^ q * (ε / (4 * R)) ^ q :=
            mul_lt_mul_of_pos_left hprob (Real.rpow_pos_of_pos hR q)
        _ = (R * (ε / (4 * R))) ^ q := by rw [Real.mul_rpow hR.le (by positivity)]
        _ = (ε / 4) ^ q := by congr 1; field_simp
    have h2 : (ε / 4) ^ q + (ε / 2) ^ q ≤ ε ^ q := by
      have ha : (ε / 4) ^ q ≤ (ε / 2) ^ q :=
        Real.rpow_le_rpow (by positivity) (by linarith) hq_pos.le
      have hb : (ε / 2) ^ q ≤ ε ^ q / 2 := by
        rw [Real.div_rpow hε.le (by positivity)]
        have h2q : (2 : ℝ) ≤ (2 : ℝ) ^ q := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hq
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hε.le q) (by positivity) h2q
      linarith
    linarith
  have hint_nn : 0 ≤ ∫ ω, (Y ω) ^ q ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (hY_nonneg ω) q
  calc (∫ ω, (Y ω) ^ q ∂P) ^ (1 / q)
      < (ε ^ q) ^ (1 / q) := Real.rpow_lt_rpow hint_nn hsum_lt (one_div_pos.mpr hq_pos)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]

/-- Convergence in probability plus a uniform bound implies `L^q` convergence (`q ≥ 1`) for
nonnegative measurable real-valued processes. -/
theorem tendsto_rpow_integral_of_tendsto_prob_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ n, Measurable (Y n)) (hY_nonneg : ∀ n ω, 0 ≤ Y n ω)
    {C : ℝ} (hY_bd : ∀ n ω, Y n ω ≤ C)
    (hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε < Y n ω}) atTop (𝓝 0))
    {q : ℝ} (hq : 1 ≤ q) :
    Tendsto (fun n ↦ (∫ ω, (Y n ω) ^ q ∂P) ^ (1 / q)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max C 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right C 1)
  have hY_bd' : ∀ n ω, Y n ω ≤ R := fun n ω ↦ (hY_bd n ω).trans (le_max_left C 1)
  have hdelta_pos : 0 < (ε / (4 * R)) ^ q := Real.rpow_pos_of_pos (by positivity) q
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (hprob (ε / 2) (half_pos hε)) ((ε / (4 * R)) ^ q) hdelta_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have hprob_lt : P.real {ω | ε / 2 < Y n ω} < (ε / (4 * R)) ^ q := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h
  have hlt := rpow_integral_lt_of_bound_of_prob_lt (hY_meas n) (hY_nonneg n) hR hε hq
    (hY_bd' n) hprob_lt
  have hnn : 0 ≤ (∫ ω, (Y n ω) ^ q ∂P) ^ (1 / q) :=
    Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hY_nonneg n ω) q) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hlt

end LqConvergence

/-! ### Weak Laws of Large Numbers on Abstract and Product Probability Spaces -/

section WeakLaws

/-- Weak law of large numbers (convergence in probability) for an i.i.d. integrable sequence in a
Banach space `E`. -/
theorem tendstoInMeasure_avg_of_iid {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (X : ℕ → Ω → E) (hmeas : ∀ n, AEStronglyMeasurable (X n) P)
    (hint : Integrable (X 0) P) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on X))
    (hident : ∀ n, IdentDistrib (X n) (X 0) P P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) atTop
      (fun _ ↦ ∫ ω, X 0 ω ∂P) := by
  refine tendstoInMeasure_of_tendsto_ae ?_ (ProbabilityTheory.strong_law_ae X hint hindep hident)
  intro n
  exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hmeas i).const_smul (n : ℝ)⁻¹

/-- Pushforward of the countable product measure `Measure.infinitePi (fun _ : ℕ ↦ Q)` to the
first `N` coordinates equals `Measure.pi (fun _ : Fin N ↦ Q)`. -/
theorem infinitePi_map_fin {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] (N : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ Q)).map (fun (ω : ℕ → α) (i : Fin N) ↦ ω i.1) =
      Measure.pi (fun _ : Fin N ↦ Q) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun (ω : ℕ → α) (i : Fin N) ↦ ω i.1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set α := fun k ↦ if hk : k < N then s ⟨k, hk⟩ else Set.univ
  have hpre : (fun (ω : ℕ → α) (i : Fin N) ↦ ω i.1) ⁻¹' (Set.univ.pi s) =
      (Finset.range N : Set ℕ).pi t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range, t]
    constructor
    · intro h k hk
      simp [hk, h ⟨k, hk⟩]
    · intro h i
      have hi := h i.1 i.2
      simpa [i.2] using hi
  have ht_meas : ∀ k ∈ Finset.range N, MeasurableSet (t k) := fun k hk ↦ by
    have hk' : k < N := Finset.mem_range.mp hk
    simpa [t, hk'] using hs ⟨k, hk'⟩
  rw [hpre, Measure.infinitePi_pi _ ht_meas]
  have hprod : ∏ k ∈ Finset.range N, Q (t k) = ∏ i : Fin N, Q (s i) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [t, i.2]
  exact hprod

/-- Weak law of large numbers on finite product spaces `Measure.pi (fun _ : Fin N ↦ Q)`:
for integrable `f : α → E` (`Measurable f`), the tail probability
`P {ω | ε ≤ ‖N⁻¹ • ∑ i : Fin N, f (ω i) - ∫ y, f y ∂Q‖}` tends to `0` as `N → ∞`. -/
theorem tendsto_prob_pi_avg {α E : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : α → E} (hf_meas : Measurable f) (hf_int : Integrable f Q)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun N : ℕ ↦ (Measure.pi (fun _ : Fin N ↦ Q))
        {ω : Fin N → α | ε ≤ ‖(N : ℝ)⁻¹ • (∑ i : Fin N, f (ω i)) - ∫ y, f y ∂Q‖})
      atTop (𝓝 0) := by
  let Pinf : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ Q
  have hae : ∀ᵐ ω ∂Pinf,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, f (ω i)) atTop
        (𝓝 (∫ y, f y ∂Q)) :=
    TauCeti.Probability.strong_law_ae_infinitePi Q hf_int
  have hmeas_sum : ∀ N : ℕ,
      AEStronglyMeasurable (fun ω : ℕ → α ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, f (ω i)) Pinf :=
    fun N ↦ ((Finset.measurable_sum _ fun i _ ↦
      hf_meas.comp (measurable_pi_apply i)).const_smul (N : ℝ)⁻¹).aestronglyMeasurable
  have hin : TendstoInMeasure Pinf
      (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, f (ω i)) atTop (fun _ ↦ ∫ y, f y ∂Q) :=
    tendstoInMeasure_of_tendsto_ae hmeas_sum hae
  have hlim := (tendstoInMeasure_iff_norm.mp hin) ε hε
  refine hlim.congr fun N ↦ ?_
  let proj : (ℕ → α) → (Fin N → α) := fun ω i ↦ ω i.1
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let S : Set (Fin N → α) :=
    {ω : Fin N → α | ε ≤ ‖(N : ℝ)⁻¹ • (∑ i : Fin N, f (ω i)) - ∫ y, f y ∂Q‖}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le measurable_const ?_
    exact (((Finset.measurable_sum _ fun i _ ↦
      hf_meas.comp (measurable_pi_apply i)).const_smul (N : ℝ)⁻¹).sub measurable_const).norm
  have hpre : proj ⁻¹' S =
      {ω : ℕ → α | ε ≤ ‖((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, f (ω i)) - ∫ y, f y ∂Q‖} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, proj]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (ω i))]
  rw [← infinitePi_map_fin Q N, Measure.map_apply hproj_meas hS_meas, hpre]

end WeakLaws

/-! ### Canonical Bernoulli Product Spaces -/

section BernoulliSpaces

/-- Map `Bool` to `{0, 1} ⊂ ℝ`: `true ↦ 1`, `false ↦ 0`. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

@[simp]
theorem boolToReal_true : boolToReal true = 1 := rfl

@[simp]
theorem boolToReal_false : boolToReal false = 0 := rfl

theorem boolToReal_zero_or_one (b : Bool) : boolToReal b = 0 ∨ boolToReal b = 1 := by
  cases b <;> simp

theorem boolToReal_eq_one_iff (b : Bool) : boolToReal b = 1 ↔ b = true := by
  cases b <;> simp

theorem boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> simp

theorem boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> simp

theorem measurable_boolToReal : Measurable boolToReal := measurable_from_top

theorem isBinaryVec_boolToReal {n : ℕ} (ω : Fin n → Bool) :
    IsBinaryVec (fun i ↦ boolToReal (ω i)) :=
  fun i ↦ boolToReal_zero_or_one (ω i)

/-- Canonical Bernoulli measure on `Bool` giving mass `p` to `true` and `1 - p` to `false`. -/
noncomputable def bernoulliBoolMeasure (p : unitInterval) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false p

instance instIsProbabilityMeasure_bernoulliBoolMeasure (p : unitInterval) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  rw [bernoulliBoolMeasure]
  infer_instance

theorem bernoulliBoolMeasure_singleton_true (p : unitInterval) :
    bernoulliBoolMeasure p {true} = (unitInterval.toNNReal p : ℝ≥0∞) := by
  rw [bernoulliBoolMeasure]
  exact ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
    (measurableSet_singleton true) (Set.mem_singleton true) (by decide)

theorem integral_boolToReal_bernoulliBoolMeasure (p : unitInterval) :
    ∫ b, boolToReal b ∂bernoulliBoolMeasure p = (p : ℝ) := by
  rw [bernoulliBoolMeasure, ProbabilityTheory.integral_bernoulliMeasure]
  simp

/-- Canonical product Bernoulli measure on `ι → Bool` for a finite index type `ι`. -/
noncomputable def bernoulliPiMeasure {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    Measure (ι → Bool) :=
  Measure.pi fun i ↦ bernoulliBoolMeasure (p i)

/-- Definitional equation for `bernoulliPiMeasure`. -/
theorem bernoulliPiMeasure_def {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    bernoulliPiMeasure p = Measure.pi fun i ↦ bernoulliBoolMeasure (p i) := rfl

instance instIsProbabilityMeasure_bernoulliPiMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) : IsProbabilityMeasure (bernoulliPiMeasure p) := by
  rw [bernoulliPiMeasure]
  infer_instance

theorem bernoulliPiMeasure_all_true_pos {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (hp : ∀ i, 0 < (p i : ℝ)) :
    0 < bernoulliPiMeasure p {ω : ι → Bool | (fun i ↦ boolToReal (ω i)) = 1} := by
  have heq : {ω : ι → Bool | (fun i ↦ boolToReal (ω i)) = 1} =
      Set.univ.pi (fun _ : ι ↦ ({true} : Set Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_singleton_iff]
    constructor
    · intro h i
      exact (boolToReal_eq_one_iff (ω i)).mp (congrFun h i)
    · intro h
      ext i
      exact (boolToReal_eq_one_iff (ω i)).mpr (h i)
  rw [heq, bernoulliPiMeasure, Measure.pi_pi]
  have hprod : ∏ i : ι, bernoulliBoolMeasure (p i) {true} ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [bernoulliBoolMeasure_singleton_true]
    have hpos : (0 : ℝ) < (unitInterval.toNNReal (p i) : ℝ) := hp i
    exact ENNReal.coe_ne_zero.mpr (NNReal.coe_pos.mp hpos).ne'
  exact pos_iff_ne_zero.mpr hprod

theorem integral_boolToReal_bernoulliPiMeasure {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (i : ι) :
    ∫ ω : ι → Bool, boolToReal (ω i) ∂bernoulliPiMeasure p = (p i : ℝ) := by
  change ∫ ω : ι → Bool, boolToReal ((fun ω : ι → Bool ↦ ω i) ω) ∂bernoulliPiMeasure p =
    (p i : ℝ)
  rw [← integral_map (measurable_pi_apply i).aemeasurable
      measurable_boolToReal.aestronglyMeasurable,
    bernoulliPiMeasure, (MeasureTheory.measurePreserving_eval _ i).map_eq]
  exact integral_boolToReal_bernoulliBoolMeasure (p i)

end BernoulliSpaces

end Papers.arxiv_2012_10351
