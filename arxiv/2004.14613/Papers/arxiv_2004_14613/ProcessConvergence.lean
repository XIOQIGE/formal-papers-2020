/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Dung Trinh, Khanh Duy Trinh, "Beta
   Laguerre processes in a high temperature regime", arXiv:2004.14613,
   https://arxiv.org/abs/2004.14613, DOI: https://doi.org/10.1016/j.spa.2021.03.002. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.CarlemanMethod
public import Papers.arxiv_2004_14613.EmpiricalMomentSDE
public import Papers.arxiv_2004_14613.JacobiEquilibrium
public import Papers.arxiv_2004_14613.MomentODE

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moment Method Convergence and Equilibrium Limit of High-Temperature β-Laguerre Processes

Formalizes Sections 3.1, 3.3 (Theorem 3.2, Lemma 3.5, and Theorem 3.6), and Subsection 3.4
(arrow `(ii)`) of Trinh–Trinh (2021), *Beta Laguerre processes in a high temperature regime*:

1. **Initial moment assumptions `H1`, `H2`, and initial weak convergence / log bound**
   (`Papers.arxiv_2004_14613.SatisfiesMomentH1`,
   `Papers.arxiv_2004_14613.SatisfiesMomentH1Process`,
   `Papers.arxiv_2004_14613.bddAbove_integral_log_one_add_of_H1`,
   `Papers.arxiv_2004_14613.exists_tendsto_initial_empiricalMeasure_of_H1_H2`).
2. **Moment convergence theorem (Theorem 3.2)** in $C([0, T], \mathbb{R})$
   (`Papers.arxiv_2004_14613.empiricalMomentPath`,
   `Papers.arxiv_2004_14613.limitMomentPath`,
   `Papers.arxiv_2004_14613.tendsto_prob_empiricalMomentPath_of_bdd`,
   `Papers.arxiv_2004_14613.tendsto_prob_empiricalMomentPath`,
   `Papers.arxiv_2004_14613.tendsto_prob_empiricalMomentPath_of_H1`).
3. **Carleman determinacy of limiting moments (Lemma 3.5) and process-level convergence
   (Theorem 3.6, arrow `(i)`)** in
   $C([0, T], \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$
   (`Papers.arxiv_2004_14613.limitMoment_nonneg_of_H1`,
   `Papers.arxiv_2004_14613.limitMoment_mul_le_of_H1`,
   `Papers.arxiv_2004_14613.limitMoment_le_momentBoundSeq_of_H1`,
   `Papers.arxiv_2004_14613.existsUnique_limitMeasure_of_H1_H2`,
   `Papers.arxiv_2004_14613.empiricalMeasureLPPath`,
   `Papers.arxiv_2004_14613.tendsto_prob_empiricalMeasureLPPath_of_bdd`,
   `Papers.arxiv_2004_14613.tendsto_prob_empiricalMeasureLPPath`,
   `Papers.arxiv_2004_14613.tendsto_prob_empiricalMeasureLPPath_of_H1`).
4. **Long-time convergence to the associated-Laguerre equilibrium measure (arrow `(ii)`)**
   (`Papers.arxiv_2004_14613.stationaryMoment_eq_selfConvolutiveMoment`,
   `Papers.arxiv_2004_14613.tendsto_atTop_laguerreEquilibriumMeasure_of_moments`,
   `Papers.arxiv_2004_14613.tendsto_prob_empiricalMeasureLPPath_and_atTop_equilibrium`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2004.14613`):
* Section 3.1 (**H1**, **H2**, lines 345–369, Equation (4)).
* Section 3.3 (Theorem 3.2, lines 420–433, proof lines 537–551;
  Lemma 3.5, lines 557–618; Theorem 3.6, lines 635–644).
* Subsection 3.4 (arrow `(ii)` of Diagram (6), lines 684–688).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2004_14613

/-! ### Section 1: Moment Conditions H1, H2, and Initial Weak Convergence (Section 3.1) -/

section InitialAssumptions

/-- **Condition H1**: every positive integer moment of the deterministic initial empirical measure
$\mu_0^{(N_n)}$ converges to $a_k$ as $n \to \infty$. -/
def SatisfiesMomentH1 (N : ℕ → ℕ) (x₀ : ∀ n, Fin (N n) → ℝ) (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → Tendsto (fun n ↦ empiricalMoment (N n) (x₀ n) k) atTop (𝓝 (a k))

lemma satisfiesMomentH1_def (N : ℕ → ℕ) (x₀ : ∀ n, Fin (N n) → ℝ) (a : ℕ → ℝ) :
    SatisfiesMomentH1 N x₀ a =
      (∀ k : ℕ, 1 ≤ k → Tendsto (fun n ↦ empiricalMoment (N n) (x₀ n) k) atTop (𝓝 (a k))) :=
  rfl

@[simp low, grind =]
theorem satisfiesMomentH1_iff {N : ℕ → ℕ} {x₀ : ∀ n, Fin (N n) → ℝ} {a : ℕ → ℝ} :
    SatisfiesMomentH1 N x₀ a ↔
      ∀ k : ℕ, 1 ≤ k → Tendsto (fun n ↦ empiricalMoment (N n) (x₀ n) k) atTop (𝓝 (a k)) :=
  Iff.rfl

/-- **Process-level Condition H1** allowing possibly random initial states $\Lambda_n(0)$:
integrability and uniformly bounded initial expectations for all moments together with convergence
in probability of every positive initial moment to $a_k$. -/
def SatisfiesMomentH1Process {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (N : ℕ → ℕ) (Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ)
    (a : ℕ → ℝ) : Prop :=
  (∀ k n, Integrable (fun ω ↦ empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k) (P n)) ∧
  (∀ k : ℕ, ∃ M : ℝ, ∀ n : ℕ,
    ∫ ω, empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k ∂(P n) ≤ M) ∧
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ (P n) {ω | ε ≤ |empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k - a k|})
      atTop (𝓝 0)

lemma satisfiesMomentH1Process_def {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (N : ℕ → ℕ) (Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ)
    (a : ℕ → ℝ) :
    SatisfiesMomentH1Process P N Λ a =
      ((∀ k n, Integrable (fun ω ↦ empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k) (P n)) ∧
        (∀ k : ℕ, ∃ M : ℝ, ∀ n : ℕ,
          ∫ ω, empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k ∂(P n) ≤ M) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦
              (P n) {ω | ε ≤ |empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k - a k|})
            atTop (𝓝 0)) := rfl

@[simp low, grind =]
theorem satisfiesMomentH1Process_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {N : ℕ → ℕ} {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    {a : ℕ → ℝ} :
    SatisfiesMomentH1Process P N Λ a ↔
      (∀ k n, Integrable (fun ω ↦ empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k) (P n)) ∧
      (∀ k : ℕ, ∃ M : ℝ, ∀ n : ℕ,
        ∫ ω, empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k ∂(P n) ≤ M) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (P n) {ω | ε ≤ |empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k - a k|})
          atTop (𝓝 0) := Iff.rfl

/-- Deterministic initial configurations satisfying `SatisfiesMomentH1` automatically satisfy
`SatisfiesMomentH1Process` whenever `Λ n i 0 =ᵐ[P n] fun _ ↦ x₀ n i`. -/
theorem SatisfiesMomentH1.toProcess {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {N : ℕ → ℕ} (hN : ∀ n, 0 < N n) {x₀ : ∀ n, Fin (N n) → ℝ} {a : ℕ → ℝ}
    (hH1 : SatisfiesMomentH1 N x₀ a) {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hinit : ∀ n i, Λ n i 0 =ᵐ[P n] fun _ ↦ x₀ n i) :
    SatisfiesMomentH1Process P N Λ a := by
  have hae_mom (n k : ℕ) :
      (fun ω ↦ empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k) =ᵐ[P n]
        fun _ ↦ empiricalMoment (N n) (x₀ n) k := by
    filter_upwards [ae_all_iff.mpr (hinit n)] with ω hω
    simp only [empiricalMoment_def]; simp_rw [hω]
  refine ⟨fun k n ↦ (integrable_const _).congr (hae_mom n k).symm,
    fun k ↦ ?_, fun k hk ε hε ↦ ?_⟩
  · have hbdd : BddAbove (Set.range fun n ↦ empiricalMoment (N n) (x₀ n) k) := by
      rcases eq_or_ne k 0 with rfl | hk0
      · refine ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩; simp [empiricalMoment_zero (hN n)]
      · exact (hH1 k (Nat.pos_of_ne_zero hk0)).bddAbove_range
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, fun n ↦ ?_⟩
    rw [integral_congr_ae (hae_mom n k), integral_const, probReal_univ, one_smul]
    exact hM (mem_range_self n)
  · have hev : ∀ᶠ n in atTop,
        (P n) {ω | ε ≤ |empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) k - a k|} = 0 := by
      filter_upwards [(hH1 k hk).eventually (Metric.ball_mem_nhds _ hε)] with n hn
      rw [Real.dist_eq] at hn
      refine measure_mono_null (fun ω (hω : ε ≤ _) ↦ ?_) (ae_iff.mp (hae_mom n k))
      intro heq
      dsimp only at heq
      rw [heq] at hω
      exact not_lt_of_ge hω hn
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- Under **H1**, the logarithmic moment $\int \log(1 + x)\,d\mu_0^{(N_n)}$ is bounded by the first
moment and hence uniformly bounded above across $n$. -/
theorem bddAbove_integral_log_one_add_of_H1 {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    {x₀ : ∀ n, Fin (N n) → ℝ} (hx₀ : ∀ n i, 0 ≤ x₀ n i) {a : ℕ → ℝ}
    (hH1 : SatisfiesMomentH1 N x₀ a) :
    (∀ n, ∫ x, Real.log (1 + x) ∂(empiricalMeasureOfFintype (x₀ n) : Measure ℝ) ≤
        empiricalMoment (N n) (x₀ n) 1) ∧
      BddAbove (Set.range fun n ↦
        ∫ x, Real.log (1 + x) ∂(empiricalMeasureOfFintype (x₀ n) : Measure ℝ)) := by
  have hle (n : ℕ) :
      ∫ x, Real.log (1 + x) ∂(empiricalMeasureOfFintype (x₀ n) : Measure ℝ) ≤
        empiricalMoment (N n) (x₀ n) 1 := by
    rw [integral_empiricalMeasureOfFintype_real, empiricalMoment_def]
    simp_rw [pow_one, ← div_eq_inv_mul]
    exact empirical_log_one_add_le (NeZero.pos (N n)) (hx₀ n)
  obtain ⟨M, hM⟩ := (hH1 1 le_rfl).bddAbove_range
  refine ⟨hle, ⟨M, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  exact (hle n).trans (hM (mem_range_self n))

/-- Under **H1** and **H2**, the sequence of initial empirical measures $\mu_0^{(N_n)}$ converges
weakly to a unique Stieltjes moment-determinate probability measure $\mu_0$ on $[0, \infty)$ whose
positive integer moments equal $a_k$. -/
theorem exists_tendsto_initial_empiricalMeasure_of_H1_H2 {N : ℕ → ℕ} [∀ n, NeZero (N n)]
    {x₀ : ∀ n, Fin (N n) → ℝ} (hx₀ : ∀ n i, 0 ≤ x₀ n i)
    {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) {a : ℕ → ℝ}
    (hH1 : SatisfiesMomentH1 N x₀ a) (hH2 : SatisfiesMomentBoundCarleman α c a) :
    ∃ μ₀ : ProbabilityMeasure ℝ,
      IsMomentDeterminateOn (Ici (0 : ℝ)) (μ₀ : Measure ℝ) ∧
      (∀ k : ℕ, 1 ≤ k → ∫ x, x ^ k ∂(μ₀ : Measure ℝ) = a k) ∧
      Tendsto (fun n ↦ empiricalMeasureOfFintype (x₀ n)) atTop (𝓝 μ₀) := by
  let m₀ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else a k
  have hm_carl : SatisfiesCarlemanSeries (fun k ↦ Real.sqrt (m₀ k)) :=
    satisfiesCarlemanSeries_sqrt_of_le_momentBoundSeq hα hc hH2 fun k ↦ by
      simp [m₀]
  have hlim (k : ℕ) :
      Tendsto (fun n ↦ ∫ x, x ^ k ∂(empiricalMeasureOfFintype (x₀ n) : Measure ℝ))
        atTop (𝓝 (m₀ k)) := by
    simp_rw [integral_pow_empiricalMeasureOfFintype]
    cases k with
    | zero => simp [m₀, empiricalMoment_zero (NeZero.pos (N _))]
    | succ k => simpa [m₀] using hH1 (k + 1) (Nat.succ_pos k)
  obtain ⟨μ₀, hdet, hmom, htend⟩ :=
    ProbabilityMeasure.exists_tendsto_of_tendsto_integral_pow_of_stieltjesCarleman
      (.of_forall fun n ↦ empiricalMeasureOfFintype_apply_Iio_zero (hx₀ n))
      (fun k ↦ .of_forall fun n ↦ integrable_empiricalMeasureOfFintype (x₀ n) _)
      hlim hm_carl
  refine ⟨μ₀, hdet, fun k hk ↦ ?_, htend⟩
  rw [hmom k]
  simp [m₀, Nat.ne_of_gt hk]

end InitialAssumptions

/-! ### Section 2: Continuous Path Constructions and Theorem 3.2 (`thm:moment`) -/

section MomentConvergence

/-- Sample-path empirical moment curve $t \mapsto S_k^{(N)}(t)(\omega)$ as an element of
$C([0, T], \mathbb{R})$, defaulted to `0` on the null event of discontinuous paths. -/
def empiricalMomentPath {N : ℕ} {Ω : Type*} (T : ℝ) (Λ : Fin N → ℝ≥0 → Ω → ℝ)
    (k : ℕ) (ω : Ω) : C(Set.Icc (0 : ℝ) T, ℝ) := by
  classical
  exact if h : ∀ i, Continuous (fun t ↦ Λ i t ω) then
    ⟨fun t ↦ empiricalMoment N (fun i ↦ Λ i ⟨t.1, t.2.1⟩ ω) k,
      continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
        ((h i).comp (Continuous.subtype_mk continuous_subtype_val _)).pow k)⟩
  else 0

theorem empiricalMomentPath_apply_of_continuous {N : ℕ} {Ω : Type*} {T : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} {k : ℕ} {ω : Ω}
    (hω : ∀ i, Continuous (fun t ↦ Λ i t ω)) (t : Set.Icc (0 : ℝ) T) :
    empiricalMomentPath T Λ k ω t = empiricalMoment N (fun i ↦ Λ i ⟨t.1, t.2.1⟩ ω) k := by
  classical
  simp [empiricalMomentPath, hω]; rfl

/-- Deterministic limiting moment curve $t \mapsto m_k(t)$ as an element of
$C([0, T], \mathbb{R})$. -/
def limitMomentPath (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) (T : ℝ) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ limitMoment α c a k t.1,
    (continuous_limitMoment α c a k).comp continuous_subtype_val⟩

@[simp, grind =]
theorem limitMomentPath_apply (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    limitMomentPath α c a k T t = limitMoment α c a k t.1 := rfl

/-- Sample-path empirical measure process $t \mapsto \mu_t^{(N)}(\omega)$ in
$C([0, T], \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$ via `empiricalMeasureOfFintype`,
defaulted on the null event of discontinuous paths. -/
def empiricalMeasureLPPath {N : ℕ} [NeZero N] {Ω : Type*} (T : ℝ)
    (Λ : Fin N → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) := by
  classical
  exact if h : ∀ i, Continuous (fun t ↦ Λ i t ω) then
    ⟨fun t ↦ LevyProkhorov.ofMeasure (empiricalMeasureOfFintype (fun i ↦ Λ i ⟨t.1, t.2.1⟩ ω)),
      LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp
        (continuous_empiricalMeasureOfFintype.comp (continuous_pi fun i ↦
          (h i).comp (Continuous.subtype_mk continuous_subtype_val _)))⟩
  else ContinuousMap.const _ (LevyProkhorov.ofMeasure (empiricalMeasureOfFintype (0 : Fin N → ℝ)))

theorem empiricalMeasureLPPath_apply_of_continuous {N : ℕ} [NeZero N] {Ω : Type*} {T : ℝ}
    {Λ : Fin N → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hω : ∀ i, Continuous (fun t ↦ Λ i t ω)) (t : Set.Icc (0 : ℝ) T) :
    empiricalMeasureLPPath T Λ ω t =
      LevyProkhorov.ofMeasure (empiricalMeasureOfFintype (fun i ↦ Λ i ⟨t.1, t.2.1⟩ ω)) := by
  classical
  simp [empiricalMeasureLPPath, hω]

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  refine Measure.restrict_congr_set ?_
  rw [← Iic_union_Ioc_eq_Iic (zero_le : (0 : ℝ≥0) ≤ t)]
  exact union_ae_eq_right.mpr
    (measure_mono_null Set.sdiff_subset
      (by
        rw [show (Iic (0 : ℝ≥0)) = {0} from by ext x; simp]
        exact measure_singleton (μ := nnvolume) (0 : ℝ≥0)))

private lemma integral_nnvolume_Iic_eq_intervalIntegral (t : ℝ≥0)
    {f : ℝ≥0 → ℝ} {g : ℝ → ℝ} (hfg : ∀ s : ℝ≥0, g (s : ℝ) = f s) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in (0 : ℝ)..(t : ℝ), g s := by
  have hmap : ∫ s in Ioc 0 t, f s ∂nnvolume =
      ∫ x in Ioc (0 : ℝ) (t : ℝ), g x ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have hmem : (s : ℝ) ∈ Ioc (0 : ℝ) (t : ℝ) ↔ s ∈ Ioc 0 t := by simp [NNReal.coe_pos]
    by_cases hs : s ∈ Ioc 0 t
    · simp only [Set.indicator_of_mem (hmem.mpr hs), Set.indicator_of_mem hs, hfg s]
    · simp only [Set.indicator_of_notMem (mt hmem.mp hs), Set.indicator_of_notMem hs]
  rw [nnvolume_restrict_Iic_eq_Ioc, hmap, map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (show Ioc (0 : ℝ) (t : ℝ) ⊆ Ici 0 from fun _ hx ↦ hx.1.le)]
  exact (intervalIntegral.integral_of_le (NNReal.coe_nonneg t)).symm

private lemma integral_exp_scaled_le_one {k : ℕ} {t : ℝ} :
    ((k + 1 : ℕ) : ℝ) * (∫ s in (0 : ℝ)..t, Real.exp (((k + 1 : ℕ) : ℝ) * s)) *
      Real.exp (-((k + 1 : ℕ) : ℝ) * t) ≤ 1 := by
  let r : ℝ := ((k + 1 : ℕ) : ℝ)
  have hr : 0 < r := by positivity
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (r * u) / r) (Real.exp (r * s)) s :=
    fun s ↦ by
      have hexp : HasDerivAt (fun u ↦ Real.exp (r * u)) (Real.exp (r * s) * r) s := by
        simpa using ((hasDerivAt_id s).const_mul r).exp
      convert hexp.div_const r using 1
      field_simp [hr.ne']
  have hcont : Continuous (fun s : ℝ ↦ Real.exp (r * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont.intervalIntegrable 0 t)
  simp only [mul_zero, Real.exp_zero] at hftc
  have hprod : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc
    r * (∫ s in (0 : ℝ)..t, Real.exp (r * s)) * Real.exp (-r * t)
        = (r * (Real.exp (r * t) / r - 1 / r)) * Real.exp (-r * t) := by rw [hftc]
    _ = 1 - Real.exp (-r * t) := by
          rw [mul_sub, mul_div_cancel₀ _ hr.ne', mul_one_div_cancel hr.ne',
            sub_mul, hprod, one_mul]
    _ ≤ 1 := sub_le_self 1 (Real.exp_pos _).le

private lemma continuous_empiricalMoment_clamp {N : ℕ} {y : Fin N → ℝ≥0 → ℝ}
    (hy : ∀ i, Continuous (fun s ↦ y i s)) (m : ℕ) :
    Continuous (fun s : ℝ ↦ empiricalMoment N (fun i ↦ y i ⟨max s 0, le_max_right _ _⟩) m) :=
  continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    ((hy i).comp (Continuous.subtype_mk (continuous_id.max continuous_const) _)).pow m)

/-- **Process-level empirical moment convergence** for general inverse-temperature schedules
`β n ≥ 0` with `β n * N n → 2 * c` under process-level **H1**: every empirical moment process
converges in probability in `C([0, T], ℝ)` to `limitMoment α c a k`. -/
theorem tendsto_prob_empiricalMomentPath_of_bdd {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    (hN : ∀ n, 0 < N n) (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n)
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1Process P N Λ a) {T : ℝ} (hT : 0 ≤ T) :
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n) {ω | ε ≤ dist (empiricalMomentPath T (Λ n) k ω)
        (limitMomentPath α c a k T)}) atTop (𝓝 0) := by
  let T₀ : ℝ≥0 := ⟨T, hT⟩
  have hcn_lim : Tendsto (fun n ↦ β n * (N n : ℝ) / 2) atTop (𝓝 c) := by
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hc_lim.div_const 2
  obtain ⟨Cβ, hCβ⟩ := hcn_lim.bddAbove_range
  have hβ_le (n : ℕ) : β n * (N n : ℝ) / 2 ≤ Cβ := hCβ (mem_range_self n)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      intro ε hε
      have hzero (n : ℕ) :
          (P n) {ω | ε ≤ dist (empiricalMomentPath T (Λ n) 0 ω)
            (limitMomentPath α c a 0 T)} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_)
          (ae_iff.mp (ae_all_iff.mpr (hΛ n).ae_continuous))
        intro hcont
        have hdist0 :
            dist (empiricalMomentPath T (Λ n) 0 ω) (limitMomentPath α c a 0 T) = 0 := by
          rw [dist_eq_zero]; ext t
          rw [empiricalMomentPath_apply_of_continuous hcont, empiricalMoment_zero (hN n),
            limitMomentPath_apply, limitMoment_zero]
        change ε ≤ dist _ _ at hω
        rw [hdist0] at hω
        exact not_lt_of_ge hω hε
      simp only [hzero, tendsto_const_nhds]
    | succ k =>
    intro ε hε
    have hM_bdd :
        ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, |limitMoment α c a r t| ≤ M :=
      fun r ↦ by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (continuous_limitMoment α c a r).continuousOn
        exact ⟨max M 0, le_max_right _ _, fun t ht ↦
          le_trans (by simpa only [Real.norm_eq_abs] using hM t ht) (le_max_left _ _)⟩
    choose M hM_nn hM_le using hM_bdd
    let C₁ : ℝ := ((k + 1 : ℕ) : ℝ) * (|α| + (k : ℝ))
    let C₂ : ℝ := (|c| + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 + (|c| + 1) * ((k + 1 : ℕ) : ℝ) *
      (2 * ∑ r ∈ Finset.range (k + 1), (M r + 1))
    have hC1_nn₀ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    have hC2_nn₀ : 0 ≤ C₂ := by
      dsimp only [C₂]
      exact add_nonneg (by positivity)
        (mul_nonneg (by positivity)
          (mul_nonneg zero_le_two (Finset.sum_nonneg fun r _ ↦ by linarith [hM_nn r])))
    let denom : ℝ := 1 + 2 * T * (C₁ + C₂)
    have hdenom_pos : 0 < denom := by dsimp only [denom]; nlinarith [add_nonneg hC1_nn₀ hC2_nn₀]
    let η : ℝ := min 1 (ε / (4 * denom))
    have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
    have hη_le1 : η ≤ 1 := min_le_left _ _
    let cn : ℕ → ℝ := fun n ↦ β n * (N n : ℝ) / 2
    have hβ_eq (n : ℕ) : 2 * cn n / (N n : ℝ) = β n := by
      have hNn0 : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN n).ne'
      dsimp only [cn]; field_simp [hNn0]
    have hΛn (n : ℕ) : IsBetaLaguerreProcess (hB n) α (2 * cn n / (N n : ℝ)) (Λ n) := by
      rw [hβ_eq n]; exact hΛ n
    let Mprod : ℝ := ∑ r ∈ Finset.range (k + 1), M r * M (k - r)
    let errN : ℕ → ℝ := fun n ↦
      |cn n - c| * ((k + 1 : ℕ) : ℝ) * Mprod +
        (|cn n| * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ)) * M k
    have herrN_nn (n : ℕ) : 0 ≤ errN n :=
      add_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hM_nn r) (hM_nn (k - r))))
        (mul_nonneg (by positivity) (hM_nn k))
    have hsmall_c : ∀ᶠ n in atTop, 2 * T * errN n ≤ ε / 4 := by
      have hSconst : Tendsto (fun n : ℕ ↦ 2 * T * errN n) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ |cn n - c|) atTop (𝓝 0) := by
          simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hcn_lim
        have h2 : Tendsto (fun n ↦ |cn n| * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ)) atTop (𝓝 0) := by
          have hinv : Tendsto (fun n ↦ (N n : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp hN_top
          have hmul := (hcn_lim.abs.const_mul (((k + 1 : ℕ) : ℝ) ^ 2)).mul hinv
          rw [mul_zero] at hmul
          refine hmul.congr fun n ↦ ?_
          dsimp only [cn]; ring
        simpa [errN] using (((h1.mul_const _).mul_const Mprod).add (h2.mul_const _)).const_mul
          (2 * T)
      exact (hSconst.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).mono
        fun _ h ↦ h.le
    have hsmall_cn : ∀ᶠ n in atTop, |cn n - c| ≤ 1 :=
      (hcn_lim.eventually (Metric.ball_mem_nhds c zero_lt_one)).mono fun _ hn ↦
        (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using hn))
    let E0 (n : ℕ) : Set (Ω n) :=
      {ω | ε / 8 ≤ |empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) (k + 1) - a (k + 1)|}
    let EM (n : ℕ) : Set (Ω n) :=
      {ω | ε / 8 ≤ sSup ((fun t ↦
        |betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t ω|) '' Set.Icc 0 T₀)}
    let ER (n : ℕ) (r : ℕ) : Set (Ω n) :=
      {ω | η ≤ dist (empiricalMomentPath T (Λ n) r ω) (limitMomentPath α c a r T)}
    have hE0_lim : Tendsto (fun n ↦ (P n) (E0 n)) atTop (𝓝 0) :=
      hH1.2.2 (k + 1) (Nat.succ_pos k) (ε / 8) (by positivity)
    have hEM_lim : Tendsto (fun n ↦ (P n) (EM n)) atTop (𝓝 0) :=
      tendsto_prob_sSup_betaLaguerreMomentMartingale_of_bdd hN hN_top hB hcB hβ_nn hβ_le hΛ
        hH1.1 hH1.2.1 (Nat.succ_pos k) T₀ (by positivity)
    have hER_lim : Tendsto (fun n ↦ ∑ r ∈ Finset.range (k + 1), (P n) (ER n r)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.range (k + 1)) fun r hr ↦
          ih r (Finset.mem_range.mp hr) η hη_pos
    have hsum_lim :
        Tendsto (fun n ↦ (P n) (E0 n) + (P n) (EM n) + ∑ r ∈ Finset.range (k + 1), (P n) (ER n r))
          atTop (𝓝 0) := by
      simpa only [add_zero] using (hE0_lim.add hEM_lim).add hER_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hsmall_c, hsmall_cn] with n hsc hscn
    let Null (n : ℕ) : Set (Ω n) :=
      {ω | ¬ ((∀ i, Continuous (fun t ↦ Λ n i t ω)) ∧
        (∀ t : ℝ≥0, empiricalMoment (N n) (fun i ↦ Λ n i t ω) (k + 1) =
          empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) (k + 1) -
          ((k + 1 : ℕ) : ℝ) * (∫ s in Iic t, empiricalMoment (N n) (fun i ↦ Λ n i s ω) (k + 1)
            ∂nnvolume) +
          betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t ω +
          ∫ s in Iic t, betaLaguerreMomentDrift (N n) α (cn n) (k + 1)
            (fun i ↦ Λ n i s ω) ∂nnvolume) ∧
        Continuous (fun t ↦ betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t ω))}
    have hNull_zero : (P n) (Null n) = 0 := by
      rw [← ae_iff]
      have hbi := brownianIntegrable_betaLaguerreMomentIntegrand (hN n) (hcB n) (hΛn n)
        (Nat.succ_pos k) (fun j _ ↦ hH1.1 j n)
      have hfm := betaLaguerre_moment_integral_form (hN n) (hB n) (hcB n) (hΛn n) (Nat.succ_pos k)
        (fun j _ ↦ hH1.1 j n)
      have hmcont := (hB n).ae_continuous_indepMultiIto (hcB n) hbi
      filter_upwards [ae_all_iff.mpr (hΛ n).ae_continuous, hfm, hmcont] with ω hc hf hm
      exact ⟨hc, hf, hm⟩
    have hsub : {ω | ε ≤ dist (empiricalMomentPath T (Λ n) (k + 1) ω)
        (limitMomentPath α c a (k + 1) T)} ⊆
        Null n ∪ E0 n ∪ EM n ∪ ⋃ r ∈ Finset.range (k + 1), ER n r := by
      intro ω hω
      by_contra hnot
      simp only [mem_union, mem_iUnion, exists_prop, not_or, not_exists, not_and] at hnot
      rcases hnot with ⟨⟨⟨hgood_null, hnot0⟩, hnotM⟩, hnotR⟩
      have hgood : (∀ i, Continuous (fun t ↦ Λ n i t ω)) ∧
          (∀ t : ℝ≥0, empiricalMoment (N n) (fun i ↦ Λ n i t ω) (k + 1) =
            empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) (k + 1) -
            ((k + 1 : ℕ) : ℝ) * (∫ s in Iic t, empiricalMoment (N n) (fun i ↦ Λ n i s ω) (k + 1)
              ∂nnvolume) +
            betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t ω +
            ∫ s in Iic t, betaLaguerreMomentDrift (N n) α (cn n) (k + 1)
              (fun i ↦ Λ n i s ω) ∂nnvolume) ∧
          Continuous (fun t ↦ betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t ω) := by
        simpa [Null] using hgood_null
      rcases hgood with ⟨hcontω, hsdeω, hMcont⟩
      have h0_lt : |empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) (k + 1) - a (k + 1)| < ε / 8 :=
        lt_of_not_ge hnot0
      have hM_lt : sSup ((fun t ↦
          |betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t ω|) '' Set.Icc 0 T₀) < ε / 8 :=
        lt_of_not_ge hnotM
      have hR_lt (r : ℕ) (hr : r ≤ k) :
          dist (empiricalMomentPath T (Λ n) r ω) (limitMomentPath α c a r T) < η :=
        lt_of_not_ge (hnotR r (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
      have hM_pt {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
          |betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) ⟨s, hs.1⟩ ω| < ε / 8 := by
        have hbddM : BddAbove ((fun t ↦
            |betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) t ω|) '' Set.Icc 0 T₀) :=
          ((isCompact_Icc (a := (0 : ℝ≥0)) (b := T₀)).image hMcont.abs).bddAbove
        exact (le_csSup hbddM ⟨⟨s, hs.1⟩, ⟨zero_le, NNReal.coe_le_coe.mp hs.2⟩, rfl⟩).trans_lt
          hM_lt
      let clampT : ℝ → ℝ≥0 := fun s ↦ ⟨max s 0, le_max_right _ _⟩
      have hclamp_cont : Continuous clampT :=
        Continuous.subtype_mk (continuous_id.max continuous_const) _
      have hclamp_eq (s : ℝ) (hs : 0 ≤ s) : clampT s = ⟨s, hs⟩ := by
        ext; exact max_eq_left hs
      let S_fn (m : ℕ) (s : ℝ) : ℝ := empiricalMoment (N n) (fun i ↦ Λ n i (clampT s) ω) m
      let M_fn (s : ℝ) : ℝ := betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) (clampT s) ω
      let F_fn (s : ℝ) : ℝ := betaLaguerreMomentDrift (N n) α (cn n) (k + 1)
        (fun i ↦ Λ n i (clampT s) ω)
      have hS_cont (m : ℕ) : Continuous (S_fn m) := continuous_empiricalMoment_clamp hcontω m
      have hM_cont' : Continuous M_fn := hMcont.comp hclamp_cont
      have hF_cont : Continuous F_fn := by
        dsimp only [F_fn]
        simp_rw [betaLaguerreMomentDrift_def]
        exact (continuous_const.mul (hS_cont k)).add
          (continuous_const.mul (continuous_finsetSum (Finset.range (k + 1)) fun r _ ↦
            (hS_cont r).mul (hS_cont (k - r))))
      let Φ_fn (s : ℝ) : ℝ := M_fn s + ∫ τ in (0 : ℝ)..s, F_fn τ
      have hΦ_cont : ContinuousOn Φ_fn (Icc 0 T) :=
        hM_cont'.continuousOn.add ((intervalIntegral.continuousOn_primitive_interval
          hF_cont.continuousOn.integrableOn_Icc).mono (by rw [Set.uIcc_of_le hT]))
      have hEq_S : ∀ t ∈ Icc 0 T,
          S_fn (k + 1) t = S_fn (k + 1) 0 -
            ((k + 1 : ℕ) : ℝ) * (∫ s in (0 : ℝ)..t, S_fn (k + 1) s) + Φ_fn t := fun t ht ↦ by
        let tnn : ℝ≥0 := ⟨t, ht.1⟩
        have ht0 := hsdeω tnn
        have hi1 := integral_nnvolume_Iic_eq_intervalIntegral tnn (f := fun s ↦
          empiricalMoment (N n) (fun i ↦ Λ n i s ω) (k + 1)) (g := S_fn (k + 1))
          (fun s ↦ by dsimp only [S_fn]; rw [hclamp_eq (s : ℝ) s.2]; rfl)
        have hi2 := integral_nnvolume_Iic_eq_intervalIntegral tnn (f := fun s ↦
          betaLaguerreMomentDrift (N n) α (cn n) (k + 1) (fun i ↦ Λ n i s ω)) (g := F_fn)
          (fun s ↦ by dsimp only [F_fn]; rw [hclamp_eq (s : ℝ) s.2]; rfl)
        rw [show (tnn : ℝ) = t from rfl] at hi1 hi2
        rw [hi1, hi2] at ht0
        have hS0 : S_fn (k + 1) 0 = empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) (k + 1) := by
          dsimp only [S_fn]; rw [hclamp_eq 0 le_rfl]; rfl
        have hSt : S_fn (k + 1) t = empiricalMoment (N n) (fun i ↦ Λ n i ⟨t, ht.1⟩ ω) (k + 1) := by
          dsimp only [S_fn]; rw [hclamp_eq t ht.1]
        have hMt : M_fn t = betaLaguerreMomentMartingale (hB n) (k + 1) (Λ n) ⟨t, ht.1⟩ ω := by
          dsimp only [M_fn]; rw [hclamp_eq t ht.1]
        change S_fn (k + 1) t =
          S_fn (k + 1) 0 - ((k + 1 : ℕ) : ℝ) * (∫ s in (0 : ℝ)..t, S_fn (k + 1) s) +
            (M_fn t + ∫ τ in (0 : ℝ)..t, F_fn τ)
        rw [hS0, hSt, hMt]
        linarith [ht0]
      have hexp :=
        explicit_solution_of_integral_form hT (hS_cont (k + 1)).continuousOn hΦ_cont hEq_S
      have hSr_pt (r : ℕ) (hr : r ≤ k) {s : ℝ} (hs : s ∈ Icc 0 T) :
          |S_fn r s - limitMoment α c a r s| < η := by
        have hev := (ContinuousMap.dist_lt_iff hη_pos).mp (hR_lt r hr) ⟨s, hs⟩
        rw [Real.dist_eq, empiricalMomentPath_apply_of_continuous hcontω,
          limitMomentPath_apply] at hev
        simpa only [S_fn, hclamp_eq s hs.1] using hev
      have hSr_bdd (r : ℕ) (hr : r ≤ k) {s : ℝ} (hs : s ∈ Icc 0 T) :
          |S_fn r s| ≤ M r + 1 := by
        have h1 := (hSr_pt r hr hs).le.trans hη_le1
        have h2 := hM_le r s hs
        linarith [abs_sub_abs_le_abs_sub (S_fn r s) (limitMoment α c a r s)]
      have hcn_bdd : |cn n| ≤ |c| + 1 := by
        linarith [abs_sub_abs_le_abs_sub (cn n) c, hscn]
      let ΔF : ℝ := (C₁ + C₂) * η + errN n
      have hC1_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
      have hC2_nn : 0 ≤ C₂ := by
        dsimp only [C₂]
        exact add_nonneg (by positivity)
          (mul_nonneg (by positivity)
            (mul_nonneg zero_le_two (Finset.sum_nonneg fun r _ ↦ by linarith [hM_nn r])))
      have hΔF_nn : 0 ≤ ΔF := add_nonneg (mul_nonneg (add_nonneg hC1_nn hC2_nn) hη_pos.le)
        (herrN_nn n)
      have hF_diff {s : ℝ} (hs : s ∈ Icc 0 T) :
          |F_fn s - limitMomentForcing α c a (k + 1) s| ≤ ΔF := by
        have hSk := hSr_pt k le_rfl hs
        have hterm1 :
            |((k + 1 : ℕ) : ℝ) * (α + (k : ℝ)) * (S_fn k s - limitMoment α c a k s)| ≤ C₁ * η := by
          rw [abs_mul, abs_mul, Nat.abs_cast]
          have h1 : |α + (k : ℝ)| ≤ |α| + (k : ℝ) := (abs_add_le _ _).trans_eq
            (congrArg (|α| + ·) (abs_of_nonneg (Nat.cast_nonneg k)))
          have h2 := mul_le_mul_of_nonneg_left hSk.le
            (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * |α + (k : ℝ)|)
          have h3 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k + 1))) hη_pos.le
          exact h2.trans (h3.trans_eq (by dsimp only [C₁]))
        have hterm2 :
            |(cn n * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ)) * S_fn k s| ≤
              (|c| + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 * η +
                (|cn n| * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ)) * M k := by
          have hSk_le : |S_fn k s| ≤ M k + η := by
            linarith [abs_sub_abs_le_abs_sub (S_fn k s) (limitMoment α c a k s),
              hM_le k s hs, hSk]
          have hNn1 : (1 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hN n
          have hcn_div : |cn n| * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ) ≤
              (|c| + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 :=
            (div_le_self (by positivity) hNn1).trans
              (mul_le_mul_of_nonneg_right hcn_bdd (sq_nonneg _))
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ((k + 1 : ℕ) : ℝ)),
            Nat.abs_cast]
          calc
            (|cn n| * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ)) * |S_fn k s|
                ≤ (|cn n| * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ)) * (M k + η) :=
                  mul_le_mul_of_nonneg_left hSk_le (by positivity)
            _ = (|cn n| * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ)) * η +
                  (|cn n| * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ)) * M k := by ring
            _ ≤ (|c| + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 * η +
                  (|cn n| * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ)) * M k := by
                  gcongr
        let A_s := ∑ r ∈ Finset.range (k + 1), S_fn r s * S_fn (k - r) s
        let A_m :=
          ∑ r ∈ Finset.range (k + 1), limitMoment α c a r s * limitMoment α c a (k - r) s
        have hterm3 :
            |cn n * ((k + 1 : ℕ) : ℝ) * A_s - c * ((k + 1 : ℕ) : ℝ) * A_m| ≤
              (|c| + 1) * ((k + 1 : ℕ) : ℝ) *
                (2 * ∑ r ∈ Finset.range (k + 1), (M r + 1)) * η +
              |cn n - c| * ((k + 1 : ℕ) : ℝ) * Mprod := by
          have hsplit : cn n * ((k + 1 : ℕ) : ℝ) * A_s - c * ((k + 1 : ℕ) : ℝ) * A_m =
              cn n * ((k + 1 : ℕ) : ℝ) * (A_s - A_m) +
                (cn n - c) * ((k + 1 : ℕ) : ℝ) * A_m := by ring
          have hA_diff : |A_s - A_m| ≤
              (∑ r ∈ Finset.range (k + 1), (M r + 1 + M (k - r))) * η := by
            rw [show A_s - A_m = ∑ r ∈ Finset.range (k + 1),
                (S_fn r s * S_fn (k - r) s - limitMoment α c a r s * limitMoment α c a (k - r) s)
              from by simp only [A_s, A_m, Finset.sum_sub_distrib]]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hkr : k - r ≤ k := Nat.sub_le k r
            have hd : S_fn r s * S_fn (k - r) s -
                limitMoment α c a r s * limitMoment α c a (k - r) s =
                S_fn r s * (S_fn (k - r) s - limitMoment α c a (k - r) s) +
                  (S_fn r s - limitMoment α c a r s) * limitMoment α c a (k - r) s := by ring
            rw [hd]
            have h1 := mul_le_mul (hSr_bdd r hrk hs) (hSr_pt (k - r) hkr hs).le
              (abs_nonneg _) (by linarith [hM_nn r])
            have h2 := mul_le_mul (hSr_pt r hrk hs).le (hM_le (k - r) s hs)
              (abs_nonneg _) hη_pos.le
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; linarith)
          have hsum_sym : ∑ r ∈ Finset.range (k + 1), (M r + 1 + M (k - r)) ≤
              2 * ∑ r ∈ Finset.range (k + 1), (M r + 1) := by
            have hrev : ∑ r ∈ Finset.range (k + 1), M (k - r) =
                ∑ r ∈ Finset.range (k + 1), M r := by
              refine Finset.sum_bij (fun r _ ↦ k - r)
                (fun r hr ↦ Finset.mem_range.mpr (by
                  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); omega))
                (fun r₁ hr₁ r₂ hr₂ h ↦ by
                  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
                  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂); omega)
                (fun r hr ↦ ⟨k - r, Finset.mem_range.mpr (by
                  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); omega), by
                  have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr); omega⟩)
                (fun _ _ ↦ rfl)
            simp_rw [Finset.sum_add_distrib]
            rw [hrev, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            linarith
          have hA_m : |A_m| ≤ Mprod := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
            rw [abs_mul]
            exact mul_le_mul (hM_le r s hs) (hM_le (k - r) s hs)
              (abs_nonneg _) (hM_nn r)
          rw [hsplit]
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul, Nat.abs_cast]
            have h_left : |cn n| * ((k + 1 : ℕ) : ℝ) * |A_s - A_m| ≤
                (|c| + 1) * ((k + 1 : ℕ) : ℝ) *
                  ((2 * ∑ r ∈ Finset.range (k + 1), (M r + 1)) * η) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hcn_bdd (Nat.cast_nonneg _))
                (hA_diff.trans (mul_le_mul_of_nonneg_right hsum_sym hη_pos.le))
                (abs_nonneg _) (by positivity)
            exact h_left.trans_eq (by ring)
          · rw [abs_mul, abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left hA_m
              (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
        have hF_sub : F_fn s - limitMomentForcing α c a (k + 1) s =
            ((k + 1 : ℕ) : ℝ) * (α + (k : ℝ)) * (S_fn k s - limitMoment α c a k s) -
              (cn n * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ)) * S_fn k s +
              (cn n * ((k + 1 : ℕ) : ℝ) * A_s - c * ((k + 1 : ℕ) : ℝ) * A_m) := by
          dsimp only [F_fn, A_s, A_m, S_fn]
          rw [betaLaguerreMomentDrift_def, limitMomentForcing_succ]
          simp only [Nat.add_sub_cancel]
          push_cast; ring
        have htri : |F_fn s - limitMomentForcing α c a (k + 1) s| ≤
            |((k + 1 : ℕ) : ℝ) * (α + (k : ℝ)) * (S_fn k s - limitMoment α c a k s)| +
              |(cn n * ((k + 1 : ℕ) : ℝ) ^ 2 / (N n : ℝ)) * S_fn k s| +
              |cn n * ((k + 1 : ℕ) : ℝ) * A_s - c * ((k + 1 : ℕ) : ℝ) * A_m| := by
          rw [hF_sub]
          exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        have hC2_eq : (|c| + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 * η +
            (|c| + 1) * ((k + 1 : ℕ) : ℝ) *
              (2 * ∑ r ∈ Finset.range (k + 1), (M r + 1)) * η = C₂ * η := by
          dsimp only [C₂]; ring
        linarith [htri, hterm1, hterm2, hterm3, hC2_eq]
      have hΦ_diff {s : ℝ} (hs : s ∈ Icc 0 T) :
          |Φ_fn s - ∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ| ≤ ε / 8 + T * ΔF := by
        have hF_sub_int : IntervalIntegrable
            (fun τ ↦ F_fn τ - limitMomentForcing α c a (k + 1) τ) volume 0 s :=
          (hF_cont.sub (continuous_limitMomentForcing α c a (k + 1))).intervalIntegrable 0 s
        have hint_le : |∫ τ in (0 : ℝ)..s, (F_fn τ - limitMomentForcing α c a (k + 1) τ)| ≤
            T * ΔF := by
          calc
            |∫ τ in (0 : ℝ)..s, (F_fn τ - limitMomentForcing α c a (k + 1) τ)|
                ≤ ∫ τ in (0 : ℝ)..s, |F_fn τ - limitMomentForcing α c a (k + 1) τ| :=
                  intervalIntegral.abs_integral_le_integral_abs hs.1
            _ ≤ ∫ _ in (0 : ℝ)..s, ΔF := by
                  refine intervalIntegral.integral_mono_on hs.1 hF_sub_int.abs
                    (intervalIntegrable_const) fun τ hτ ↦ hF_diff ⟨hτ.1, hτ.2.trans hs.2⟩
            _ = s * ΔF := by simp
            _ ≤ T * ΔF := mul_le_mul_of_nonneg_right hs.2 hΔF_nn
        have hsub_eq : (∫ τ in (0 : ℝ)..s, F_fn τ) -
            (∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ) =
            ∫ τ in (0 : ℝ)..s, (F_fn τ - limitMomentForcing α c a (k + 1) τ) :=
          (intervalIntegral.integral_sub (hF_cont.intervalIntegrable 0 s)
            ((continuous_limitMomentForcing α c a (k + 1)).intervalIntegrable 0 s)).symm
        have hM_s : |M_fn s| < ε / 8 := by
          simpa only [M_fn, hclamp_eq s hs.1] using hM_pt hs
        dsimp only [Φ_fn]
        calc
          |(M_fn s + ∫ τ in (0 : ℝ)..s, F_fn τ) -
              ∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ|
              = |M_fn s + ((∫ τ in (0 : ℝ)..s, F_fn τ) -
                  ∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ)| := by ring_nf
          _ ≤ |M_fn s| + |∫ τ in (0 : ℝ)..s, (F_fn τ - limitMomentForcing α c a (k + 1) τ)| := by
                rw [hsub_eq]; exact abs_add_le _ _
          _ ≤ ε / 8 + T * ΔF := add_le_add hM_s.le hint_le
      have hdist_le :
          dist (empiricalMomentPath T (Λ n) (k + 1) ω) (limitMomentPath α c a (k + 1) T) ≤
            7 * ε / 8 := by
        refine ContinuousMap.dist_le (by positivity) |>.mpr fun t ↦ ?_
        rw [Real.dist_eq, empiricalMomentPath_apply_of_continuous hcontω, limitMomentPath_apply]
        have ht : t.1 ∈ Icc 0 T := t.2
        have hSt_eq : empiricalMoment (N n) (fun i ↦ Λ n i ⟨t.1, ht.1⟩ ω) (k + 1) =
            S_fn (k + 1) 0 * Real.exp (-((k + 1 : ℕ) : ℝ) * t.1) + Φ_fn t.1 -
              ((k + 1 : ℕ) : ℝ) *
                (∫ s in (0 : ℝ)..t.1, Φ_fn s * Real.exp (((k + 1 : ℕ) : ℝ) * s)) *
                  Real.exp (-((k + 1 : ℕ) : ℝ) * t.1) := by
          simpa only [S_fn, hclamp_eq t.1 ht.1] using hexp t.1 ht
        have hm_eq : limitMoment α c a (k + 1) t.1 =
            a (k + 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * t.1) +
              (∫ s in (0 : ℝ)..t.1, limitMomentForcing α c a (k + 1) s) -
              ((k + 1 : ℕ) : ℝ) *
                (∫ s in (0 : ℝ)..t.1,
                  (∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ) *
                    Real.exp (((k + 1 : ℕ) : ℝ) * s)) *
                  Real.exp (-((k + 1 : ℕ) : ℝ) * t.1) := by
          rw [limitMoment_succ, odeFirstOrderSol_eq_sub_iterated_integral
            (continuous_limitMomentForcing α c a (k + 1)) ((k + 1 : ℕ) : ℝ) (a (k + 1)) t.1]
        have htermA : |(S_fn (k + 1) 0 - a (k + 1)) * Real.exp (-((k + 1 : ℕ) : ℝ) * t.1)| ≤
            ε / 8 := by
          have hexp1 : Real.exp (-((k + 1 : ℕ) : ℝ) * t.1) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) ht.1)
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hS0_eq : S_fn (k + 1) 0 =
              empiricalMoment (N n) (fun i ↦ Λ n i 0 ω) (k + 1) := by
            dsimp only [S_fn]; rw [hclamp_eq 0 le_rfl]; rfl
          have h0_lt' : |S_fn (k + 1) 0 - a (k + 1)| < ε / 8 := by rw [hS0_eq]; exact h0_lt
          exact (mul_le_of_le_one_right (abs_nonneg _) hexp1).trans h0_lt'.le
        have htermB : |Φ_fn t.1 - ∫ s in (0 : ℝ)..t.1, limitMomentForcing α c a (k + 1) s| ≤
            ε / 8 + T * ΔF := hΦ_diff ht
        have htermC :
            |((k + 1 : ℕ) : ℝ) *
                (∫ s in (0 : ℝ)..t.1,
                  (Φ_fn s - ∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ) *
                    Real.exp (((k + 1 : ℕ) : ℝ) * s)) *
                  Real.exp (-((k + 1 : ℕ) : ℝ) * t.1)| ≤ ε / 8 + T * ΔF := by
          let Φ_lim (s : ℝ) : ℝ := ∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ
          have hΦ_lim_cont : Continuous Φ_lim :=
            continuous_iff_continuousAt.mpr fun s ↦
              (intervalIntegral.integral_hasDerivAt_right
                ((continuous_limitMomentForcing α c a (k + 1)).intervalIntegrable 0 s)
                ((continuous_limitMomentForcing α c a (k + 1)).stronglyMeasurableAtFilter
                  volume (𝓝 s))
                (continuous_limitMomentForcing α c a (k + 1)).continuousAt).continuousAt
          have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (((k + 1 : ℕ) : ℝ) * s)) :=
            Real.continuous_exp.comp (continuous_const.mul continuous_id)
          have hsub_cont : ContinuousOn (fun s ↦ (Φ_fn s - Φ_lim s) *
              Real.exp (((k + 1 : ℕ) : ℝ) * s)) (Icc 0 T) :=
            (hΦ_cont.sub hΦ_lim_cont.continuousOn).mul hexp_cont.continuousOn
          have hsub_int : IntervalIntegrable (fun s ↦ (Φ_fn s - Φ_lim s) *
              Real.exp (((k + 1 : ℕ) : ℝ) * s)) volume 0 t.1 :=
            (hsub_cont.mono (by rw [Set.uIcc_of_le ht.1]
                                exact Icc_subset_Icc_right ht.2)).intervalIntegrable
          have hint_bound :
              |∫ s in (0 : ℝ)..t.1, (Φ_fn s - Φ_lim s) * Real.exp (((k + 1 : ℕ) : ℝ) * s)| ≤
                (ε / 8 + T * ΔF) * ∫ s in (0 : ℝ)..t.1, Real.exp (((k + 1 : ℕ) : ℝ) * s) := by
            calc
              |∫ s in (0 : ℝ)..t.1, (Φ_fn s - Φ_lim s) * Real.exp (((k + 1 : ℕ) : ℝ) * s)|
                  ≤ ∫ s in (0 : ℝ)..t.1, |(Φ_fn s - Φ_lim s) * Real.exp (((k + 1 : ℕ) : ℝ) * s)| :=
                    intervalIntegral.abs_integral_le_integral_abs ht.1
              _ ≤ ∫ s in (0 : ℝ)..t.1, (ε / 8 + T * ΔF) * Real.exp (((k + 1 : ℕ) : ℝ) * s) := by
                    refine intervalIntegral.integral_mono_on ht.1 hsub_int.abs
                      (continuous_const.mul hexp_cont |>.intervalIntegrable 0 t.1) fun s hs ↦ ?_
                    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
                    exact mul_le_mul_of_nonneg_right (hΦ_diff ⟨hs.1, hs.2.trans ht.2⟩)
                      (Real.exp_pos _).le
              _ = (ε / 8 + T * ΔF) * ∫ s in (0 : ℝ)..t.1, Real.exp (((k + 1 : ℕ) : ℝ) * s) :=
                    intervalIntegral.integral_const_mul _ _
          rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
          calc
            ((k + 1 : ℕ) : ℝ) *
                |∫ s in (0 : ℝ)..t.1, (Φ_fn s - Φ_lim s) * Real.exp (((k + 1 : ℕ) : ℝ) * s)| *
                  Real.exp (-((k + 1 : ℕ) : ℝ) * t.1)
                ≤ ((k + 1 : ℕ) : ℝ) * ((ε / 8 + T * ΔF) *
                    ∫ s in (0 : ℝ)..t.1, Real.exp (((k + 1 : ℕ) : ℝ) * s)) *
                      Real.exp (-((k + 1 : ℕ) : ℝ) * t.1) := by
                    gcongr
            _ = (ε / 8 + T * ΔF) * (((k + 1 : ℕ) : ℝ) *
                    (∫ s in (0 : ℝ)..t.1, Real.exp (((k + 1 : ℕ) : ℝ) * s)) *
                      Real.exp (-((k + 1 : ℕ) : ℝ) * t.1)) := by ring
            _ ≤ (ε / 8 + T * ΔF) * 1 :=
                  mul_le_mul_of_nonneg_left integral_exp_scaled_le_one
                    (add_nonneg (by positivity) (mul_nonneg hT hΔF_nn))
            _ = ε / 8 + T * ΔF := mul_one _
        have hI1 : IntervalIntegrable
            (fun s ↦ Φ_fn s * Real.exp (((k + 1 : ℕ) : ℝ) * s)) volume 0 t.1 := by
          have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (((k + 1 : ℕ) : ℝ) * s)) :=
            Real.continuous_exp.comp (continuous_const.mul continuous_id)
          exact ((hΦ_cont.mul hexp_cont.continuousOn).mono
            (by rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
        have hI2 : IntervalIntegrable
            (fun s ↦ (∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ) *
              Real.exp (((k + 1 : ℕ) : ℝ) * s)) volume 0 t.1 := by
          have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (((k + 1 : ℕ) : ℝ) * s)) :=
            Real.continuous_exp.comp (continuous_const.mul continuous_id)
          have hlim_cont : Continuous (fun s ↦
              ∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ) :=
            continuous_iff_continuousAt.mpr fun s ↦
              (intervalIntegral.integral_hasDerivAt_right
                ((continuous_limitMomentForcing α c a (k + 1)).intervalIntegrable 0 s)
                ((continuous_limitMomentForcing α c a (k + 1)).stronglyMeasurableAtFilter
                  volume (𝓝 s))
                (continuous_limitMomentForcing α c a (k + 1)).continuousAt).continuousAt
          exact (hlim_cont.mul hexp_cont).intervalIntegrable 0 t.1
        have hsub_ints :
            (∫ s in (0 : ℝ)..t.1, Φ_fn s * Real.exp (((k + 1 : ℕ) : ℝ) * s)) -
              (∫ s in (0 : ℝ)..t.1,
                (∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ) *
                  Real.exp (((k + 1 : ℕ) : ℝ) * s)) =
              ∫ s in (0 : ℝ)..t.1,
                (Φ_fn s - ∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ) *
                  Real.exp (((k + 1 : ℕ) : ℝ) * s) := by
          rw [← intervalIntegral.integral_sub hI1 hI2]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring
        have hdiff_eq :
            empiricalMoment (N n) (fun i ↦ Λ n i ⟨t.1, ht.1⟩ ω) (k + 1) -
              limitMoment α c a (k + 1) t.1 =
              (S_fn (k + 1) 0 - a (k + 1)) * Real.exp (-((k + 1 : ℕ) : ℝ) * t.1) +
                (Φ_fn t.1 - ∫ s in (0 : ℝ)..t.1, limitMomentForcing α c a (k + 1) s) -
                ((k + 1 : ℕ) : ℝ) *
                  (∫ s in (0 : ℝ)..t.1,
                    (Φ_fn s - ∫ τ in (0 : ℝ)..s, limitMomentForcing α c a (k + 1) τ) *
                      Real.exp (((k + 1 : ℕ) : ℝ) * s)) *
                    Real.exp (-((k + 1 : ℕ) : ℝ) * t.1) := by
          rw [hSt_eq, hm_eq, ← hsub_ints]; ring
        have h2Tη : 2 * T * ((C₁ + C₂) * η) ≤ ε / 4 := by
          have h1 : η ≤ ε / (4 * denom) := min_le_right _ _
          have h2 : 2 * T * (C₁ + C₂) ≤ denom := by dsimp only [denom]; linarith
          calc
            2 * T * ((C₁ + C₂) * η) = (2 * T * (C₁ + C₂)) * η := by ring
            _ ≤ denom * (ε / (4 * denom)) := by gcongr
            _ = ε / 4 := by field_simp [hdenom_pos.ne']
        have h2TΔ : 2 * T * ΔF ≤ ε / 2 := by
          dsimp only [ΔF]; linarith [h2Tη, hsc]
        rw [hdiff_eq]
        exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))
      exact not_lt_of_ge hω (hdist_le.trans_lt (by linarith))
    calc
      (P n) {ω | ε ≤ dist (empiricalMomentPath T (Λ n) (k + 1) ω)
          (limitMomentPath α c a (k + 1) T)}
          ≤ (P n) (Null n ∪ E0 n ∪ EM n ∪ ⋃ r ∈ Finset.range (k + 1), ER n r) :=
            measure_mono hsub
      _ ≤ (P n) (Null n) + (P n) (E0 n) + (P n) (EM n) +
            (P n) (⋃ r ∈ Finset.range (k + 1), ER n r) := by
          grw [measure_union_le, measure_union_le, measure_union_le]
      _ ≤ (P n) (E0 n) + (P n) (EM n) + ∑ r ∈ Finset.range (k + 1), (P n) (ER n r) := by
          rw [hNull_zero, zero_add]
          gcongr
          exact measure_biUnion_finset_le _ _

/-- **Process-level empirical moment convergence** for the canonical high-temperature schedule
`β = 2 * c / N` under process-level **H1**. -/
theorem tendsto_prob_empiricalMomentPath {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    (hN : ∀ n, 0 < N n) (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} (hc : 0 < c) {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (2 * c / (N n : ℝ)) (Λ n))
    {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1Process P N Λ a) {T : ℝ} (hT : 0 ≤ T) :
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n) {ω | ε ≤ dist (empiricalMomentPath T (Λ n) k ω)
        (limitMomentPath α c a k T)}) atTop (𝓝 0) :=
  tendsto_prob_empiricalMomentPath_of_bdd hN hN_top hB hcB
    (fun n ↦ div_nonneg (mul_nonneg zero_le_two hc.le) (Nat.cast_nonneg _))
    (by
      refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
      have hNn0 : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN n).ne'
      field_simp [hNn0])
    hΛ hH1 hT

/-- **Process-level empirical moment convergence** under deterministic initial conditions **H1**. -/
theorem tendsto_prob_empiricalMomentPath_of_H1 {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    (hN : ∀ n, 0 < N n) (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} (hc : 0 < c) {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (2 * c / (N n : ℝ)) (Λ n))
    {x₀ : ∀ n, Fin (N n) → ℝ} {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1 N x₀ a)
    (hinit : ∀ n i, Λ n i 0 =ᵐ[P n] fun _ ↦ x₀ n i) {T : ℝ} (hT : 0 ≤ T) :
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n) {ω | ε ≤ dist (empiricalMomentPath T (Λ n) k ω)
        (limitMomentPath α c a k T)}) atTop (𝓝 0) :=
  have := fun n ↦ (hB n).isProbabilityMeasure
  tendsto_prob_empiricalMomentPath hN hN_top hB hcB hc hΛ (hH1.toProcess hN hinit) hT

end MomentConvergence

/-! ### Section 3: Nonnegativity, Product Inequality, and Theorem 3.6 (`thm:main-H1-H2`) -/

section ProcessConvergence

private lemma limitMoment_nonneg_of_moments_tendsto {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    (hN : ∀ n, 0 < N n) (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n)
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1Process P N Λ a) :
    ∀ (k : ℕ) (t : ℝ), 0 ≤ t → 0 ≤ limitMoment α c a k t := by
  intro k t ht
  by_contra hneg
  push Not at hneg
  let ε : ℝ := -limitMoment α c a k t / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have htend := tendsto_prob_empiricalMomentPath_of_bdd hN hN_top hB hcB hβ_nn hc_lim hΛ hH1 ht k
    ε hε
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  have := (hB n).isProbabilityMeasure
  let A : Set (Ω n) :=
    {ω | ε ≤ dist (empiricalMomentPath t (Λ n) k ω) (limitMomentPath α c a k t)}
  let G : Set (Ω n) := {ω | (∀ i, Continuous (fun s ↦ Λ n i s ω)) ∧
    (∀ s : ℝ≥0, (fun i ↦ Λ n i s ω) ∈ weylChamberB (N n))}
  have hG : P n Gᶜ = 0 := by
    change P n {ω | ¬ _} = 0
    rw [← ae_iff]
    exact (ae_all_iff.mpr (hΛ n).ae_continuous).and (hΛ n).ae_weylChamberB
  have hne : (G \ A).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have h1 : P n Set.univ ≤ P n A + P n Gᶜ := by
      calc
        P n Set.univ ≤ P n (G ∪ Gᶜ) := measure_mono (fun _ _ ↦ em _)
        _ ≤ P n A + P n Gᶜ := (measure_union_le _ _).trans (add_le_add (measure_mono hemp) le_rfl)
    rw [hG, add_zero, measure_univ] at h1
    exact not_lt_of_ge h1 hn
  obtain ⟨ω, hωG, hωA⟩ := hne
  have hdist_lt : dist (empiricalMomentPath t (Λ n) k ω) (limitMomentPath α c a k t) < ε :=
    lt_of_not_ge hωA
  have hpt := (ContinuousMap.dist_lt_iff hε).mp hdist_lt ⟨t, ⟨ht, le_rfl⟩⟩
  rw [Real.dist_eq, empiricalMomentPath_apply_of_continuous hωG.1, limitMomentPath_apply] at hpt
  dsimp only at hpt
  have hnn : 0 ≤ empiricalMoment (N n) (fun i ↦ Λ n i ⟨t, ht⟩ ω) k :=
    empiricalMoment_nonneg (hωG.2 ⟨t, ht⟩).1 k
  dsimp only [ε] at hpt
  linarith [(abs_lt.mp hpt).2]

/-- **Nonnegativity of limiting moments under H1** (`0 ≤ m_k(t)` for all `k` and `t ≥ 0`). -/
theorem limitMoment_nonneg_of_H1 {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    (hN : ∀ n, 0 < N n) (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n)
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1Process P N Λ a) :
    ∀ (k : ℕ) (t : ℝ), 0 ≤ t → 0 ≤ limitMoment α c a k t :=
  limitMoment_nonneg_of_moments_tendsto hN hN_top hB hcB hβ_nn hc_lim hΛ hH1

/-- **Chebyshev product inequality for limiting moments under H1**:
$m_i(t) m_j(t) \le m_{i+j}(t)$ for all $i, j \in \mathbb{N}$ and $t \ge 0$. -/
theorem limitMoment_mul_le_of_H1 {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    (hN : ∀ n, 0 < N n) (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n)
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1Process P N Λ a) :
    ∀ (i j : ℕ) (t : ℝ), 0 ≤ t →
      limitMoment α c a i t * limitMoment α c a j t ≤ limitMoment α c a (i + j) t := by
  intro i j t ht
  by_contra hlt
  push Not at hlt
  let δ : ℝ := (limitMoment α c a i t * limitMoment α c a j t - limitMoment α c a (i + j) t) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let K : ℝ := |limitMoment α c a i t| + |limitMoment α c a j t| + 2
  let η : ℝ := min 1 (δ / K)
  have hK : 0 < K := by positivity
  have hη : 0 < η := lt_min zero_lt_one (div_pos hδ hK)
  have ht1 := tendsto_prob_empiricalMomentPath_of_bdd hN hN_top hB hcB hβ_nn hc_lim hΛ hH1 ht i η hη
  have ht2 := tendsto_prob_empiricalMomentPath_of_bdd hN hN_top hB hcB hβ_nn hc_lim hΛ hH1 ht j η hη
  have ht3 := tendsto_prob_empiricalMomentPath_of_bdd hN hN_top hB hcB hβ_nn hc_lim hΛ hH1 ht
    (i + j) η hη
  have hsum : Tendsto (fun n ↦
      (P n) {ω | η ≤ dist (empiricalMomentPath t (Λ n) i ω) (limitMomentPath α c a i t)} +
      (P n) {ω | η ≤ dist (empiricalMomentPath t (Λ n) j ω) (limitMomentPath α c a j t)} +
      (P n) {ω | η ≤ dist (empiricalMomentPath t (Λ n) (i + j) ω)
        (limitMomentPath α c a (i + j) t)}) atTop (𝓝 0) := by
    simpa only [add_zero] using (ht1.add ht2).add ht3
  obtain ⟨n, hn⟩ := (hsum.eventually (gt_mem_nhds zero_lt_one)).exists
  have := (hB n).isProbabilityMeasure
  let A₁ : Set (Ω n) :=
    {ω | η ≤ dist (empiricalMomentPath t (Λ n) i ω) (limitMomentPath α c a i t)}
  let A₂ : Set (Ω n) :=
    {ω | η ≤ dist (empiricalMomentPath t (Λ n) j ω) (limitMomentPath α c a j t)}
  let A₃ : Set (Ω n) :=
    {ω | η ≤ dist (empiricalMomentPath t (Λ n) (i + j) ω) (limitMomentPath α c a (i + j) t)}
  let G : Set (Ω n) := {ω | (∀ r, Continuous (fun s ↦ Λ n r s ω)) ∧
    (∀ s : ℝ≥0, (fun r ↦ Λ n r s ω) ∈ weylChamberB (N n))}
  have hG : P n Gᶜ = 0 := by
    change P n {ω | ¬ _} = 0
    rw [← ae_iff]
    exact (ae_all_iff.mpr (hΛ n).ae_continuous).and (hΛ n).ae_weylChamberB
  have hne : (G \ (A₁ ∪ A₂ ∪ A₃)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have h1 : P n Set.univ ≤ P n A₁ + P n A₂ + P n A₃ + P n Gᶜ := by
      calc
        P n Set.univ ≤ P n (G ∪ Gᶜ) := measure_mono (fun _ _ ↦ em _)
        _ ≤ P n (A₁ ∪ A₂ ∪ A₃) + P n Gᶜ :=
            (measure_union_le _ _).trans (add_le_add (measure_mono hemp) le_rfl)
        _ ≤ P n A₁ + P n A₂ + P n A₃ + P n Gᶜ := by grw [measure_union_le, measure_union_le]
    rw [hG, add_zero, measure_univ] at h1
    exact not_lt_of_ge h1 hn
  obtain ⟨ω, hωG, hωA⟩ := hne
  simp only [mem_union, not_or] at hωA
  rcases hωA with ⟨⟨hω1, hω2⟩, hω3⟩
  have hpt (m : ℕ) (hm : ¬ η ≤ dist (empiricalMomentPath t (Λ n) m ω)
      (limitMomentPath α c a m t)) :
      |empiricalMoment (N n) (fun r ↦ Λ n r ⟨t, ht⟩ ω) m - limitMoment α c a m t| < η := by
    have h := (ContinuousMap.dist_lt_iff hη).mp (lt_of_not_ge hm) ⟨t, ⟨ht, le_rfl⟩⟩
    rw [Real.dist_eq, empiricalMomentPath_apply_of_continuous hωG.1, limitMomentPath_apply] at h
    exact h
  have hi := hpt i hω1
  have hj := hpt j hω2
  have hij := hpt (i + j) hω3
  have hmul_emp := empiricalMoment_mul_le (hN n) (hωG.2 ⟨t, ht⟩).1 i j
  let si := empiricalMoment (N n) (fun r ↦ Λ n r ⟨t, ht⟩ ω) i
  let sj := empiricalMoment (N n) (fun r ↦ Λ n r ⟨t, ht⟩ ω) j
  let sij := empiricalMoment (N n) (fun r ↦ Λ n r ⟨t, ht⟩ ω) (i + j)
  let mi := limitMoment α c a i t
  let mj := limitMoment α c a j t
  let mij := limitMoment α c a (i + j) t
  have hsi_le : |si| ≤ |mi| + 1 := by
    linarith [abs_sub_abs_le_abs_sub si mi, hi, min_le_left (1 : ℝ) (δ / K)]
  have hprod_err : |si * sj - mi * mj| ≤ η * (|mi| + |mj| + 1) := by
    have hsplit : si * sj - mi * mj = si * (sj - mj) + (si - mi) * mj := by ring
    rw [hsplit]
    have h1 := mul_le_mul hsi_le hj.le (abs_nonneg _) (by positivity)
    have h2 : |si - mi| * |mj| ≤ η * |mj| := mul_le_mul_of_nonneg_right hi.le (abs_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith
  have hηK : η * K ≤ δ := by
    calc
      η * K ≤ (δ / K) * K := mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = δ := div_mul_cancel₀ δ hK.ne'
  have hcomb : |si * sj - mi * mj| + |sij - mij| < δ := by
    have hK_eq : K = (|mi| + |mj| + 1) + 1 := by dsimp only [K]; ring
    linarith [hprod_err, hij, hηK]
  have hdiff_lt : mi * mj - mij ≤ |si * sj - mi * mj| + |sij - mij| := by
    linarith [le_abs_self (si * sj - mi * mj), neg_le_abs (si * sj - mi * mj),
      le_abs_self (sij - mij), neg_le_abs (sij - mij), hmul_emp]
  linarith [hdiff_lt, hcomb, show mi * mj - mij = 2 * δ by dsimp only [δ]; ring]

private lemma nonneg_of_tendsto_mul_natCast {N : ℕ → ℕ} {c : ℝ} {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n)
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c))) : 0 ≤ c := by
  have hcn : Tendsto (fun n ↦ β n * (N n : ℝ) / 2) atTop (𝓝 c) := by
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hc_lim.div_const 2
  exact ge_of_tendsto hcn (.of_forall fun n ↦ div_nonneg (mul_nonneg (hβ_nn n) (Nat.cast_nonneg _))
    zero_le_two)

/-- **Uniform upper bound `m_k(t) ≤ Λ_k`** on `[0, ∞)` derived from **H1** without an external
Chebyshev product hypothesis. -/
theorem limitMoment_le_momentBoundSeq_of_H1 {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    (hN : ∀ n, 0 < N n) (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} (hα : 0 ≤ α) {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n)
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1Process P N Λ a) :
    ∀ (k : ℕ) (t : ℝ), 0 ≤ t → limitMoment α c a k t ≤ momentBoundSeq α c a k :=
  limitMoment_le_momentBoundSeq hα (nonneg_of_tendsto_mul_natCast hβ_nn hc_lim)
    (limitMoment_mul_le_of_H1 hN hN_top hB hcB hβ_nn hc_lim hΛ hH1)

/-- **Unique Stieltjes-determinate probability measure realizing the limiting moments $m_k(t)$**
under **H1** and **H2**. -/
theorem existsUnique_limitMeasure_of_H1_H2 {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    [∀ n, NeZero (N n)] (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} (hα : 0 < α) {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n)
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1Process P N Λ a)
    (hH2 : SatisfiesMomentBoundCarleman α c a) :
    ∀ t ≥ 0, ∃! μ : ProbabilityMeasure ℝ,
      IsMomentDeterminateOn (Ici (0 : ℝ)) (μ : Measure ℝ) ∧
      ∀ k : ℕ, ∫ x, x ^ k ∂(μ : Measure ℝ) = limitMoment α c a k t := by
  have hN (n : ℕ) : 0 < N n := NeZero.pos (N n)
  have hc_nn : 0 ≤ c := nonneg_of_tendsto_mul_natCast hβ_nn hc_lim
  have hmul := limitMoment_mul_le_of_H1 hN hN_top hB hcB hβ_nn hc_lim hΛ hH1
  intro t ht
  have hcarl := satisfiesCarlemanSeries_sqrt_limitMoment hα hc_nn hH2 hmul ht
  have hex_step (m : ℕ) : ∃ n : ℕ, ∃ ω : Ω n,
      (∀ i, Continuous (fun s ↦ Λ n i s ω)) ∧
      (∀ s : ℝ≥0, (fun i ↦ Λ n i s ω) ∈ weylChamberB (N n)) ∧
      ∀ k ≤ m, |empiricalMoment (N n) (fun i ↦ Λ n i ⟨t, ht⟩ ω) k - limitMoment α c a k t| <
        1 / ((m : ℝ) + 1) := by
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range (m + 1),
        (P n) {ω | δ ≤ dist (empiricalMomentPath t (Λ n) k ω) (limitMomentPath α c a k t)})
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.range (m + 1)) fun k _ ↦
          tendsto_prob_empiricalMomentPath_of_bdd hN hN_top hB hcB hβ_nn hc_lim hΛ hH1 ht k δ hδ
    obtain ⟨n, hn⟩ := (hsum.eventually (gt_mem_nhds zero_lt_one)).exists
    have := (hB n).isProbabilityMeasure
    let G : Set (Ω n) := {ω | (∀ i, Continuous (fun s ↦ Λ n i s ω)) ∧
      (∀ s : ℝ≥0, (fun i ↦ Λ n i s ω) ∈ weylChamberB (N n))}
    have hG : P n Gᶜ = 0 := by
      change P n {ω | ¬ _} = 0
      rw [← ae_iff]
      exact (ae_all_iff.mpr (hΛ n).ae_continuous).and (hΛ n).ae_weylChamberB
    let Bad : Set (Ω n) := ⋃ k ∈ Finset.range (m + 1),
      {ω | δ ≤ dist (empiricalMomentPath t (Λ n) k ω) (limitMomentPath α c a k t)}
    have hne : (G \ Bad).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have h1 : P n Set.univ ≤ P n Bad + P n Gᶜ := by
        calc
          P n Set.univ ≤ P n (G ∪ Gᶜ) := measure_mono (fun _ _ ↦ em _)
          _ ≤ P n Bad + P n Gᶜ :=
              (measure_union_le _ _).trans (add_le_add (measure_mono hemp) le_rfl)
      have h2 : P n Bad ≤ ∑ k ∈ Finset.range (m + 1),
          (P n) {ω | δ ≤ dist (empiricalMomentPath t (Λ n) k ω) (limitMomentPath α c a k t)} :=
        measure_biUnion_finset_le _ _
      rw [hG, add_zero, measure_univ] at h1
      exact not_lt_of_ge (h1.trans h2) hn
    obtain ⟨ω, hωG, hωB⟩ := hne
    refine ⟨n, ω, hωG.1, hωG.2, fun k hk ↦ ?_⟩
    have hlt : dist (empiricalMomentPath t (Λ n) k ω) (limitMomentPath α c a k t) < δ := by
      by_contra hge
      exact hωB (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), not_lt.mp hge⟩)
    have hpt := (ContinuousMap.dist_lt_iff hδ).mp hlt ⟨t, ⟨ht, le_rfl⟩⟩
    rw [Real.dist_eq, empiricalMomentPath_apply_of_continuous hωG.1, limitMomentPath_apply] at hpt
    exact hpt
  choose φ ω _ hωW hωclose using hex_step
  let ρ : ℕ → ProbabilityMeasure ℝ :=
    fun m ↦ empiricalMeasureOfFintype (fun i ↦ Λ (φ m) i ⟨t, ht⟩ (ω m))
  have hρ_lim (k : ℕ) :
      Tendsto (fun m ↦ ∫ x, x ^ k ∂(ρ m : Measure ℝ)) atTop (𝓝 (limitMoment α c a k t)) := by
    simp_rw [ρ, integral_pow_empiricalMeasureOfFintype]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨max k M, fun m hm ↦ ?_⟩
    have h1 : 1 / ((m : ℝ) + 1) < ε := by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm1 : 1 / ε < (m : ℝ) + 1 :=
        hM.trans_le (by exact_mod_cast ((le_max_right k M).trans hm).trans (Nat.le_succ m))
      rw [div_lt_iff₀ hm_pos]
      have h2 := (div_lt_iff₀ hε).mp hm1
      linarith
    rw [Real.dist_eq]
    exact (hωclose m k ((le_max_left k M).trans hm)).trans h1
  obtain ⟨μ, hdet, hmom, _⟩ :=
    ProbabilityMeasure.exists_tendsto_of_tendsto_integral_pow_of_stieltjesCarleman
      (.of_forall fun m ↦ empiricalMeasureOfFintype_apply_Iio_zero (hωW m ⟨t, ht⟩).1)
      (fun k ↦ .of_forall fun m ↦ integrable_empiricalMeasureOfFintype _ _)
      hρ_lim hcarl
  refine ⟨μ, ⟨hdet, hmom⟩, fun ν ⟨hνdet, hνmom⟩ ↦ Subtype.ext ?_⟩
  exact @IsMomentDeterminateOn.eq_of_forall_integral_pow_eq (Ici (0 : ℝ)) (μ : Measure ℝ)
    (ν : Measure ℝ) hdet hνdet.isFiniteMeasure hνdet.measure_compl_eq_zero hνdet.integrable_pow
    fun k ↦ (hνmom k).trans (hmom k).symm

/-- **Process-level convergence of empirical measure flows** for general schedules `β n ≥ 0` with
`β n * N n → 2 * c`: under **H1** and **H2**, there exists a unique deterministic continuous
probability measure-valued process $\mu_t$ on $[0, \infty)$ realizing $\{m_k(t)\}$ such that
for any $T \ge 0$, the empirical measure process $\mu^{(N_n)}$ converges in probability in
$C([0, T], \mathrm{LevyProkhorov}(\mathcal{P}(\mathbb{R})))$ to $\mu$. -/
theorem tendsto_prob_empiricalMeasureLPPath_of_bdd {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    [∀ n, NeZero (N n)] (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} (hα : 0 < α) {β : ℕ → ℝ} (hβ_nn : ∀ n, 0 ≤ β n)
    (hc_lim : Tendsto (fun n ↦ β n * (N n : ℝ)) atTop (𝓝 (2 * c)))
    {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (β n) (Λ n))
    {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1Process P N Λ a)
    (hH2 : SatisfiesMomentBoundCarleman α c a) :
    ∃ μ : ℝ → ProbabilityMeasure ℝ,
      (∀ t ≥ 0, IsMomentDeterminateOn (Ici (0 : ℝ)) (μ t : Measure ℝ) ∧
        ∀ k : ℕ, ∫ x, x ^ k ∂(μ t : Measure ℝ) = limitMoment α c a k t) ∧
      ContinuousOn μ (Ici (0 : ℝ)) ∧
      ∀ {T : ℝ}, 0 ≤ T →
        ∃ μLP : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)),
          (∀ t : Set.Icc (0 : ℝ) T, μLP t = LevyProkhorov.ofMeasure (μ t.1)) ∧
          ∀ ε : ℝ, 0 < ε →
            Tendsto (fun n ↦ (P n) {ω | ε ≤ dist (empiricalMeasureLPPath T (Λ n) ω) μLP})
              atTop (𝓝 0) := by
  have hN (n : ℕ) : 0 < N n := NeZero.pos (N n)
  have hex := existsUnique_limitMeasure_of_H1_H2 hN_top hB hcB hα hβ_nn hc_lim hΛ hH1 hH2
  let μ : ℝ → ProbabilityMeasure ℝ := fun t ↦
    if ht : 0 ≤ t then Classical.choose (hex t ht).exists
    else Classical.choose (hex 0 le_rfl).exists
  have hμ_spec (t : ℝ) (ht : 0 ≤ t) :
      IsMomentDeterminateOn (Ici (0 : ℝ)) (μ t : Measure ℝ) ∧
        ∀ k : ℕ, ∫ x, x ^ k ∂(μ t : Measure ℝ) = limitMoment α c a k t := by
    simp only [μ, ht, ↓reduceDIte]
    exact Classical.choose_spec (hex t ht).exists
  have hμ_cont : ContinuousOn μ (Ici (0 : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ProbabilityMeasure.continuous_of_continuous_moments_of_isMomentDeterminateOn isClosed_Ici
      (fun t ↦ (hμ_spec t.1 t.2).1) fun k ↦ ?_
    have hfun : (fun t : Ici (0 : ℝ) ↦ ∫ x, x ^ k ∂((Ici (0 : ℝ)).domRestrict μ t : Measure ℝ)) =
        fun t : Ici (0 : ℝ) ↦ limitMoment α c a k t.1 :=
      funext fun t ↦ (hμ_spec t.1 t.2).2 k
    rw [hfun]
    exact (continuous_limitMoment α c a k).comp continuous_subtype_val
  refine ⟨μ, hμ_spec, hμ_cont, fun {T} hT ↦ ?_⟩
  let μLP : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)) :=
    ⟨fun t ↦ LevyProkhorov.ofMeasure (μ t.1),
      LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp
        (hμ_cont.comp_continuous continuous_subtype_val fun t ↦ t.2.1)⟩
  refine ⟨μLP, fun _ ↦ rfl, fun ε hε ↦ ?_⟩
  have htend := ProbabilityMeasure.tendsto_measure_sup_levyProkhorov_of_moments
    (l := atTop) (Ω := Ω) (P := P) isClosed_Ici
    (m := fun k (t : Set.Icc (0 : ℝ) T) ↦ limitMoment α c a k t.1)
    (fun k ↦ (continuous_limitMoment α c a k).comp continuous_subtype_val)
    (μ := μLP)
    (fun t ↦ (hμ_spec t.1 t.2.1).1)
    (fun k t ↦ (hμ_spec t.1 t.2.1).2 k)
    (μs := fun n ↦ empiricalMeasureLPPath T (Λ n))
    (Eventually.of_forall fun n ↦ by
      filter_upwards [ae_all_iff.mpr (hΛ n).ae_continuous, (hΛ n).ae_weylChamberB]
        with ω hcω hWω t
      rw [empiricalMeasureLPPath_apply_of_continuous hcω]
      simpa only [compl_Ici] using
        empiricalMeasureOfFintype_apply_Iio_zero (hWω ⟨t.1, t.2.1⟩).1)
    (Eventually.of_forall fun n ↦ by
      filter_upwards [ae_all_iff.mpr (hΛ n).ae_continuous] with ω hcω k t
      rw [empiricalMeasureLPPath_apply_of_continuous hcω]
      exact integrable_empiricalMeasureOfFintype _ _)
    (fun k δ hδ ↦ by
      have ht_mom := tendsto_prob_empiricalMomentPath_of_bdd hN hN_top hB hcB hβ_nn hc_lim hΛ
        hH1 hT k δ hδ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_mom
        (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun n ↦ ?_)
      let Null : Set (Ω n) := {ω | ¬ ∀ i, Continuous (fun t ↦ Λ n i t ω)}
      have hNull : P n Null = 0 := by
        rw [← ae_iff]; exact ae_all_iff.mpr (hΛ n).ae_continuous
      calc
        (P n) {ω | ENNReal.ofReal δ ≤ ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
            |∫ x, x ^ k ∂((empiricalMeasureLPPath T (Λ n) ω t).toMeasure : Measure ℝ) -
              limitMoment α c a k t.1|}
            ≤ (P n) (Null ∪ {ω | δ ≤ dist (empiricalMomentPath T (Λ n) k ω)
                (limitMomentPath α c a k T)}) := by
              refine measure_mono fun ω hω ↦ ?_
              by_cases hcont : ∀ i, Continuous (fun t ↦ Λ n i t ω)
              · refine Or.inr ?_
                by_contra hlt
                have hlt' : dist (empiricalMomentPath T (Λ n) k ω)
                    (limitMomentPath α c a k T) < δ := lt_of_not_ge hlt
                have hsup_le : ⨆ t : Set.Icc (0 : ℝ) T, ENNReal.ofReal
                    |∫ x, x ^ k ∂((empiricalMeasureLPPath T (Λ n) ω t).toMeasure :
                      Measure ℝ) - limitMoment α c a k t.1| ≤
                    ENNReal.ofReal (dist (empiricalMomentPath T (Λ n) k ω)
                      (limitMomentPath α c a k T)) := by
                  refine iSup_le fun t ↦ ENNReal.ofReal_le_ofReal ?_
                  rw [empiricalMeasureLPPath_apply_of_continuous hcont]
                  dsimp only
                  rw [integral_pow_empiricalMeasureOfFintype,
                    ← empiricalMomentPath_apply_of_continuous hcont t,
                    ← limitMomentPath_apply α c a k T t, ← Real.dist_eq]
                  exact ContinuousMap.dist_apply_le_dist _
                have hle_real := hω.trans hsup_le
                rw [ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hle_real
                exact not_lt_of_ge hle_real hlt'
              · exact Or.inl hcont
        _ ≤ P n Null + P n {ω | δ ≤ dist (empiricalMomentPath T (Λ n) k ω)
              (limitMomentPath α c a k T)} := measure_union_le _ _
        _ = P n {ω | δ ≤ dist (empiricalMomentPath T (Λ n) k ω)
              (limitMomentPath α c a k T)} := by rw [hNull, zero_add])
    hε
  refine htend.congr fun n ↦ congrArg (P n) ?_
  ext ω
  simp only [mem_ofPred_eq, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]

/-- **Process-level convergence of empirical measure flows** for the canonical high-temperature
schedule `β = 2 * c / N` under **H1** and **H2**. -/
theorem tendsto_prob_empiricalMeasureLPPath {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    [∀ n, NeZero (N n)] (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (2 * c / (N n : ℝ)) (Λ n))
    {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1Process P N Λ a)
    (hH2 : SatisfiesMomentBoundCarleman α c a) :
    ∃ μ : ℝ → ProbabilityMeasure ℝ,
      (∀ t ≥ 0, IsMomentDeterminateOn (Ici (0 : ℝ)) (μ t : Measure ℝ) ∧
        ∀ k : ℕ, ∫ x, x ^ k ∂(μ t : Measure ℝ) = limitMoment α c a k t) ∧
      ContinuousOn μ (Ici (0 : ℝ)) ∧
      ∀ {T : ℝ}, 0 ≤ T →
        ∃ μLP : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)),
          (∀ t : Set.Icc (0 : ℝ) T, μLP t = LevyProkhorov.ofMeasure (μ t.1)) ∧
          ∀ ε : ℝ, 0 < ε →
            Tendsto (fun n ↦ (P n) {ω | ε ≤ dist (empiricalMeasureLPPath T (Λ n) ω) μLP})
              atTop (𝓝 0) :=
  tendsto_prob_empiricalMeasureLPPath_of_bdd hN_top hB hcB hα
    (fun n ↦ div_nonneg (mul_nonneg zero_le_two hc.le) (Nat.cast_nonneg _))
    (by
      refine tendsto_const_nhds.congr' (.of_forall fun n ↦ ?_)
      have hNn0 : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N n))
      field_simp [hNn0])
    hΛ hH1 hH2

/-- **Process-level convergence of empirical measure flows** under deterministic initial conditions
**H1** and **H2**. -/
theorem tendsto_prob_empiricalMeasureLPPath_of_H1 {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    [∀ n, NeZero (N n)] (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (2 * c / (N n : ℝ)) (Λ n))
    {x₀ : ∀ n, Fin (N n) → ℝ} {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1 N x₀ a)
    (hH2 : SatisfiesMomentBoundCarleman α c a)
    (hinit : ∀ n i, Λ n i 0 =ᵐ[P n] fun _ ↦ x₀ n i) :
    ∃ μ : ℝ → ProbabilityMeasure ℝ,
      (∀ t ≥ 0, IsMomentDeterminateOn (Ici (0 : ℝ)) (μ t : Measure ℝ) ∧
        ∀ k : ℕ, ∫ x, x ^ k ∂(μ t : Measure ℝ) = limitMoment α c a k t) ∧
      ContinuousOn μ (Ici (0 : ℝ)) ∧
      ∀ {T : ℝ}, 0 ≤ T →
        ∃ μLP : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)),
          (∀ t : Set.Icc (0 : ℝ) T, μLP t = LevyProkhorov.ofMeasure (μ t.1)) ∧
          ∀ ε : ℝ, 0 < ε →
            Tendsto (fun n ↦ (P n) {ω | ε ≤ dist (empiricalMeasureLPPath T (Λ n) ω) μLP})
              atTop (𝓝 0) :=
  have := fun n ↦ (hB n).isProbabilityMeasure
  tendsto_prob_empiricalMeasureLPPath hN_top hB hcB hα hc hΛ
    (hH1.toProcess (fun n ↦ NeZero.pos (N n)) hinit) hH2

end ProcessConvergence

/-!
### Section 4: Long-Time Convergence to the Equilibrium Measure $\nu_{\alpha, c}$ (Arrow `(ii)`)
-/

section LongTimeEquilibrium

/-- Exact equality between `stationaryMoment α c` (from `MomentODE`) and
`selfConvolutiveMoment α c` (from `JacobiEquilibrium`). -/
theorem stationaryMoment_eq_selfConvolutiveMoment (α c : ℝ) (k : ℕ) :
    stationaryMoment α c k = selfConvolutiveMoment α c k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stationaryMoment_succ, selfConvolutiveMoment_succ, ih k (Nat.lt_succ_self k)]
      congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i (by omega), ih (k - i) (by omega)]

/-- **Long-time weak convergence to equilibrium**: any curve of probability measures
$\mu_t$ on $[0, \infty)$ whose moments match `limitMoment α c a k t` converges weakly as
$t \to \infty$ to the associated-Laguerre equilibrium measure
`laguerreEquilibriumMeasure α c hα hc`. -/
theorem tendsto_atTop_laguerreEquilibriumMeasure_of_moments {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (a : ℕ → ℝ) {μ : ℝ → ProbabilityMeasure ℝ}
    (hsupp : ∀ᶠ t in atTop, (μ t : Measure ℝ) (Iio 0) = 0)
    (hint : ∀ k : ℕ, ∀ᶠ t in atTop, Integrable (fun x : ℝ ↦ x ^ k) (μ t : Measure ℝ))
    (hmom : ∀ k : ℕ, ∀ᶠ t in atTop, ∫ x, x ^ k ∂(μ t : Measure ℝ) = limitMoment α c a k t) :
    Tendsto μ atTop (𝓝 (laguerreEquilibriumMeasure α c hα hc)) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn isClosed_Ici
    (by simpa only [compl_Ici] using hsupp)
    (isMomentDeterminateOn_Ici_laguerreEquilibriumMeasure hα hc) hint fun k ↦ ?_
  rw [integral_pow_laguerreEquilibriumMeasure_eq_selfConvolutive hα hc k,
    ← stationaryMoment_eq_selfConvolutiveMoment]
  exact (tendsto_limitMoment_atTop α c a k).congr' ((hmom k).mono fun _ h ↦ h.symm)

/-- **Combined high-temperature process convergence and long-time equilibrium limit**: under **H1**
and **H2** with $\alpha > 0$ and $c > 0$, the unique deterministic continuous limiting measure
process $\mu_t$ approximated in probability on $[0, T]$ by $\mu^{(N_n)}$ satisfies
$\lim_{t \to \infty} \mu_t = \nu_{\alpha, c}$. -/
theorem tendsto_prob_empiricalMeasureLPPath_and_atTop_equilibrium {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ℱ : ∀ n, Filtration ℝ≥0 (mΩ n)} {N : ℕ → ℕ}
    [∀ n, NeZero (N n)] (hN_top : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    {B : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ} {P : ∀ n, Measure (Ω n)}
    (hB : ∀ n, IsFilteredIndepPreBrownian (ℱ n) (B n) (P n))
    (hcB : ∀ n i, ∀ᵐ ω ∂(P n), Continuous (fun t ↦ B n i t ω))
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {Λ : ∀ n, Fin (N n) → ℝ≥0 → Ω n → ℝ}
    (hΛ : ∀ n, IsBetaLaguerreProcess (hB n) α (2 * c / (N n : ℝ)) (Λ n))
    {a : ℕ → ℝ} (hH1 : SatisfiesMomentH1Process P N Λ a)
    (hH2 : SatisfiesMomentBoundCarleman α c a) :
    ∃ μ : ℝ → ProbabilityMeasure ℝ,
      (∀ t ≥ 0, IsMomentDeterminateOn (Ici (0 : ℝ)) (μ t : Measure ℝ) ∧
        ∀ k : ℕ, ∫ x, x ^ k ∂(μ t : Measure ℝ) = limitMoment α c a k t) ∧
      ContinuousOn μ (Ici (0 : ℝ)) ∧
      (∀ {T : ℝ}, 0 ≤ T →
        ∃ μLP : C(Set.Icc (0 : ℝ) T, LevyProkhorov (ProbabilityMeasure ℝ)),
          (∀ t : Set.Icc (0 : ℝ) T, μLP t = LevyProkhorov.ofMeasure (μ t.1)) ∧
          ∀ ε : ℝ, 0 < ε →
            Tendsto (fun n ↦ (P n) {ω | ε ≤ dist (empiricalMeasureLPPath T (Λ n) ω) μLP})
              atTop (𝓝 0)) ∧
      Tendsto μ atTop (𝓝 (laguerreEquilibriumMeasure α c hα hc)) := by
  obtain ⟨μ, hspec, hcont, htend⟩ :=
    tendsto_prob_empiricalMeasureLPPath hN_top hB hcB hα hc hΛ hH1 hH2
  refine ⟨μ, hspec, hcont, htend, ?_⟩
  exact tendsto_atTop_laguerreEquilibriumMeasure_of_moments hα hc a
    (eventually_atTop.mpr ⟨0, fun t ht ↦ by
      simpa only [compl_Ici] using (hspec t ht).1.measure_compl_eq_zero⟩)
    (fun k ↦ eventually_atTop.mpr ⟨0, fun t ht ↦ (hspec t ht).1.integrable_pow k⟩)
    (fun k ↦ eventually_atTop.mpr ⟨0, fun t ht ↦ (hspec t ht).2 k⟩)

end LongTimeEquilibrium

end Papers.arxiv_2004_14613
