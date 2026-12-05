module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weina Wang, Qiaomin Xie, Mor
   Harchol-Balter, "Zero Queueing for Multi-Server Jobs", arXiv:2011.10521 (v2),
   https://arxiv.org/abs/2011.10521. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2011_10521.CouplingStep
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Continuous-Time Coupled Process, CTMC Marginal Law, and Pathwise Coupling (`arXiv:2011.10521v2`)

This module constructs the canonical coupled probability space `(u₀, M, ξ)` hosting both the
ordered-list multi-server FCFS queueing process `coupledFCFS` and the decoupled `M/M/(n/m_i)`
auxiliary queue-length vector `auxQueue` from Section 6.2 (`process-level.tex`) of
Wang--Xie--Harchol-Balter (`arXiv:2011.10521v2`).

## Main declarations

* `CoupledSample`, `coupledMeasure`: canonical product space `List (Fin K) × Measure ℝ≥0 × (ℕ → ℝ)`
  carrying initial state `ν₀`, rate-`Q.unifRate` Poisson clock `M`, and i.i.d. `Uniform(0, 1]`
  marks `ξ`.
* `coupledWalk`, `arrCount`, `auxDepCount`: discrete-time coupled walk and arrival/departure counts.
* `clockCount`, `coupledFCFS`, `auxQueue`, `coupledArrCount`, `coupledDepCount`,
  `auxDepCompensator`: continuous-time coupled processes and measurability/integrability API.
* `map_coupledFCFS_eq_ctmcKernel`: exact marginal distribution match to `ctmcKernel`.
* `ae_clockCount_surjOn`, `ae_coupledFCFS_eq_auxQueue_of_forall_sum_mul_le`: pathwise coupling
  identity `classCount (coupledFCFS Q t ω) = auxQueue Q t ω` up to capacity saturation.

## Source correspondence

* Section 6.1--6.2 (`process-level.tex`, Eqs. (17)--(18)) and Appendix A
  (`proof_process_level.tex`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2011_10521

/-! ### 1. Canonical Coupled Space and Measure -/

/-- Canonical sample space `(u₀, M, ξ)` for the uniformized coupling of the `K`-class FCFS
system and the decoupled auxiliary `M/M/(n / m_i)` system. -/
abbrev CoupledSample (K : ℕ) : Type := List (Fin K) × Measure ℝ≥0 × (ℕ → ℝ)

/-- Local finiteness of the uniformized Poisson clock intensity `Q.unifRate • nnvolume`. -/
theorem isLocallyFiniteMeasure_unifRate_nnvolume {K : ℕ} (Q : MultiServerFCFS K) :
    IsLocallyFiniteMeasure ((Q.unifRate.toNNReal : ℝ≥0∞) • TauCeti.nnvolume) :=
  TauCeti.nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top

/-- Sigma-finiteness of the uniformized Poisson clock intensity `Q.unifRate • nnvolume`. -/
theorem sigmaFinite_unifRate_nnvolume {K : ℕ} (Q : MultiServerFCFS K) :
    SigmaFinite ((Q.unifRate.toNNReal : ℝ≥0∞) • TauCeti.nnvolume) := by
  let _ := isLocallyFiniteMeasure_unifRate_nnvolume Q
  infer_instance

/-- Canonical product probability measure `ν₀ ⊗ poissonLaw(Λ · nnvolume) ⊗ Uniform(0, 1]^ℕ`
on `CoupledSample K`. -/
def coupledMeasure {K : ℕ} (Q : MultiServerFCFS K) (ν₀ : Measure (List (Fin K))) :
    Measure (CoupledSample K) :=
  let _ : SigmaFinite ((Q.unifRate.toNNReal : ℝ≥0∞) • TauCeti.nnvolume) :=
    sigmaFinite_unifRate_nnvolume Q
  ν₀.prod
    ((Measure.poissonLaw ((Q.unifRate.toNNReal : ℝ≥0∞) • TauCeti.nnvolume)).prod
      (Measure.infinitePi (fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))))

/-- Definitional expansion of `coupledMeasure`. -/
theorem coupledMeasure_def {K : ℕ} (Q : MultiServerFCFS K) (ν₀ : Measure (List (Fin K))) :
    coupledMeasure Q ν₀ =
      let _ : SigmaFinite ((Q.unifRate.toNNReal : ℝ≥0∞) • TauCeti.nnvolume) :=
        sigmaFinite_unifRate_nnvolume Q
      ν₀.prod
        ((Measure.poissonLaw ((Q.unifRate.toNNReal : ℝ≥0∞) • TauCeti.nnvolume)).prod
          (Measure.infinitePi (fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)))) := by
  simp only [coupledMeasure]

/-- `coupledMeasure Q ν₀` is a probability measure whenever `ν₀` is a probability measure. -/
instance instIsProbabilityMeasureCoupledMeasure {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] :
    IsProbabilityMeasure (coupledMeasure Q ν₀) := by
  rw [coupledMeasure_def]
  let _ := isProbabilityMeasure_unitIoc
  let _ := sigmaFinite_unifRate_nnvolume Q
  infer_instance

/-- Marginal law of the initial state `ω ↦ ω.1` under `coupledMeasure Q ν₀`. -/
theorem map_fst_coupledMeasure {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) :
    (coupledMeasure Q ν₀).map Prod.fst = ν₀ := by
  rw [coupledMeasure_def]
  let _ := isProbabilityMeasure_unitIoc
  let _ := sigmaFinite_unifRate_nnvolume Q
  rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- The clock coordinate `ω ↦ ω.2.1` under `coupledMeasure Q ν₀` is a homogeneous Poisson random
measure of intensity `Q.unifRate • TauCeti.nnvolume`. -/
theorem isPoissonRandomMeasure_coupledMeasure {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] :
    IsPoissonRandomMeasure (coupledMeasure Q ν₀) (fun ω ↦ ω.2.1)
      ((Q.unifRate.toNNReal : ℝ≥0∞) • TauCeti.nnvolume) := by
  let _ := isProbabilityMeasure_unitIoc
  let _ := sigmaFinite_unifRate_nnvolume Q
  have hlaw : IdentDistrib id (fun ω : CoupledSample K ↦ ω.2.1)
      (Measure.poissonLaw ((Q.unifRate.toNNReal : ℝ≥0∞) • TauCeti.nnvolume))
      (coupledMeasure Q ν₀) := by
    refine ⟨aemeasurable_id, measurable_snd.fst.aemeasurable, ?_⟩
    rw [Measure.map_id, show (fun ω : CoupledSample K ↦ ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, coupledMeasure_def, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  exact (isPoissonRandomMeasure_poissonLaw _).of_identDistrib measurable_snd.fst hlaw

/-- Marginal law of the mark sequence `ω ↦ ω.2.2` under `coupledMeasure Q ν₀`. -/
theorem map_marks_coupledMeasure {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] :
    (coupledMeasure Q ν₀).map (fun ω ↦ ω.2.2) =
      Measure.infinitePi (fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  let _ := isProbabilityMeasure_unitIoc
  let _ := sigmaFinite_unifRate_nnvolume Q
  rw [show (fun ω : CoupledSample K ↦ ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
    ← Measure.map_map measurable_snd measurable_snd, coupledMeasure_def, Measure.map_snd_prod,
    measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

/-- Joint marginal law of `(ω.1, ω.2.2)` under `coupledMeasure Q ν₀`. -/
theorem map_init_marks_coupledMeasure {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] :
    (coupledMeasure Q ν₀).map (fun ω ↦ (ω.1, ω.2.2)) =
      ν₀.prod (Measure.infinitePi (fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
  classical
  let _ := isProbabilityMeasure_unitIoc
  let _ := sigmaFinite_unifRate_nnvolume Q
  let M_law : Measure (Measure ℝ≥0) :=
    Measure.poissonLaw ((Q.unifRate.toNNReal : ℝ≥0∞) • TauCeti.nnvolume)
  let Ξ_law : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))
  have hm_im : Measurable (fun ω : CoupledSample K ↦ (ω.1, ω.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  refine (Measure.prod_eq fun S T hS hT ↦ ?_).symm
  rw [Measure.map_apply hm_im (hS.prod hT), coupledMeasure_def,
    Measure.prod_apply (hm_im (hS.prod hT))]
  have hpre : ∀ u : List (Fin K),
      Prod.mk u ⁻¹' ((fun ω : CoupledSample K ↦ (ω.1, ω.2.2)) ⁻¹' (S ×ˢ T)) =
        if u ∈ S then Set.univ ×ˢ T else ∅ := fun u ↦ by
    by_cases hu : u ∈ S <;> ext ⟨M, ξ⟩ <;> simp [hu]
  simp_rw [hpre]
  have heq : (fun u ↦ (M_law.prod Ξ_law) (if u ∈ S then Set.univ ×ˢ T else ∅)) =
      S.indicator (fun _ ↦ Ξ_law T) := by
    funext u
    by_cases hu : u ∈ S
    · simp only [hu, ↓reduceIte, Set.indicator_of_mem, Measure.prod_prod, measure_univ, one_mul]
    · rw [Set.indicator_of_notMem hu]
      simp [hu]
  rw [heq, lintegral_indicator hS, setLIntegral_const, mul_comm]

/-- Independence between the Poisson clock `ω ↦ ω.2.1` and `(ω.1, ω.2.2)` under
`coupledMeasure Q ν₀`. -/
theorem indepFun_clock_init_marks {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] :
    IndepFun (fun ω : CoupledSample K ↦ ω.2.1) (fun ω : CoupledSample K ↦ (ω.1, ω.2.2))
      (coupledMeasure Q ν₀) := by
  let _ := isProbabilityMeasure_unitIoc
  let _ := sigmaFinite_unifRate_nnvolume Q
  let M_law : Measure (Measure ℝ≥0) :=
    Measure.poissonLaw ((Q.unifRate.toNNReal : ℝ≥0∞) • TauCeti.nnvolume)
  let Ξ_law : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))
  have hm_c : Measurable (fun ω : CoupledSample K ↦ ω.2.1) := measurable_snd.fst
  have hm_im : Measurable (fun ω : CoupledSample K ↦ (ω.1, ω.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  rw [indepFun_iff_map_prod_eq_prod_map_map hm_c.aemeasurable hm_im.aemeasurable]
  have hmap_c : (coupledMeasure Q ν₀).map (fun ω ↦ ω.2.1) = M_law := by
    rw [show (fun ω : CoupledSample K ↦ ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, coupledMeasure_def, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hmap_c, map_init_marks_coupledMeasure Q ν₀]
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply (hm_c.prodMk hm_im) (hA.prod hB), coupledMeasure_def,
    Measure.prod_apply ((hm_c.prodMk hm_im) (hA.prod hB))]
  have hpre : ∀ u : List (Fin K),
      Prod.mk u ⁻¹' ((fun ω : CoupledSample K ↦ (ω.2.1, (ω.1, ω.2.2))) ⁻¹' (A ×ˢ B)) =
        A ×ˢ (Prod.mk u ⁻¹' B) := fun u ↦ by
    ext ⟨M, ξ⟩
    simp
  simp_rw [hpre, Measure.prod_prod]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hB)]
  congr 1
  exact (Measure.prod_apply hB).symm

/-! ### 2. Discrete Coupled Walk and Continuous-Time Processes -/

/-- Discrete-time coupled walk on `(u, y) ∈ List (Fin K) × (Fin K → ℕ)` driven by `ω`. -/
def coupledWalk {K : ℕ} (Q : MultiServerFCFS K) (ω : CoupledSample K) :
    ℕ → List (Fin K) × (Fin K → ℕ)
  | 0 => (ω.1, classCount ω.1)
  | k + 1 =>
    let st := coupledWalk Q ω k
    coupledStep Q st.1 st.2 (ω.2.2 k)

@[simp]
theorem coupledWalk_zero {K : ℕ} (Q : MultiServerFCFS K) (ω : CoupledSample K) :
    coupledWalk Q ω 0 = (ω.1, classCount ω.1) := by
  simp only [coupledWalk]

theorem coupledWalk_succ {K : ℕ} (Q : MultiServerFCFS K) (ω : CoupledSample K) (k : ℕ) :
    coupledWalk Q ω (k + 1) =
      coupledStep Q (coupledWalk Q ω k).1 (coupledWalk Q ω k).2 (ω.2.2 k) := by
  simp only [coupledWalk]

/-- Cumulative class-`i` arrivals over the first `k` clock ticks. -/
def arrCount {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (ω : CoupledSample K) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, arrStep Q i (ω.2.2 j)

/-- Unfolding lemma for `arrCount`. -/
theorem arrCount_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (ω : CoupledSample K)
    (k : ℕ) :
    arrCount Q i ω k = ∑ j ∈ Finset.range k, arrStep Q i (ω.2.2 j) := by
  simp only [arrCount]

/-- Cumulative class-`i` departures in the auxiliary queue over the first `k` clock ticks. -/
def auxDepCount {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (ω : CoupledSample K) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, auxDepStep Q i (coupledWalk Q ω j).2 (ω.2.2 j)

/-- Unfolding lemma for `auxDepCount`. -/
theorem auxDepCount_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (ω : CoupledSample K)
    (k : ℕ) :
    auxDepCount Q i ω k =
      ∑ j ∈ Finset.range k, auxDepStep Q i (coupledWalk Q ω j).2 (ω.2.2 j) := by
  simp only [auxDepCount]

@[simp]
theorem arrCount_zero {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (ω : CoupledSample K) :
    arrCount Q i ω 0 = 0 := by
  simp [arrCount]

@[simp]
theorem auxDepCount_zero {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (ω : CoupledSample K) :
    auxDepCount Q i ω 0 = 0 := by
  simp [auxDepCount]

/-- Pathwise additive count conservation for the discrete auxiliary queue. -/
theorem coupledWalk_snd_add_auxDepCount_eq {K : ℕ} (Q : MultiServerFCFS K)
    (ω : CoupledSample K) (i : Fin K) (k : ℕ) :
    (coupledWalk Q ω k).2 i + auxDepCount Q i ω k = classCount ω.1 i + arrCount Q i ω k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [coupledWalk_succ, coupledStep_def, arrCount, Finset.sum_range_succ, ← arrCount,
      auxDepCount, Finset.sum_range_succ, ← auxDepCount]
    dsimp only
    set y := (coupledWalk Q ω k).2
    set θ := ω.2.2 k
    by_cases harr_i : θ ∈ Set.Ioc (arrLo Q i) (arrHi Q i)
    · have ha : arrStep Q i θ = 1 := by
        rw [arrStep_def]
        simp [harr_i]
      have hd : auxDepStep Q i y θ = 0 := by
        rw [auxDepStep_def]
        split_ifs with hmem
        · have hfull : θ ∈ Set.Ioc (depLo Q i) (depHi Q i) :=
            ⟨hmem.1, hmem.2.trans (depLo_add_auxDepRate_le_depHi Q i (y i))⟩
          exact absurd hfull (Set.disjoint_left.mp (Ioc_arr_disjoint_dep Q i i) harr_i)
        · rfl
      have hy' : yStep Q y θ i = y i + 1 := by
        rw [yStep_of_mem_arr Q y harr_i, Function.update_self]
      rw [hy', ha, hd]
      omega
    · have ha : arrStep Q i θ = 0 := by
        rw [arrStep_def]
        simp [harr_i]
      by_cases hdep_i :
          θ ∈ Set.Ioc (depLo Q i) (depLo Q i + auxDepRate Q i (y i) / Q.unifRate)
      · have hd : auxDepStep Q i y θ = 1 := by
          rw [auxDepStep_def]
          split_ifs
          rfl
        have hy_pos : 0 < y i := by
          rw [← auxDepRate_pos_iff Q i (y i)]
          have hlt := hdep_i.1.trans_le hdep_i.2
          have hdiv_pos : 0 < auxDepRate Q i (y i) / Q.unifRate := by linarith
          exact (div_pos_iff.mp hdiv_pos).elim (·.1) fun h ↦ absurd h.2 Q.unifRate_pos.not_gt
        have hy' : yStep Q y θ i = y i - 1 := by
          rw [yStep_of_mem_dep Q y hdep_i, Function.update_self]
        rw [hy', ha, hd]
        omega
      · have hd : auxDepStep Q i y θ = 0 := by
          rw [auxDepStep_def]
          split_ifs
          rfl
        have hy' : yStep Q y θ i = y i := by
          by_cases harr_j : ∃ j : Fin K, θ ∈ Set.Ioc (arrLo Q j) (arrHi Q j)
          · obtain ⟨j, hj⟩ := harr_j
            have hij : j ≠ i := fun heq ↦ harr_i (heq ▸ hj)
            rw [yStep_of_mem_arr Q y hj, Function.update_of_ne hij.symm]
          · push Not at harr_j
            by_cases hdep_j :
                ∃ j : Fin K,
                  θ ∈ Set.Ioc (depLo Q j) (depLo Q j + auxDepRate Q j (y j) / Q.unifRate)
            · obtain ⟨j, hj⟩ := hdep_j
              have hij : j ≠ i := fun heq ↦ hdep_i (heq ▸ hj)
              rw [yStep_of_mem_dep Q y hj, Function.update_of_ne hij.symm]
            · push Not at hdep_j
              rw [yStep_eq_self_of_outside Q y harr_j hdep_j]
        rw [hy', ha, hd]
        omega

/-- Pathwise count equation `(coupledWalk Q ω k).2 i = classCount ω.1 i + arrCount Q i ω k -
auxDepCount Q i ω k`. -/
theorem coupledWalk_snd_eq {K : ℕ} (Q : MultiServerFCFS K)
    (ω : CoupledSample K) (i : Fin K) (k : ℕ) :
    (coupledWalk Q ω k).2 i = classCount ω.1 i + arrCount Q i ω k - auxDepCount Q i ω k :=
  Nat.eq_sub_of_add_eq (coupledWalk_snd_add_auxDepCount_eq Q ω i k)

/-! ### 3. Continuous-Time Coupled Processes and Measurability -/

/-- Cumulative Poisson uniformization clock count `⌊(ω.2.1 (Ioc 0 t)).toNNReal⌋₊`. -/
def clockCount {K : ℕ} (ω : CoupledSample K) (t : ℝ≥0) : ℕ :=
  ⌊(ω.2.1 (Set.Ioc 0 t)).toNNReal⌋₊

/-- Unfolding lemma for `clockCount`. -/
theorem clockCount_def {K : ℕ} :
    (clockCount (K := K)) = fun ω t ↦ ⌊(ω.2.1 (Set.Ioc 0 t)).toNNReal⌋₊ := by
  funext ω t
  simp only [clockCount]

/-- Pointwise evaluation of `clockCount`. -/
@[simp]
theorem clockCount_apply {K : ℕ} (ω : CoupledSample K) (t : ℝ≥0) :
    clockCount ω t = ⌊(ω.2.1 (Set.Ioc 0 t)).toNNReal⌋₊ := by
  simp only [clockCount]

/-- At `t = 0`, the cumulative Poisson clock count is zero. -/
theorem clockCount_zero {K : ℕ} (ω : CoupledSample K) : clockCount ω 0 = 0 := by
  simp [clockCount_apply]

/-- Continuous-time coupled FCFS ordered-list state process `U^(n)(t)`. -/
def coupledFCFS {K : ℕ} (Q : MultiServerFCFS K) (t : ℝ≥0) (ω : CoupledSample K) :
    List (Fin K) :=
  (coupledWalk Q ω (clockCount ω t)).1

/-- Unfolding lemma for `coupledFCFS`. -/
theorem coupledFCFS_def {K : ℕ} (Q : MultiServerFCFS K) (t : ℝ≥0) (ω : CoupledSample K) :
    coupledFCFS Q t ω = (coupledWalk Q ω (clockCount ω t)).1 := by
  simp only [coupledFCFS]

/-- Continuous-time decoupled auxiliary `M/M/(n / m_i)` queue-length process `Y^(n)(t)`. -/
def auxQueue {K : ℕ} (Q : MultiServerFCFS K) (t : ℝ≥0) (ω : CoupledSample K) : Fin K → ℕ :=
  (coupledWalk Q ω (clockCount ω t)).2

/-- Unfolding lemma for `auxQueue`. -/
theorem auxQueue_def {K : ℕ} (Q : MultiServerFCFS K) (t : ℝ≥0) (ω : CoupledSample K) :
    auxQueue Q t ω = (coupledWalk Q ω (clockCount ω t)).2 := by
  simp only [auxQueue]

/-- Continuous-time coupled class-`i` arrival counting process. -/
def coupledArrCount {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (t : ℝ≥0)
    (ω : CoupledSample K) : ℕ :=
  arrCount Q i ω (clockCount ω t)

/-- Unfolding lemma for `coupledArrCount`. -/
theorem coupledArrCount_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (t : ℝ≥0)
    (ω : CoupledSample K) :
    coupledArrCount Q i t ω = arrCount Q i ω (clockCount ω t) := by
  simp only [coupledArrCount]

/-- Continuous-time coupled class-`i` auxiliary departure counting process. -/
def coupledDepCount {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (t : ℝ≥0)
    (ω : CoupledSample K) : ℕ :=
  auxDepCount Q i ω (clockCount ω t)

/-- Unfolding lemma for `coupledDepCount`. -/
theorem coupledDepCount_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (t : ℝ≥0)
    (ω : CoupledSample K) :
    coupledDepCount Q i t ω = auxDepCount Q i ω (clockCount ω t) := by
  simp only [coupledDepCount]

/-- Continuous-time departure compensator
`∫_{0}^{t} auxDepRate Q i (auxQueue Q s.toNNReal ω i) ds`. -/
def auxDepCompensator {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (t : ℝ≥0)
    (ω : CoupledSample K) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), auxDepRate Q i (auxQueue Q s.toNNReal ω i)

/-- Unfolding lemma for `auxDepCompensator`. -/
theorem auxDepCompensator_def {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (t : ℝ≥0)
    (ω : CoupledSample K) :
    auxDepCompensator Q i t ω =
      ∫ s in (0 : ℝ)..(t : ℝ), auxDepRate Q i (auxQueue Q s.toNNReal ω i) := by
  simp only [auxDepCompensator]

@[simp]
theorem coupledFCFS_zero {K : ℕ} (Q : MultiServerFCFS K) (ω : CoupledSample K) :
    coupledFCFS Q 0 ω = ω.1 := by
  simp [coupledFCFS]

@[simp]
theorem auxQueue_zero {K : ℕ} (Q : MultiServerFCFS K) (ω : CoupledSample K) :
    auxQueue Q 0 ω = classCount ω.1 := by
  simp [auxQueue]

@[simp]
theorem coupledArrCount_zero {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (ω : CoupledSample K) :
    coupledArrCount Q i 0 ω = 0 := by
  simp [coupledArrCount]

@[simp]
theorem coupledDepCount_zero {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (ω : CoupledSample K) :
    coupledDepCount Q i 0 ω = 0 := by
  simp [coupledDepCount]

@[simp]
theorem auxDepCompensator_zero {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (ω : CoupledSample K) :
    auxDepCompensator Q i 0 ω = 0 := by
  simp [auxDepCompensator]

/-- Continuous-time pathwise count equation for `auxQueue`. -/
theorem auxQueue_eq_classCount_add_sub {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K)
    (t : ℝ≥0) (ω : CoupledSample K) :
    auxQueue Q t ω i =
      classCount ω.1 i + coupledArrCount Q i t ω - coupledDepCount Q i t ω :=
  coupledWalk_snd_eq Q ω i (clockCount ω t)

/-- Continuous-time real-valued count equation for `auxQueue`. -/
theorem auxQueue_real_eq {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K)
    (t : ℝ≥0) (ω : CoupledSample K) :
    (auxQueue Q t ω i : ℝ) =
      (classCount ω.1 i : ℝ) + (coupledArrCount Q i t ω : ℝ) -
        (coupledDepCount Q i t ω : ℝ) := by
  have h := congrArg (Nat.cast (R := ℝ)) (coupledWalk_snd_add_auxDepCount_eq Q ω i (clockCount ω t))
  push_cast at h
  change (auxQueue Q t ω i : ℝ) + (coupledDepCount Q i t ω : ℝ) =
    (classCount ω.1 i : ℝ) + (coupledArrCount Q i t ω : ℝ) at h
  linarith

theorem measurable_clockCount {K : ℕ} (t : ℝ≥0) :
    Measurable (fun ω : CoupledSample K ↦ clockCount ω t) := by
  have hm : Measurable (fun ω : CoupledSample K ↦ ⌊(ω.2.1 (Set.Ioc 0 t)).toNNReal⌋₊) :=
    Measurable.nat_floor
      (((Measure.measurable_coe measurableSet_Ioc).comp measurable_snd.fst).ennreal_toNNReal)
  rw [clockCount_def]
  exact hm

theorem measurable_coupledWalk {K : ℕ} (Q : MultiServerFCFS K) (k : ℕ) :
    Measurable (fun ω : CoupledSample K ↦ coupledWalk Q ω k) := by
  induction k with
  | zero =>
    exact measurable_fst.prodMk (Measurable.of_discrete.comp measurable_fst)
  | succ k ih =>
    exact (measurable_coupledStep Q).comp
      (ih.prodMk ((measurable_pi_apply k).comp measurable_snd.snd))

theorem measurable_coupledFCFS {K : ℕ} (Q : MultiServerFCFS K) (t : ℝ≥0) :
    Measurable (coupledFCFS Q t) :=
  measurable_eval_natIndex (fun k ↦ measurable_fst.comp (measurable_coupledWalk Q k))
    (measurable_clockCount t)

theorem measurable_auxQueue {K : ℕ} (Q : MultiServerFCFS K) (t : ℝ≥0) :
    Measurable (auxQueue Q t) :=
  measurable_eval_natIndex (fun k ↦ measurable_snd.comp (measurable_coupledWalk Q k))
    (measurable_clockCount t)

theorem measurable_auxQueue_apply {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (t : ℝ≥0) :
    Measurable (fun ω ↦ auxQueue Q t ω i) :=
  (measurable_pi_apply i).comp (measurable_auxQueue Q t)

theorem measurable_coupledArrCount {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (t : ℝ≥0) :
    Measurable (coupledArrCount Q i t) := by
  refine measurable_eval_natIndex (fun k ↦ ?_) (measurable_clockCount t)
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  exact (measurable_arrStep Q i).comp ((measurable_pi_apply j).comp measurable_snd.snd)

theorem measurable_coupledDepCount {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K) (t : ℝ≥0) :
    Measurable (coupledDepCount Q i t) := by
  refine measurable_eval_natIndex (fun k ↦ ?_) (measurable_clockCount t)
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  exact (measurable_auxDepStep Q i).comp ((measurable_snd.comp (measurable_coupledWalk Q j)).prodMk
    ((measurable_pi_apply j).comp measurable_snd.snd))

theorem intervalIntegrable_auxDepRate_auxQueue {K : ℕ} (Q : MultiServerFCFS K)
    (i : Fin K) (ω : CoupledSample K) (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ ↦ auxDepRate Q i (auxQueue Q s.toNNReal ω i))
      volume 0 (t : ℝ) := by
  have hmono : Monotone (fun s : ℝ ↦ ω.2.1 (Set.Ioc 0 s.toNNReal)) := fun s₁ s₂ h ↦
    measure_mono (Set.Ioc_subset_Ioc_right (Real.toNNReal_mono h))
  have hm_clock : Measurable (fun s : ℝ ↦ clockCount ω s.toNNReal) := by
    simpa only [clockCount_def] using Measurable.nat_floor (hmono.measurable.ennreal_toNNReal)
  have hm_rate : Measurable (fun s : ℝ ↦ auxDepRate Q i (auxQueue Q s.toNNReal ω i)) :=
    (Measurable.of_discrete (f := fun k : ℕ ↦ auxDepRate Q i ((coupledWalk Q ω k).2 i))).comp
      hm_clock
  refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := depCapRate Q i))
    hm_rate.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (auxDepRate_nonneg Q i _), Real.norm_of_nonneg (depCapRate_nonneg Q i)]
  exact auxDepRate_le_depCapRate Q i _

theorem auxDepCompensator_mono {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K)
    (ω : CoupledSample K) : Monotone (fun t : ℝ≥0 ↦ auxDepCompensator Q i t ω) := by
  intro s t hst
  dsimp only [auxDepCompensator]
  have hint_t := intervalIntegrable_auxDepRate_auxQueue Q i ω t
  have hint_st :
      IntervalIntegrable (fun u : ℝ ↦ auxDepRate Q i (auxQueue Q u.toNNReal ω i))
        volume (s : ℝ) (t : ℝ) :=
    hint_t.mono_set (by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst), Set.uIcc_of_le (NNReal.coe_nonneg t)]
      exact Set.Icc_subset_Icc_left (NNReal.coe_nonneg s))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_auxDepRate_auxQueue Q i ω s) hint_st]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hst)
    fun u _ ↦ auxDepRate_nonneg Q i _)

theorem lipschitzWith_auxDepCompensator {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K)
    (ω : CoupledSample K) :
    LipschitzWith (⟨depCapRate Q i, depCapRate_nonneg Q i⟩ : ℝ≥0)
      (fun t : ℝ≥0 ↦ auxDepCompensator Q i t ω) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t s (le_of_not_ge hst)
  rw [Real.dist_eq, NNReal.dist_eq,
    abs_sub_comm (auxDepCompensator Q i s ω), abs_sub_comm (s : ℝ),
    abs_of_nonneg (sub_nonneg.mpr (auxDepCompensator_mono Q i ω hst)),
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
  change auxDepCompensator Q i t ω - auxDepCompensator Q i s ω ≤
    depCapRate Q i * ((t : ℝ) - (s : ℝ))
  dsimp only [auxDepCompensator]
  have hint_t := intervalIntegrable_auxDepRate_auxQueue Q i ω t
  have hint_st := hint_t.mono_set (by
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst), Set.uIcc_of_le (NNReal.coe_nonneg t)]
    exact Set.Icc_subset_Icc_left (NNReal.coe_nonneg s))
  have hint_s := intervalIntegrable_auxDepRate_auxQueue Q i ω s
  have heq_add := intervalIntegral.integral_add_adjacent_intervals hint_s hint_st
  have hsub_eq :
      (∫ u in (0 : ℝ)..(t : ℝ), auxDepRate Q i (auxQueue Q u.toNNReal ω i)) -
        (∫ u in (0 : ℝ)..(s : ℝ), auxDepRate Q i (auxQueue Q u.toNNReal ω i)) =
        ∫ u in (s : ℝ)..(t : ℝ), auxDepRate Q i (auxQueue Q u.toNNReal ω i) := by
    linarith
  rw [hsub_eq]
  refine (intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hst) hint_st
    (intervalIntegrable_const (c := depCapRate Q i))
    fun u _ ↦ auxDepRate_le_depCapRate Q i _).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private lemma measurable_clockCount_dyadic_prod {K : ℕ} (t : ℝ≥0) :
    Measurable (fun p : {ω : CoupledSample K // ω.2.1 (Set.Ioc 0 t) < ∞} × ℝ ↦
      if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then clockCount p.1.1 p.2.toNNReal else 0) := by
  let Ω₀ := {ω : CoupledSample K // ω.2.1 (Set.Ioc 0 t) < ∞}
  let u (n : ℕ) (s : ℝ) : ℝ≥0 := min t (((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ≥0) / 2 ^ n)
  have hu_ge : ∀ n (s : ℝ), s ∈ Set.Ioc (0 : ℝ) (t : ℝ) → s.toNNReal ≤ u n s := fun n s hs ↦ by
    refine le_min (Real.toNNReal_le_iff_le_coe.mpr hs.2) ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le, NNReal.coe_div, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_ofNat, le_div_iff₀ (by positivity)]
    exact (Nat.lt_floor_add_one (s * 2 ^ n)).le.trans (by push_cast; rfl)
  have hu_anti : ∀ s : ℝ, Antitone (fun n ↦ u n s) := fun s m n hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      refine (min_le_min_left t ?_).trans ih
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hfloor : Nat.floor (s * 2 ^ (n + 1)) ≤ 2 * Nat.floor (s * 2 ^ n) + 1 := by
        by_cases hs : 0 ≤ s
        · rw [← Nat.lt_succ_iff, Nat.floor_lt (by positivity)]
          have h1 : s * 2 ^ (n + 1) = 2 * (s * 2 ^ n) := by ring
          have h2 : (s * 2 ^ n) < (Nat.floor (s * 2 ^ n) : ℝ) + 1 := Nat.lt_floor_add_one _
          push_cast
          linarith
        · have hs' : s * 2 ^ (n + 1) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (by positivity)
          rw [Nat.floor_of_nonpos hs']
          exact Nat.zero_le _
      have hnat : (Nat.floor (s * 2 ^ (n + 1)) + 1) * 2 ^ n ≤
          (Nat.floor (s * 2 ^ n) + 1) * 2 ^ (n + 1) := by
        calc
          (Nat.floor (s * 2 ^ (n + 1)) + 1) * 2 ^ n
              ≤ (2 * Nat.floor (s * 2 ^ n) + 2) * 2 ^ n :=
                Nat.mul_le_mul_right (2 ^ n) (by linarith [hfloor])
          _ = (Nat.floor (s * 2 ^ n) + 1) * 2 ^ (n + 1) := by rw [pow_succ']; ring
      exact_mod_cast hnat
  have hu_tendsto : ∀ s ∈ Set.Ioc (0 : ℝ) (t : ℝ),
      Tendsto (fun n ↦ u n s) atTop (𝓝 s.toNNReal) := fun s hs ↦ by
    have hlim :
        Tendsto (fun n : ℕ ↦ ((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ) / 2 ^ n) atTop (𝓝 s) := by
      have hsub : ∀ n : ℕ, s ≤ ((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ) / 2 ^ n ∧
          ((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ) / 2 ^ n ≤ s + (2⁻¹ : ℝ) ^ n := fun n ↦ by
        rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
        refine ⟨(Nat.lt_floor_add_one _).le.trans (by push_cast; rfl), ?_⟩
        have hfl := Nat.floor_le (mul_nonneg hs.1.le (by positivity : (0 : ℝ) ≤ 2 ^ n))
        have : (s + (2⁻¹ : ℝ) ^ n) * 2 ^ n = s * 2 ^ n + 1 := by
          rw [add_mul, inv_pow, inv_mul_cancel₀ (by positivity)]
        push_cast
        linarith
      have h0 : Tendsto (fun n : ℕ ↦ s + (2⁻¹ : ℝ) ^ n) atTop (𝓝 (s + 0)) :=
        tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      rw [add_zero] at h0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun n ↦ (hsub n).1) (fun n ↦ (hsub n).2)
    have hlim_nn : Tendsto (fun n : ℕ ↦ ((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ≥0) / 2 ^ n)
        atTop (𝓝 s.toNNReal) := by
      rw [← NNReal.tendsto_coe]
      simpa only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
        Real.coe_toNNReal s hs.1.le] using hlim
    have hmin : Tendsto (fun n ↦ min t (((Nat.floor (s * 2 ^ n) + 1 : ℕ) : ℝ≥0) / 2 ^ n))
        atTop (𝓝 (min t s.toNNReal)) := tendsto_const_nhds.min hlim_nn
    rwa [min_eq_right (Real.toNNReal_le_iff_le_coe.mpr hs.2)] at hmin
  have hmeas_approx :
      ∀ n : ℕ, Measurable (fun p : Ω₀ × ℝ ↦ p.1.1.2.1 (Set.Ioc 0 (u n p.2))) := by
    intro n
    let f : Ω₀ × ℕ → ℝ≥0∞ := fun p ↦ p.1.1.2.1 (Set.Ioc 0 (min t ((p.2 + 1 : ℕ) / 2 ^ n)))
    have hf : Measurable f := measurable_uncurry_of_countable_left (f := fun k (ω : Ω₀) ↦
        ω.1.2.1 (Set.Ioc 0 (min t ((k + 1 : ℕ) / 2 ^ n))))
      (fun k ↦ ((Measure.measurable_coe measurableSet_Ioc).comp measurable_snd.fst).comp
        measurable_subtype_coe)
      |>.comp (measurable_snd.prodMk measurable_fst)
    have hfl : Measurable (fun s : ℝ ↦ Nat.floor (s * 2 ^ n)) :=
      Measurable.nat_floor (measurable_id.mul_const _)
    exact hf.comp (measurable_fst.prodMk (hfl.comp measurable_snd))
  have heq : (fun p : Ω₀ × ℝ ↦
      if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then p.1.1.2.1 (Set.Ioc 0 p.2.toNNReal) else 0) =
      fun p : Ω₀ × ℝ ↦ if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then
        ⨅ n : ℕ, p.1.1.2.1 (Set.Ioc 0 (u n p.2)) else 0 := by
    ext ⟨ω, s⟩
    split_ifs with hs
    · have hinter : Set.Ioc 0 s.toNNReal = ⋂ n : ℕ, Set.Ioc 0 (u n s) := by
        ext x
        simp only [Set.mem_Ioc, Set.mem_iInter]
        refine ⟨fun ⟨hx0, hxs⟩ n ↦ ⟨hx0, hxs.trans (hu_ge n s hs)⟩, fun hx ↦ ?_⟩
        refine ⟨(hx 0).1, ?_⟩
        exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hu_tendsto s hs) fun n ↦ (hx n).2
      have hanti_set : Antitone (fun n : ℕ ↦ Set.Ioc 0 (u n s)) :=
        fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right (hu_anti s hmn)
      have hfin : ω.1.2.1 (Set.Ioc 0 (u 0 s)) ≠ ∞ :=
        (measure_mono (Set.Ioc_subset_Ioc_right (min_le_left _ _))).trans_lt ω.2 |>.ne
      have htend := tendsto_measure_iInter_atTop
        (fun n ↦ measurableSet_Ioc.nullMeasurableSet) hanti_set ⟨0, hfin⟩
      rw [← hinter] at htend
      have htend_inf : Tendsto (fun n ↦ ω.1.2.1 (Set.Ioc 0 (u n s))) atTop
          (𝓝 (⨅ n : ℕ, ω.1.2.1 (Set.Ioc 0 (u n s)))) :=
        tendsto_atTop_iInf fun _ _ hmn ↦ measure_mono (Set.Ioc_subset_Ioc_right (hu_anti s hmn))
      exact tendsto_nhds_unique htend htend_inf
    · rfl
  have hm_enn : Measurable (fun p : Ω₀ × ℝ ↦
      if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then p.1.1.2.1 (Set.Ioc 0 p.2.toNNReal) else 0) := by
    rw [heq]
    exact Measurable.ite (measurable_snd measurableSet_Ioc) (Measurable.iInf hmeas_approx)
      measurable_const
  have hfloor : (fun p : Ω₀ × ℝ ↦
      if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then clockCount p.1.1 p.2.toNNReal else 0) =
      fun p : Ω₀ × ℝ ↦ if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then
        ⌊(if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then
          p.1.1.2.1 (Set.Ioc 0 p.2.toNNReal) else 0).toNNReal⌋₊
        else 0 := by
    ext ⟨ω, s⟩
    split_ifs with hs
    · simp only [clockCount_apply]
    · rfl
  rw [hfloor]
  exact Measurable.ite (measurable_snd measurableSet_Ioc)
    (Measurable.nat_floor hm_enn.ennreal_toNNReal) measurable_const

theorem aestronglyMeasurable_auxDepCompensator {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] (i : Fin K) (t : ℝ≥0) :
    AEStronglyMeasurable (auxDepCompensator Q i t) (coupledMeasure Q ν₀) := by
  classical
  let P := coupledMeasure Q ν₀
  let E : Set (CoupledSample K) := {ω | ω.2.1 (Set.Ioc 0 t) < ∞}
  have hE : MeasurableSet E :=
    ((Measure.measurable_coe measurableSet_Ioc).comp measurable_snd.fst) measurableSet_Iio
  have hE_ae : ∀ᵐ ω ∂P, ω ∈ E := by
    have hP := isPoissonRandomMeasure_coupledMeasure Q ν₀
    let _ := isLocallyFiniteMeasure_unifRate_nnvolume Q
    exact hP.ae_lt_top measurableSet_Ioc measure_Ioc_lt_top
  let Ω₀ := {ω : CoupledSample K // ω.2.1 (Set.Ioc 0 t) < ∞}
  let g₀ : Ω₀ → ℝ → ℝ := fun ω s ↦
    if s ∈ Set.Ioc (0 : ℝ) (t : ℝ) then
      auxDepRate Q i ((coupledWalk Q ω.1 (clockCount ω.1 s.toNNReal)).2 i)
    else 0
  have hm_g₀ : StronglyMeasurable (Function.uncurry g₀) := by
    have hm_clock := measurable_clockCount_dyadic_prod (K := K) t
    have hm_walk : Measurable (fun p : Ω₀ × ℕ ↦ (coupledWalk Q p.1.1 p.2).2 i) := by
      refine measurable_uncurry_of_countable_left (f := fun k (ω : Ω₀) ↦
          (coupledWalk Q ω.1 k).2 i) (fun k ↦ ?_) |>.comp (measurable_snd.prodMk measurable_fst)
      exact ((measurable_pi_apply i).comp measurable_snd).comp
        ((measurable_coupledWalk Q k).comp measurable_subtype_coe)
    have hm_val : Measurable (fun p : Ω₀ × ℝ ↦
        auxDepRate Q i ((coupledWalk Q p.1.1
          (if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then
            clockCount p.1.1 p.2.toNNReal else 0)).2 i)) :=
      Measurable.of_discrete.comp (hm_walk.comp (measurable_fst.prodMk hm_clock))
    have hm_ite : Measurable (Function.uncurry g₀) := by
      have heq : Function.uncurry g₀ = fun p : Ω₀ × ℝ ↦
          if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then
            auxDepRate Q i ((coupledWalk Q p.1.1
              (if p.2 ∈ Set.Ioc (0 : ℝ) (t : ℝ) then
                clockCount p.1.1 p.2.toNNReal else 0)).2 i)
          else 0 := by
        ext ⟨ω, s⟩
        dsimp [g₀]
        split_ifs <;> rfl
      rw [heq]
      exact Measurable.ite (measurable_snd measurableSet_Ioc) hm_val measurable_const
    exact hm_ite.stronglyMeasurable
  have hsm_int :
      StronglyMeasurable (fun ω : Ω₀ ↦
        ∫ s : ℝ, g₀ ω s ∂(volume.restrict (Set.Ioc 0 (t : ℝ)))) :=
    hm_g₀.integral_prod_right
  let F : CoupledSample K → ℝ := E.indicator (fun ω ↦
    if h : ω ∈ E then
      ∫ s : ℝ, g₀ ⟨ω, h⟩ s ∂(volume.restrict (Set.Ioc 0 (t : ℝ)))
    else 0)
  have hF_meas : StronglyMeasurable F := by
    refine StronglyMeasurable.indicator ?_ hE
    rw [stronglyMeasurable_iff_measurable]
    intro s hs
    have hpre : (fun ω : CoupledSample K ↦
        if h : ω ∈ E then
          ∫ r : ℝ, g₀ ⟨ω, h⟩ r ∂(volume.restrict (Set.Ioc 0 (t : ℝ)))
        else 0) ⁻¹' s =
        Subtype.val '' ((fun ω : Ω₀ ↦
          ∫ r : ℝ, g₀ ω r ∂(volume.restrict (Set.Ioc 0 (t : ℝ)))) ⁻¹' s) ∪
        (if (0 : ℝ) ∈ s then Eᶜ else ∅) := by
      ext ω
      by_cases hω : ω ∈ E
      · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, hω, ↓reduceDIte,
          Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · intro h
          exact Or.inl ⟨hω, h⟩
        · rintro (⟨_, h⟩ | hif)
          · exact h
          · split_ifs at hif with h0 <;> simp_all
      · simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, hω, ↓reduceDIte,
          Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · intro h0
          refine Or.inr ?_
          simp [h0, hω]
        · rintro (⟨hbad, _⟩ | hif)
          · exact absurd hbad hω
          · split_ifs at hif with h0 <;> [exact h0; exact hif.elim]
    rw [hpre]
    have hsub : MeasurableSet (Subtype.val ''
        ((fun ω : Ω₀ ↦
          ∫ r : ℝ, g₀ ω r ∂(volume.restrict (Set.Ioc 0 (t : ℝ)))) ⁻¹' s)) :=
      MeasurableEmbedding.subtype_coe hE |>.measurableSet_image.mpr
        (hsm_int.measurable hs)
    exact hsub.union (by split_ifs <;> [exact hE.compl; exact .empty])
  refine hF_meas.aestronglyMeasurable.congr ?_
  filter_upwards [hE_ae] with ω hω
  simp only [F, Set.indicator_of_mem hω, hω, ↓reduceDIte]
  rw [auxDepCompensator_def, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  simp only [g₀, hs, ↓reduceIte, auxQueue_def]

theorem aemeasurable_auxDepCompensator {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] (i : Fin K) (t : ℝ≥0) :
    AEMeasurable (auxDepCompensator Q i t) (coupledMeasure Q ν₀) :=
  (aestronglyMeasurable_auxDepCompensator Q ν₀ i t).aemeasurable

/-! ### 4. Exact CTMC Marginal Distribution Match (`map_coupledFCFS_eq_ctmcKernel`) -/

/-- Marginal discrete-time walk of the FCFS ordered-list state driven purely by `(u₀, ξ)`. -/
def uWalk {K : ℕ} (Q : MultiServerFCFS K) (u₀ : List (Fin K)) (ξ : ℕ → ℝ) : ℕ → List (Fin K)
  | 0 => u₀
  | k + 1 => uStep Q (uWalk Q u₀ ξ k) (ξ k)

@[simp]
theorem uWalk_zero {K : ℕ} (Q : MultiServerFCFS K) (u₀ : List (Fin K)) (ξ : ℕ → ℝ) :
    uWalk Q u₀ ξ 0 = u₀ := by
  simp only [uWalk]

theorem uWalk_succ {K : ℕ} (Q : MultiServerFCFS K) (u₀ : List (Fin K)) (ξ : ℕ → ℝ) (k : ℕ) :
    uWalk Q u₀ ξ (k + 1) = uStep Q (uWalk Q u₀ ξ k) (ξ k) := by
  simp only [uWalk]

theorem coupledWalk_fst_eq_uWalk {K : ℕ} (Q : MultiServerFCFS K)
    (ω : CoupledSample K) (k : ℕ) :
    (coupledWalk Q ω k).1 = uWalk Q ω.1 ω.2.2 k := by
  induction k with
  | zero => rw [coupledWalk_zero, uWalk_zero]
  | succ k ih => rw [coupledWalk_succ, coupledStep_def, uWalk_succ, ih]

private lemma infinitePi_map_zero_shift {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map (fun η : ℕ → α ↦ (η 0, fun j : ℕ ↦ η (j + 1))) =
      μ.prod (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  let P : Measure (ℕ → α) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hind_all : iIndepFun (fun i (η : ℕ → α) ↦ η i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hind_sup : Indep
      (⨆ i ∈ ({0} : Set ℕ), MeasurableSpace.comap (fun η : ℕ → α ↦ η i) inferInstance)
      (⨆ j ∈ {k : ℕ | 0 < k}, MeasurableSpace.comap (fun η : ℕ → α ↦ η j) inferInstance) P :=
    indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hind_all
      (Set.disjoint_singleton_left.mpr (by simp))
  have hm0 : Measurable[⨆ i ∈ ({0} : Set ℕ),
      MeasurableSpace.comap (fun η : ℕ → α ↦ η i) inferInstance] (fun η : ℕ → α ↦ η 0) :=
    measurable_iff_comap_le.mpr (le_biSup (fun i ↦
      MeasurableSpace.comap (fun η : ℕ → α ↦ η i) inferInstance) rfl)
  have hm_shift : @Measurable (ℕ → α) (ℕ → α)
      (⨆ j ∈ {k : ℕ | 0 < k}, MeasurableSpace.comap (fun η : ℕ → α ↦ η j) inferInstance)
      MeasurableSpace.pi (fun η : ℕ → α ↦ fun j : ℕ ↦ η (j + 1)) :=
    (@measurable_pi_iff (ℕ → α) ℕ (fun _ ↦ α)
      (⨆ j ∈ {k : ℕ | 0 < k}, MeasurableSpace.comap (fun η : ℕ → α ↦ η j) inferInstance)
      (fun _ ↦ inferInstance) _).mpr fun j ↦
        measurable_iff_comap_le.mpr (le_biSup (fun k ↦
          MeasurableSpace.comap (fun η : ℕ → α ↦ η k) inferInstance) (Nat.succ_pos j))
  have hind_fun : IndepFun (fun η : ℕ → α ↦ η 0) (fun η : ℕ → α ↦ fun j : ℕ ↦ η (j + 1)) P :=
    indep_of_indep_of_le hind_sup (measurable_iff_comap_le.mp hm0)
      (@measurable_iff_comap_le (ℕ → α) (ℕ → α) _ MeasurableSpace.pi _ |>.mp hm_shift)
  rw [hind_fun.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1)).aemeasurable]
  congr 1
  · exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0
  · exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ) Nat.succ_injective

private lemma map_prod_shiftStep {K : ℕ} (Q : MultiServerFCFS K)
    (μ : Measure (List (Fin K))) [IsProbabilityMeasure μ] :
    let Ξ_law : Measure (ℕ → ℝ) :=
      Measure.infinitePi (fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))
    (μ.prod Ξ_law).map
        (fun p : List (Fin K) × (ℕ → ℝ) ↦ (uStep Q p.1 (p.2 0), fun j ↦ p.2 (j + 1))) =
      ((unifKernel (qRate Q) Q.unifRate) ∘ₘ μ).prod Ξ_law := by
  intro Ξ_law
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let _ := isProbabilityMeasure_unitIoc
  let shift (η : ℕ → ℝ) : ℝ × (ℕ → ℝ) := (η 0, fun j ↦ η (j + 1))
  have hm_shift : Measurable shift :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (j + 1))
  have h1 : (μ.prod Ξ_law).map (Prod.map id shift) = μ.prod (μ₀.prod Ξ_law) := by
    rw [← Measure.map_prod_map μ Ξ_law measurable_id hm_shift, Measure.map_id,
      infinitePi_map_zero_shift μ₀]
  have hm_assoc :
      Measurable (fun q : List (Fin K) × (ℝ × (ℕ → ℝ)) ↦ ((q.1, q.2.1), q.2.2)) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have h2 : (μ.prod (μ₀.prod Ξ_law)).map
      (fun q : List (Fin K) × (ℝ × (ℕ → ℝ)) ↦ ((q.1, q.2.1), q.2.2)) =
      (μ.prod μ₀).prod Ξ_law := by
    refine (Measure.prod_eq fun S T hS hT ↦ ?_).symm
    rw [Measure.map_apply hm_assoc (hS.prod hT), Measure.prod_apply (hm_assoc (hS.prod hT))]
    have hpre : ∀ u : List (Fin K),
        Prod.mk u ⁻¹' ((fun q : List (Fin K) × (ℝ × (ℕ → ℝ)) ↦ ((q.1, q.2.1), q.2.2)) ⁻¹'
          (S ×ˢ T)) = (Prod.mk u ⁻¹' S) ×ˢ T := fun u ↦ by
      ext ⟨θ, η'⟩
      simp
    simp_rw [hpre, Measure.prod_prod]
    rw [lintegral_mul_const _ (measurable_measure_prodMk_left hS), Measure.prod_apply hS]
  have hm_step : Measurable (fun p : List (Fin K) × ℝ ↦ uStep Q p.1 p.2) :=
    measurable_uStep Q
  have h3 : ((μ.prod μ₀).map (fun p : List (Fin K) × ℝ ↦ uStep Q p.1 p.2)) =
      (unifKernel (qRate Q) Q.unifRate) ∘ₘ μ := by
    let _ := isMarkovKernel_unifKernel (isUniformizableRate_qRate Q)
    rw [Measure.ext_iff_singleton]
    intro v
    rw [Measure.map_apply hm_step (measurableSet_singleton v),
      Measure.prod_apply (hm_step (measurableSet_singleton v)),
      Measure.bind_apply (measurableSet_singleton v)
        (unifKernel (qRate Q) Q.unifRate).aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    have hu_m : Measurable (uStep Q u) := hm_step.comp (measurable_const.prodMk measurable_id)
    rw [← map_uStep_eq_unifKernel Q u, Measure.map_apply hu_m (measurableSet_singleton v)]
    rfl
  have hm_prod_step :
      Measurable (Prod.map (fun p : List (Fin K) × ℝ ↦ uStep Q p.1 p.2) (id : (ℕ → ℝ) → _)) :=
    hm_step.prodMap measurable_id
  have hcomp_map :
      (fun p : List (Fin K) × (ℕ → ℝ) ↦ (uStep Q p.1 (p.2 0), fun j ↦ p.2 (j + 1))) =
      (Prod.map (fun p : List (Fin K) × ℝ ↦ uStep Q p.1 p.2) id) ∘
        ((fun q : List (Fin K) × (ℝ × (ℕ → ℝ)) ↦ ((q.1, q.2.1), q.2.2)) ∘
          Prod.map id shift) := by
    funext ⟨u, η⟩
    rfl
  rw [hcomp_map, ← Measure.map_map hm_prod_step (hm_assoc.comp (measurable_id.prodMap hm_shift)),
    ← Measure.map_map hm_assoc (measurable_id.prodMap hm_shift), h1, h2,
    ← Measure.map_prod_map (μ.prod μ₀) Ξ_law hm_step measurable_id, Measure.map_id, h3]

private lemma map_uWalk_eq_unifKernel_pow {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] (k : ℕ) :
    (coupledMeasure Q ν₀).map (fun ω ↦ (coupledWalk Q ω k).1) =
      ((unifKernel (qRate Q) Q.unifRate) ^ k) ∘ₘ ν₀ := by
  let _ := isProbabilityMeasure_unitIoc
  let _ := isMarkovKernel_unifKernel (isUniformizableRate_qRate Q)
  let Ξ_law : Measure (ℕ → ℝ) :=
    Measure.infinitePi (fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1))
  have hm_im : Measurable (fun ω : CoupledSample K ↦ (ω.1, ω.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hwalk_eq : (fun ω : CoupledSample K ↦ (coupledWalk Q ω k).1) =
      (fun p : List (Fin K) × (ℕ → ℝ) ↦ uWalk Q p.1 p.2 k) ∘ (fun ω ↦ (ω.1, ω.2.2)) := by
    funext ω
    exact coupledWalk_fst_eq_uWalk Q ω k
  have hm_uwalk : ∀ r : ℕ, Measurable (fun p : List (Fin K) × (ℕ → ℝ) ↦ uWalk Q p.1 p.2 r) := by
    intro r
    induction r with
    | zero => exact measurable_fst
    | succ r ih =>
      exact (measurable_uStep Q).comp (ih.prodMk ((measurable_pi_apply r).comp measurable_snd))
  have hshift_law : ∀ r : ℕ,
      (ν₀.prod Ξ_law).map
          (fun p : List (Fin K) × (ℕ → ℝ) ↦ (uWalk Q p.1 p.2 r, fun j ↦ p.2 (r + j))) =
        (((unifKernel (qRate Q) Q.unifRate) ^ r) ∘ₘ ν₀).prod Ξ_law := by
    intro r
    induction r with
    | zero =>
      simp only [uWalk_zero, zero_add, pow_zero]
      rw [Kernel.one_def, Measure.id_comp]
      exact Measure.map_id
    | succ r ih =>
      have hm_step : Measurable
          (fun p : List (Fin K) × (ℕ → ℝ) ↦ (uStep Q p.1 (p.2 0), fun j ↦ p.2 (j + 1))) :=
        ((measurable_uStep Q).comp
          (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).prodMk
            (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (j + 1)).comp measurable_snd)
      have hm_rec : Measurable
          (fun p : List (Fin K) × (ℕ → ℝ) ↦ (uWalk Q p.1 p.2 r, fun j ↦ p.2 (r + j))) :=
        (hm_uwalk r).prodMk
          (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (r + j)).comp measurable_snd)
      have hcomp :
          (fun p : List (Fin K) × (ℕ → ℝ) ↦ (uWalk Q p.1 p.2 (r + 1), fun j ↦ p.2 (r + 1 + j))) =
          (fun p : List (Fin K) × (ℕ → ℝ) ↦ (uStep Q p.1 (p.2 0), fun j ↦ p.2 (j + 1))) ∘
            (fun p : List (Fin K) × (ℕ → ℝ) ↦ (uWalk Q p.1 p.2 r, fun j ↦ p.2 (r + j))) := by
        funext p
        ext1
        · simp [uWalk_succ]
        · funext j
          simp [add_assoc, add_comm 1]
      rw [hcomp, ← Measure.map_map hm_step hm_rec, ih, map_prod_shiftStep]
      congr 1
      rw [Measure.comp_assoc]
      congr 1
      have hpow : unifKernel (qRate Q) Q.unifRate ^ (r + 1) =
          unifKernel (qRate Q) Q.unifRate ^ 1 * unifKernel (qRate Q) Q.unifRate ^ r := by
        rw [add_comm r 1, pow_add]
      rw [hpow, pow_one]
      rfl
  rw [hwalk_eq, ← Measure.map_map (hm_uwalk k) hm_im, map_init_marks_coupledMeasure Q ν₀]
  have hf : (fun p : List (Fin K) × (ℕ → ℝ) ↦ uWalk Q p.1 p.2 k) =
      Prod.fst ∘ (fun p : List (Fin K) × (ℕ → ℝ) ↦ (uWalk Q p.1 p.2 k, fun j ↦ p.2 (k + j))) :=
    rfl
  have hm_rec : Measurable
      (fun p : List (Fin K) × (ℕ → ℝ) ↦ (uWalk Q p.1 p.2 k, fun j ↦ p.2 (k + j))) :=
    (hm_uwalk k).prodMk
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (k + j)).comp measurable_snd)
  rw [hf, ← Measure.map_map measurable_fst hm_rec, hshift_law k, Measure.map_fst_prod,
    measure_univ, one_smul]

/-- **Exact CTMC marginal distribution match**: at any time `t : ℝ≥0`, the law of `coupledFCFS Q t`
under `coupledMeasure Q ν₀` equals `(ctmcKernel (qRate Q) Q.unifRate t) ∘ₘ ν₀`. -/
theorem map_coupledFCFS_eq_ctmcKernel {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] (t : ℝ≥0) :
    (coupledMeasure Q ν₀).map (coupledFCFS Q t) =
      (ctmcKernel (qRate Q) Q.unifRate (t : ℝ)) ∘ₘ ν₀ := by
  let P := coupledMeasure Q ν₀
  let _ := isMarkovKernel_unifKernel (isUniformizableRate_qRate Q)
  let _ := isMarkovKernel_ctmcKernel (isUniformizableRate_qRate Q) (NNReal.coe_nonneg t)
  rw [Measure.ext_iff_singleton]
  intro v
  rw [Measure.map_apply (measurable_coupledFCFS Q t) (measurableSet_singleton v),
    ctmcKernel_comp_apply]
  have hpre : coupledFCFS Q t ⁻¹' {v} =
      ⋃ k : ℕ, {ω : CoupledSample K | clockCount ω t = k} ∩
        {ω : CoupledSample K | (coupledWalk Q ω k).1 = v} := by
    ext ω
    simp [coupledFCFS]
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      {ω : CoupledSample K | clockCount ω t = k} ∩
        {ω : CoupledSample K | (coupledWalk Q ω k).1 = v}) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro ω ⟨h1, h2⟩
    exact hne (h1.1.symm.trans h2.1)
  have hmeas_piece : ∀ k : ℕ, MeasurableSet
      ({ω : CoupledSample K | clockCount ω t = k} ∩
        {ω : CoupledSample K | (coupledWalk Q ω k).1 = v}) := fun k ↦
    ((measurable_clockCount t) (measurableSet_singleton k)).inter
      ((measurable_fst.comp (measurable_coupledWalk Q k)) (measurableSet_singleton v))
  rw [hpre, measure_iUnion hdisj hmeas_piece]
  have hprm := isPoissonRandomMeasure_coupledMeasure Q ν₀
  have hlaw_clock : HasLaw (fun ω : CoupledSample K ↦ clockCount ω t)
      (poissonMeasure (Q.unifRate.toNNReal * t)) P := by
    simpa [clockCount, sub_zero] using hprm.hasLaw_nat_count_Ioc_smul_nnvolume 0 t
  have hind_cim := indepFun_clock_init_marks Q ν₀
  refine tsum_congr fun k ↦ ?_
  have hm_u : Measurable (fun p : List (Fin K) × (ℕ → ℝ) ↦ uWalk Q p.1 p.2 k) := by
    induction k with
    | zero => exact measurable_fst
    | succ k ih =>
      exact (measurable_uStep Q).comp (ih.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hind_k : IndepFun (fun ω : CoupledSample K ↦ clockCount ω t)
      (fun ω : CoupledSample K ↦ (coupledWalk Q ω k).1) P := by
    have heq_f : (fun ω : CoupledSample K ↦ clockCount ω t) =
        (fun M : Measure ℝ≥0 ↦ ⌊(M (Set.Ioc 0 t)).toNNReal⌋₊) ∘ (fun ω ↦ ω.2.1) := by
      funext ω
      simp only [Function.comp_apply, clockCount_apply]
    have heq_g : (fun ω : CoupledSample K ↦ (coupledWalk Q ω k).1) =
        (fun p : List (Fin K) × (ℕ → ℝ) ↦ uWalk Q p.1 p.2 k) ∘ (fun ω ↦ (ω.1, ω.2.2)) := by
      funext ω
      exact coupledWalk_fst_eq_uWalk Q ω k
    rw [heq_f, heq_g]
    exact hind_cim.comp
      (Measurable.nat_floor ((Measure.measurable_coe measurableSet_Ioc).ennreal_toNNReal)) hm_u
  have hmeas_ind : P ({ω : CoupledSample K | clockCount ω t = k} ∩
      {ω : CoupledSample K | (coupledWalk Q ω k).1 = v}) =
      P {ω | clockCount ω t = k} * P {ω | (coupledWalk Q ω k).1 = v} :=
    hind_k.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton k) (measurableSet_singleton v)
  rw [hmeas_ind]
  have hclock_k : P {ω : CoupledSample K | clockCount ω t = k} =
      ENNReal.ofReal (Real.exp (-(Q.unifRate * (t : ℝ))) *
        ((Q.unifRate * (t : ℝ)) ^ k / (k.factorial : ℝ))) := by
    have hmap := hlaw_clock.map_eq
    have hev : P {ω : CoupledSample K | clockCount ω t = k} =
        (P.map (fun ω ↦ clockCount ω t)) {k} := by
      rw [Measure.map_apply (measurable_clockCount t) (measurableSet_singleton k)]
      rfl
    rw [hev, hmap, poissonMeasure_singleton]
    congr 1
    have hnn : (Q.unifRate.toNNReal : ℝ) = Q.unifRate := Real.coe_toNNReal _ Q.unifRate_pos.le
    rw [NNReal.coe_mul, hnn]
    ring
  have hwalk_k : P {ω : CoupledSample K | (coupledWalk Q ω k).1 = v} =
      (((unifKernel (qRate Q) Q.unifRate) ^ k) ∘ₘ ν₀) {v} := by
    rw [← map_uWalk_eq_unifKernel_pow Q ν₀ k,
      Measure.map_apply (f := fun ω : CoupledSample K ↦ (coupledWalk Q ω k).1)
        (measurable_fst.comp (measurable_coupledWalk Q k)) (measurableSet_singleton v)]
    rfl
  rw [hclock_k, hwalk_k]

/-! ### 5. Pathwise Coupling Below Capacity Saturation -/

/-- Discrete-time induction: if `∑ i, m_i * y_j i ≤ n` for every `j < k`, then at step `k`
we have `(coupledWalk Q ω k).2 = classCount (coupledWalk Q ω k).1`. -/
theorem coupledWalk_snd_eq_classCount_of_le {K : ℕ} (Q : MultiServerFCFS K)
    (ω : CoupledSample K) (k : ℕ)
    (hcap : ∀ j < k, ∑ i : Fin K, Q.m i * (coupledWalk Q ω j).2 i ≤ Q.n) :
    (coupledWalk Q ω k).2 = classCount (coupledWalk Q ω k).1 := by
  induction k with
  | zero => rw [coupledWalk_zero]
  | succ k ih =>
    have ih' := ih fun j hj ↦ hcap j (hj.trans (Nat.lt_succ_self k))
    rw [coupledWalk_succ]
    exact coupledStep_snd_eq_classCount Q ih'.symm (hcap k (Nat.lt_succ_self k)) (ω.2.2 k)

private lemma poissonMeasure_ge_two_le (r : ℝ≥0) :
    (poissonMeasure r).real {k : ℕ | 2 ≤ k} ≤ (r : ℝ) ^ 2 := by
  have hcompl : ({k : ℕ | 2 ≤ k} : Set ℕ) = ({0, 1} : Set ℕ)ᶜ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hcompl, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
  have hunion : ({0, 1} : Set ℕ) = ({0} : Set ℕ) ∪ {1} := by
    ext k
    simp [or_comm]
  rw [hunion, measureReal_union (by simp) (measurableSet_singleton 1)]
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    pow_one, Nat.factorial_one]
  have hid : 1 - (Real.exp (-(r : ℝ)) + Real.exp (-(r : ℝ)) * (r : ℝ)) =
      Real.exp (-(r : ℝ)) * bennettPhi (r : ℝ) := by
    rw [bennettPhi_def, mul_sub, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring
  rw [hid, bennettPhi_eq_sq_mul_intervalIntegral]
  have hint_le : ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (s * (r : ℝ)) ≤ Real.exp (r : ℝ) := by
    have hcont : Continuous (fun s : ℝ ↦ (1 - s) * Real.exp (s * (r : ℝ))) := by fun_prop
    refine (intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := Real.exp (r : ℝ))) fun s hs ↦ ?_).trans_eq (by simp)
    have h1 : 1 - s ≤ 1 := by linarith [hs.1]
    have h2 : Real.exp (s * (r : ℝ)) ≤ Real.exp (r : ℝ) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2, r.coe_nonneg])
    nlinarith [Real.exp_pos (s * (r : ℝ)), hs.2]
  have hexp_pos : 0 < Real.exp (-(r : ℝ)) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hint_le (sq_nonneg (r : ℝ))
  have hmul2 := mul_le_mul_of_nonneg_left hmul hexp_pos.le
  refine hmul2.trans_eq ?_
  calc
    Real.exp (-(r : ℝ)) * ((r : ℝ) ^ 2 * Real.exp (r : ℝ)) =
        (Real.exp (-(r : ℝ)) * Real.exp (r : ℝ)) * (r : ℝ) ^ 2 := by ring
    _ = (r : ℝ) ^ 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Almost surely, the Poisson uniformization clock `t ↦ clockCount ω t` has jump size at most `1`
and therefore surjects onto `[0, clockCount ω T] ∩ ℕ` as `t` ranges over `[0, T]`. -/
theorem ae_clockCount_surjOn {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] (T : ℝ≥0) :
    ∀ᵐ ω ∂(coupledMeasure Q ν₀),
      ∀ k ≤ clockCount ω T, ∃ t ∈ Set.Icc (0 : ℝ≥0) T, clockCount ω t = k := by
  rcases eq_or_ne T 0 with rfl | hT0
  · refine ae_of_all _ fun ω k hk ↦ ⟨0, ⟨le_rfl, le_rfl⟩, ?_⟩
    simp only [clockCount_zero, Nat.le_zero] at hk ⊢
    exact hk.symm
  have hT_pos : 0 < T := pos_iff_ne_zero.mpr hT0
  let P := coupledMeasure Q ν₀
  have hprm := isPoissonRandomMeasure_coupledMeasure Q ν₀
  let _ := isLocallyFiniteMeasure_unifRate_nnvolume Q
  let grid (m j : ℕ) : ℝ≥0 := (j : ℝ≥0) * T / 2 ^ m
  let bad (m : ℕ) : Set (CoupledSample K) :=
    {ω | ∃ j : Fin (2 ^ m), 2 ≤ ⌊(ω.2.1 (Set.Ioc (grid m j.1) (grid m (j.1 + 1)))).toNNReal⌋₊}
  have hbad_meas : ∀ m : ℕ, MeasurableSet (bad m) := fun m ↦ by
    have heq : bad m = ⋃ j : Fin (2 ^ m),
        {ω : CoupledSample K |
          2 ≤ ⌊(ω.2.1 (Set.Ioc (grid m j.1) (grid m (j.1 + 1)))).toNNReal⌋₊} := by
      ext ω
      simp [bad]
    rw [heq]
    refine MeasurableSet.iUnion fun j ↦ ?_
    have hm : Measurable (fun ω : CoupledSample K ↦
        ⌊(ω.2.1 (Set.Ioc (grid m j.1) (grid m (j.1 + 1)))).toNNReal⌋₊) :=
      Measurable.nat_floor
        (((Measure.measurable_coe measurableSet_Ioc).comp measurable_snd.fst).ennreal_toNNReal)
    exact hm measurableSet_Ici
  have hbad_le : ∀ m : ℕ,
      P.real (bad m) ≤ ((Q.unifRate.toNNReal : ℝ) * (T : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    have heq : bad m = ⋃ j : Fin (2 ^ m),
        {ω : CoupledSample K |
          2 ≤ ⌊(ω.2.1 (Set.Ioc (grid m j.1) (grid m (j.1 + 1)))).toNNReal⌋₊} := by
      ext ω
      simp [bad]
    rw [heq]
    have hterm : ∀ j : Fin (2 ^ m),
        P.real {ω : CoupledSample K |
            2 ≤ ⌊(ω.2.1 (Set.Ioc (grid m j.1) (grid m (j.1 + 1)))).toNNReal⌋₊} ≤
          ((Q.unifRate.toNNReal : ℝ) * (T : ℝ) / 2 ^ m) ^ 2 := by
      intro j
      have hsub_grid : grid m (j.1 + 1) - grid m j.1 = T / 2 ^ m := by
        dsimp only [grid]
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_div, add_tsub_cancel_left]
      have hlaw := hprm.hasLaw_nat_count_Ioc_smul_nnvolume (grid m j.1) (grid m (j.1 + 1))
      rw [hsub_grid] at hlaw
      have hm : Measurable (fun ω : CoupledSample K ↦
          ⌊(ω.2.1 (Set.Ioc (grid m j.1) (grid m (j.1 + 1)))).toNNReal⌋₊) :=
        Measurable.nat_floor
          (((Measure.measurable_coe measurableSet_Ioc).comp measurable_snd.fst).ennreal_toNNReal)
      have hpre : P.real {ω : CoupledSample K |
            2 ≤ ⌊(ω.2.1 (Set.Ioc (grid m j.1) (grid m (j.1 + 1)))).toNNReal⌋₊} =
          (poissonMeasure (Q.unifRate.toNNReal * (T / 2 ^ m))).real {k : ℕ | 2 ≤ k} := by
        rw [Measure.real_def, Measure.real_def, ← hlaw.map_eq,
          Measure.map_apply hm (Set.to_countable _).measurableSet]
        rfl
      rw [hpre]
      refine (poissonMeasure_ge_two_le (Q.unifRate.toNNReal * (T / 2 ^ m))).trans_eq ?_
      simp [NNReal.coe_mul, NNReal.coe_div, mul_div_assoc]
    have hunion := measureReal_iUnion_fintype_le (μ := P)
      (fun j : Fin (2 ^ m) ↦
        {ω : CoupledSample K | 2 ≤ ⌊(ω.2.1 (Set.Ioc (grid m j.1) (grid m (j.1 + 1)))).toNNReal⌋₊})
    refine hunion.trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    rw [one_div_pow]
    field_simp [h2]
  let Bad : Set (CoupledSample K) := ⋂ M : ℕ, ⋃ k : ℕ, bad (M + k)
  have hBad_null : P Bad = 0 := by
    let C : ℝ := ((Q.unifRate.toNNReal : ℝ) * (T : ℝ)) ^ 2
    have hC0 : 0 ≤ C := sq_nonneg _
    have hreal_zero : P.real Bad = 0 := by
      have h0 : Tendsto (fun M : ℕ ↦ (1 / 2 : ℝ) ^ M) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hlim : Tendsto (fun M : ℕ ↦ 2 * C * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul h0 : Tendsto (fun M : ℕ ↦ 2 * C * (1 / 2 : ℝ) ^ M)
          atTop (𝓝 (2 * C * 0)))
      refine le_antisymm ?_ measureReal_nonneg
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun M ↦ ?_
      · have hsub : Bad ⊆ ⋃ k : ℕ, bad (M + k) := Set.iInter_subset _ M
        have hP_le : P (⋃ k : ℕ, bad (M + k)) ≤ ∑' k : ℕ, P (bad (M + k)) :=
          measure_iUnion_le _
        have htsum_eq : (∑' k : ℕ, P (bad (M + k))) =
            ENNReal.ofReal (∑' k : ℕ, P.real (bad (M + k))) := by
          have hsumm : Summable fun k : ℕ ↦ P.real (bad (M + k)) := by
            refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
              (fun k ↦ hbad_le (M + k)) ?_
            exact ((summable_geometric_two).mul_left ((1 / 2 : ℝ) ^ M)).mul_left C |>.congr
              fun k ↦ by rw [pow_add]
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumm]
          exact tsum_congr fun k ↦ (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
        have hsum_bd : ∑' k : ℕ, P.real (bad (M + k)) ≤ 2 * C * (1 / 2 : ℝ) ^ M := by
          have hsumm_rhs : Summable fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ (M + k) :=
            ((summable_geometric_two).mul_left ((1 / 2 : ℝ) ^ M)).mul_left C |>.congr
              fun k ↦ by rw [pow_add]
          have hsumm_lhs : Summable fun k : ℕ ↦ P.real (bad (M + k)) :=
            Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
              (fun k ↦ hbad_le (M + k)) hsumm_rhs
          refine (hsumm_lhs.tsum_le_tsum (fun k ↦ hbad_le (M + k)) hsumm_rhs).trans_eq ?_
          have hrew : (fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ (M + k)) =
              fun k : ℕ ↦ (C * (1 / 2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ k := by
            ext k; rw [pow_add]; ring
          rw [hrew, tsum_mul_left, tsum_geometric_two]
          ring
        calc
          P.real Bad ≤ P.real (⋃ k : ℕ, bad (M + k)) := measureReal_mono hsub
          _ = (P (⋃ k : ℕ, bad (M + k))).toReal := rfl
          _ ≤ (∑' k : ℕ, P (bad (M + k))).toReal :=
              ENNReal.toReal_mono (by rw [htsum_eq]; exact ENNReal.ofReal_ne_top) hP_le
          _ = ∑' k : ℕ, P.real (bad (M + k)) := by
              rw [htsum_eq, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)]
          _ ≤ 2 * C * (1 / 2 : ℝ) ^ M := hsum_bd
    exact (measureReal_eq_zero_iff).mp hreal_zero
  have hBad_ae : ∀ᵐ ω ∂P, ∃ M : ℕ, ∀ m ≥ M, ω ∉ bad m := by
    have hnot : ∀ᵐ ω ∂P, ω ∉ Bad := ae_iff.mpr (by simpa using hBad_null)
    filter_upwards [hnot] with ω hω
    simp only [Bad, Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
    obtain ⟨M, hM⟩ := hω
    exact ⟨M, fun m hm ↦ by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; exact hM k⟩
  have hint_ae : ∀ᵐ ω ∂P, (ω.2.1).IsIntegerValued := hprm.ae_isIntegerValued
  have hfin_ae : ∀ᵐ ω ∂P, ω.2.1 (Set.Ioc 0 T) < ∞ :=
    hprm.ae_lt_top measurableSet_Ioc measure_Ioc_lt_top
  filter_upwards [hBad_ae, hint_ae, hfin_ae] with ω ⟨M, hM⟩ hint hfin
  have hmeas_nat : ∀ s ≤ T, ω.2.1 (Set.Ioc 0 s) = (clockCount ω s : ℝ≥0∞) := by
    intro s hs
    have hfin_s : ω.2.1 (Set.Ioc 0 s) < ∞ :=
      (measure_mono (Set.Ioc_subset_Ioc_right hs)).trans_lt hfin
    obtain ⟨n, hn⟩ := hint.exists_eq_natCast measurableSet_Ioc hfin_s
    rw [clockCount_apply, hn, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  intro k hk
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨0, ⟨le_rfl, bot_le⟩, clockCount_zero ω⟩
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · exact ⟨T, ⟨bot_le, le_rfl⟩, rfl⟩
  let S : Set ℝ≥0 := {t ∈ Set.Icc (0 : ℝ≥0) T | k ≤ clockCount ω t}
  have hT_mem : T ∈ S := ⟨⟨bot_le, le_rfl⟩, hk_lt.le⟩
  let t₀ : ℝ≥0 := sInf S
  have ht₀_le : t₀ ≤ T := csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hT_mem
  have hk_le_t₀ : k ≤ clockCount ω t₀ := by
    let u (n : ℕ) : ℝ≥0 := min T (t₀ + 1 / ((n : ℝ≥0) + 1))
    have hu_anti : Antitone u := fun m n hmn ↦ by
      refine min_le_min_left T ?_
      gcongr
    have hu_ge : ∀ n : ℕ, t₀ ≤ u n := fun n ↦ le_min ht₀_le (le_self_add)
    have hu_mem : ∀ n : ℕ, k ≤ clockCount ω (u n) := by
      intro n
      by_cases hlt : t₀ < u n
      · obtain ⟨t_n, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt ⟨T, hT_mem⟩ hlt
        have hle : ω.2.1 (Set.Ioc 0 t_n) ≤ ω.2.1 (Set.Ioc 0 (u n)) :=
          measure_mono (Set.Ioc_subset_Ioc_right ht_lt.le)
        rw [hmeas_nat t_n ht_mem.1.2, hmeas_nat (u n) (min_le_left _ _), Nat.cast_le] at hle
        exact ht_mem.2.trans hle
      · have heq : t₀ = u n := le_antisymm (hu_ge n) (le_of_not_gt hlt)
        have hle_T : T ≤ t₀ + 1 / ((n : ℝ≥0) + 1) := by
          by_contra hnot
          have hlt' : t₀ + 1 / ((n : ℝ≥0) + 1) < T := lt_of_not_ge hnot
          have hmin : u n = t₀ + 1 / ((n : ℝ≥0) + 1) := min_eq_right hlt'.le
          have hpos : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by positivity
          exact absurd heq (ne_of_lt (by rw [hmin]; exact lt_add_of_pos_right t₀ hpos))
        have hTT : t₀ = T := le_antisymm ht₀_le (by
          by_contra hnot
          have hpos : 0 < 1 / ((n : ℝ≥0) + 1) := by positivity
          exact absurd (heq.trans (min_eq_left hle_T)) (ne_of_lt (lt_of_not_ge hnot)))
        rw [← heq, hTT]
        exact hk_lt.le
    have hinter : Set.Ioc (0 : ℝ≥0) t₀ = ⋂ n : ℕ, Set.Ioc 0 (u n) := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_iInter]
      refine ⟨fun ⟨hx0, hxt⟩ n ↦ ⟨hx0, hxt.trans (hu_ge n)⟩, fun hx ↦ ⟨(hx 0).1, ?_⟩⟩
      by_contra hnot
      have hpos : (0 : ℝ) < (x : ℝ) - (t₀ : ℝ) :=
        sub_pos.mpr (NNReal.coe_lt_coe.mpr (lt_of_not_ge hnot))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      have hx_le := NNReal.coe_le_coe.mpr ((hx n).2.trans (min_le_right _ _))
      have hstep : (t₀ : ℝ) + 1 / ((n : ℝ) + 1) < (x : ℝ) := by linarith
      simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] at hx_le
      linarith
    have hanti_set : Antitone (fun n : ℕ ↦ Set.Ioc (0 : ℝ≥0) (u n)) :=
      fun _ _ hmn ↦ Set.Ioc_subset_Ioc_right (hu_anti hmn)
    have hfin0 : ω.2.1 (Set.Ioc 0 (u 0)) ≠ ∞ :=
      ((measure_mono (Set.Ioc_subset_Ioc_right (min_le_left _ _))).trans_lt hfin).ne
    have htend := tendsto_measure_iInter_atTop
      (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hanti_set ⟨0, hfin0⟩
    rw [← hinter, hmeas_nat t₀ ht₀_le] at htend
    have hge_nat : ∀ n : ℕ, (k : ℝ≥0∞) ≤ ω.2.1 (Set.Ioc 0 (u n)) := fun n ↦ by
      rw [hmeas_nat (u n) (min_le_left _ _)]
      exact_mod_cast hu_mem n
    have htend_ge : (k : ℝ≥0∞) ≤ (clockCount ω t₀ : ℝ≥0∞) :=
      ge_of_tendsto htend (Eventually.of_forall hge_nat)
    exact Nat.cast_le.mp htend_ge
  have ht₀_pos : 0 < t₀ := by
    by_contra h0
    have h0' : t₀ = 0 := le_zero_iff.mp (not_lt.mp h0)
    rw [h0', clockCount_zero] at hk_le_t₀
    omega
  have hnot_bad := hM M le_rfl
  let q : ℝ := (t₀ : ℝ) * 2 ^ M / (T : ℝ)
  have hq_pos : 0 < q := div_pos (mul_pos (NNReal.coe_pos.mpr ht₀_pos) (by positivity))
    (NNReal.coe_pos.mpr hT_pos)
  have hq_le : q ≤ ((2 ^ M : ℕ) : ℝ) := by
    dsimp only [q]
    rw [div_le_iff₀ (NNReal.coe_pos.mpr hT_pos), Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht₀_le) (by positivity)).trans_eq
      (mul_comm _ _)
  let c : ℕ := Nat.ceil q
  have hc_pos : 0 < c := Nat.ceil_pos.mpr hq_pos
  have hc_le : c ≤ 2 ^ M := Nat.ceil_le.mpr hq_le
  let j : ℕ := c - 1
  have hj_lt : j < 2 ^ M := by omega
  have hj1_eq : j + 1 = c := by omega
  have hj_lt_t₀ : grid M j < t₀ := by
    rw [← NNReal.coe_lt_coe]
    have hlt_q : (j : ℝ) < q := Nat.lt_ceil.mp (by omega)
    dsimp only [grid, q] at hlt_q ⊢
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [lt_div_iff₀ (NNReal.coe_pos.mpr hT_pos)] at hlt_q
    exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ M)).mpr hlt_q
  have ht₀_le_b : t₀ ≤ grid M (j + 1) := by
    rw [← NNReal.coe_le_coe]
    have hq_le_c : q ≤ (c : ℝ) := Nat.le_ceil q
    rw [← hj1_eq] at hq_le_c
    dsimp only [grid, q] at hq_le_c ⊢
    rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (NNReal.coe_pos.mpr hT_pos)] at hq_le_c
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ M)).mpr hq_le_c
  have hb_le_T : grid M (j + 1) ≤ T := by
    dsimp only [grid]
    have hle : ((j + 1 : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ M := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ≥0).mpr (by omega : j + 1 ≤ 2 ^ M))
    have hmul : ((j + 1 : ℕ) : ℝ≥0) * T / 2 ^ M ≤ (2 : ℝ≥0) ^ M * T / 2 ^ M := by gcongr
    simpa using hmul
  have ha_not_mem : grid M j ∉ S := fun hmem ↦ hj_lt_t₀.not_ge (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ hmem)
  have hclock_a_lt : clockCount ω (grid M j) < k := by
    by_contra hnot
    exact ha_not_mem ⟨⟨bot_le, hj_lt_t₀.le.trans ht₀_le⟩, not_lt.mp hnot⟩
  have hslice_le : ω.2.1 (Set.Ioc (grid M j) (grid M (j + 1))) ≤ 1 := by
    have hsub_T : Set.Ioc (grid M j) (grid M (j + 1)) ⊆ Set.Ioc 0 T :=
      Set.Ioc_subset_Ioc bot_le hb_le_T
    have hfin_slice : ω.2.1 (Set.Ioc (grid M j) (grid M (j + 1))) < ∞ :=
      (measure_mono hsub_T).trans_lt hfin
    obtain ⟨n, hn⟩ := hint.exists_eq_natCast measurableSet_Ioc hfin_slice
    have hnot2 : ¬ 2 ≤ ⌊(ω.2.1 (Set.Ioc (grid M j) (grid M (j + 1)))).toNNReal⌋₊ := by
      intro h2
      exact hnot_bad ⟨⟨j, hj_lt⟩, h2⟩
    rw [hn] at hnot2 ⊢
    rw [ENNReal.toNNReal_natCast, Nat.floor_natCast] at hnot2
    exact_mod_cast (by omega : n ≤ 1)
  have hcover : Set.Ioc 0 t₀ ⊆ Set.Ioc 0 (grid M j) ∪ Set.Ioc (grid M j) (grid M (j + 1)) := by
    intro x ⟨hx0, hxt⟩
    rcases le_or_gt x (grid M j) with hxa | hax
    · exact Or.inl ⟨hx0, hxa⟩
    · exact Or.inr ⟨hax, hxt.trans ht₀_le_b⟩
  have hm_t₀ : ω.2.1 (Set.Ioc 0 t₀) ≤ (k : ℝ≥0∞) := by
    calc
      ω.2.1 (Set.Ioc 0 t₀)
        ≤ ω.2.1 (Set.Ioc 0 (grid M j) ∪ Set.Ioc (grid M j) (grid M (j + 1))) :=
          measure_mono hcover
      _ ≤ ω.2.1 (Set.Ioc 0 (grid M j)) + ω.2.1 (Set.Ioc (grid M j) (grid M (j + 1))) :=
          measure_union_le _ _
      _ ≤ ((clockCount ω (grid M j) : ℕ) : ℝ≥0∞) + 1 := by
          rw [hmeas_nat (grid M j) (hj_lt_t₀.le.trans ht₀_le)]
          exact add_le_add le_rfl hslice_le
      _ ≤ (k : ℝ≥0∞) := by exact_mod_cast (by omega : clockCount ω (grid M j) + 1 ≤ k)
  rw [hmeas_nat t₀ ht₀_le] at hm_t₀
  have ht₀_le_k : clockCount ω t₀ ≤ k := Nat.cast_le.mp hm_t₀
  exact ⟨t₀, ⟨bot_le, ht₀_le⟩, le_antisymm ht₀_le_k hk_le_t₀⟩

/-- **Pathwise coupling equivalence on `[0, T]`**: almost surely, if the auxiliary queue
`auxQueue` respects total server capacity `∑ i, m_i * Y_i(t) ≤ n` throughout `[0, T]`, then
`classCount (coupledFCFS Q t ω) = auxQueue Q t ω` for every `t ∈ [0, T]`. -/
theorem ae_coupledFCFS_eq_auxQueue_of_forall_sum_mul_le {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] (T : ℝ≥0) :
    ∀ᵐ ω ∂(coupledMeasure Q ν₀),
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T, ∑ i : Fin K, Q.m i * auxQueue Q t ω i ≤ Q.n) →
      ∀ t ∈ Set.Icc (0 : ℝ≥0) T, classCount (coupledFCFS Q t ω) = auxQueue Q t ω := by
  have hprm := isPoissonRandomMeasure_coupledMeasure Q ν₀
  let _ := isLocallyFiniteMeasure_unifRate_nnvolume Q
  filter_upwards [ae_clockCount_surjOn Q ν₀ T, hprm.ae_monotone_nat_count] with ω hsurj hmono
  intro hcap t ht
  have hclk_le : clockCount ω t ≤ clockCount ω T := by
    simpa only [clockCount_apply] using hmono ht.2
  have hwalk := coupledWalk_snd_eq_classCount_of_le Q ω (clockCount ω t) fun j hj ↦ by
    obtain ⟨s, hs, hcs⟩ := hsurj j (hj.le.trans hclk_le)
    have hcs_y : (coupledWalk Q ω j).2 = auxQueue Q s ω := by
      rw [auxQueue_def, hcs]
    rw [hcs_y]
    exact hcap s hs
  rw [coupledFCFS_def, auxQueue_def]
  exact hwalk.symm

end Papers.arxiv_2011_10521
