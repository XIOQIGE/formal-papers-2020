module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Chen, Wing Fung Chong, Runhuan
   Feng, Linfeng Zhang, "Pandemic risk management: resources contingency planning and
   allocation", arXiv:2012.03200 (v1), https://arxiv.org/abs/2012.03200v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03200.Defs
public import Papers.arxiv_2012_03200.DemandForecast
public import Papers.arxiv_2012_03200.SingleUseStockpiling
public import Papers.arxiv_2012_03200.DurableStockpiling
public import Papers.arxiv_2012_03200.Allocation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Errata Counterexample and Three-Pillar Synthesis (`arXiv:2012.03200v1`)

This module formalizes two components for Chen, Chong, Feng, and Zhang, *Pandemic Risk
Management: Resources Contingency Planning and Allocation* (`arXiv:2012.03200v1`), proved under
standard Lean axioms on canonical `Mathlib` and `PaperLib` carriers:

1. **Counterexample and verified repair for shortage region-ranking**: a two-region system on
   `EuclideanSpace ℝ (Fin 2)` satisfying all positivity and shortage hypotheses where descending
   raw-demand ranking admits no frugality-test cutoff and fails to produce a feasible global
   minimizer for every cutoff, whereas descending weighted marginal shortage cost
   $\omega^{(i)} \theta^{+(i)} X^{(i)}$ yields a unique cutoff and unique global minimizer.
2. **Closed-form multi-period synthesis, three-pillar pipeline, and three-region benchmark**:
   synthesizes the surplus and repaired shortage formulas into closed-form single-period and
   multi-period allocation operators, couples all three pillars from seven-compartment `SEIRD`
   initial states through durable ventilator and single-use PPE stockpiling to multi-period
   regional allocation, and verifies all regimes jointly on a three-region, three-period
   alliance benchmark.

## Main declarations

* `Papers.arxiv_2012_03200.errataDemand`, `Papers.arxiv_2012_03200.errataWeight`,
  `Papers.arxiv_2012_03200.errataShortageCost`, `Papers.arxiv_2012_03200.errataOversupplyCost`
* `Papers.arxiv_2012_03200.errata_hypotheses_satisfied`,
  `Papers.arxiv_2012_03200.not_exists_passesFrugalityTest_of_antitone_errataDemand`,
  `Papers.arxiv_2012_03200.not_exists_passesFrugalityTest_errata_rawDemand`,
  `Papers.arxiv_2012_03200.not_optimal_shortageHolisticAlloc_errata_rawDemand`,
  `Papers.arxiv_2012_03200.repaired_errata_unique_optimal`
* `Papers.arxiv_2012_03200.optimalRegionalAlloc`,
  `Papers.arxiv_2012_03200.optimalMultiPeriodAlloc`,
  `Papers.arxiv_2012_03200.optimalMultiPeriodAlloc_mem_and_unique_isMinOn`,
  `Papers.arxiv_2012_03200.durableStockpile_and_multiPeriodAlloc_unique_optimal`,
  `Papers.arxiv_2012_03200.seird_threePillar_pipeline_optimal`,
  `Papers.arxiv_2012_03200.allianceDemand`,
  `Papers.arxiv_2012_03200.threeRegion_alliance_endToEnd_nonvacuity`

## Source correspondence

* Pillar I (`jri-manuscript.tex:258-395`), Pillar II (`L396-562`, `L2228-2242`), and Pillar III
  (`L563-736`, `L2294-2512`): end-to-end three-pillar risk management pipeline (`fig:input_output`,
  `L181-229`, `L394`) and shortage region-ranking (`L720-735`, `L2300-2317`, `L2511`).

## Formalization Notes

In `jri-manuscript.tex:720-735` and `jri-manuscript.tex:2300-2317`, regions under shortage are
sorted by descending raw demand $X^{[1]} \ge \dots \ge X^{[n]} > 0$ (`L2511` equates descending
KKT multipliers $\lambda_1^{(i)} = \mu - \omega^{(i)} \theta^{+(i)} X^{(i)}$ with ascending raw
demands). Under heterogeneous shortage cost weights, existence of a frugality cutoff and
optimality require sorting by descending $\omega^{(i)} \theta^{+(i)} X^{(i)}$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2012_03200

open scoped BigOperators

/-! ### Part 1: Two-region counterexample to raw-demand ranking and verified repair -/

/-- Regional demands $(10, 8)$ for the two-region heterogeneous shortage-cost benchmark. -/
def errataDemand : Fin 2 → ℝ := ![10, 8]
/-- Demand of region `0` in the two-region benchmark. -/
@[simp] theorem errataDemand_zero : errataDemand 0 = 10 := by rfl
/-- Demand of region `1` in the two-region benchmark. -/
@[simp] theorem errataDemand_one : errataDemand 1 = 8 := by rfl

/-- Unit regional priority weights $(1, 1)$ for the two-region benchmark. -/
def errataWeight : Fin 2 → ℝ := ![1, 1]
/-- Priority weight of region `0` in the two-region benchmark. -/
@[simp] theorem errataWeight_zero : errataWeight 0 = 1 := by rfl
/-- Priority weight of region `1` in the two-region benchmark. -/
@[simp] theorem errataWeight_one : errataWeight 1 = 1 := by rfl

/-- Heterogeneous regional shortage cost coefficients $(1, 10)$ for the two-region benchmark. -/
def errataShortageCost : Fin 2 → ℝ := ![1, 10]
/-- Shortage cost coefficient of region `0` in the two-region benchmark. -/
@[simp] theorem errataShortageCost_zero : errataShortageCost 0 = 1 := by rfl
/-- Shortage cost coefficient of region `1` in the two-region benchmark. -/
@[simp] theorem errataShortageCost_one : errataShortageCost 1 = 10 := by rfl

/-- Unit regional oversupply cost coefficients $(1, 1)$ for the two-region benchmark. -/
def errataOversupplyCost : Fin 2 → ℝ := ![1, 1]
/-- Oversupply cost coefficient of region `0` in the two-region benchmark. -/
@[simp] theorem errataOversupplyCost_zero : errataOversupplyCost 0 = 1 := by rfl
/-- Oversupply cost coefficient of region `1` in the two-region benchmark. -/
@[simp] theorem errataOversupplyCost_one : errataOversupplyCost 1 = 1 := by rfl

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private theorem apply_of_antitone_fin2_lt {f : Fin 2 → ℝ} (hf : f 0 < f 1)
    {σ : Equiv.Perm (Fin 2)} (hant : Antitone (f ∘ σ)) : σ 0 = 1 ∧ σ 1 = 0 := by
  have hle : f (σ 1) ≤ f (σ 0) := hant (by decide : (0 : Fin 2) ≤ 1)
  have hne : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  rcases fin2_eq_zero_or_one (σ 0) with h0 | h0 <;> rcases fin2_eq_zero_or_one (σ 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1] at hle; linarith
  · exact ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) hne

private theorem eq_refl_of_antitone_fin2 {f : Fin 2 → ℝ} (hf : f 1 < f 0)
    {σ : Equiv.Perm (Fin 2)} (hant : Antitone (f ∘ σ)) : σ = Equiv.refl (Fin 2) := by
  have hle : f (σ 1) ≤ f (σ 0) := hant (by decide : (0 : Fin 2) ≤ 1)
  have hne : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
  rcases fin2_eq_zero_or_one (σ 0) with h0 | h0 <;> rcases fin2_eq_zero_or_one (σ 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · ext i; fin_cases i <;> simp [h0, h1]
  · rw [h0, h1] at hle; linarith
  · exact absurd (h0.trans h1.symm) hne

/-- Joint verification of all standing positivity, strict demand ordering, descending raw-demand
permutation identity, and aggregate shortage hypotheses for the two-region system at $K = 5$. -/
theorem errata_hypotheses_satisfied :
    (∀ i, 0 < errataDemand i) ∧ errataDemand 1 < errataDemand 0 ∧
      Tuple.sortDesc errataDemand = Equiv.refl (Fin 2) ∧ (∀ i, 0 < errataWeight i) ∧
      (∀ i, 0 < errataShortageCost i) ∧ (∀ i, 0 < errataOversupplyCost i) ∧
      (0 : ℝ) < 5 ∧ (5 : ℝ) ≤ ∑ r : Fin 2, errataDemand r := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num,
    eq_refl_of_antitone_fin2 (by norm_num) (Tuple.antitone_sortDesc errataDemand),
    fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i ↦ by fin_cases i <;> norm_num, by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩

/-- Any permutation `σ` sorting `errataDemand` in descending order admits no cutoff index
`I : Fin 2` passing `PassesFrugalityTest` at supply $K = 5$. -/
theorem not_exists_passesFrugalityTest_of_antitone_errataDemand
    {σ : Equiv.Perm (Fin 2)} (hσ : Antitone (errataDemand ∘ σ)) :
    ¬ ∃ I : Fin 2,
      PassesFrugalityTest σ errataDemand errataWeight errataShortageCost 5 I := by
  rw [eq_refl_of_antitone_fin2 (by norm_num) hσ]; rintro ⟨I, hI⟩
  rw [passesFrugalityTest_iff] at hI; rcases fin2_eq_zero_or_one I with rfl | rfl
  · have h := hI.2.2 1 (by decide : (0 : Fin 2) < 1); rw [shortageHarmonicWeight_apply] at h
    simp only [Finset.sum_filter, Fin.sum_univ_two, Equiv.refl_apply] at h; norm_num at h
  · have h := hI.2.1 0 (by decide : (0 : Fin 2) ≤ 1); rw [shortageHarmonicWeight_apply] at h
    simp only [Finset.sum_filter, Fin.sum_univ_two, Equiv.refl_apply] at h; norm_num at h

/-- Under `Tuple.sortDesc errataDemand`, no cutoff index `I : Fin 2` satisfies
`PassesFrugalityTest` at supply $K = 5$. -/
theorem not_exists_passesFrugalityTest_errata_rawDemand :
    ¬ ∃ I : Fin 2, PassesFrugalityTest (Tuple.sortDesc errataDemand)
      errataDemand errataWeight errataShortageCost 5 I :=
  not_exists_passesFrugalityTest_of_antitone_errataDemand (Tuple.antitone_sortDesc errataDemand)

/-- Under `Tuple.sortDesc errataDemand` at supply $K = 5$, for every candidate cutoff `I : Fin 2`,
`shortageHolisticAlloc` fails to be a feasible global minimizer of `regionalAllocObj` on
`ODE.massSimplex (Fin 2) 5`: cutoff `I = 0` yields `(5, 0)` with strictly suboptimal cost
`665 / 2 > 95`, while cutoff `I = 1` assigns `-20 / 11 < 0` to region `0`. -/
theorem not_optimal_shortageHolisticAlloc_errata_rawDemand (I : Fin 2) :
    ¬ (shortageHolisticAlloc (Tuple.sortDesc errataDemand)
          errataDemand errataWeight errataShortageCost 5 I ∈ ODE.massSimplex (Fin 2) 5 ∧
        IsMinOn (regionalAllocObj errataDemand errataWeight
            errataShortageCost errataOversupplyCost) (ODE.massSimplex (Fin 2) 5)
          (shortageHolisticAlloc (Tuple.sortDesc errataDemand)
            errataDemand errataWeight errataShortageCost 5 I)) := by
  rw [eq_refl_of_antitone_fin2 (by norm_num) (Tuple.antitone_sortDesc errataDemand)]
  rintro ⟨hfeas, hmin⟩; rcases fin2_eq_zero_or_one I with rfl | rfl
  · let alt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 5]
    have hineq := isMinOn_iff.mp hmin alt (ODE.mem_massSimplex_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [alt], by rw [Fin.sum_univ_two]; simp [alt]⟩)
    have halloc0 : shortageHolisticAlloc (Equiv.refl (Fin 2))
        errataDemand errataWeight errataShortageCost 5 0 0 = 5 := by
      have h := shortageHolisticAlloc_apply_perm_of_le (Equiv.refl (Fin 2))
        errataDemand errataWeight errataShortageCost 5 (le_refl (0 : Fin 2))
      rw [Equiv.refl_apply, frugalityVirtualAlloc_apply, shortageHarmonicWeight_apply] at h
      simp only [Finset.sum_filter, Fin.sum_univ_two, Equiv.refl_apply] at h; rw [h]; simp
    have halloc1 : shortageHolisticAlloc (Equiv.refl (Fin 2))
        errataDemand errataWeight errataShortageCost 5 0 1 = 0 := by
      simpa [show ¬ ((1 : Fin 2) ≤ 0) by decide] using shortageHolisticAlloc_apply_perm
        (Equiv.refl (Fin 2)) errataDemand errataWeight errataShortageCost 5 0 1
    rw [regionalAllocObj_apply, regionalAllocObj_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      halloc0, halloc1] at hineq
    simp only [alt, Matrix.cons_val_zero, Matrix.cons_val_one, errataWeight_zero,
      errataWeight_one, errataShortageCost_zero, errataShortageCost_one,
      errataOversupplyCost_zero, errataOversupplyCost_one, errataDemand_zero,
      errataDemand_one, imbalanceCost_apply] at hineq; norm_num at hineq
  · have h0 : shortageHolisticAlloc (Equiv.refl (Fin 2))
        errataDemand errataWeight errataShortageCost 5 1 0 = -20 / 11 := by
      have h := shortageHolisticAlloc_apply_perm_of_le (Equiv.refl (Fin 2))
        errataDemand errataWeight errataShortageCost 5 (by decide : (0 : Fin 2) ≤ 1)
      rw [Equiv.refl_apply, frugalityVirtualAlloc_apply, shortageHarmonicWeight_apply] at h
      simp only [Finset.sum_filter, Fin.sum_univ_two, Equiv.refl_apply] at h
      rw [h]; simp; norm_num
    linarith [(ODE.mem_massSimplex_iff.mp hfeas).1 0]

/-- Under descending weighted marginal shortage cost $\omega^{(i)} \theta^{+(i)} X^{(i)}$, cutoff
`I = 0` uniquely satisfies `PassesFrugalityTest` for the two-region system at $K = 5$, and
`shortageHolisticAlloc` evaluates to $(0, 5)$, the unique global minimizer of `regionalAllocObj`
on `ODE.massSimplex (Fin 2) 5`. -/
theorem repaired_errata_unique_optimal :
    let σ_marg := Tuple.sortDesc
      (fun i : Fin 2 ↦ errataWeight i * errataShortageCost i * errataDemand i)
    PassesFrugalityTest σ_marg errataDemand errataWeight errataShortageCost 5 0 ∧
      (∀ I : Fin 2,
        PassesFrugalityTest σ_marg errataDemand errataWeight errataShortageCost 5 I → I = 0) ∧
      shortageHolisticAlloc σ_marg errataDemand errataWeight errataShortageCost 5 0 =
        WithLp.toLp 2 ![0, 5] ∧
      WithLp.toLp 2 ![0, 5] ∈ ODE.massSimplex (Fin 2) 5 ∧
      IsMinOn (regionalAllocObj errataDemand errataWeight
          errataShortageCost errataOversupplyCost)
        (ODE.massSimplex (Fin 2) 5) (WithLp.toLp 2 ![0, 5]) ∧
      ∀ y ∈ ODE.massSimplex (Fin 2) 5,
        regionalAllocObj errataDemand errataWeight errataShortageCost errataOversupplyCost y ≤
          regionalAllocObj errataDemand errataWeight errataShortageCost errataOversupplyCost
            (WithLp.toLp 2 ![0, 5]) →
        y = WithLp.toLp 2 ![0, 5] := by
  intro σ_marg
  obtain ⟨hσ0, hσ1⟩ : σ_marg 0 = 1 ∧ σ_marg 1 = 0 :=
    apply_of_antitone_fin2_lt (by norm_num) (Tuple.antitone_sortDesc _)
  have hX : ∀ i, 0 ≤ errataDemand i := fun i ↦ by fin_cases i <;> norm_num
  have hω : ∀ i, 0 < errataWeight i := fun i ↦ by fin_cases i <;> norm_num
  have hθPos : ∀ i, 0 < errataShortageCost i := fun i ↦ by fin_cases i <;> norm_num
  have hθNeg : ∀ i, 0 < errataOversupplyCost i := fun i ↦ by fin_cases i <;> norm_num
  have hshort : (5 : ℝ) ≤ ∑ r : Fin 2, errataDemand r := by rw [Fin.sum_univ_two]; norm_num
  have hfrug0 : PassesFrugalityTest σ_marg errataDemand errataWeight errataShortageCost 5 0 := by
    rw [passesFrugalityTest_iff]; refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [Finset.sum_filter, Fin.sum_univ_two]; rw [hσ0]; simp; norm_num
    · rcases fin2_eq_zero_or_one i with rfl | rfl
      · rw [shortageHarmonicWeight_apply]
        simp only [Finset.sum_filter, Fin.sum_univ_two]; rw [hσ0]; simp
      · exact absurd hi (by decide)
    · rcases fin2_eq_zero_or_one i with rfl | rfl
      · exact absurd hi (by decide)
      · rw [shortageHarmonicWeight_apply]
        simp only [Finset.sum_filter, Fin.sum_univ_two]; rw [hσ0, hσ1]; simp; norm_num
  obtain ⟨Istar, _, huniq⟩ :=
    existsUnique_passesFrugalityTest_sortDesc_marginalCost hX hω hθPos (by norm_num) hshort
  have h0_eq : (0 : Fin 2) = Istar := huniq 0 hfrug0
  have halloc_eq : shortageHolisticAlloc σ_marg errataDemand errataWeight errataShortageCost 5 0 =
      WithLp.toLp 2 ![0, 5] := by
    ext i; rcases fin2_eq_zero_or_one i with rfl | rfl
    · have h := shortageHolisticAlloc_apply_perm σ_marg
        errataDemand errataWeight errataShortageCost 5 0 1
      rw [hσ1] at h; simpa [show ¬ ((1 : Fin 2) ≤ 0) by decide] using h
    · have h := shortageHolisticAlloc_apply_perm_of_le σ_marg
        errataDemand errataWeight errataShortageCost 5 (le_refl (0 : Fin 2))
      rw [hσ0, frugalityVirtualAlloc_apply, shortageHarmonicWeight_apply] at h
      simp only [Finset.sum_filter, Fin.sum_univ_two] at h; rw [h, hσ0]; simp
  refine ⟨hfrug0, fun I hI ↦ (huniq I hI).trans h0_eq.symm, halloc_eq,
    halloc_eq ▸ shortageHolisticAlloc_mem_massSimplex hX hω hθPos hfrug0,
    halloc_eq ▸ isMinOn_regionalAllocObj_shortageHolisticAlloc hX hω hθPos hθNeg hfrug0,
    fun y hy hle ↦ ?_⟩
  rw [← halloc_eq] at hle ⊢
  exact eq_shortageHolisticAlloc_of_regionalAllocObj_le hX hω hθPos hθNeg hfrug0 hy hle

/-! ### Part 2: Closed-form single-period and multi-period allocation synthesis -/

/-- Closed-form single-period optimal regional resource allocation across $n$ regions: returns
`surplusOptimalAlloc` under aggregate surplus $\sum_r X^{(r)} < K$, and under aggregate shortage
$0 \le K \le \sum_r X^{(r)}$ with valid non-negative demands and positive weights/shortage costs
returns `shortageHolisticAlloc` at the unique frugality-test cutoff under descending weighted
marginal shortage cost $\omega^{(i)} \theta^{+(i)} X^{(i)}$. -/
noncomputable def optimalRegionalAlloc {n : ℕ} [NeZero n]
    (X ω θPos θNeg : Fin n → ℝ) (K : ℝ) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if ∑ r : Fin n, X r < K then surplusOptimalAlloc X ω θNeg K
    else if h : (∀ i, 0 ≤ X i) ∧ (∀ i, 0 < ω i) ∧ (∀ i, 0 < θPos i) ∧
        0 ≤ K ∧ K ≤ ∑ r : Fin n, X r then
      shortageHolisticAlloc (Tuple.sortDesc (fun i : Fin n ↦ ω i * θPos i * X i)) X ω θPos K
        (existsUnique_passesFrugalityTest_sortDesc_marginalCost
          h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).choose
    else 0

/-- Under system-wide surplus $\sum_r X^{(r)} < K$, `optimalRegionalAlloc` reduces to
`surplusOptimalAlloc`. -/
theorem optimalRegionalAlloc_of_gt {n : ℕ} [NeZero n]
    {X ω θPos θNeg : Fin n → ℝ} {K : ℝ} (hsur : ∑ r : Fin n, X r < K) :
    optimalRegionalAlloc X ω θPos θNeg K = surplusOptimalAlloc X ω θNeg K := by
  simp [optimalRegionalAlloc, hsur]

/-- Under system-wide shortage $0 \le K \le \sum_r X^{(r)}$, `optimalRegionalAlloc` coincides
with `shortageHolisticAlloc` at any cutoff `I` passing `PassesFrugalityTest` under descending
weighted marginal shortage cost. -/
theorem optimalRegionalAlloc_of_le {n : ℕ} [NeZero n]
    {X ω θPos θNeg : Fin n → ℝ} {K : ℝ} {I : Fin n}
    (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i)
    (hK_nonneg : 0 ≤ K) (hshort : K ≤ ∑ r : Fin n, X r)
    (hfrug : PassesFrugalityTest
      (Tuple.sortDesc (fun i : Fin n ↦ ω i * θPos i * X i)) X ω θPos K I) :
    optimalRegionalAlloc X ω θPos θNeg K =
      shortageHolisticAlloc
        (Tuple.sortDesc (fun i : Fin n ↦ ω i * θPos i * X i)) X ω θPos K I := by
  dsimp only [optimalRegionalAlloc]; split_ifs with h1 h2
  · linarith
  · have hex := existsUnique_passesFrugalityTest_sortDesc_marginalCost
      h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2
    rw [hex.unique hex.choose_spec.1 hfrug]
  · exact absurd ⟨hX, hω, hθPos, hK_nonneg, hshort⟩ h2

/-- Global simplex feasibility, optimality, and uniqueness of `optimalRegionalAlloc` for any
single-period supply $K \ge 0$. -/
theorem optimalRegionalAlloc_mem_and_unique_isMinOn {n : ℕ} [NeZero n]
    {X ω θPos θNeg : Fin n → ℝ} {K : ℝ}
    (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i)
    (hθNeg : ∀ i, 0 < θNeg i) (hK : 0 ≤ K) :
    optimalRegionalAlloc X ω θPos θNeg K ∈ ODE.massSimplex (Fin n) K ∧
      IsMinOn (regionalAllocObj X ω θPos θNeg) (ODE.massSimplex (Fin n) K)
        (optimalRegionalAlloc X ω θPos θNeg K) ∧
      ∀ y ∈ ODE.massSimplex (Fin n) K,
        regionalAllocObj X ω θPos θNeg y ≤
          regionalAllocObj X ω θPos θNeg (optimalRegionalAlloc X ω θPos θNeg K) →
        y = optimalRegionalAlloc X ω θPos θNeg K := by
  rcases lt_or_ge (∑ r : Fin n, X r) K with hsur | hshort
  · rw [optimalRegionalAlloc_of_gt hsur]
    exact ⟨surplusOptimalAlloc_mem_massSimplex hX hω hθNeg hsur,
      isMinOn_regionalAllocObj_surplusOptimalAlloc hω (fun i ↦ (hθPos i).le) hθNeg hsur,
      fun y hy hle ↦
        eq_surplusOptimalAlloc_of_regionalAllocObj_le hω (fun i ↦ (hθPos i).le) hθNeg hsur hy hle⟩
  · obtain ⟨I, hfrug, _⟩ :=
      existsUnique_passesFrugalityTest_sortDesc_marginalCost hX hω hθPos hK hshort
    rw [optimalRegionalAlloc_of_le hX hω hθPos hK hshort hfrug]
    exact ⟨shortageHolisticAlloc_mem_massSimplex hX hω hθPos hfrug,
      isMinOn_regionalAllocObj_shortageHolisticAlloc hX hω hθPos hθNeg hfrug,
      fun y hy hle ↦
        eq_shortageHolisticAlloc_of_regionalAllocObj_le hX hω hθPos hθNeg hfrug hy hle⟩

/-- Period-by-period optimal multi-period regional allocation schedule over $m$ periods and $n$
regions. -/
noncomputable def optimalMultiPeriodAlloc {m n : ℕ} [NeZero n]
    (X ω θPos θNeg : Fin m → Fin n → ℝ) (K : Fin m → ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  optimalRegionalAlloc (X j) (ω j) (θPos j) (θNeg j) (K j)

/-- Period evaluation of `optimalMultiPeriodAlloc`. -/
@[simp] theorem optimalMultiPeriodAlloc_apply {m n : ℕ} [NeZero n]
    (X ω θPos θNeg : Fin m → Fin n → ℝ) (K : Fin m → ℝ) (j : Fin m) :
    optimalMultiPeriodAlloc X ω θPos θNeg K j =
      optimalRegionalAlloc (X j) (ω j) (θPos j) (θNeg j) (K j) := by rfl

/-- Unapplied function representation of `optimalMultiPeriodAlloc`. -/
theorem optimalMultiPeriodAlloc_def {m n : ℕ} [NeZero n]
    (X ω θPos θNeg : Fin m → Fin n → ℝ) (K : Fin m → ℝ) :
    optimalMultiPeriodAlloc X ω θPos θNeg K = fun j : Fin m ↦
      optimalRegionalAlloc (X j) (ω j) (θPos j) (θNeg j) (K j) := by rfl

/-- Global feasibility, optimality, and uniqueness of `optimalMultiPeriodAlloc` on
`multiPeriodAllocFeasibleSet K` across all $m$ periods and $n$ regions. -/
theorem optimalMultiPeriodAlloc_mem_and_unique_isMinOn {m n : ℕ} [NeZero n]
    {X ω θPos θNeg : Fin m → Fin n → ℝ} {K : Fin m → ℝ}
    (hX : ∀ j i, 0 ≤ X j i) (hω : ∀ j i, 0 < ω j i) (hθPos : ∀ j i, 0 < θPos j i)
    (hθNeg : ∀ j i, 0 < θNeg j i) (hK : ∀ j, 0 ≤ K j) :
    optimalMultiPeriodAlloc X ω θPos θNeg K ∈ multiPeriodAllocFeasibleSet K ∧
      IsMinOn (multiPeriodAllocObj X ω θPos θNeg) (multiPeriodAllocFeasibleSet K)
        (optimalMultiPeriodAlloc X ω θPos θNeg K) ∧
      ∀ y ∈ multiPeriodAllocFeasibleSet K,
        multiPeriodAllocObj X ω θPos θNeg y ≤
          multiPeriodAllocObj X ω θPos θNeg (optimalMultiPeriodAlloc X ω θPos θNeg K) →
        y = optimalMultiPeriodAlloc X ω θPos θNeg K := by
  have hper := fun j : Fin m ↦
    optimalRegionalAlloc_mem_and_unique_isMinOn (hX j) (hω j) (hθPos j) (hθNeg j) (hK j)
  have hfeas : optimalMultiPeriodAlloc X ω θPos θNeg K ∈ multiPeriodAllocFeasibleSet K :=
    mem_multiPeriodAllocFeasibleSet_iff.mpr fun j ↦ (hper j).1
  have hmin : IsMinOn (multiPeriodAllocObj X ω θPos θNeg) (multiPeriodAllocFeasibleSet K)
      (optimalMultiPeriodAlloc X ω θPos θNeg K) :=
    (isMinOn_multiPeriodAllocObj_iff X ω θPos θNeg K hfeas).mpr fun j ↦ (hper j).2.1
  refine ⟨hfeas, hmin, fun y hy hle ↦ ?_⟩
  have hy_per := (isMinOn_multiPeriodAllocObj_iff X ω θPos θNeg K hy).mp
    (isMinOn_iff.mpr fun z hz ↦ hle.trans (isMinOn_iff.mp hmin z hz))
  ext j i
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
    ((hper j).2.2 (y j) (mem_multiPeriodAllocFeasibleSet_iff.mp hy j)
      (isMinOn_iff.mp (hy_per j) _ (hper j).1))

/-- End-to-end coupling of centralized durable stockpiling and multi-period regional resource
allocation: for $m, n > 0$, aggregate regional demand admits a unique optimal initial durable
stockpile $K_0^* \ge 0$ minimizing `durableStockpileObj` on $[0, \infty)$, and feeding the
resulting accumulated supply trajectory $K_j = K_0^* + a (j + 1)$ into `optimalMultiPeriodAlloc`
yields the unique global minimizer of `multiPeriodAllocObj` on `multiPeriodAllocFeasibleSet K`. -/
theorem durableStockpile_and_multiPeriodAlloc_unique_optimal {m n : ℕ} [NeZero m] [NeZero n]
    {X ω θPos θNeg : Fin m → Fin n → ℝ} {ω_s θPos_s θNeg_s c_s : Fin m → ℝ} {a c₀ : ℝ}
    (hX : ∀ j i, 0 ≤ X j i) (hω_s : ∀ j, 0 < ω_s j) (hθPos_s : ∀ j, 0 < θPos_s j)
    (hθNeg_s : ∀ j, 0 < θNeg_s j) (hc_s : ∀ j, 0 ≤ c_s j) (hc₀ : 0 ≤ c₀) (ha : 0 ≤ a)
    (hω : ∀ j i, 0 < ω j i) (hθPos : ∀ j i, 0 < θPos j i) (hθNeg : ∀ j i, 0 < θNeg j i) :
    let X_agg : Fin m → ℝ := fun j ↦ ∑ i : Fin n, X j i
    (∃! K₀ : ℝ, 0 ≤ K₀ ∧
      IsMinOn (durableStockpileObj X_agg ω_s θPos_s θNeg_s c_s a c₀) (Set.Ici 0) K₀) ∧
    ∀ K₀ : ℝ, 0 ≤ K₀ →
      IsMinOn (durableStockpileObj X_agg ω_s θPos_s θNeg_s c_s a c₀) (Set.Ici 0) K₀ →
      let K := durableDailySupply K₀ a
      optimalMultiPeriodAlloc X ω θPos θNeg K ∈ multiPeriodAllocFeasibleSet K ∧
        IsMinOn (multiPeriodAllocObj X ω θPos θNeg) (multiPeriodAllocFeasibleSet K)
          (optimalMultiPeriodAlloc X ω θPos θNeg K) ∧
        ∀ y ∈ multiPeriodAllocFeasibleSet K,
          multiPeriodAllocObj X ω θPos θNeg y ≤
            multiPeriodAllocObj X ω θPos θNeg (optimalMultiPeriodAlloc X ω θPos θNeg K) →
          y = optimalMultiPeriodAlloc X ω θPos θNeg K := by
  intro X_agg
  have hS := totalMarginalStockpileCost_nonneg ω_s c_s c₀ (fun j ↦ (hω_s j).le) hc_s hc₀
  obtain ⟨J, hJ⟩ := exists_isDurableThreshold_tupleSort (unstockedShortage X_agg a)
    ω_s θPos_s θNeg_s (fun j ↦ (hω_s j).le) (fun j ↦ (hθNeg_s j).le) hS
  obtain ⟨hK₀_nn, hK₀_min⟩ := durableOptimalStockpile_tupleSort_isMinOn
    X_agg ω_s θPos_s θNeg_s c_s a c₀ hω_s hθPos_s (fun j ↦ (hθNeg_s j).le) hJ
  refine ⟨⟨_, ⟨hK₀_nn, hK₀_min⟩, fun K₀ ⟨hnn, hmin⟩ ↦
    eq_durableOptimalStockpile_of_isMinOn (Tuple.sort (unstockedShortage X_agg a))
      X_agg ω_s θPos_s θNeg_s c_s a c₀ (Tuple.monotone_sort _) hω_s hθPos_s hθNeg_s hJ
      hnn hmin⟩, fun K₀ hnn _ ↦
      optimalMultiPeriodAlloc_mem_and_unique_isMinOn hX hω hθPos hθNeg fun j ↦ by
        rw [durableDailySupply_apply]
        exact add_nonneg hnn (mul_nonneg ha (by positivity))⟩

/-! ### Part 3: Concrete three-region, three-period alliance benchmark (`n = 3, m = 3`) -/

/-- Regional demand schedule across $m = 3$ periods and $n = 3$ regions with staggered wave
peaks: region `0` peaks on period `0` (`30`), region `1` peaks on period `1` (`44`), and region
`2` peaks on period `2` (`8`). -/
def allianceDemand : Fin 3 → Fin 3 → ℝ := ![![30, 10, 2], ![10, 44, 6], ![2, 4, 8]]

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

private theorem perm_fin3_of_monotone {f : Fin 3 → ℝ} {a b c : Fin 3}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hmin : ∀ x, x ≠ a → f a < f x)
    (hmax : ∀ x, x ≠ c → f x < f c) {σ : Equiv.Perm (Fin 3)} (hm : Monotone (f ∘ σ)) :
    σ 0 = a ∧ σ 1 = b ∧ σ 2 = c := by
  have hσ0 : σ 0 = a := by
    by_contra hne; linarith [hmin (σ 0) hne,
      show f (σ 0) ≤ f a by simpa using hm (Fin.zero_le (σ.symm a))]
  have hσ2 : σ 2 = c := by
    by_contra hne
    have hle2 : σ.symm c ≤ 2 := by generalize hk : σ.symm c = k; fin_cases k <;> decide
    linarith [hmax (σ 2) hne, show f c ≤ f (σ 2) by simpa using hm hle2]
  have h1a : σ 1 ≠ a := fun h ↦ absurd (σ.injective (h.trans hσ0.symm)) (by decide)
  have h1c : σ 1 ≠ c := fun h ↦ absurd (σ.injective (h.trans hσ2.symm)) (by decide)
  refine ⟨hσ0, ?_, hσ2⟩; generalize hk : σ 1 = k at h1a h1c
  fin_cases k <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- End-to-end intended-domain joint non-vacuity for the three-region, three-period alliance
benchmark: all parameters are strictly positive with staggered regional demand peaks, the
durable stockpiling threshold is strictly interior at `J = 1` with unique optimal initial
stockpile $K_0^* = 24 > 0$, period `0` exhibits strict aggregate shortage ($0 < 34 < 42$) with
partial cutoff `I = 1` allocating $(28, 6, 0)$, and period `2` exhibits strict aggregate surplus
($14 < 54$) allocating $(22, 14, 18)$ strictly above every regional demand. -/
theorem threeRegion_alliance_endToEnd_nonvacuity :
    let X_agg : Fin 3 → ℝ := fun j ↦ ∑ i : Fin 3, allianceDemand j i
    let a : ℝ := 10; let c₀ : ℝ := 5
    let ω_s : Fin 3 → ℝ := ![1, 1, 1]; let θPos_s : Fin 3 → ℝ := ![2, 2, 2]
    let θNeg_s : Fin 3 → ℝ := ![1, 1, 1]; let c_s : Fin 3 → ℝ := ![1, 1, 1]
    let ω : Fin 3 → Fin 3 → ℝ := fun _ ↦ ![1, 1, 1]
    let θPos : Fin 3 → Fin 3 → ℝ := fun _ ↦ ![2, 1, 1]
    let θNeg : Fin 3 → Fin 3 → ℝ := fun _ ↦ ![1, 2, 2]
    let Y := unstockedShortage X_agg a; let S := totalMarginalStockpileCost ω_s c_s c₀
    let K := durableDailySupply (24 : ℝ) a
    let allocStar := optimalMultiPeriodAlloc allianceDemand ω θPos θNeg K
    ((∀ j i, 0 < allianceDemand j i) ∧
        allianceDemand 1 0 < allianceDemand 0 0 ∧ allianceDemand 2 0 < allianceDemand 0 0 ∧
        allianceDemand 0 1 < allianceDemand 1 1 ∧ allianceDemand 2 1 < allianceDemand 1 1 ∧
        allianceDemand 0 2 < allianceDemand 2 2 ∧ allianceDemand 1 2 < allianceDemand 2 2 ∧
        (∀ j, 0 < ω_s j ∧ 0 < θPos_s j ∧ 0 < θNeg_s j ∧ 0 < c_s j) ∧
        (∀ j i, 0 < ω j i ∧ 0 < θPos j i ∧ 0 < θNeg j i) ∧ 0 < a ∧ 0 < c₀) ∧
      (IsDurableThreshold (Tuple.sort Y) Y ω_s θPos_s θNeg_s S 1 ∧
        durableOptimalStockpile (Tuple.sort Y) Y ω_s θPos_s θNeg_s S 1 = 24 ∧
        IsMinOn (durableStockpileObj X_agg ω_s θPos_s θNeg_s c_s a c₀) (Set.Ici 0) 24) ∧
      (0 < K 0 ∧ K 0 < X_agg 0 ∧
        PassesFrugalityTest
          (Tuple.sortDesc (fun i : Fin 3 ↦ ω 0 i * θPos 0 i * allianceDemand 0 i))
          (allianceDemand 0) (ω 0) (θPos 0) (K 0) 1 ∧
        allocStar 0 0 = 28 ∧ allocStar 0 1 = 6 ∧ allocStar 0 2 = 0) ∧
      (X_agg 2 < K 2 ∧ (∀ i : Fin 3, allianceDemand 2 i < allocStar 2 i) ∧
        allocStar 2 0 = 22 ∧ allocStar 2 1 = 14 ∧ allocStar 2 2 = 18) ∧
      (allocStar ∈ multiPeriodAllocFeasibleSet K ∧
        IsMinOn (multiPeriodAllocObj allianceDemand ω θPos θNeg)
          (multiPeriodAllocFeasibleSet K) allocStar) := by
  intro X_agg a c₀ ω_s θPos_s θNeg_s c_s ω θPos θNeg Y S K allocStar
  have hXagg : X_agg 0 = 42 ∧ X_agg 1 = 60 ∧ X_agg 2 = 14 := by
    dsimp [X_agg, allianceDemand]; repeat rw [Fin.sum_univ_three]
    norm_num
  have hY : Y 0 = 32 ∧ Y 1 = 40 ∧ Y 2 = -16 := by
    dsimp [Y, a]; repeat rw [unstockedShortage_apply]
    rw [hXagg.1, hXagg.2.1, hXagg.2.2]; norm_num
  have hS : S = 8 := by
    dsimp [S, ω_s, c_s, c₀]; rw [totalMarginalStockpileCost_apply, Fin.sum_univ_three]; norm_num
  obtain ⟨hσY0, hσY1, hσY2⟩ : Tuple.sort Y 0 = 2 ∧ Tuple.sort Y 1 = 0 ∧ Tuple.sort Y 2 = 1 :=
    perm_fin3_of_monotone (by decide) (by decide) (by decide)
      (fun x hx ↦ by rcases fin3_cases x with rfl | rfl | rfl <;>
        [linarith [hY.1, hY.2.2]; linarith [hY.2.1, hY.2.2]; exact absurd rfl hx])
      (fun x hx ↦ by rcases fin3_cases x with rfl | rfl | rfl <;>
        [linarith [hY.1, hY.2.1]; exact absurd rfl hx; linarith [hY.2.1, hY.2.2]])
      (Tuple.monotone_sort Y)
  have hJ : IsDurableThreshold (Tuple.sort Y) Y ω_s θPos_s θNeg_s S 1 := by
    rw [isDurableThreshold_iff]; refine ⟨?_, fun _ ↦ ?_⟩
    · rw [durableThresholdAt_apply, hS]
      simp only [Finset.sum_filter, Fin.sum_univ_three, hσY0, hσY1, hσY2, hY.1, hY.2.1, hY.2.2]
      dsimp [ω_s, θPos_s, θNeg_s]; norm_num
    · rw [show (⟨(1 : Fin 3).1 - 1, _⟩ : Fin 3) = 0 from rfl, durableThresholdAt_apply, hS]
      simp only [Finset.sum_filter, Fin.sum_univ_three, hσY0, hσY1, hσY2, hY.1, hY.2.1, hY.2.2]
      dsimp [ω_s, θPos_s, θNeg_s]; norm_num
  have hK0_eq : durableOptimalStockpile (Tuple.sort Y) Y ω_s θPos_s θNeg_s S 1 = 24 := by
    rw [durableOptimalStockpile_eq_max, durableUnconstrainedStockpile_apply, hS]
    simp only [Finset.sum_filter, Fin.sum_univ_three, hσY0, hσY1, hσY2, hY.1, hY.2.1, hY.2.2]
    dsimp [ω_s, θPos_s, θNeg_s]; norm_num
  have hK0_min : IsMinOn (durableStockpileObj X_agg ω_s θPos_s θNeg_s c_s a c₀) (Set.Ici 0) 24 :=
    hK0_eq ▸ (durableOptimalStockpile_tupleSort_isMinOn X_agg ω_s θPos_s θNeg_s c_s a c₀
      (fun j ↦ by fin_cases j <;> dsimp [ω_s] <;> norm_num)
      (fun j ↦ by fin_cases j <;> dsimp [θPos_s] <;> norm_num)
      (fun j ↦ by fin_cases j <;> dsimp [θNeg_s] <;> norm_num) hJ).2
  have hK_vals : K 0 = 34 ∧ K 1 = 44 ∧ K 2 = 54 := by
    dsimp [K, a]; repeat rw [durableDailySupply_apply]
    norm_num
  let marg0 : Fin 3 → ℝ := fun i ↦ ω 0 i * θPos 0 i * allianceDemand 0 i
  let σ0 := Tuple.sortDesc marg0
  obtain ⟨hσ0_0, hσ0_1, hσ0_2⟩ : σ0 0 = 0 ∧ σ0 1 = 1 ∧ σ0 2 = 2 :=
    perm_fin3_of_monotone (f := fun i : Fin 3 ↦ -marg0 i) (by decide) (by decide) (by decide)
      (fun x hx ↦ by rcases fin3_cases x with rfl | rfl | rfl <;> [exact absurd rfl hx;
        (dsimp [marg0, ω, θPos, allianceDemand]; norm_num);
        (dsimp [marg0, ω, θPos, allianceDemand]; norm_num)])
      (fun x hx ↦ by rcases fin3_cases x with rfl | rfl | rfl <;>
        [(dsimp [marg0, ω, θPos, allianceDemand]; norm_num);
         (dsimp [marg0, ω, θPos, allianceDemand]; norm_num); exact absurd rfl hx])
      (fun x y hxy ↦ neg_le_neg (Tuple.antitone_sortDesc marg0 hxy))
  have hfrug_p0 : PassesFrugalityTest σ0 (allianceDemand 0) (ω 0) (θPos 0) (K 0) 1 := by
    rw [passesFrugalityTest_iff, hK_vals.1]; refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · simp only [Finset.sum_filter, Fin.sum_univ_three]; rw [hσ0_0, hσ0_1]
      dsimp [allianceDemand]; norm_num
    · rcases fin3_cases i with rfl | rfl | rfl <;> [skip; skip; exact absurd hi (by decide)]
      all_goals rw [shortageHarmonicWeight_apply]
      all_goals simp only [Finset.sum_filter, Fin.sum_univ_three]; rw [hσ0_0, hσ0_1]
      all_goals dsimp [allianceDemand, ω, θPos]; norm_num
    · rcases fin3_cases i with rfl | rfl | rfl <;>
        [exact absurd hi (by decide); exact absurd hi (by decide); skip]
      rw [shortageHarmonicWeight_apply]; simp only [Finset.sum_filter, Fin.sum_univ_three]
      rw [hσ0_0, hσ0_1, hσ0_2]; dsimp [allianceDemand, ω, θPos]; norm_num
  have hX_pos : ∀ j i, 0 < allianceDemand j i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> dsimp [allianceDemand] <;> norm_num
  have hω_reg : ∀ j i, 0 < ω j i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> dsimp [ω] <;> norm_num
  have hθPos_reg : ∀ j i, 0 < θPos j i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> dsimp [θPos] <;> norm_num
  have hθNeg_reg : ∀ j i, 0 < θNeg j i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> dsimp [θNeg] <;> norm_num
  have halloc0_eq : allocStar 0 = shortageHolisticAlloc σ0 (allianceDemand 0)
      (ω 0) (θPos 0) (K 0) 1 := by
    dsimp [allocStar]; rw [optimalMultiPeriodAlloc_apply]
    exact optimalRegionalAlloc_of_le (fun i ↦ (hX_pos 0 i).le) (hω_reg 0) (hθPos_reg 0)
      (by linarith [hK_vals.1]) (by change K 0 ≤ X_agg 0; linarith [hK_vals.1, hXagg.1]) hfrug_p0
  have halloc0_vals : allocStar 0 0 = 28 ∧ allocStar 0 1 = 6 ∧ allocStar 0 2 = 0 := by
    rw [halloc0_eq]; refine ⟨?_, ?_, ?_⟩
    · have h := shortageHolisticAlloc_apply_perm_of_le σ0 (allianceDemand 0)
        (ω 0) (θPos 0) (K 0) (by decide : (0 : Fin 3) ≤ 1)
      rw [hσ0_0, frugalityVirtualAlloc_apply, shortageHarmonicWeight_apply, hK_vals.1] at h
      simp only [Finset.sum_filter, Fin.sum_univ_three] at h; rw [hK_vals.1, h, hσ0_0, hσ0_1]
      dsimp [allianceDemand, ω, θPos]; norm_num
    · have h := shortageHolisticAlloc_apply_perm_of_le σ0 (allianceDemand 0)
        (ω 0) (θPos 0) (K 0) (by decide : (1 : Fin 3) ≤ 1)
      rw [hσ0_1, frugalityVirtualAlloc_apply, shortageHarmonicWeight_apply, hK_vals.1] at h
      simp only [Finset.sum_filter, Fin.sum_univ_three] at h; rw [hK_vals.1, h, hσ0_0, hσ0_1]
      dsimp [allianceDemand, ω, θPos]; norm_num
    · have h := shortageHolisticAlloc_apply_perm σ0 (allianceDemand 0) (ω 0) (θPos 0) (K 0) 1 2
      rw [hσ0_2] at h; simpa [show ¬ ((2 : Fin 3) ≤ 1) by decide] using h
  have hsur_p2 : X_agg 2 < K 2 := by linarith [hXagg.2.2, hK_vals.2.2]
  have halloc2_eq : allocStar 2 = surplusOptimalAlloc (allianceDemand 2)
      (ω 2) (θNeg 2) (K 2) := by
    dsimp [allocStar]; rw [optimalMultiPeriodAlloc_apply]
    exact optimalRegionalAlloc_of_gt hsur_p2
  have halloc2_vals : allocStar 2 0 = 22 ∧ allocStar 2 1 = 14 ∧ allocStar 2 2 = 18 := by
    rw [halloc2_eq]; refine ⟨?_, ?_, ?_⟩ <;>
    · rw [surplusOptimalAlloc_eq_add_surplus, surplusHarmonicWeight_apply, hK_vals.2.2,
        show (∑ r : Fin 3, allianceDemand 2 r) = 14 from hXagg.2.2, Fin.sum_univ_three]
      dsimp [allianceDemand, ω, θNeg]; norm_num
  have hK_nn : ∀ j, 0 ≤ K j := fun j ↦ by
    rcases fin3_cases j with rfl | rfl | rfl <;> linarith [hK_vals.1, hK_vals.2.1, hK_vals.2.2]
  have hmp := optimalMultiPeriodAlloc_mem_and_unique_isMinOn
    (fun j i ↦ (hX_pos j i).le) hω_reg hθPos_reg hθNeg_reg hK_nn
  refine ⟨⟨hX_pos, by dsimp [allianceDemand]; norm_num, by dsimp [allianceDemand]; norm_num,
      by dsimp [allianceDemand]; norm_num, by dsimp [allianceDemand]; norm_num,
      by dsimp [allianceDemand]; norm_num, by dsimp [allianceDemand]; norm_num,
      fun j ↦ by fin_cases j <;> dsimp [ω_s, θPos_s, θNeg_s, c_s] <;> norm_num,
      fun j i ↦ ⟨hω_reg j i, hθPos_reg j i, hθNeg_reg j i⟩,
      by dsimp [a]; norm_num, by dsimp [c₀]; norm_num⟩,
    ⟨hJ, hK0_eq, hK0_min⟩,
    ⟨by linarith [hK_vals.1], by linarith [hK_vals.1, hXagg.1], hfrug_p0, halloc0_vals⟩,
    ⟨hsur_p2, fun i ↦ halloc2_eq ▸ lt_surplusOptimalAlloc (hω_reg 2) (hθNeg_reg 2) hsur_p2 i,
      halloc2_vals⟩, ⟨hmp.1, hmp.2.1⟩⟩

/-- End-to-end three-pillar synthesis from regional seven-compartment `SEIRD` initial states
through centralized durable ventilator and single-use PPE stockpiling to multi-period regional
allocation across $n$ regions and $m$ periods. -/
theorem seird_threePillar_pipeline_optimal {m n : ℕ} [NeZero m] [NeZero n]
    {Δt θE θI₂ θI₃ a_v c₀_v a_p c₀_p : ℝ}
    {N α β₁ β₂ β₃ γ δ₁ δ₂ δ₃ p₁ p₂ μ : Fin n → ℝ}
    {x₀ : Fin n → EuclideanSpace ℝ (Fin 7)}
    {ω_v θPos_v θNeg_v c_v ω_p θPos_p θNeg_p c_p : Fin m → ℝ}
    {ω_alloc θPos_alloc θNeg_alloc : Fin m → Fin n → ℝ}
    (hΔt : 0 ≤ Δt) (hN : ∀ i, 0 ≤ N i) (hα : ∀ i, 0 ≤ α i)
    (hθE : 0 ≤ θE) (hθI₂ : 0 ≤ θI₂) (hθI₃ : 0 ≤ θI₃)
    (hβ₁ : ∀ i, 0 ≤ β₁ i) (hβ₂ : ∀ i, 0 ≤ β₂ i) (hβ₃ : ∀ i, 0 ≤ β₃ i)
    (hγ : ∀ i, 0 ≤ γ i) (hδ₁ : ∀ i, 0 ≤ δ₁ i) (hδ₂ : ∀ i, 0 ≤ δ₂ i)
    (hδ₃ : ∀ i, 0 ≤ δ₃ i) (hp₁ : ∀ i, 0 ≤ p₁ i) (hp₂ : ∀ i, 0 ≤ p₂ i)
    (hμ : ∀ i, 0 ≤ μ i) (hx₀ : ∀ i, x₀ i ∈ ODE.massSimplex (Fin 7) (N i))
    (hω_v : ∀ j, 0 < ω_v j) (hθPos_v : ∀ j, 0 < θPos_v j) (hθNeg_v : ∀ j, 0 < θNeg_v j)
    (hc_v : ∀ j, 0 ≤ c_v j) (hc₀_v : 0 ≤ c₀_v) (ha_v : 0 ≤ a_v)
    (hω_p : ∀ j, 0 ≤ ω_p j) (hθNeg_p : ∀ j, 0 ≤ θNeg_p j)
    (hc_p : ∀ j, 0 ≤ c_p j) (hc₀_p : 0 ≤ c₀_p) (ha_p : 0 ≤ a_p)
    (hω_a : ∀ j i, 0 < ω_alloc j i) (hθPos_a : ∀ j i, 0 < θPos_alloc j i)
    (hθNeg_a : ∀ j i, 0 < θNeg_alloc j i) :
    ∃ sol : Fin n → ℝ → EuclideanSpace ℝ (Fin 7),
      (∀ i : Fin n, ContinuousOn (sol i) (Set.Icc 0 ((m : ℝ) * Δt)) ∧ sol i 0 = x₀ i ∧
        (∀ t ∈ Set.Icc 0 ((m : ℝ) * Δt), sol i t ∈ ODE.massSimplex (Fin 7) (N i)) ∧
        (∀ t ∈ Set.Ioo 0 ((m : ℝ) * Δt), HasDerivAt (sol i)
          (seirdVectorField (β₁ i) (β₂ i) (β₃ i) (γ i) (δ₁ i) (δ₂ i) (δ₃ i)
            (p₁ i) (p₂ i) (μ i) (sol i t)) t)) ∧
      (let traj := fun r : Fin n ↦ discretizeSeirdTraj Δt (sol r)
       let X_ven := fun j i ↦ regionalVentilatorDemand α traj i j
       let X_ppe := fun j i ↦ regionalPpeDemand θE θI₂ θI₃ traj i j
       (∃! K₀ : ℝ, 0 ≤ K₀ ∧ IsMinOn
          (durableStockpileObj (aggregateVentilatorDemand α traj)
            ω_v θPos_v θNeg_v c_v a_v c₀_v) (Set.Ici 0) K₀) ∧
       (∀ K₀ : ℝ, 0 ≤ K₀ →
          IsMinOn (durableStockpileObj (aggregateVentilatorDemand α traj)
            ω_v θPos_v θNeg_v c_v a_v c₀_v) (Set.Ici 0) K₀ →
          let K_ven := durableDailySupply K₀ a_v
          optimalMultiPeriodAlloc X_ven ω_alloc θPos_alloc θNeg_alloc K_ven ∈
              multiPeriodAllocFeasibleSet K_ven ∧
            IsMinOn (multiPeriodAllocObj X_ven ω_alloc θPos_alloc θNeg_alloc)
              (multiPeriodAllocFeasibleSet K_ven)
              (optimalMultiPeriodAlloc X_ven ω_alloc θPos_alloc θNeg_alloc K_ven)) ∧
       ∃ p_ppe ∈ simplifiedSingleUseFeasibleSet a_p (aggregatePpeDemand θE θI₂ θI₃ traj),
          IsMinOn (singleUseStockpileObj (aggregatePpeDemand θE θI₂ θI₃ traj)
            ω_p θPos_p θNeg_p c_p a_p c₀_p)
            (singleUseFeasibleSet a_p (aggregatePpeDemand θE θI₂ θI₃ traj)) p_ppe ∧
          optimalMultiPeriodAlloc X_ppe ω_alloc θPos_alloc θNeg_alloc p_ppe.2 ∈
            multiPeriodAllocFeasibleSet p_ppe.2 ∧
          IsMinOn (multiPeriodAllocObj X_ppe ω_alloc θPos_alloc θNeg_alloc)
            (multiPeriodAllocFeasibleSet p_ppe.2)
            (optimalMultiPeriodAlloc X_ppe ω_alloc θPos_alloc θNeg_alloc p_ppe.2)) := by
  have hT : 0 ≤ (m : ℝ) * Δt := by positivity
  have hex : ∀ i : Fin n, ∃ s : ℝ → EuclideanSpace ℝ (Fin 7),
      ContinuousOn s (Set.Icc 0 ((m : ℝ) * Δt)) ∧ s 0 = x₀ i ∧
      (∀ t ∈ Set.Icc 0 ((m : ℝ) * Δt), s t ∈ ODE.massSimplex (Fin 7) (N i)) ∧
      (∀ t ∈ Set.Ioo 0 ((m : ℝ) * Δt), HasDerivAt s
        (seirdVectorField (β₁ i) (β₂ i) (β₃ i) (γ i) (δ₁ i) (δ₂ i) (δ₃ i)
          (p₁ i) (p₂ i) (μ i) (s t)) t) := fun i ↦ by
    obtain ⟨s, hc, hs0, hsim, -, hd, -⟩ := existsUnique_seird_sol_on_Icc hT (hN i)
      (hβ₁ i) (hβ₂ i) (hβ₃ i) (hγ i) (hδ₁ i) (hδ₂ i) (hδ₃ i) (hp₁ i) (hp₂ i) (hμ i) (hx₀ i)
    exact ⟨s, hc, hs0, hsim, hd⟩
  choose sol hsol using hex
  refine ⟨sol, hsol, ?_⟩
  dsimp only
  let traj := fun r : Fin n ↦ discretizeSeirdTraj (m := m) Δt (sol r)
  have hXven_nn : ∀ j i, 0 ≤ regionalVentilatorDemand α traj i j := fun j i ↦
    regionalVentilatorDemand_nonneg hΔt (hα i) (hsol i).2.2.1 j
  have hnn_orth : ∀ i, ∀ t ∈ Set.Icc 0 ((m : ℝ) * Δt), sol i t ∈ ODE.nonnegOrthant (Fin 7) :=
    fun i t ht ↦ ODE.massSimplex_subset_nonnegOrthant (Fin 7) (N i) ((hsol i).2.2.1 t ht)
  have hXppe_nn : ∀ j i, 0 ≤ regionalPpeDemand θE θI₂ θI₃ traj i j := fun j i ↦
    regionalPpeDemand_nonneg hΔt hθE hθI₂ hθI₃ (hβ₁ i) (hβ₂ i) (hβ₃ i)
      (hsol i).1 (hnn_orth i) (hsol i).2.2.2 j
  have hagg_ppe_nn : ∀ j, 0 ≤ aggregatePpeDemand θE θI₂ θI₃ traj j := fun j ↦
    aggregatePpeDemand_nonneg hΔt hθE hθI₂ hθI₃ hβ₁ hβ₂ hβ₃
      (fun i ↦ (hsol i).1) hnn_orth (fun i ↦ (hsol i).2.2.2) j
  have hdur := durableStockpile_and_multiPeriodAlloc_unique_optimal
    hXven_nn hω_v hθPos_v hθNeg_v hc_v hc₀_v ha_v hω_a hθPos_a hθNeg_a
  have hagg_ven_eq : (fun j ↦ ∑ i : Fin n, regionalVentilatorDemand α traj i j) =
      aggregateVentilatorDemand α traj := by
    ext j; exact (aggregateVentilatorDemand_apply α traj j).symm
  rw [hagg_ven_eq] at hdur
  obtain ⟨p_ppe, hp_simpl, hp_min_simpl⟩ :=
    exists_isMinOn_simplifiedSingleUseObj (θPos := θPos_p) ha_p hagg_ppe_nn hω_p hc_p hc₀_p
  have hp_min_orig :=
    isMinOn_singleUseStockpileObj_of_simplified hagg_ppe_nn hω_p hθNeg_p hp_simpl hp_min_simpl
  have hkp_nn : ∀ j, 0 ≤ p_ppe.2 j :=
    fun j ↦ ((mem_simplifiedSingleUseFeasibleSet_iff.mp hp_simpl).2.1 j).1
  have hppe_alloc :=
    optimalMultiPeriodAlloc_mem_and_unique_isMinOn hXppe_nn hω_a hθPos_a hθNeg_a hkp_nn
  exact ⟨hdur.1, fun K₀ hnn hmin ↦ ⟨(hdur.2 K₀ hnn hmin).1, (hdur.2 K₀ hnn hmin).2.1⟩,
    p_ppe, hp_simpl, hp_min_orig, hppe_alloc.1, hppe_alloc.2.1⟩

end Papers.arxiv_2012_03200
