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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Centralized Regional Resource Allocation (`arXiv:2012.03200v1`)

This module formalizes Pillar III and the centralized regional allocation proofs of Chen,
Chong, Feng, and Zhang, *Pandemic Risk Management: Resources Contingency Planning and
Allocation* (`arXiv:2012.03200v1`), under standard Lean axioms on `ODE.massSimplex` and
`BoxProjection.boxSimplexSet`: multi-period decoupling, impossibility of coexisting regional
surpluses and shortages, system-wide surplus optimality and uniqueness, and system-wide
shortage KKT analysis, frugality test, and holistic allocation.

## Main declarations

* `Papers.arxiv_2012_03200.isMinOn_multiPeriodAllocObj_iff`
* `Papers.arxiv_2012_03200.mixedHarmonicWeight`, `Papers.arxiv_2012_03200.mixedHarmonicAlloc`,
  `Papers.arxiv_2012_03200.not_coexisting_mixedHarmonicAlloc`,
  `Papers.arxiv_2012_03200.not_coexisting_surplus_and_shortage_of_isMinOn`
* `Papers.arxiv_2012_03200.isMinOn_regionalAllocObj_surplusOptimalAlloc`,
  `Papers.arxiv_2012_03200.eq_surplusOptimalAlloc_of_regionalAllocObj_le`
* `Papers.arxiv_2012_03200.IsShortageKKT`,
  `Papers.arxiv_2012_03200.isMinOn_regionalAllocObj_shortageHolisticAlloc`,
  `Papers.arxiv_2012_03200.eq_shortageHolisticAlloc_of_regionalAllocObj_le`
* `Papers.arxiv_2012_03200.frugalityThreshold`,
  `Papers.arxiv_2012_03200.existsUnique_passesFrugalityTest_sortDesc_marginalCost`,
  `Papers.arxiv_2012_03200.existsUnique_passesFrugalityTest_sortDesc_of_comonotone`,
  `Papers.arxiv_2012_03200.existsUnique_passesFrugalityTest_sortDesc_of_const_weight`

## Source correspondence

* Main text Pillar III (`jri-manuscript.tex:650-736`): multi-period ventilator and PPE
  allocation models (`L655-656`, `L672-673`), system-wide surplus formulas
  and  (`L691-693`, `L707`), frugality test  (`L722-730`),
  and holistic shortage allocation (`L731-736`).
* Appendix A.2 (, `jri-manuscript.tex:2294-2578`): theorem (`L2300-2317`)
  and KKT proof (`L2319-2512`).

## Formalization Notes

Under heterogeneous regional shortage cost weights $\omega^{(i)} \theta^{+(i)}$, existence and
uniqueness of the frugality-test cutoff $I$ require ordering regions in descending order of
weighted marginal shortage cost $\omega^{(i)} \theta^{+(i)} X^{(i)}$ rather than raw demand
$X^{(i)}$; raw-demand ordering holds whenever $\omega^{(i)} \theta^{+(i)}$ is constant or
comonotone with $X^{(i)}$. See `README.md#formalization-notes` and
`Papers/arxiv_2012_03200/Errata.lean`.
-/

public section

namespace Papers.arxiv_2012_03200

open scoped BigOperators

/-! ### Multi-period decoupling -/

/-- Multi-period optimality on `multiPeriodAllocFeasibleSet K` decouples across periods `j`. -/
theorem isMinOn_multiPeriodAllocObj_iff {m n : ℕ} (X ω θPos θNeg : Fin m → Fin n → ℝ)
    (K : Fin m → ℝ) {alloc : Fin m → EuclideanSpace ℝ (Fin n)}
    (hfeas : alloc ∈ multiPeriodAllocFeasibleSet K) :
    IsMinOn (multiPeriodAllocObj X ω θPos θNeg) (multiPeriodAllocFeasibleSet K) alloc ↔
      ∀ j : Fin m, IsMinOn (regionalAllocObj (X j) (ω j) (θPos j) (θNeg j))
        (ODE.massSimplex (Fin n) (K j)) (alloc j) := by
  simp only [isMinOn_iff, multiPeriodAllocObj_apply,
    mem_multiPeriodAllocFeasibleSet_iff] at hfeas ⊢
  refine ⟨fun hmin j y hy ↦ ?_, fun hj y hy ↦ Finset.sum_le_sum fun j _ ↦ hj j (y j) (hy j)⟩
  let alloc' := Function.update alloc j y
  have hineq := hmin alloc' fun t ↦ by
    by_cases htj : t = j <;> [subst htj; skip] <;> simp [alloc', *, hfeas t]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _
    (fun t ↦ regionalAllocObj (X t) (ω t) (θPos t) (θNeg t) (alloc' t)) (Finset.mem_univ j)]
    at hineq
  have hrest : ∑ t ∈ Finset.univ.erase j, regionalAllocObj (X t) (ω t) (θPos t) (θNeg t)
      (alloc' t) = ∑ t ∈ Finset.univ.erase j,
        regionalAllocObj (X t) (ω t) (θPos t) (θNeg t) (alloc t) :=
    Finset.sum_congr rfl fun t ht ↦ by simp [alloc', Finset.ne_of_mem_erase ht]
  simp only [hrest, alloc', Function.update_self] at hineq; linarith

/-! ### Impossibility of coexisting regional surpluses and shortages -/

/-- Mixed harmonic weight on `S_surplus` (oversupply weight) and its complement (shortage). -/
noncomputable def mixedHarmonicWeight {n : ℕ} (S_surplus : Finset (Fin n))
    (ω θPos θNeg : Fin n → ℝ) (i : Fin n) : ℝ :=
  (if i ∈ S_surplus then 1 / (ω i * θNeg i) else 1 / (ω i * θPos i)) /
    ((∑ r ∈ S_surplus, 1 / (ω r * θNeg r)) + ∑ r ∈ Finset.univ \ S_surplus, 1 / (ω r * θPos r))
@[simp] theorem mixedHarmonicWeight_apply {n : ℕ} (S_surplus : Finset (Fin n))
    (ω θPos θNeg : Fin n → ℝ) (i : Fin n) :
    mixedHarmonicWeight S_surplus ω θPos θNeg i =
      (if i ∈ S_surplus then 1 / (ω i * θNeg i) else 1 / (ω i * θPos i)) /
        ((∑ r ∈ S_surplus, 1 / (ω r * θNeg r)) +
          ∑ r ∈ Finset.univ \ S_surplus, 1 / (ω r * θPos r)) := by rfl

/-- Stationary allocation of the equality-constrained mixed quadratic subproblem. -/
noncomputable def mixedHarmonicAlloc {n : ℕ} (S_surplus : Finset (Fin n))
    (X ω θPos θNeg : Fin n → ℝ) (K : ℝ) (i : Fin n) : ℝ :=
  (1 - mixedHarmonicWeight S_surplus ω θPos θNeg i) * X i +
    mixedHarmonicWeight S_surplus ω θPos θNeg i * altruisticSupply X K i
@[simp] theorem mixedHarmonicAlloc_apply {n : ℕ} (S_surplus : Finset (Fin n))
    (X ω θPos θNeg : Fin n → ℝ) (K : ℝ) (i : Fin n) :
    mixedHarmonicAlloc S_surplus X ω θPos θNeg K i =
      (1 - mixedHarmonicWeight S_surplus ω θPos θNeg i) * X i +
        mixedHarmonicWeight S_surplus ω θPos θNeg i * altruisticSupply X K i := by rfl

/-- Demand-adjustment form of `mixedHarmonicAlloc`. -/
theorem mixedHarmonicAlloc_eq_add_imbalance {n : ℕ} (S_surplus : Finset (Fin n))
    (X ω θPos θNeg : Fin n → ℝ) (K : ℝ) (i : Fin n) :
    mixedHarmonicAlloc S_surplus X ω θPos θNeg K i =
      X i + mixedHarmonicWeight S_surplus ω θPos θNeg i * (K - ∑ r : Fin n, X r) := by
  rw [mixedHarmonicAlloc_apply, altruisticSupply_apply,
    ← Finset.add_sum_erase _ X (Finset.mem_univ i)]; ring

/-- In `mixedHarmonicAlloc`, a proper nonempty subset `S_surplus` cannot have strict surpluses
while all remaining regions have shortages (`alloc i ≤ X i`). -/
theorem not_coexisting_mixedHarmonicAlloc {n : ℕ} {S_surplus : Finset (Fin n)}
    (hsur : S_surplus.Nonempty) (hne : S_surplus ≠ Finset.univ) (X ω θPos θNeg : Fin n → ℝ)
    (K : ℝ) (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) (hθNeg : ∀ i, 0 < θNeg i) :
    ¬ ((∀ i ∈ S_surplus, X i < mixedHarmonicAlloc S_surplus X ω θPos θNeg K i) ∧
        (∀ i ∉ S_surplus, mixedHarmonicAlloc S_surplus X ω θPos θNeg K i ≤ X i)) := by
  rintro ⟨hgt, hle⟩; obtain ⟨i₁, hi₁⟩ := hsur
  obtain ⟨i₂, hi₂⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
    hne (Finset.eq_univ_of_forall fun x ↦ hsub (Finset.mem_univ x))
  have hi₂' := (Finset.mem_sdiff.mp hi₂).2
  have hden := add_pos
    (Finset.sum_pos (fun r _ ↦ one_div_pos.mpr (mul_pos (hω r) (hθNeg r))) ⟨i₁, hi₁⟩)
    (Finset.sum_pos (fun r _ ↦ one_div_pos.mpr (mul_pos (hω r) (hθPos r))) ⟨i₂, hi₂⟩)
  have hw₁ : 0 < mixedHarmonicWeight S_surplus ω θPos θNeg i₁ := by
    rw [mixedHarmonicWeight_apply]; simp only [hi₁, ↓reduceIte]
    exact div_pos (one_div_pos.mpr (mul_pos (hω i₁) (hθNeg i₁))) hden
  have hw₂ : 0 < mixedHarmonicWeight S_surplus ω θPos θNeg i₂ := by
    rw [mixedHarmonicWeight_apply]; simp only [hi₂', ↓reduceIte]
    exact div_pos (one_div_pos.mpr (mul_pos (hω i₂) (hθPos i₂))) hden
  have h₁ := hgt i₁ hi₁; have h₂ := hle i₂ hi₂'
  rw [mixedHarmonicAlloc_eq_add_imbalance] at h₁ h₂
  have : 0 < K - ∑ r : Fin n, X r := by nlinarith
  nlinarith

/-- At any global minimizer on `ODE.massSimplex (Fin n) K`, no two regions can simultaneously
satisfy `X i₁ < alloc i₁` and `alloc i₂ ≤ X i₂`. -/
theorem not_coexisting_surplus_and_shortage_of_isMinOn {n : ℕ} {X ω θPos θNeg : Fin n → ℝ}
    {K : ℝ} {alloc : EuclideanSpace ℝ (Fin n)} (hfeas : alloc ∈ ODE.massSimplex (Fin n) K)
    (hmin : IsMinOn (regionalAllocObj X ω θPos θNeg) (ODE.massSimplex (Fin n) K) alloc)
    (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i)
    (hθNeg : ∀ i, 0 < θNeg i) : ¬ ∃ i₁ i₂ : Fin n, X i₁ < alloc i₁ ∧ alloc i₂ ≤ X i₂ := by
  rintro ⟨i₁, i₂, hi₁, hi₂⟩; rw [ODE.mem_massSimplex_iff] at hfeas
  have hne : i₁ ≠ i₂ := fun heq ↦ by subst heq; linarith
  let a₁ := ω i₁ * θNeg i₁; let a₂ := ω i₂ * θNeg i₂; let δ := alloc i₁ - X i₁
  have ha₁ := mul_pos (hω i₁) (hθNeg i₁); have ha₂ := mul_pos (hω i₂) (hθNeg i₂)
  have hδ : 0 < δ := sub_pos.mpr hi₁; let ε : ℝ := a₁ * δ / (a₁ + a₂)
  have hε_pos : 0 < ε := div_pos (mul_pos ha₁ hδ) (add_pos ha₁ ha₂)
  have hε_rel : ε * (a₁ + a₂) = a₁ * δ := div_mul_cancel₀ _ (add_pos ha₁ ha₂).ne'
  have hε_lt : ε < δ := by nlinarith
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun r ↦
    alloc r - (if r = i₁ then ε else 0) + (if r = i₂ then ε else 0)
  have hy_mem : y ∈ ODE.massSimplex (Fin n) K := ODE.mem_massSimplex_iff.mpr ⟨fun r ↦ by
    by_cases hr₁ : r = i₁; · subst hr₁; simp [y, hne, show 0 ≤ alloc r - ε by linarith [hX r]]
    by_cases hr₂ : r = i₂
    · subst hr₂; simp [y, hr₁, show 0 ≤ alloc r + ε by linarith [hfeas.1 r]]
    · simp [y, hr₁, hr₂, hfeas.1 r], by
    simp only [y, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hfeas.2]; ring⟩
  have hy_min := isMinOn_iff.mp hmin y hy_mem
  have hd : regionalAllocObj X ω θPos θNeg y - regionalAllocObj X ω θPos θNeg alloc =
      (ω i₁ * imbalanceCost (θPos i₁) (θNeg i₁) (X i₁) (alloc i₁ - ε) -
        ω i₁ * imbalanceCost (θPos i₁) (θNeg i₁) (X i₁) (alloc i₁)) +
      (ω i₂ * imbalanceCost (θPos i₂) (θNeg i₂) (X i₂) (alloc i₂ + ε) -
        ω i₂ * imbalanceCost (θPos i₂) (θNeg i₂) (X i₂) (alloc i₂)) := by
    rw [regionalAllocObj_apply, regionalAllocObj_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin n))), Finset.sum_pair hne]
    · simp [y, hne, Ne.symm hne]
    · intro r _ hr; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [y, hr]
  have hc₁ : ω i₁ * imbalanceCost (θPos i₁) (θNeg i₁) (X i₁) (alloc i₁ - ε) -
      ω i₁ * imbalanceCost (θPos i₁) (θNeg i₁) (X i₁) (alloc i₁) =
        a₁ / 2 * ((δ - ε) ^ 2 - δ ^ 2) := by
    rw [imbalanceCost_apply, imbalanceCost_apply,
      max_eq_right (by linarith : X i₁ - (alloc i₁ - ε) ≤ 0),
      max_eq_left (by linarith : 0 ≤ alloc i₁ - ε - X i₁),
      max_eq_right (by linarith : X i₁ - alloc i₁ ≤ 0),
      max_eq_left (by linarith : 0 ≤ alloc i₁ - X i₁)]; dsimp [a₁, δ]; ring
  have hc₂ : ω i₂ * imbalanceCost (θPos i₂) (θNeg i₂) (X i₂) (alloc i₂ + ε) -
      ω i₂ * imbalanceCost (θPos i₂) (θNeg i₂) (X i₂) (alloc i₂) ≤ a₂ / 2 * ε ^ 2 := by
    rw [imbalanceCost_apply, imbalanceCost_apply,
      max_eq_right (by linarith : alloc i₂ - X i₂ ≤ 0)]
    have hu := pow_le_pow_left₀ (le_max_right (X i₂ - (alloc i₂ + ε)) 0)
      (max_le_max_right 0 (by linarith : X i₂ - (alloc i₂ + ε) ≤ X i₂ - alloc i₂)) 2
    have hv := pow_le_pow_left₀ (le_max_right (alloc i₂ + ε - X i₂) 0)
      (max_le (by linarith : alloc i₂ + ε - X i₂ ≤ ε) hε_pos.le) 2
    have hm := mul_le_mul_of_nonneg_left (show θPos i₂ / 2 * max (X i₂ - (alloc i₂ + ε)) 0 ^ 2 +
      θNeg i₂ / 2 * max (alloc i₂ + ε - X i₂) 0 ^ 2 ≤
      θPos i₂ / 2 * max (X i₂ - alloc i₂) 0 ^ 2 + θNeg i₂ / 2 * ε ^ 2 by
        nlinarith [hθPos i₂, hθNeg i₂]) (hω i₂).le
    dsimp [a₂]; linarith
  have hneg : a₁ / 2 * ((δ - ε) ^ 2 - δ ^ 2) + a₂ / 2 * ε ^ 2 = -(a₁ * δ * ε) / 2 := by
    linear_combination (ε / 2) * hε_rel
  linarith [mul_pos (mul_pos ha₁ hδ) hε_pos]

/-- Under surplus `∑ r, X r < K`, every simplex minimizer satisfies `X i < alloc i`. -/
theorem lt_alloc_of_sum_lt_of_isMinOn {n : ℕ} {X ω θPos θNeg : Fin n → ℝ} {K : ℝ}
    {alloc : EuclideanSpace ℝ (Fin n)} (hfeas : alloc ∈ ODE.massSimplex (Fin n) K)
    (hmin : IsMinOn (regionalAllocObj X ω θPos θNeg) (ODE.massSimplex (Fin n) K) alloc)
    (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i)
    (hθNeg : ∀ i, 0 < θNeg i) (hsur : ∑ r : Fin n, X r < K) (i : Fin n) : X i < alloc i := by
  by_contra hle; push Not at hle
  have hall : ∀ r : Fin n, alloc r ≤ X r := fun r ↦ by
    by_contra hgt; push Not at hgt
    exact not_coexisting_surplus_and_shortage_of_isMinOn hfeas hmin hX hω hθPos hθNeg
      ⟨r, i, hgt, hle⟩
  linarith [(ODE.mem_massSimplex_iff.mp hfeas).2 ▸ Finset.sum_le_sum fun r _ ↦ hall r]

/-- Under shortage `K ≤ ∑ r, X r`, every simplex minimizer lies in `boxSimplexSet 0 X K`. -/
theorem mem_boxSimplexSet_of_le_sum_of_isMinOn {n : ℕ} {X ω θPos θNeg : Fin n → ℝ} {K : ℝ}
    {alloc : EuclideanSpace ℝ (Fin n)} (hfeas : alloc ∈ ODE.massSimplex (Fin n) K)
    (hmin : IsMinOn (regionalAllocObj X ω θPos θNeg) (ODE.massSimplex (Fin n) K) alloc)
    (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i)
    (hθNeg : ∀ i, 0 < θNeg i) (hshort : K ≤ ∑ r : Fin n, X r) :
    alloc ∈ BoxProjection.boxSimplexSet 0 X K := by
  rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff]
  have hms := ODE.mem_massSimplex_iff.mp hfeas; refine ⟨fun i ↦ ⟨hms.1 i, ?_⟩, hms.2⟩
  by_contra hgt; push Not at hgt
  have hall : ∀ r : Fin n, X r < alloc r := fun r ↦ by
    by_contra hle; push Not at hle
    exact not_coexisting_surplus_and_shortage_of_isMinOn hfeas hmin hX hω hθPos hθNeg
      ⟨i, r, hgt, hle⟩
  linarith [hms.2 ▸ Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun r _ ↦ hall r]

/-! ### System-wide surplus (`∑ r, X r < K`) -/

/-- Harmonic oversupply weights sum to `1` over a nonempty set of regions (`[NeZero n]`). -/
theorem sum_surplusHarmonicWeight_eq_one {n : ℕ} [NeZero n] {ω θNeg : Fin n → ℝ}
    (hω : ∀ i, 0 < ω i) (hθNeg : ∀ i, 0 < θNeg i) :
    ∑ i : Fin n, surplusHarmonicWeight ω θNeg i = 1 := by
  simp only [surplusHarmonicWeight_apply, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun r _ ↦ one_div_pos.mpr (mul_pos (hω r) (hθNeg r)))
    Finset.univ_nonempty).ne'

/-- Equivalence between the Pareto convex-combination and demand-adjustment surplus formulas. -/
theorem surplusOptimalAlloc_eq_add_surplus {n : ℕ} (X ω θNeg : Fin n → ℝ) (K : ℝ) (i : Fin n) :
    surplusOptimalAlloc X ω θNeg K i =
      X i + surplusHarmonicWeight ω θNeg i * (K - ∑ r : Fin n, X r) := by
  rw [surplusOptimalAlloc_apply, altruisticSupply_apply,
    ← Finset.add_sum_erase _ X (Finset.mem_univ i)]; ring

/-- Under surplus `∑ r, X r < K`, each region receives strictly more than its demand. -/
theorem lt_surplusOptimalAlloc {n : ℕ} {X ω θNeg : Fin n → ℝ} {K : ℝ}
    (hω : ∀ i, 0 < ω i) (hθNeg : ∀ i, 0 < θNeg i) (hsur : ∑ r : Fin n, X r < K) (i : Fin n) :
    X i < surplusOptimalAlloc X ω θNeg K i := by
  rw [surplusOptimalAlloc_eq_add_surplus, surplusHarmonicWeight_apply]
  have hpos := div_pos (one_div_pos.mpr (mul_pos (hω i) (hθNeg i)))
    (Finset.sum_pos (fun r _ ↦ one_div_pos.mpr (mul_pos (hω r) (hθNeg r)))
      ⟨i, Finset.mem_univ i⟩)
  linarith [mul_pos hpos (sub_pos.mpr hsur)]

/-- Feasibility of `surplusOptimalAlloc` in `ODE.massSimplex` under `∑ r, X r < K`. -/
theorem surplusOptimalAlloc_mem_massSimplex {n : ℕ} [NeZero n] {X ω θNeg : Fin n → ℝ} {K : ℝ}
    (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i) (hθNeg : ∀ i, 0 < θNeg i)
    (hsur : ∑ r : Fin n, X r < K) :
    surplusOptimalAlloc X ω θNeg K ∈ ODE.massSimplex (Fin n) K := by
  rw [ODE.mem_massSimplex_iff]
  refine ⟨fun i ↦ (hX i).trans (lt_surplusOptimalAlloc hω hθNeg hsur i).le, ?_⟩
  trans ∑ i : Fin n, (X i + surplusHarmonicWeight ω θNeg i * (K - ∑ r : Fin n, X r))
  · exact Finset.sum_congr rfl fun i _ ↦ surplusOptimalAlloc_eq_add_surplus X ω θNeg K i
  · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_surplusHarmonicWeight_eq_one hω hθNeg]
    ring

private theorem surplus_quadratic_lower_bound {n : ℕ} [NeZero n] {X ω θPos θNeg : Fin n → ℝ}
    {K : ℝ} (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 ≤ θPos i) (hθNeg : ∀ i, 0 < θNeg i)
    (hsur : ∑ r : Fin n, X r < K) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ ODE.massSimplex (Fin n) K) :
    regionalAllocObj X ω θPos θNeg (surplusOptimalAlloc X ω θNeg K) +
      ∑ i : Fin n, ω i * θNeg i / 2 *
        (max (y i - X i) 0 - (surplusOptimalAlloc X ω θNeg K i - X i)) ^ 2 ≤
      regionalAllocObj X ω θPos θNeg y := by
  let xStar := surplusOptimalAlloc X ω θNeg K
  let u : Fin n → ℝ := fun i ↦ max (y i - X i) 0
  let uStar : Fin n → ℝ := fun i ↦ xStar i - X i
  let S : ℝ := ∑ r : Fin n, 1 / (ω r * θNeg r)
  let c : ℝ := (K - ∑ r : Fin n, X r) / S
  have hS := Finset.sum_pos (fun r _ ↦ one_div_pos.mpr (mul_pos (hω r) (hθNeg r)))
    (Finset.univ_nonempty (α := Fin n))
  have hu_eq : ∀ i, uStar i = surplusHarmonicWeight ω θNeg i * (K - ∑ r : Fin n, X r) :=
    fun i ↦ by dsimp [uStar, xStar]; linarith [surplusOptimalAlloc_eq_add_surplus X ω θNeg K i]
  have hpt : ∀ i : Fin n, ω i * imbalanceCost (θPos i) (θNeg i) (X i) (xStar i) +
      ω i * θNeg i / 2 * (u i - uStar i) ^ 2 + c * (u i - uStar i) ≤
      ω i * imbalanceCost (θPos i) (θNeg i) (X i) (y i) := fun i ↦ by
    have hgt := lt_surplusOptimalAlloc (X := X) hω hθNeg hsur i
    have hstat : ω i * θNeg i * uStar i = c := by
      rw [hu_eq i, surplusHarmonicWeight_apply]; dsimp [c, S]
      have hωi := (hω i).ne'; have hθi := (hθNeg i).ne'; field_simp [hωi, hθi, hS.ne']
    rw [imbalanceCost_apply, max_eq_right (by linarith : X i - xStar i ≤ 0),
      max_eq_left (by linarith : 0 ≤ xStar i - X i), imbalanceCost_apply]
    have hid : ω i * (θPos i / 2 * 0 ^ 2 + θNeg i / 2 * (xStar i - X i) ^ 2) +
        ω i * θNeg i / 2 * (u i - uStar i) ^ 2 + c * (u i - uStar i) =
        ω i * θNeg i / 2 * u i ^ 2 := by
      dsimp [uStar] at hstat ⊢; linear_combination -(u i - uStar i) * hstat
    linarith [mul_nonneg (hω i).le
      (mul_nonneg (div_nonneg (hθPos i) zero_le_two) (sq_nonneg (max (X i - y i) 0)))]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib] at hsum
  have h₁ : ∑ i : Fin n, uStar i = K - ∑ r : Fin n, X r := by
    simp only [hu_eq, ← Finset.sum_mul, sum_surplusHarmonicWeight_eq_one hω hθNeg, one_mul]
  have h₂ : K - ∑ r : Fin n, X r ≤ ∑ i : Fin n, u i :=
    (by rw [Finset.sum_sub_distrib, (ODE.mem_massSimplex_iff.mp hy).2] :
      ∑ i : Fin n, (y i - X i) = K - ∑ r : Fin n, X r) ▸
      Finset.sum_le_sum fun i _ ↦ le_max_left (y i - X i) 0
  have hcross := mul_nonneg (div_pos (sub_pos.mpr hsur) hS).le
    (show 0 ≤ ∑ i, u i - ∑ i, uStar i by linarith)
  rw [regionalAllocObj_apply, regionalAllocObj_apply]
  dsimp [c, u, uStar, xStar] at hsum hcross; linarith

/-- Global optimality of `surplusOptimalAlloc` on `ODE.massSimplex` when `∑ r, X r < K`. -/
theorem isMinOn_regionalAllocObj_surplusOptimalAlloc {n : ℕ} [NeZero n]
    {X ω θPos θNeg : Fin n → ℝ} {K : ℝ} (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 ≤ θPos i)
    (hθNeg : ∀ i, 0 < θNeg i) (hsur : ∑ r : Fin n, X r < K) :
    IsMinOn (regionalAllocObj X ω θPos θNeg) (ODE.massSimplex (Fin n) K)
      (surplusOptimalAlloc X ω θNeg K) :=
  isMinOn_iff.mpr fun y hy ↦ by
    linarith [surplus_quadratic_lower_bound hω hθPos hθNeg hsur hy,
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        mul_nonneg (div_nonneg (mul_pos (hω i) (hθNeg i)).le zero_le_two)
          (sq_nonneg (max (y i - X i) 0 - (surplusOptimalAlloc X ω θNeg K i - X i)))]

/-- Uniqueness of `surplusOptimalAlloc` on `ODE.massSimplex (Fin n) K` when `∑ r, X r < K`. -/
theorem eq_surplusOptimalAlloc_of_regionalAllocObj_le {n : ℕ} [NeZero n]
    {X ω θPos θNeg : Fin n → ℝ} {K : ℝ} (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 ≤ θPos i)
    (hθNeg : ∀ i, 0 < θNeg i) (hsur : ∑ r : Fin n, X r < K) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ ODE.massSimplex (Fin n) K) (hle : regionalAllocObj X ω θPos θNeg y ≤
      regionalAllocObj X ω θPos θNeg (surplusOptimalAlloc X ω θNeg K)) :
    y = surplusOptimalAlloc X ω θNeg K := by
  have hlb := surplus_quadratic_lower_bound hω hθPos hθNeg hsur hy
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ω i * θNeg i / 2 *
      (max (y i - X i) 0 - (surplusOptimalAlloc X ω θNeg K i - X i)) ^ 2 := fun i _ ↦
    mul_nonneg (div_nonneg (mul_pos (hω i) (hθNeg i)).le zero_le_two) (sq_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
  ext i; have hcoef := (div_pos (mul_pos (hω i) (hθNeg i)) zero_lt_two).ne'
  have hmax : max (y i - X i) 0 = surplusOptimalAlloc X ω θNeg K i - X i := sub_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left hcoef))
  have hpos := sub_pos.mpr (lt_surplusOptimalAlloc (X := X) hω hθNeg hsur i)
  have hy_pos : 0 < y i - X i := by
    by_contra hnp; push Not at hnp; rw [max_eq_right hnp] at hmax; linarith
  rw [max_eq_left hy_pos.le] at hmax; linarith

/-! ### System-wide shortage (`0 ≤ K ≤ ∑ r, X r`), KKT analysis, and holistic allocation -/

/-- Karush–Kuhn–Tucker optimality conditions on `BoxProjection.boxSimplexSet 0 X K`. -/
def IsShortageKKT {n : ℕ} (X ω θPos : Fin n → ℝ) (K : ℝ)
    (alloc : EuclideanSpace ℝ (Fin n)) (lam₁ lam₂ : Fin n → ℝ) (μ : ℝ) : Prop :=
  alloc ∈ BoxProjection.boxSimplexSet 0 X K ∧
    (∀ i : Fin n, ω i * θPos i * (alloc i - X i) - lam₁ i + lam₂ i + μ = 0) ∧
    (∀ i : Fin n, 0 ≤ lam₁ i ∧ lam₁ i * alloc i = 0) ∧
    (∀ i : Fin n, 0 ≤ lam₂ i ∧ lam₂ i * (alloc i - X i) = 0)
@[simp] theorem isShortageKKT_iff {n : ℕ} {X ω θPos : Fin n → ℝ} {K : ℝ}
    {alloc : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : Fin n → ℝ} {μ : ℝ} :
    IsShortageKKT X ω θPos K alloc lam₁ lam₂ μ ↔
      alloc ∈ BoxProjection.boxSimplexSet 0 X K ∧
        (∀ i : Fin n, ω i * θPos i * (alloc i - X i) - lam₁ i + lam₂ i + μ = 0) ∧
        (∀ i : Fin n, 0 ≤ lam₁ i ∧ lam₁ i * alloc i = 0) ∧
        (∀ i : Fin n, 0 ≤ lam₂ i ∧ lam₂ i * (alloc i - X i) = 0) := by rfl
private theorem shortage_kkt_quadratic_lower_bound {n : ℕ} {X ω θPos : Fin n → ℝ}
    (θNeg : Fin n → ℝ) {K : ℝ} {alloc y : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : Fin n → ℝ}
    {μ : ℝ} (hkkt : IsShortageKKT X ω θPos K alloc lam₁ lam₂ μ)
    (hy : y ∈ BoxProjection.boxSimplexSet 0 X K) :
    regionalAllocObj X ω θPos θNeg alloc +
      ∑ i : Fin n, ω i * θPos i / 2 * (y i - alloc i) ^ 2 ≤
      regionalAllocObj X ω θPos θNeg y := by
  obtain ⟨hfeas, hstat, hlam₁, hlam₂⟩ := isShortageKKT_iff.mp hkkt
  rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff] at hfeas hy
  have hpt : ∀ i : Fin n, ω i * imbalanceCost (θPos i) (θNeg i) (X i) (alloc i) +
      ω i * θPos i / 2 * (y i - alloc i) ^ 2 - μ * (y i - alloc i) ≤
      ω i * imbalanceCost (θPos i) (θNeg i) (X i) (y i) := fun i ↦ by
    rw [imbalanceCost_apply, max_eq_left (sub_nonneg.mpr (hfeas.1 i).2),
      max_eq_right (sub_nonpos.mpr (hfeas.1 i).2), imbalanceCost_apply,
      max_eq_left (sub_nonneg.mpr (hy.1 i).2), max_eq_right (sub_nonpos.mpr (hy.1 i).2)]
    have hy0 : 0 ≤ y i := by simpa using (hy.1 i).1
    have hcomp := add_nonneg (mul_nonneg (hlam₁ i).1 hy0)
      (mul_nonneg (hlam₂ i).1 (sub_nonneg.mpr (hy.1 i).2))
    have hid : ω i * (θPos i / 2 * (X i - y i) ^ 2 + θNeg i / 2 * 0 ^ 2) -
        (ω i * (θPos i / 2 * (X i - alloc i) ^ 2 + θNeg i / 2 * 0 ^ 2) +
          ω i * θPos i / 2 * (y i - alloc i) ^ 2 - μ * (y i - alloc i)) =
        lam₁ i * y i + lam₂ i * (X i - y i) := by
      linear_combination (y i - alloc i) * hstat i - (hlam₁ i).2 + (hlam₂ i).2
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hy.2, hfeas.2, sub_self, mul_zero, sub_zero] at hsum
  rwa [regionalAllocObj_apply, regionalAllocObj_apply]

/-- Sufficiency of `IsShortageKKT` for global optimality on `boxSimplexSet 0 X K`. -/
theorem isMinOn_boxSimplexSet_of_isShortageKKT {n : ℕ} {X ω θPos : Fin n → ℝ}
    (θNeg : Fin n → ℝ) {K : ℝ} {alloc : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : Fin n → ℝ}
    {μ : ℝ} (hkkt : IsShortageKKT X ω θPos K alloc lam₁ lam₂ μ)
    (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) :
    IsMinOn (regionalAllocObj X ω θPos θNeg) (BoxProjection.boxSimplexSet 0 X K) alloc :=
  isMinOn_iff.mpr fun y hy ↦ by
    linarith [shortage_kkt_quadratic_lower_bound θNeg hkkt hy,
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ mul_nonneg
        (div_nonneg (mul_pos (hω i) (hθPos i)).le zero_le_two) (sq_nonneg (y i - alloc i))]

/-- Uniqueness of the `IsShortageKKT` minimizer on `BoxProjection.boxSimplexSet 0 X K`. -/
theorem eq_of_isShortageKKT_of_regionalAllocObj_le_on_boxSimplexSet {n : ℕ}
    {X ω θPos θNeg : Fin n → ℝ} {K : ℝ} {alloc y : EuclideanSpace ℝ (Fin n)}
    {lam₁ lam₂ : Fin n → ℝ} {μ : ℝ} (hkkt : IsShortageKKT X ω θPos K alloc lam₁ lam₂ μ)
    (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) (hy : y ∈ BoxProjection.boxSimplexSet 0 X K)
    (hle : regionalAllocObj X ω θPos θNeg y ≤ regionalAllocObj X ω θPos θNeg alloc) :
    y = alloc := by
  have hlb := shortage_kkt_quadratic_lower_bound θNeg hkkt hy
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ ω i * θPos i / 2 * (y i - alloc i) ^ 2 := fun i _ ↦
    mul_nonneg (div_nonneg (mul_pos (hω i) (hθPos i)).le zero_le_two) (sq_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp
    (le_antisymm (by linarith) (Finset.sum_nonneg hnn))
  ext i; have hcoef := (div_pos (mul_pos (hω i) (hθPos i)) zero_lt_two).ne'
  exact sub_eq_zero.mp
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left hcoef))
private theorem boxSimplexSet_subset_massSimplex {n : ℕ} (X : Fin n → ℝ) (K : ℝ) :
    BoxProjection.boxSimplexSet 0 X K ⊆ ODE.massSimplex (Fin n) K := fun y hy ↦ by
  rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff] at hy
  exact ODE.mem_massSimplex_iff.mpr ⟨fun i ↦ by simpa using (hy.1 i).1, hy.2⟩
private theorem mem_boxSimplexSet_of_isShortageKKT_of_isMinOn {n : ℕ}
    {X ω θPos θNeg : Fin n → ℝ} {K : ℝ} {alloc z : EuclideanSpace ℝ (Fin n)}
    {lam₁ lam₂ : Fin n → ℝ} {μ : ℝ} (hkkt : IsShortageKKT X ω θPos K alloc lam₁ lam₂ μ)
    (hz_ms : z ∈ ODE.massSimplex (Fin n) K)
    (hz_min : IsMinOn (regionalAllocObj X ω θPos θNeg) (ODE.massSimplex (Fin n) K) z)
    (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) (hθNeg : ∀ i, 0 < θNeg i) :
    z ∈ BoxProjection.boxSimplexSet 0 X K := by
  have hbf := BoxProjection.isBoxSimplexFeasible_iff.mp
    (BoxProjection.mem_boxSimplexSet_iff.mp (isShortageKKT_iff.mp hkkt).1)
  exact mem_boxSimplexSet_of_le_sum_of_isMinOn hz_ms hz_min
    (fun i ↦ (by simpa using (hbf.1 i).1 : 0 ≤ alloc i).trans (hbf.1 i).2) hω hθPos hθNeg
    (hbf.2 ▸ Finset.sum_le_sum fun r _ ↦ (hbf.1 r).2)

/-- Sufficiency of `IsShortageKKT` for global optimality on `ODE.massSimplex (Fin n) K`. -/
theorem isMinOn_massSimplex_of_isShortageKKT {n : ℕ} {X ω θPos θNeg : Fin n → ℝ} {K : ℝ}
    {alloc : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : Fin n → ℝ} {μ : ℝ}
    (hkkt : IsShortageKKT X ω θPos K alloc lam₁ lam₂ μ)
    (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) (hθNeg : ∀ i, 0 < θNeg i) :
    IsMinOn (regionalAllocObj X ω θPos θNeg) (ODE.massSimplex (Fin n) K) alloc := by
  have hcont : Continuous (regionalAllocObj X ω θPos θNeg) := by
    rw [regionalAllocObj_def]; refine continuous_finsetSum _ fun i _ ↦ continuous_const.mul ?_
    simp only [imbalanceCost_apply]; have hc := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i
    exact (continuous_const.mul (((continuous_const.sub hc).max continuous_const).pow 2)).add
      (continuous_const.mul (((hc.sub continuous_const).max continuous_const).pow 2))
  obtain ⟨z, hz_ms, hz_min⟩ := (ODE.isCompact_massSimplex (Fin n) K).exists_isMinOn
    ⟨alloc, boxSimplexSet_subset_massSimplex X K (isShortageKKT_iff.mp hkkt).1⟩
    hcont.continuousOn
  have halloc_le_z := isMinOn_iff.mp (isMinOn_boxSimplexSet_of_isShortageKKT θNeg hkkt hω hθPos)
    z (mem_boxSimplexSet_of_isShortageKKT_of_isMinOn hkkt hz_ms hz_min hω hθPos hθNeg)
  exact isMinOn_iff.mpr fun y hy ↦ halloc_le_z.trans (isMinOn_iff.mp hz_min y hy)

/-- Uniqueness of the `IsShortageKKT` global minimizer on `ODE.massSimplex (Fin n) K`. -/
theorem eq_of_isShortageKKT_of_regionalAllocObj_le_on_massSimplex {n : ℕ}
    {X ω θPos θNeg : Fin n → ℝ} {K : ℝ} {alloc y : EuclideanSpace ℝ (Fin n)}
    {lam₁ lam₂ : Fin n → ℝ} {μ : ℝ} (hkkt : IsShortageKKT X ω θPos K alloc lam₁ lam₂ μ)
    (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) (hθNeg : ∀ i, 0 < θNeg i)
    (hy : y ∈ ODE.massSimplex (Fin n) K)
    (hle : regionalAllocObj X ω θPos θNeg y ≤ regionalAllocObj X ω θPos θNeg alloc) :
    y = alloc :=
  eq_of_isShortageKKT_of_regionalAllocObj_le_on_boxSimplexSet hkkt hω hθPos
    (mem_boxSimplexSet_of_isShortageKKT_of_isMinOn hkkt hy
      (isMinOn_iff.mpr fun w hw ↦ hle.trans
        (isMinOn_iff.mp (isMinOn_massSimplex_of_isShortageKKT hkkt hω hθPos hθNeg) w hw))
      hω hθPos hθNeg) hle

/-- First KKT elimination under positive demands: `lam₁` and `lam₂` cannot both have positive
entries. -/
theorem not_exists_pos_lam₁_and_pos_lam₂_of_isShortageKKT {n : ℕ} {X ω θPos : Fin n → ℝ}
    {K : ℝ} {alloc : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : Fin n → ℝ} {μ : ℝ}
    (hkkt : IsShortageKKT X ω θPos K alloc lam₁ lam₂ μ)
    (hX : ∀ i, 0 < X i) (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) :
    ¬ ((∃ i : Fin n, 0 < lam₁ i) ∧ ∃ j : Fin n, 0 < lam₂ j) := by
  obtain ⟨_, hstat, hlam₁, hlam₂⟩ := isShortageKKT_iff.mp hkkt; rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have halloc_i : alloc i = 0 := (mul_eq_zero.mp (hlam₁ i).2).resolve_left hi.ne'
  have hlam₂_i := (mul_eq_zero.mp (hlam₂ i).2).resolve_right (by rw [halloc_i]; linarith [hX i])
  have halloc_j := sub_eq_zero.mp ((mul_eq_zero.mp (hlam₂ j).2).resolve_left hj.ne')
  have hlam₁_j := (mul_eq_zero.mp (hlam₁ j).2).resolve_right (halloc_j ▸ (hX j).ne')
  have hsi := hstat i; have hsj := hstat j
  rw [halloc_i, hlam₂_i] at hsi; rw [halloc_j, hlam₁_j, sub_self, mul_zero] at hsj
  linarith [mul_pos (mul_pos (hω i) (hθPos i)) (hX i)]

/-- Second KKT elimination when `lam₁ = 0` and some `lam₂ i = 0` under `K ≤ ∑ r, X r`. -/
theorem eq_zero_lam₂_of_exists_zero_lam₂_of_isShortageKKT {n : ℕ} {X ω θPos : Fin n → ℝ}
    {K : ℝ} {alloc : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : Fin n → ℝ} {μ : ℝ}
    (hkkt : IsShortageKKT X ω θPos K alloc lam₁ lam₂ μ) (hshort : K ≤ ∑ r : Fin n, X r)
    (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) (hlam₁ : ∀ i, lam₁ i = 0)
    (hzero : ∃ i : Fin n, lam₂ i = 0) (j : Fin n) : lam₂ j = 0 := by
  obtain ⟨hfeas, hstat, _, hlam₂⟩ := isShortageKKT_iff.mp hkkt
  rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff] at hfeas
  by_contra hne; obtain ⟨i₀, hi₀⟩ := hzero
  have hj_pos : 0 < lam₂ j := lt_of_le_of_ne (hlam₂ j).1 (Ne.symm hne)
  have halloc_j := sub_eq_zero.mp ((mul_eq_zero.mp (hlam₂ j).2).resolve_left hj_pos.ne')
  have hsj := hstat j; rw [halloc_j, hlam₁ j, sub_self, mul_zero] at hsj
  have hge : ∀ r : Fin n, X r ≤ alloc r := fun r ↦ by
    by_cases hr : lam₂ r = 0
    · have hsr := hstat r; rw [hlam₁ r, hr] at hsr; nlinarith [mul_pos (hω r) (hθPos r)]
    · exact (sub_eq_zero.mp ((mul_eq_zero.mp (hlam₂ r).2).resolve_left hr)).symm.le
  have hgt₀ : X i₀ < alloc i₀ := by
    have hsi := hstat i₀; rw [hlam₁ i₀, hi₀] at hsi; nlinarith [mul_pos (hω i₀) (hθPos i₀)]
  linarith [hfeas.2 ▸ Finset.sum_lt_sum (fun r _ ↦ hge r) ⟨i₀, Finset.mem_univ i₀, hgt₀⟩]

/-- Under strict aggregate shortage `K < ∑ r, X r` and `lam₁ = 0`, all `lam₂ j` vanish. -/
theorem eq_zero_lam₂_of_lt_sum_of_isShortageKKT {n : ℕ} {X ω θPos : Fin n → ℝ} {K : ℝ}
    {alloc : EuclideanSpace ℝ (Fin n)} {lam₁ lam₂ : Fin n → ℝ} {μ : ℝ}
    (hkkt : IsShortageKKT X ω θPos K alloc lam₁ lam₂ μ) (hshort : K < ∑ r : Fin n, X r)
    (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) (hlam₁ : ∀ i, lam₁ i = 0) (j : Fin n) :
    lam₂ j = 0 := by
  refine eq_zero_lam₂_of_exists_zero_lam₂_of_isShortageKKT hkkt hshort.le hω hθPos hlam₁ ?_ j
  by_contra hall; push Not at hall; have hkkt' := isShortageKKT_iff.mp hkkt
  have hfeas := BoxProjection.isBoxSimplexFeasible_iff.mp
    (BoxProjection.mem_boxSimplexSet_iff.mp hkkt'.1)
  linarith [hfeas.2 ▸ Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) ↦
    sub_eq_zero.mp ((mul_eq_zero.mp (hkkt'.2.2.2 r).2).resolve_left (hall r))]

/-- Equivalence between `PassesFrugalityTest` and the signs of `frugalityVirtualAlloc`. -/
theorem passesFrugalityTest_iff_virtualAlloc {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X ω θPos : Fin n → ℝ) (K : ℝ) (I : Fin n) :
    PassesFrugalityTest σ X ω θPos K I ↔
      (K ≤ ∑ r ∈ Finset.univ.filter (· ≤ I), X (σ r)) ∧
        (∀ i : Fin n, i ≤ I → 0 ≤ frugalityVirtualAlloc σ X ω θPos K I i) ∧
        (∀ i : Fin n, I < i → frugalityVirtualAlloc σ X ω θPos K I i < 0) := by
  rw [passesFrugalityTest_iff]
  refine and_congr_right fun _ ↦ and_congr
    (forall₂_congr fun i _ ↦ ?_) (forall₂_congr fun i _ ↦ ?_) <;>
    (rw [frugalityVirtualAlloc_apply]; constructor <;> intro h <;> linarith)

/-- On supported indices `r ≤ I`, `shortageHolisticAlloc` equals `frugalityVirtualAlloc`. -/
theorem shortageHolisticAlloc_apply_perm_of_le {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X ω θPos : Fin n → ℝ) (K : ℝ) {I r : Fin n} (hr : r ≤ I) :
    shortageHolisticAlloc σ X ω θPos K I (σ r) = frugalityVirtualAlloc σ X ω θPos K I r := by
  rw [shortageHolisticAlloc_apply_perm, frugalityVirtualAlloc_apply]; simp only [hr, ↓reduceIte]
  rw [← Finset.add_sum_erase _ (fun s ↦ X (σ s))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)]; ring
private theorem shortageHolisticAlloc_apply_perm_ite {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X ω θPos : Fin n → ℝ) (K : ℝ) (I r : Fin n) :
    shortageHolisticAlloc σ X ω θPos K I (σ r) =
      if r ≤ I then frugalityVirtualAlloc σ X ω θPos K I r else 0 := by
  by_cases hr : r ≤ I
  · simp [hr, shortageHolisticAlloc_apply_perm_of_le σ X ω θPos K hr]
  · rw [shortageHolisticAlloc_apply_perm]; simp [hr]
private theorem sum_inv_marginal_pos {n : ℕ} (σ : Equiv.Perm (Fin n))
    {ω θPos : Fin n → ℝ} (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) (I : Fin n) :
    0 < ∑ r ∈ Finset.univ.filter (· ≤ I), 1 / (ω (σ r) * θPos (σ r)) :=
  Finset.sum_pos (s := Finset.univ.filter (· ≤ I))
    (fun r _ ↦ one_div_pos.mpr (mul_pos (hω (σ r)) (hθPos (σ r))))
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, le_rfl⟩⟩

/-- Partial harmonic shortage weights sum to `1` across supported ranked indices `r ≤ I`. -/
theorem sum_shortageHarmonicWeight_eq_one {n : ℕ} (σ : Equiv.Perm (Fin n))
    {ω θPos : Fin n → ℝ} (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) (I : Fin n) :
    ∑ r ∈ Finset.univ.filter (· ≤ I), shortageHarmonicWeight σ ω θPos I r = 1 := by
  simp only [shortageHarmonicWeight_apply, ← Finset.sum_div]
  exact div_self (sum_inv_marginal_pos σ hω hθPos I).ne'

/-- Box-simplex feasibility of `shortageHolisticAlloc` under `PassesFrugalityTest`. -/
theorem shortageHolisticAlloc_mem_boxSimplexSet {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {X ω θPos : Fin n → ℝ} {K : ℝ} {I : Fin n} (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i)
    (hθPos : ∀ i, 0 < θPos i) (hfrug : PassesFrugalityTest σ X ω θPos K I) :
    shortageHolisticAlloc σ X ω θPos K I ∈ BoxProjection.boxSimplexSet 0 X K := by
  have hvirt := (passesFrugalityTest_iff_virtualAlloc σ X ω θPos K I).mp hfrug
  rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := σ.surjective i
    rw [Pi.zero_apply, shortageHolisticAlloc_apply_perm_ite]
    by_cases hr : r ≤ I <;> simp only [hr, ↓reduceIte]
    · refine ⟨hvirt.2.1 r hr, ?_⟩
      rw [frugalityVirtualAlloc_apply, shortageHarmonicWeight_apply]
      have hpos := div_pos (one_div_pos.mpr (mul_pos (hω (σ r)) (hθPos (σ r))))
        (sum_inv_marginal_pos σ hω hθPos I)
      linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hvirt.1)]
    · exact ⟨le_rfl, hX (σ r)⟩
  · rw [← Equiv.sum_comp σ (fun i ↦ shortageHolisticAlloc σ X ω θPos K I i)]
    simp only [shortageHolisticAlloc_apply_perm_ite, ← Finset.sum_filter,
      frugalityVirtualAlloc_apply, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_shortageHarmonicWeight_eq_one σ hω hθPos I]; ring

/-- Mass-simplex feasibility of `shortageHolisticAlloc` whenever `PassesFrugalityTest` holds. -/
theorem shortageHolisticAlloc_mem_massSimplex {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {X ω θPos : Fin n → ℝ} {K : ℝ} {I : Fin n} (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i)
    (hθPos : ∀ i, 0 < θPos i) (hfrug : PassesFrugalityTest σ X ω θPos K I) :
    shortageHolisticAlloc σ X ω θPos K I ∈ ODE.massSimplex (Fin n) K :=
  boxSimplexSet_subset_massSimplex X K
    (shortageHolisticAlloc_mem_boxSimplexSet hX hω hθPos hfrug)

/-- For any `σ` and `I` satisfying `PassesFrugalityTest`, `shortageHolisticAlloc` satisfies
`IsShortageKKT` with `lam₂ = 0` and non-negative dual `μ`. -/
theorem isShortageKKT_shortageHolisticAlloc {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {X ω θPos : Fin n → ℝ} {K : ℝ} {I : Fin n} (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i)
    (hθPos : ∀ i, 0 < θPos i) (hfrug : PassesFrugalityTest σ X ω θPos K I) :
    let μ := ((∑ r ∈ Finset.univ.filter (· ≤ I), X (σ r)) - K) /
      ∑ r ∈ Finset.univ.filter (· ≤ I), 1 / (ω (σ r) * θPos (σ r))
    0 ≤ μ ∧ IsShortageKKT X ω θPos K (shortageHolisticAlloc σ X ω θPos K I)
      (fun i ↦ if σ.symm i ≤ I then 0 else μ - ω i * θPos i * X i) 0 μ := by
  intro μ; have hfrug' := (passesFrugalityTest_iff σ X ω θPos K I).mp hfrug
  have hden := sum_inv_marginal_pos σ hω hθPos I
  have hwt_mul : ∀ r : Fin n, ω (σ r) * θPos (σ r) * (shortageHarmonicWeight σ ω θPos I r *
      ((∑ s ∈ Finset.univ.filter (· ≤ I), X (σ s)) - K)) = μ := fun r ↦ by
    rw [shortageHarmonicWeight_apply]; dsimp [μ]
    have hωr := (hω (σ r)).ne'; have hθr := (hθPos (σ r)).ne'; field_simp [hωr, hθr, hden.ne']
  refine ⟨div_nonneg (sub_nonneg.mpr hfrug'.1) hden.le, isShortageKKT_iff.mpr
    ⟨shortageHolisticAlloc_mem_boxSimplexSet hX hω hθPos hfrug, ?_, ?_, fun _ ↦ by simp⟩⟩
  · intro i; obtain ⟨r, rfl⟩ := σ.surjective i
    simp only [Pi.zero_apply, Equiv.symm_apply_apply, shortageHolisticAlloc_apply_perm_ite]
    by_cases hr : r ≤ I <;> simp only [hr, ↓reduceIte]
    · rw [frugalityVirtualAlloc_apply]; linarith [hwt_mul r]
    · ring
  · intro i; obtain ⟨r, rfl⟩ := σ.surjective i
    simp only [Equiv.symm_apply_apply, shortageHolisticAlloc_apply_perm_ite]
    by_cases hr : r ≤ I <;> simp only [hr, ↓reduceIte]
    · exact ⟨le_rfl, zero_mul _⟩
    · have hlt := mul_lt_mul_of_pos_left (hfrug'.2.2 r (lt_of_not_ge hr))
        (mul_pos (hω (σ r)) (hθPos (σ r)))
      rw [hwt_mul r] at hlt; exact ⟨by linarith, mul_zero _⟩

/-- Sufficiency of `PassesFrugalityTest` for arbitrary `σ`: `shortageHolisticAlloc` minimizes
`regionalAllocObj` globally over `ODE.massSimplex (Fin n) K`. -/
theorem isMinOn_regionalAllocObj_shortageHolisticAlloc {n : ℕ}
    {σ : Equiv.Perm (Fin n)} {X ω θPos θNeg : Fin n → ℝ} {K : ℝ} {I : Fin n}
    (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i)
    (hθNeg : ∀ i, 0 < θNeg i) (hfrug : PassesFrugalityTest σ X ω θPos K I) :
    IsMinOn (regionalAllocObj X ω θPos θNeg) (ODE.massSimplex (Fin n) K)
      (shortageHolisticAlloc σ X ω θPos K I) :=
  isMinOn_massSimplex_of_isShortageKKT
    (isShortageKKT_shortageHolisticAlloc hX hω hθPos hfrug).2 hω hθPos hθNeg

/-- Uniqueness of `shortageHolisticAlloc` as global minimizer on `ODE.massSimplex (Fin n) K`. -/
theorem eq_shortageHolisticAlloc_of_regionalAllocObj_le {n : ℕ}
    {σ : Equiv.Perm (Fin n)} {X ω θPos θNeg : Fin n → ℝ} {K : ℝ} {I : Fin n}
    {y : EuclideanSpace ℝ (Fin n)} (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i)
    (hθPos : ∀ i, 0 < θPos i) (hθNeg : ∀ i, 0 < θNeg i)
    (hfrug : PassesFrugalityTest σ X ω θPos K I) (hy : y ∈ ODE.massSimplex (Fin n) K)
    (hle : regionalAllocObj X ω θPos θNeg y ≤
      regionalAllocObj X ω θPos θNeg (shortageHolisticAlloc σ X ω θPos K I)) :
    y = shortageHolisticAlloc σ X ω θPos K I :=
  eq_of_isShortageKKT_of_regionalAllocObj_le_on_massSimplex
    (isShortageKKT_shortageHolisticAlloc hX hω hθPos hfrug).2 hω hθPos hθNeg hy hle

/-! ### Existence and uniqueness of the frugality cutoff under marginal-cost ranking -/

/-- Cumulative water-filling supply threshold at candidate support cutoff `k : Fin n`. -/
noncomputable def frugalityThreshold {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X ω θPos : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∑ r ∈ Finset.univ.filter (· ≤ k),
    (X (σ r) - (ω (σ k) * θPos (σ k) * X (σ k)) / (ω (σ r) * θPos (σ r)))
@[simp] theorem frugalityThreshold_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X ω θPos : Fin n → ℝ) (k : Fin n) :
    frugalityThreshold σ X ω θPos k =
      ∑ r ∈ Finset.univ.filter (· ≤ k),
        (X (σ r) - (ω (σ k) * θPos (σ k) * X (σ k)) / (ω (σ r) * θPos (σ r))) := by rfl

/-- At the top-ranked region `0 : Fin n`, `frugalityThreshold` vanishes. -/
theorem frugalityThreshold_zero {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    (X : Fin n → ℝ) {ω θPos : Fin n → ℝ} (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) :
    frugalityThreshold σ X ω θPos 0 = 0 := by
  rw [frugalityThreshold_apply, show Finset.univ.filter (· ≤ (0 : Fin n)) = {0} by ext; simp,
    Finset.sum_singleton, mul_div_cancel_left₀ _ (mul_pos (hω (σ 0)) (hθPos (σ 0))).ne',
    sub_self]

/-- Monotonicity of `frugalityThreshold` when weighted marginal shortage costs are antitone. -/
theorem monotone_frugalityThreshold {n : ℕ} {σ : Equiv.Perm (Fin n)} {X ω θPos : Fin n → ℝ}
    (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i)
    (hmarg : Antitone (fun r : Fin n ↦ ω (σ r) * θPos (σ r) * X (σ r))) :
    Monotone (frugalityThreshold σ X ω θPos) := by
  intro k₁ k₂ hk; simp only [frugalityThreshold_apply]
  have hsub : Finset.univ.filter (· ≤ k₁) ⊆ Finset.univ.filter (· ≤ k₂) := fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.trans hk⟩
  refine (Finset.sum_le_sum fun r _ ↦ sub_le_sub_left
    (div_le_div_of_nonneg_right (hmarg hk) (mul_pos (hω (σ r)) (hθPos (σ r))).le) _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r hr₂ _ ↦ ?_)
  have hdiv_le : (ω (σ k₂) * θPos (σ k₂) * X (σ k₂)) / (ω (σ r) * θPos (σ r)) ≤ X (σ r) := by
    rw [div_le_iff₀ (mul_pos (hω (σ r)) (hθPos (σ r))), mul_comm (X (σ r))]
    exact hmarg (Finset.mem_filter.mp hr₂).2
  linarith
private theorem filter_le_last {n : ℕ} [NeZero n] :
    Finset.univ.filter (· ≤ (⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ : Fin n)) =
      Finset.univ := by ext r; simp [Fin.le_def, Nat.le_sub_one_of_lt r.2]

/-- At `⟨n - 1, _⟩`, `frugalityThreshold` never exceeds `∑ r, X r` for non-negative demands. -/
theorem frugalityThreshold_last_le_sum {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    {X ω θPos : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) :
    frugalityThreshold σ X ω θPos ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤
      ∑ r : Fin n, X r := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  rw [frugalityThreshold_apply, filter_le_last, ← Equiv.sum_comp σ X]
  exact Finset.sum_le_sum fun r _ ↦ by
    linarith [div_nonneg (mul_nonneg (mul_pos (hω (σ last)) (hθPos (σ last))).le (hX (σ last)))
      (mul_pos (hω (σ r)) (hθPos (σ r))).le]

/-- For positive demands, `frugalityThreshold` at `⟨n - 1, _⟩` is strictly below `∑ r, X r`. -/
theorem frugalityThreshold_last_lt_sum {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    {X ω θPos : Fin n → ℝ} (hX : ∀ i, 0 < X i) (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) :
    frugalityThreshold σ X ω θPos ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ <
      ∑ r : Fin n, X r := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  rw [frugalityThreshold_apply, filter_le_last, ← Equiv.sum_comp σ X]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦ by
    linarith [div_pos (mul_pos (mul_pos (hω (σ last)) (hθPos (σ last))) (hX (σ last)))
      (mul_pos (hω (σ r)) (hθPos (σ r)))]

/-- Water-filling interval characterization of `PassesFrugalityTest` under descending weighted
marginal shortage cost `ω (σ r) * θPos (σ r) * X (σ r)`. -/
theorem passesFrugalityTest_iff_frugalityThreshold {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {X ω θPos : Fin n → ℝ} (K : ℝ) (I : Fin n) (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i)
    (hθPos : ∀ i, 0 < θPos i)
    (hmarg : Antitone (fun r : Fin n ↦ ω (σ r) * θPos (σ r) * X (σ r))) :
    PassesFrugalityTest σ X ω θPos K I ↔
      frugalityThreshold σ X ω θPos I ≤ K ∧
        (∀ hlt : (I : ℕ) + 1 < n, K < frugalityThreshold σ X ω θPos ⟨(I : ℕ) + 1, hlt⟩) ∧
        ((I : ℕ) + 1 = n → K ≤ ∑ r : Fin n, X (σ r)) := by
  let S_I := Finset.univ.filter (· ≤ I)
  have hD_I := sum_inv_marginal_pos σ hω hθPos I
  let Φ : Fin n → ℝ := fun i ↦
    ∑ r ∈ S_I, (X (σ r) - (ω (σ i) * θPos (σ i) * X (σ i)) / (ω (σ r) * θPos (σ r)))
  have hle_iff (i : Fin n) :
      shortageHarmonicWeight σ ω θPos I i * ((∑ r ∈ S_I, X (σ r)) - K) ≤ X (σ i) ↔ Φ i ≤ K := by
    have hΦ : Φ i = (∑ r ∈ S_I, X (σ r)) - (ω (σ i) * θPos (σ i) * X (σ i)) *
        ∑ r ∈ S_I, 1 / (ω (σ r) * θPos (σ r)) := by
      dsimp [Φ]; rw [Finset.sum_sub_distrib, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by ring)
    rw [shortageHarmonicWeight_apply, show Finset.univ.filter (· ≤ I) = S_I from rfl, hΦ,
      div_mul_eq_mul_div, div_le_iff₀ hD_I, one_div_mul_eq_div,
      div_le_iff₀ (mul_pos (hω (σ i)) (hθPos (σ i)))]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlt_iff (i : Fin n) :
      X (σ i) < shortageHarmonicWeight σ ω θPos I i * ((∑ r ∈ S_I, X (σ r)) - K) ↔ K < Φ i := by
    rw [← not_le, hle_iff i, not_le]
  have hΦ_mono : Monotone Φ := fun _ _ hi ↦ Finset.sum_le_sum fun r _ ↦ sub_le_sub_left
    (div_le_div_of_nonneg_right (hmarg hi) (mul_pos (hω (σ r)) (hθPos (σ r))).le) _
  have hΦ_succ (hlt : (I : ℕ) + 1 < n) :
      Φ ⟨(I : ℕ) + 1, hlt⟩ = frugalityThreshold σ X ω θPos ⟨(I : ℕ) + 1, hlt⟩ := by
    let J : Fin n := ⟨(I : ℕ) + 1, hlt⟩; rw [frugalityThreshold_apply]
    have hfilt_eq : Finset.univ.filter (· ≤ J) = insert J S_I := by
      ext r; simp only [S_I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff]
      change (r : ℕ) ≤ (I : ℕ) + 1 ↔ (r : ℕ) = (I : ℕ) + 1 ∨ (r : ℕ) ≤ (I : ℕ); omega
    have hJ_not : J ∉ S_I := by
      simp only [S_I, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, J]; omega
    rw [hfilt_eq, Finset.sum_insert hJ_not,
      mul_div_cancel_left₀ _ (mul_pos (hω (σ J)) (hθPos (σ J))).ne', sub_self, zero_add]
  have hS_univ (hlast : (I : ℕ) + 1 = n) : S_I = Finset.univ := by
    ext r; simp only [S_I, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
    exact Nat.le_of_lt_succ (by have := r.2; omega)
  rw [passesFrugalityTest_iff]; constructor
  · rintro ⟨hK_le, hlow, hhigh⟩
    refine ⟨by simpa [Φ, S_I, frugalityThreshold_apply] using (hle_iff I).mp (hlow I le_rfl),
      fun hlt ↦ ?_, fun hlast ↦ by simpa [S_I, hS_univ hlast] using hK_le⟩
    rw [← hΦ_succ hlt]
    exact (hlt_iff ⟨(I : ℕ) + 1, hlt⟩).mp (hhigh ⟨(I : ℕ) + 1, hlt⟩ (by simp [Fin.lt_def]))
  · rintro ⟨hΨ_le, hΨ_lt, hlast_le⟩
    refine ⟨?_, fun i hi ↦ (hle_iff i).mpr ((hΦ_mono hi).trans
      (by simpa [Φ, S_I, frugalityThreshold_apply] using hΨ_le)), fun i hi ↦ ?_⟩
    · by_cases hlt : (I : ℕ) + 1 < n
      · let J : Fin n := ⟨(I : ℕ) + 1, hlt⟩
        have hK_lt : K < Φ J := by rw [hΦ_succ hlt]; exact hΨ_lt hlt
        exact (hK_lt.trans_le (Finset.sum_le_sum fun r _ ↦ by
          linarith [div_nonneg (mul_nonneg (mul_pos (hω (σ J)) (hθPos (σ J))).le (hX (σ J)))
            (mul_pos (hω (σ r)) (hθPos (σ r))).le])).le
      · have heq := Nat.le_antisymm (Nat.succ_le_of_lt I.2) (not_lt.mp hlt)
        simpa [S_I, hS_univ heq] using hlast_le heq
    · have hlt := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hi)) i.2
      have hK_lt : K < Φ ⟨(I : ℕ) + 1, hlt⟩ := by rw [hΦ_succ hlt]; exact hΨ_lt hlt
      exact (hlt_iff i).mpr (hK_lt.trans_le
        (hΦ_mono (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hi)))))

/-- Existence and uniqueness of the frugality-test cutoff `I : Fin n` under `0 ≤ K ≤ ∑ r, X r`
when `σ` orders regions by descending weighted marginal shortage cost. -/
theorem existsUnique_passesFrugalityTest_of_antitone_marginalCost {n : ℕ} [NeZero n]
    {σ : Equiv.Perm (Fin n)} {X ω θPos : Fin n → ℝ} {K : ℝ} (hX : ∀ i, 0 ≤ X i)
    (hω : ∀ i, 0 < ω i) (hθPos : ∀ i, 0 < θPos i) (hK_nonneg : 0 ≤ K)
    (hshort : K ≤ ∑ r : Fin n, X r)
    (hmarg : Antitone (fun r : Fin n ↦ ω (σ r) * θPos (σ r) * X (σ r))) :
    ∃! I : Fin n, PassesFrugalityTest σ X ω θPos K I := by
  classical
  let Ψ := frugalityThreshold σ X ω θPos
  have hΨ_mono := monotone_frugalityThreshold hω hθPos hmarg
  let cand : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ Ψ k ≤ K)
  have h0_mem : (0 : Fin n) ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
    rw [show Ψ 0 = 0 from frugalityThreshold_zero σ X hω hθPos]; exact hK_nonneg⟩
  let Istar : Fin n := cand.max' ⟨0, h0_mem⟩
  refine ⟨Istar, ?_, ?_⟩
  · dsimp only; rw [passesFrugalityTest_iff_frugalityThreshold K Istar hX hω hθPos hmarg]
    refine ⟨(Finset.mem_filter.mp (Finset.max'_mem cand ⟨0, h0_mem⟩)).2, fun hlt ↦ ?_,
      fun _ ↦ by rwa [Equiv.sum_comp σ X]⟩
    by_contra hle; push Not at hle
    have hJ_le := Finset.le_max' cand (⟨(Istar : ℕ) + 1, hlt⟩ : Fin n)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    simp only [Fin.le_def] at hJ_le; omega
  · intro I hI
    rw [passesFrugalityTest_iff_frugalityThreshold K I hX hω hθPos hmarg] at hI
    have hI_mem : I ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI.1⟩
    rcases lt_or_eq_of_le (Finset.le_max' cand I hI_mem) with hlt | heq
    · have hsucc_lt := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)) Istar.2
      have hJ_le : (⟨(I : ℕ) + 1, hsucc_lt⟩ : Fin n) ≤ Istar :=
        Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
      have hΨ_Istar := (Finset.mem_filter.mp (Finset.max'_mem cand ⟨0, h0_mem⟩)).2
      exact absurd ((hI.2.1 hsucc_lt).trans_le ((hΨ_mono hJ_le).trans hΨ_Istar)) (lt_irrefl K)
    · exact heq

/-- Existence and uniqueness of the frugality cutoff under `Tuple.sortDesc` of weighted marginal
shortage cost `ω i * θPos i * X i`. -/
theorem existsUnique_passesFrugalityTest_sortDesc_marginalCost {n : ℕ} [NeZero n]
    {X ω θPos : Fin n → ℝ} {K : ℝ} (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i)
    (hθPos : ∀ i, 0 < θPos i) (hK_nonneg : 0 ≤ K) (hshort : K ≤ ∑ r : Fin n, X r) :
    ∃! I : Fin n, PassesFrugalityTest
      (Tuple.sortDesc (fun i : Fin n ↦ ω i * θPos i * X i)) X ω θPos K I :=
  existsUnique_passesFrugalityTest_of_antitone_marginalCost hX hω hθPos hK_nonneg hshort
    (Tuple.antitone_sortDesc (fun i : Fin n ↦ ω i * θPos i * X i))

/-! ### Comonotone and homogeneous raw-demand ranking specializations (`Tuple.sortDesc X`) -/

/-- Under comonotone shortage costs, `Tuple.sortDesc X` admits a unique frugality cutoff `I`
and yields the unique global minimizer on `ODE.massSimplex (Fin n) K`. -/
theorem existsUnique_passesFrugalityTest_sortDesc_of_comonotone {n : ℕ} [NeZero n]
    {X ω θPos θNeg : Fin n → ℝ} {K : ℝ} (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i)
    (hθPos : ∀ i, 0 < θPos i) (hθNeg : ∀ i, 0 < θNeg i) (hK_nonneg : 0 ≤ K)
    (hshort : K ≤ ∑ r : Fin n, X r)
    (hcomo : ∀ i j : Fin n, X j ≤ X i → ω j * θPos j * X j ≤ ω i * θPos i * X i) :
    Antitone (X ∘ Tuple.sortDesc X) ∧
      (∃! I : Fin n, PassesFrugalityTest (Tuple.sortDesc X) X ω θPos K I) ∧
      ∀ I : Fin n, PassesFrugalityTest (Tuple.sortDesc X) X ω θPos K I →
        IsMinOn (regionalAllocObj X ω θPos θNeg) (ODE.massSimplex (Fin n) K)
          (shortageHolisticAlloc (Tuple.sortDesc X) X ω θPos K I) ∧
        ∀ y ∈ ODE.massSimplex (Fin n) K,
          regionalAllocObj X ω θPos θNeg y ≤
            regionalAllocObj X ω θPos θNeg
              (shortageHolisticAlloc (Tuple.sortDesc X) X ω θPos K I) →
          y = shortageHolisticAlloc (Tuple.sortDesc X) X ω θPos K I := by
  have hantX : Antitone (X ∘ Tuple.sortDesc X) := Tuple.antitone_sortDesc X
  exact ⟨hantX, existsUnique_passesFrugalityTest_of_antitone_marginalCost hX hω hθPos hK_nonneg
    hshort (fun _ _ hr ↦ hcomo _ _ (hantX hr)),
    fun _ hf ↦ ⟨isMinOn_regionalAllocObj_shortageHolisticAlloc hX hω hθPos hθNeg hf,
      fun _ hy hle ↦ eq_shortageHolisticAlloc_of_regionalAllocObj_le hX hω hθPos hθNeg hf hy
        hle⟩⟩

/-- Under homogeneous shortage weights (`ω i * θPos i = ω j * θPos j`), `Tuple.sortDesc X`
admits a unique frugality cutoff `I` and yields the unique global minimizer. -/
theorem existsUnique_passesFrugalityTest_sortDesc_of_const_weight {n : ℕ} [NeZero n]
    {X ω θPos θNeg : Fin n → ℝ} {K : ℝ} (hX : ∀ i, 0 ≤ X i) (hω : ∀ i, 0 < ω i)
    (hθPos : ∀ i, 0 < θPos i) (hθNeg : ∀ i, 0 < θNeg i) (hK_nonneg : 0 ≤ K)
    (hshort : K ≤ ∑ r : Fin n, X r) (hconst : ∀ i j : Fin n, ω i * θPos i = ω j * θPos j) :
    (∃! I : Fin n, PassesFrugalityTest (Tuple.sortDesc X) X ω θPos K I) ∧
      ∀ I : Fin n, PassesFrugalityTest (Tuple.sortDesc X) X ω θPos K I →
        IsMinOn (regionalAllocObj X ω θPos θNeg) (ODE.massSimplex (Fin n) K)
          (shortageHolisticAlloc (Tuple.sortDesc X) X ω θPos K I) ∧
        ∀ y ∈ ODE.massSimplex (Fin n) K,
          regionalAllocObj X ω θPos θNeg y ≤
            regionalAllocObj X ω θPos θNeg
              (shortageHolisticAlloc (Tuple.sortDesc X) X ω θPos K I) →
          y = shortageHolisticAlloc (Tuple.sortDesc X) X ω θPos K I :=
  (existsUnique_passesFrugalityTest_sortDesc_of_comonotone hX hω hθPos hθNeg hK_nonneg hshort
    fun i j hji ↦ by
      rw [hconst j i]; exact mul_le_mul_of_nonneg_left hji (mul_pos (hω i) (hθPos i)).le).2

end Papers.arxiv_2012_03200
