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
import Mathlib.Topology.Order.Compact

/-!
# Single-Use Resource Stockpiling and Distribution (`arXiv:2012.03200v1`)

This module formalizes and proves the mathematical results for centralized stockpiling and
distribution of single-use pandemic resources (personal protective equipment, PPE) in Pillar II
of Chen, Chong, Feng, and Zhang, *Pandemic Risk Management: Resources Contingency Planning and
Allocation* (`arXiv:2012.03200v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_03200.clampDistribution`: demand-capped distribution schedule
  `j ↦ min (k j) (X j)` eliminating regional PPE oversupply.

## Main results

* `Papers.arxiv_2012_03200.singleUseStorage_succ_eq_sub_min`,
  `Papers.arxiv_2012_03200.singleUseStorage_eq_sum`,
  `Papers.arxiv_2012_03200.simplifiedSingleUseStorage_eq_sum`: net-consumption recursion and
  closed-form telescoping representations of centralized PPE storage.
* `Papers.arxiv_2012_03200.singleUseStockpileObj_sub_simplified_clampDistribution`,
  `Papers.arxiv_2012_03200.not_isMinOn_singleUseStockpileObj_of_oversupply`,
  `Papers.arxiv_2012_03200.isMinOn_singleUseStockpileObj_iff_simplified`: exact objective
  reduction under demand clamping, strict sub-optimality of oversupply schedules, and full
  equivalence of global minimizers with the simplified demand-capped problem.
* `Papers.arxiv_2012_03200.convex_simplifiedSingleUseFeasibleSet`,
  `Papers.arxiv_2012_03200.convexOn_simplifiedSingleUseObj`,
  `Papers.arxiv_2012_03200.exists_isMinOn_simplifiedSingleUseObj`,
  `Papers.arxiv_2012_03200.exists_isMinOn_singleUseStockpileObj`: convexity and global
  attainment of optimal initial stockpile and distribution plans.
* `Papers.arxiv_2012_03200.isMinOn_exactDemand_of_zero_possessionCost`,
  `Papers.arxiv_2012_03200.eq_demand_of_isMinOn_zero_possessionCost`: optimality and uniqueness
  of exact demand matching (`k = X`) when possession and initial acquisition costs vanish.

## Source correspondence

* Pillar II, single-use resources (`jri-manuscript.tex:519-562`): centralized storage recursion
  (`L520`), original optimization model (`L550-553`), zero-possession-cost exact demand matching
  (`L555`), sub-optimality of oversupply and simplified convex reformulation (`L557-561`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03200

open scoped BigOperators

/-- One-step centralized storage identity expressing unused regional oversupply return as net
consumption `min (k j) (X j)` up to actual demand. -/
theorem singleUseStorage_succ_eq_sub_min {m : ℕ} (K₀ a : ℝ) (X k : Fin m → ℝ) (j : Fin m) :
    singleUseStorage K₀ a X k j.succ =
      singleUseStorage K₀ a X k j.castSucc + a - min (k j) (X j) := by
  rw [singleUseStorage_succ]
  rcases le_total (k j) (X j) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h]; ring
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]; ring

private theorem filter_lt_succ_eq_insert {m : ℕ} (j : Fin m) :
    Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (j.succ : ℕ)) =
      insert j (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (j : ℕ))) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Finset.mem_insert,
    Fin.ext_iff]
  omega

/-- Closed-form telescoping expression for the centralized single-use storage trajectory at step
`t : Fin (m + 1)`. -/
theorem singleUseStorage_eq_sum {m : ℕ} (K₀ a : ℝ) (X k : Fin m → ℝ) (t : Fin (m + 1)) :
    singleUseStorage K₀ a X k t =
      K₀ + (t : ℕ) * a -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (t : ℕ)), min (k j) (X j) := by
  induction t using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [singleUseStorage_succ_eq_sub_min, ih, filter_lt_succ_eq_insert, Finset.sum_insert]
    · simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
    · simp

/-- Closed-form telescoping expression for the simplified linear centralized single-use storage
trajectory at step `t : Fin (m + 1)`. -/
theorem simplifiedSingleUseStorage_eq_sum {m : ℕ} (K₀ a : ℝ) (k : Fin m → ℝ) (t : Fin (m + 1)) :
    simplifiedSingleUseStorage K₀ a k t =
      K₀ + (t : ℕ) * a -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (t : ℕ)), k j := by
  induction t using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [simplifiedSingleUseStorage_succ, ih, filter_lt_succ_eq_insert, Finset.sum_insert]
    · simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
    · simp

/-- Demand-capped distribution schedule `j ↦ min (k j) (X j)` truncating any planned regional
distribution above projected PPE demand `X j`. -/
def clampDistribution {m : ℕ} (X k : Fin m → ℝ) (j : Fin m) : ℝ :=
  min (k j) (X j)

/-- Pointwise evaluation of `clampDistribution`. -/
@[simp]
theorem clampDistribution_apply {m : ℕ} (X k : Fin m → ℝ) (j : Fin m) :
    clampDistribution X k j = min (k j) (X j) := by rfl

/-- Unapplied definition of `clampDistribution`. -/
theorem clampDistribution_def {m : ℕ} (X k : Fin m → ℝ) :
    clampDistribution X k = fun j ↦ min (k j) (X j) := by rfl

/-- When no period exceeds demand (`∀ j, k j ≤ X j`), the original and simplified centralized
storage trajectories coincide at every time step. -/
theorem singleUseStorage_eq_simplified_of_le {m : ℕ} {K₀ a : ℝ} {X k : Fin m → ℝ}
    (hk : ∀ j : Fin m, k j ≤ X j) (t : Fin (m + 1)) :
    singleUseStorage K₀ a X k t = simplifiedSingleUseStorage K₀ a k t := by
  rw [singleUseStorage_eq_sum, simplifiedSingleUseStorage_eq_sum]
  exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ min_eq_left (hk j))

/-- When no period exceeds demand (`∀ j, k j ≤ X j`), the original and simplified single-use
stockpiling objective functions coincide. -/
theorem singleUseStockpileObj_eq_simplified_of_le {m : ℕ}
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ K₀ : ℝ) {k : Fin m → ℝ}
    (hk : ∀ j : Fin m, k j ≤ X j) :
    singleUseStockpileObj X ω θPos θNeg c a c₀ (K₀, k) =
      simplifiedSingleUseObj X ω θPos c a c₀ (K₀, k) := by
  rw [singleUseStockpileObj_apply, simplifiedSingleUseObj_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [imbalanceCost_apply, singleUseStorage_eq_simplified_of_le hk j.succ,
    max_eq_left (sub_nonneg.mpr (hk j)), max_eq_right (sub_nonpos.mpr (hk j))]
  ring

/-- Every plan in the simplified demand-capped single-use feasible set is feasible for the
original single-use stockpiling and distribution problem. -/
theorem simplifiedSingleUseFeasibleSet_subset_singleUseFeasibleSet {m : ℕ} (a : ℝ)
    (X : Fin m → ℝ) :
    simplifiedSingleUseFeasibleSet a X ⊆ singleUseFeasibleSet a X := by
  intro p hp
  rw [mem_simplifiedSingleUseFeasibleSet_iff] at hp
  refine mem_singleUseFeasibleSet_iff.mpr ⟨hp.1, fun j ↦ (hp.2.1 j).1, fun j ↦ ?_⟩
  rw [singleUseStorage_eq_simplified_of_le (fun i ↦ (hp.2.1 i).2) j.succ]; exact hp.2.2 j

/-- Clamping a distribution schedule at demand leaves the original centralized storage trajectory
unchanged at every step. -/
@[simp]
theorem singleUseStorage_clampDistribution {m : ℕ} (K₀ a : ℝ) (X k : Fin m → ℝ)
    (t : Fin (m + 1)) :
    singleUseStorage K₀ a X (clampDistribution X k) t = singleUseStorage K₀ a X k t := by
  rw [singleUseStorage_eq_sum, singleUseStorage_eq_sum]
  refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [clampDistribution_apply, min_assoc, min_self]

/-- Evaluating the simplified linear storage trajectory on the demand-capped schedule reproduces
the original centralized storage trajectory at every step. -/
@[simp]
theorem simplifiedSingleUseStorage_clampDistribution {m : ℕ} (K₀ a : ℝ) (X k : Fin m → ℝ)
    (t : Fin (m + 1)) :
    simplifiedSingleUseStorage K₀ a (clampDistribution X k) t =
      singleUseStorage K₀ a X k t := by
  rw [simplifiedSingleUseStorage_eq_sum, singleUseStorage_eq_sum]; rfl

/-- Clamping any feasible single-use plan `(K₀, k)` at non-negative demand `X` yields a feasible
plan for the simplified demand-capped problem. -/
theorem clampDistribution_mem_simplifiedSingleUseFeasibleSet {m : ℕ} {a K₀ : ℝ}
    {X k : Fin m → ℝ} (hp : (K₀, k) ∈ singleUseFeasibleSet a X) (hX : ∀ j, 0 ≤ X j) :
    (K₀, clampDistribution X k) ∈ simplifiedSingleUseFeasibleSet a X := by
  rw [mem_singleUseFeasibleSet_iff] at hp
  refine mem_simplifiedSingleUseFeasibleSet_iff.mpr
    ⟨hp.1, fun j ↦ ⟨le_min (hp.2.1 j) (hX j), min_le_right _ _⟩, fun j ↦ ?_⟩
  rw [simplifiedSingleUseStorage_clampDistribution]; exact hp.2.2 j

/-- Exact objective reduction under demand clamping: replacing `k` by `clampDistribution X k`
eliminates the oversupply penalty term by term while preserving shortage and storage costs. -/
theorem singleUseStockpileObj_sub_simplified_clampDistribution {m : ℕ}
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ K₀ : ℝ) (k : Fin m → ℝ) :
    singleUseStockpileObj X ω θPos θNeg c a c₀ (K₀, k) -
        simplifiedSingleUseObj X ω θPos c a c₀ (K₀, clampDistribution X k) =
      ∑ j : Fin m, ω j * (θNeg j / 2 * max (k j - X j) 0 ^ 2) := by
  simp only [singleUseStockpileObj_apply, simplifiedSingleUseObj_apply]
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hshort : max (X j - k j) 0 = X j - min (k j) (X j) := by
    rcases le_total (k j) (X j) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left h]
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right h, sub_self]
  rw [imbalanceCost_apply, simplifiedSingleUseStorage_clampDistribution, clampDistribution_apply,
    hshort]
  ring

/-- Strict sub-optimality of oversupply: when weights `ω j` and oversupply unit penalties
`θNeg j` are strictly positive and demands `X j` are non-negative, no feasible plan with
`X j < k j` on at least one period can minimize `singleUseStockpileObj`. -/
theorem not_isMinOn_singleUseStockpileObj_of_oversupply {m : ℕ}
    {X ω θPos θNeg c : Fin m → ℝ} {a c₀ K₀ : ℝ} {k : Fin m → ℝ}
    (hp : (K₀, k) ∈ singleUseFeasibleSet a X) (hX : ∀ j, 0 ≤ X j)
    (hω : ∀ j, 0 < ω j) (hθNeg : ∀ j, 0 < θNeg j) (hover : ∃ j : Fin m, X j < k j) :
    ¬ IsMinOn (singleUseStockpileObj X ω θPos θNeg c a c₀)
        (singleUseFeasibleSet a X) (K₀, k) := by
  intro hmin
  obtain ⟨j₀, hj₀⟩ := hover
  have hclamp_simpl := clampDistribution_mem_simplifiedSingleUseFeasibleSet hp hX
  have hclamp_feas := simplifiedSingleUseFeasibleSet_subset_singleUseFeasibleSet a X hclamp_simpl
  have hle : singleUseStockpileObj X ω θPos θNeg c a c₀ (K₀, k) ≤
      singleUseStockpileObj X ω θPos θNeg c a c₀ (K₀, clampDistribution X k) := hmin hclamp_feas
  rw [singleUseStockpileObj_eq_simplified_of_le X ω θPos θNeg c a c₀ K₀
    (k := clampDistribution X k)
    (fun j ↦ by rw [clampDistribution_apply]; exact min_le_right _ _)] at hle
  have hdiff := singleUseStockpileObj_sub_simplified_clampDistribution X ω θPos θNeg c a c₀ K₀ k
  have hpos : 0 < ∑ j : Fin m, ω j * (θNeg j / 2 * max (k j - X j) 0 ^ 2) := by
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · have := le_of_lt (hω j); have := le_of_lt (hθNeg j); positivity
    · rw [max_eq_left (sub_nonneg.mpr (le_of_lt hj₀))]
      have hsub : 0 < k j₀ - X j₀ := sub_pos.mpr hj₀
      have := hω j₀; have := hθNeg j₀; positivity
  linarith

/-- Any global minimizer of the simplified convex single-use problem is also a global minimizer
of the original single-use stockpiling and distribution problem under non-negative weights. -/
theorem isMinOn_singleUseStockpileObj_of_simplified {m : ℕ}
    {X ω θPos θNeg c : Fin m → ℝ} {a c₀ : ℝ} {p : ℝ × (Fin m → ℝ)}
    (hX : ∀ j, 0 ≤ X j) (hω : ∀ j, 0 ≤ ω j) (hθNeg : ∀ j, 0 ≤ θNeg j)
    (hp : p ∈ simplifiedSingleUseFeasibleSet a X)
    (hmin : IsMinOn (simplifiedSingleUseObj X ω θPos c a c₀)
      (simplifiedSingleUseFeasibleSet a X) p) :
    IsMinOn (singleUseStockpileObj X ω θPos θNeg c a c₀) (singleUseFeasibleSet a X) p := by
  intro q hq
  have hp_le (j : Fin m) : p.2 j ≤ X j := ((mem_simplifiedSingleUseFeasibleSet_iff.mp hp).2.1 j).2
  have hstep1 : simplifiedSingleUseObj X ω θPos c a c₀ p ≤
      simplifiedSingleUseObj X ω θPos c a c₀ (q.1, clampDistribution X q.2) :=
    hmin (clampDistribution_mem_simplifiedSingleUseFeasibleSet hq hX)
  have hdiff := singleUseStockpileObj_sub_simplified_clampDistribution
    X ω θPos θNeg c a c₀ q.1 q.2
  have hpen_nn : 0 ≤ ∑ j : Fin m, ω j * (θNeg j / 2 * max (q.2 j - X j) 0 ^ 2) :=
    Finset.sum_nonneg fun j _ ↦ by have := hω j; have := hθNeg j; positivity
  have h_eq := singleUseStockpileObj_eq_simplified_of_le X ω θPos θNeg c a c₀ p.1 hp_le
  change singleUseStockpileObj X ω θPos θNeg c a c₀ (p.1, p.2) ≤
    singleUseStockpileObj X ω θPos θNeg c a c₀ (q.1, q.2)
  linarith

/-- Under strictly positive significance weights `ω j` and oversupply penalties `θNeg j`, a plan
`p` is a feasible global minimizer of the original single-use problem if and only if it is a
feasible global minimizer of the simplified demand-capped convex problem. -/
theorem isMinOn_singleUseStockpileObj_iff_simplified {m : ℕ}
    {X ω θPos θNeg c : Fin m → ℝ} {a c₀ : ℝ} (hX : ∀ j, 0 ≤ X j)
    (hω : ∀ j, 0 < ω j) (hθNeg : ∀ j, 0 < θNeg j) (p : ℝ × (Fin m → ℝ)) :
    (p ∈ singleUseFeasibleSet a X ∧
        IsMinOn (singleUseStockpileObj X ω θPos θNeg c a c₀) (singleUseFeasibleSet a X) p) ↔
      (p ∈ simplifiedSingleUseFeasibleSet a X ∧
        IsMinOn (simplifiedSingleUseObj X ω θPos c a c₀)
          (simplifiedSingleUseFeasibleSet a X) p) := by
  constructor
  · rintro ⟨hp, hmin⟩
    have hp_le : ∀ j, p.2 j ≤ X j := fun j ↦ by
      by_contra hlt
      exact not_isMinOn_singleUseStockpileObj_of_oversupply (K₀ := p.1) (k := p.2)
        hp hX hω hθNeg ⟨j, lt_of_not_ge hlt⟩ hmin
    have hp_simpl : p ∈ simplifiedSingleUseFeasibleSet a X := by
      rw [mem_singleUseFeasibleSet_iff] at hp
      refine mem_simplifiedSingleUseFeasibleSet_iff.mpr
        ⟨hp.1, fun j ↦ ⟨hp.2.1 j, hp_le j⟩, fun j ↦ ?_⟩
      rw [← singleUseStorage_eq_simplified_of_le hp_le j.succ]; exact hp.2.2 j
    refine ⟨hp_simpl, fun q hq ↦ ?_⟩
    have hq_le : ∀ j, q.2 j ≤ X j :=
      fun j ↦ ((mem_simplifiedSingleUseFeasibleSet_iff.mp hq).2.1 j).2
    have hineq : singleUseStockpileObj X ω θPos θNeg c a c₀ p ≤
        singleUseStockpileObj X ω θPos θNeg c a c₀ q :=
      hmin (simplifiedSingleUseFeasibleSet_subset_singleUseFeasibleSet a X hq)
    have hp_eq := singleUseStockpileObj_eq_simplified_of_le X ω θPos θNeg c a c₀ p.1 hp_le
    have hq_eq := singleUseStockpileObj_eq_simplified_of_le X ω θPos θNeg c a c₀ q.1 hq_le
    change simplifiedSingleUseObj X ω θPos c a c₀ (p.1, p.2) ≤
      simplifiedSingleUseObj X ω θPos c a c₀ (q.1, q.2)
    linarith
  · rintro ⟨hp, hmin⟩
    exact ⟨simplifiedSingleUseFeasibleSet_subset_singleUseFeasibleSet a X hp,
      isMinOn_singleUseStockpileObj_of_simplified hX (fun j ↦ le_of_lt (hω j))
        (fun j ↦ le_of_lt (hθNeg j)) hp hmin⟩

private theorem simplifiedSingleUseStorage_affine_combo {m : ℕ} (a : ℝ)
    (p q : ℝ × (Fin m → ℝ)) {u v : ℝ} (huv : u + v = 1) (t : Fin (m + 1)) :
    simplifiedSingleUseStorage (u • p + v • q).1 a (u • p + v • q).2 t =
      u * simplifiedSingleUseStorage p.1 a p.2 t +
        v * simplifiedSingleUseStorage q.1 a q.2 t := by
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    simplifiedSingleUseStorage_eq_sum, Pi.add_apply, Pi.smul_apply]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hv_eq : v = 1 - u := by linarith
  subst hv_eq; ring

/-- The feasible set `simplifiedSingleUseFeasibleSet a X` of the demand-capped single-use
stockpiling problem is convex. -/
theorem convex_simplifiedSingleUseFeasibleSet {m : ℕ} (a : ℝ) (X : Fin m → ℝ) :
    Convex ℝ (simplifiedSingleUseFeasibleSet a X) := by
  intro p hp q hq u v hu hv huv
  rw [mem_simplifiedSingleUseFeasibleSet_iff] at hp hq ⊢
  refine ⟨?_, fun j ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    exact add_nonneg (mul_nonneg hu hp.1) (mul_nonneg hv hq.1)
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hu (hp.2.1 j).1) (mul_nonneg hv (hq.2.1 j).1)
  · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc u * p.2 j + v * q.2 j
      _ ≤ u * X j + v * X j := add_le_add (mul_le_mul_of_nonneg_left (hp.2.1 j).2 hu)
          (mul_le_mul_of_nonneg_left (hq.2.1 j).2 hv)
      _ = X j := by linear_combination X j * huv
  · rw [simplifiedSingleUseStorage_affine_combo a p q huv j.succ]
    exact add_nonneg (mul_nonneg hu (hp.2.2 j)) (mul_nonneg hv (hq.2.2 j))

/-- Under non-negative weights `ω j ≥ 0` and shortage penalty coefficients `θPos j ≥ 0`, the
simplified single-use objective `simplifiedSingleUseObj` is convex on the entire ambient space
(and in particular on `simplifiedSingleUseFeasibleSet a X`). -/
theorem convexOn_simplifiedSingleUseObj {m : ℕ} {X ω θPos c : Fin m → ℝ}
    (hω : ∀ j, 0 ≤ ω j) (hθPos : ∀ j, 0 ≤ θPos j) (a c₀ : ℝ) :
    ConvexOn ℝ Set.univ (simplifiedSingleUseObj X ω θPos c a c₀) := by
  refine ⟨convex_univ, fun p _ q _ u v hu hv huv ↦ ?_⟩
  simp only [simplifiedSingleUseObj_apply, smul_eq_mul]
  have hsum : ∑ j : Fin m,
      ω j * (θPos j / 2 * (X j - (u • p + v • q).2 j) ^ 2 +
        c j * simplifiedSingleUseStorage (u • p + v • q).1 a (u • p + v • q).2 j.succ) ≤
      ∑ j : Fin m, (u * (ω j * (θPos j / 2 * (X j - p.2 j) ^ 2 +
          c j * simplifiedSingleUseStorage p.1 a p.2 j.succ)) +
        v * (ω j * (θPos j / 2 * (X j - q.2 j) ^ 2 +
          c j * simplifiedSingleUseStorage q.1 a q.2 j.succ))) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [simplifiedSingleUseStorage_affine_combo a p q huv j.succ]
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hdiff :
        u * (ω j * (θPos j / 2 * (X j - p.2 j) ^ 2 +
            c j * simplifiedSingleUseStorage p.1 a p.2 j.succ)) +
          v * (ω j * (θPos j / 2 * (X j - q.2 j) ^ 2 +
            c j * simplifiedSingleUseStorage q.1 a q.2 j.succ)) -
          ω j * (θPos j / 2 * (X j - (u * p.2 j + v * q.2 j)) ^ 2 +
            c j * (u * simplifiedSingleUseStorage p.1 a p.2 j.succ +
              v * simplifiedSingleUseStorage q.1 a q.2 j.succ)) =
          ω j * (θPos j / 2) * (u * v * (p.2 j - q.2 j) ^ 2) := by
      have hv_eq : v = 1 - u := by linarith
      subst hv_eq; ring
    have hnn : 0 ≤ ω j * (θPos j / 2) * (u * v * (p.2 j - q.2 j) ^ 2) := by
      have := hω j; have := hθPos j; positivity
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hc0 : c₀ * (u • p + v • q).1 = u * (c₀ * p.1) + v * (c₀ * q.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
  rw [hc0]; linarith

/-- Convexity of the simplified single-use objective `simplifiedSingleUseObj` on its convex
feasible set `simplifiedSingleUseFeasibleSet a X`. -/
theorem convexOn_simplifiedSingleUseFeasibleSet_simplifiedSingleUseObj {m : ℕ}
    {X ω θPos c : Fin m → ℝ} (hω : ∀ j, 0 ≤ ω j) (hθPos : ∀ j, 0 ≤ θPos j) (a c₀ : ℝ) :
    ConvexOn ℝ (simplifiedSingleUseFeasibleSet a X)
      (simplifiedSingleUseObj X ω θPos c a c₀) :=
  (convexOn_simplifiedSingleUseObj hω hθPos a c₀).subset (Set.subset_univ _)
    (convex_simplifiedSingleUseFeasibleSet a X)

/-- Global existence of an optimal initial stockpile and distribution plan for the simplified
convex single-use PPE optimization problem under non-negative emergency production rate, demands,
and cost parameters. -/
theorem exists_isMinOn_simplifiedSingleUseObj {m : ℕ} {X ω θPos c : Fin m → ℝ} {a c₀ : ℝ}
    (ha : 0 ≤ a) (hX : ∀ j, 0 ≤ X j) (hω : ∀ j, 0 ≤ ω j)
    (hc : ∀ j, 0 ≤ c j) (hc₀ : 0 ≤ c₀) :
    ∃ p ∈ simplifiedSingleUseFeasibleSet a X,
      IsMinOn (simplifiedSingleUseObj X ω θPos c a c₀)
        (simplifiedSingleUseFeasibleSet a X) p := by
  let B : ℝ := ∑ j : Fin m, X j
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hX j
  let box : Set (ℝ × (Fin m → ℝ)) :=
    Set.Icc 0 B ×ˢ Set.pi Set.univ (fun j : Fin m ↦ Set.Icc 0 (X j))
  let storOk : Set (ℝ × (Fin m → ℝ)) :=
    ⋂ j : Fin m, {p : ℝ × (Fin m → ℝ) | 0 ≤ simplifiedSingleUseStorage p.1 a p.2 j.succ}
  let C : Set (ℝ × (Fin m → ℝ)) := box ∩ storOk
  have hC_sub : C ⊆ simplifiedSingleUseFeasibleSet a X := by
    rintro p ⟨⟨hp1, hp2⟩, hstor⟩
    exact mem_simplifiedSingleUseFeasibleSet_iff.mpr
      ⟨hp1.1, fun j ↦ hp2 j (Set.mem_univ j), Set.mem_iInter.mp hstor⟩
  have hstor_cont (j : Fin m) :
      Continuous (fun p : ℝ × (Fin m → ℝ) ↦ simplifiedSingleUseStorage p.1 a p.2 j.succ) := by
    simp only [simplifiedSingleUseStorage_eq_sum]; fun_prop
  have hC_compact : IsCompact C :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)).inter_right
      (isClosed_iInter fun j ↦ isClosed_le continuous_const (hstor_cont j))
  have hC_nonempty : C.Nonempty := by
    refine ⟨(B, X), ⟨⟨⟨hB_nn, le_rfl⟩, fun j _ ↦ ⟨hX j, le_rfl⟩⟩, Set.mem_iInter.mpr fun j ↦ ?_⟩⟩
    change 0 ≤ simplifiedSingleUseStorage B a X j.succ
    rw [simplifiedSingleUseStorage_eq_sum]
    have hle : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (j.succ : ℕ)), X i ≤ B :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ hX i
    have hmul : 0 ≤ ((j.succ : ℕ) : ℝ) * a := by positivity
    linarith
  have hobj_cont : Continuous (simplifiedSingleUseObj X ω θPos c a c₀) := by
    have heq : simplifiedSingleUseObj X ω θPos c a c₀ = fun p ↦
        (∑ j : Fin m, ω j * (θPos j / 2 * (X j - p.2 j) ^ 2 +
          c j * simplifiedSingleUseStorage p.1 a p.2 j.succ)) + c₀ * p.1 := by
      ext p; exact simplifiedSingleUseObj_apply X ω θPos c a c₀ p
    rw [heq]; fun_prop
  obtain ⟨p, hpC, hp_min⟩ := hC_compact.exists_isMinOn hC_nonempty hobj_cont.continuousOn
  refine ⟨p, hC_sub hpC, fun q hq ↦ ?_⟩
  rw [mem_simplifiedSingleUseFeasibleSet_iff] at hq
  let q' : ℝ × (Fin m → ℝ) := (min q.1 B, q.2)
  have hq'_C : q' ∈ C := by
    refine ⟨⟨⟨le_min hq.1 hB_nn, min_le_right _ _⟩, fun j _ ↦ hq.2.1 j⟩,
      Set.mem_iInter.mpr fun j ↦ ?_⟩
    change 0 ≤ simplifiedSingleUseStorage (min q.1 B) a q.2 j.succ
    rcases le_total q.1 B with hle | hge
    · rw [min_eq_left hle]; exact hq.2.2 j
    · rw [min_eq_right hge, simplifiedSingleUseStorage_eq_sum]
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) < (j.succ : ℕ)), q.2 i ≤
          ∑ i : Fin m, q.2 i := Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hq.2.1 i).1
      have h2 : ∑ i : Fin m, q.2 i ≤ B := Finset.sum_le_sum fun i _ ↦ (hq.2.1 i).2
      have h3 : 0 ≤ ((j.succ : ℕ) : ℝ) * a := by positivity
      linarith
  have hq'_le_q : simplifiedSingleUseObj X ω θPos c a c₀ q' ≤
      simplifiedSingleUseObj X ω θPos c a c₀ q := by
    rw [simplifiedSingleUseObj_apply, simplifiedSingleUseObj_apply]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hc₀)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (hc j)))
      (hω j)
    simp only [q', simplifiedSingleUseStorage_eq_sum]; linarith [min_le_left q.1 B]
  exact (hp_min hq'_C).trans hq'_le_q

/-- Global existence of an optimal initial stockpile and distribution schedule for the original
single-use PPE optimization problem under non-negative emergency production rate, demands, and
cost parameters. -/
theorem exists_isMinOn_singleUseStockpileObj {m : ℕ} {X ω θPos θNeg c : Fin m → ℝ} {a c₀ : ℝ}
    (ha : 0 ≤ a) (hX : ∀ j, 0 ≤ X j) (hω : ∀ j, 0 ≤ ω j)
    (hθNeg : ∀ j, 0 ≤ θNeg j) (hc : ∀ j, 0 ≤ c j) (hc₀ : 0 ≤ c₀) :
    ∃ p ∈ singleUseFeasibleSet a X,
      IsMinOn (singleUseStockpileObj X ω θPos θNeg c a c₀) (singleUseFeasibleSet a X) p := by
  obtain ⟨p, hp, hmin⟩ := exists_isMinOn_simplifiedSingleUseObj ha hX hω hc hc₀
  exact ⟨p, simplifiedSingleUseFeasibleSet_subset_singleUseFeasibleSet a X hp,
    isMinOn_singleUseStockpileObj_of_simplified hX hω hθNeg hp hmin⟩

/-- Under zero possession and initial stockpile acquisition costs (`c = 0`, `c₀ = 0`), matching
projected demand exactly (`k = X`) with any initial stockpile `K₀ ≥ 0` covering cumulative net
demand achieves zero total cost and is globally optimal. -/
theorem isMinOn_exactDemand_of_zero_possessionCost {m : ℕ}
    {X ω θPos θNeg : Fin m → ℝ} {a K₀ : ℝ}
    (hX : ∀ j, 0 ≤ X j) (hω : ∀ j, 0 ≤ ω j)
    (hθPos : ∀ j, 0 ≤ θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) (hK₀ : 0 ≤ K₀)
    (hcap : ∀ t : Fin (m + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (t : ℕ)), X j ≤ K₀ + (t : ℕ) * a) :
    (K₀, X) ∈ simplifiedSingleUseFeasibleSet a X ∧
      singleUseStockpileObj X ω θPos θNeg 0 a 0 (K₀, X) = 0 ∧
      IsMinOn (singleUseStockpileObj X ω θPos θNeg 0 a 0) (singleUseFeasibleSet a X) (K₀, X) := by
  have hfeas : (K₀, X) ∈ simplifiedSingleUseFeasibleSet a X := by
    refine mem_simplifiedSingleUseFeasibleSet_iff.mpr ⟨hK₀, fun j ↦ ⟨hX j, le_rfl⟩, fun j ↦ ?_⟩
    rw [simplifiedSingleUseStorage_eq_sum]; linarith [hcap j.succ]
  have hzero : singleUseStockpileObj X ω θPos θNeg 0 a 0 (K₀, X) = 0 := by
    simp [singleUseStockpileObj_apply, imbalanceCost_apply]
  refine ⟨hfeas, hzero, fun q _ ↦ ?_⟩
  change singleUseStockpileObj X ω θPos θNeg 0 a 0 (K₀, X) ≤
    singleUseStockpileObj X ω θPos θNeg 0 a 0 q
  rw [hzero, singleUseStockpileObj_apply]
  simp only [Pi.zero_apply, zero_mul, add_zero]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hω j) (by
    rw [imbalanceCost_apply]; have := hθPos j; have := hθNeg j; positivity)

/-- Uniqueness of the optimal distribution schedule under zero possession cost: when `0 ≤ a`,
demands are non-negative, and weights `ω j`, `θPos j`, `θNeg j` are strictly positive, every
global minimizer of `singleUseStockpileObj X ω θPos θNeg 0 a 0` matches demand (`p.2 = X`). -/
theorem eq_demand_of_isMinOn_zero_possessionCost {m : ℕ}
    {X ω θPos θNeg : Fin m → ℝ} {a : ℝ} {p : ℝ × (Fin m → ℝ)}
    (ha : 0 ≤ a) (hX : ∀ j, 0 ≤ X j)
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 < θNeg j)
    (hmin : IsMinOn (singleUseStockpileObj X ω θPos θNeg 0 a 0) (singleUseFeasibleSet a X) p) :
    p.2 = X := by
  let K₀ : ℝ := ∑ j : Fin m, X j
  have hcap (t : Fin (m + 1)) :
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (t : ℕ)), X j ≤ K₀ + (t : ℕ) * a := by
    have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (t : ℕ)), X j ≤ K₀ :=
      Finset.sum_le_univ_sum_of_nonneg fun j ↦ hX j
    have h2 : 0 ≤ (t : ℕ) * a := by positivity
    linarith
  obtain ⟨hKX_simpl, hKX_zero, -⟩ := isMinOn_exactDemand_of_zero_possessionCost
    hX (fun j ↦ le_of_lt (hω j)) (fun j ↦ le_of_lt (hθPos j)) (fun j ↦ le_of_lt (hθNeg j))
    (Finset.sum_nonneg fun j _ ↦ hX j) hcap
  have hle : singleUseStockpileObj X ω θPos θNeg 0 a 0 p ≤
      singleUseStockpileObj X ω θPos θNeg 0 a 0 (K₀, X) :=
    hmin (simplifiedSingleUseFeasibleSet_subset_singleUseFeasibleSet a X hKX_simpl)
  rw [hKX_zero, singleUseStockpileObj_apply] at hle
  simp only [Pi.zero_apply, zero_mul, add_zero] at hle
  have hterm_nn (j : Fin m) : 0 ≤ ω j * imbalanceCost (θPos j) (θNeg j) (X j) (p.2 j) :=
    mul_nonneg (le_of_lt (hω j)) (by
      rw [imbalanceCost_apply]
      have := le_of_lt (hθPos j); have := le_of_lt (hθNeg j); positivity)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp
    (le_antisymm hle (Finset.sum_nonneg fun j _ ↦ hterm_nn j))
  funext j
  have himb : imbalanceCost (θPos j) (θNeg j) (X j) (p.2 j) = 0 :=
    (mul_eq_zero.mp (hall_zero j (Finset.mem_univ j))).resolve_left (ne_of_gt (hω j))
  rw [imbalanceCost_apply] at himb
  have hpos_nn : 0 ≤ θPos j / 2 * max (X j - p.2 j) 0 ^ 2 := by
    have := le_of_lt (hθPos j); positivity
  have hneg_nn : 0 ≤ θNeg j / 2 * max (p.2 j - X j) 0 ^ 2 := by
    have := le_of_lt (hθNeg j); positivity
  have hm1 : max (X j - p.2 j) 0 = 0 := sq_eq_zero_iff.mp <|
    (mul_eq_zero.mp (by linarith : θPos j / 2 * max (X j - p.2 j) 0 ^ 2 = 0)).resolve_left
      (by linarith [hθPos j])
  have hm2 : max (p.2 j - X j) 0 = 0 := sq_eq_zero_iff.mp <|
    (mul_eq_zero.mp (by linarith : θNeg j / 2 * max (p.2 j - X j) 0 ^ 2 = 0)).resolve_left
      (by linarith [hθNeg j])
  linarith [le_max_left (X j - p.2 j) 0, le_max_left (p.2 j - X j) 0]

end Papers.arxiv_2012_03200
