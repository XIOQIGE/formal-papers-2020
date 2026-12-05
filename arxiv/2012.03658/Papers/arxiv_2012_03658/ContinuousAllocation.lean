module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Schaden, Elisabeth Ullmann,
   "Asymptotic Analysis of Multilevel Best Linear Unbiased Estimators", arXiv:2012.03658,
   https://arxiv.org/abs/2012.03658. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Continuous Optimal Sample Allocation for Multilevel BLUEs

This module formalizes the continuous optimal sample allocation problem for Multilevel Best
Linear Unbiased Estimators ($\mathrm{BLUE}$s) from Schaden and Ullmann (`arXiv:2012.03658`),
proved entirely under standard Lean axioms:

1. **Continuous variance objective and closed-form optimizer**: for a covariance matrix
   $C \in \mathbb{R}^{L \times L}$, group costs $W : \iota \to \mathbb{R}$, group coefficient
   vectors $\beta : \iota \to \mathbb{R}^L$, and budget $p \in \mathbb{R}$, we define
   `continuousSampleVariance` $J(m) = \sum_{k : \beta^k \neq 0} ((\beta^k)^\top C \beta^k) / m_k$
   and `optContinuousSamples`
   $m^*_k = \frac{p}{\sum_j \sqrt{((\beta^j)^\top C \beta^j) W_j}}
   \sqrt{((\beta^k)^\top C \beta^k) / W_k}$.
2. **Sign, budget, variance, and KKT characterization**: for $C \succ 0$, $W_k > 0$, $p > 0$, and
   $\sum_k \beta^k = \alpha \neq 0$, we prove nonnegativity of $m^*$, vanishing on inactive
   groups ($\beta^k = 0$), strict positivity on active groups ($\beta^k \neq 0$), exact budget
   attainment $\sum_k m^*_k W_k = p$, the exact optimal variance
   $J(m^*) = \frac{1}{p} (\sum_k \sqrt{((\beta^k)^\top C \beta^k) W_k})^2$, and explicit
   satisfaction of the Karush--Kuhn--Tucker optimality conditions with Lagrange multiplier
   $\lambda = (\frac{1}{p} \sum_j \sqrt{((\beta^j)^\top C \beta^j) W_j})^2 > 0$ and $\xi_k = 0$.
3. **Global minimality, strict uniqueness, and cost--variance equivalence**: we prove
   $J(m^*) \le J(m)$ for every admissible continuous allocation $m$, strict uniqueness
   $J(m) = J(m^*) \implies m = m^*$ across all $k \in \iota$, and the exact cost--variance
   equivalence $J(m^*) = \varepsilon^2 \iff p = \varepsilon^{-2} (\sum_k \sqrt{((\beta^k)^\top C
   \beta^k) W_k})^2$.
-/

public section

namespace Papers.arxiv_2012_03658

open Finset Matrix
open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] {L : ℕ}

/-- The continuous sample-allocation variance objective
$J(m) = \sum_{k : \beta^k \neq 0} ((\beta^k)^\top C \beta^k) / m_k$ for real sample counts
$m : \iota \to \mathbb{R}$. -/
noncomputable def continuousSampleVariance (C : Matrix (Fin L) (Fin L) ℝ)
    (β : ι → Fin L → ℝ) (m : ι → ℝ) : ℝ :=
  ∑ k, if β k = 0 then 0 else (β k ⬝ᵥ (C *ᵥ β k)) / m k

/-- Definitional expansion of `continuousSampleVariance`. -/
theorem continuousSampleVariance_def (C : Matrix (Fin L) (Fin L) ℝ)
    (β : ι → Fin L → ℝ) (m : ι → ℝ) :
    continuousSampleVariance C β m =
      ∑ k, if β k = 0 then 0 else (β k ⬝ᵥ (C *ᵥ β k)) / m k := by rfl

/-- Evaluation of `continuousSampleVariance`. -/
@[simp, grind =]
theorem continuousSampleVariance_apply (C : Matrix (Fin L) (Fin L) ℝ)
    (β : ι → Fin L → ℝ) (m : ι → ℝ) :
    continuousSampleVariance C β m =
      ∑ k, if β k = 0 then 0 else (β k ⬝ᵥ (C *ᵥ β k)) / m k := by rfl

/-- The optimal continuous sample allocation
$m^*_k = \frac{p}{\sum_j \sqrt{((\beta^j)^\top C \beta^j) W_j}}
\sqrt{((\beta^k)^\top C \beta^k) / W_k}$. -/
noncomputable def optContinuousSamples (C : Matrix (Fin L) (Fin L) ℝ)
    (W : ι → ℝ) (β : ι → Fin L → ℝ) (p : ℝ) (k : ι) : ℝ :=
  (p / ∑ j, Real.sqrt ((β j ⬝ᵥ (C *ᵥ β j)) * W j)) *
    Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) / W k)

/-- Definitional expansion of `optContinuousSamples`. -/
theorem optContinuousSamples_def (C : Matrix (Fin L) (Fin L) ℝ)
    (W : ι → ℝ) (β : ι → Fin L → ℝ) (p : ℝ) :
    optContinuousSamples C W β p = fun k ↦
      (p / ∑ j, Real.sqrt ((β j ⬝ᵥ (C *ᵥ β j)) * W j)) *
        Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) / W k) := by rfl

/-- Evaluation of `optContinuousSamples`. -/
@[simp, grind =]
theorem optContinuousSamples_apply (C : Matrix (Fin L) (Fin L) ℝ)
    (W : ι → ℝ) (β : ι → Fin L → ℝ) (p : ℝ) (k : ι) :
    optContinuousSamples C W β p k =
      (p / ∑ j, Real.sqrt ((β j ⬝ᵥ (C *ᵥ β j)) * W j)) *
        Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) / W k) := by rfl

private lemma quad_nonneg_of_posDef {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    (v : Fin L → ℝ) : 0 ≤ v ⬝ᵥ (C *ᵥ v) := by
  simpa only [star_trivial] using hC.posSemidef.dotProduct_mulVec_nonneg v

private lemma quad_pos_of_posDef {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {v : Fin L → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (C *ᵥ v) := by
  simpa only [star_trivial] using hC.dotProduct_mulVec_pos hv

private lemma sum_sqrt_quad_mul_pos {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {W : ι → ℝ} (hW : ∀ k, 0 < W k) {β : ι → Fin L → ℝ} {α : Fin L → ℝ}
    (hα : α ≠ 0) (hsum : ∑ k, β k = α) :
    0 < ∑ j, Real.sqrt ((β j ⬝ᵥ (C *ᵥ β j)) * W j) := by
  have hex : ∃ k : ι, β k ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (by rw [← hsum]; exact sum_eq_zero fun k _ ↦ h k)
  rcases hex with ⟨k₀, hk₀⟩
  refine sum_pos' (fun j _ ↦ Real.sqrt_nonneg _) ⟨k₀, mem_univ k₀, ?_⟩
  exact Real.sqrt_pos.mpr (mul_pos (quad_pos_of_posDef hC hk₀) (hW k₀))

private lemma sq_sub_sqrt_eq_excess {q m w c : ℝ} (hq : 0 < q) (hm : 0 < m) (hw : 0 < w) :
    (Real.sqrt (q / m) - c * Real.sqrt (m * w)) ^ 2 =
      q / m + c ^ 2 * (m * w) - 2 * c * Real.sqrt (q * w) := by
  have hcross : Real.sqrt (q / m) * Real.sqrt (m * w) = Real.sqrt (q * w) := by
    rw [← Real.sqrt_mul (div_nonneg hq.le hm.le)]
    congr 1
    field_simp [hm.ne']
  rw [sub_sq, Real.sq_sqrt (div_nonneg hq.le hm.le), mul_pow,
    Real.sq_sqrt (mul_nonneg hm.le hw.le)]
  have hmid : 2 * Real.sqrt (q / m) * (c * Real.sqrt (m * w)) =
      2 * c * (Real.sqrt (q / m) * Real.sqrt (m * w)) := by ring
  rw [hmid, hcross]
  ring

/-- Nonnegativity of `optContinuousSamples` for nonnegative budget $p \ge 0$. -/
theorem optContinuousSamples_nonneg (C : Matrix (Fin L) (Fin L) ℝ)
    (W : ι → ℝ) (β : ι → Fin L → ℝ) {p : ℝ} (hp : 0 ≤ p) (k : ι) :
    0 ≤ optContinuousSamples C W β p k := by
  rw [optContinuousSamples_apply]
  refine mul_nonneg (div_nonneg hp (sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- Vanishing of `optContinuousSamples` when $\beta^k = 0$. -/
theorem optContinuousSamples_eq_zero (C : Matrix (Fin L) (Fin L) ℝ)
    (W : ι → ℝ) {β : ι → Fin L → ℝ} (p : ℝ) {k : ι} (hk : β k = 0) :
    optContinuousSamples C W β p k = 0 := by
  simp [optContinuousSamples_apply, hk]

/-- Strict positivity of `optContinuousSamples` on every group with $\beta^k \neq 0$. -/
theorem optContinuousSamples_pos_of_ne_zero {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {W : ι → ℝ} (hW : ∀ k, 0 < W k) {β : ι → Fin L → ℝ} {α : Fin L → ℝ} {p : ℝ}
    (hp : 0 < p) (hα : α ≠ 0) (hsum : ∑ k, β k = α) {k : ι} (hk : β k ≠ 0) :
    0 < optContinuousSamples C W β p k := by
  rw [optContinuousSamples_apply]
  refine mul_pos (div_pos hp (sum_sqrt_quad_mul_pos hC hW hα hsum)) ?_
  exact Real.sqrt_pos.mpr (div_pos (quad_pos_of_posDef hC hk) (hW k))

/-- Exact budget attainment of `optContinuousSamples`: $\sum_k m^*_k W_k = p$. -/
theorem sum_optContinuousSamples_mul_eq {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {W : ι → ℝ} (hW : ∀ k, 0 < W k) {β : ι → Fin L → ℝ} {α : Fin L → ℝ}
    (hα : α ≠ 0) (hsum : ∑ k, β k = α) (p : ℝ) :
    ∑ k, optContinuousSamples C W β p k * W k = p := by
  set S := ∑ j, Real.sqrt ((β j ⬝ᵥ (C *ᵥ β j)) * W j)
  have hSpos : 0 < S := sum_sqrt_quad_mul_pos hC hW hα hsum
  have hterm : ∀ k : ι, optContinuousSamples C W β p k * W k =
      (p / S) * Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) * W k) := by
    intro k
    rw [optContinuousSamples_apply, mul_assoc]
    congr 1
    have hq : 0 ≤ β k ⬝ᵥ (C *ᵥ β k) := quad_nonneg_of_posDef hC (β k)
    have hWk : 0 < W k := hW k
    rw [Real.sqrt_div hq, Real.sqrt_mul hq, div_mul_eq_mul_div,
      mul_div_assoc, Real.div_sqrt]
  simp_rw [hterm]
  rw [← mul_sum, div_mul_cancel₀ _ hSpos.ne']

/-- Exact variance formula at the optimal continuous sample allocation:
$J(m^*) = \frac{1}{p} (\sum_k \sqrt{((\beta^k)^\top C \beta^k) W_k})^2$. -/
theorem continuousSampleVariance_optContinuousSamples {C : Matrix (Fin L) (Fin L) ℝ}
    (hC : C.PosDef) {W : ι → ℝ} (hW : ∀ k, 0 < W k) {β : ι → Fin L → ℝ}
    {α : Fin L → ℝ} {p : ℝ} (hp : 0 < p) (hα : α ≠ 0) (hsum : ∑ k, β k = α) :
    continuousSampleVariance C β (optContinuousSamples C W β p) =
      (1 / p) * (∑ k, Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) * W k)) ^ 2 := by
  set S := ∑ j, Real.sqrt ((β j ⬝ᵥ (C *ᵥ β j)) * W j)
  have hSpos : 0 < S := sum_sqrt_quad_mul_pos hC hW hα hsum
  rw [continuousSampleVariance_apply]
  have hterm : ∀ k : ι, (if β k = 0 then (0 : ℝ) else
      (β k ⬝ᵥ (C *ᵥ β k)) / optContinuousSamples C W β p k) =
      (S / p) * Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) * W k) := by
    intro k
    split_ifs with hk
    · simp [hk]
    · have hq : 0 < β k ⬝ᵥ (C *ᵥ β k) := quad_pos_of_posDef hC hk
      have hWk : 0 < W k := hW k
      rw [optContinuousSamples_apply, Real.sqrt_div hq.le, Real.sqrt_mul hq.le]
      have hsq : Real.sqrt (β k ⬝ᵥ (C *ᵥ β k)) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
      have hsW : Real.sqrt (W k) ≠ 0 := (Real.sqrt_pos.mpr hWk).ne'
      have hsq_sq : Real.sqrt (β k ⬝ᵥ (C *ᵥ β k)) ^ 2 = β k ⬝ᵥ (C *ᵥ β k) :=
        Real.sq_sqrt hq.le
      field_simp [hp.ne', hSpos.ne', hsq, hsW]
      nlinarith [hsq_sq]
  simp_rw [hterm]
  rw [← mul_sum]
  ring

/-- Verification of the Karush--Kuhn--Tucker optimality conditions at
$m^* = \mathrm{optContinuousSamples}$ with Lagrange multiplier
$\lambda = (\frac{1}{p} \sum_j \sqrt{((\beta^j)^\top C \beta^j) W_j})^2 > 0$ and
nonnegativity multipliers $\xi_k = 0$: stationarity
$-((\beta^k)^\top C \beta^k) / (m^*_k)^2 + \lambda W_k = 0$ on active groups ($\beta^k \neq 0$),
budget equality $\sum_k m^*_k W_k = p$, primal nonnegativity $0 \le m^*_k$, and vanishing
$m^*_k = 0$ when $\beta^k = 0$. -/
theorem optContinuousSamples_satisfies_KKT
    {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {W : ι → ℝ} (hW : ∀ k, 0 < W k) {β : ι → Fin L → ℝ} {α : Fin L → ℝ} {p : ℝ}
    (hp : 0 < p) (hα : α ≠ 0) (hsum : ∑ k, β k = α) :
    let mStar := optContinuousSamples C W β p
    let lam := ((1 / p) * ∑ j, Real.sqrt ((β j ⬝ᵥ (C *ᵥ β j)) * W j)) ^ 2
    0 < lam ∧
      (∀ k, β k ≠ 0 → -(β k ⬝ᵥ (C *ᵥ β k)) / mStar k ^ 2 + lam * W k = 0) ∧
      ∑ k, mStar k * W k = p ∧
      (∀ k, 0 ≤ mStar k) ∧
      (∀ k, β k = 0 → mStar k = 0) := by
  dsimp only
  set S := ∑ j, Real.sqrt ((β j ⬝ᵥ (C *ᵥ β j)) * W j)
  have hSpos : 0 < S := sum_sqrt_quad_mul_pos hC hW hα hsum
  refine ⟨sq_pos_of_pos (mul_pos (one_div_pos.mpr hp) hSpos), ?_,
    sum_optContinuousSamples_mul_eq hC hW hα hsum p,
    fun k ↦ optContinuousSamples_nonneg C W β hp.le k,
    fun k hk ↦ optContinuousSamples_eq_zero C W p hk⟩
  intro k hk
  have hq : 0 < β k ⬝ᵥ (C *ᵥ β k) := quad_pos_of_posDef hC hk
  have hWk : 0 < W k := hW k
  rw [optContinuousSamples_apply, mul_pow, Real.sq_sqrt (div_nonneg hq.le hWk.le)]
  field_simp [hq.ne', hWk.ne', hp.ne', hSpos.ne']
  ring

/-- Global optimality of `optContinuousSamples`: for any nonnegative sample allocation
$m : \iota \to \mathbb{R}$ positive on active groups ($\beta^k \neq 0$) with total cost
$\sum_k m_k W_k \le p$, $J(m^*) \le J(m)$. -/
theorem continuousSampleVariance_optContinuousSamples_le
    {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {W : ι → ℝ} (hW : ∀ k, 0 < W k) {β : ι → Fin L → ℝ} {α : Fin L → ℝ} {p : ℝ}
    (hp : 0 < p) (hα : α ≠ 0) (hsum : ∑ k, β k = α)
    {m : ι → ℝ} (hm_nonneg : ∀ k, 0 ≤ m k) (hm_pos : ∀ k, β k ≠ 0 → 0 < m k)
    (hm_cost : ∑ k, m k * W k ≤ p) :
    continuousSampleVariance C β (optContinuousSamples C W β p) ≤
      continuousSampleVariance C β m := by
  rw [continuousSampleVariance_optContinuousSamples hC hW hp hα hsum]
  let f : ι → ℝ := fun k ↦ if β k = 0 then 0 else (β k ⬝ᵥ (C *ᵥ β k)) / m k
  let g : ι → ℝ := fun k ↦ m k * W k
  let r : ι → ℝ := fun k ↦ Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) * W k)
  have hf : ∀ k ∈ (univ : Finset ι), 0 ≤ f k := fun k _ ↦ by
    dsimp only [f]
    split_ifs with hk
    · exact le_rfl
    · exact div_nonneg (quad_nonneg_of_posDef hC _) (hm_pos k hk).le
  have hg : ∀ k ∈ (univ : Finset ι), 0 ≤ g k := fun k _ ↦
    mul_nonneg (hm_nonneg k) (hW k).le
  have ht : ∀ k ∈ (univ : Finset ι), r k ^ 2 ≤ f k * g k := fun k _ ↦ by
    dsimp only [r, f, g]
    have hq : 0 ≤ β k ⬝ᵥ (C *ᵥ β k) := quad_nonneg_of_posDef hC _
    rw [Real.sq_sqrt (mul_nonneg hq (hW k).le)]
    split_ifs with hk
    · simp [hk]
    · have hmk : m k ≠ 0 := (hm_pos k hk).ne'
      field_simp [hmk]
      exact le_rfl
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul univ hf hg ht
  have hJnonneg : 0 ≤ continuousSampleVariance C β m := sum_nonneg fun k hk ↦ hf k hk
  have hle : (∑ k, r k) ^ 2 ≤ continuousSampleVariance C β m * p := by
    refine le_trans hcs ?_
    exact mul_le_mul_of_nonneg_left hm_cost hJnonneg
  rw [one_div, inv_mul_le_iff₀ hp]
  linarith

/-- Strict uniqueness of the optimal continuous sample allocation: any admissible allocation $m$
achieving $J(m) = J(m^*)$ must equal `optContinuousSamples` at every index $k \in \iota$
(including groups with $\beta^k = 0$). -/
theorem eq_optContinuousSamples_of_continuousSampleVariance_eq
    {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {W : ι → ℝ} (hW : ∀ k, 0 < W k) {β : ι → Fin L → ℝ} {α : Fin L → ℝ} {p : ℝ}
    (hp : 0 < p) (hα : α ≠ 0) (hsum : ∑ k, β k = α)
    {m : ι → ℝ} (hm_nonneg : ∀ k, 0 ≤ m k) (hm_pos : ∀ k, β k ≠ 0 → 0 < m k)
    (hm_cost : ∑ k, m k * W k ≤ p)
    (heq : continuousSampleVariance C β m =
      continuousSampleVariance C β (optContinuousSamples C W β p)) :
    m = optContinuousSamples C W β p := by
  set S := ∑ j, Real.sqrt ((β j ⬝ᵥ (C *ᵥ β j)) * W j)
  have hSpos : 0 < S := sum_sqrt_quad_mul_pos hC hW hα hsum
  have hJval : continuousSampleVariance C β m = (1 / p) * S ^ 2 := by
    rw [heq, continuousSampleVariance_optContinuousSamples hC hW hp hα hsum]
  let c : ℝ := S / p
  have hcpos : 0 < c := div_pos hSpos hp
  have hterm_nonneg : ∀ k ∈ (univ : Finset ι),
      0 ≤ (if β k = 0 then (0 : ℝ) else (β k ⬝ᵥ (C *ᵥ β k)) / m k) +
        c ^ 2 * (m k * W k) - 2 * c * Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) * W k) := by
    intro k _
    split_ifs with hk
    · simp only [hk, zero_dotProduct, zero_mul, Real.sqrt_zero, mul_zero, zero_add, sub_zero]
      exact mul_nonneg (sq_nonneg c) (mul_nonneg (hm_nonneg k) (hW k).le)
    · rw [← sq_sub_sqrt_eq_excess (quad_pos_of_posDef hC hk) (hm_pos k hk) (hW k)]
      exact sq_nonneg _
  have hsum_nonpos :
      ∑ k : ι, ((if β k = 0 then (0 : ℝ) else (β k ⬝ᵥ (C *ᵥ β k)) / m k) +
        c ^ 2 * (m k * W k) - 2 * c * Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) * W k)) ≤ 0 := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    change continuousSampleVariance C β m + c ^ 2 * (∑ k, m k * W k) - 2 * c * S ≤ 0
    rw [hJval]
    have hcost_mul : c ^ 2 * (∑ k, m k * W k) ≤ c ^ 2 * p :=
      mul_le_mul_of_nonneg_left hm_cost (sq_nonneg c)
    have hzero_val : (1 / p) * S ^ 2 + c ^ 2 * p - 2 * c * S = 0 := by
      dsimp only [c]
      field_simp [hp.ne']
      ring
    linarith
  have hsum_zero :
      ∑ k : ι, ((if β k = 0 then (0 : ℝ) else (β k ⬝ᵥ (C *ᵥ β k)) / m k) +
        c ^ 2 * (m k * W k) - 2 * c * Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) * W k)) = 0 :=
    le_antisymm hsum_nonpos (sum_nonneg hterm_nonneg)
  have hterm_zero : ∀ k : ι,
      (if β k = 0 then (0 : ℝ) else (β k ⬝ᵥ (C *ᵥ β k)) / m k) +
        c ^ 2 * (m k * W k) - 2 * c * Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) * W k) = 0 :=
    fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero k (mem_univ k)
  ext k
  have hk0 := hterm_zero k
  by_cases hβ : β k = 0
  · simp only [hβ, ↓reduceIte, zero_dotProduct, zero_mul, Real.sqrt_zero, mul_zero,
      zero_add, sub_zero] at hk0
    rw [optContinuousSamples_eq_zero C W p hβ]
    rcases mul_eq_zero.mp hk0 with hc2 | hmw
    · exact absurd (sq_eq_zero_iff.mp hc2) hcpos.ne'
    · rcases mul_eq_zero.mp hmw with hmk0 | hWk0
      · exact hmk0
      · exact absurd hWk0 (hW k).ne'
  · simp only [hβ, ↓reduceIte] at hk0
    have hq : 0 < β k ⬝ᵥ (C *ᵥ β k) := quad_pos_of_posDef hC hβ
    have hmk : 0 < m k := hm_pos k hβ
    have hWk : 0 < W k := hW k
    have hsq_eq :
        (Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) / m k) - c * Real.sqrt (m k * W k)) ^ 2 = 0 := by
      rw [sq_sub_sqrt_eq_excess hq hmk hWk, hk0]
    have hlin : Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) / m k) = c * Real.sqrt (m k * W k) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)
    have hsq_both : (β k ⬝ᵥ (C *ᵥ β k)) / m k = c ^ 2 * (m k * W k) := by
      have := congrArg (fun t : ℝ ↦ t ^ 2) hlin
      simpa only [Real.sq_sqrt (div_nonneg hq.le hmk.le), mul_pow,
        Real.sq_sqrt (mul_nonneg hmk.le hWk.le)] using this
    have hmk_sq : m k ^ 2 = ((p / S) * Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) / W k)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hq.le hWk.le)]
      dsimp only [c] at hsq_both
      field_simp [hmk.ne', hWk.ne', hSpos.ne', hp.ne'] at hsq_both ⊢
      linarith
    have hrhs_nonneg : 0 ≤ (p / S) * Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) / W k) :=
      mul_nonneg (div_nonneg hp.le hSpos.le) (Real.sqrt_nonneg _)
    rw [optContinuousSamples_apply]
    nlinarith [sq_nonneg (m k - (p / S) * Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) / W k))]

/-- Cost-variance equivalence for the optimal continuous sample allocation: for $\varepsilon > 0$
and $p > 0$, $J(m^*) = \varepsilon^2 \iff p = \varepsilon^{-2} (\sum_k \sqrt{((\beta^k)^\top C
\beta^k) W_k})^2$. -/
theorem continuousSampleVariance_optContinuousSamples_eq_sq_iff
    {C : Matrix (Fin L) (Fin L) ℝ} (hC : C.PosDef)
    {W : ι → ℝ} (hW : ∀ k, 0 < W k) {β : ι → Fin L → ℝ} {α : Fin L → ℝ} {p ε : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (hα : α ≠ 0) (hsum : ∑ k, β k = α) :
    continuousSampleVariance C β (optContinuousSamples C W β p) = ε ^ 2 ↔
      p = ε ^ (-2 : ℤ) * (∑ k, Real.sqrt ((β k ⬝ᵥ (C *ᵥ β k)) * W k)) ^ 2 := by
  rw [continuousSampleVariance_optContinuousSamples hC hW hp hα hsum]
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have hzpow : ε ^ (-2 : ℤ) = (ε ^ 2)⁻¹ := by
    rw [_root_.zpow_neg, zpow_two, pow_two]
  rw [hzpow]
  constructor <;> intro h
  · field_simp [hp.ne', hε2] at h ⊢
    linarith
  · field_simp [hp.ne', hε2] at h ⊢
    linarith

end Papers.arxiv_2012_03658
