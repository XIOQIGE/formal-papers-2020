module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Virginia Vassilevska Williams,
   "A Refined Laser Method and Faster Matrix Multiplication", arXiv:2010.05846,
   https://arxiv.org/abs/2010.05846, DOI: https://doi.org/10.46298/theoretics.24.21. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_05846.LaserAppendix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Marginal Optimization Decomposition and Heuristics (Section 5)

This module formalizes Section 5 (`sec:heuristics`) of Alman and Vassilevska Williams
(arXiv:2010.05846), "A Refined Laser Method and Faster Matrix Multiplication", under standard Lean
axioms:
- Fixed-marginal polytopes `marginalPolytope`, compactness, convexity, and constancy of `α_B`.
- Decomposition `laserObj_eq_marginal_decomp` factoring the refined Laser objective into `α_B`,
  Problem 1 (`α_V · √(α_N)`), and Problem 2 (`√(max_{β ∈ D_α} β_N)`).
- Strict concavity of `logAlphaN` and **attainment + uniqueness** of the maximizers of both
  Problem 2 (`existsUnique_max_problem2`) and Problem 1 (`existsUnique_max_problem1`) on any
  nonempty marginal polytope `D_γ`.
- Section 5.2 Heuristics 2 and 4 (`laserObj_eq_unrefined_of_subsingleton_sameMarginals`,
  `sqrt_alphaN_div_maxBetaN_eq_one_iff`, `sqrt_alphaN_div_maxBetaN_lt_one_iff`).
-/

public section

namespace Papers.arxiv_2010_05846

open scoped BigOperators

namespace PPartitionedTensor

variable {F : Type*} [Field F]

/-- The fixed-marginal polytope `D_γ = {α ∈ D | α_X = γ_X, α_Y = γ_Y, α_Z = γ_Z}`
(Section 5 of Alman–Vassilevska Williams). -/
def marginalPolytope (P : PPartitionedTensor F)
    (γX : Fin P.kX → ℝ) (γY : Fin P.kY → ℝ) (γZ : Fin P.kZ → ℝ) :
    Set (Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :=
  {α | P.IsDist α ∧ P.xMarginal α = γX ∧ P.yMarginal α = γY ∧ P.zMarginal α = γZ}

@[simp]
theorem mem_marginalPolytope_iff (P : PPartitionedTensor F)
    (γX : Fin P.kX → ℝ) (γY : Fin P.kY → ℝ) (γZ : Fin P.kZ → ℝ)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    α ∈ P.marginalPolytope γX γY γZ ↔
      P.IsDist α ∧ P.xMarginal α = γX ∧ P.yMarginal α = γY ∧ P.zMarginal α = γZ := by rfl

/-- `P.sameMarginals α` coincides with `P.marginalPolytope (P.xMarginal α) (P.yMarginal α)
(P.zMarginal α)`. -/
theorem sameMarginals_eq_marginalPolytope (P : PPartitionedTensor F)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    P.sameMarginals α = P.marginalPolytope (P.xMarginal α) (P.yMarginal α) (P.zMarginal α) := by
  ext β; simp [marginalPolytope]

/-- Compactness of `P.marginalPolytope γX γY γZ`. -/
theorem isCompact_marginalPolytope (P : PPartitionedTensor F)
    (γX : Fin P.kX → ℝ) (γY : Fin P.kY → ℝ) (γZ : Fin P.kZ → ℝ) :
    IsCompact (P.marginalPolytope γX γY γZ) := by
  have heq : P.marginalPolytope γX γY γZ = {α | P.IsDist α} ∩
      (({α | P.xMarginal α = γX} ∩ {α | P.yMarginal α = γY}) ∩ {α | P.zMarginal α = γZ}) := by
    ext α; simp [marginalPolytope, and_assoc]
  rw [heq]
  exact P.isCompact_distSet.inter_right
    (((isClosed_eq P.continuous_xMarginal continuous_const).inter
      (isClosed_eq P.continuous_yMarginal continuous_const)).inter
      (isClosed_eq P.continuous_zMarginal continuous_const))

/-- Convexity of `P.marginalPolytope γX γY γZ`. -/
theorem convex_marginalPolytope (P : PPartitionedTensor F)
    (γX : Fin P.kX → ℝ) (γY : Fin P.kY → ℝ) (γZ : Fin P.kZ → ℝ) :
    Convex ℝ (P.marginalPolytope γX γY γZ) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨(P.isDist_iff _).mpr
    ⟨fun t ↦ add_nonneg (mul_nonneg ha (hα.1.nonneg t)) (mul_nonneg hb (hβ.1.nonneg t)),
     fun t ht ↦ by simp [hα.1.eq_zero_of_not_mem ht, hβ.1.eq_zero_of_not_mem ht], ?_⟩, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hα.1.sum_support_eq_one, hβ.1.sum_support_eq_one, mul_one, hab]
  · ext i; simp only [xMarginal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hx1 := congrFun hα.2.1 i; have hx2 := congrFun hβ.2.1 i
    simp only [xMarginal_apply] at hx1 hx2; rw [hx1, hx2, ← add_mul, hab, one_mul]
  · ext j; simp only [yMarginal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hy1 := congrFun hα.2.2.1 j; have hy2 := congrFun hβ.2.2.1 j
    simp only [yMarginal_apply] at hy1 hy2; rw [hy1, hy2, ← add_mul, hab, one_mul]
  · ext k; simp only [zMarginal_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hz1 := congrFun hα.2.2.2 k; have hz2 := congrFun hβ.2.2.2 k
    simp only [zMarginal_apply] at hz1 hz2; rw [hz1, hz2, ← add_mul, hab, one_mul]

/-- The block-count entropy factor `α_B` is constant across `P.marginalPolytope γX γY γZ`. -/
theorem alphaB_eq_of_mem_marginalPolytope {P : PPartitionedTensor F}
    {γX : Fin P.kX → ℝ} {γY : Fin P.kY → ℝ} {γZ : Fin P.kZ → ℝ}
    {α β : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ}
    (hα : α ∈ P.marginalPolytope γX γY γZ) (hβ : β ∈ P.marginalPolytope γX γY γZ) :
    P.alphaB α = P.alphaB β := by
  simp only [alphaB_apply, hα.2.1, hα.2.2.1, hα.2.2.2, hβ.2.1, hβ.2.2.1, hβ.2.2.2]

/-- Objective of Problem 1 in Section 5 (`α_V · √(α_N)`). -/
noncomputable def problem1Obj (P : PPartitionedTensor F)
    (V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) : ℝ :=
  P.alphaV V α * Real.sqrt (P.alphaN α)

/-- Objective of the Refined Laser Method (`α_V · α_B · √(α_N / max_{β ∈ D_α} β_N)`). -/
noncomputable def laserObj (P : PPartitionedTensor F)
    (V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) : ℝ :=
  P.alphaV V α * P.alphaB α * Real.sqrt (P.alphaN α / P.maxBetaN α)

@[simp]
theorem laserObj_apply (P : PPartitionedTensor F)
    (V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    P.laserObj V α = P.alphaV V α * P.alphaB α * Real.sqrt (P.alphaN α / P.maxBetaN α) := by rfl

/-- Section 5 factorization of `laserObj` into the marginal factor `α_B`, Problem 1
(`α_V · √(α_N)`), and Problem 2 (`√(max_{β ∈ D_α} β_N)`). -/
theorem laserObj_eq_marginal_decomp (P : PPartitionedTensor F)
    (V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) :
    P.laserObj V α = P.alphaB α * (P.problem1Obj V α / Real.sqrt (P.maxBetaN α)) := by
  dsimp [laserObj, problem1Obj]
  rw [Real.sqrt_div (P.alphaN_pos α).le]; ring

/-- Log-entropy objective `log α_N = ∑_{t ∈ S} (-α(t) log α(t))` (Section 5). -/
noncomputable def logAlphaN (P : PPartitionedTensor F)
    (α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) : ℝ :=
  ∑ t ∈ P.support, Real.negMulLog (α t)

/-- Exponential relation `P.alphaN α = exp (P.logAlphaN α)` for any nonnegative `α`. -/
theorem alphaN_eq_exp_logAlphaN {P : PPartitionedTensor F}
    {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ} (hα : ∀ t ∈ P.support, 0 ≤ α t) :
    P.alphaN α = Real.exp (P.logAlphaN α) := by
  rw [alphaN_apply, logAlphaN, Real.exp_sum]
  exact Finset.prod_congr rfl fun t ht ↦ by
    rw [entTerm_eq_exp_neg_mul_log (hα t ht), Real.negMulLog_eq_neg]

/-- Strict concavity of `P.logAlphaN` on nonnegative vectors supported on `P.support`. -/
theorem strictConcaveOn_logAlphaN (P : PPartitionedTensor F) :
    StrictConcaveOn ℝ
      {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ | (∀ t, 0 ≤ α t) ∧ ∀ t ∉ P.support, α t = 0}
      P.logAlphaN := by
  refine ⟨?_, fun α hα β hβ hne a b ha hb hab ↦ ?_⟩
  · intro α hα β hβ a b ha hb _
    exact ⟨fun t ↦ add_nonneg (mul_nonneg ha (hα.1 t)) (mul_nonneg hb (hβ.1 t)),
      fun t ht ↦ by simp [hα.2 t ht, hβ.2 t ht]⟩
  · have hex : ∃ t₀ ∈ P.support, α t₀ ≠ β t₀ := by
      by_contra hall; push Not at hall
      apply hne; ext t
      by_cases ht : t ∈ P.support
      · exact hall t ht
      · rw [hα.2 t ht, hβ.2 t ht]
    rcases hex with ⟨t₀, ht₀, hne₀⟩
    dsimp [logAlphaN]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun t _ ↦ ?_)
      ⟨t₀, ht₀, Real.strictConcaveOn_negMulLog.2 (hα.1 t₀) (hβ.1 t₀) hne₀ ha hb hab⟩
    exact Real.concaveOn_negMulLog.2 (hα.1 t) (hβ.1 t) ha.le hb.le hab

/-- **Problem 2 Attainment and Uniqueness** (Section 5): on any nonempty fixed-marginal polytope
`D_γ`, `P.alphaN` attains its maximum at a **unique** distribution `β* ∈ D_γ`. -/
theorem existsUnique_max_problem2 {P : PPartitionedTensor F}
    {γX : Fin P.kX → ℝ} {γY : Fin P.kY → ℝ} {γZ : Fin P.kZ → ℝ}
    (hne : (P.marginalPolytope γX γY γZ).Nonempty) :
    ∃! β : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ,
      β ∈ P.marginalPolytope γX γY γZ ∧
      ∀ β' ∈ P.marginalPolytope γX γY γZ, P.alphaN β' ≤ P.alphaN β := by
  obtain ⟨β, hβ_mem, hβ_max⟩ := (P.isCompact_marginalPolytope γX γY γZ).exists_isMaxOn
    hne P.continuous_alphaN.continuousOn
  refine ⟨β, ⟨hβ_mem, fun β' hβ' ↦ hβ_max hβ'⟩, fun β₂ ⟨hβ₂_mem, hβ₂_max⟩ ↦ ?_⟩
  by_contra hdiff
  let mid := (1 / 2 : ℝ) • β₂ + (1 / 2 : ℝ) • β
  have hmid_mem : mid ∈ P.marginalPolytope γX γY γZ :=
    (P.convex_marginalPolytope γX γY γZ) hβ₂_mem hβ_mem (by norm_num) (by norm_num) (by norm_num)
  have hlt_log := P.strictConcaveOn_logAlphaN.2
    ⟨hβ₂_mem.1.nonneg, fun t ht ↦ hβ₂_mem.1.eq_zero_of_not_mem ht⟩
    ⟨hβ_mem.1.nonneg, fun t ht ↦ hβ_mem.1.eq_zero_of_not_mem ht⟩
    hdiff (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  change (1 / 2 : ℝ) * P.logAlphaN β₂ + (1 / 2 : ℝ) * P.logAlphaN β < P.logAlphaN mid at hlt_log
  have heq_N : P.alphaN β₂ = P.alphaN β := le_antisymm (hβ_max hβ₂_mem) (hβ₂_max β hβ_mem)
  have heq_log : P.logAlphaN β₂ = P.logAlphaN β := by
    rw [alphaN_eq_exp_logAlphaN fun t _ ↦ hβ₂_mem.1.nonneg t,
      alphaN_eq_exp_logAlphaN fun t _ ↦ hβ_mem.1.nonneg t] at heq_N
    exact Real.exp_injective heq_N
  have hgt_exp : P.alphaN β < P.alphaN mid := by
    rw [alphaN_eq_exp_logAlphaN fun t _ ↦ hβ_mem.1.nonneg t,
      alphaN_eq_exp_logAlphaN fun t _ ↦ hmid_mem.1.nonneg t]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hmax_mid : P.alphaN mid ≤ P.alphaN β := hβ_max hmid_mem
  linarith

/-- **Problem 1 Attainment and Uniqueness** (Section 5): for any positive valuation `V` on
`P.support` (in particular `V(t) = V_τ(T_t) ≥ 1`), on any nonempty fixed-marginal polytope `D_γ`,
`P.problem1Obj V` attains its maximum at a **unique** distribution `α* ∈ D_γ`. -/
theorem existsUnique_max_problem1 {P : PPartitionedTensor F}
    {V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ}
    (hV : ∀ t ∈ P.support, 0 < V t.1 t.2.1 t.2.2)
    {γX : Fin P.kX → ℝ} {γY : Fin P.kY → ℝ} {γZ : Fin P.kZ → ℝ}
    (hne : (P.marginalPolytope γX γY γZ).Nonempty) :
    ∃! α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ,
      α ∈ P.marginalPolytope γX γY γZ ∧
      ∀ α' ∈ P.marginalPolytope γX γY γZ, P.problem1Obj V α' ≤ P.problem1Obj V α := by
  have hcont_V : ContinuousOn (P.alphaV V) (P.marginalPolytope γX γY γZ) := by
    refine Continuous.continuousOn ?_
    have hfun : P.alphaV V = fun x ↦ ∏ t ∈ P.support, V t.1 t.2.1 t.2.2 ^ x t :=
      funext (P.alphaV_apply V)
    rw [hfun]
    have hprod : ∀ s ⊆ P.support,
        Continuous (fun x : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ ↦
          ∏ t ∈ s, V t.1 t.2.1 t.2.2 ^ x t) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        have hf : Continuous (fun x : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ ↦
            V a.1 a.2.1 a.2.2 ^ x a) := by
          have hrpow : (fun x : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ ↦ V a.1 a.2.1 a.2.2 ^ x a) =
              fun x ↦ Real.exp (Real.log (V a.1 a.2.1 a.2.2) * x a) :=
            funext fun x ↦ Real.rpow_def_of_pos (hV a (hs (Finset.mem_insert_self a s))) (x a)
          rw [hrpow]
          exact Real.continuous_exp.comp
            (continuous_const.mul (continuous_apply a :
              Continuous fun x : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ ↦ x a))
        exact hf.mul (ih fun t ht ↦ hs (Finset.mem_insert_of_mem ht))
    exact hprod P.support Finset.Subset.rfl
  have hcont_p1 : ContinuousOn (P.problem1Obj V) (P.marginalPolytope γX γY γZ) :=
    hcont_V.mul (Real.continuous_sqrt.comp P.continuous_alphaN).continuousOn
  obtain ⟨α, hα_mem, hα_max⟩ :=
    (P.isCompact_marginalPolytope γX γY γZ).exists_isMaxOn hne hcont_p1
  refine ⟨α, ⟨hα_mem, fun α' hα' ↦ hα_max hα'⟩, fun α₂ ⟨hα₂_mem, hα₂_max⟩ ↦ ?_⟩
  by_contra hdiff
  let logP1 (x : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ) : ℝ :=
    (∑ t ∈ P.support, x t * Real.log (V t.1 t.2.1 t.2.2)) + (1 / 2 : ℝ) * P.logAlphaN x
  have hexp_p1 : ∀ x ∈ P.marginalPolytope γX γY γZ, P.problem1Obj V x = Real.exp (logP1 x) := by
    intro x hx
    dsimp [problem1Obj, logP1]
    rw [Real.exp_add, Real.exp_sum]
    have hV_eq : P.alphaV V x = ∏ t ∈ P.support, Real.exp (x t * Real.log (V t.1 t.2.1 t.2.2)) := by
      rw [P.alphaV_apply]
      exact Finset.prod_congr rfl fun t ht ↦ by rw [Real.rpow_def_of_pos (hV t ht), mul_comm]
    have hN_eq : Real.sqrt (P.alphaN x) = Real.exp ((1 / 2 : ℝ) * P.logAlphaN x) := by
      rw [alphaN_eq_exp_logAlphaN fun t _ ↦ hx.1.nonneg t,
        ← Real.exp_half, mul_comm (1 / 2 : ℝ), div_eq_mul_inv, one_div]
    rw [hV_eq, hN_eq]
  let mid := (1 / 2 : ℝ) • α₂ + (1 / 2 : ℝ) • α
  have hmid_mem : mid ∈ P.marginalPolytope γX γY γZ :=
    (P.convex_marginalPolytope γX γY γZ) hα₂_mem hα_mem (by norm_num) (by norm_num) (by norm_num)
  have hlt_N := P.strictConcaveOn_logAlphaN.2
    ⟨hα₂_mem.1.nonneg, fun t ht ↦ hα₂_mem.1.eq_zero_of_not_mem ht⟩
    ⟨hα_mem.1.nonneg, fun t ht ↦ hα_mem.1.eq_zero_of_not_mem ht⟩
    hdiff (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  change (1 / 2 : ℝ) * P.logAlphaN α₂ + (1 / 2 : ℝ) * P.logAlphaN α < P.logAlphaN mid at hlt_N
  have hlin_V : (∑ t ∈ P.support, mid t * Real.log (V t.1 t.2.1 t.2.2)) =
      (1 / 2 : ℝ) * (∑ t ∈ P.support, α₂ t * Real.log (V t.1 t.2.1 t.2.2)) +
      (1 / 2 : ℝ) * (∑ t ∈ P.support, α t * Real.log (V t.1 t.2.1 t.2.2)) := by
    simp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have heq_p1 : P.problem1Obj V α₂ = P.problem1Obj V α :=
    le_antisymm (hα_max hα₂_mem) (hα₂_max α hα_mem)
  have heq_log : logP1 α₂ = logP1 α := by
    rw [hexp_p1 α₂ hα₂_mem, hexp_p1 α hα_mem] at heq_p1
    exact Real.exp_injective heq_p1
  have hgt_log : logP1 α < logP1 mid := by
    dsimp [logP1] at heq_log ⊢
    rw [hlin_V]; linarith
  have hgt_p1 : P.problem1Obj V α < P.problem1Obj V mid := by
    rw [hexp_p1 α hα_mem, hexp_p1 mid hmid_mem]
    exact Real.exp_lt_exp.mpr hgt_log
  have hmax_mid : P.problem1Obj V mid ≤ P.problem1Obj V α := hα_max hmid_mem
  linarith

/-- **Heuristic 2** (Section 5.2): whenever `D_α` is a singleton (`∀ β ∈ D_α, β = α`),
`max_{β ∈ D_α} β_N = α_N` and the refined laser objective equals the unrefined product
`α_V · α_B`. -/
theorem laserObj_eq_unrefined_of_subsingleton_sameMarginals {P : PPartitionedTensor F}
    {V : Fin P.kX → Fin P.kY → Fin P.kZ → ℝ} {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ}
    (hα : P.IsDist α) (huniq : ∀ β ∈ P.sameMarginals α, β = α) :
    P.maxBetaN α = P.alphaN α ∧ P.laserObj V α = P.alphaV V α * P.alphaB α := by
  obtain ⟨β, hβ_mem, hβ_eq⟩ := P.exists_maxBetaN_attained hα
  rw [huniq β hβ_mem] at hβ_eq
  refine ⟨hβ_eq.symm, ?_⟩
  rw [P.laserObj_apply, ← hβ_eq, div_self (P.alphaN_pos α).ne', Real.sqrt_one, mul_one]

/-- **Heuristic 4** (Section 5.2): for any distribution `α`, the refinement penalty factor
`√(α_N / max_{β ∈ D_α} β_N)` equals `1` if and only if `α` itself maximizes `β_N` over `D_α`. -/
theorem sqrt_alphaN_div_maxBetaN_eq_one_iff {P : PPartitionedTensor F}
    {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ} (hα : P.IsDist α) :
    Real.sqrt (P.alphaN α / P.maxBetaN α) = 1 ↔ P.alphaN α = P.maxBetaN α := by
  have hM_pos := P.maxBetaN_pos hα
  constructor
  · intro h
    have hsq := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (div_nonneg (P.alphaN_pos α).le hM_pos.le), one_pow] at hsq
    exact (div_eq_one_iff_eq hM_pos.ne').mp hsq
  · intro h; rw [h, div_self hM_pos.ne', Real.sqrt_one]

/-- Strict penalty characterization (`√(α_N / max_{β ∈ D_α} β_N) < 1 ↔ α_N < max_{β ∈ D_α} β_N`). -/
theorem sqrt_alphaN_div_maxBetaN_lt_one_iff {P : PPartitionedTensor F}
    {α : Fin P.kX × Fin P.kY × Fin P.kZ → ℝ} (hα : P.IsDist α) :
    Real.sqrt (P.alphaN α / P.maxBetaN α) < 1 ↔ P.alphaN α < P.maxBetaN α := by
  have hM_pos := P.maxBetaN_pos hα
  rw [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff (div_nonneg (P.alphaN_pos α).le hM_pos.le),
    div_lt_one hM_pos]

end PPartitionedTensor

end Papers.arxiv_2010_05846
