module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Immanuel Bomze, Markus Gabl, "Uncertainty Preferences in Robust Mixed-Integer Linear Optimization
with Endogenous Uncertainty", arXiv:2011.14875 (SIOPT 2022, DOI: 10.1137/20m1355422),
https://arxiv.org/abs/2011.14875. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Knapsack Problem with Endogenous $\Gamma$-Uncertainty

Formalization of Appendix B of Bomze and Gabl, *Uncertainty Preferences in Robust Mixed-Integer
Linear Optimization with Endogenous Uncertainty* (`arXiv:2011.14875`), covering the knapsack
problem with endogenous Bertsimas--Sim $\Gamma$-uncertainty:

1. **Equality-budget $\Gamma$-uncertainty set and LP duality**: the set
   `gammaUncertaintySet n Γ = {u ∈ [0, 1]^n | ∑ i, u i = Γ}`, its compactness and nonemptiness
   characterization (`0 ≤ Γ ∧ Γ ≤ Fintype.card n`), and exact primal--dual attainment and
   `sSup`/`sInf` strong LP duality for linear maximization and minimization over it.
2. **Deterministic counterpart, predictability, best-case, and maximization Big-$M$**:
   deterministic LP-dual reformulations of the robust knapsack constraint and the upper/lower
   predictability constraints, attainment-based elimination of the inner supremum in the
   best-case resource-consumption constraint, and the maximization-form Big-$M$ optimality
   characterization.
3. **Max-regret McCormick LP relaxation and duality**: exact McCormick linearization of binary
   bilinear products `z_i y_i`, strong LP duality between the continuous McCormick relaxation and
   its compact dual, and the max-regret upper bound.
4. **McCormick linearization of regime--multiplier products**: exact reformulation of
   `w_i = r^s_i μ` using regime-dependent upper bounds `M_i` and `M_max`.
5. **Tight upper bound on optimal dual multipliers $\mu^*$**: nonnegativity of the
   non-$\mu$ dual objective terms, antitonicity of optimal dual prices in the right-hand side `b`,
   the sharp upper bound `μ* ≤ max_j (c_j / a_j)` for all positive `b`, and exact attainment of
   equality on small positive budgets `b` whenever `Γ < Fintype.card n`.
6. **Concrete `Fin 2` witnesses and sharpness checks**: intended-domain instantiation on `Fin 2`
   and counterexamples documenting the necessity of positivity/sign assumptions.

## Main declarations

- `Papers.«arxiv-2011.14875».gammaUncertaintySet`,
  `Papers.«arxiv-2011.14875».isCompact_gammaUncertaintySet`,
  `Papers.«arxiv-2011.14875».gammaUncertaintySet_nonempty_iff`,
  `Papers.«arxiv-2011.14875».exists_gammaUncertaintySet_max_and_dual_eq`,
  `Papers.«arxiv-2011.14875».sSup_gammaUncertaintySet_eq_sInf_dual`,
  `Papers.«arxiv-2011.14875».exists_gammaUncertaintySet_min_and_dual_eq`,
  `Papers.«arxiv-2011.14875».sInf_gammaUncertaintySet_eq_sSup_dual`.
- `Papers.«arxiv-2011.14875».knapsack_robust_feasible_iff_exists_dual`,
  `Papers.«arxiv-2011.14875».knapsack_predictability_upper_iff_exists_dual`,
  `Papers.«arxiv-2011.14875».knapsack_predictability_lower_iff_exists_dual`,
  `Papers.«arxiv-2011.14875».knapsack_bestCase_slack_iff_exists_mem`,
  `Papers.«arxiv-2011.14875».knapsack_max_bigM_iff`,
  `Papers.«arxiv-2011.14875».knapsack_max_bigM_nonneg_iff`,
  `Papers.«arxiv-2011.14875».knapsack_max_bigM_plus_sign_counterexample`.
- `Papers.«arxiv-2011.14875».IsKnapsackBinaryFeasible`,
  `Papers.«arxiv-2011.14875».knapsackMaxRegret`,
  `Papers.«arxiv-2011.14875».IsKnapsackMcCormickLPFeasible`,
  `Papers.«arxiv-2011.14875».IsKnapsackRegretDualFeasible`,
  `Papers.«arxiv-2011.14875».knapsackRegretDualObj`,
  `Papers.«arxiv-2011.14875».IsKnapsackRegretDualOptimal`,
  `Papers.«arxiv-2011.14875».isKnapsackBinaryFeasible_iff_exists_mccormick`,
  `Papers.«arxiv-2011.14875».exists_knapsackMcCormickLP_and_regretDual_optimal`,
  `Papers.«arxiv-2011.14875».sSup_knapsackMcCormickLP_eq_sInf_regretDual`,
  `Papers.«arxiv-2011.14875».thm_maxRegretforKnapsack`.
- `Papers.«arxiv-2011.14875».mccormick_regime_mul_iff`,
  `Papers.«arxiv-2011.14875».sum_mccormick_regime_mul_eq`.
- `Papers.«arxiv-2011.14875».knapsackRegretDual_nonmu_nonneg`,
  `Papers.«arxiv-2011.14875».dual_price_antitone_in_rhs`,
  `Papers.«arxiv-2011.14875».knapsackRegretDual_mu_antitone`,
  `Papers.«arxiv-2011.14875».thm_boundforMu_le`,
  `Papers.«arxiv-2011.14875».thm_boundforMu_tight`,
  `Papers.«arxiv-2011.14875».thm_boundforMu_tight_of_le_card_sub_one`.

## Source correspondence

Corresponds to Appendix B of `SIOPT-final-arXiv.tex`:
- Deterministic counterpart & Big-$M$ discussion: `gammaUncertaintySet`,
  `sSup_gammaUncertaintySet_eq_sInf_dual`, `knapsack_robust_feasible_iff_exists_dual`,
  `knapsack_max_bigM_iff`, `knapsack_max_bigM_nonneg_iff`.
- Theorem 9:
  `isKnapsackBinaryFeasible_iff_exists_mccormick`,
  `sSup_knapsackMcCormickLP_eq_sInf_regretDual`, `thm_maxRegretforKnapsack`.
- Regime--multiplier McCormick linearization: `mccormick_regime_mul_iff`,
  `sum_mccormick_regime_mul_eq`.
- Theorem 10: `knapsackRegretDual_nonmu_nonneg`, `dual_price_antitone_in_rhs`,
  `knapsackRegretDual_mu_antitone`, `thm_boundforMu_le`, `thm_boundforMu_tight`,
  `thm_boundforMu_tight_of_le_card_sub_one`.
- Predictability & best-case subsections: `sInf_gammaUncertaintySet_eq_sSup_dual`,
  `knapsack_predictability_upper_iff_exists_dual`,
  `knapsack_predictability_lower_iff_exists_dual`, `knapsack_bestCase_slack_iff_exists_mem`.

## Formalization Notes

- **Maximization Big-$M$ sign**: in the Big-$M$ discussion for maximizing $c^\top x$, the source
  writes $c^\top x \ge \varphi_j + (1 - r_j^s) M_j$, asks for $M_j$ to be an upper bound on
  $\varphi_{\min} - \varphi_j$, and chooses $M_j = \varphi_j$. With the plus sign, redundancy at
  $r_j^s = 0$ requires $M_j$ to be a *lower* bound on $\varphi_{\min} - \varphi_j$ (e.g.,
  $M_j = -\varphi_j$); equivalently, with the subtracted form
  $c^\top x \ge \varphi_j - (1 - r_j^s) M_j$, $M_j$ is an upper bound on
  $\varphi_j - \varphi_{\min}$ and $M_j = \varphi_j$ is valid whenever $0 \le \varphi_{\min}$ (see
  `knapsack_max_bigM_nonneg_iff` and `knapsack_max_bigM_plus_sign_counterexample`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2011_14875

/-! ### 1. Equality-budget $\Gamma$-uncertainty set and Bertsimas--Sim LP duality -/

section GammaUncertaintySet

/-- The equality-budget $\Gamma$-uncertainty set
`{u : n → ℝ | (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ ∑ i, u i = Γ}` on a finite index set `n`. -/
def gammaUncertaintySet (n : Type*) [Fintype n] (Γ : ℝ) : Set (n → ℝ) :=
  {u | (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ ∑ i, u i = Γ}

lemma gammaUncertaintySet_def (n : Type*) [Fintype n] (Γ : ℝ) :
    gammaUncertaintySet n Γ = {u | (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ ∑ i, u i = Γ} :=
  rfl

variable {n : Type*} [Fintype n]

@[simp, grind =]
lemma mem_gammaUncertaintySet_iff {Γ : ℝ} {u : n → ℝ} :
    u ∈ gammaUncertaintySet n Γ ↔ (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ ∑ i, u i = Γ :=
  Iff.rfl

/-- The equality-budget $\Gamma$-uncertainty set is closed in `n → ℝ`. -/
theorem isClosed_gammaUncertaintySet (Γ : ℝ) : IsClosed (gammaUncertaintySet n Γ) := by
  have hEq : gammaUncertaintySet n Γ =
      (⋂ i : n, {u : n → ℝ | 0 ≤ u i ∧ u i ≤ 1}) ∩ {u : n → ℝ | ∑ i : n, u i = Γ} := by
    ext u; simp
  rw [hEq]
  refine (isClosed_iInter fun i ↦ ?_).inter ?_
  · exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
      continuous_const

/-- The equality-budget $\Gamma$-uncertainty set is compact in `n → ℝ`. -/
theorem isCompact_gammaUncertaintySet (Γ : ℝ) : IsCompact (gammaUncertaintySet n Γ) := by
  have hbox : IsCompact (Set.univ.pi fun _ : n ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset (isClosed_gammaUncertaintySet Γ) fun u hu i _ ↦ hu.1 i

/-- The equality-budget $\Gamma$-uncertainty set `gammaUncertaintySet n Γ` is nonempty if and only
if `0 ≤ Γ` and `Γ ≤ Fintype.card n`. -/
theorem gammaUncertaintySet_nonempty_iff {Γ : ℝ} :
    (gammaUncertaintySet n Γ).Nonempty ↔ 0 ≤ Γ ∧ Γ ≤ Fintype.card n := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨h0, hle⟩ ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [← hu.2]; exact Finset.sum_nonneg fun i _ ↦ (hu.1 i).1
    · rw [← hu.2]
      calc ∑ i : n, u i ≤ ∑ _i : n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hu.1 i).2
        _ = Fintype.card n := by simp
  · by_cases hcard : Fintype.card n = 0
    · have hΓ0 : Γ = 0 := by
        have hcast : (Fintype.card n : ℝ) = 0 := by exact_mod_cast hcard
        linarith
      refine ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [hΓ0]
    · have hpos : (0 : ℝ) < Fintype.card n := by exact_mod_cast Nat.pos_of_ne_zero hcard
      refine ⟨fun _ ↦ Γ / Fintype.card n,
        fun _ ↦ ⟨div_nonneg h0 hpos.le, (div_le_one hpos).mpr hle⟩, ?_⟩
      simp [mul_div_cancel₀ _ hpos.ne']

private lemma gamma_weak_duality {g : n → ℝ} {Γ lam : ℝ} {u δ : n → ℝ}
    (hu : u ∈ gammaUncertaintySet n Γ) (hδ : ∀ i, 0 ≤ δ i) (hcon : ∀ i, g i ≤ δ i + lam) :
    g ⬝ᵥ u ≤ lam * Γ + ∑ i, δ i := by
  calc g ⬝ᵥ u = ∑ i : n, g i * u i := rfl
    _ ≤ ∑ i : n, (δ i + lam) * u i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcon i) (hu.1 i).1
    _ = ∑ i : n, δ i * u i + lam * ∑ i : n, u i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i : n, δ i + lam * Γ := by
        rw [hu.2]
        gcongr with i _
        exact mul_le_of_le_one_right (hδ i) (hu.1 i).2
    _ = lam * Γ + ∑ i : n, δ i := add_comm _ _

private lemma gamma_min_weak_duality {g : n → ℝ} {Γ lam : ℝ} {u δ : n → ℝ}
    (hu : u ∈ gammaUncertaintySet n Γ) (hδ : ∀ i, δ i ≤ 0) (hcon : ∀ i, δ i + lam ≤ g i) :
    lam * Γ + ∑ i, δ i ≤ g ⬝ᵥ u := by
  have h := gamma_weak_duality (g := -g) (lam := -lam) (δ := -δ) hu
    (fun i ↦ neg_nonneg.mpr (hδ i)) (fun i ↦ by simp only [Pi.neg_apply]; linarith [hcon i])
  simp only [neg_dotProduct, Pi.neg_apply, Finset.sum_neg_distrib] at h
  linarith

private noncomputable def gammaDualMatrix (n : Type*) : Matrix n (n ⊕ Unit ⊕ Unit) ℝ :=
  let _ := Classical.decEq n
  Matrix.of fun i col ↦
    match col with
    | .inl j => if i = j then (1 : ℝ) else 0
    | .inr (.inl ()) => 1
    | .inr (.inr ()) => -1

private def gammaDualCost (n : Type*) (Γ : ℝ) : n ⊕ Unit ⊕ Unit → ℝ :=
  Sum.elim (fun _ ↦ (1 : ℝ)) (Sum.elim (fun _ ↦ Γ) (fun _ ↦ -Γ))

private lemma gammaDualMatrix_mulVec (x : n ⊕ Unit ⊕ Unit → ℝ) (i : n) :
    (gammaDualMatrix n *ᵥ x) i =
      x (.inl i) + (x (.inr (.inl ())) - x (.inr (.inr ()))) := by
  classical
  simp only [gammaDualMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_unique, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  ring

private lemma gammaDualMatrix_transpose_mulVec (u : n → ℝ) :
    (∀ i, ((gammaDualMatrix n)ᵀ *ᵥ u) (.inl i) = u i) ∧
      ((gammaDualMatrix n)ᵀ *ᵥ u) (.inr (.inl ())) = ∑ i : n, u i ∧
      ((gammaDualMatrix n)ᵀ *ᵥ u) (.inr (.inr ())) = -(∑ i : n, u i) := by
  classical
  refine ⟨fun i ↦ ?_, ?_, ?_⟩ <;>
    simp [gammaDualMatrix, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

private lemma gammaDualCost_dotProduct (Γ : ℝ) (x : n ⊕ Unit ⊕ Unit → ℝ) :
    gammaDualCost n Γ ⬝ᵥ x =
      (x (.inr (.inl ())) - x (.inr (.inr ()))) * Γ + ∑ i : n, x (.inl i) := by
  simp only [gammaDualCost, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul]
  ring

/-- **Simultaneous primal--dual attainment for linear maximization over `gammaUncertaintySet`**:
whenever `0 ≤ Γ ≤ Fintype.card n`, there exist a primal maximizer `u ∈ gammaUncertaintySet n Γ`
and dual optimal multipliers `(lam, δ)` with `0 ≤ δ`, `g i ≤ δ i + lam`, and
`g ⬝ᵥ u = lam * Γ + ∑ i, δ i`. -/
theorem exists_gammaUncertaintySet_max_and_dual_eq (g : n → ℝ) {Γ : ℝ}
    (h0 : 0 ≤ Γ) (hle : Γ ≤ Fintype.card n) :
    ∃ (u : n → ℝ) (lam : ℝ) (δ : n → ℝ),
      u ∈ gammaUncertaintySet n Γ ∧
      (∀ i, 0 ≤ δ i) ∧
      (∀ i, g i ≤ δ i + lam) ∧
      g ⬝ᵥ u = lam * Γ + ∑ i, δ i := by
  have hP : ∃ x, LinearProgramming.IsIneqPrimalFeasible (gammaDualMatrix n) g x := by
    refine ⟨Sum.elim (fun i ↦ max (g i) 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)), fun i ↦ ?_, ?_⟩
    · rw [gammaDualMatrix_mulVec]; simp
    · rintro (i | (⟨⟩ | ⟨⟩))
      · exact le_max_right _ _
      · exact le_rfl
      · exact le_rfl
  have hD : ∃ u,
      LinearProgramming.IsIneqDualFeasible (gammaDualMatrix n) (gammaDualCost n Γ) u := by
    obtain ⟨u, hu⟩ := gammaUncertaintySet_nonempty_iff.mpr ⟨h0, hle⟩
    refine ⟨u, ?_, fun i ↦ (hu.1 i).1⟩
    obtain ⟨h1, h2, h3⟩ := gammaDualMatrix_transpose_mulVec u
    rintro (i | (⟨⟩ | ⟨⟩))
    · rw [h1 i]; exact (hu.1 i).2
    · rw [h2]; exact hu.2.le
    · rw [h3]; change -(∑ i : n, u i) ≤ -Γ; linarith [hu.2]
  obtain ⟨x, u, hx, hu, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  obtain ⟨ht1, ht2, ht3⟩ := gammaDualMatrix_transpose_mulVec u
  have hu_mem : u ∈ gammaUncertaintySet n Γ := by
    refine ⟨fun i ↦ ⟨hu.isIneqDualFeasible.nonneg i, ?_⟩, ?_⟩
    · have hi := hu.isIneqDualFeasible.le (.inl i); rwa [ht1 i] at hi
    · have hle' := hu.isIneqDualFeasible.le (.inr (.inl ()))
      have hge' := hu.isIneqDualFeasible.le (.inr (.inr ()))
      rw [ht2] at hle'; rw [ht3] at hge'
      change ∑ i : n, u i ≤ Γ at hle'
      change -(∑ i : n, u i) ≤ -Γ at hge'
      linarith
  refine ⟨u, x (.inr (.inl ())) - x (.inr (.inr ())), fun i ↦ x (.inl i), hu_mem,
    fun i ↦ hx.isIneqPrimalFeasible.nonneg (.inl i), fun i ↦ ?_, ?_⟩
  · have hi := hx.isIneqPrimalFeasible.le_mulVec i
    rwa [gammaDualMatrix_mulVec] at hi
  · rw [← gammaDualCost_dotProduct, hEq]

/-- **Bertsimas--Sim LP strong duality (maximization)** over the equality-budget uncertainty set
`gammaUncertaintySet n Γ`: for `0 ≤ Γ ≤ Fintype.card n`, the supremum of `g ⬝ᵥ u` over
`gammaUncertaintySet n Γ` equals the infimum of `lam * Γ + ∑ i, δ i` subject to `0 ≤ δ` and
`g i ≤ δ i + lam`. -/
theorem sSup_gammaUncertaintySet_eq_sInf_dual (g : n → ℝ) {Γ : ℝ}
    (h0 : 0 ≤ Γ) (hle : Γ ≤ Fintype.card n) :
    sSup ((g ⬝ᵥ ·) '' gammaUncertaintySet n Γ) =
      sInf { v : ℝ | ∃ (lam : ℝ) (δ : n → ℝ),
        (∀ i, 0 ≤ δ i) ∧ (∀ i, g i ≤ δ i + lam) ∧ v = lam * Γ + ∑ i, δ i } := by
  obtain ⟨u, lam, δ, hu, hδ, hcon, hEq⟩ :=
    exists_gammaUncertaintySet_max_and_dual_eq g h0 hle
  have hP_greatest : IsGreatest ((g ⬝ᵥ ·) '' gammaUncertaintySet n Γ) (g ⬝ᵥ u) :=
    ⟨⟨u, hu, rfl⟩, fun _ ⟨u', hu', hEq'⟩ ↦
      hEq'.symm.trans_le ((gamma_weak_duality hu' hδ hcon).trans_eq hEq.symm)⟩
  have hD_least : IsLeast { v : ℝ | ∃ (lam' : ℝ) (δ' : n → ℝ),
      (∀ i, 0 ≤ δ' i) ∧ (∀ i, g i ≤ δ' i + lam') ∧ v = lam' * Γ + ∑ i, δ' i }
      (lam * Γ + ∑ i, δ i) :=
    ⟨⟨lam, δ, hδ, hcon, rfl⟩, fun _ ⟨lam', δ', hδ', hcon', hEq'⟩ ↦
      (hEq.symm.trans_le (gamma_weak_duality hu hδ' hcon')).trans_eq hEq'.symm⟩
  rw [hP_greatest.csSup_eq, hD_least.csInf_eq, hEq]

/-- **Simultaneous primal--dual attainment for linear minimization over `gammaUncertaintySet`**:
whenever `0 ≤ Γ ≤ Fintype.card n`, there exist a primal minimizer `u ∈ gammaUncertaintySet n Γ`
and dual optimal multipliers `(lam, δ)` with `δ ≤ 0`, `δ i + lam ≤ g i`, and
`g ⬝ᵥ u = lam * Γ + ∑ i, δ i`. -/
theorem exists_gammaUncertaintySet_min_and_dual_eq (g : n → ℝ) {Γ : ℝ}
    (h0 : 0 ≤ Γ) (hle : Γ ≤ Fintype.card n) :
    ∃ (u : n → ℝ) (lam : ℝ) (δ : n → ℝ),
      u ∈ gammaUncertaintySet n Γ ∧
      (∀ i, δ i ≤ 0) ∧
      (∀ i, δ i + lam ≤ g i) ∧
      g ⬝ᵥ u = lam * Γ + ∑ i, δ i := by
  obtain ⟨u, lam, δ, hu, hδ, hcon, hEq⟩ :=
    exists_gammaUncertaintySet_max_and_dual_eq (-g) h0 hle
  refine ⟨u, -lam, -δ, hu, fun i ↦ neg_nonpos.mpr (hδ i), fun i ↦ ?_, ?_⟩
  · have hi := hcon i
    simp only [Pi.neg_apply] at hi ⊢
    linarith
  · simp only [neg_dotProduct, Pi.neg_apply, Finset.sum_neg_distrib] at hEq ⊢
    linarith

/-- **Bertsimas--Sim LP strong duality (minimization)** over the equality-budget uncertainty set
`gammaUncertaintySet n Γ`: for `0 ≤ Γ ≤ Fintype.card n`, the infimum of `g ⬝ᵥ u` over
`gammaUncertaintySet n Γ` equals the supremum of `lam * Γ + ∑ i, δ i` subject to `δ ≤ 0` and
`δ i + lam ≤ g i`. -/
theorem sInf_gammaUncertaintySet_eq_sSup_dual (g : n → ℝ) {Γ : ℝ}
    (h0 : 0 ≤ Γ) (hle : Γ ≤ Fintype.card n) :
    sInf ((g ⬝ᵥ ·) '' gammaUncertaintySet n Γ) =
      sSup { v : ℝ | ∃ (lam : ℝ) (δ : n → ℝ),
        (∀ i, δ i ≤ 0) ∧ (∀ i, δ i + lam ≤ g i) ∧ v = lam * Γ + ∑ i, δ i } := by
  obtain ⟨u, lam, δ, hu, hδ, hcon, hEq⟩ :=
    exists_gammaUncertaintySet_min_and_dual_eq g h0 hle
  have hP_least : IsLeast ((g ⬝ᵥ ·) '' gammaUncertaintySet n Γ) (g ⬝ᵥ u) :=
    ⟨⟨u, hu, rfl⟩, by
      rintro _ ⟨u', hu', rfl⟩
      exact hEq.trans_le (gamma_min_weak_duality hu' hδ hcon)⟩
  have hD_greatest : IsGreatest { v : ℝ | ∃ (lam' : ℝ) (δ' : n → ℝ),
      (∀ i, δ' i ≤ 0) ∧ (∀ i, δ' i + lam' ≤ g i) ∧ v = lam' * Γ + ∑ i, δ' i }
      (lam * Γ + ∑ i, δ i) :=
    ⟨⟨lam, δ, hδ, hcon, rfl⟩, by
      rintro _ ⟨lam', δ', hδ', hcon', rfl⟩
      exact (gamma_min_weak_duality hu hδ' hcon').trans_eq hEq⟩
  rw [hP_least.csInf_eq, hD_greatest.csSup_eq, hEq]

end GammaUncertaintySet

/-! ### 2. Deterministic counterpart, predictability, best-case, and maximization Big-$M$ -/

section CounterpartPredictabilityBestCase

variable {n : Type*} [Fintype n]

private lemma sum_mul_aBar_mul_eq_dotProduct (aBar x u : n → ℝ) :
    ∑ i : n, u i * aBar i * x i = (fun i ↦ aBar i * x i) ⬝ᵥ u := by
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Deterministic counterpart of the robust knapsack constraint**: for `0 ≤ Γ ≤ Fintype.card n`,
a vector `x` satisfies `a ⬝ᵥ x + ∑ i, u i * aBar i * x i ≤ b` for all
`u ∈ gammaUncertaintySet n Γ` if and only if there exist dual variables `lam : ℝ` and `δ ≥ 0`
satisfying `aBar i * x i ≤ δ i + lam` and `a ⬝ᵥ x + lam * Γ + ∑ i, δ i ≤ b`. -/
theorem knapsack_robust_feasible_iff_exists_dual (a aBar x : n → ℝ) {b Γ : ℝ}
    (h0 : 0 ≤ Γ) (hle : Γ ≤ Fintype.card n) :
    (∀ u ∈ gammaUncertaintySet n Γ, a ⬝ᵥ x + ∑ i, u i * aBar i * x i ≤ b) ↔
      ∃ (lam : ℝ) (δ : n → ℝ),
        (∀ i, 0 ≤ δ i) ∧ (∀ i, aBar i * x i ≤ δ i + lam) ∧
        a ⬝ᵥ x + lam * Γ + ∑ i, δ i ≤ b := by
  refine ⟨fun hrob ↦ ?_, fun ⟨lam, δ, hδ, hcon, hle'⟩ u hu ↦ ?_⟩
  · obtain ⟨u, lam, δ, hu, hδ, hcon, hEq⟩ :=
      exists_gammaUncertaintySet_max_and_dual_eq (fun i ↦ aBar i * x i) h0 hle
    have hbu := hrob u hu
    rw [sum_mul_aBar_mul_eq_dotProduct, hEq] at hbu
    exact ⟨lam, δ, hδ, hcon, by linarith⟩
  · rw [sum_mul_aBar_mul_eq_dotProduct]
    linarith [gamma_weak_duality hu hδ hcon]

/-- **Upper predictability constraint reformulation**: for `0 ≤ Γ ≤ Fintype.card n`,
`a ⬝ᵥ x + sup_{u ∈ U_Γ} ∑ i, u i * aBar i * x i ≤ qBar` holds if and only if there exist
`lam : ℝ` and `δ ≥ 0` with `aBar i * x i ≤ lam + δ i` and `a ⬝ᵥ x + lam * Γ + ∑ i, δ i ≤ qBar`.
-/
theorem knapsack_predictability_upper_iff_exists_dual (a aBar x : n → ℝ) {qBar Γ : ℝ}
    (h0 : 0 ≤ Γ) (hle : Γ ≤ Fintype.card n) :
    a ⬝ᵥ x + sSup ((fun u ↦ ∑ i, u i * aBar i * x i) '' gammaUncertaintySet n Γ) ≤ qBar ↔
      ∃ (lam : ℝ) (δ : n → ℝ),
        (∀ i, 0 ≤ δ i) ∧ (∀ i, aBar i * x i ≤ lam + δ i) ∧
        a ⬝ᵥ x + lam * Γ + ∑ i, δ i ≤ qBar := by
  have hfun : (fun u : n → ℝ ↦ ∑ i, u i * aBar i * x i) = ((fun i ↦ aBar i * x i) ⬝ᵥ ·) :=
    funext fun u ↦ sum_mul_aBar_mul_eq_dotProduct aBar x u
  rw [hfun]
  obtain ⟨u, lam₀, δ₀, hu, hδ₀, hcon₀, hEq⟩ :=
    exists_gammaUncertaintySet_max_and_dual_eq (fun i ↦ aBar i * x i) h0 hle
  have hP_greatest :
      IsGreatest (((fun i ↦ aBar i * x i) ⬝ᵥ ·) '' gammaUncertaintySet n Γ)
        ((fun i ↦ aBar i * x i) ⬝ᵥ u) :=
    ⟨⟨u, hu, rfl⟩,
      by rintro _ ⟨u', hu', rfl⟩; exact (gamma_weak_duality hu' hδ₀ hcon₀).trans_eq hEq.symm⟩
  rw [hP_greatest.csSup_eq]
  refine ⟨fun h ↦ ⟨lam₀, δ₀, hδ₀, fun i ↦ by linarith [hcon₀ i], by linarith⟩,
    fun ⟨lam, δ, hδ, hcon, hle'⟩ ↦ ?_⟩
  have hwd := gamma_weak_duality (g := fun i ↦ aBar i * x i) (lam := lam) (δ := δ) hu hδ
    (fun i ↦ (hcon i).trans_eq (add_comm _ _))
  linarith

/-- **Lower predictability constraint reformulation**: for `0 ≤ Γ ≤ Fintype.card n`,
`qUnder ≤ a ⬝ᵥ x + inf_{u ∈ U_Γ} ∑ i, u i * aBar i * x i` holds if and only if there exist
`lam : ℝ` and `δ ≤ 0` with `lam + δ i ≤ aBar i * x i` and
`qUnder ≤ a ⬝ᵥ x + lam * Γ + ∑ i, δ i`. -/
theorem knapsack_predictability_lower_iff_exists_dual (a aBar x : n → ℝ) {qUnder Γ : ℝ}
    (h0 : 0 ≤ Γ) (hle : Γ ≤ Fintype.card n) :
    qUnder ≤ a ⬝ᵥ x + sInf ((fun u ↦ ∑ i, u i * aBar i * x i) '' gammaUncertaintySet n Γ) ↔
      ∃ (lam : ℝ) (δ : n → ℝ),
        (∀ i, δ i ≤ 0) ∧ (∀ i, lam + δ i ≤ aBar i * x i) ∧
        qUnder ≤ a ⬝ᵥ x + lam * Γ + ∑ i, δ i := by
  have hfun : (fun u : n → ℝ ↦ ∑ i, u i * aBar i * x i) = ((fun i ↦ aBar i * x i) ⬝ᵥ ·) :=
    funext fun u ↦ sum_mul_aBar_mul_eq_dotProduct aBar x u
  rw [hfun]
  obtain ⟨u, lam₀, δ₀, hu, hδ₀, hcon₀, hEq⟩ :=
    exists_gammaUncertaintySet_min_and_dual_eq (fun i ↦ aBar i * x i) h0 hle
  have hP_least :
      IsLeast (((fun i ↦ aBar i * x i) ⬝ᵥ ·) '' gammaUncertaintySet n Γ)
        ((fun i ↦ aBar i * x i) ⬝ᵥ u) :=
    ⟨⟨u, hu, rfl⟩,
      by rintro _ ⟨u', hu', rfl⟩; exact hEq.trans_le (gamma_min_weak_duality hu' hδ₀ hcon₀)⟩
  rw [hP_least.csInf_eq]
  refine ⟨fun h ↦ ⟨lam₀, δ₀, hδ₀, fun i ↦ by linarith [hcon₀ i], by linarith⟩,
    fun ⟨lam, δ, hδ, hcon, hle'⟩ ↦ ?_⟩
  have hwd := gamma_min_weak_duality (g := fun i ↦ aBar i * x i) (lam := lam) (δ := δ) hu hδ
    (fun i ↦ (add_comm _ _).trans_le (hcon i))
  linarith

/-- **Best-case resource-consumption constraint reformulation**: for `0 ≤ Γ ≤ Fintype.card n`,
the inner supremum in `qBar ≤ a ⬝ᵥ x + sup_{u ∈ U_Γ} (b - ∑ i, u i * aBar i * x i)` is attained
and can be replaced by existential quantification over `u ∈ gammaUncertaintySet n Γ`. -/
theorem knapsack_bestCase_slack_iff_exists_mem (a aBar x : n → ℝ) {b qBar Γ : ℝ}
    (h0 : 0 ≤ Γ) (hle : Γ ≤ Fintype.card n) :
    qBar ≤ a ⬝ᵥ x +
        sSup ((fun u ↦ b - ∑ i, u i * aBar i * x i) '' gammaUncertaintySet n Γ) ↔
      ∃ u ∈ gammaUncertaintySet n Γ, qBar ≤ a ⬝ᵥ x + (b - ∑ i, u i * aBar i * x i) := by
  obtain ⟨u₀, lam₀, δ₀, hu₀, hδ₀, hcon₀, hEq⟩ :=
    exists_gammaUncertaintySet_min_and_dual_eq (fun i ↦ aBar i * x i) h0 hle
  have hgreatest :
      IsGreatest ((fun u ↦ b - ∑ i, u i * aBar i * x i) '' gammaUncertaintySet n Γ)
        (b - ∑ i, u₀ i * aBar i * x i) := by
    refine ⟨⟨u₀, hu₀, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hmin : (fun i ↦ aBar i * x i) ⬝ᵥ u₀ ≤ (fun i ↦ aBar i * x i) ⬝ᵥ u :=
      hEq.trans_le (gamma_min_weak_duality hu hδ₀ hcon₀)
    rw [← sum_mul_aBar_mul_eq_dotProduct, ← sum_mul_aBar_mul_eq_dotProduct] at hmin
    linarith
  rw [hgreatest.csSup_eq]
  refine ⟨fun h ↦ ⟨u₀, hu₀, h⟩, fun ⟨u, hu, h⟩ ↦ ?_⟩
  have hle' := hgreatest.2 ⟨u, hu, rfl⟩
  linarith

end CounterpartPredictabilityBestCase

section MaxBigM

/-- **Maximization-form Big-$M$ optimality characterization**: for any regime `s : σ`, binary
indicator `r j = 1` iff `s = j`, objective value `v`, optimal values `φ : σ → ℝ`, and constants
`M : σ → ℝ` satisfying `φ j - M j ≤ v` for all `j`, the system of Big-$M$ inequalities
`φ j - (1 - r j) * M j ≤ v` holds for all `j` if and only if `φ s ≤ v`. -/
theorem knapsack_max_bigM_iff {σ : Type*} [DecidableEq σ] (φ M : σ → ℝ) (s : σ) {v : ℝ}
    (hM : ∀ j, φ j - M j ≤ v) :
    (∀ j, φ j - (1 - if s = j then (1 : ℝ) else 0) * M j ≤ v) ↔ φ s ≤ v := by
  refine ⟨fun h ↦ by simpa using h s, fun hs j ↦ ?_⟩
  by_cases hsj : s = j
  · subst hsj; simpa using hs
  · simpa [hsj] using hM j

/-- **Trivial zero-lower-bound Big-$M$ specialization for maximization**: when `0 ≤ c` and
`0 ≤ x`, choosing `M j = φ j` makes every inactive constraint `φ j - (1 - r j) * φ j ≤ c ⬝ᵥ x`
redundant (`0 ≤ c ⬝ᵥ x`), so the Big-$M$ system is equivalent to `φ s ≤ c ⬝ᵥ x`. -/
theorem knapsack_max_bigM_nonneg_iff {n σ : Type*} [Fintype n] [DecidableEq σ]
    (φ : σ → ℝ) (s : σ) {c x : n → ℝ} (hc : ∀ i, 0 ≤ c i) (hx : ∀ i, 0 ≤ x i) :
    (∀ j, φ j - (1 - if s = j then (1 : ℝ) else 0) * φ j ≤ c ⬝ᵥ x) ↔ φ s ≤ c ⬝ᵥ x :=
  knapsack_max_bigM_iff φ φ s fun j ↦ by
    rw [sub_self]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hx i)

/-- **Counterexample to the literal plus-sign Big-$M$ inequality with `M_j = φ_j`**: for two
regimes with `φ = ![1, 1]` and an optimal solution of value `c ⬝ᵥ x = 1` in regime `s = 0`,
`φ 0 ≤ c ⬝ᵥ x` holds, whereas `φ 1 + (1 - 0) * φ 1 = 2 ≤ 1` fails. -/
theorem knapsack_max_bigM_plus_sign_counterexample :
    ∃ (φ : Fin 2 → ℝ) (s : Fin 2) (c x : Fin 2 → ℝ),
      (∀ i, 0 ≤ c i) ∧ (∀ i, x i = 0 ∨ x i = 1) ∧
      φ s ≤ c ⬝ᵥ x ∧
      ¬ (∀ j, φ j + (1 - if s = j then (1 : ℝ) else 0) * φ j ≤ c ⬝ᵥ x) := by
  refine ⟨fun _ ↦ 1, 0, ![1, 0], ![1, 0], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> simp
  · norm_num [dotProduct, Fin.sum_univ_two]
  · intro h
    have h1 := h 1
    norm_num [dotProduct, Fin.sum_univ_two] at h1

end MaxBigM

/-! ### 3. Theorem 9: Max-regret McCormick LP relaxation and duality -/

section RegretDualFeasibleDefs

variable {n : Type*}

/-- Feasibility predicate for the LP dual of the McCormick knapsack regret relaxation. -/
def IsKnapsackRegretDualFeasible (c a aBar : n → ℝ) (μ lam : ℝ)
    (α β γ t s : n → ℝ) : Prop :=
  (∀ i, c i ≤ a i * μ - β i + γ i + t i) ∧
    (∀ i, 0 ≤ aBar i * μ + α i + β i - γ i) ∧
    (∀ i, 0 ≤ lam - α i + γ i + s i) ∧
    0 ≤ μ ∧
    (∀ i, 0 ≤ α i) ∧
    (∀ i, 0 ≤ β i) ∧
    (∀ i, 0 ≤ γ i) ∧
    (∀ i, 0 ≤ t i) ∧
    (∀ i, 0 ≤ s i)

lemma isKnapsackRegretDualFeasible_def (c a aBar : n → ℝ) (μ lam : ℝ) (α β γ t s : n → ℝ) :
    IsKnapsackRegretDualFeasible c a aBar μ lam α β γ t s =
      ((∀ i, c i ≤ a i * μ - β i + γ i + t i) ∧
        (∀ i, 0 ≤ aBar i * μ + α i + β i - γ i) ∧
        (∀ i, 0 ≤ lam - α i + γ i + s i) ∧
        0 ≤ μ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧ (∀ i, 0 ≤ γ i) ∧
        (∀ i, 0 ≤ t i) ∧ (∀ i, 0 ≤ s i)) :=
  rfl

@[simp, grind =]
lemma isKnapsackRegretDualFeasible_iff {c a aBar : n → ℝ} {μ lam : ℝ} {α β γ t s : n → ℝ} :
    IsKnapsackRegretDualFeasible c a aBar μ lam α β γ t s ↔
      (∀ i, c i ≤ a i * μ - β i + γ i + t i) ∧
        (∀ i, 0 ≤ aBar i * μ + α i + β i - γ i) ∧
        (∀ i, 0 ≤ lam - α i + γ i + s i) ∧
        0 ≤ μ ∧ (∀ i, 0 ≤ α i) ∧ (∀ i, 0 ≤ β i) ∧ (∀ i, 0 ≤ γ i) ∧
        (∀ i, 0 ≤ t i) ∧ (∀ i, 0 ≤ s i) :=
  Iff.rfl

end RegretDualFeasibleDefs

section MaxRegret

variable {n : Type*} [Fintype n]

/-- Binary feasible pairs `(y, z)` for the uncertain knapsack problem under $\Gamma$-uncertainty:
`y ∈ {0, 1}^n`, `z ∈ gammaUncertaintySet n Γ`, and `a ⬝ᵥ y + ∑ i, z i * aBar i * y i ≤ b`. -/
def IsKnapsackBinaryFeasible (a aBar : n → ℝ) (b Γ : ℝ) (y z : n → ℝ) : Prop :=
  (∀ i, y i = 0 ∨ y i = 1) ∧ z ∈ gammaUncertaintySet n Γ ∧
    a ⬝ᵥ y + (fun i ↦ z i * aBar i) ⬝ᵥ y ≤ b

lemma isKnapsackBinaryFeasible_def (a aBar : n → ℝ) (b Γ : ℝ) (y z : n → ℝ) :
    IsKnapsackBinaryFeasible a aBar b Γ y z =
      ((∀ i, y i = 0 ∨ y i = 1) ∧ z ∈ gammaUncertaintySet n Γ ∧
        a ⬝ᵥ y + (fun i ↦ z i * aBar i) ⬝ᵥ y ≤ b) :=
  rfl

@[simp, grind =]
lemma isKnapsackBinaryFeasible_iff {a aBar : n → ℝ} {b Γ : ℝ} {y z : n → ℝ} :
    IsKnapsackBinaryFeasible a aBar b Γ y z ↔
      (∀ i, y i = 0 ∨ y i = 1) ∧ z ∈ gammaUncertaintySet n Γ ∧
        a ⬝ᵥ y + (fun i ↦ z i * aBar i) ⬝ᵥ y ≤ b :=
  Iff.rfl

/-- The knapsack max-regret function
`ρ(x, s) = sup {c ⬝ᵥ y - c ⬝ᵥ x | IsKnapsackBinaryFeasible a aBar b Γ y z}`. -/
noncomputable def knapsackMaxRegret (c a aBar : n → ℝ) (b Γ : ℝ) (x : n → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ y z : n → ℝ,
    IsKnapsackBinaryFeasible a aBar b Γ y z ∧ v = c ⬝ᵥ y - c ⬝ᵥ x }

lemma knapsackMaxRegret_def (c a aBar : n → ℝ) (b Γ : ℝ) (x : n → ℝ) :
    knapsackMaxRegret c a aBar b Γ x =
      sSup { v : ℝ | ∃ y z : n → ℝ,
        IsKnapsackBinaryFeasible a aBar b Γ y z ∧ v = c ⬝ᵥ y - c ⬝ᵥ x } :=
  rfl

/-- Feasibility predicate for the continuous McCormick LP relaxation of the inner knapsack
maximization problem. -/
def IsKnapsackMcCormickLPFeasible (a aBar : n → ℝ) (b Γ : ℝ) (y z u : n → ℝ) : Prop :=
  a ⬝ᵥ y + aBar ⬝ᵥ u ≤ b ∧
    ∑ i, z i = Γ ∧
    (∀ i, z i + y i - 1 ≤ u i) ∧
    (∀ i, u i ≤ z i) ∧
    (∀ i, u i ≤ y i) ∧
    (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
    (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧
    (∀ i, 0 ≤ u i)

lemma isKnapsackMcCormickLPFeasible_def (a aBar : n → ℝ) (b Γ : ℝ) (y z u : n → ℝ) :
    IsKnapsackMcCormickLPFeasible a aBar b Γ y z u =
      (a ⬝ᵥ y + aBar ⬝ᵥ u ≤ b ∧ ∑ i, z i = Γ ∧
        (∀ i, z i + y i - 1 ≤ u i) ∧ (∀ i, u i ≤ z i) ∧ (∀ i, u i ≤ y i) ∧
        (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ (∀ i, 0 ≤ u i)) :=
  rfl

@[simp, grind =]
lemma isKnapsackMcCormickLPFeasible_iff {a aBar : n → ℝ} {b Γ : ℝ} {y z u : n → ℝ} :
    IsKnapsackMcCormickLPFeasible a aBar b Γ y z u ↔
      a ⬝ᵥ y + aBar ⬝ᵥ u ≤ b ∧ ∑ i, z i = Γ ∧
        (∀ i, z i + y i - 1 ≤ u i) ∧ (∀ i, u i ≤ z i) ∧ (∀ i, u i ≤ y i) ∧
        (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∀ i, 0 ≤ y i ∧ y i ≤ 1) ∧ (∀ i, 0 ≤ u i) :=
  Iff.rfl

/-- Objective function `μ * b + lam * Γ + ∑ i, (γ i + t i + s i)` of the LP dual of the
McCormick knapsack regret relaxation. -/
def knapsackRegretDualObj (b Γ μ lam : ℝ) (γ t s : n → ℝ) : ℝ :=
  μ * b + lam * Γ + ∑ i, (γ i + t i + s i)

lemma knapsackRegretDualObj_def (b Γ μ lam : ℝ) (γ t s : n → ℝ) :
    knapsackRegretDualObj b Γ μ lam γ t s = μ * b + lam * Γ + ∑ i, (γ i + t i + s i) :=
  rfl

/-- Dual optimality predicate for the LP dual of the McCormick knapsack regret relaxation. -/
def IsKnapsackRegretDualOptimal (c a aBar : n → ℝ) (b Γ μ lam : ℝ)
    (α β γ t s : n → ℝ) : Prop :=
  IsKnapsackRegretDualFeasible c a aBar μ lam α β γ t s ∧
    ∀ μ' lam' α' β' γ' t' s',
      IsKnapsackRegretDualFeasible c a aBar μ' lam' α' β' γ' t' s' →
      knapsackRegretDualObj b Γ μ lam γ t s ≤ knapsackRegretDualObj b Γ μ' lam' γ' t' s'

lemma isKnapsackRegretDualOptimal_def (c a aBar : n → ℝ) (b Γ μ lam : ℝ) (α β γ t s : n → ℝ) :
    IsKnapsackRegretDualOptimal c a aBar b Γ μ lam α β γ t s =
      (IsKnapsackRegretDualFeasible c a aBar μ lam α β γ t s ∧
        ∀ μ' lam' α' β' γ' t' s',
          IsKnapsackRegretDualFeasible c a aBar μ' lam' α' β' γ' t' s' →
          knapsackRegretDualObj b Γ μ lam γ t s ≤ knapsackRegretDualObj b Γ μ' lam' γ' t' s') :=
  rfl

@[simp, grind =]
lemma isKnapsackRegretDualOptimal_iff {c a aBar : n → ℝ} {b Γ μ lam : ℝ} {α β γ t s : n → ℝ} :
    IsKnapsackRegretDualOptimal c a aBar b Γ μ lam α β γ t s ↔
      IsKnapsackRegretDualFeasible c a aBar μ lam α β γ t s ∧
        ∀ μ' lam' α' β' γ' t' s',
          IsKnapsackRegretDualFeasible c a aBar μ' lam' α' β' γ' t' s' →
          knapsackRegretDualObj b Γ μ lam γ t s ≤ knapsackRegretDualObj b Γ μ' lam' γ' t' s' :=
  Iff.rfl

/-- Scalar McCormick exactness for a product `z * y` with `y ∈ {0, 1}` and `z ∈ [0, 1]`. -/
theorem mccormick_binary_eq_mul_iff {y z u : ℝ} (hy : y = 0 ∨ y = 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    u = z * y ↔ z + y - 1 ≤ u ∧ u ≤ z ∧ u ≤ y ∧ 0 ≤ u := by
  rcases hy with rfl | rfl
  · constructor
    · rintro rfl; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨_, _, h1, h2⟩; linarith
  · constructor
    · rintro rfl; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, _, _⟩; linarith

/-- **Exact McCormick reformulation of binary knapsack feasibility**: a pair `(y, z)` satisfies
`IsKnapsackBinaryFeasible a aBar b Γ y z` if and only if `y ∈ {0, 1}^n` and there exists `u` such
that `(y, z, u)` is feasible for the McCormick LP relaxation. -/
theorem isKnapsackBinaryFeasible_iff_exists_mccormick {a aBar : n → ℝ} {b Γ : ℝ} {y z : n → ℝ} :
    IsKnapsackBinaryFeasible a aBar b Γ y z ↔
      (∀ i, y i = 0 ∨ y i = 1) ∧ ∃ u : n → ℝ, IsKnapsackMcCormickLPFeasible a aBar b Γ y z u := by
  constructor
  · rintro ⟨hy, hz, hcap⟩
    refine ⟨hy, fun i ↦ z i * y i, ?_, hz.2, ?_, ?_, ?_, hz.1, ?_, ?_⟩
    · have heq : aBar ⬝ᵥ (fun i ↦ z i * y i) = (fun i ↦ z i * aBar i) ⬝ᵥ y := by
        simp only [dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    · intro i; exact ((mccormick_binary_eq_mul_iff (hy i) (hz.1 i).1 (hz.1 i).2).mp rfl).1
    · intro i; exact ((mccormick_binary_eq_mul_iff (hy i) (hz.1 i).1 (hz.1 i).2).mp rfl).2.1
    · intro i; exact ((mccormick_binary_eq_mul_iff (hy i) (hz.1 i).1 (hz.1 i).2).mp rfl).2.2.1
    · intro i; rcases hy i with hi | hi <;> simp [hi]
    · intro i; exact ((mccormick_binary_eq_mul_iff (hy i) (hz.1 i).1 (hz.1 i).2).mp rfl).2.2.2
  · rintro ⟨hy, u, hcap, hsum, h1, h2, h3, hz, _, hu0⟩
    have hu_eq : ∀ i, u i = z i * y i := fun i ↦
      (mccormick_binary_eq_mul_iff (hy i) (hz i).1 (hz i).2).mpr ⟨h1 i, h2 i, h3 i, hu0 i⟩
    refine ⟨hy, ⟨hz, hsum⟩, ?_⟩
    have heq : (fun i ↦ z i * aBar i) ⬝ᵥ y = aBar ⬝ᵥ u := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hu_eq i]; ring
    linarith

/-- **Weak LP duality** between the continuous McCormick relaxation and the regret dual LP. -/
theorem knapsackRegret_weak_duality {c a aBar : n → ℝ} {b Γ : ℝ}
    {y z u : n → ℝ} {μ lam : ℝ} {α β γ t s : n → ℝ}
    (hp : IsKnapsackMcCormickLPFeasible a aBar b Γ y z u)
    (hd : IsKnapsackRegretDualFeasible c a aBar μ lam α β γ t s) :
    c ⬝ᵥ y ≤ knapsackRegretDualObj b Γ μ lam γ t s := by
  rcases hp with ⟨hcap, hsum, hmc1, hmc2, hmc3, hz, hy, hu0⟩
  rcases hd with ⟨hcy, hcu, hcz, hμ, hα, hβ, hγ, ht, hs⟩
  have h4 : 0 ≤ μ * (b - (a ⬝ᵥ y + aBar ⬝ᵥ u)) := mul_nonneg hμ (sub_nonneg.mpr hcap)
  have hsum_le :
      c ⬝ᵥ y ≤
        ∑ i : n,
          ((a i * μ - β i + γ i + t i) * y i +
           (aBar i * μ + α i + β i - γ i) * u i +
           (lam - α i + γ i + s i) * z i +
           α i * (z i - u i) + β i * (y i - u i) +
           γ i * (1 - z i - y i + u i) + t i * (1 - y i) + s i * (1 - z i)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have p1 := mul_le_mul_of_nonneg_right (hcy i) (hy i).1
    have p2 := mul_nonneg (hcu i) (hu0 i)
    have p3 := mul_nonneg (hcz i) (hz i).1
    have p5 := mul_nonneg (hα i) (sub_nonneg.mpr (hmc2 i))
    have p6 := mul_nonneg (hβ i) (sub_nonneg.mpr (hmc3 i))
    have hmc1_nonneg : 0 ≤ 1 - z i - y i + u i := by linarith [hmc1 i]
    have p7 := mul_nonneg (hγ i) hmc1_nonneg
    have p8 := mul_nonneg (ht i) (sub_nonneg.mpr (hy i).2)
    have p9 := mul_nonneg (hs i) (sub_nonneg.mpr (hz i).2)
    linarith
  have hident :
      (∑ i : n,
        ((a i * μ - β i + γ i + t i) * y i +
         (aBar i * μ + α i + β i - γ i) * u i +
         (lam - α i + γ i + s i) * z i +
         α i * (z i - u i) + β i * (y i - u i) +
         γ i * (1 - z i - y i + u i) + t i * (1 - y i) + s i * (1 - z i))) +
      μ * (b - (a ⬝ᵥ y + aBar ⬝ᵥ u)) =
      knapsackRegretDualObj b Γ μ lam γ t s := by
    have hpt :
        (∑ i : n,
          ((a i * μ - β i + γ i + t i) * y i +
           (aBar i * μ + α i + β i - γ i) * u i +
           (lam - α i + γ i + s i) * z i +
           α i * (z i - u i) + β i * (y i - u i) +
           γ i * (1 - z i - y i + u i) + t i * (1 - y i) + s i * (1 - z i))) =
        ∑ i : n, (μ * (a i * y i) + μ * (aBar i * u i) + lam * z i + (γ i + t i + s i)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hpt, knapsackRegretDualObj_def, ← hsum, Finset.mul_sum]
    simp only [dotProduct, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  linarith

private abbrev RegretRow (n : Type*) := n ⊕ n ⊕ n
private abbrev RegretCol (n : Type*) :=
  (Unit ⊕ Unit ⊕ Unit) ⊕ (n ⊕ n ⊕ n ⊕ n ⊕ n)

private noncomputable def regretLPMatrix (a aBar : n → ℝ) :
    Matrix (RegretRow n) (RegretCol n) ℝ :=
  let _ := Classical.decEq n
  Matrix.of fun row col ↦
    match row, col with
    | .inl i, .inl (.inl ()) => a i
    | .inl i, .inr (.inr (.inl j)) => if i = j then (-1 : ℝ) else 0
    | .inl i, .inr (.inr (.inr (.inl j))) => if i = j then (1 : ℝ) else 0
    | .inl i, .inr (.inr (.inr (.inr (.inl j)))) => if i = j then (1 : ℝ) else 0
    | .inl _, _ => 0
    | .inr (.inl i), .inl (.inl ()) => aBar i
    | .inr (.inl i), .inr (.inl j) => if i = j then (1 : ℝ) else 0
    | .inr (.inl i), .inr (.inr (.inl j)) => if i = j then (1 : ℝ) else 0
    | .inr (.inl i), .inr (.inr (.inr (.inl j))) => if i = j then (-1 : ℝ) else 0
    | .inr (.inl _), _ => 0
    | .inr (.inr _), .inl (.inr (.inl ())) => 1
    | .inr (.inr _), .inl (.inr (.inr ())) => -1
    | .inr (.inr i), .inr (.inl j) => if i = j then (-1 : ℝ) else 0
    | .inr (.inr i), .inr (.inr (.inr (.inl j))) => if i = j then (1 : ℝ) else 0
    | .inr (.inr i), .inr (.inr (.inr (.inr (.inr j)))) => if i = j then (1 : ℝ) else 0
    | .inr (.inr _), _ => 0

private def regretLPRhs (c : n → ℝ) : RegretRow n → ℝ :=
  Sum.elim c (Sum.elim 0 0)

private def regretLPCost (b Γ : ℝ) : RegretCol n → ℝ :=
  Sum.elim
    (Sum.elim (fun _ ↦ b) (Sum.elim (fun _ ↦ Γ) (fun _ ↦ -Γ)))
    (Sum.elim 0 (Sum.elim 0 (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)))))

private lemma regretLPMatrix_mulVec (a aBar : n → ℝ) (w : RegretCol n → ℝ) :
    (∀ i, (regretLPMatrix a aBar *ᵥ w) (.inl i) =
      a i * w (.inl (.inl ())) - w (.inr (.inr (.inl i))) +
        w (.inr (.inr (.inr (.inl i)))) + w (.inr (.inr (.inr (.inr (.inl i)))))) ∧
    (∀ i, (regretLPMatrix a aBar *ᵥ w) (.inr (.inl i)) =
      aBar i * w (.inl (.inl ())) + w (.inr (.inl i)) +
        w (.inr (.inr (.inl i))) - w (.inr (.inr (.inr (.inl i))))) ∧
    (∀ i, (regretLPMatrix a aBar *ᵥ w) (.inr (.inr i)) =
      (w (.inl (.inr (.inl ()))) - w (.inl (.inr (.inr ())))) - w (.inr (.inl i)) +
        w (.inr (.inr (.inr (.inl i)))) + w (.inr (.inr (.inr (.inr (.inr i)))))) := by
  classical
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [regretLPMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      Fintype.sum_unique, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.sum_const_zero] <;>
    ring

private lemma regretLPMatrix_transpose_mulVec (a aBar : n → ℝ) (v : RegretRow n → ℝ) :
    ((regretLPMatrix a aBar)ᵀ *ᵥ v) (.inl (.inl ())) =
      a ⬝ᵥ (fun i ↦ v (.inl i)) + aBar ⬝ᵥ (fun i ↦ v (.inr (.inl i))) ∧
    ((regretLPMatrix a aBar)ᵀ *ᵥ v) (.inl (.inr (.inl ()))) = ∑ i, v (.inr (.inr i)) ∧
    ((regretLPMatrix a aBar)ᵀ *ᵥ v) (.inl (.inr (.inr ()))) = -(∑ i, v (.inr (.inr i))) ∧
    (∀ j, ((regretLPMatrix a aBar)ᵀ *ᵥ v) (.inr (.inl j)) =
      v (.inr (.inl j)) - v (.inr (.inr j))) ∧
    (∀ j, ((regretLPMatrix a aBar)ᵀ *ᵥ v) (.inr (.inr (.inl j))) =
      v (.inr (.inl j)) - v (.inl j)) ∧
    (∀ j, ((regretLPMatrix a aBar)ᵀ *ᵥ v) (.inr (.inr (.inr (.inl j)))) =
      v (.inl j) - v (.inr (.inl j)) + v (.inr (.inr j))) ∧
    (∀ j, ((regretLPMatrix a aBar)ᵀ *ᵥ v) (.inr (.inr (.inr (.inr (.inl j))))) = v (.inl j)) ∧
    (∀ j, ((regretLPMatrix a aBar)ᵀ *ᵥ v) (.inr (.inr (.inr (.inr (.inr j))))) =
      v (.inr (.inr j))) := by
  classical
  refine ⟨?_, ?_, ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
    simp only [regretLPMatrix, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Matrix.of_apply,
      Fintype.sum_sum_type, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, Finset.sum_neg_distrib] <;>
    ring

private lemma regretLPCost_dotProduct (b Γ : ℝ) (w : RegretCol n → ℝ) :
    regretLPCost (n := n) b Γ ⬝ᵥ w =
      knapsackRegretDualObj b Γ (w (.inl (.inl ())))
        (w (.inl (.inr (.inl ()))) - w (.inl (.inr (.inr ()))))
        (fun i ↦ w (.inr (.inr (.inr (.inl i)))))
        (fun i ↦ w (.inr (.inr (.inr (.inr (.inl i))))))
        (fun i ↦ w (.inr (.inr (.inr (.inr (.inr i)))))) := by
  simp only [regretLPCost, knapsackRegretDualObj, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, one_mul, neg_mul,
    Finset.sum_const_zero, Finset.sum_add_distrib]
  ring

private lemma regretLPRhs_dotProduct (c : n → ℝ) (v : RegretRow n → ℝ) :
    regretLPRhs c ⬝ᵥ v = c ⬝ᵥ (fun i ↦ v (.inl i)) := by
  simp [regretLPRhs, dotProduct, Fintype.sum_sum_type]

private lemma isIneqDualFeasible_regretLP_of_mccormick {a aBar : n → ℝ} {b Γ : ℝ}
    {y z u : n → ℝ} (h : IsKnapsackMcCormickLPFeasible a aBar b Γ y z u) :
    LinearProgramming.IsIneqDualFeasible (regretLPMatrix a aBar) (regretLPCost b Γ)
      (Sum.elim y (Sum.elim u z)) := by
  rcases h with ⟨hcap, hsum, hmc1, hmc2, hmc3, hz, hy, hu0⟩
  obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8⟩ :=
    regretLPMatrix_transpose_mulVec a aBar (Sum.elim y (Sum.elim u z))
  refine ⟨?_, ?_⟩
  · rintro ((⟨⟩ | (⟨⟩ | ⟨⟩)) | (j | (j | (j | (j | j)))))
    · rw [ht1]; simpa [regretLPCost] using hcap
    · rw [ht2]; simpa [regretLPCost] using hsum.le
    · rw [ht3]; change -(∑ i : n, z i) ≤ -Γ; linarith
    · rw [ht4 j]; change u j - z j ≤ 0; linarith [hmc2 j]
    · rw [ht5 j]; change u j - y j ≤ 0; linarith [hmc3 j]
    · rw [ht6 j]; change y j - u j + z j ≤ 1; linarith [hmc1 j]
    · rw [ht7 j]; exact (hy j).2
    · rw [ht8 j]; exact (hz j).2
  · rintro (i | (i | i))
    · exact (hy i).1
    · exact hu0 i
    · exact (hz i).1

private lemma isKnapsackMcCormickLPFeasible_of_isIneqDualFeasible {a aBar : n → ℝ} {b Γ : ℝ}
    {v : RegretRow n → ℝ}
    (hv : LinearProgramming.IsIneqDualFeasible (regretLPMatrix a aBar) (regretLPCost b Γ) v) :
    IsKnapsackMcCormickLPFeasible a aBar b Γ
      (fun i ↦ v (.inl i)) (fun i ↦ v (.inr (.inr i))) (fun i ↦ v (.inr (.inl i))) := by
  obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8⟩ :=
    regretLPMatrix_transpose_mulVec a aBar v
  have hcap := hv.le (.inl (.inl ())); rw [ht1] at hcap
  have hsum_le := hv.le (.inl (.inr (.inl ()))); rw [ht2] at hsum_le
  have hsum_ge := hv.le (.inl (.inr (.inr ()))); rw [ht3] at hsum_ge
  change ∑ i : n, v (.inr (.inr i)) ≤ Γ at hsum_le
  change -(∑ i : n, v (.inr (.inr i))) ≤ -Γ at hsum_ge
  refine ⟨hcap, by linarith, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
    fun j ↦ ⟨hv.nonneg (.inr (.inr j)), ?_⟩, fun j ↦ ⟨hv.nonneg (.inl j), ?_⟩,
    fun j ↦ hv.nonneg (.inr (.inl j))⟩
  · have hj := hv.le (.inr (.inr (.inr (.inl j)))); rw [ht6 j] at hj
    change v (.inl j) - v (.inr (.inl j)) + v (.inr (.inr j)) ≤ 1 at hj; linarith
  · have hj := hv.le (.inr (.inl j)); rw [ht4 j] at hj
    change v (.inr (.inl j)) - v (.inr (.inr j)) ≤ 0 at hj; linarith
  · have hj := hv.le (.inr (.inr (.inl j))); rw [ht5 j] at hj
    change v (.inr (.inl j)) - v (.inl j) ≤ 0 at hj; linarith
  · have hj := hv.le (.inr (.inr (.inr (.inr (.inr j))))); rwa [ht8 j] at hj
  · have hj := hv.le (.inr (.inr (.inr (.inr (.inl j))))); rwa [ht7 j] at hj

/-- **Strong LP duality for the McCormick knapsack regret relaxation**: whenever the continuous
McCormick LP relaxation is feasible, both the primal relaxation and its compact dual attain
optimality with equal objective values. -/
theorem exists_knapsackMcCormickLP_and_regretDual_optimal {c a aBar : n → ℝ} {b Γ : ℝ}
    (hfeas : ∃ y z u, IsKnapsackMcCormickLPFeasible a aBar b Γ y z u) :
    ∃ (y z u : n → ℝ) (μ lam : ℝ) (α β γ t s : n → ℝ),
      IsKnapsackMcCormickLPFeasible a aBar b Γ y z u ∧
      (∀ y' z' u', IsKnapsackMcCormickLPFeasible a aBar b Γ y' z' u' → c ⬝ᵥ y' ≤ c ⬝ᵥ y) ∧
      IsKnapsackRegretDualOptimal c a aBar b Γ μ lam α β γ t s ∧
      c ⬝ᵥ y = knapsackRegretDualObj b Γ μ lam γ t s := by
  have hP : ∃ w,
      LinearProgramming.IsIneqPrimalFeasible (regretLPMatrix a aBar) (regretLPRhs c) w := by
    let w : RegretCol n → ℝ :=
      Sum.elim 0
        (Sum.elim 0 (Sum.elim 0 (Sum.elim 0 (Sum.elim (fun i ↦ max (c i) 0) 0))))
    refine ⟨w, ?_, ?_⟩
    · obtain ⟨hm1, hm2, hm3⟩ := regretLPMatrix_mulVec a aBar w
      rintro (i | (i | i))
      · rw [hm1 i]; simp [w, regretLPRhs]
      · rw [hm2 i]; simp [w, regretLPRhs]
      · rw [hm3 i]; simp [w, regretLPRhs]
    · rintro ((⟨⟩ | (⟨⟩ | ⟨⟩)) | (j | (j | (j | (j | j))))) <;> simp [w]
  have hD : ∃ v,
      LinearProgramming.IsIneqDualFeasible (regretLPMatrix a aBar) (regretLPCost b Γ) v := by
    obtain ⟨y₀, z₀, u₀, h₀⟩ := hfeas
    exact ⟨Sum.elim y₀ (Sum.elim u₀ z₀), isIneqDualFeasible_regretLP_of_mccormick h₀⟩
  obtain ⟨w, v, hw, hv, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  obtain ⟨hm1, hm2, hm3⟩ := regretLPMatrix_mulVec a aBar w
  have hp_feas := isKnapsackMcCormickLPFeasible_of_isIneqDualFeasible hv.isIneqDualFeasible
  have hd_feas : IsKnapsackRegretDualFeasible c a aBar (w (.inl (.inl ())))
      (w (.inl (.inr (.inl ()))) - w (.inl (.inr (.inr ()))))
      (fun i ↦ w (.inr (.inl i)))
      (fun i ↦ w (.inr (.inr (.inl i))))
      (fun i ↦ w (.inr (.inr (.inr (.inl i)))))
      (fun i ↦ w (.inr (.inr (.inr (.inr (.inl i))))))
      (fun i ↦ w (.inr (.inr (.inr (.inr (.inr i)))))) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_,
      hw.isIneqPrimalFeasible.nonneg (.inl (.inl ())),
      fun i ↦ hw.isIneqPrimalFeasible.nonneg (.inr (.inl i)),
      fun i ↦ hw.isIneqPrimalFeasible.nonneg (.inr (.inr (.inl i))),
      fun i ↦ hw.isIneqPrimalFeasible.nonneg (.inr (.inr (.inr (.inl i)))),
      fun i ↦ hw.isIneqPrimalFeasible.nonneg (.inr (.inr (.inr (.inr (.inl i))))),
      fun i ↦ hw.isIneqPrimalFeasible.nonneg (.inr (.inr (.inr (.inr (.inr i)))))⟩
    · have hi := hw.isIneqPrimalFeasible.le_mulVec (.inl i); rwa [hm1 i] at hi
    · have hi := hw.isIneqPrimalFeasible.le_mulVec (.inr (.inl i)); rwa [hm2 i] at hi
    · have hi := hw.isIneqPrimalFeasible.le_mulVec (.inr (.inr i)); rwa [hm3 i] at hi
  rw [regretLPCost_dotProduct, regretLPRhs_dotProduct] at hEq
  refine ⟨fun i ↦ v (.inl i), fun i ↦ v (.inr (.inr i)), fun i ↦ v (.inr (.inl i)),
    w (.inl (.inl ())), w (.inl (.inr (.inl ()))) - w (.inl (.inr (.inr ()))),
    fun i ↦ w (.inr (.inl i)), fun i ↦ w (.inr (.inr (.inl i))),
    fun i ↦ w (.inr (.inr (.inr (.inl i)))), fun i ↦ w (.inr (.inr (.inr (.inr (.inl i))))),
    fun i ↦ w (.inr (.inr (.inr (.inr (.inr i))))),
    hp_feas, ?_, ⟨hd_feas, ?_⟩, hEq.symm⟩
  · intro y' z' u' h'
    exact (knapsackRegret_weak_duality h' hd_feas).trans_eq hEq
  · intro μ' lam' α' β' γ' t' s' hd'
    exact hEq.trans_le (knapsackRegret_weak_duality hp_feas hd')

/-- Optimal-value strong LP duality between the continuous McCormick relaxation and the regret
dual LP over `ℝ`. -/
theorem sSup_knapsackMcCormickLP_eq_sInf_regretDual {c a aBar : n → ℝ} {b Γ : ℝ}
    (hfeas : ∃ y z u, IsKnapsackMcCormickLPFeasible a aBar b Γ y z u) :
    sSup { v : ℝ | ∃ y z u, IsKnapsackMcCormickLPFeasible a aBar b Γ y z u ∧ v = c ⬝ᵥ y } =
      sInf { v : ℝ | ∃ μ lam α β γ t s,
        IsKnapsackRegretDualFeasible c a aBar μ lam α β γ t s ∧
        v = knapsackRegretDualObj b Γ μ lam γ t s } := by
  obtain ⟨y, z, u, μ, lam, α, β, γ, t, s, hp, hp_opt, hd_opt, hEq⟩ :=
    exists_knapsackMcCormickLP_and_regretDual_optimal (c := c) hfeas
  have hP_greatest :
      IsGreatest { v : ℝ | ∃ y' z' u',
        IsKnapsackMcCormickLPFeasible a aBar b Γ y' z' u' ∧ v = c ⬝ᵥ y' } (c ⬝ᵥ y) :=
    ⟨⟨y, z, u, hp, rfl⟩, by rintro _ ⟨y', z', u', h', rfl⟩; exact hp_opt y' z' u' h'⟩
  have hD_least :
      IsLeast { v : ℝ | ∃ μ' lam' α' β' γ' t' s',
        IsKnapsackRegretDualFeasible c a aBar μ' lam' α' β' γ' t' s' ∧
        v = knapsackRegretDualObj b Γ μ' lam' γ' t' s' }
        (knapsackRegretDualObj b Γ μ lam γ t s) :=
    ⟨⟨μ, lam, α, β, γ, t, s, hd_opt.1, rfl⟩, fun _ ⟨μ', lam', α', β', γ', t', s', hd', hEq'⟩ ↦
      (hd_opt.2 μ' lam' α' β' γ' t' s' hd').trans_eq hEq'.symm⟩
  rw [hP_greatest.csSup_eq, hD_least.csInf_eq, hEq]

/-- **Max-regret LP-dual upper bound for the knapsack problem**: assuming the uncertain knapsack
problem is binary feasible for some uncertainty realization `z ∈ gammaUncertaintySet n Γ`, the
max-regret `knapsackMaxRegret c a aBar b Γ x` is upper bounded by `-(c ⬝ᵥ x)` plus the optimal
value of the compact regret dual LP, and this dual infimum is attained by an optimal dual tuple. -/
theorem thm_maxRegretforKnapsack {c a aBar : n → ℝ} {b Γ : ℝ} (x : n → ℝ)
    (hfeas : ∃ y z, IsKnapsackBinaryFeasible a aBar b Γ y z) :
    knapsackMaxRegret c a aBar b Γ x ≤
      -(c ⬝ᵥ x) + sInf { v : ℝ | ∃ μ lam α β γ t s,
        IsKnapsackRegretDualFeasible c a aBar μ lam α β γ t s ∧
        v = knapsackRegretDualObj b Γ μ lam γ t s } ∧
    ∃ μ lam α β γ t s,
      IsKnapsackRegretDualOptimal c a aBar b Γ μ lam α β γ t s ∧
      knapsackRegretDualObj b Γ μ lam γ t s =
        sInf { v : ℝ | ∃ μ' lam' α' β' γ' t' s',
          IsKnapsackRegretDualFeasible c a aBar μ' lam' α' β' γ' t' s' ∧
          v = knapsackRegretDualObj b Γ μ' lam' γ' t' s' } := by
  obtain ⟨y₀, z₀, h₀⟩ := hfeas
  have hmc₀ : ∃ y z u, IsKnapsackMcCormickLPFeasible a aBar b Γ y z u := by
    obtain ⟨_, u₀, hu₀⟩ := isKnapsackBinaryFeasible_iff_exists_mccormick.mp h₀
    exact ⟨y₀, z₀, u₀, hu₀⟩
  obtain ⟨_, _, _, μ₁, lam₁, α₁, β₁, γ₁, t₁, s₁, _, _, hd_opt, _⟩ :=
    exists_knapsackMcCormickLP_and_regretDual_optimal (c := c) hmc₀
  have hD_least :
      IsLeast { v : ℝ | ∃ μ' lam' α' β' γ' t' s',
        IsKnapsackRegretDualFeasible c a aBar μ' lam' α' β' γ' t' s' ∧
        v = knapsackRegretDualObj b Γ μ' lam' γ' t' s' }
        (knapsackRegretDualObj b Γ μ₁ lam₁ γ₁ t₁ s₁) :=
    ⟨⟨μ₁, lam₁, α₁, β₁, γ₁, t₁, s₁, hd_opt.1, rfl⟩,
      fun _ ⟨μ', lam', α', β', γ', t', s', hd', hEq'⟩ ↦
        (hd_opt.2 μ' lam' α' β' γ' t' s' hd').trans_eq hEq'.symm⟩
  have hsInf := hD_least.csInf_eq.symm
  refine ⟨?_, μ₁, lam₁, α₁, β₁, γ₁, t₁, s₁, hd_opt, hsInf⟩
  rw [knapsackMaxRegret_def, ← hsInf]
  refine csSup_le ⟨c ⬝ᵥ y₀ - c ⬝ᵥ x, y₀, z₀, h₀, rfl⟩ ?_
  rintro _ ⟨y, z, hyz, rfl⟩
  obtain ⟨_, u, hu⟩ := isKnapsackBinaryFeasible_iff_exists_mccormick.mp hyz
  linarith [knapsackRegret_weak_duality hu hd_opt.1]

end MaxRegret

/-! ### 4. McCormick linearization of regime--multiplier products `w_i = r^s_i * μ` -/

section RegimeMcCormick

/-- **Exact McCormick linearization of `w i = r i * μ`** for a binary regime indicator
`r i = if s = i then 1 else 0`, nonnegative scalar `μ ≤ M s`, and global upper bound
`∀ i, M i ≤ Mmax`. -/
theorem mccormick_regime_mul_iff {σ : Type*} [DecidableEq σ] (s : σ) (M w : σ → ℝ)
    {Mmax μ : ℝ} (hμ0 : 0 ≤ μ) (hμM : μ ≤ M s) (hMmax : ∀ i, M i ≤ Mmax) :
    (∀ i, w i = (if s = i then (1 : ℝ) else 0) * μ) ↔
      ∀ i,
        0 ≤ w i ∧
        w i ≤ (if s = i then (1 : ℝ) else 0) * M i ∧
        w i ≤ μ ∧
        μ - (1 - if s = i then (1 : ℝ) else 0) * Mmax ≤ w i := by
  constructor
  · intro hw i
    rw [hw i]
    by_cases hsi : s = i
    · subst hsi
      simp only [↓reduceIte, one_mul, sub_self, zero_mul, sub_zero]
      exact ⟨hμ0, hμM, le_rfl, le_rfl⟩
    · simp only [hsi, ↓reduceIte, zero_mul, sub_zero, one_mul]
      exact ⟨le_rfl, le_rfl, hμ0, by linarith [hMmax s]⟩
  · intro h i
    obtain ⟨_, h1, h2, h3⟩ := h i
    by_cases hsi : s = i
    · subst hsi
      simp only [↓reduceIte, one_mul, sub_self, zero_mul, sub_zero] at h3 ⊢
      linarith
    · simp only [hsi, ↓reduceIte, zero_mul] at h1 ⊢
      linarith [ (h i).1 ]

/-- Weighted-sum consequence of the regime--multiplier McCormick linearization: when `w`
satisfies the McCormick inequalities for regime `s`, `∑ j, aBar j * w j = aBar s * μ`. -/
theorem sum_mccormick_regime_mul_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (s : σ) (aBar M w : σ → ℝ) {Mmax μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμM : μ ≤ M s) (hMmax : ∀ i, M i ≤ Mmax)
    (hmc : ∀ i,
      0 ≤ w i ∧
      w i ≤ (if s = i then (1 : ℝ) else 0) * M i ∧
      w i ≤ μ ∧
      μ - (1 - if s = i then (1 : ℝ) else 0) * Mmax ≤ w i) :
    ∑ j : σ, aBar j * w j = aBar s * μ := by
  have hw := (mccormick_regime_mul_iff s M w hμ0 hμM hMmax).mpr hmc
  calc ∑ j : σ, aBar j * w j
      = ∑ j : σ, aBar j * ((if s = j then (1 : ℝ) else 0) * μ) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hw j]
    _ = ∑ j : σ, if s = j then aBar j * μ else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    _ = aBar s * μ := by simp

end RegimeMcCormick

/-! ### 5. Theorem 10: Dual-price monotonicity and tight upper bound on $\mu^*$ -/

section BoundForMu

variable {n : Type*} [Fintype n]

/-- For any feasible tuple `(μ, lam, α, β, γ, t, s)` of the knapsack regret dual LP and any budget
`0 ≤ Γ ≤ Fintype.card n`, the non-`μ` dual objective contribution
`lam * Γ + ∑ i, (γ i + t i + s i)` is nonnegative. -/
theorem knapsackRegretDual_nonmu_nonneg {c a aBar : n → ℝ} {Γ μ lam : ℝ} {α β γ t s : n → ℝ}
    (h0 : 0 ≤ Γ) (hle : Γ ≤ Fintype.card n)
    (hd : IsKnapsackRegretDualFeasible c a aBar μ lam α β γ t s) :
    0 ≤ lam * Γ + ∑ i, (γ i + t i + s i) := by
  obtain ⟨z, hz⟩ := gammaUncertaintySet_nonempty_iff (n := n).mpr ⟨h0, hle⟩
  rcases hd with ⟨_, _, hcz, _, hα, _, hγ, ht, hs⟩
  rw [← hz.2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h1 := mul_nonneg (hcz i) (hz.1 i).1
  have h2 := mul_nonneg (hα i) (hz.1 i).1
  have h3 := mul_nonneg (hγ i) (sub_nonneg.mpr (hz.1 i).2)
  have h4 := mul_nonneg (hs i) (sub_nonneg.mpr (hz.1 i).2)
  linarith [ht i]

/-- **General dual-price antitonicity in the right-hand side**: over any feasible set `F` with
affine objective `b * mu x + rest x`, increasing the right-hand side `b₁ < b₂` can only decrease
the optimal dual price (`mu x₂ ≤ mu x₁`). -/
theorem dual_price_antitone_in_rhs {α : Type*} {F : Set α} {mu rest : α → ℝ}
    {b₁ b₂ : ℝ} {x₁ x₂ : α} (hb : b₁ < b₂)
    (hx₁ : x₁ ∈ F) (hopt₁ : ∀ x ∈ F, b₁ * mu x₁ + rest x₁ ≤ b₁ * mu x + rest x)
    (hx₂ : x₂ ∈ F) (hopt₂ : ∀ x ∈ F, b₂ * mu x₂ + rest x₂ ≤ b₂ * mu x + rest x) :
    mu x₂ ≤ mu x₁ := by
  have hprod : 0 ≤ (b₂ - b₁) * (mu x₁ - mu x₂) := by linarith [hopt₁ x₂ hx₂, hopt₂ x₁ hx₁]
  linarith [nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hb)]

/-- Optimal dual multipliers `μ` of the knapsack regret dual LP are antitone in the knapsack
capacity `b`. -/
theorem knapsackRegretDual_mu_antitone {c a aBar : n → ℝ} {Γ b₁ b₂ μ₁ lam₁ μ₂ lam₂ : ℝ}
    {α₁ β₁ γ₁ t₁ s₁ α₂ β₂ γ₂ t₂ s₂ : n → ℝ} (hb : b₁ < b₂)
    (hopt₁ : IsKnapsackRegretDualOptimal c a aBar b₁ Γ μ₁ lam₁ α₁ β₁ γ₁ t₁ s₁)
    (hopt₂ : IsKnapsackRegretDualOptimal c a aBar b₂ Γ μ₂ lam₂ α₂ β₂ γ₂ t₂ s₂) :
    μ₂ ≤ μ₁ := by
  have h1 := hopt₁.2 μ₂ lam₂ α₂ β₂ γ₂ t₂ s₂ hopt₂.1
  have h2 := hopt₂.2 μ₁ lam₁ α₁ β₁ γ₁ t₁ s₁ hopt₁.1
  simp only [knapsackRegretDualObj_def] at h1 h2
  have hprod : 0 ≤ (b₂ - b₁) * (μ₁ - μ₂) := by linarith
  linarith [nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hb)]

private lemma regretDual_ratio_feasible [Nonempty n] {c a aBar : n → ℝ}
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ c i) (haBar : ∀ i, 0 ≤ aBar i) :
    IsKnapsackRegretDualFeasible c a aBar
      (Finset.univ.sup' Finset.univ_nonempty fun j : n ↦ c j / a j) 0 0 0 0 0 0 := by
  set R := Finset.univ.sup' Finset.univ_nonempty fun j : n ↦ c j / a j
  have hR0 : 0 ≤ R := by
    obtain ⟨j₀⟩ := ‹Nonempty n›
    exact (div_nonneg (hc j₀) (ha j₀).le).trans
      (Finset.le_sup' (fun j : n ↦ c j / a j) (Finset.mem_univ j₀))
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ by simp, hR0,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · have hle : c i / a i ≤ R := Finset.le_sup' (fun j : n ↦ c j / a j) (Finset.mem_univ i)
    have hmul : c i ≤ a i * R := by linarith [(div_le_iff₀ (ha i)).mp hle]
    simpa using hmul
  · simpa using mul_nonneg (haBar i) hR0

/-- **Upper bound on optimal dual multipliers $\mu^*$**: for any positive capacity `0 < b`,
budget `0 ≤ Γ ≤ Fintype.card n`, positive weights `a > 0`, nonnegative utilities `c ≥ 0`, and
nonnegative deviations `aBar ≥ 0`, every optimal dual solution `(μ, lam, α, β, γ, t, s)` of the
knapsack regret dual LP satisfies `μ ≤ max_j (c j / a j)`. -/
theorem thm_boundforMu_le [Nonempty n] {c a aBar : n → ℝ} {b Γ μ lam : ℝ} {α β γ t s : n → ℝ}
    (hb : 0 < b) (h0 : 0 ≤ Γ) (hle : Γ ≤ Fintype.card n)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ c i) (haBar : ∀ i, 0 ≤ aBar i)
    (hopt : IsKnapsackRegretDualOptimal c a aBar b Γ μ lam α β γ t s) :
    μ ≤ Finset.univ.sup' Finset.univ_nonempty fun j : n ↦ c j / a j := by
  set R := Finset.univ.sup' Finset.univ_nonempty fun j : n ↦ c j / a j
  have hobj_le := hopt.2 R 0 0 0 0 0 0 (regretDual_ratio_feasible ha hc haBar)
  have hnonmu := knapsackRegretDual_nonmu_nonneg h0 hle hopt.1
  simp only [knapsackRegretDualObj_def, zero_mul, add_zero, Pi.zero_apply,
    Finset.sum_const_zero] at hobj_le
  exact le_of_mul_le_mul_right (by linarith : μ * b ≤ R * b) hb

private lemma exists_gammaUncertaintySet_lt_one_at [Nonempty n] (i₀ : n) {Γ : ℝ}
    (h0 : 0 ≤ Γ) (hlt : Γ < Fintype.card n) :
    ∃ z : n → ℝ, z ∈ gammaUncertaintySet n Γ ∧
      z i₀ = max 0 (Γ - ((Fintype.card n : ℝ) - 1)) ∧ z i₀ < 1 := by
  classical
  have hcard_erase : ((Finset.univ.erase i₀).card : ℝ) = (Fintype.card n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_one]
  by_cases hcase : Γ ≤ (Fintype.card n : ℝ) - 1
  · have hmax : max (0 : ℝ) (Γ - ((Fintype.card n : ℝ) - 1)) = 0 := max_eq_left (by linarith)
    by_cases hcard : Fintype.card n = 1
    · have hΓ0 : Γ = 0 := by
        have hcast : (Fintype.card n : ℝ) = 1 := by exact_mod_cast hcard
        linarith
      exact ⟨0, ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp [hΓ0]⟩, by simp [hmax], zero_lt_one⟩
    · have hcard_gt : 1 < Fintype.card n :=
        lt_of_le_of_ne (Nat.succ_le_of_lt Fintype.card_pos) (Ne.symm hcard)
      have hdenom_pos : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by
        have : (1 : ℝ) < Fintype.card n := by exact_mod_cast hcard_gt
        linarith
      let z : n → ℝ := fun j ↦ if j = i₀ then 0 else Γ / ((Fintype.card n : ℝ) - 1)
      refine ⟨z, ⟨fun j ↦ ?_, ?_⟩, by simp [z, hmax], by simp [z]⟩
      · by_cases hj : j = i₀
        · simp [z, hj]
        · simp only [z, hj, ↓reduceIte]
          exact ⟨div_nonneg h0 hdenom_pos.le, (div_le_one hdenom_pos).mpr hcase⟩
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hrest : ∑ j ∈ Finset.univ.erase i₀, z j =
            ∑ _j ∈ Finset.univ.erase i₀, Γ / ((Fintype.card n : ℝ) - 1) :=
          Finset.sum_congr rfl fun j hj ↦ by simp [z, Finset.ne_of_mem_erase hj]
        rw [hrest, Finset.sum_const, nsmul_eq_mul, hcard_erase]
        simp [z, mul_div_cancel₀ _ hdenom_pos.ne']
  · push Not at hcase
    have hmax : max (0 : ℝ) (Γ - ((Fintype.card n : ℝ) - 1)) = Γ - ((Fintype.card n : ℝ) - 1) :=
      max_eq_right (by linarith)
    let z : n → ℝ := fun j ↦ if j = i₀ then Γ - ((Fintype.card n : ℝ) - 1) else 1
    refine ⟨z, ⟨fun j ↦ ?_, ?_⟩, by simp [z, hmax], by simp [z]; linarith⟩
    · by_cases hj : j = i₀
      · simp only [z, hj, ↓reduceIte]; constructor <;> linarith
      · simp [z, hj]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hrest : ∑ j ∈ Finset.univ.erase i₀, z j = ∑ _j ∈ Finset.univ.erase i₀, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by simp [z, Finset.ne_of_mem_erase hj]
      rw [hrest, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_erase]
      simp [z]

private lemma mccormick_single_item_feasible [DecidableEq n] {a aBar : n → ℝ} {b Γ : ℝ}
    (i₀ : n) {z : n → ℝ} (hz : z ∈ gammaUncertaintySet n Γ)
    (ha₀ : 0 < a i₀) (hb0 : 0 ≤ b) (hb_hi : b ≤ (1 - z i₀) * a i₀) :
    IsKnapsackMcCormickLPFeasible a aBar b Γ
      (fun j ↦ if j = i₀ then b / a i₀ else 0) z 0 := by
  have hy_le_sub : b / a i₀ ≤ 1 - z i₀ := (div_le_iff₀ ha₀).mpr hb_hi
  have hy_nonneg : 0 ≤ b / a i₀ := div_nonneg hb0 ha₀.le
  have hy_le_one : b / a i₀ ≤ 1 := by linarith [(hz.1 i₀).1]
  refine ⟨?_, hz.2, fun j ↦ ?_, fun j ↦ (hz.1 j).1, fun j ↦ ?_, hz.1, fun j ↦ ?_,
    fun _ ↦ le_rfl⟩
  · have hdot : a ⬝ᵥ (fun j ↦ if j = i₀ then b / a i₀ else 0) = b := by
      simp only [dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact mul_div_cancel₀ _ ha₀.ne'
    rw [hdot, dotProduct_zero, add_zero]
  · by_cases hj : j = i₀
    · subst hj; simp only [↓reduceIte, Pi.zero_apply]; linarith
    · simp only [hj, ↓reduceIte, Pi.zero_apply]; linarith [(hz.1 j).2]
  · by_cases hj : j = i₀
    · subst hj; simpa using hy_nonneg
    · simp [hj]
  · by_cases hj : j = i₀
    · subst hj; simpa using ⟨hy_nonneg, hy_le_one⟩
    · simp [hj]

private lemma single_item_obj_eq [DecidableEq n] (c a : n → ℝ) (i₀ : n) (b : ℝ) :
    c ⬝ᵥ (fun j ↦ if j = i₀ then b / a i₀ else 0) = (c i₀ / a i₀) * b := by
  simp only [dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- **Tightness of the dual-multiplier bound $\mu^* \le \max_j (c_j / a_j)$**: whenever
`0 ≤ Γ < Fintype.card n`, `a > 0`, `c ≥ 0`, and `aBar ≥ 0`, there is a positive threshold
`b_max > 0` such that for every capacity `b ∈ (0, b_max)` the regret dual LP admits an optimal
solution and *every* optimal dual solution attains exact equality `μ* = max_j (c_j / a_j)`. -/
theorem thm_boundforMu_tight [Nonempty n] {c a aBar : n → ℝ} {Γ : ℝ}
    (h0 : 0 ≤ Γ) (hlt : Γ < Fintype.card n)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ c i) (haBar : ∀ i, 0 ≤ aBar i) :
    ∃ b_max > 0, ∀ b, 0 < b → b < b_max →
      (∃ μ lam α β γ t s, IsKnapsackRegretDualOptimal c a aBar b Γ μ lam α β γ t s) ∧
      ∀ μ lam α β γ t s,
        IsKnapsackRegretDualOptimal c a aBar b Γ μ lam α β γ t s →
        μ = Finset.univ.sup' Finset.univ_nonempty fun j : n ↦ c j / a j := by
  classical
  set R := Finset.univ.sup' Finset.univ_nonempty fun j : n ↦ c j / a j
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : n ↦ c j / a j)
  have hi₀' : c i₀ / a i₀ = R := hi₀.symm
  obtain ⟨z₀, hz₀, _, hz₀_lt⟩ := exists_gammaUncertaintySet_lt_one_at i₀ h0 hlt
  refine ⟨(1 - z₀ i₀) * a i₀, mul_pos (sub_pos.mpr hz₀_lt) (ha i₀), fun b hb0 hb_hi ↦ ?_⟩
  have hmc_b := mccormick_single_item_feasible (aBar := aBar) i₀ hz₀ (ha i₀) hb0.le hb_hi.le
  have hval_b : c ⬝ᵥ (fun j ↦ if j = i₀ then b / a i₀ else 0) = R * b := by
    rw [single_item_obj_eq, hi₀']
  have hR_feas := regretDual_ratio_feasible ha hc haBar
  have hR_opt : IsKnapsackRegretDualOptimal c a aBar b Γ R 0 0 0 0 0 0 := by
    refine ⟨hR_feas, fun μ' lam' α' β' γ' t' s' hd' ↦ ?_⟩
    have hwd := knapsackRegret_weak_duality (c := c) hmc_b hd'
    rw [hval_b] at hwd
    simpa [knapsackRegretDualObj_def] using hwd
  refine ⟨⟨R, 0, 0, 0, 0, 0, 0, hR_opt⟩, fun μ lam α β γ t s hopt ↦ ?_⟩
  have hle : μ ≤ R := thm_boundforMu_le hb0 h0 hlt.le ha hc haBar hopt
  have hobj_eq : knapsackRegretDualObj b Γ μ lam γ t s = R * b := by
    have h1 := hopt.2 R 0 0 0 0 0 0 hR_feas
    have h2 := knapsackRegret_weak_duality (c := c) hmc_b hopt.1
    rw [hval_b] at h2
    simp only [knapsackRegretDualObj_def, zero_mul, add_zero, Pi.zero_apply,
      Finset.sum_const_zero] at h1 h2 ⊢
    linarith
  let b' := (b + (1 - z₀ i₀) * a i₀) / 2
  have hbb' : b < b' := by dsimp [b']; linarith
  have hb'_hi : b' ≤ (1 - z₀ i₀) * a i₀ := by dsimp [b']; linarith
  have hmc_b' := mccormick_single_item_feasible (aBar := aBar) i₀ hz₀ (ha i₀)
    (hb0.trans hbb').le hb'_hi
  have hwd' := knapsackRegret_weak_duality (c := c) hmc_b' hopt.1
  rw [single_item_obj_eq, hi₀'] at hwd'
  simp only [knapsackRegretDualObj_def] at hobj_eq hwd'
  have hge : R ≤ μ := le_of_mul_le_mul_right (by linarith : R * (b' - b) ≤ μ * (b' - b))
    (sub_pos.mpr hbb')
  exact le_antisymm hle hge

/-- **Exact tightness on `(0, a i₀)` when `Γ ≤ Fintype.card n - 1`** (covering all integer budgets
`Γ : ℕ` with `Γ < Fintype.card n`): if `i₀` maximizes `c j / a j`, then for every capacity
`b ∈ (0, a i₀)`, every optimal dual solution satisfies `μ = c i₀ / a i₀ = max_j (c j / a j)`. -/
theorem thm_boundforMu_tight_of_le_card_sub_one [Nonempty n] {c a aBar : n → ℝ} {b Γ : ℝ}
    {μ lam : ℝ} {α β γ t s : n → ℝ} (i₀ : n)
    (hi₀ : c i₀ / a i₀ = Finset.univ.sup' Finset.univ_nonempty fun j : n ↦ c j / a j)
    (hb0 : 0 < b) (hba : b < a i₀) (h0 : 0 ≤ Γ) (hΓ : Γ ≤ (Fintype.card n : ℝ) - 1)
    (ha : ∀ i, 0 < a i) (hc : ∀ i, 0 ≤ c i) (haBar : ∀ i, 0 ≤ aBar i)
    (hopt : IsKnapsackRegretDualOptimal c a aBar b Γ μ lam α β γ t s) :
    μ = c i₀ / a i₀ := by
  classical
  set R := Finset.univ.sup' Finset.univ_nonempty fun j : n ↦ c j / a j
  have hlt : Γ < Fintype.card n := by linarith
  obtain ⟨z₀, hz₀, hz₀_eq, _⟩ := exists_gammaUncertaintySet_lt_one_at i₀ h0 hlt
  have hz₀_zero : z₀ i₀ = 0 := by rw [hz₀_eq]; exact max_eq_left (by linarith)
  have hle : μ ≤ R := thm_boundforMu_le hb0 h0 hlt.le ha hc haBar hopt
  have hmc_b := mccormick_single_item_feasible (aBar := aBar) i₀ hz₀ (ha i₀) hb0.le
    (by rw [hz₀_zero, sub_zero, one_mul]; exact hba.le)
  have hR_feas := regretDual_ratio_feasible ha hc haBar
  have hobj_eq : knapsackRegretDualObj b Γ μ lam γ t s = R * b := by
    have h1 := hopt.2 R 0 0 0 0 0 0 hR_feas
    have h2 := knapsackRegret_weak_duality (c := c) hmc_b hopt.1
    rw [single_item_obj_eq, hi₀] at h2
    simp only [knapsackRegretDualObj_def, zero_mul, add_zero, Pi.zero_apply,
      Finset.sum_const_zero] at h1 h2 ⊢
    linarith
  let b' := (b + a i₀) / 2
  have hbb' : b < b' := by dsimp [b']; linarith
  have hb'_hi : b' ≤ (1 - z₀ i₀) * a i₀ := by
    rw [hz₀_zero, sub_zero, one_mul]; dsimp [b']; linarith
  have hmc_b' := mccormick_single_item_feasible (aBar := aBar) i₀ hz₀ (ha i₀)
    (hb0.trans hbb').le hb'_hi
  have hwd' := knapsackRegret_weak_duality (c := c) hmc_b' hopt.1
  rw [single_item_obj_eq, hi₀] at hwd'
  simp only [knapsackRegretDualObj_def] at hobj_eq hwd'
  have hge : R ≤ μ := le_of_mul_le_mul_right (by linarith : R * (b' - b) ≤ μ * (b' - b))
    (sub_pos.mpr hbb')
  rw [hi₀]
  exact le_antisymm hle hge

end BoundForMu

/-! ### 6. Concrete `Fin 2` witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

/-- Concrete `Fin 2` instantiation of the knapsack regret dual bound and its tightness: for
`c = ![3, 2]`, `a = ![2, 2]`, `aBar = ![1, 1]`, `Γ = 1`, and capacity `b = 1 < a 0 = 2`, the
max-regret dual problem admits an optimal solution and every optimal dual solution satisfies
`μ* = 3 / 2 = max_j (c j / a j)`. -/
theorem exists_knapsack_boundforMu_witness_fin2 :
    let c : Fin 2 → ℝ := ![3, 2]
    let a : Fin 2 → ℝ := ![2, 2]
    let aBar : Fin 2 → ℝ := ![1, 1]
    (∃ μ lam α β γ t s, IsKnapsackRegretDualOptimal c a aBar 1 1 μ lam α β γ t s) ∧
    ∀ μ lam α β γ t s,
      IsKnapsackRegretDualOptimal c a aBar 1 1 μ lam α β γ t s →
      μ = 3 / 2 := by
  dsimp only
  set c : Fin 2 → ℝ := ![3, 2]
  set a : Fin 2 → ℝ := ![2, 2]
  set aBar : Fin 2 → ℝ := ![1, 1]
  have ha : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hc : ∀ i : Fin 2, 0 ≤ c i := fun i ↦ by fin_cases i <;> norm_num [c]
  have haBar : ∀ i : Fin 2, 0 ≤ aBar i := fun i ↦ by fin_cases i <;> norm_num [aBar]
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ c j / a j) = 3 / 2 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> norm_num [c, a]
    · have h0 : c 0 / a 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ c j / a j :=
        Finset.le_sup' (fun j : Fin 2 ↦ c j / a j) (Finset.mem_univ 0)
      have hc0 : c 0 / a 0 = 3 / 2 := by norm_num [c, a]
      linarith
  have hfeas : ∃ y z u, IsKnapsackMcCormickLPFeasible a aBar 1 1 y z u :=
    ⟨0, ![0, 1], 0, by norm_num [a, aBar, dotProduct],
      by norm_num [Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num,
      fun _ ↦ le_rfl,
      fun i ↦ by fin_cases i <;> norm_num,
      fun _ ↦ ⟨le_rfl, zero_le_one⟩,
      fun _ ↦ le_rfl⟩
  obtain ⟨_, _, _, μ, lam, α, β, γ, t, s, _, _, hopt, _⟩ :=
    exists_knapsackMcCormickLP_and_regretDual_optimal (c := c) hfeas
  refine ⟨⟨μ, lam, α, β, γ, t, s, hopt⟩, fun μ' lam' α' β' γ' t' s' hopt' ↦ ?_⟩
  have heq := thm_boundforMu_tight_of_le_card_sub_one (i₀ := (0 : Fin 2))
    (by rw [hsup]; norm_num [c, a]) (by norm_num) (by norm_num [a]) (by norm_num)
    (by norm_num) ha hc haBar hopt'
  norm_num [c, a] at heq
  exact heq

/-- **Sharpness counterexample for `0 < b`**: at capacity `b = 0` (`Γ = 0`, `c = ![1, 0]`,
`a = ![1, 1]`, `aBar = 0`), the dual solution `μ = 2` (with all other multipliers zero) is optimal
for the knapsack regret dual LP yet strictly exceeds `max_j (c j / a j) = 1`. -/
theorem exists_knapsackRegretDualOptimal_mu_gt_at_zero_rhs :
    ∃ (c a aBar : Fin 2 → ℝ) (μ lam : ℝ) (α β γ t s : Fin 2 → ℝ),
      (∀ i, 0 < a i) ∧ (∀ i, 0 ≤ c i) ∧ (∀ i, 0 ≤ aBar i) ∧
      IsKnapsackRegretDualOptimal c a aBar 0 0 μ lam α β γ t s ∧
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ c j / a j) < μ := by
  let c : Fin 2 → ℝ := ![1, 0]
  let a : Fin 2 → ℝ := ![1, 1]
  refine ⟨c, a, 0, 2, 0, 0, 0, 0, 0, 0,
    fun i ↦ by fin_cases i <;> norm_num [a],
    fun i ↦ by fin_cases i <;> norm_num [c],
    fun _ ↦ le_rfl, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun i ↦ by fin_cases i <;> norm_num [c, a],
      fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  · intro μ' lam' α' β' γ' t' s' hd'
    have hnonmu := knapsackRegretDual_nonmu_nonneg (Γ := 0) (by norm_num) (by norm_num) hd'
    simp only [knapsackRegretDualObj_def, mul_zero, zero_add, add_zero, Pi.zero_apply,
      Finset.sum_const_zero] at hnonmu ⊢
    exact hnonmu
  · have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ c j / a j) ≤ 1 := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> norm_num [c, a]
    linarith

/-- **Sharpness counterexample for `0 ≤ aBar`**: when a weight deviation is negative
(`aBar = ![-1 / 2, 0]`, `a = ![1, 1]`, `c = ![1, 0]`, `b = 1 / 4`, `Γ = 1`), the regret dual LP
admits an optimal solution and every optimal dual solution satisfies
`μ ≥ 2 > 1 = max_j (c j / a j)`. -/
theorem exists_knapsackRegretDualOptimal_mu_gt_of_neg_aBar :
    ∃ (c a aBar : Fin 2 → ℝ) (b Γ : ℝ),
      0 < b ∧ 0 ≤ Γ ∧ Γ < Fintype.card (Fin 2) ∧
      (∀ i, 0 < a i) ∧ (∀ i, 0 ≤ c i) ∧
      (∃ μ lam α β γ t s, IsKnapsackRegretDualOptimal c a aBar b Γ μ lam α β γ t s) ∧
      ∀ μ lam α β γ t s,
        IsKnapsackRegretDualOptimal c a aBar b Γ μ lam α β γ t s →
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin 2 ↦ c j / a j) < μ := by
  let c : Fin 2 → ℝ := ![1, 0]
  let a : Fin 2 → ℝ := ![1, 1]
  let aBar : Fin 2 → ℝ := ![-1 / 2, 0]
  refine ⟨c, a, aBar, 1 / 4, 1, by norm_num, by norm_num, by norm_num,
    fun i ↦ by fin_cases i <;> norm_num [a],
    fun i ↦ by fin_cases i <;> norm_num [c], ?_, ?_⟩
  · have hfeas : ∃ y z u, IsKnapsackMcCormickLPFeasible a aBar (1 / 4) 1 y z u :=
      ⟨![1 / 2, 0], ![1, 0], ![1 / 2, 0],
        by norm_num [a, aBar, dotProduct, Fin.sum_univ_two],
        by norm_num [Fin.sum_univ_two],
        fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num⟩
    obtain ⟨_, _, _, μ, lam, α, β, γ, t, s, _, _, hopt, _⟩ :=
      exists_knapsackMcCormickLP_and_regretDual_optimal (c := c) hfeas
    exact ⟨μ, lam, α, β, γ, t, s, hopt⟩
  · intro μ lam α β γ t s hopt
    have hcand : IsKnapsackRegretDualFeasible c a aBar 2 0 0 ![1, 0] 0 0 0 :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [c, a],
        fun i ↦ by fin_cases i <;> norm_num [aBar],
        fun _ ↦ by norm_num, by norm_num,
        fun _ ↦ le_rfl, fun i ↦ by fin_cases i <;> norm_num,
        fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    have hobj_le : knapsackRegretDualObj (1 / 4) 1 μ lam γ t s ≤ 1 / 2 := by
      have h := hopt.2 2 0 0 ![1, 0] 0 0 0 hcand
      have h2 : knapsackRegretDualObj (1 / 4) 1 2 0 (0 : Fin 2 → ℝ) 0 0 = 1 / 2 := by
        norm_num [knapsackRegretDualObj_def]
      linarith
    have hmc' : IsKnapsackMcCormickLPFeasible a aBar (3 / 8) 1 ![3 / 4, 0] ![1, 0] ![3 / 4, 0] :=
      ⟨by norm_num [a, aBar, dotProduct, Fin.sum_univ_two],
        by norm_num [Fin.sum_univ_two],
        fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num,
        fun i ↦ by fin_cases i <;> norm_num⟩
    have hwd' := knapsackRegret_weak_duality (c := c) hmc' hopt.1
    have hcval' : c ⬝ᵥ (![3 / 4, 0] : Fin 2 → ℝ) = 3 / 4 := by
      norm_num [c, dotProduct, Fin.sum_univ_two]
    rw [hcval'] at hwd'
    simp only [knapsackRegretDualObj_def] at hobj_le hwd'
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ c j / a j) ≤ 1 := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      fin_cases j <;> norm_num [c, a]
    linarith

end Witnesses

end Papers.arxiv_2011_14875
