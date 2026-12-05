module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchi Chawla, Kira Goldner, Anna R.
   Karlin, J. Benjamin Miller, "Non-Adaptive Matroid Prophet Inequalities", arXiv:2011.09406,
   https://arxiv.org/abs/2011.09406. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.Matroid.Closure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Combinatorics.Matroid.Rank

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Non-Adaptive Matroid Prophet Inequalities

This module defines the core mathematical objects from Section 2 (`sec:prelim`) and Section 5
(`sec:graphic`) of Chawla–Goldner–Karlin–Miller, *Non-Adaptive Matroid Prophet Inequalities*
(`arXiv:2011.09406`):

## Main definitions

* `matroidPolytope`: the matroid independence polytope
  `𝒫_M = { p : E → ℝ | (∀ e, 0 ≤ p e) ∧ ∀ S : Finset E, ∑ e ∈ S, p e ≤ M.rk S }`
  (`main.tex:491-493`).
* `optVal` and `opt`: the prophet's offline maximum independent-set weight and its expectation
  `OPT(X, M) = E[max_{I ∈ ℐ} ∑_{i ∈ I} X_i]` (`main.tex:495-497`).
* `ThresholdRule`, `greedyThresholdSelect`, `algVal`, and `alg`: non-adaptive threshold rules,
  online greedy selection in an arrival order, and expected algorithm value `ALG(X, M, T)`
  (`main.tex:499-501`).
* `bernoulliSubsetWeight` and `blockingProb`: the Bernoulli active-set probability measure and
  blocking probability `b_i(S) = Pr[i ∈ span(R_p(S \ {i}))]` (`main.tex:789-795`).

## Main results

* `convexHull_indep_subset_matroidPolytope`: every convex combination of independent-set
  indicator vectors belongs to `matroidPolytope M`.
* `mem_greedyThresholdSelect_of_notMem_closure`: any active ground element not spanned by the
  other active elements is selected by the greedy online algorithm under every arrival order.
* `measure_mem_closure_eq_blockingProb`: exact identity between `blockingProb` and the measure
  of the spanning event under mutually independent events.
* `alg_ge_sum_expected_unblocked`: for every arrival order, the expected value of a non-adaptive
  threshold algorithm is at least the sum over ground elements of each element's expected accepted
  value times its unblocked probability `1 - b_e`.
-/

public section

namespace Papers.arxiv_2011_09406

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Pointwise

section MatroidPolytope

variable {E : Type*}

/-- The matroid independence polytope `𝒫_M` (`main.tex:491-493`): nonnegative vectors `p : E → ℝ`
satisfying `∑ e ∈ S, p e ≤ M.rk S` for every finite subset `S : Finset E`. -/
def matroidPolytope (M : Matroid E) : Set (E → ℝ) :=
  {p | (∀ e, 0 ≤ p e) ∧ ∀ S : Finset E, ∑ e ∈ S, p e ≤ (M.rk (S : Set E) : ℝ)}

/-- Membership characterization for `matroidPolytope`. -/
lemma mem_matroidPolytope_iff {M : Matroid E} {p : E → ℝ} :
    p ∈ matroidPolytope M ↔
      (∀ e, 0 ≤ p e) ∧ ∀ S : Finset E, ∑ e ∈ S, p e ≤ (M.rk (S : Set E) : ℝ) :=
  Iff.rfl

/-- Every coordinate of a vector in `matroidPolytope M` is nonnegative. -/
lemma mem_matroidPolytope_nonneg {M : Matroid E} {p : E → ℝ}
    (hp : p ∈ matroidPolytope M) (e : E) : 0 ≤ p e :=
  hp.1 e

/-- Every finite subset sum of a vector in `matroidPolytope M` is bounded by the matroid rank. -/
lemma sum_le_rk_of_mem_matroidPolytope {M : Matroid E} {p : E → ℝ}
    (hp : p ∈ matroidPolytope M) (S : Finset E) :
    ∑ e ∈ S, p e ≤ (M.rk (S : Set E) : ℝ) :=
  hp.2 S

/-- Every coordinate of a vector in `matroidPolytope M` is at most `1`. -/
lemma mem_matroidPolytope_le_one {M : Matroid E} {p : E → ℝ}
    (hp : p ∈ matroidPolytope M) (e : E) : p e ≤ 1 := by
  have h1 := hp.2 {e}
  simp only [Finset.sum_singleton, Finset.coe_singleton] at h1
  have hrk : M.rk ({e} : Set E) ≤ 1 := by
    simpa [Set.ncard_singleton] using M.rk_le_ncard (Set.finite_singleton e)
  exact h1.trans (by exact_mod_cast hrk)

/-- Any element outside the ground set `M.E` has coordinate `0` in `matroidPolytope M`. -/
lemma mem_matroidPolytope_eq_zero_of_notMem {M : Matroid E} {p : E → ℝ}
    (hp : p ∈ matroidPolytope M) {e : E} (he : e ∉ M.E) : p e = 0 := by
  have h1 := hp.2 {e}
  simp only [Finset.sum_singleton, Finset.coe_singleton] at h1
  have hrk : M.rk ({e} : Set E) = 0 := by
    rw [← M.rk_inter_ground]
    have hdisj : ({e} : Set E) ∩ M.E = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro rfl
      exact he
    rw [hdisj, M.rk_empty]
  rw [hrk, Nat.cast_zero] at h1
  linarith [hp.1 e]

/-- Any loop of `M` has coordinate `0` in `matroidPolytope M`. -/
lemma mem_matroidPolytope_eq_zero_of_isLoop {M : Matroid E} {p : E → ℝ}
    (hp : p ∈ matroidPolytope M) {e : E} (he : M.IsLoop e) : p e = 0 := by
  have h1 := hp.2 {e}
  simp only [Finset.sum_singleton, Finset.coe_singleton] at h1
  have hsub : ({e} : Set E) ⊆ M.closure ∅ := Set.singleton_subset_iff.mpr he
  have hcl_fin : M.IsRkFinite (M.closure ∅) := (M.isRkFinite_of_finite Set.finite_empty).closure
  have hrk_le : M.rk ({e} : Set E) ≤ M.rk (M.closure ∅) := M.rk_mono_of_isRkFinite hcl_fin hsub
  rw [M.rk_closure_eq, M.rk_empty] at hrk_le
  have hrk : M.rk ({e} : Set E) = 0 := Nat.eq_zero_of_le_zero hrk_le
  rw [hrk, Nat.cast_zero] at h1
  linarith [hp.1 e]

/-- The indicator vector of any independent set lies in `matroidPolytope M`. -/
theorem indicator_mem_matroidPolytope {M : Matroid E} {I : Set E} (hI : M.Indep I) :
    Set.indicator I (1 : E → ℝ) ∈ matroidPolytope M := by
  classical
  refine ⟨fun e ↦ ?_, fun S ↦ ?_⟩
  · by_cases he : e ∈ I <;> simp [Set.indicator, he]
  · have hsum : ∑ e ∈ S, Set.indicator I (1 : E → ℝ) e = ((I ∩ (S : Set E)).ncard : ℝ) := by
      have hcard : (I ∩ (S : Set E)).ncard = (S.filter (· ∈ I)).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext e
        simp [and_comm]
      rw [hcard, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : e ∈ I <;> simp [Set.indicator, he]
    rw [hsum]
    have hIS : M.Indep (I ∩ (S : Set E)) := hI.subset Set.inter_subset_left
    have hcard : (I ∩ (S : Set E)).ncard ≤ M.rk (S : Set E) := by
      rw [← hIS.rk_eq_ncard]
      exact M.rk_mono_of_isRkFinite (M.isRkFinite_of_finite S.finite_toSet) Set.inter_subset_right
    exact_mod_cast hcard

/-- The matroid independence polytope is convex. -/
theorem convex_matroidPolytope (M : Matroid E) : Convex ℝ (matroidPolytope M) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun e ↦ ?_, fun S ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.1 e, hy.1 e]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2 S, hy.2 S]

/-- Every convex combination of independent-set indicators belongs to `matroidPolytope M`. -/
theorem convexHull_indep_subset_matroidPolytope (M : Matroid E) :
    convexHull ℝ ((fun I : Set E ↦ Set.indicator I (1 : E → ℝ)) '' {I | M.Indep I}) ⊆
      matroidPolytope M := by
  refine convexHull_min ?_ (convex_matroidPolytope M)
  rintro _ ⟨I, hI, rfl⟩
  exact indicator_mem_matroidPolytope hI

/-- Scaling a vector in `matroidPolytope M` by `c ≥ 0` satisfies the scaled rank inequalities. -/
lemma mem_smul_matroidPolytope_bounds {M : Matroid E} {c : ℝ} (hc : 0 ≤ c) {p : E → ℝ}
    (hp : p ∈ c • matroidPolytope M) :
    (∀ e, 0 ≤ p e) ∧ (∀ e, p e ≤ c) ∧
      ∀ S : Finset E, ∑ e ∈ S, p e ≤ c * (M.rk (S : Set E) : ℝ) := by
  rcases hp with ⟨q, hq, rfl⟩
  refine ⟨fun e ↦ mul_nonneg hc (hq.1 e), fun e ↦ ?_, fun S ↦ ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul] using
      mul_le_mul_of_nonneg_left (mem_matroidPolytope_le_one hq e) hc
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hq.2 S) hc

/-- A loop has coordinate `0` in any scalar multiple `c • matroidPolytope M`. -/
lemma mem_smul_matroidPolytope_eq_zero_of_isLoop {M : Matroid E} {c : ℝ} {p : E → ℝ}
    (hp : p ∈ c • matroidPolytope M) {e : E} (he : M.IsLoop e) : p e = 0 := by
  rcases hp with ⟨q, hq, rfl⟩
  simp [Pi.smul_apply, smul_eq_mul, mem_matroidPolytope_eq_zero_of_isLoop hq he]

/-- An element outside `M.E` has coordinate `0` in `c • matroidPolytope M`. -/
lemma mem_smul_matroidPolytope_eq_zero_of_notMem {M : Matroid E} {c : ℝ} {p : E → ℝ}
    (hp : p ∈ c • matroidPolytope M) {e : E} (he : e ∉ M.E) : p e = 0 := by
  rcases hp with ⟨q, hq, rfl⟩
  simp [Pi.smul_apply, smul_eq_mul, mem_matroidPolytope_eq_zero_of_notMem hq he]

end MatroidPolytope

section ThresholdRules

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A deterministic non-adaptive threshold rule for a single item (`main.tex:499`): accept values
`≥ τ`, accept values `> τ`, or never accept (`T_i = ∞`). -/
inductive ThresholdRule : Type
  /-- Accept when the realized value is at least `τ`. -/
  | ge (τ : ℝ)
  /-- Accept when the realized value is strictly greater than `τ`. -/
  | gt (τ : ℝ)
  /-- Never accept (corresponds to setting `T_i = ∞`). -/
  | never

/-- Acceptance predicate of a `ThresholdRule` on a real value `x`. -/
@[expose] def ThresholdRule.accepts : ThresholdRule → ℝ → Prop
  | .ge τ, x => τ ≤ x
  | .gt τ, x => τ < x
  | .never, _ => False

/-- Convert an extended threshold `T : WithTop ℝ` into a `ThresholdRule`, mapping finite `τ` to
`ge τ` and `⊤` (`∞`) to `never`. -/
@[expose] def ThresholdRule.ofWithTop : WithTop ℝ → ThresholdRule
  | (τ : ℝ) => .ge τ
  | ⊤ => .never

/-- Acceptance characterization for `ThresholdRule.ge`. -/
@[simp] lemma ThresholdRule.accepts_ge (τ x : ℝ) :
    (ThresholdRule.ge τ).accepts x ↔ τ ≤ x :=
  Iff.rfl

/-- Acceptance characterization for `ThresholdRule.gt`. -/
@[simp] lemma ThresholdRule.accepts_gt (τ x : ℝ) :
    (ThresholdRule.gt τ).accepts x ↔ τ < x :=
  Iff.rfl

/-- `ThresholdRule.never` never accepts any value. -/
@[simp] lemma ThresholdRule.not_accepts_never (x : ℝ) :
    ¬ ThresholdRule.never.accepts x :=
  not_false

/-- `ThresholdRule.ofWithTop` on a finite real threshold `τ` is `ThresholdRule.ge τ`. -/
@[simp] lemma ThresholdRule.ofWithTop_coe (τ : ℝ) :
    ThresholdRule.ofWithTop (τ : WithTop ℝ) = .ge τ :=
  rfl

/-- `ThresholdRule.ofWithTop ⊤` is `ThresholdRule.never`. -/
@[simp] lemma ThresholdRule.ofWithTop_top :
    ThresholdRule.ofWithTop ⊤ = .never :=
  rfl

/-- The acceptance set `{x | r.accepts x}` is measurable for every `ThresholdRule`. -/
lemma ThresholdRule.measurableSet_accepts (r : ThresholdRule) :
    MeasurableSet {x : ℝ | r.accepts x} := by
  cases r with
  | ge τ => exact measurableSet_Ici
  | gt τ => exact measurableSet_Ioi
  | never => exact MeasurableSet.empty

/-- Preimage of `r.accepts` under a measurable real random variable is measurable. -/
lemma ThresholdRule.measurableSet_preimage (r : ThresholdRule) {Y : Ω → ℝ}
    (hY : Measurable Y) : MeasurableSet {ω | r.accepts (Y ω)} :=
  r.measurableSet_accepts.preimage hY

end ThresholdRules

section GreedySelection

variable {E : Type*}

/-- One step of the online greedy non-adaptive threshold algorithm: accept arriving element `e`
iff it passes its threshold rule `τ e` and remains independent with the currently accepted set. -/
noncomputable def greedyStep (M : Matroid E) (τ : E → ThresholdRule) (x : E → ℝ)
    (acc : Finset E) (e : E) : Finset E := by
  classical
  exact if (τ e).accepts (x e) ∧ M.Indep (insert e (acc : Set E)) then insert e acc else acc

/-- The independent set selected by the non-adaptive threshold algorithm with rules `τ` when items
arrive in order `order` (`main.tex:499-501`). -/
noncomputable def greedyThresholdSelect (M : Matroid E) (τ : E → ThresholdRule)
    (order : List E) (x : E → ℝ) : Finset E :=
  order.foldl (greedyStep M τ x) ∅

/-- `greedyStep` preserves subset monotonicity. -/
private lemma subset_greedyStep (M : Matroid E) (τ : E → ThresholdRule) (x : E → ℝ)
    (acc : Finset E) (e : E) : acc ⊆ greedyStep M τ x acc e := by
  classical
  unfold greedyStep
  split_ifs
  · exact Finset.subset_insert e acc
  · exact Finset.Subset.rfl

/-- `greedyStep` preserves independence. -/
private lemma indep_greedyStep {M : Matroid E} {τ : E → ThresholdRule} {x : E → ℝ}
    {acc : Finset E} (hacc : M.Indep (acc : Set E)) (e : E) :
    M.Indep ((greedyStep M τ x acc e : Finset E) : Set E) := by
  classical
  unfold greedyStep
  split_ifs with h
  · simpa using h.2
  · exact hacc

/-- `greedyStep` only adds elements that pass their threshold rule. -/
private lemma greedyStep_subset_active {M : Matroid E} {τ : E → ThresholdRule} {x : E → ℝ}
    {acc : Finset E} (hacc : ∀ j ∈ acc, (τ j).accepts (x j)) (e : E) :
    ∀ j ∈ greedyStep M τ x acc e, (τ j).accepts (x j) := by
  classical
  unfold greedyStep
  split_ifs with h
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact h.1
    · exact hacc j hj'
  · exact hacc

/-- `greedyStep` only adds elements from `order`. -/
private lemma foldl_greedyStep_subset_union (M : Matroid E) (τ : E → ThresholdRule) (x : E → ℝ)
    (acc : Finset E) (l : List E) :
    ∀ j ∈ l.foldl (greedyStep M τ x) acc, j ∈ acc ∨ j ∈ l := by
  induction l generalizing acc with
  | nil =>
    intro j hj
    exact Or.inl hj
  | cons a t ih =>
    intro j hj
    simp only [List.foldl_cons] at hj
    rcases ih (greedyStep M τ x acc a) j hj with hstep | ht
    · classical
      unfold greedyStep at hstep
      split_ifs at hstep with h
      · rcases Finset.mem_insert.mp hstep with rfl | ha
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl ha
      · exact Or.inl hstep
    · exact Or.inr (List.mem_cons_of_mem a ht)

/-- Monotonicity of `List.foldl` for `greedyStep`: initial elements remain selected. -/
private lemma subset_foldl_greedyStep (M : Matroid E) (τ : E → ThresholdRule) (x : E → ℝ)
    (acc : Finset E) (l : List E) : acc ⊆ l.foldl (greedyStep M τ x) acc := by
  induction l generalizing acc with
  | nil => exact Finset.Subset.rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact (subset_greedyStep M τ x acc a).trans (ih (greedyStep M τ x acc a))

/-- Independence invariant for `List.foldl (greedyStep ...)`. -/
private lemma indep_foldl_greedyStep {M : Matroid E} {τ : E → ThresholdRule} {x : E → ℝ}
    {acc : Finset E} (hacc : M.Indep (acc : Set E)) (l : List E) :
    M.Indep ((l.foldl (greedyStep M τ x) acc : Finset E) : Set E) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (indep_greedyStep hacc a)

/-- Activity invariant for `List.foldl (greedyStep ...)`. -/
private lemma foldl_greedyStep_active {M : Matroid E} {τ : E → ThresholdRule} {x : E → ℝ}
    {acc : Finset E} (hacc : ∀ j ∈ acc, (τ j).accepts (x j)) (l : List E) :
    ∀ j ∈ l.foldl (greedyStep M τ x) acc, (τ j).accepts (x j) := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih (greedyStep_subset_active hacc a)

/-- The set selected by `greedyThresholdSelect` is always independent in `M`. -/
theorem greedyThresholdSelect_indep (M : Matroid E) (τ : E → ThresholdRule) (order : List E)
    (x : E → ℝ) : M.Indep (greedyThresholdSelect M τ order x : Set E) :=
  indep_foldl_greedyStep (by simp) order

/-- Every element selected by `greedyThresholdSelect` passes its threshold rule. -/
theorem greedyThresholdSelect_accepts (M : Matroid E) (τ : E → ThresholdRule) (order : List E)
    (x : E → ℝ) {e : E} (he : e ∈ greedyThresholdSelect M τ order x) :
    (τ e).accepts (x e) :=
  foldl_greedyStep_active (by simp) order e he

/-- Any ground element `e ∈ order` that passes its threshold rule and is not spanned by the other
active elements is necessarily selected by `greedyThresholdSelect`. -/
theorem mem_greedyThresholdSelect_of_notMem_closure (M : Matroid E) (τ : E → ThresholdRule)
    {order : List E} (hnodup : order.Nodup) {x : E → ℝ} {e : E}
    (he_ord : e ∈ order) (he_E : e ∈ M.E) (he_acc : (τ e).accepts (x e))
    (he_unblocked : e ∉ M.closure {j : E | j ≠ e ∧ (τ j).accepts (x j)}) :
    e ∈ greedyThresholdSelect M τ order x := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he_ord
  have he_not_l₁ : e ∉ l₁ := by
    have hnd := (List.nodup_append.mp hnodup).2.2
    intro hmem
    exact hnd e hmem e (List.mem_cons_self ..) rfl
  unfold greedyThresholdSelect
  rw [List.foldl_append, List.foldl_cons]
  set acc := l₁.foldl (greedyStep M τ x) ∅
  have hacc_indep : M.Indep (acc : Set E) := indep_foldl_greedyStep (by simp) l₁
  have hacc_sub : (acc : Set E) ⊆ {j : E | j ≠ e ∧ (τ j).accepts (x j)} := by
    intro j hj
    have hj_mem : j ∈ acc := hj
    refine ⟨?_, foldl_greedyStep_active (by simp) l₁ j hj_mem⟩
    intro hje
    subst hje
    rcases foldl_greedyStep_subset_union M τ x ∅ l₁ j hj_mem with h0 | hl₁
    · exact absurd h0 (Finset.notMem_empty j)
    · exact he_not_l₁ hl₁
  have he_not_cl : e ∉ M.closure (acc : Set E) :=
    fun h ↦ he_unblocked (M.closure_mono hacc_sub h)
  have he_not_acc : e ∉ (acc : Set E) :=
    fun h ↦ he_not_cl (M.subset_closure _ hacc_indep.subset_ground h)
  have hins_indep : M.Indep (insert e (acc : Set E)) :=
    (hacc_indep.insert_indep_iff_of_notMem he_not_acc).mpr ⟨he_E, he_not_cl⟩
  have hstep : e ∈ greedyStep M τ x acc e := by
    classical
    unfold greedyStep
    simp [he_acc, hins_indep]
  exact subset_foldl_greedyStep M τ x (greedyStep M τ x acc e) l₂ hstep

/-- Any element `e ∈ order` that passes its threshold and remains independent with the final
selected set must already belong to `greedyThresholdSelect M τ order x` (maximality of greedy). -/
theorem mem_greedyThresholdSelect_of_indep_insert (M : Matroid E) (τ : E → ThresholdRule)
    {order : List E} {x : E → ℝ} {e : E} (he_ord : e ∈ order) (he_acc : (τ e).accepts (x e))
    (hind : M.Indep (insert e (greedyThresholdSelect M τ order x : Set E))) :
    e ∈ greedyThresholdSelect M τ order x := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he_ord
  unfold greedyThresholdSelect at hind ⊢
  rw [List.foldl_append, List.foldl_cons] at hind ⊢
  set acc := l₁.foldl (greedyStep M τ x) ∅
  have hacc_sub : (acc : Set E) ⊆
      ((l₂.foldl (greedyStep M τ x) (greedyStep M τ x acc e) : Finset E) : Set E) := by
    exact Finset.coe_subset.mpr ((subset_greedyStep M τ x acc e).trans
      (subset_foldl_greedyStep M τ x _ l₂))
  have hins_indep : M.Indep (insert e (acc : Set E)) :=
    hind.subset (Set.insert_subset_insert hacc_sub)
  have hstep : e ∈ greedyStep M τ x acc e := by
    classical
    unfold greedyStep
    simp [he_acc, hins_indep]
  exact subset_foldl_greedyStep M τ x (greedyStep M τ x acc e) l₂ hstep

/-- Every element in `greedyThresholdSelect M τ order x` belongs to `order`. -/
lemma greedyThresholdSelect_subset_order (M : Matroid E) (τ : E → ThresholdRule)
    (order : List E) (x : E → ℝ) {e : E} (he : e ∈ greedyThresholdSelect M τ order x) :
    e ∈ order := by
  rcases foldl_greedyStep_subset_union M τ x ∅ order e he with h0 | hl
  · exact absurd h0 (Finset.notMem_empty e)
  · exact hl

/-- Greedy selection on an appended list `l₁ ++ l₂` restricts on `l₁` to greedy selection on `l₁`
whenever `l₁` and `l₂` are disjoint. -/
lemma mem_greedyThresholdSelect_append_iff_of_mem_left (M : Matroid E) (τ : E → ThresholdRule)
    {l₁ l₂ : List E} (hdisj : ∀ e ∈ l₁, e ∉ l₂) (x : E → ℝ) {e : E} (he : e ∈ l₁) :
    e ∈ greedyThresholdSelect M τ (l₁ ++ l₂) x ↔ e ∈ greedyThresholdSelect M τ l₁ x := by
  unfold greedyThresholdSelect
  rw [List.foldl_append]
  constructor
  · intro hmem
    rcases foldl_greedyStep_subset_union M τ x _ l₂ e hmem with h1 | h2
    · exact h1
    · exact absurd h2 (hdisj e he)
  · intro hmem
    exact subset_foldl_greedyStep M τ x _ l₂ hmem

/-- `greedyStep` depends only on which elements pass their thresholds. -/
private lemma greedyStep_congr_accepts (M : Matroid E) (τ : E → ThresholdRule) {x y : E → ℝ}
    (hxy : ∀ j, (τ j).accepts (x j) ↔ (τ j).accepts (y j)) (acc : Finset E) (e : E) :
    greedyStep M τ x acc e = greedyStep M τ y acc e := by
  classical
  simp only [greedyStep, hxy e]

/-- `greedyThresholdSelect` depends only on which elements pass their respective thresholds. -/
lemma greedyThresholdSelect_congr_rule (M : Matroid E) {τ₁ τ₂ : E → ThresholdRule}
    (order : List E) {x y : E → ℝ}
    (hxy : ∀ j, (τ₁ j).accepts (x j) ↔ (τ₂ j).accepts (y j)) :
    greedyThresholdSelect M τ₁ order x = greedyThresholdSelect M τ₂ order y := by
  unfold greedyThresholdSelect
  have hstep : greedyStep M τ₁ x = greedyStep M τ₂ y := by
    funext acc e
    classical
    simp only [greedyStep, hxy e]
  rw [hstep]

/-- `greedyThresholdSelect` depends only on which elements pass their thresholds. -/
lemma greedyThresholdSelect_congr_accepts (M : Matroid E) (τ : E → ThresholdRule)
    (order : List E) {x y : E → ℝ} (hxy : ∀ j, (τ j).accepts (x j) ↔ (τ j).accepts (y j)) :
    greedyThresholdSelect M τ order x = greedyThresholdSelect M τ order y :=
  greedyThresholdSelect_congr_rule M order hxy

/-- Realized value obtained by the non-adaptive threshold algorithm (`main.tex:501`). -/
noncomputable def algVal (M : Matroid E) (τ : E → ThresholdRule) (order : List E)
    (x : E → ℝ) : ℝ :=
  ∑ e ∈ greedyThresholdSelect M τ order x, x e

/-- Characterization of `algVal` as the sum over the greedy selected set. -/
theorem algVal_eq_sum (M : Matroid E) (τ : E → ThresholdRule) (order : List E) (x : E → ℝ) :
    algVal M τ order x = ∑ e ∈ greedyThresholdSelect M τ order x, x e := by
  rfl

/-- `algVal` is nonnegative for nonnegative weights `x`. -/
lemma algVal_nonneg (M : Matroid E) (τ : E → ThresholdRule) (order : List E) {x : E → ℝ}
    (hx : ∀ e, 0 ≤ x e) : 0 ≤ algVal M τ order x :=
  Finset.sum_nonneg fun e _ ↦ hx e

end GreedySelection

section OptAndAlg

variable {E : Type*} [Fintype E] {Ω : Type*} [MeasurableSpace Ω]

/-- The finite set of all independent `Finset`s of `M`. -/
noncomputable def indepFinsets (M : Matroid E) : Finset (Finset E) := by
  classical
  exact Finset.univ.filter (fun I : Finset E ↦ M.Indep (I : Set E))

/-- Membership in `indepFinsets M`. -/
lemma mem_indepFinsets_iff {M : Matroid E} {I : Finset E} :
    I ∈ indepFinsets M ↔ M.Indep (I : Set E) := by
  classical
  simp [indepFinsets]

/-- `indepFinsets M` is always nonempty since `∅` is independent. -/
lemma indepFinsets_nonempty (M : Matroid E) : (indepFinsets M).Nonempty :=
  ⟨∅, mem_indepFinsets_iff.mpr (by simp)⟩

/-- Offline prophet optimal weight on a realized weight vector `x : E → ℝ`:
`max_{I ∈ ℐ} ∑_{i ∈ I} x_i` (`main.tex:497`). -/
noncomputable def optVal (M : Matroid E) (x : E → ℝ) : ℝ :=
  (indepFinsets M).sup' (indepFinsets_nonempty M) (fun I ↦ ∑ e ∈ I, x e)

/-- `optVal` dominates the weight of every independent finset. -/
lemma sum_le_optVal {M : Matroid E} {x : E → ℝ} {I : Finset E} (hI : M.Indep (I : Set E)) :
    ∑ e ∈ I, x e ≤ optVal M x :=
  Finset.le_sup' (fun J : Finset E ↦ ∑ e ∈ J, x e) (mem_indepFinsets_iff.mpr hI)

/-- `optVal` is attained by some independent finset. -/
lemma exists_indep_sum_eq_optVal (M : Matroid E) (x : E → ℝ) :
    ∃ I : Finset E, M.Indep (I : Set E) ∧ ∑ e ∈ I, x e = optVal M x := by
  obtain ⟨I, hI, hmax⟩ :=
    Finset.exists_mem_eq_sup' (indepFinsets_nonempty M) (fun J : Finset E ↦ ∑ e ∈ J, x e)
  exact ⟨I, mem_indepFinsets_iff.mp hI, hmax.symm⟩

/-- `optVal` is always nonnegative (taking `I = ∅`). -/
lemma optVal_nonneg (M : Matroid E) (x : E → ℝ) : 0 ≤ optVal M x := by
  have h := sum_le_optVal (M := M) (x := x) (I := ∅) (by simp)
  simpa using h

/-- For nonnegative weights `x`, `optVal M x ≤ ∑ e, x e`. -/
lemma optVal_le_sum (M : Matroid E) {x : E → ℝ} (hx : ∀ e, 0 ≤ x e) :
    optVal M x ≤ ∑ e : E, x e := by
  obtain ⟨I, _, hI⟩ := exists_indep_sum_eq_optVal M x
  rw [← hI]
  exact Finset.sum_le_univ_sum_of_nonneg hx

/-- `algVal` never exceeds the offline prophet value `optVal`. -/
lemma algVal_le_optVal (M : Matroid E) (τ : E → ThresholdRule) (order : List E) (x : E → ℝ) :
    algVal M τ order x ≤ optVal M x :=
  sum_le_optVal (greedyThresholdSelect_indep M τ order x)

/-- Pointwise finite supremum of measurable real functions is measurable. -/
private lemma measurable_finset_sup' {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ S, Measurable (f i)) :
    Measurable (fun ω ↦ S.sup' hS (fun i ↦ f i ω)) := by
  classical
  induction S using Finset.induction with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have hEq : (fun ω ↦ (insert a s).sup' hS (fun i ↦ f i ω)) =
          fun ω ↦ max (f a ω) (s.sup' hs (fun i ↦ f i ω)) := by
        funext ω
        exact Finset.sup'_insert hs (fun i ↦ f i ω)
      rw [hEq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hse
      simpa using hf a (Finset.mem_singleton_self a)

/-- `optVal` is measurable when each coordinate `X e` is measurable. -/
lemma measurable_optVal (M : Matroid E) {X : E → Ω → ℝ} (hX : ∀ e, Measurable (X e)) :
    Measurable (fun ω ↦ optVal M (fun e ↦ X e ω)) := by
  unfold optVal
  refine measurable_finset_sup' (indepFinsets M) (indepFinsets_nonempty M) fun I _ ↦ ?_
  exact Finset.measurable_sum I fun e _ ↦ hX e

/-- `optVal` is integrable when each `X e` is measurable, nonnegative, and integrable. -/
lemma integrable_optVal (M : Matroid E) {μ : Measure Ω} {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) :
    Integrable (fun ω ↦ optVal M (fun e ↦ X e ω)) μ := by
  refine Integrable.mono' (integrable_finsetSum Finset.univ fun e _ ↦ hX_int e)
    (measurable_optVal M hX_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (optVal_nonneg M _)]
  exact optVal_le_sum M (fun e ↦ hX_nonneg e ω)

/-- The prophet's expected value `OPT(X, M) = E[max_{I ∈ ℐ} ∑_{i ∈ I} X_i]` (`main.tex:497`). -/
noncomputable def opt (M : Matroid E) (μ : Measure Ω) (X : E → Ω → ℝ) : ℝ :=
  ∫ ω, optVal M (fun e ↦ X e ω) ∂μ

/-- Integral expression for `opt`. -/
theorem opt_eq_integral (M : Matroid E) (μ : Measure Ω) (X : E → Ω → ℝ) :
    opt M μ X = ∫ ω, optVal M (fun e ↦ X e ω) ∂μ := by
  rfl

/-- `opt` is nonnegative. -/
lemma opt_nonneg (M : Matroid E) (μ : Measure Ω) (X : E → Ω → ℝ) : 0 ≤ opt M μ X :=
  integral_nonneg fun _ ↦ optVal_nonneg M _

omit [Fintype E] in
/-- For each finset `I`, the event that `greedyThresholdSelect` outputs `I` is measurable. -/
lemma measurableSet_greedyThresholdSelect_eq [Finite E] (M : Matroid E) (τ : E → ThresholdRule)
    (order : List E) {X : E → Ω → ℝ} (hX : ∀ e, Measurable (X e)) (I : Finset E) :
    MeasurableSet {ω | greedyThresholdSelect M τ order (fun e ↦ X e ω) = I} := by
  classical
  have := Fintype.ofFinite E
  let Aset : Finset E → Set Ω := fun S ↦
    (⋂ e ∈ S, {ω | (τ e).accepts (X e ω)}) ∩
      (⋂ e ∈ (Finset.univ \ S), {ω | ¬ (τ e).accepts (X e ω)})
  have hAmeas : ∀ S : Finset E, MeasurableSet (Aset S) := fun S ↦
    (MeasurableSet.biInter S.countable_toSet fun e _ ↦ (τ e).measurableSet_preimage (hX e)).inter
      (MeasurableSet.biInter (Finset.univ \ S).countable_toSet fun e _ ↦
        ((τ e).measurableSet_preimage (hX e)).compl)
  let indicatorVec : Finset E → E → ℝ := fun S e ↦
    match τ e with
    | .ge c => if e ∈ S then c else c - 1
    | .gt c => if e ∈ S then c + 1 else c
    | .never => 0
  let good : Finset (Finset E) :=
    Finset.univ.filter fun S : Finset E ↦
      (∀ e ∈ S, τ e ≠ .never) ∧ greedyThresholdSelect M τ order (indicatorVec S) = I
  have heq : {ω | greedyThresholdSelect M τ order (fun e ↦ X e ω) = I} =
      ⋃ S ∈ good, Aset S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hω
      let S : Finset E := Finset.univ.filter (fun e ↦ (τ e).accepts (X e ω))
      refine ⟨S, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_, ?_⟩
        · intro e heS hnever
          have hacc := (Finset.mem_filter.mp heS).2
          rw [hnever] at hacc
          exact hacc
        · rw [← hω]
          refine greedyThresholdSelect_congr_accepts M τ order fun j ↦ ?_
          have hjS : j ∈ S ↔ (τ j).accepts (X j ω) := by simp [S]
          cases hτ : τ j with
          | ge c =>
            simp only [indicatorVec, hτ, ThresholdRule.accepts]
            by_cases hjm : j ∈ S
            · have hacc := hjS.mp hjm
              rw [hτ] at hacc
              simp only [hjm, ↓reduceIte, le_refl, true_iff]
              exact hacc
            · have hnot : ¬ c ≤ X j ω := by
                intro hc
                exact hjm (hjS.mpr (by simpa [hτ, ThresholdRule.accepts] using hc))
              simp only [hjm, ↓reduceIte]
              exact ⟨fun h ↦ by linarith, fun h ↦ absurd h hnot⟩
          | gt c =>
            simp only [indicatorVec, hτ, ThresholdRule.accepts]
            by_cases hjm : j ∈ S
            · have hacc := hjS.mp hjm
              rw [hτ] at hacc
              simp only [hjm, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one, true_iff]
              exact hacc
            · have hnot : ¬ c < X j ω := by
                intro hc
                exact hjm (hjS.mpr (by simpa [hτ, ThresholdRule.accepts] using hc))
              simp only [hjm, ↓reduceIte, lt_self_iff_false, false_iff]
              exact hnot
          | never =>
            simp [ThresholdRule.accepts]
      · refine ⟨?_, ?_⟩
        · refine Set.mem_iInter₂.mpr fun e heS ↦ ?_
          exact (Finset.mem_filter.mp heS).2
        · refine Set.mem_iInter₂.mpr fun e heS ↦ ?_
          have hne : e ∉ S := (Finset.mem_sdiff.mp heS).2
          simpa [S] using hne
    · rintro ⟨S, hSgood, hωS⟩
      obtain ⟨_, _, hSsel⟩ := Finset.mem_filter.mp hSgood
      rw [← hSsel]
      refine greedyThresholdSelect_congr_accepts M τ order fun j ↦ ?_
      have hj_in : j ∈ S → (τ j).accepts (X j ω) := fun hj ↦
        Set.mem_iInter₂.mp hωS.1 j hj
      have hj_out : j ∉ S → ¬ (τ j).accepts (X j ω) := fun hj ↦
        Set.mem_iInter₂.mp hωS.2 j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
      cases hτ : τ j with
      | ge c =>
        simp only [indicatorVec, hτ, ThresholdRule.accepts]
        by_cases hjm : j ∈ S
        · have hacc := hj_in hjm
          rw [hτ] at hacc
          simp only [hjm, ↓reduceIte, le_refl, iff_true]
          exact hacc
        · have hnot := hj_out hjm
          rw [hτ] at hnot
          simp only [hjm, ↓reduceIte]
          exact ⟨fun h ↦ absurd h hnot, fun h ↦ by linarith⟩
      | gt c =>
        simp only [indicatorVec, hτ, ThresholdRule.accepts]
        by_cases hjm : j ∈ S
        · have hacc := hj_in hjm
          rw [hτ] at hacc
          simp only [hjm, ↓reduceIte, lt_add_iff_pos_right, zero_lt_one, iff_true]
          exact hacc
        · have hnot := hj_out hjm
          rw [hτ] at hnot
          simp only [hjm, ↓reduceIte, lt_self_iff_false, iff_false]
          exact hnot
      | never =>
        simp [ThresholdRule.accepts]
  rw [heq]
  exact MeasurableSet.biUnion good.countable_toSet fun S _ ↦ hAmeas S

omit [Fintype E] in
/-- `algVal` is measurable when every `X e` is measurable. -/
lemma measurable_algVal [Finite E] (M : Matroid E) (τ : E → ThresholdRule) (order : List E)
    {X : E → Ω → ℝ} (hX : ∀ e, Measurable (X e)) :
    Measurable (fun ω ↦ algVal M τ order (fun e ↦ X e ω)) := by
  classical
  have := Fintype.ofFinite E
  have hrewrite : (fun ω ↦ algVal M τ order (fun e ↦ X e ω)) =
      fun ω ↦ ∑ I : Finset E,
        Set.indicator {ω' | greedyThresholdSelect M τ order (fun e ↦ X e ω') = I}
          (fun ω' ↦ ∑ e ∈ I, X e ω') ω := by
    funext ω
    unfold algVal
    rw [Finset.sum_eq_single (greedyThresholdSelect M τ order (fun e ↦ X e ω))]
    · simp [Set.indicator]
    · intro I _ hne
      simp [Set.indicator, hne.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hrewrite]
  refine Finset.measurable_sum Finset.univ fun I _ ↦ ?_
  exact (Finset.measurable_sum I fun e _ ↦ hX e).indicator
    (measurableSet_greedyThresholdSelect_eq M τ order hX I)

omit [Fintype E] in
/-- `algVal` is integrable when every `X e` is measurable, nonnegative, and integrable. -/
lemma integrable_algVal [Finite E] (M : Matroid E) (τ : E → ThresholdRule) (order : List E)
    {μ : Measure Ω} {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) :
    Integrable (fun ω ↦ algVal M τ order (fun e ↦ X e ω)) μ := by
  have := Fintype.ofFinite E
  refine Integrable.mono' (integrable_optVal M hX_meas hX_nonneg hX_int)
    (measurable_algVal M τ order hX_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (algVal_nonneg M τ order (fun e ↦ hX_nonneg e ω))]
  exact algVal_le_optVal M τ order _

omit [Fintype E] in
/-- Expected value of the non-adaptive threshold algorithm `ALG(X, M, τ)` (`main.tex:501`). -/
noncomputable def alg (M : Matroid E) (μ : Measure Ω) (X : E → Ω → ℝ)
    (τ : E → ThresholdRule) (order : List E) : ℝ :=
  ∫ ω, algVal M τ order (fun e ↦ X e ω) ∂μ

omit [Fintype E] in
/-- Integral expression for `alg`. -/
theorem alg_eq_integral (M : Matroid E) (μ : Measure Ω) (X : E → Ω → ℝ)
    (τ : E → ThresholdRule) (order : List E) :
    alg M μ X τ order = ∫ ω, algVal M τ order (fun e ↦ X e ω) ∂μ := by
  rfl

/-- `alg` never exceeds `opt`. -/
theorem alg_le_opt (M : Matroid E) {μ : Measure Ω} {X : E → Ω → ℝ}
    (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) (τ : E → ThresholdRule) (order : List E) :
    alg M μ X τ order ≤ opt M μ X :=
  integral_mono (integrable_algVal M τ order hX_meas hX_nonneg hX_int)
    (integrable_optVal M hX_meas hX_nonneg hX_int)
    fun _ ↦ algVal_le_optVal M τ order _

end OptAndAlg

section BlockingProbabilityFinite

variable {E : Type*}

/-- Product Bernoulli probability weight of realizing exactly `A ⊆ T` when each `j ∈ T` is
independently active with probability `p j`. -/
noncomputable def bernoulliSubsetWeight (p : E → ℝ) (T A : Finset E) : ℝ := by
  classical
  exact (∏ j ∈ A, p j) * (∏ j ∈ T \ A, (1 - p j))

/-- Product formula for `bernoulliSubsetWeight`. -/
theorem bernoulliSubsetWeight_eq_prod [DecidableEq E] (p : E → ℝ) (T A : Finset E) :
    bernoulliSubsetWeight p T A = (∏ j ∈ A, p j) * (∏ j ∈ T \ A, (1 - p j)) := by
  classical
  unfold bernoulliSubsetWeight
  congr 1
  refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
  ext x
  simp

/-- `bernoulliSubsetWeight` is nonnegative when `p j ∈ [0, 1]` on `T`. -/
lemma bernoulliSubsetWeight_nonneg {p : E → ℝ} {T A : Finset E} (hAT : A ⊆ T)
    (hp0 : ∀ j ∈ T, 0 ≤ p j) (hp1 : ∀ j ∈ T, p j ≤ 1) :
    0 ≤ bernoulliSubsetWeight p T A := by
  classical
  unfold bernoulliSubsetWeight
  exact mul_nonneg (Finset.prod_nonneg fun j hj ↦ hp0 j (hAT hj))
    (Finset.prod_nonneg fun j hj ↦ sub_nonneg.mpr (hp1 j (Finset.mem_sdiff.mp hj).1))

/-- The product Bernoulli weights over all subsets `A ⊆ T` sum to `1`. -/
theorem sum_bernoulliSubsetWeight_eq_one (p : E → ℝ) (T : Finset E) :
    ∑ A ∈ T.powerset, bernoulliSubsetWeight p T A = 1 := by
  classical
  have h := Finset.prod_add (fun j ↦ p j) (fun j ↦ 1 - p j) T
  have h1 : ∏ j ∈ T, (p j + (1 - p j)) = 1 := by
    simp
  rw [h1] at h
  simpa [bernoulliSubsetWeight] using h.symm

/-- For any `j₀ ∈ T`, the total Bernoulli weight of subsets `A ⊆ T` containing `j₀` equals
`p j₀`. -/
theorem sum_bernoulliSubsetWeight_mem [DecidableEq E] (p : E → ℝ) {T : Finset E} {j₀ : E}
    (hj₀ : j₀ ∈ T) :
    ∑ A ∈ T.powerset.filter (fun A ↦ j₀ ∈ A), bernoulliSubsetWeight p T A = p j₀ := by
  classical
  have hbij : ∑ A ∈ T.powerset.filter (fun A ↦ j₀ ∈ A), bernoulliSubsetWeight p T A =
      ∑ B ∈ (T.erase j₀).powerset, bernoulliSubsetWeight p T (insert j₀ B) := by
    refine Finset.sum_bij (fun A _ ↦ A.erase j₀) ?_ ?_ ?_ ?_
    · intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAT, _⟩
      exact Finset.mem_powerset.mpr (Finset.erase_subset_erase j₀ (Finset.mem_powerset.mp hAT))
    · intro A₁ hA₁ A₂ hA₂ heq
      have h1 := (Finset.mem_filter.mp hA₁).2
      have h2 := (Finset.mem_filter.mp hA₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro B hB
      have hBT : B ⊆ T.erase j₀ := Finset.mem_powerset.mp hB
      have hjB : j₀ ∉ B := fun h ↦ (Finset.mem_erase.mp (hBT h)).1 rfl
      refine ⟨insert j₀ B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        Finset.mem_insert_self j₀ B⟩, Finset.erase_insert hjB⟩
      exact Finset.insert_subset hj₀ (hBT.trans (Finset.erase_subset j₀ T))
    · intro A hA
      rw [Finset.insert_erase (Finset.mem_filter.mp hA).2]
  rw [hbij]
  have hterm : ∀ B ∈ (T.erase j₀).powerset,
      bernoulliSubsetWeight p T (insert j₀ B) = p j₀ * bernoulliSubsetWeight p (T.erase j₀) B := by
    intro B hB
    have hBT : B ⊆ T.erase j₀ := Finset.mem_powerset.mp hB
    have hjB : j₀ ∉ B := fun h ↦ (Finset.mem_erase.mp (hBT h)).1 rfl
    unfold bernoulliSubsetWeight
    rw [Finset.prod_insert hjB, mul_assoc]
    congr 1
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_bernoulliSubsetWeight_eq_one, mul_one]

/-- Blocking probability `b_e(S) = Pr[e ∈ span(R_p(S \ {e}))]` (`main.tex:794`). -/
noncomputable def blockingProb (M : Matroid E) (p : E → ℝ) (S : Finset E) (e : E) : ℝ := by
  classical
  exact ∑ A ∈ (S.erase e).powerset,
    if e ∈ M.closure (A : Set E) then bernoulliSubsetWeight p (S.erase e) A else 0

/-- Sum formula for `blockingProb`. -/
theorem blockingProb_eq_sum [DecidableEq E] (M : Matroid E) (p : E → ℝ) (S : Finset E) (e : E) :
    blockingProb M p S e =
      ∑ A ∈ (S.erase e).powerset,
        let _ := Classical.dec (e ∈ M.closure (A : Set E))
        if e ∈ M.closure (A : Set E) then bernoulliSubsetWeight p (S.erase e) A else 0 := by
  classical
  unfold blockingProb
  refine Finset.sum_congr ?_ fun A _ ↦ ?_
  · congr 1
    ext x
    simp
  · congr 1
    · congr 1
      ext x
      simp

/-- Congruence of `blockingProb` when probability vectors agree on `S \ {e}`. -/
theorem blockingProb_congr (M : Matroid E) {p q : E → ℝ} {S : Finset E} {e : E}
    (hpq : ∀ j ∈ S, j ≠ e → p j = q j) :
    blockingProb M p S e = blockingProb M q S e := by
  classical
  unfold blockingProb
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  split_ifs with hcl
  · unfold bernoulliSubsetWeight
    have hAS : A ⊆ S.erase e := Finset.mem_powerset.mp hA
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_erase.mp (hAS hj)
      exact hpq j hj'.2 hj'.1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj' := Finset.mem_erase.mp (Finset.mem_sdiff.mp hj).1
      rw [hpq j hj'.2 hj'.1]
  · rfl

/-- `blockingProb` is nonnegative when `p j ∈ [0, 1]` on `S \ {e}`. -/
lemma blockingProb_nonneg (M : Matroid E) {p : E → ℝ} {S : Finset E} {e : E}
    (hp0 : ∀ j ∈ S, j ≠ e → 0 ≤ p j) (hp1 : ∀ j ∈ S, j ≠ e → p j ≤ 1) :
    0 ≤ blockingProb M p S e := by
  classical
  unfold blockingProb
  refine Finset.sum_nonneg fun A hA ↦ ?_
  split_ifs
  · exact bernoulliSubsetWeight_nonneg (Finset.mem_powerset.mp hA)
      (fun j hj ↦ hp0 j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
      (fun j hj ↦ hp1 j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  · exact le_rfl

/-- `blockingProb` is at most `1` when `p j ∈ [0, 1]` on `S \ {e}`. -/
lemma blockingProb_le_one (M : Matroid E) {p : E → ℝ} {S : Finset E} {e : E}
    (hp0 : ∀ j ∈ S, j ≠ e → 0 ≤ p j) (hp1 : ∀ j ∈ S, j ≠ e → p j ≤ 1) :
    blockingProb M p S e ≤ 1 := by
  classical
  rw [← sum_bernoulliSubsetWeight_eq_one p (S.erase e)]
  unfold blockingProb
  refine Finset.sum_le_sum fun A hA ↦ ?_
  split_ifs
  · exact le_rfl
  · exact bernoulliSubsetWeight_nonneg (Finset.mem_powerset.mp hA)
      (fun j hj ↦ hp0 j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
      (fun j hj ↦ hp1 j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)

/-- Union bound for `blockingProb`: if `e ∈ M.closure A` forces `A` to intersect `K ⊆ S` with
`e ∉ K`, then `blockingProb M p S e ≤ ∑ j ∈ K, p j`. -/
theorem blockingProb_le_sum_of_closure_imp_inter (M : Matroid E) {p : E → ℝ} {S K : Finset E}
    {e : E} (hKS : K ⊆ S) (heK : e ∉ K)
    (hp0 : ∀ j ∈ S, j ≠ e → 0 ≤ p j) (hp1 : ∀ j ∈ S, j ≠ e → p j ≤ 1)
    (himp : ∀ A : Finset E, A ⊆ S → e ∉ A → e ∈ M.closure (A : Set E) → ∃ j ∈ K, j ∈ A) :
    blockingProb M p S e ≤ ∑ j ∈ K, p j := by
  classical
  have hK : K ⊆ S.erase e := fun j hj ↦
    Finset.mem_erase.mpr ⟨fun hje ↦ heK (hje ▸ hj), hKS hj⟩
  have hp0' : ∀ j ∈ S.erase e, 0 ≤ p j := fun j hj ↦
    hp0 j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  have hp1' : ∀ j ∈ S.erase e, p j ≤ 1 := fun j hj ↦
    hp1 j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1
  unfold blockingProb
  have h1 : ∑ A ∈ (S.erase e).powerset,
        (if e ∈ M.closure (A : Set E) then bernoulliSubsetWeight p (S.erase e) A else 0) ≤
      ∑ A ∈ (S.erase e).powerset,
        ∑ j ∈ K, (if j ∈ A then bernoulliSubsetWeight p (S.erase e) A else 0) := by
    refine Finset.sum_le_sum fun A hA ↦ ?_
    have hAT : A ⊆ S.erase e := Finset.mem_powerset.mp hA
    have hw : 0 ≤ bernoulliSubsetWeight p (S.erase e) A :=
      bernoulliSubsetWeight_nonneg hAT hp0' hp1'
    split_ifs with hcl
    · have hAS : A ⊆ S := hAT.trans (Finset.erase_subset e S)
      have heA : e ∉ A := fun h ↦ (Finset.mem_erase.mp (hAT h)).1 rfl
      obtain ⟨j₀, hj₀K, hj₀A⟩ := himp A hAS heA hcl
      calc bernoulliSubsetWeight p (S.erase e) A
          = if j₀ ∈ A then bernoulliSubsetWeight p (S.erase e) A else 0 := by simp [hj₀A]
        _ ≤ ∑ j ∈ K, (if j ∈ A then bernoulliSubsetWeight p (S.erase e) A else 0) :=
            Finset.single_le_sum (f := fun j ↦
              if j ∈ A then bernoulliSubsetWeight p (S.erase e) A else 0)
              (fun j _ ↦ by split_ifs <;> linarith) hj₀K
    · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> linarith
  calc blockingProb M p S e
      ≤ ∑ A ∈ (S.erase e).powerset,
          ∑ j ∈ K, (if j ∈ A then bernoulliSubsetWeight p (S.erase e) A else 0) := h1
    _ = ∑ j ∈ K, ∑ A ∈ (S.erase e).powerset,
          (if j ∈ A then bernoulliSubsetWeight p (S.erase e) A else 0) := Finset.sum_comm
    _ = ∑ j ∈ K, ∑ A ∈ (S.erase e).powerset.filter (fun A ↦ j ∈ A),
          bernoulliSubsetWeight p (S.erase e) A := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_filter]
    _ = ∑ j ∈ K, p j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact sum_bernoulliSubsetWeight_mem p (hK hj)

/-- Adding elements with `p j = 0` outside `S` does not change `blockingProb`. -/
lemma blockingProb_eq_of_zero_outside (M : Matroid E) {p : E → ℝ} {S T : Finset E} {e : E}
    (hST : S ⊆ T) (hzero : ∀ j ∈ T, j ∉ S → p j = 0) :
    blockingProb M p T e = blockingProb M p S e := by
  classical
  have hSe : S.erase e ⊆ T.erase e := Finset.erase_subset_erase e hST
  have hzero' : ∀ j ∈ T.erase e, j ∉ S.erase e → p j = 0 := by
    intro j hjT hjS
    have hjne : j ≠ e := (Finset.mem_erase.mp hjT).1
    have hjT' : j ∈ T := (Finset.mem_erase.mp hjT).2
    have hjS' : j ∉ S := fun h ↦ hjS (Finset.mem_erase.mpr ⟨hjne, h⟩)
    exact hzero j hjT' hjS'
  unfold blockingProb
  symm
  have hcongr : ∑ A ∈ (S.erase e).powerset,
        (if e ∈ M.closure (A : Set E) then bernoulliSubsetWeight p (S.erase e) A else 0) =
      ∑ A ∈ (S.erase e).powerset,
        (if e ∈ M.closure (A : Set E) then bernoulliSubsetWeight p (T.erase e) A else 0) := by
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    split_ifs with hcl
    · have hAS : A ⊆ S.erase e := Finset.mem_powerset.mp hA
      have hdecomp : T.erase e \ A = (S.erase e \ A) ∪ ((T.erase e) \ (S.erase e)) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · intro ⟨hxT, hxA⟩
          by_cases hxS : x ∈ S.erase e
          · exact Or.inl ⟨hxS, hxA⟩
          · exact Or.inr ⟨hxT, hxS⟩
        · rintro (⟨hxS, hxA⟩ | ⟨hxT, hxS⟩)
          · exact ⟨hSe hxS, hxA⟩
          · exact ⟨hxT, fun hxA ↦ hxS (hAS hxA)⟩
      have hdisj : Disjoint (S.erase e \ A) ((T.erase e) \ (S.erase e)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
      unfold bernoulliSubsetWeight
      rw [hdecomp, Finset.prod_union hdisj]
      have hone : ∏ j ∈ (T.erase e) \ (S.erase e), (1 - p j) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        rcases Finset.mem_sdiff.mp hj with ⟨hjT, hjS⟩
        rw [hzero' j hjT hjS, sub_zero]
      rw [hone, mul_one]
    · rfl
  rw [hcongr]
  refine Finset.sum_subset (Finset.powerset_mono.mpr hSe) ?_
  intro A hAT hAS
  split_ifs with hcl
  · have hnot : ¬ A ⊆ S.erase e := fun h ↦ hAS (Finset.mem_powerset.mpr h)
    obtain ⟨j, hjA, hjS⟩ := Finset.not_subset.mp hnot
    have hjT : j ∈ T.erase e := Finset.mem_powerset.mp hAT hjA
    unfold bernoulliSubsetWeight
    rw [Finset.prod_eq_zero hjA (hzero' j hjT hjS), zero_mul]
  · rfl

end BlockingProbabilityFinite

section BlockingProbabilityMeasure

variable {E : Type*} {Ω : Type*}

/-- Helper decomposing the spanning event on `T` into disjoint active-subset cells. -/
private lemma closure_event_eq_biUnion [DecidableEq E] (M : Matroid E) (τ : E → ThresholdRule)
    (X : E → Ω → ℝ) (T : Finset E) (e : E) :
    {ω | e ∈ M.closure {j : E | j ∈ T ∧ (τ j).accepts (X j ω)}} =
      ⋃ (A : Finset E) (_ : A ⊆ T ∧ e ∈ M.closure (A : Set E)),
        ⋂ j ∈ T, if j ∈ A then {ω | (τ j).accepts (X j ω)}
          else {ω | ¬ (τ j).accepts (X j ω)} := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro hcl
    let A : Finset E := T.filter (fun j ↦ (τ j).accepts (X j ω))
    have hAeq : (A : Set E) = {j : E | j ∈ T ∧ (τ j).accepts (X j ω)} := by
      ext j
      simp [A]
    refine ⟨A, ⟨Finset.filter_subset _ T, by rwa [hAeq]⟩, ?_⟩
    refine Set.mem_iInter₂.mpr fun j hjT ↦ ?_
    by_cases hacc : (τ j).accepts (X j ω)
    · have hjA : j ∈ A := Finset.mem_filter.mpr ⟨hjT, hacc⟩
      simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq]
      exact hacc
    · have hjA : j ∉ A := fun h ↦ hacc (Finset.mem_filter.mp h).2
      simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq]
      exact hacc
  · rintro ⟨A, ⟨hAT, hcl⟩, hω⟩
    have hAeq : (A : Set E) = {j : E | j ∈ T ∧ (τ j).accepts (X j ω)} := by
      ext j
      simp only [Finset.mem_coe, Set.mem_ofPred_eq]
      constructor
      · intro hjA
        have hjT : j ∈ T := hAT hjA
        have h := Set.mem_iInter₂.mp hω j hjT
        simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq] at h
        exact ⟨hjT, h⟩
      · rintro ⟨hjT, hacc⟩
        by_contra hjA
        have h := Set.mem_iInter₂.mp hω j hjT
        simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq] at h
        exact h hacc
    rwa [← hAeq]

/-- Exact equality between the measure of the spanning event under mutually independent random
variables and the finite Bernoulli sum `blockingProb`. -/
theorem measure_mem_closure_eq_blockingProb [MeasurableSpace Ω] (M : Matroid E) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : E → Ω → ℝ} (hX_meas : ∀ j, Measurable (X j))
    (hX_indep : iIndepFun X μ) (τ : E → ThresholdRule) (S : Finset E) (e : E) :
    μ.real {ω | e ∈ M.closure {j : E | j ∈ S ∧ j ≠ e ∧ (τ j).accepts (X j ω)}} =
      blockingProb M (fun j ↦ μ.real {ω | (τ j).accepts (X j ω)}) S e := by
  classical
  let T := S.erase e
  have hTset : {ω | e ∈ M.closure {j : E | j ∈ S ∧ j ≠ e ∧ (τ j).accepts (X j ω)}} =
      {ω | e ∈ M.closure {j : E | j ∈ T ∧ (τ j).accepts (X j ω)}} := by
    ext ω
    refine iff_of_eq (congrArg (fun U ↦ e ∈ M.closure U) ?_)
    ext j
    simp only [Set.mem_ofPred_eq, T, Finset.mem_erase]
    tauto
  rw [hTset]
  let cell : Finset E → Set Ω := fun A ↦
    ⋂ j ∈ T, if j ∈ A then {ω | (τ j).accepts (X j ω)} else {ω | ¬ (τ j).accepts (X j ω)}
  have hcell_meas : ∀ A : Finset E, MeasurableSet (cell A) := fun A ↦
    MeasurableSet.biInter T.countable_toSet fun j _ ↦ by
      split_ifs
      · exact (τ j).measurableSet_preimage (hX_meas j)
      · exact ((τ j).measurableSet_preimage (hX_meas j)).compl
  have hcell_disj : Set.PairwiseDisjoint (T.powerset : Set (Finset E)) cell := by
    intro A₁ hA₁ A₂ hA₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω hω₁ hω₂
    have hA₁T : A₁ ⊆ T := Finset.mem_powerset.mp hA₁
    have hA₂T : A₂ ⊆ T := Finset.mem_powerset.mp hA₂
    apply hne
    ext j
    by_cases hjT : j ∈ T
    · have h1 := Set.mem_iInter₂.mp hω₁ j hjT
      have h2 := Set.mem_iInter₂.mp hω₂ j hjT
      by_cases hj1 : j ∈ A₁ <;> by_cases hj2 : j ∈ A₂ <;> simp_all
    · exact ⟨fun h ↦ absurd (hA₁T h) hjT, fun h ↦ absurd (hA₂T h) hjT⟩
  have hcell_prob : ∀ A ∈ T.powerset,
      μ.real (cell A) =
        bernoulliSubsetWeight (fun j ↦ μ.real {ω | (τ j).accepts (X j ω)}) T A := by
    intro A hA
    have hAT : A ⊆ T := Finset.mem_powerset.mp hA
    have hmeas_comap : ∀ j ∈ T,
        MeasurableSet[MeasurableSpace.comap (X j) inferInstance]
          (if j ∈ A then {ω | (τ j).accepts (X j ω)} else {ω | ¬ (τ j).accepts (X j ω)}) := by
      intro j _
      split_ifs
      · exact ⟨{x : ℝ | (τ j).accepts x}, (τ j).measurableSet_accepts, rfl⟩
      · exact ⟨{x : ℝ | (τ j).accepts x}ᶜ, (τ j).measurableSet_accepts.compl, rfl⟩
    have hprod := hX_indep.meas_biInter (S := T) hmeas_comap
    have hreal : μ.real (cell A) = ∏ j ∈ T,
        (if j ∈ A then μ.real {ω | (τ j).accepts (X j ω)}
          else 1 - μ.real {ω | (τ j).accepts (X j ω)}) := by
      rw [Measure.real, hprod, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs
      · rfl
      · rw [← Measure.real,
          show {ω | ¬ (τ j).accepts (X j ω)} = {ω | (τ j).accepts (X j ω)}ᶜ from rfl,
          probReal_compl_eq_one_sub ((τ j).measurableSet_preimage (hX_meas j))]
    rw [hreal]
    have hsplit : T = A ∪ (T \ A) := (Finset.union_sdiff_of_subset hAT).symm
    have hdisj : Disjoint A (T \ A) := Finset.disjoint_sdiff
    conv_lhs => rw [hsplit, Finset.prod_union hdisj]
    unfold bernoulliSubsetWeight
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ by simp [hj]
    · refine Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2]
  have hbiUnion :
      {ω | e ∈ M.closure {j : E | j ∈ T ∧ (τ j).accepts (X j ω)}} =
        ⋃ A ∈ T.powerset.filter (fun A : Finset E ↦ e ∈ M.closure (A : Set E)), cell A := by
    rw [closure_event_eq_biUnion M τ X T e]
    ext ω
    simp [cell]
  rw [hbiUnion, measureReal_biUnion_finset
    (hcell_disj.subset (Finset.filter_subset _ _))
    (fun A _ ↦ hcell_meas A)]
  unfold blockingProb
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  split_ifs
  · exact hcell_prob A hA
  · rfl

/-- Core order-oblivious lower bound: for any matroid `M`, independent nonnegative integrable `X`,
any deterministic threshold vector `τ`, any ground subset `S ⊆ M.E`, and any arrival order
`order` without duplicates containing `S`,
`alg M μ X τ order ≥ ∑ e ∈ S, (∫ ω in {τ e accepts X e}, X e) * (1 - b_e)`. -/
theorem alg_ge_sum_expected_unblocked [Fintype E] [MeasurableSpace Ω]
    (M : Matroid E) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : E → Ω → ℝ} (hX_meas : ∀ e, Measurable (X e)) (hX_nonneg : ∀ e ω, 0 ≤ X e ω)
    (hX_int : ∀ e, Integrable (X e) μ) (hX_indep : iIndepFun X μ)
    (τ : E → ThresholdRule) {S : Finset E} (hSE : (S : Set E) ⊆ M.E)
    {order : List E} (hnodup : order.Nodup) (hmem : ∀ e ∈ S, e ∈ order) :
    ∑ e ∈ S, (∫ ω, Set.indicator {ω' | (τ e).accepts (X e ω')} (X e) ω ∂μ) *
        (1 - blockingProb M (fun j ↦ μ.real {ω | (τ j).accepts (X j ω)}) Finset.univ e) ≤
      alg M μ X τ order := by
  classical
  let E_unb : E → Set Ω := fun e ↦
    {ω | e ∉ M.closure {j : E | j ≠ e ∧ (τ j).accepts (X j ω)}}
  let f : E → Ω → ℝ := fun e ω ↦
    Set.indicator {ω' | (τ e).accepts (X e ω')} (X e) ω
  let g : E → Ω → ℝ := fun e ω ↦
    Set.indicator (E_unb e) (1 : Ω → ℝ) ω
  have hE_unb_eq : ∀ e : E, E_unb e =
      {ω | e ∈ M.closure {j : E | j ∈ Finset.univ.erase e ∧ (τ j).accepts (X j ω)}}ᶜ := by
    intro e
    ext ω
    simp [E_unb]
  have hE_unb_meas : ∀ e : E, MeasurableSet (E_unb e) := by
    intro e
    rw [hE_unb_eq e, closure_event_eq_biUnion M τ X (Finset.univ.erase e) e]
    refine MeasurableSet.compl ?_
    refine MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.biInter (Finset.univ.erase e).countable_toSet fun j _ ↦ ?_
    split_ifs
    · exact (τ j).measurableSet_preimage (hX_meas j)
    · exact ((τ j).measurableSet_preimage (hX_meas j)).compl
  have hpointwise : ∀ ω : Ω,
      ∑ e ∈ S, f e ω * g e ω ≤ algVal M τ order (fun e ↦ X e ω) := by
    intro ω
    unfold algVal
    calc ∑ e ∈ S, f e ω * g e ω
        ≤ ∑ e ∈ S, (if e ∈ greedyThresholdSelect M τ order (fun j ↦ X j ω) then X e ω else 0) := by
          refine Finset.sum_le_sum fun e heS ↦ ?_
          split_ifs with heSel
          · unfold f g
            by_cases hacc : (τ e).accepts (X e ω) <;> by_cases hunb : ω ∈ E_unb e <;>
              simp [Set.indicator, hacc, hunb, hX_nonneg e ω]
          · unfold f g
            by_cases hacc : (τ e).accepts (X e ω)
            · by_cases hunb : ω ∈ E_unb e
              · exfalso
                exact heSel (mem_greedyThresholdSelect_of_notMem_closure M τ hnodup
                  (hmem e heS) (hSE heS) hacc hunb)
              · simp [Set.indicator, hunb]
            · simp [Set.indicator, hacc]
      _ = ∑ e ∈ S ∩ greedyThresholdSelect M τ order (fun j ↦ X j ω), X e ω := by
          rw [Finset.sum_ite_mem]
      _ ≤ ∑ e ∈ greedyThresholdSelect M τ order (fun j ↦ X j ω), X e ω :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun e _ _ ↦ hX_nonneg e ω
  have hint_fg : ∀ e ∈ S, Integrable (fun ω ↦ f e ω * g e ω) μ := by
    intro e _
    refine Integrable.mono' (hX_int e) ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · exact ((hX_meas e).indicator ((τ e).measurableSet_preimage (hX_meas e))).mul
        (measurable_const.indicator (hE_unb_meas e)) |>.aestronglyMeasurable
    · unfold f g
      by_cases hacc : (τ e).accepts (X e ω) <;> by_cases hunb : ω ∈ E_unb e <;>
        simp [Set.indicator, hacc, hunb, Real.norm_of_nonneg (hX_nonneg e ω), hX_nonneg e ω]
  have hstep1 : ∑ e ∈ S, ∫ ω, f e ω * g e ω ∂μ ≤ alg M μ X τ order := by
    rw [← integral_finsetSum S hint_fg]
    exact integral_mono (integrable_finsetSum S hint_fg)
      (integrable_algVal M τ order hX_meas hX_nonneg hX_int) hpointwise
  refine le_trans ?_ hstep1
  refine Finset.sum_le_sum fun e _ ↦ ?_
  let T : Finset E := Finset.univ.erase e
  have hindep_fg : IndepFun (f e) (g e) μ := by
    have hdisj : Disjoint ({e} : Finset E) T := by simp [T]
    have hbase := hX_indep.indepFun_finset {e} T hdisj hX_meas
    let φ : (({e} : Finset E) → ℝ) → ℝ := fun v ↦
      Set.indicator {x : ℝ | (τ e).accepts x} id (v ⟨e, Finset.mem_singleton_self e⟩)
    let ψ : (T → ℝ) → ℝ := fun v ↦
      Set.indicator
        {w : T → ℝ | e ∉ M.closure {j : E | ∃ hj : j ∈ T, (τ j).accepts (w ⟨j, hj⟩)}}
        (1 : (T → ℝ) → ℝ) v
    have hφ_meas : Measurable φ := by
      have heval : Measurable (fun v : ({e} : Finset E) → ℝ ↦
          v ⟨e, Finset.mem_singleton_self e⟩) := measurable_pi_apply _
      exact heval.indicator ((τ e).measurableSet_accepts.preimage heval)
    have hψ_meas : Measurable ψ := by
      have hset_meas : MeasurableSet
          {w : T → ℝ | e ∉ M.closure {j : E | ∃ hj : j ∈ T, (τ j).accepts (w ⟨j, hj⟩)}} := by
        change MeasurableSet
          {w : T → ℝ | e ∈ M.closure {j : E | ∃ hj : j ∈ T, (τ j).accepts (w ⟨j, hj⟩)}}ᶜ
        refine MeasurableSet.compl ?_
        have heq : {w : T → ℝ |
              e ∈ M.closure {j : E | ∃ hj : j ∈ T, (τ j).accepts (w ⟨j, hj⟩)}} =
            ⋃ (A : Finset E) (_ : A ⊆ T ∧ e ∈ M.closure (A : Set E)),
              ⋂ j : T, if j.1 ∈ A then {w : T → ℝ | (τ j.1).accepts (w j)}
                else {w : T → ℝ | ¬ (τ j.1).accepts (w j)} := by
          ext w
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
          constructor
          · intro hcl
            let A : Finset E := T.filter (fun j ↦ ∃ hj : j ∈ T, (τ j).accepts (w ⟨j, hj⟩))
            have hAeq : (A : Set E) = {j : E | ∃ hj : j ∈ T, (τ j).accepts (w ⟨j, hj⟩)} := by
              ext j
              simp only [A, Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
              exact ⟨fun h ↦ h.2, fun ⟨hj, hacc⟩ ↦ ⟨hj, hj, hacc⟩⟩
            refine ⟨A, ⟨Finset.filter_subset _ T, by rwa [hAeq]⟩, ?_⟩
            refine Set.mem_iInter.mpr fun j ↦ ?_
            by_cases hacc : (τ j.1).accepts (w j)
            · have hjA : j.1 ∈ A := Finset.mem_filter.mpr ⟨j.2, j.2, hacc⟩
              simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq]
              exact hacc
            · have hjA : j.1 ∉ A := fun h ↦ by
                rcases (Finset.mem_filter.mp h).2 with ⟨_, h'⟩
                exact hacc h'
              simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq]
              exact hacc
          · rintro ⟨A, ⟨hAT, hcl⟩, hw⟩
            have hAeq : (A : Set E) = {j : E | ∃ hj : j ∈ T, (τ j).accepts (w ⟨j, hj⟩)} := by
              ext j
              simp only [Finset.mem_coe, Set.mem_ofPred_eq]
              constructor
              · intro hjA
                have hjT : j ∈ T := hAT hjA
                have h := Set.mem_iInter.mp hw ⟨j, hjT⟩
                simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq] at h
                exact ⟨hjT, h⟩
              · rintro ⟨hjT, hacc⟩
                by_contra hjA
                have h := Set.mem_iInter.mp hw ⟨j, hjT⟩
                simp only [hjA, ↓reduceIte, Set.mem_ofPred_eq] at h
                exact h hacc
            rwa [← hAeq]
        rw [heq]
        refine MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun _ ↦
          MeasurableSet.iInter fun j ↦ ?_
        split_ifs
        · exact (τ j.1).measurableSet_accepts.preimage (measurable_pi_apply j)
        · exact ((τ j.1).measurableSet_accepts.preimage (measurable_pi_apply j)).compl
      exact measurable_const.indicator hset_meas
    have hcomp := hbase.comp hφ_meas hψ_meas
    have hf_eq : φ ∘ (fun ω (i : ({e} : Finset E)) ↦ X i ω) = f e := by
      funext ω
      simp [φ, f, Set.indicator]
    have hg_eq : ψ ∘ (fun ω (i : T) ↦ X i ω) = g e := by
      funext ω
      simp only [Function.comp_apply, ψ, g, E_unb, T, Set.indicator, Pi.one_apply]
      congr 1
      refine propext (iff_of_eq (congrArg (fun U ↦ e ∉ M.closure U) ?_))
      ext j
      simp
    rwa [hf_eq, hg_eq] at hcomp
  have hf_meas : AEStronglyMeasurable (f e) μ :=
    ((hX_meas e).indicator ((τ e).measurableSet_preimage (hX_meas e))).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (g e) μ :=
    (measurable_const.indicator (hE_unb_meas e)).aestronglyMeasurable
  rw [hindep_fg.integral_fun_mul_eq_mul_integral hf_meas hg_meas]
  have hg_int : ∫ ω, g e ω ∂μ =
      1 - blockingProb M (fun j ↦ μ.real {ω | (τ j).accepts (X j ω)}) Finset.univ e := by
    unfold g
    rw [integral_indicator_one (hE_unb_meas e)]
    have hE_unb_eq' : E_unb e =
        {ω | e ∈ M.closure {j : E | j ∈ Finset.univ ∧ j ≠ e ∧ (τ j).accepts (X j ω)}}ᶜ := by
      ext ω
      simp [E_unb]
    rw [hE_unb_eq', probReal_compl_eq_one_sub ?_,
      measure_mem_closure_eq_blockingProb M hX_meas hX_indep τ Finset.univ e]
    rw [← MeasurableSet.compl_iff, ← hE_unb_eq']
    exact hE_unb_meas e
  rw [hg_int]

end BlockingProbabilityMeasure

end Papers.arxiv_2011_09406
