module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongxin Li, Bo Sun, Yue Chen, Zixin Ye,
   Steven H. Low, Adam Wierman, "Learning-Based Predictive Control via Real-Time Aggregate
   Flexibility", arXiv:2012.11261 (updated 2022-05-31), https://arxiv.org/abs/2012.11261, DOI:
   https://doi.org/10.1109/TSG.2021.3094719. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11261.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-Action-Space Maximum Entropy Feedback and Toy EV Example

Formalization of the finite/discrete action-space counterpart of maximum entropy feedback (MEF),
penalized predictive control (PPC), and the three-slot single-EV toy example over a finite action
alphabet `α`. All results are proved under standard Lean axioms.

## Main declarations

- Subsequent feasible sets (`discreteSubsequentSet`) and exact cardinality recursion
  (`sum_card_discreteSubsequentSet_snoc`, `card_discreteSubsequentSet_zero`,
  `card_discreteSubsequentSet_top`).
- Explicit discrete MEF conditional distribution (`discreteMef`), prefix and full joint
  distributions (`discretePrefixJoint`, `discreteJoint`), and the telescoping uniform joint
  formula (`discretePrefixJoint_discreteMef`, `discreteJoint_discreteMef`).
- Valid causal discrete conditional distributions (`IsValidDiscreteCond`), marginalization
  (`sum_discreteJoint_joinVec`), discrete conditional entropy (`discreteCondEntropy`), and the
  discrete entropy chain rule (`discrete_chain_rule`).
- Discrete MEF optimality, attainment, and uniqueness (`discrete_lemma_explicit`), online
  feasibility and flexibility monotonicity (`discrete_coro_property_feasibility`,
  `discrete_coro_property_flexibility`), unconstrained penalized equivalence
  (`discrete_lemma_connection`), and online PPC feasibility (`discrete_corollary_feasibility`).
- Explicit three-slot binary EV charging example (`toyFeasibleSet`), its exact MEF table, and its
  system capacity `Real.log 3`.

## Source correspondence

Formalizes `remark:action_space` (discrete counterparts of `lemma:explicit`, `coro:property`,
`lemma:connection`, and `corollary:feasibility`) and Example III.1 (`example:toy`,
`Figs/toy_example.png`) from `bare_jrnl.tex` (`arXiv:2012.11261`).
-/

namespace Papers.arxiv_2012_11261

public section

variable {α : Type*} {T : ℕ}

/-! ### Plain trajectory-splitting equivalences -/

private def discreteSplitEquiv (k : ℕ) (hk : k ≤ T) :
    (Fin T → α) ≃ (Fin k → α) × (Fin (T - k) → α) where
  toFun u := (prefixVec k hk u, suffixVec k hk u)
  invFun := joinVec k hk
  left_inv := joinVec_prefixVec_suffixVec k hk
  right_inv p := Prod.ext (prefixVec_joinVec k hk p.1 p.2) (suffixVec_joinVec k hk p.1 p.2)

private def discreteSplitStepEquiv (t : Fin T) :
    (Fin (T - t.1) → α) ≃ α × (Fin (T - (t.1 + 1)) → α) where
  toFun v := (v ⟨0, by omega⟩, fun i ↦ v ⟨i.1 + 1, by omega⟩)
  invFun p i := if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
  left_inv v := by
    funext i
    by_cases h : i.1 = 0
    · simp only [h, dite_true]; congr 1; ext; exact h.symm
    · simp only [h, dite_false]; congr 1; ext; dsimp; omega
  right_inv p := by ext <;> simp

private theorem joinVec_snoc_eq_discrete (t : Fin T)
    (uPrev : Fin t.1 → α) (u : α) (w : Fin (T - (t.1 + 1)) → α) :
    joinVec (t.1 + 1) t.2 (Fin.snoc uPrev u, w) =
      joinVec t.1 t.2.le (uPrev, (discreteSplitStepEquiv t).symm (u, w)) := by
  funext i
  by_cases h1 : i.1 < t.1
  · rw [joinVec_apply_lt (t.1 + 1) t.2 _ _ (by omega), joinVec_apply_lt t.1 t.2.le _ _ h1]
    have hcast : (⟨i.1, by omega⟩ : Fin (t.1 + 1)) = Fin.castSucc ⟨i.1, h1⟩ := by ext; rfl
    rw [hcast, Fin.snoc_castSucc]
  · by_cases h2 : i.1 = t.1
    · rw [joinVec_apply_lt (t.1 + 1) t.2 _ _ (by omega),
        joinVec_apply_ge t.1 t.2.le _ _ (by omega)]
      have hlast : (⟨i.1, by omega⟩ : Fin (t.1 + 1)) = Fin.last t.1 := by ext; exact h2
      rw [hlast, Fin.snoc_last]
      change u = if h : i.1 - t.1 = 0 then u else w ⟨i.1 - t.1 - 1, by omega⟩
      have hsub : i.1 - t.1 = 0 := by omega
      simp [hsub]
    · rw [joinVec_apply_ge (t.1 + 1) t.2 _ _ (by omega),
        joinVec_apply_ge t.1 t.2.le _ _ (by omega)]
      change w ⟨i.1 - (t.1 + 1), by omega⟩ =
        if h : i.1 - t.1 = 0 then u else w ⟨i.1 - t.1 - 1, by omega⟩
      have hsub : i.1 - t.1 ≠ 0 := by omega
      simp only [hsub, ↓reduceDIte]
      congr 1

/-! ### Discrete subsequent feasible sets and cardinality recursion -/

/-- The finite set of subsequent feasible action suffixes in `S` following prefix `uPrev`. -/
def discreteSubsequentSet [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → α) :
    Finset (Fin (T - k) → α) :=
  Finset.univ.filter fun v ↦ joinVec k hk (uPrev, v) ∈ S

/-- Unfolding lemma for `discreteSubsequentSet`. -/
theorem discreteSubsequentSet_def [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → α) :
    discreteSubsequentSet S k hk uPrev =
      Finset.univ.filter fun v ↦ joinVec k hk (uPrev, v) ∈ S := by rfl

/-- Membership characterization for `discreteSubsequentSet`. -/
@[simp]
theorem mem_discreteSubsequentSet_iff [Fintype α] [DecidableEq α]
    {S : Finset (Fin T → α)} {k : ℕ} {hk : k ≤ T} {uPrev : Fin k → α}
    {v : Fin (T - k) → α} :
    v ∈ discreteSubsequentSet S k hk uPrev ↔ joinVec k hk (uPrev, v) ∈ S := by
  simp [discreteSubsequentSet_def]

/-- At `k = 0`, `discreteSubsequentSet` recovers `S`. -/
theorem discreteSubsequentSet_zero [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (u₀ : Fin 0 → α) :
    discreteSubsequentSet S 0 (Nat.zero_le T) u₀ = S := by
  ext v
  simp only [mem_discreteSubsequentSet_iff]
  have heq : joinVec 0 (Nat.zero_le T) (u₀, v) = v := by
    funext i
    rw [joinVec_apply_ge 0 (Nat.zero_le T) u₀ v (Nat.zero_le i.1)]
    rfl
  rw [heq]

/-- At `k = 0`, the cardinality of `discreteSubsequentSet` equals `S.card`. -/
theorem card_discreteSubsequentSet_zero [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (u₀ : Fin 0 → α) :
    (discreteSubsequentSet S 0 (Nat.zero_le T) u₀).card = S.card := by
  rw [discreteSubsequentSet_zero]

/-- At `k = T`, the cardinality of `discreteSubsequentSet` is `1` if `u ∈ S` and `0` otherwise. -/
theorem card_discreteSubsequentSet_top [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (u : Fin T → α) :
    (discreteSubsequentSet S T le_rfl u).card = if u ∈ S then 1 else 0 := by
  have heq : ∀ v : Fin (T - T) → α, joinVec T le_rfl (u, v) = u := fun v ↦ by
    funext i; exact joinVec_apply_lt T le_rfl u v i.2
  split_ifs with hu
  · have huniv : discreteSubsequentSet S T le_rfl u = Finset.univ := by
      ext v; simp [heq v, hu]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.sub_self, pow_zero]
  · have hempty : discreteSubsequentSet S T le_rfl u = ∅ := by
      ext v; simp [heq v, hu]
    rw [hempty, Finset.card_empty]

/-- Cardinality of `discreteSubsequentSet` equals the number of trajectories in `S` matching
the prefix `uPrev`. -/
theorem card_discreteSubsequentSet_eq_filter [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → α) :
    (discreteSubsequentSet S k hk uPrev).card =
      (S.filter fun u ↦ prefixVec k hk u = uPrev).card := by
  refine Finset.card_bij (fun v _ ↦ joinVec k hk (uPrev, v)) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, mem_discreteSubsequentSet_iff,
      prefixVec_joinVec, and_true] at hv ⊢
    exact hv
  · intro v₁ _ v₂ _ h
    simpa [suffixVec_joinVec] using congrArg (suffixVec k hk) h
  · intro u hu
    simp only [Finset.mem_filter] at hu
    exact ⟨suffixVec k hk u, by simp [← hu.2, hu.1], by rw [← hu.2, joinVec_prefixVec_suffixVec]⟩

/-- One-step cardinality recursion for `discreteSubsequentSet`. -/
theorem sum_card_discreteSubsequentSet_snoc [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (t : Fin T) (uPrev : Fin t.1 → α) :
    ∑ u : α, (discreteSubsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)).card =
      (discreteSubsequentSet S t.1 t.2.le uPrev).card := by
  have hcard : ∀ (k : ℕ) (hk : k ≤ T) (x : Fin k → α),
      (discreteSubsequentSet S k hk x).card =
        ∑ v : Fin (T - k) → α, if joinVec k hk (x, v) ∈ S then 1 else 0 := fun k hk x ↦ by
    rw [discreteSubsequentSet_def, Finset.card_filter]
  rw [hcard t.1 t.2.le uPrev]
  simp_rw [hcard (t.1 + 1) t.2]
  rw [← (discreteSplitStepEquiv t).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rw [joinVec_snoc_eq_discrete]

/-- Extending a prefix cannot increase the cardinality of `discreteSubsequentSet`. -/
theorem card_discreteSubsequentSet_snoc_le [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (t : Fin T) (uPrev : Fin t.1 → α) (u : α) :
    (discreteSubsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)).card ≤
      (discreteSubsequentSet S t.1 t.2.le uPrev).card := by
  rw [← sum_card_discreteSubsequentSet_snoc S t uPrev]
  exact Finset.single_le_sum (f := fun a : α ↦
    (discreteSubsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev a)).card)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)

/-- Every prefix of a feasible trajectory `u ∈ S` has strictly positive subsequent count. -/
theorem card_discreteSubsequentSet_pos_of_mem [Fintype α] [DecidableEq α]
    {S : Finset (Fin T → α)} {u : Fin T → α} (hu : u ∈ S) (k : ℕ) (hk : k ≤ T) :
    0 < (discreteSubsequentSet S k hk (prefixVec k hk u)).card :=
  Finset.card_pos.mpr ⟨suffixVec k hk u, by simp [hu]⟩

/-! ### Discrete MEF conditional probabilities and joint distributions -/

/-- Explicit discrete maximum entropy feedback conditional probability
`p_t^*(u | u_{<t}) = |S(u_{<t}, u)| / |S(u_{<t})|`, with `0 / 0 = 0`. -/
noncomputable def discreteMef [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (t : Fin T) (uPrev : Fin t.1 → α) (u : α) : ℝ :=
  ((discreteSubsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)).card : ℝ) /
    ((discreteSubsequentSet S t.1 t.2.le uPrev).card : ℝ)

/-- Unfolding lemma for `discreteMef`. -/
theorem discreteMef_def [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (t : Fin T) (uPrev : Fin t.1 → α) (u : α) :
    discreteMef S t uPrev u =
      ((discreteSubsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)).card : ℝ) /
        ((discreteSubsequentSet S t.1 t.2.le uPrev).card : ℝ) := by rfl

/-- Discrete MEF conditional probabilities are nonnegative. -/
theorem discreteMef_nonneg [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (t : Fin T) (uPrev : Fin t.1 → α) (u : α) :
    0 ≤ discreteMef S t uPrev u := by
  rw [discreteMef_def]; positivity

/-- Discrete MEF conditional probabilities are at most `1`. -/
theorem discreteMef_le_one [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (t : Fin T) (uPrev : Fin t.1 → α) (u : α) :
    discreteMef S t uPrev u ≤ 1 := by
  rw [discreteMef_def]
  by_cases h : (discreteSubsequentSet S t.1 t.2.le uPrev).card = 0
  · simp [h]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))]
    exact Nat.cast_le.mpr (card_discreteSubsequentSet_snoc_le S t uPrev u)

/-- Discrete MEF conditional probabilities sum to `1` on every reachable prefix. -/
theorem sum_discreteMef_eq_one [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (t : Fin T) (uPrev : Fin t.1 → α)
    (hne : (discreteSubsequentSet S t.1 t.2.le uPrev).Nonempty) :
    ∑ u : α, discreteMef S t uPrev u = 1 := by
  simp only [discreteMef_def, ← Finset.sum_div, ← Nat.cast_sum,
    sum_card_discreteSubsequentSet_snoc]
  exact div_self (Nat.cast_ne_zero.mpr hne.card_pos.ne')

/-- Positivity characterization for `discreteMef`. -/
theorem discreteMef_pos_iff [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (t : Fin T) (uPrev : Fin t.1 → α) (u : α) :
    0 < discreteMef S t uPrev u ↔
      0 < (discreteSubsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)).card := by
  rw [discreteMef_def]
  constructor
  · intro hpos
    by_contra h0
    have hz : (discreteSubsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)).card = 0 := by omega
    simp [hz] at hpos
  · intro hpos
    exact div_pos (Nat.cast_pos.mpr hpos)
      (Nat.cast_pos.mpr (lt_of_lt_of_le hpos (card_discreteSubsequentSet_snoc_le S t uPrev u)))

/-- Prefix joint probability `∏_{l < k} p_l(u_l | u_{<l})` of a discrete conditional family. -/
def discretePrefixJoint
    (p : (t : Fin T) → (Fin t.1 → α) → α → ℝ) (k : ℕ) (hk : k ≤ T)
    (uPrev : Fin k → α) : ℝ :=
  ∏ l : Fin k, p ⟨l.1, lt_of_lt_of_le l.2 hk⟩ (prefixVec l.1 l.2.le uPrev) (uPrev l)

/-- Unfolding lemma for `discretePrefixJoint`. -/
theorem discretePrefixJoint_def
    (p : (t : Fin T) → (Fin t.1 → α) → α → ℝ) (k : ℕ) (hk : k ≤ T)
    (uPrev : Fin k → α) :
    discretePrefixJoint p k hk uPrev =
      ∏ l : Fin k, p ⟨l.1, lt_of_lt_of_le l.2 hk⟩ (prefixVec l.1 l.2.le uPrev) (uPrev l) := by
  rfl

/-- At `k = 0`, the empty prefix joint probability is `1`. -/
@[simp]
theorem discretePrefixJoint_zero
    (p : (t : Fin T) → (Fin t.1 → α) → α → ℝ) (u₀ : Fin 0 → α) :
    discretePrefixJoint p 0 (Nat.zero_le T) u₀ = 1 := by
  simp [discretePrefixJoint_def]

/-- One-step product recursion for `discretePrefixJoint`. -/
theorem discretePrefixJoint_snoc
    (p : (t : Fin T) → (Fin t.1 → α) → α → ℝ) (t : Fin T)
    (uPrev : Fin t.1 → α) (u : α) :
    discretePrefixJoint p (t.1 + 1) t.2 (Fin.snoc uPrev u) =
      discretePrefixJoint p t.1 t.2.le uPrev * p t uPrev u := by
  rw [discretePrefixJoint_def, Fin.prod_univ_castSucc, discretePrefixJoint_def]
  congr 1
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hpref : prefixVec l.1 (Nat.le_of_lt (lt_trans l.2 (Nat.lt_succ_self t.1)))
        (Fin.snoc uPrev u) = prefixVec l.1 l.2.le uPrev := by
      funext i
      have hcast :
          (⟨i.1, lt_of_lt_of_le i.2 (Nat.le_of_lt (lt_trans l.2 (Nat.lt_succ_self t.1)))⟩ :
            Fin (t.1 + 1)) = Fin.castSucc ⟨i.1, lt_of_lt_of_le i.2 l.2.le⟩ := by ext; rfl
      rw [prefixVec_apply, hcast, Fin.snoc_castSucc, prefixVec_apply]
    simp [hpref, Fin.snoc_castSucc]
  · simp [Fin.snoc_last]

/-- Full joint probability `∏_{t=0}^{T-1} p_t(u_t | u_{<t})` on `Fin T → α`. -/
def discreteJoint (p : (t : Fin T) → (Fin t.1 → α) → α → ℝ) (u : Fin T → α) : ℝ :=
  ∏ t : Fin T, p t (prefixVec t.1 t.2.le u) (u t)

/-- Unfolding lemma for `discreteJoint`. -/
theorem discreteJoint_def (p : (t : Fin T) → (Fin t.1 → α) → α → ℝ) (u : Fin T → α) :
    discreteJoint p u = ∏ t : Fin T, p t (prefixVec t.1 t.2.le u) (u t) := by rfl

/-- At `k = T`, `discretePrefixJoint` coincides with `discreteJoint`. -/
theorem discretePrefixJoint_top (p : (t : Fin T) → (Fin t.1 → α) → α → ℝ) (u : Fin T → α) :
    discretePrefixJoint p T le_rfl u = discreteJoint p u := by rfl

/-- Nonnegativity of `discretePrefixJoint` under pointwise nonnegativity of `p`. -/
theorem discretePrefixJoint_nonneg
    {p : (t : Fin T) → (Fin t.1 → α) → α → ℝ}
    (hnn : ∀ (t : Fin T) (uPrev : Fin t.1 → α) (u : α), 0 ≤ p t uPrev u)
    (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → α) :
    0 ≤ discretePrefixJoint p k hk uPrev := by
  rw [discretePrefixJoint_def]
  exact Finset.prod_nonneg fun l _ ↦ hnn _ _ _

/-- Nonnegativity of `discreteJoint` under pointwise nonnegativity of `p`. -/
theorem discreteJoint_nonneg
    {p : (t : Fin T) → (Fin t.1 → α) → α → ℝ}
    (hnn : ∀ (t : Fin T) (uPrev : Fin t.1 → α) (u : α), 0 ≤ p t uPrev u)
    (u : Fin T → α) :
    0 ≤ discreteJoint p u :=
  discretePrefixJoint_nonneg hnn T le_rfl u

/-- Telescoping prefix joint formula for `discreteMef`. -/
theorem discretePrefixJoint_discreteMef [Fintype α] [DecidableEq α]
    {S : Finset (Fin T → α)} (hS : S.Nonempty) (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → α) :
    discretePrefixJoint (discreteMef S) k hk uPrev =
      ((discreteSubsequentSet S k hk uPrev).card : ℝ) / (S.card : ℝ) := by
  induction k with
  | zero =>
    rw [discretePrefixJoint_zero, card_discreteSubsequentSet_zero,
      div_self (Nat.cast_ne_zero.mpr hS.card_pos.ne')]
  | succ k ih =>
    let t : Fin T := ⟨k, hk⟩
    let uPre : Fin k → α := prefixVec k (Nat.le_succ k) uPrev
    let a : α := uPrev ⟨k, Nat.lt_succ_self k⟩
    have hsnoc : Fin.snoc uPre a = uPrev := by
      funext i
      by_cases hi : i.1 < k
      · have hcast : i = Fin.castSucc ⟨i.1, hi⟩ := by ext; rfl
        rw [hcast, Fin.snoc_castSucc]
        dsimp only [uPre]
        rw [prefixVec_apply]
        rfl
      · have hlast : i = Fin.last k := by ext; dsimp; omega
        rw [hlast, Fin.snoc_last]
        rfl
    rw [← hsnoc, discretePrefixJoint_snoc (discreteMef S) t uPre a, ih t.2.le uPre,
      discreteMef_def]
    by_cases h0 : (discreteSubsequentSet S k t.2.le uPre).card = 0
    · have h1 : (discreteSubsequentSet S (k + 1) hk (Fin.snoc uPre a)).card = 0 :=
        Nat.eq_zero_of_le_zero (h0 ▸ card_discreteSubsequentSet_snoc_le S t uPre a)
      simp [h0, h1]
    · have hne : ((discreteSubsequentSet S k t.2.le uPre).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr h0
      dsimp only [t]
      field_simp [hne]

/-- The joint distribution induced by `discreteMef S` is uniform on `S` and `0` outside `S`. -/
theorem discreteJoint_discreteMef [Fintype α] [DecidableEq α]
    {S : Finset (Fin T → α)} (hS : S.Nonempty) (u : Fin T → α) :
    discreteJoint (discreteMef S) u = if u ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  rw [← discretePrefixJoint_top, discretePrefixJoint_discreteMef hS T le_rfl u,
    card_discreteSubsequentSet_top]
  split_ifs <;> simp

/-! ### Valid discrete conditional distributions, marginalization, and chain rule -/

/-- Predicate specifying that `p` is a valid causal discrete conditional probability family on
action space `α` whose induced joint distribution is supported on `S` (allowing `p t uPrev` to
vanish identically on unreachable prefixes where the prefix joint probability is `0`). -/
def IsValidDiscreteCond [Fintype α]
    (S : Finset (Fin T → α)) (p : (t : Fin T) → (Fin t.1 → α) → α → ℝ) : Prop :=
  (∀ (t : Fin T) (uPrev : Fin t.1 → α) (u : α), 0 ≤ p t uPrev u) ∧
  (∀ (t : Fin T) (uPrev : Fin t.1 → α),
    (0 < discretePrefixJoint p t.1 t.2.le uPrev → ∑ u : α, p t uPrev u = 1) ∧
    (discretePrefixJoint p t.1 t.2.le uPrev = 0 →
      ∑ u : α, p t uPrev u = 1 ∨ ∀ u : α, p t uPrev u = 0)) ∧
  (∀ u : Fin T → α, u ∉ S → discreteJoint p u = 0)

/-- Unfolding lemma for `IsValidDiscreteCond`. -/
theorem isValidDiscreteCond_def [Fintype α]
    (S : Finset (Fin T → α)) (p : (t : Fin T) → (Fin t.1 → α) → α → ℝ) :
    IsValidDiscreteCond S p ↔
      (∀ (t : Fin T) (uPrev : Fin t.1 → α) (u : α), 0 ≤ p t uPrev u) ∧
      (∀ (t : Fin T) (uPrev : Fin t.1 → α),
        (0 < discretePrefixJoint p t.1 t.2.le uPrev → ∑ u : α, p t uPrev u = 1) ∧
        (discretePrefixJoint p t.1 t.2.le uPrev = 0 →
          ∑ u : α, p t uPrev u = 1 ∨ ∀ u : α, p t uPrev u = 0)) ∧
      (∀ u : Fin T → α, u ∉ S → discreteJoint p u = 0) := by exact Iff.rfl

/-- Marginalizing `discreteJoint p` over all suffixes of length `T - k` recovers
`discretePrefixJoint p k hk uPrev`. -/
theorem sum_discreteJoint_joinVec [Fintype α]
    {S : Finset (Fin T → α)} {p : (t : Fin T) → (Fin t.1 → α) → α → ℝ}
    (hp : IsValidDiscreteCond S p) (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → α) :
    ∑ v : Fin (T - k) → α, discreteJoint p (joinVec k hk (uPrev, v)) =
      discretePrefixJoint p k hk uPrev := by
  obtain ⟨hnn, hnorm, _⟩ := hp
  suffices h : ∀ (d k : ℕ) (hk : k ≤ T), T - k = d → ∀ uPrev : Fin k → α,
      ∑ v : Fin (T - k) → α, discreteJoint p (joinVec k hk (uPrev, v)) =
        discretePrefixJoint p k hk uPrev from h (T - k) k hk rfl uPrev
  intro d
  induction d with
  | zero =>
    intro k hk hd uPrev
    have hkT : k = T := by omega
    subst k
    have heq : ∀ v : Fin (T - T) → α, joinVec T le_rfl (uPrev, v) = uPrev := fun v ↦ by
      funext i; exact joinVec_apply_lt T le_rfl uPrev v i.2
    simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.sub_self, pow_zero, one_nsmul, discretePrefixJoint_top]
  | succ d ih =>
    intro k hk hd uPrev
    have hk1 : k + 1 ≤ T := by omega
    let t : Fin T := ⟨k, hk1⟩
    rw [← (discreteSplitStepEquiv t).symm.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ u : α,
        ∑ w : Fin (T - (k + 1)) → α,
            discreteJoint p (joinVec k hk (uPrev, (discreteSplitStepEquiv t).symm (u, w))) =
          discretePrefixJoint p k hk uPrev * p t uPrev u := by
      intro u
      have hcongr : ∑ w : Fin (T - (k + 1)) → α,
          discreteJoint p (joinVec k hk (uPrev, (discreteSplitStepEquiv t).symm (u, w))) =
        ∑ w : Fin (T - (k + 1)) → α,
          discreteJoint p (joinVec (k + 1) hk1 (Fin.snoc uPrev u, w)) :=
        Finset.sum_congr rfl fun w _ ↦
          congrArg (discreteJoint p) (joinVec_snoc_eq_discrete t uPrev u w).symm
      rw [hcongr, ih (k + 1) hk1 (by omega) (Fin.snoc uPrev u),
        discretePrefixJoint_snoc p t uPrev u]
    have hsum : ∑ u : α, ∑ w : Fin (T - (k + 1)) → α,
          discreteJoint p (joinVec k hk (uPrev, (discreteSplitStepEquiv t).symm (u, w))) =
        discretePrefixJoint p k hk uPrev * ∑ u : α, p t uPrev u := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ hstep u
    rw [hsum]
    rcases eq_or_lt_of_le (discretePrefixJoint_nonneg hnn k hk uPrev) with hzero | hpos
    · rw [← hzero, zero_mul]
    · rw [(hnorm t uPrev).1 hpos, mul_one]

/-- The full joint probabilities of any valid discrete conditional family sum to `1` over `S`. -/
theorem sum_discreteJoint_mem_eq_one [Fintype α]
    {S : Finset (Fin T → α)} {p : (t : Fin T) → (Fin t.1 → α) → α → ℝ}
    (hp : IsValidDiscreteCond S p) :
    ∑ u ∈ S, discreteJoint p u = 1 := by
  have hall : ∑ u : Fin T → α, discreteJoint p u = 1 := by
    let u₀ : Fin 0 → α := Fin.elim0
    have h0 := sum_discreteJoint_joinVec hp 0 (Nat.zero_le T) u₀
    simp only [discretePrefixJoint_zero] at h0
    have hjoin : ∀ v : Fin (T - 0) → α, joinVec 0 (Nat.zero_le T) (u₀, v) = v := fun v ↦ by
      funext i; rw [joinVec_apply_ge 0 (Nat.zero_le T) u₀ v (Nat.zero_le i.1)]; rfl
    simpa [hjoin] using h0
  rw [← hall]
  exact Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ hp.2.2 u hu

/-- Discrete conditional entropy `H(U_t | U_{<t})` for a discrete conditional distribution `p`. -/
noncomputable def discreteCondEntropy [Fintype α]
    (p : (t : Fin T) → (Fin t.1 → α) → α → ℝ) (t : Fin T) : ℝ :=
  -∑ uLe : Fin (t.1 + 1) → α,
    discretePrefixJoint p (t.1 + 1) t.2 uLe *
      Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe) (uLe ⟨t.1, Nat.lt_succ_self t.1⟩))

/-- Unfolding lemma for `discreteCondEntropy`. -/
theorem discreteCondEntropy_def [Fintype α]
    (p : (t : Fin T) → (Fin t.1 → α) → α → ℝ) (t : Fin T) :
    discreteCondEntropy p t =
      -∑ uLe : Fin (t.1 + 1) → α,
        discretePrefixJoint p (t.1 + 1) t.2 uLe *
          Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe)
            (uLe ⟨t.1, Nat.lt_succ_self t.1⟩)) := by rfl

/-- Discrete entropy chain rule: summing conditional entropies over time equals the Shannon
entropy of the full joint trajectory distribution. -/
theorem discrete_chain_rule [Fintype α]
    {S : Finset (Fin T → α)} {p : (t : Fin T) → (Fin t.1 → α) → α → ℝ}
    (hp : IsValidDiscreteCond S p) :
    ∑ t : Fin T, discreteCondEntropy p t =
      -∑ u : Fin T → α, discreteJoint p u * Real.log (discreteJoint p u) := by
  have hterm : ∀ t : Fin T,
      discreteCondEntropy p t =
        -∑ u : Fin T → α,
          discreteJoint p u * Real.log (p t (prefixVec t.1 t.2.le u) (u t)) := by
    intro t
    rw [discreteCondEntropy_def]
    congr 1
    have hexp : ∀ uLe : Fin (t.1 + 1) → α,
        discretePrefixJoint p (t.1 + 1) t.2 uLe *
            Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe)
              (uLe ⟨t.1, Nat.lt_succ_self t.1⟩)) =
          ∑ v : Fin (T - (t.1 + 1)) → α,
            discreteJoint p (joinVec (t.1 + 1) t.2 (uLe, v)) *
              Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) uLe)
                (uLe ⟨t.1, Nat.lt_succ_self t.1⟩)) := fun uLe ↦ by
      rw [← Finset.sum_mul, sum_discreteJoint_joinVec hp (t.1 + 1) t.2 uLe]
    simp_rw [hexp]
    rw [← Fintype.sum_prod_type', ← (discreteSplitEquiv (t.1 + 1) t.2).sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change discreteJoint p (joinVec (t.1 + 1) t.2
        (prefixVec (t.1 + 1) t.2 u, suffixVec (t.1 + 1) t.2 u)) *
        Real.log (p t (prefixVec t.1 (Nat.le_succ t.1) (prefixVec (t.1 + 1) t.2 u))
          (prefixVec (t.1 + 1) t.2 u ⟨t.1, Nat.lt_succ_self t.1⟩)) =
      discreteJoint p u * Real.log (p t (prefixVec t.1 t.2.le u) (u t))
    rw [joinVec_prefixVec_suffixVec, prefixVec_prefixVec, prefixVec_apply]
  simp_rw [hterm, Finset.sum_neg_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.mul_sum]
  by_cases h0 : discreteJoint p u = 0
  · simp [h0]
  · congr 1
    have hfac : ∀ t ∈ (Finset.univ : Finset (Fin T)),
        p t (prefixVec t.1 t.2.le u) (u t) ≠ 0 := fun t _ ↦
      (Finset.prod_ne_zero_iff.mp h0) t (Finset.mem_univ t)
    rw [discreteJoint_def, Real.log_prod hfac]

/-! ### Discrete MEF optimality, uniqueness, and online properties -/

private theorem log_eq_sub_one_iff_of_pos {x : ℝ} (hx : 0 < x) :
    Real.log x = x - 1 ↔ x = 1 := by
  constructor
  · intro h
    by_contra hne
    have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    have hexp : Real.exp (x - 1) = x := by rw [← h, Real.exp_log hx]
    linarith
  · intro h; simp [h]

private theorem gibbs_term_le {q N : ℝ} (hq : 0 ≤ q) (hN : 0 < N) :
    q * (-Real.log q - Real.log N) ≤ N⁻¹ - q := by
  rcases eq_or_lt_of_le hq with rfl | hqpos
  · simp [hN.le]
  · have hpos : 0 < N⁻¹ / q := div_pos (inv_pos.mpr hN) hqpos
    have hlog : -Real.log q - Real.log N = Real.log (N⁻¹ / q) := by
      rw [Real.log_div (inv_ne_zero hN.ne') hqpos.ne', Real.log_inv]; ring
    rw [hlog]
    calc q * Real.log (N⁻¹ / q) ≤ q * (N⁻¹ / q - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hqpos.le
      _ = N⁻¹ - q := by field_simp [hqpos.ne']

private theorem gibbs_term_eq_iff {q N : ℝ} (hq : 0 ≤ q) (hN : 0 < N) :
    q * (-Real.log q - Real.log N) = N⁻¹ - q ↔ q = N⁻¹ := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hq with rfl | hqpos
    · simp only [zero_mul, sub_zero] at heq
      linarith [inv_pos.mpr hN]
    · have hpos : 0 < N⁻¹ / q := div_pos (inv_pos.mpr hN) hqpos
      have hlog : -Real.log q - Real.log N = Real.log (N⁻¹ / q) := by
        rw [Real.log_div (inv_ne_zero hN.ne') hqpos.ne', Real.log_inv]; ring
      rw [hlog] at heq
      have hmul : q * Real.log (N⁻¹ / q) = q * (N⁻¹ / q - 1) := by
        rw [heq]; field_simp [hqpos.ne']
      have hdiv : N⁻¹ / q = 1 :=
        (log_eq_sub_one_iff_of_pos hpos).mp (mul_left_cancel₀ hqpos.ne' hmul)
      exact ((div_eq_one_iff_eq hqpos.ne').mp hdiv).symm
  · intro heq; subst heq; rw [Real.log_inv]; ring

private theorem gibbs_sum_diff [Fintype α]
    {S : Finset (Fin T → α)} {p : (t : Fin T) → (Fin t.1 → α) → α → ℝ}
    (hp : IsValidDiscreteCond S p) :
    (-∑ u : Fin T → α, discreteJoint p u * Real.log (discreteJoint p u)) -
        Real.log (S.card : ℝ) =
      ∑ u ∈ S, discreteJoint p u * (-Real.log (discreteJoint p u) - Real.log (S.card : ℝ)) := by
  have hsupp : ∑ u : Fin T → α, discreteJoint p u * Real.log (discreteJoint p u) =
      ∑ u ∈ S, discreteJoint p u * Real.log (discreteJoint p u) :=
    (Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ by simp [hp.2.2 u hu]).symm
  have hsum1 : ∑ u ∈ S, discreteJoint p u = 1 := sum_discreteJoint_mem_eq_one hp
  calc (-∑ u : Fin T → α, discreteJoint p u * Real.log (discreteJoint p u)) -
          Real.log (S.card : ℝ)
      = (-∑ u ∈ S, discreteJoint p u * Real.log (discreteJoint p u)) -
          (∑ u ∈ S, discreteJoint p u) * Real.log (S.card : ℝ) := by rw [hsupp, hsum1, one_mul]
    _ = ∑ u ∈ S, -(discreteJoint p u * Real.log (discreteJoint p u)) -
          ∑ u ∈ S, discreteJoint p u * Real.log (S.card : ℝ) := by
        rw [Finset.sum_neg_distrib, Finset.sum_mul]
    _ = ∑ u ∈ S, discreteJoint p u * (-Real.log (discreteJoint p u) - Real.log (S.card : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by ring

/-- The explicit discrete MEF satisfies `IsValidDiscreteCond` for every nonempty `S`. -/
theorem isValidDiscreteCond_discreteMef [Fintype α] [DecidableEq α]
    {S : Finset (Fin T → α)} (hS : S.Nonempty) :
    IsValidDiscreteCond S (discreteMef S) := by
  refine ⟨discreteMef_nonneg S, fun t uPrev ↦ ⟨?_, ?_⟩, ?_⟩
  · intro hpos
    rw [discretePrefixJoint_discreteMef hS t.1 t.2.le uPrev] at hpos
    have hcard : 0 < (discreteSubsequentSet S t.1 t.2.le uPrev).card := by
      by_contra h0
      have hz : (discreteSubsequentSet S t.1 t.2.le uPrev).card = 0 := by omega
      simp [hz] at hpos
    exact sum_discreteMef_eq_one S t uPrev (Finset.card_pos.mp hcard)
  · intro hzero
    right
    rw [discretePrefixJoint_discreteMef hS t.1 t.2.le uPrev] at hzero
    have hcard0 : (discreteSubsequentSet S t.1 t.2.le uPrev).card = 0 :=
      Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hzero).resolve_right
        (Nat.cast_ne_zero.mpr hS.card_pos.ne'))
    intro u; simp [discreteMef_def, hcard0]
  · intro u hu; simp [discreteJoint_discreteMef hS u, hu]

/-- Upper bound on total discrete conditional entropy: `∑_t H(U_t | U_{<t}) ≤ log |S|`. -/
theorem discrete_lemma_explicit_le [Fintype α]
    {S : Finset (Fin T → α)} (hS : S.Nonempty)
    {p : (t : Fin T) → (Fin t.1 → α) → α → ℝ} (hp : IsValidDiscreteCond S p) :
    ∑ t : Fin T, discreteCondEntropy p t ≤ Real.log (S.card : ℝ) := by
  rw [discrete_chain_rule hp]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hdiff := gibbs_sum_diff hp
  have hle :
      ∑ u ∈ S, discreteJoint p u * (-Real.log (discreteJoint p u) - Real.log (S.card : ℝ)) ≤
        ∑ u ∈ S, ((S.card : ℝ)⁻¹ - discreteJoint p u) :=
    Finset.sum_le_sum fun u _ ↦ gibbs_term_le (discreteJoint_nonneg hp.1 u) hSpos
  have hrhs : ∑ u ∈ S, ((S.card : ℝ)⁻¹ - discreteJoint p u) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sum_discreteJoint_mem_eq_one hp,
      mul_inv_cancel₀ hSpos.ne', sub_self]
  linarith

/-- Attainment of the system capacity `log |S|` by `discreteMef S`. -/
theorem discrete_lemma_explicit_attain [Fintype α] [DecidableEq α]
    {S : Finset (Fin T → α)} (hS : S.Nonempty) :
    ∑ t : Fin T, discreteCondEntropy (discreteMef S) t = Real.log (S.card : ℝ) := by
  rw [discrete_chain_rule (isValidDiscreteCond_discreteMef hS)]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsupp : ∑ u : Fin T → α,
        discreteJoint (discreteMef S) u * Real.log (discreteJoint (discreteMef S) u) =
      ∑ u ∈ S, (S.card : ℝ)⁻¹ * Real.log ((S.card : ℝ)⁻¹) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun u _ hu ↦ by
      simp [discreteJoint_discreteMef hS u, hu]]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [discreteJoint_discreteMef hS u, hu]
  rw [hsupp, Finset.sum_const, nsmul_eq_mul, Real.log_inv]
  field_simp [hSpos.ne']

/-- Uniqueness of the discrete maximum entropy feedback distribution on reachable prefixes. -/
theorem discrete_lemma_explicit_unique [Fintype α] [DecidableEq α]
    {S : Finset (Fin T → α)} (hS : S.Nonempty)
    {p : (t : Fin T) → (Fin t.1 → α) → α → ℝ} (hp : IsValidDiscreteCond S p)
    (heq : ∑ t : Fin T, discreteCondEntropy p t = Real.log (S.card : ℝ)) :
    (∀ u : Fin T → α, discreteJoint p u = if u ∈ S then (S.card : ℝ)⁻¹ else 0) ∧
    (∀ (t : Fin T) (uPrev : Fin t.1 → α),
      (discreteSubsequentSet S t.1 t.2.le uPrev).Nonempty →
      ∀ u : α, p t uPrev u = discreteMef S t uPrev u) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hjoint : ∀ u : Fin T → α, discreteJoint p u = if u ∈ S then (S.card : ℝ)⁻¹ else 0 := by
    have hchain := discrete_chain_rule hp
    have hdiff := gibbs_sum_diff hp
    have hrhs : ∑ u ∈ S, ((S.card : ℝ)⁻¹ - discreteJoint p u) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sum_discreteJoint_mem_eq_one hp,
        mul_inv_cancel₀ hSpos.ne', sub_self]
    have hsumeq :
        ∑ u ∈ S, discreteJoint p u * (-Real.log (discreteJoint p u) - Real.log (S.card : ℝ)) =
          ∑ u ∈ S, ((S.card : ℝ)⁻¹ - discreteJoint p u) := by linarith
    have hpt := (Finset.sum_eq_sum_iff_of_le fun u _ ↦
      gibbs_term_le (discreteJoint_nonneg hp.1 u) hSpos).mp hsumeq
    intro u
    split_ifs with hu
    · exact (gibbs_term_eq_iff (discreteJoint_nonneg hp.1 u) hSpos).mp (hpt u hu)
    · exact hp.2.2 u hu
  refine ⟨hjoint, ?_⟩
  have hpref : ∀ (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → α),
      discretePrefixJoint p k hk uPrev =
        ((discreteSubsequentSet S k hk uPrev).card : ℝ) / (S.card : ℝ) := by
    intro k hk uPrev
    rw [← sum_discreteJoint_joinVec hp k hk uPrev]
    simp_rw [hjoint]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rfl
  intro t uPrev hne u
  have hsnoc := discretePrefixJoint_snoc p t uPrev u
  rw [hpref (t.1 + 1) t.2 (Fin.snoc uPrev u), hpref t.1 t.2.le uPrev] at hsnoc
  have hdne : ((discreteSubsequentSet S t.1 t.2.le uPrev).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hSne : (S.card : ℝ) ≠ 0 := hSpos.ne'
  rw [discreteMef_def]
  have hmul : ((discreteSubsequentSet S t.1 t.2.le uPrev).card : ℝ) / (S.card : ℝ) *
      p t uPrev u = ((discreteSubsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)).card : ℝ) /
      (S.card : ℝ) := hsnoc.symm
  field_simp [hdne, hSne] at hmul ⊢
  linarith

/-- Explicit characterization, attainment, and uniqueness of discrete maximum entropy feedback. -/
theorem discrete_lemma_explicit [Fintype α] [DecidableEq α]
    {S : Finset (Fin T → α)} (hS : S.Nonempty) :
    (∀ p : (t : Fin T) → (Fin t.1 → α) → α → ℝ,
      IsValidDiscreteCond S p →
      ∑ t : Fin T, discreteCondEntropy p t ≤ Real.log (S.card : ℝ)) ∧
    (IsValidDiscreteCond S (discreteMef S) ∧
      ∑ t : Fin T, discreteCondEntropy (discreteMef S) t = Real.log (S.card : ℝ)) ∧
    (∀ p : (t : Fin T) → (Fin t.1 → α) → α → ℝ,
      IsValidDiscreteCond S p →
      ∑ t : Fin T, discreteCondEntropy p t = Real.log (S.card : ℝ) →
      (∀ u : Fin T → α, discreteJoint p u = if u ∈ S then (S.card : ℝ)⁻¹ else 0) ∧
      (∀ (t : Fin T) (uPrev : Fin t.1 → α),
        (discreteSubsequentSet S t.1 t.2.le uPrev).Nonempty →
        ∀ u : α, p t uPrev u = discreteMef S t uPrev u)) :=
  ⟨fun _ hp ↦ discrete_lemma_explicit_le hS hp,
   ⟨isValidDiscreteCond_discreteMef hS, discrete_lemma_explicit_attain hS⟩,
   fun _ hp heq ↦ discrete_lemma_explicit_unique hS hp heq⟩

/-- Online feasibility property of discrete MEF: choosing positive-probability actions at every
time step guarantees global trajectory feasibility. -/
theorem discrete_coro_property_feasibility [Fintype α] [DecidableEq α]
    (hT : 0 < T) (S : Finset (Fin T → α)) (u : Fin T → α)
    (hpos : ∀ t : Fin T, 0 < discreteMef S t (prefixVec t.1 t.2.le u) (u t)) :
    u ∈ S := by
  let tLast : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  have htLast : tLast.1 = T - 1 := rfl
  have hcard : 0 < (discreteSubsequentSet S (tLast.1 + 1) tLast.2
      (Fin.snoc (prefixVec tLast.1 tLast.2.le u) (u tLast))).card :=
    (discreteMef_pos_iff S tLast (prefixVec tLast.1 tLast.2.le u) (u tLast)).mp (hpos tLast)
  rw [snoc_prefixVec_apply] at hcard
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hcard
  rw [mem_discreteSubsequentSet_iff] at hv
  have heq : joinVec (tLast.1 + 1) tLast.2 (prefixVec (tLast.1 + 1) tLast.2 u, v) = u := by
    funext i
    have hi : i.1 < tLast.1 + 1 := by omega
    rw [joinVec_apply_lt (tLast.1 + 1) tLast.2 _ _ hi, prefixVec_apply]
  rwa [heq] at hv

/-- Online flexibility monotonicity of discrete MEF: a larger discrete MEF probability implies at
least as many subsequent feasible trajectories, unconditionally without extra guards. -/
theorem discrete_coro_property_flexibility [Fintype α] [DecidableEq α]
    (S : Finset (Fin T → α)) (t : Fin T) (uPrev : Fin t.1 → α) (u u' : α)
    (hle : discreteMef S t uPrev u' ≤ discreteMef S t uPrev u) :
    (discreteSubsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u')).card ≤
      (discreteSubsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)).card := by
  by_cases h0 : (discreteSubsequentSet S t.1 t.2.le uPrev).card = 0
  · have hu' : (discreteSubsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u')).card = 0 :=
      Nat.eq_zero_of_le_zero (h0 ▸ card_discreteSubsequentSet_snoc_le S t uPrev u')
    simp [hu']
  · have hpos : (0 : ℝ) < ((discreteSubsequentSet S t.1 t.2.le uPrev).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [discreteMef_def, discreteMef_def, div_le_div_iff_of_pos_right hpos] at hle
    exact Nat.cast_le.mp hle

/-! ### Discrete penalized predictive control equivalence and feasibility -/

/-- Extended-real single-stage discrete PPC objective `c_t(u) - β_t log p_t(u)` with
`log p_t(u) = -∞` whenever `p_t(u) ≤ 0`, so the penalty evaluates to `+∞` for `β_t > 0`, `0` for
`β_t = 0`, and `-∞` for `β_t < 0`. -/
noncomputable def discretePpcStageObj (c_t : α → ℝ) (β_t : ℝ) (p_t : α → ℝ) (u : α) : EReal :=
  ((c_t u : ℝ) : EReal) - ((β_t : ℝ) : EReal) *
    (if 0 < p_t u then ((Real.log (p_t u) : ℝ) : EReal) else ⊥)

/-- Unfolding lemma for `discretePpcStageObj`. -/
theorem discretePpcStageObj_def (c_t : α → ℝ) (β_t : ℝ) (p_t : α → ℝ) (u : α) :
    discretePpcStageObj c_t β_t p_t u =
      ((c_t u : ℝ) : EReal) - ((β_t : ℝ) : EReal) *
        (if 0 < p_t u then ((Real.log (p_t u) : ℝ) : EReal) else ⊥) := by rfl

/-- Evaluation of `discretePpcStageObj` when `0 < p_t u`. -/
theorem discretePpcStageObj_of_pos {c_t : α → ℝ} {β_t : ℝ} {p_t : α → ℝ} {u : α}
    (hp : 0 < p_t u) :
    discretePpcStageObj c_t β_t p_t u = ((c_t u - β_t * Real.log (p_t u) : ℝ) : EReal) := by
  simp [discretePpcStageObj_def, hp, ← EReal.coe_mul, ← EReal.coe_sub]

/-- Evaluation of `discretePpcStageObj` when `0 < β_t` and `p_t u ≤ 0`. -/
theorem discretePpcStageObj_of_nonpos {c_t : α → ℝ} {β_t : ℝ} {p_t : α → ℝ} {u : α}
    (hβ : 0 < β_t) (hp : p_t u ≤ 0) :
    discretePpcStageObj c_t β_t p_t u = ⊤ := by
  rw [discretePpcStageObj_def, ite_eq_right (not_lt.mpr hp),
    EReal.mul_bot_of_pos (by exact_mod_cast hβ), sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top]

/-- Evaluation of `discretePpcStageObj` when `β_t = 0`. -/
theorem discretePpcStageObj_of_zero {c_t : α → ℝ} {p_t : α → ℝ} {u : α} :
    discretePpcStageObj c_t 0 p_t u = ((c_t u : ℝ) : EReal) := by
  simp [discretePpcStageObj_def]

/-- Evaluation of `discretePpcStageObj` when `β_t < 0` and `p_t u ≤ 0`. -/
theorem discretePpcStageObj_of_neg_of_nonpos {c_t : α → ℝ} {β_t : ℝ} {p_t : α → ℝ} {u : α}
    (hβ : β_t < 0) (hp : p_t u ≤ 0) :
    discretePpcStageObj c_t β_t p_t u = ⊥ := by
  rw [discretePpcStageObj_def, ite_eq_right (not_lt.mpr hp),
    EReal.mul_bot_of_neg (by exact_mod_cast hβ), sub_eq_add_neg, EReal.neg_top, EReal.add_bot]

/-- Whenever `0 ≤ β_t`, `discretePpcStageObj` never attains `⊥`. -/
theorem discretePpcStageObj_ne_bot (c_t : α → ℝ) {β_t : ℝ} (hβ : 0 ≤ β_t)
    (p_t : α → ℝ) (u : α) :
    discretePpcStageObj c_t β_t p_t u ≠ ⊥ := by
  by_cases hp : 0 < p_t u
  · rw [discretePpcStageObj_of_pos hp]; exact EReal.coe_ne_bot _
  · rcases eq_or_lt_of_le hβ with rfl | hpos
    · rw [discretePpcStageObj_of_zero]; exact EReal.coe_ne_bot _
    · rw [discretePpcStageObj_of_nonpos hpos (not_lt.mp hp)]; exact top_ne_bot

/-- Extended-real total discrete MEF-penalized objective over the horizon. -/
noncomputable def discretePenalizedObj [Fintype α] [DecidableEq α]
    (c : Fin T → α → ℝ) (β : ℝ) (S : Finset (Fin T → α)) (u : Fin T → α) : EReal :=
  ∑ t : Fin T, discretePpcStageObj (c t) β (discreteMef S t (prefixVec t.1 t.2.le u)) (u t)

/-- Unfolding lemma for `discretePenalizedObj`. -/
theorem discretePenalizedObj_def [Fintype α] [DecidableEq α]
    (c : Fin T → α → ℝ) (β : ℝ) (S : Finset (Fin T → α)) (u : Fin T → α) :
    discretePenalizedObj c β S u =
      ∑ t : Fin T,
        discretePpcStageObj (c t) β (discreteMef S t (prefixVec t.1 t.2.le u)) (u t) := by rfl

private theorem finset_sum_ereal_ne_bot {ι : Type*} (s : Finset ι)
    (f : ι → EReal) (hf : ∀ i ∈ s, f i ≠ ⊥) :
    ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s),
       ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private theorem ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- On feasible trajectories `u ∈ S`, `discretePenalizedObj` shifts the cumulative cost by the
constant `β * log |S|`. -/
theorem discretePenalizedObj_of_mem [Fintype α] [DecidableEq α]
    (c : Fin T → α → ℝ) (β : ℝ) {S : Finset (Fin T → α)} {u : Fin T → α} (hu : u ∈ S) :
    discretePenalizedObj c β S u =
      ((∑ t : Fin T, c t (u t) + β * Real.log (S.card : ℝ) : ℝ) : EReal) := by
  have hpos : ∀ t : Fin T, 0 < discreteMef S t (prefixVec t.1 t.2.le u) (u t) := fun t ↦ by
    rw [discreteMef_pos_iff, snoc_prefixVec_apply]
    exact card_discreteSubsequentSet_pos_of_mem hu (t.1 + 1) t.2
  rw [discretePenalizedObj_def]
  have hsum : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      discretePpcStageObj (c t) β (discreteMef S t (prefixVec t.1 t.2.le u)) (u t) =
        ((c t (u t) - β * Real.log (discreteMef S t (prefixVec t.1 t.2.le u) (u t)) : ℝ) :
          EReal) := fun t _ ↦ discretePpcStageObj_of_pos (hpos t)
  rw [Finset.sum_congr rfl hsum, ← ereal_coe_sum]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlog : ∑ t : Fin T, Real.log (discreteMef S t (prefixVec t.1 t.2.le u) (u t)) =
      -Real.log (S.card : ℝ) := by
    rw [← Real.log_prod fun t _ ↦ (hpos t).ne', ← discreteJoint_def,
      discreteJoint_discreteMef ⟨u, hu⟩ u, ite_eq_left_iff.mpr fun h ↦ (h hu).elim, Real.log_inv]
  rw [hlog]
  ring

/-- Outside `S`, for any `β > 0`, `discretePenalizedObj` evaluates to `⊤`. -/
theorem discretePenalizedObj_of_not_mem [Fintype α] [DecidableEq α]
    (c : Fin T → α → ℝ) {β : ℝ} (hβ : 0 < β) {S : Finset (Fin T → α)} (hS : S.Nonempty)
    {u : Fin T → α} (hu : u ∉ S) :
    discretePenalizedObj c β S u = ⊤ := by
  have hprod : ∏ t : Fin T, discreteMef S t (prefixVec t.1 t.2.le u) (u t) = 0 := by
    rw [← discreteJoint_def, discreteJoint_discreteMef hS u,
      ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
  obtain ⟨t₀, _, ht₀⟩ := Finset.prod_eq_zero_iff.mp hprod
  rw [discretePenalizedObj_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
    discretePpcStageObj_of_nonpos hβ ht₀.le]
  exact EReal.top_add_of_ne_bot (finset_sum_ereal_ne_bot _ _ fun t _ ↦
    discretePpcStageObj_ne_bot _ hβ.le _ _)

/-- Exact equivalence between constrained offline optimization over `S` and unconstrained
minimization of the discrete MEF-penalized objective for any `β > 0`. -/
theorem discrete_lemma_connection [Fintype α] [DecidableEq α]
    (c : Fin T → α → ℝ) {β : ℝ} (hβ : 0 < β) {S : Finset (Fin T → α)} (hS : S.Nonempty)
    (u : Fin T → α) :
    IsMinOn (discretePenalizedObj c β S) Set.univ u ↔
      u ∈ S ∧ IsMinOn (fun v ↦ ∑ t : Fin T, c t (v t)) (S : Set (Fin T → α)) u := by
  constructor
  · intro hmin
    have hu : u ∈ S := by
      by_contra hnot
      have ⟨v, hv⟩ := hS
      have hle : discretePenalizedObj c β S u ≤ discretePenalizedObj c β S v :=
        hmin (Set.mem_univ v)
      rw [discretePenalizedObj_of_not_mem c hβ hS hnot, discretePenalizedObj_of_mem c β hv] at hle
      exact not_le_of_gt (EReal.coe_lt_top _) hle
    refine ⟨hu, fun v hv ↦ ?_⟩
    have hv' : v ∈ S := hv
    have hle : discretePenalizedObj c β S u ≤ discretePenalizedObj c β S v :=
      hmin (Set.mem_univ v)
    rw [discretePenalizedObj_of_mem c β hu, discretePenalizedObj_of_mem c β hv',
      EReal.coe_le_coe_iff] at hle
    change ∑ t : Fin T, c t (u t) ≤ ∑ t : Fin T, c t (v t)
    linarith
  · rintro ⟨hu, hmin⟩ v _
    change discretePenalizedObj c β S u ≤ discretePenalizedObj c β S v
    by_cases hv : v ∈ S
    · rw [discretePenalizedObj_of_mem c β hu, discretePenalizedObj_of_mem c β hv,
        EReal.coe_le_coe_iff]
      have hle : ∑ t : Fin T, c t (u t) ≤ ∑ t : Fin T, c t (v t) := hmin hv
      linarith
    · rw [discretePenalizedObj_of_not_mem c hβ hS hv]
      exact le_top

/-- Online feasibility of discrete penalized predictive control: with positive tuning parameters
`β t > 0`, selecting a minimizer of the single-stage discrete PPC objective at every step
guarantees `u ∈ S`. -/
theorem discrete_corollary_feasibility [Fintype α] [DecidableEq α]
    {S : Finset (Fin T → α)} (hS : S.Nonempty) (c : Fin T → α → ℝ) {β : Fin T → ℝ}
    (hβ : ∀ t : Fin T, 0 < β t) (u : Fin T → α)
    (hppc : ∀ t : Fin T,
      IsMinOn (discretePpcStageObj (c t) (β t) (discreteMef S t (prefixVec t.1 t.2.le u)))
        Set.univ (u t)) :
    u ∈ S := by
  have hind : ∀ (k : ℕ) (hk : k ≤ T),
      (discreteSubsequentSet S k hk (prefixVec k hk u)).Nonempty := by
    intro k
    induction k with
    | zero => intro _; rw [discreteSubsequentSet_zero]; exact hS
    | succ k ih =>
      intro hk1
      let t : Fin T := ⟨k, hk1⟩
      have hne : (discreteSubsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u)).Nonempty :=
        ih t.2.le
      have hsumpos : 0 < ∑ a : α,
          (discreteSubsequentSet S (t.1 + 1) t.2
            (Fin.snoc (prefixVec t.1 t.2.le u) a)).card := by
        rw [sum_card_discreteSubsequentSet_snoc]
        exact hne.card_pos
      have hex : ∃ a : α,
          0 < (discreteSubsequentSet S (t.1 + 1) t.2
            (Fin.snoc (prefixVec t.1 t.2.le u) a)).card := by
        by_contra hall
        push Not at hall
        have hz : ∑ a : α, (discreteSubsequentSet S (t.1 + 1) t.2
            (Fin.snoc (prefixVec t.1 t.2.le u) a)).card = 0 :=
          Finset.sum_eq_zero fun a _ ↦ Nat.eq_zero_of_le_zero (hall a)
        omega
      obtain ⟨a, ha⟩ := hex
      have hposa : 0 < discreteMef S t (prefixVec t.1 t.2.le u) a :=
        (discreteMef_pos_iff S t (prefixVec t.1 t.2.le u) a).mpr ha
      have hle : discretePpcStageObj (c t) (β t) (discreteMef S t (prefixVec t.1 t.2.le u)) (u t) ≤
          discretePpcStageObj (c t) (β t) (discreteMef S t (prefixVec t.1 t.2.le u)) a :=
        hppc t (Set.mem_univ a)
      have hlt : discretePpcStageObj (c t) (β t) (discreteMef S t (prefixVec t.1 t.2.le u)) (u t) <
          ⊤ :=
        lt_of_le_of_lt hle (by rw [discretePpcStageObj_of_pos hposa]; exact EReal.coe_lt_top _)
      have hposu : 0 < discreteMef S t (prefixVec t.1 t.2.le u) (u t) := by
        by_contra hnot
        rw [discretePpcStageObj_of_nonpos (hβ t) (le_of_not_gt hnot)] at hlt
        exact lt_irrefl ⊤ hlt
      have hcard := (discreteMef_pos_iff S t (prefixVec t.1 t.2.le u) (u t)).mp hposu
      rw [snoc_prefixVec_apply] at hcard
      exact Finset.card_pos.mp hcard
  have htop := (hind T le_rfl).card_pos
  have hpre : prefixVec T le_rfl u = u := by funext i; rw [prefixVec_apply]
  rw [hpre, card_discreteSubsequentSet_top] at htop
  by_contra hnot
  simp [hnot] at htop

/-! ### Three-slot single-EV toy example -/

/-- Feasible action trajectory set for the three-slot single-EV toy example with binary power
levels `0, 1` and total energy requirement `1`. -/
def toyFeasibleSet : Finset (Fin 3 → Fin 2) :=
  Finset.univ.filter fun u ↦ ∑ t : Fin 3, (u t : ℕ) = 1

/-- Unfolding lemma for `toyFeasibleSet`. -/
theorem toyFeasibleSet_def :
    toyFeasibleSet = Finset.univ.filter fun u : Fin 3 → Fin 2 ↦ ∑ t : Fin 3, (u t : ℕ) = 1 := by
  rfl

/-- Explicit enumeration of the three feasible trajectories in `toyFeasibleSet`. -/
theorem toyFeasibleSet_eq :
    toyFeasibleSet = {![0, 0, 1], ![0, 1, 0], ![1, 0, 0]} := by
  decide

/-- The feasible set of the toy example has cardinality `3`. -/
theorem toyFeasibleSet_card : toyFeasibleSet.card = 3 := by
  decide

private def toySet : Finset (Fin 3 → Fin 2) := {![0, 0, 1], ![0, 1, 0], ![1, 0, 0]}

private theorem snoc_empty_fin2 (a : Fin 2) : Fin.snoc (![] : Fin 0 → Fin 2) a = ![a] := by
  funext i; fin_cases i; rfl

private theorem snoc_one_fin2 (a b : Fin 2) : Fin.snoc ![a] b = ![a, b] := by
  funext i; fin_cases i <;> rfl

private theorem snoc_two_fin2 (a b c : Fin 2) : Fin.snoc ![a, b] c = ![a, b, c] := by
  funext i; fin_cases i <;> rfl

private theorem card_toy_sub_one (a : Fin 2) :
    (discreteSubsequentSet toyFeasibleSet 1 (by omega : 1 ≤ 3) ![a]).card =
      (toySet.filter fun u ↦ u 0 = a).card := by
  rw [card_discreteSubsequentSet_eq_filter, toyFeasibleSet_eq]
  congr 1; ext u
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hu, hp⟩ ↦ ⟨hu, by simpa [prefixVec_apply] using congrFun hp 0⟩,
    fun ⟨hu, h0⟩ ↦ ⟨hu, by funext i; fin_cases i; simpa [prefixVec_apply] using h0⟩⟩

private theorem card_toy_sub_two (a b : Fin 2) :
    (discreteSubsequentSet toyFeasibleSet 2 (by omega : 2 ≤ 3) ![a, b]).card =
      (toySet.filter fun u ↦ u 0 = a ∧ u 1 = b).card := by
  rw [card_discreteSubsequentSet_eq_filter, toyFeasibleSet_eq]
  congr 1; ext u
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hu, hp⟩ ↦ ⟨hu, by simpa [prefixVec_apply] using congrFun hp 0,
      by simpa [prefixVec_apply] using congrFun hp 1⟩,
    fun ⟨hu, h0, h1⟩ ↦ ⟨hu, by
      funext i; fin_cases i
      · simpa [prefixVec_apply] using h0
      · simpa [prefixVec_apply] using h1⟩⟩

private theorem toy_mef_step0 (a : Fin 2) :
    discreteMef toyFeasibleSet 0 ![] a =
      ((toySet.filter fun u ↦ u 0 = a).card : ℝ) / 3 := by
  rw [discreteMef_def, snoc_empty_fin2]
  change ((discreteSubsequentSet toyFeasibleSet 1 (by omega : 1 ≤ 3) ![a]).card : ℝ) /
      ((discreteSubsequentSet toyFeasibleSet 0 (Nat.zero_le 3) ![]).card : ℝ) = _
  rw [card_toy_sub_one, card_discreteSubsequentSet_zero, toyFeasibleSet_card]
  norm_num

private theorem toy_mef_step1 (a b : Fin 2) :
    discreteMef toyFeasibleSet 1 ![a] b =
      ((toySet.filter fun u ↦ u 0 = a ∧ u 1 = b).card : ℝ) /
        ((toySet.filter fun u ↦ u 0 = a).card : ℝ) := by
  rw [discreteMef_def, snoc_one_fin2]
  change ((discreteSubsequentSet toyFeasibleSet 2 (by omega : 2 ≤ 3) ![a, b]).card : ℝ) /
      ((discreteSubsequentSet toyFeasibleSet 1 (by omega : 1 ≤ 3) ![a]).card : ℝ) = _
  rw [card_toy_sub_two, card_toy_sub_one]

private theorem toy_mef_step2 (a b c : Fin 2) :
    discreteMef toyFeasibleSet 2 ![a, b] c =
      ((if (![a, b, c] : Fin 3 → Fin 2) ∈ toySet then 1 else 0 : ℕ) : ℝ) /
        ((toySet.filter fun u ↦ u 0 = a ∧ u 1 = b).card : ℝ) := by
  rw [discreteMef_def, snoc_two_fin2]
  change ((discreteSubsequentSet toyFeasibleSet 3 le_rfl ![a, b, c]).card : ℝ) /
      ((discreteSubsequentSet toyFeasibleSet 2 (by omega : 2 ≤ 3) ![a, b]).card : ℝ) = _
  rw [card_discreteSubsequentSet_top, card_toy_sub_two, toyFeasibleSet_eq]
  rfl

/-- Toy example MEF entry `p_1^*(0) = 2 / 3`. -/
theorem toy_mef_0_0 : discreteMef toyFeasibleSet 0 ![] 0 = 2 / 3 := by
  rw [toy_mef_step0, show (toySet.filter fun u ↦ u 0 = 0).card = 2 by decide]; norm_num

/-- Toy example MEF entry `p_1^*(1) = 1 / 3`. -/
theorem toy_mef_0_1 : discreteMef toyFeasibleSet 0 ![] 1 = 1 / 3 := by
  rw [toy_mef_step0, show (toySet.filter fun u ↦ u 0 = 1).card = 1 by decide]; norm_num

/-- Toy example MEF entry `p_2^*(0 | 0) = 1 / 2`. -/
theorem toy_mef_1_0_0 : discreteMef toyFeasibleSet 1 ![0] 0 = 1 / 2 := by
  rw [toy_mef_step1, show (toySet.filter fun u ↦ u 0 = 0 ∧ u 1 = 0).card = 1 by decide,
    show (toySet.filter fun u ↦ u 0 = 0).card = 2 by decide]; norm_num

/-- Toy example MEF entry `p_2^*(1 | 0) = 1 / 2`. -/
theorem toy_mef_1_0_1 : discreteMef toyFeasibleSet 1 ![0] 1 = 1 / 2 := by
  rw [toy_mef_step1, show (toySet.filter fun u ↦ u 0 = 0 ∧ u 1 = 1).card = 1 by decide,
    show (toySet.filter fun u ↦ u 0 = 0).card = 2 by decide]; norm_num

/-- Toy example MEF entry `p_2^*(0 | 1) = 1`. -/
theorem toy_mef_1_1_0 : discreteMef toyFeasibleSet 1 ![1] 0 = 1 := by
  rw [toy_mef_step1, show (toySet.filter fun u ↦ u 0 = 1 ∧ u 1 = 0).card = 1 by decide,
    show (toySet.filter fun u ↦ u 0 = 1).card = 1 by decide]; norm_num

/-- Toy example MEF entry `p_2^*(1 | 1) = 0`. -/
theorem toy_mef_1_1_1 : discreteMef toyFeasibleSet 1 ![1] 1 = 0 := by
  rw [toy_mef_step1, show (toySet.filter fun u ↦ u 0 = 1 ∧ u 1 = 1).card = 0 by decide,
    show (toySet.filter fun u ↦ u 0 = 1).card = 1 by decide]; norm_num

/-- Toy example MEF entry `p_3^*(1 | (0, 0)) = 1`. -/
theorem toy_mef_2_00_1 : discreteMef toyFeasibleSet 2 ![0, 0] 1 = 1 := by
  rw [toy_mef_step2, show (if (![0, 0, 1] : Fin 3 → Fin 2) ∈ toySet then 1 else 0) = 1 by decide,
    show (toySet.filter fun u ↦ u 0 = 0 ∧ u 1 = 0).card = 1 by decide]; norm_num

/-- Toy example MEF entry `p_3^*(0 | (0, 0)) = 0`. -/
theorem toy_mef_2_00_0 : discreteMef toyFeasibleSet 2 ![0, 0] 0 = 0 := by
  rw [toy_mef_step2, show (if (![0, 0, 0] : Fin 3 → Fin 2) ∈ toySet then 1 else 0) = 0 by decide,
    show (toySet.filter fun u ↦ u 0 = 0 ∧ u 1 = 0).card = 1 by decide]; norm_num

/-- Toy example MEF entry `p_3^*(0 | (0, 1)) = 1`. -/
theorem toy_mef_2_01_0 : discreteMef toyFeasibleSet 2 ![0, 1] 0 = 1 := by
  rw [toy_mef_step2, show (if (![0, 1, 0] : Fin 3 → Fin 2) ∈ toySet then 1 else 0) = 1 by decide,
    show (toySet.filter fun u ↦ u 0 = 0 ∧ u 1 = 1).card = 1 by decide]; norm_num

/-- Toy example MEF entry `p_3^*(1 | (0, 1)) = 0`. -/
theorem toy_mef_2_01_1 : discreteMef toyFeasibleSet 2 ![0, 1] 1 = 0 := by
  rw [toy_mef_step2, show (if (![0, 1, 1] : Fin 3 → Fin 2) ∈ toySet then 1 else 0) = 0 by decide,
    show (toySet.filter fun u ↦ u 0 = 0 ∧ u 1 = 1).card = 1 by decide]; norm_num

/-- Toy example MEF entry `p_3^*(0 | (1, 0)) = 1`. -/
theorem toy_mef_2_10_0 : discreteMef toyFeasibleSet 2 ![1, 0] 0 = 1 := by
  rw [toy_mef_step2, show (if (![1, 0, 0] : Fin 3 → Fin 2) ∈ toySet then 1 else 0) = 1 by decide,
    show (toySet.filter fun u ↦ u 0 = 1 ∧ u 1 = 0).card = 1 by decide]; norm_num

/-- Toy example MEF entry `p_3^*(1 | (1, 0)) = 0`. -/
theorem toy_mef_2_10_1 : discreteMef toyFeasibleSet 2 ![1, 0] 1 = 0 := by
  rw [toy_mef_step2, show (if (![1, 0, 1] : Fin 3 → Fin 2) ∈ toySet then 1 else 0) = 0 by decide,
    show (toySet.filter fun u ↦ u 0 = 1 ∧ u 1 = 0).card = 1 by decide]; norm_num

/-- Toy example MEF entry `p_3^*(0 | (1, 1)) = 0`. -/
theorem toy_mef_2_11_0 : discreteMef toyFeasibleSet 2 ![1, 1] 0 = 0 := by
  rw [toy_mef_step2, show (if (![1, 1, 0] : Fin 3 → Fin 2) ∈ toySet then 1 else 0) = 0 by decide,
    show (toySet.filter fun u ↦ u 0 = 1 ∧ u 1 = 1).card = 0 by decide]; norm_num

/-- Toy example MEF entry `p_3^*(1 | (1, 1)) = 0`. -/
theorem toy_mef_2_11_1 : discreteMef toyFeasibleSet 2 ![1, 1] 1 = 0 := by
  rw [toy_mef_step2, show (if (![1, 1, 1] : Fin 3 → Fin 2) ∈ toySet then 1 else 0) = 0 by decide,
    show (toySet.filter fun u ↦ u 0 = 1 ∧ u 1 = 1).card = 0 by decide]; norm_num

/-- The total conditional entropy of the toy example MEF equals `log 3`. -/
theorem toy_mef_total_entropy :
    ∑ t : Fin 3, discreteCondEntropy (discreteMef toyFeasibleSet) t = Real.log 3 := by
  have hne : toyFeasibleSet.Nonempty := Finset.card_pos.mp (by rw [toyFeasibleSet_card]; omega)
  rw [discrete_lemma_explicit_attain hne, toyFeasibleSet_card]
  norm_num

end

end Papers.arxiv_2012_11261
