module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Bassilakis, Andrew Drucker, Mika Göös,
   Lunjia Hu, Weiyun Ma, and Li-Yang Tan, "The Power of Many Samples in Query Complexity",
   lipics-icalp-2020-9, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.9. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2020_9.Defs
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Compression and Correlated-Sample Error Reduction (Fact 1.1)

This module proves:

- An on-the-fly sample-index compression lemma (`exists_compressed_tree`,
  `kCorrComplexity_max_one_le`) showing that any depth-`L` decision tree on `k` i.i.d. samples
  can be compressed to use at most `max 1 L` samples without changing its acceptance probability
  under any product distribution.
- **Fact 1.1** (`fact_1_1_corr_error_reduction`): error reduction for correlated samples via
  majority voting over fresh blocks of samples and Hoeffding bounds.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_9

/-! ## On-the-Fly Sample Compression (WLOG `k ≤ max 1 depth(T)`) -/

/-- Compress sample indices on the fly using a running permutation `σ : Equiv.Perm (Fin k)`:
given `r` previously queried samples `0, ..., r - 1`, whenever a node queries an unqueried
sample `σ j ≥ r`, swap `σ j` with `r` in the running permutation. -/
private def compressTree {n k : ℕ} {A β : Type*} :
    ℕ → Equiv.Perm (Fin k) → AlphabetDecisionTree (Fin k × Fin n) A β →
      AlphabetDecisionTree (Fin k × Fin n) A β
  | _, _, .leaf b => .leaf b
  | r, σ, .node (j, i) children =>
    let j' := σ j
    if j'.1 < r then
      .node (j', i) fun s => compressTree r σ (children s)
    else if hr : r < k then
      let τ : Equiv.Perm (Fin k) := Equiv.swap j' ⟨r, hr⟩
      .node (⟨r, hr⟩, i) fun s => compressTree (r + 1) (τ * σ) (children s)
    else
      .node (j', i) fun s => compressTree r σ (children s)

private theorem depth_compressTree {n k : ℕ} {A β : Type*} [Fintype A]
    (r : ℕ) (σ : Equiv.Perm (Fin k)) (t : AlphabetDecisionTree (Fin k × Fin n) A β) :
    (compressTree r σ t).depth = t.depth := by
  induction t generalizing r σ with
  | leaf b => rfl
  | node p children ih =>
    rcases p with ⟨j, i⟩
    simp only [compressTree]
    split_ifs with hlt hr
    · simp only [AlphabetDecisionTree.depth_node]
      congr 1; exact Finset.sup_congr rfl fun s _ => ih s r σ
    · simp only [AlphabetDecisionTree.depth_node]
      congr 1; exact Finset.sup_congr rfl fun s _ => ih s (r + 1) _
    · simp only [AlphabetDecisionTree.depth_node]
      congr 1; exact Finset.sup_congr rfl fun s _ => ih s r σ

/-- Predicate stating that every sample index queried in `t` is strictly less than `m`. -/
private def QueriesSamplesLt {n k : ℕ} {A β : Type*} (m : ℕ) :
    AlphabetDecisionTree (Fin k × Fin n) A β → Prop
  | .leaf _ => True
  | .node (j, _) children => j.1 < m ∧ ∀ s, QueriesSamplesLt m (children s)

private theorem queriesSamplesLt_mono {n k m₁ m₂ : ℕ} {A β : Type*} (hm : m₁ ≤ m₂)
    {t : AlphabetDecisionTree (Fin k × Fin n) A β} (ht : QueriesSamplesLt m₁ t) :
    QueriesSamplesLt m₂ t := by
  induction t with
  | leaf _ => trivial
  | node p children ih =>
    rcases p with ⟨j, i⟩
    exact ⟨lt_of_lt_of_le ht.1 hm, fun s => ih s (ht.2 s)⟩

private theorem queriesSamplesLt_compressTree {n k : ℕ} {A β : Type*} [Fintype A]
    (r : ℕ) (σ : Equiv.Perm (Fin k)) (t : AlphabetDecisionTree (Fin k × Fin n) A β)
    (hrk : r + t.depth ≤ k) :
    QueriesSamplesLt (r + t.depth) (compressTree r σ t) := by
  induction t generalizing r σ with
  | leaf _ => trivial
  | node p children ih =>
    rcases p with ⟨j, i⟩
    have hdepth_pos : 1 ≤ (AlphabetDecisionTree.node (j, i) children).depth := by
      simp [AlphabetDecisionTree.depth_node]
    have hr : r < k := by omega
    dsimp only [compressTree]
    by_cases hlt : (σ j).1 < r
    · simp only [hlt, ↓reduceIte]
      refine ⟨by omega, fun s => ?_⟩
      have hcs : (children s).depth + 1 ≤ (AlphabetDecisionTree.node (j, i) children).depth :=
        AlphabetDecisionTree.depth_child_add_one_le _ _ s
      exact queriesSamplesLt_mono (by omega) (ih s r σ (by omega))
    · simp only [hlt, ↓reduceIte, hr, ↓reduceDIte]
      refine ⟨by dsimp only; omega, fun s => ?_⟩
      have hcs : (children s).depth + 1 ≤ (AlphabetDecisionTree.node (j, i) children).depth :=
        AlphabetDecisionTree.depth_child_add_one_le _ _ s
      exact queriesSamplesLt_mono (by omega) (ih s (r + 1) _ (by omega))

/-- Restrict a tree whose queried sample indices are all `< k'` to `Fin k' × Fin n`. -/
private def shrinkTree {n k k' : ℕ} {A β : Type*} :
    (t : AlphabetDecisionTree (Fin k × Fin n) A β) → QueriesSamplesLt k' t →
      AlphabetDecisionTree (Fin k' × Fin n) A β
  | .leaf b, _ => .leaf b
  | .node (j, i) children, ht =>
    .node (⟨j.1, ht.1⟩, i) fun s => shrinkTree (children s) (ht.2 s)

private theorem depth_shrinkTree {n k k' : ℕ} {A β : Type*} [Fintype A]
    (t : AlphabetDecisionTree (Fin k × Fin n) A β) (ht : QueriesSamplesLt k' t) :
    (shrinkTree t ht).depth = t.depth := by
  induction t with
  | leaf _ => rfl
  | node p children ih =>
    rcases p with ⟨j, i⟩
    simp only [shrinkTree, AlphabetDecisionTree.depth_node]
    congr 1; exact Finset.sup_congr rfl fun s _ => ih s (ht.2 s)

private theorem mapQueries_shrinkTree {n k k' : ℕ} {A β : Type*} (hkk : k' ≤ k)
    (t : AlphabetDecisionTree (Fin k × Fin n) A β) (ht : QueriesSamplesLt k' t) :
    (shrinkTree t ht).mapQueries (fun p : Fin k' × Fin n => (Fin.castLE hkk p.1, p.2)) = t := by
  induction t with
  | leaf _ => rfl
  | node p children ih =>
    rcases p with ⟨j, i⟩
    simp only [shrinkTree, AlphabetDecisionTree.mapQueries_node]
    congr 1
    · funext s; exact ih s (ht.2 s)

/-- Conditional expectation identity for `compressTree`: fixing all samples with index `< r`
and averaging over i.i.d. samples `≥ r` drawn from `d`, `compressTree r σ t` has the same
acceptance probability as `t` with queries permuted by `σ`. -/
private theorem sum_compressTree_eq {n k : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (d : PMF (Fin n → A)) (r : ℕ) (σ : Equiv.Perm (Fin k))
    (t : AlphabetDecisionTree (Fin k × Fin n) A Bool) (hrk : r ≤ k)
    (u : (j : Fin k) → j.1 < r → Fin n → A) :
    (∑ x : Fin k × Fin n → A,
        (if ∀ (j : Fin k) (hj : j.1 < r), (fun i => x (j, i)) = u j hj then
          ∏ j : Fin k with ¬ j.1 < r, (d (fun i => x (j, i))).toReal
        else 0) *
        if (compressTree r σ t).eval x = true then 1 else 0) =
      ∑ x : Fin k × Fin n → A,
        (if ∀ (j : Fin k) (hj : j.1 < r), (fun i => x (j, i)) = u j hj then
          ∏ j : Fin k with ¬ j.1 < r, (d (fun i => x (j, i))).toReal
        else 0) *
        if (t.mapQueries fun p => (σ p.1, p.2)).eval x = true then 1 else 0 := by
  induction t generalizing r σ u with
  | leaf b => rfl
  | node p children ih =>
    rcases p with ⟨j, i⟩
    set j' := σ j
    by_cases hlt : j'.1 < r
    · have hct : compressTree r σ (AlphabetDecisionTree.node (j, i) children) =
          AlphabetDecisionTree.node (j', i) (fun s => compressTree r σ (children s)) := by
        simp [compressTree, j', hlt]
      have hlhs : ∀ x : Fin k × Fin n → A,
          (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq then
            ∏ q : Fin k with ¬ q.1 < r, (d (fun l => x (q, l))).toReal else 0) *
          (if (compressTree r σ (AlphabetDecisionTree.node (j, i) children)).eval x = true
            then 1 else 0) =
          (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq then
            ∏ q : Fin k with ¬ q.1 < r, (d (fun l => x (q, l))).toReal else 0) *
          (if (compressTree r σ (children (u j' hlt i))).eval x = true then 1 else 0) := by
        intro x
        rw [hct]
        simp only [AlphabetDecisionTree.eval_node]
        by_cases h : ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq
        · have hx : x (j', i) = u j' hlt i := congrFun (h j' hlt) i
          simp [hx]
        · simp [h]
      have hrhs : ∀ x : Fin k × Fin n → A,
          (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq then
            ∏ q : Fin k with ¬ q.1 < r, (d (fun l => x (q, l))).toReal else 0) *
          (if ((AlphabetDecisionTree.node (j, i) children).mapQueries
              fun q => (σ q.1, q.2)).eval x = true then 1 else 0) =
          (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq then
            ∏ q : Fin k with ¬ q.1 < r, (d (fun l => x (q, l))).toReal else 0) *
          (if ((children (u j' hlt i)).mapQueries fun q => (σ q.1, q.2)).eval x = true
            then 1 else 0) := by
        intro x
        simp only [AlphabetDecisionTree.mapQueries_node, AlphabetDecisionTree.eval_node]
        by_cases h : ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq
        · have hx : x (j', i) = u j' hlt i := congrFun (h j' hlt) i
          simp [j', hx]
        · simp [h]
      exact (Finset.sum_congr rfl fun x _ => hlhs x).trans
        ((ih (u j' hlt i) r σ hrk u).trans (Finset.sum_congr rfl fun x _ => (hrhs x).symm))
    · have hr : r < k := lt_of_le_of_lt (not_lt.mp hlt) j'.isLt
      let rFin : Fin k := ⟨r, hr⟩
      let τ : Equiv.Perm (Fin k) := Equiv.swap j' rFin
      have hτ_fix : ∀ (q : Fin k), q.1 < r → τ q = q := fun q hq => by
        have h1 : q ≠ j' := fun h => hlt (h ▸ hq)
        have h2 : q ≠ rFin := fun h => by
          have := congrArg Fin.val h; simp [rFin] at this; omega
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      have hτ_lt : ∀ (q : Fin k), (τ q).1 < r ↔ q.1 < r := by
        intro q
        by_cases hq : q.1 < r
        · simp [hτ_fix q hq, hq]
        · constructor
          · intro hlt'
            have := hτ_fix (τ q) hlt'
            rw [Equiv.swap_apply_self] at this
            exact absurd (this ▸ hlt') hq
          · exact fun h => absurd h hq
      -- Reindex RHS by the permutation `τ` on sample coordinates.
      let permX : (Fin k × Fin n → A) ≃ (Fin k × Fin n → A) :=
        Equiv.arrowCongr (Equiv.prodCongr τ (Equiv.refl (Fin n))) (Equiv.refl A)
      have hperm_eval (x : Fin k × Fin n → A) :
          (AlphabetDecisionTree.node (j, i) children |>.mapQueries fun q => (σ q.1, q.2)).eval
            (permX x) =
          (AlphabetDecisionTree.node (j, i) children |>.mapQueries
            fun q => ((τ * σ) q.1, q.2)).eval x := by
        simp only [AlphabetDecisionTree.eval_mapQueries]
        congr 1
      have hperm_weight (x : Fin k × Fin n → A) :
          (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => permX x (q, l)) = u q hq then
            ∏ q : Fin k with ¬ q.1 < r, (d (fun l => permX x (q, l))).toReal else 0) =
          (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq then
            ∏ q : Fin k with ¬ q.1 < r, (d (fun l => x (q, l))).toReal else 0) := by
        have hcond : (∀ (q : Fin k) (hq : q.1 < r), (fun l => permX x (q, l)) = u q hq) ↔
            (∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq) := by
          refine forall₂_congr fun q hq => ?_
          have hq' : τ.symm q = q := by rw [Equiv.symm_swap]; exact hτ_fix q hq
          change (fun l => x (τ.symm q, l)) = u q hq ↔ (fun l => x (q, l)) = u q hq
          rw [hq']
        by_cases hc : ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq
        · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr hc)),
            ite_eq_left_of_eq_true _ _ (eq_true hc)]
          refine Finset.prod_bij (fun q _ => τ.symm q)
            (fun q hq => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              rw [Equiv.symm_swap, hτ_lt]; exact hq)
            (fun q₁ _ q₂ _ h => τ.symm.injective h)
            (fun q hq => ⟨τ q, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              rw [hτ_lt]; exact hq, by simp⟩)
            (fun q _ => rfl)
        · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]
      conv_rhs => rw [← Equiv.sum_comp permX]
      have hrhs_perm :
          (∑ x : Fin k × Fin n → A,
            (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => permX x (q, l)) = u q hq then
              ∏ q : Fin k with ¬ q.1 < r, (d (fun l => permX x (q, l))).toReal else 0) *
            (if ((AlphabetDecisionTree.node (j, i) children).mapQueries
                fun q => (σ q.1, q.2)).eval (permX x) = true then 1 else 0)) =
          ∑ x : Fin k × Fin n → A,
            (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq then
              ∏ q : Fin k with ¬ q.1 < r, (d (fun l => x (q, l))).toReal else 0) *
            (if ((AlphabetDecisionTree.node (j, i) children).mapQueries
                fun q => ((τ * σ) q.1, q.2)).eval x = true then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => by rw [hperm_weight x, hperm_eval x]
      rw [hrhs_perm]
      have hct : compressTree r σ (AlphabetDecisionTree.node (j, i) children) =
          AlphabetDecisionTree.node (rFin, i)
            (fun s => compressTree (r + 1) (τ * σ) (children s)) := by
        simp [compressTree, j', hlt, hr, rFin, τ]
      have hτj : (τ * σ) j = rFin := by simp [τ, j']
      have hlhs_step :
          (∑ x : Fin k × Fin n → A,
            (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq then
              ∏ q : Fin k with ¬ q.1 < r, (d (fun l => x (q, l))).toReal else 0) *
            (if (compressTree r σ (AlphabetDecisionTree.node (j, i) children)).eval x = true
              then 1 else 0)) =
          ∑ x : Fin k × Fin n → A,
            (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq then
              ∏ q : Fin k with ¬ q.1 < r, (d (fun l => x (q, l))).toReal else 0) *
            (if (compressTree (r + 1) (τ * σ) (children (x (rFin, i)))).eval x = true
              then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => by rw [hct]; rfl
      have hrhs_step :
          (∑ x : Fin k × Fin n → A,
            (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq then
              ∏ q : Fin k with ¬ q.1 < r, (d (fun l => x (q, l))).toReal else 0) *
            (if ((AlphabetDecisionTree.node (j, i) children).mapQueries
                fun q => ((τ * σ) q.1, q.2)).eval x = true then 1 else 0)) =
          ∑ x : Fin k × Fin n → A,
            (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq then
              ∏ q : Fin k with ¬ q.1 < r, (d (fun l => x (q, l))).toReal else 0) *
            (if ((children (x (rFin, i))).mapQueries
                fun q => ((τ * σ) q.1, q.2)).eval x = true then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => by
          have hev : ((AlphabetDecisionTree.node (j, i) children).mapQueries
              fun q => ((τ * σ) q.1, q.2)).eval x =
              ((children (x (rFin, i))).mapQueries fun q => ((τ * σ) q.1, q.2)).eval x := by
            simp only [AlphabetDecisionTree.mapQueries_node, AlphabetDecisionTree.eval_node, hτj]
          rw [hev]
      rw [hlhs_step, hrhs_step]
      -- Split the sum by the value `w : Fin n → A` of sample `rFin`.
      have hsplit (F : (Fin k × Fin n → A) → ℝ) :
          (∑ x : Fin k × Fin n → A,
              (if ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq then
                ∏ q : Fin k with ¬ q.1 < r, (d (fun l => x (q, l))).toReal else 0) * F x) =
          ∑ w : Fin n → A, (d w).toReal *
            ∑ x : Fin k × Fin n → A,
              (if ∀ (q : Fin k) (hq : q.1 < r + 1),
                  (fun l => x (q, l)) = (if h : q.1 < r then u q h else w) then
                ∏ q : Fin k with ¬ q.1 < r + 1, (d (fun l => x (q, l))).toReal else 0) *
              F x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (fun l => x (rFin, l))]
        · by_cases hc : ∀ (q : Fin k) (hq : q.1 < r), (fun l => x (q, l)) = u q hq
          · have hc' : ∀ (q : Fin k) (hq : q.1 < r + 1),
                (fun l => x (q, l)) = (if h : q.1 < r then u q h else fun l => x (rFin, l)) := by
              intro q hq
              by_cases hqr : q.1 < r
              · simp [hqr, hc q hqr]
              · have hqe : q = rFin := Fin.ext (by dsimp [rFin]; omega)
                rw [dite_eq_right hqr, hqe]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
              ite_eq_left_of_eq_true _ _ (eq_true hc'), ← mul_assoc]
            congr 1
            have hmem : rFin ∈ Finset.univ.filter (fun q : Fin k => ¬ q.1 < r) := by
              simp [rFin]
            rw [← Finset.mul_prod_erase _ _ hmem]
            congr 1
            refine Finset.prod_congr ?_ fun _ _ => rfl
            ext q
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
              Fin.ext_iff, rFin]
            omega
          · have hc' : ¬ ∀ (q : Fin k) (hq : q.1 < r + 1),
                (fun l => x (q, l)) = (if h : q.1 < r then u q h else fun l => x (rFin, l)) := by
              intro h
              exact hc fun q hq => by simpa [hq] using h q (Nat.lt_succ_of_lt hq)
            rw [ite_eq_right hc, ite_eq_right hc', zero_mul, mul_zero]
        · intro w _ hne
          have hc' : ¬ ∀ (q : Fin k) (hq : q.1 < r + 1),
              (fun l => x (q, l)) = (if h : q.1 < r then u q h else w) := by
            intro h
            have h1 := h rFin (Nat.lt_succ_self r)
            have hnr : ¬ rFin.1 < r := by simp [rFin]
            simp only [hnr, ↓reduceDIte] at h1
            exact hne h1.symm
          rw [ite_eq_right hc', zero_mul, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsplit, hsplit]
      refine Finset.sum_congr rfl fun w _ => congrArg ((d w).toReal * ·) ?_
      let u' : (q : Fin k) → q.1 < r + 1 → Fin n → A := fun q _ =>
        if h : q.1 < r then u q h else w
      have hfixL (x : Fin k × Fin n → A) :
          (if ∀ (q : Fin k) (hq : q.1 < r + 1), (fun l => x (q, l)) = u' q hq then
            ∏ q : Fin k with ¬ q.1 < r + 1, (d (fun l => x (q, l))).toReal else 0) *
          (if (compressTree (r + 1) (τ * σ) (children (x (rFin, i)))).eval x = true
            then 1 else 0) =
          (if ∀ (q : Fin k) (hq : q.1 < r + 1), (fun l => x (q, l)) = u' q hq then
            ∏ q : Fin k with ¬ q.1 < r + 1, (d (fun l => x (q, l))).toReal else 0) *
          (if (compressTree (r + 1) (τ * σ) (children (w i))).eval x = true
            then 1 else 0) := by
        by_cases hc : ∀ (q : Fin k) (hq : q.1 < r + 1), (fun l => x (q, l)) = u' q hq
        · have hx := congrFun (hc rFin (Nat.lt_succ_self r)) i
          have hnr : ¬ rFin.1 < r := by simp [rFin]
          simp only [u', hnr, ↓reduceDIte] at hx
          rw [hx]
        · rw [ite_eq_right hc, zero_mul, zero_mul]
      have hfixR (x : Fin k × Fin n → A) :
          (if ∀ (q : Fin k) (hq : q.1 < r + 1), (fun l => x (q, l)) = u' q hq then
            ∏ q : Fin k with ¬ q.1 < r + 1, (d (fun l => x (q, l))).toReal else 0) *
          (if ((children (x (rFin, i))).mapQueries fun q => ((τ * σ) q.1, q.2)).eval x = true
            then 1 else 0) =
          (if ∀ (q : Fin k) (hq : q.1 < r + 1), (fun l => x (q, l)) = u' q hq then
            ∏ q : Fin k with ¬ q.1 < r + 1, (d (fun l => x (q, l))).toReal else 0) *
          (if ((children (w i)).mapQueries fun q => ((τ * σ) q.1, q.2)).eval x = true
            then 1 else 0) := by
        by_cases hc : ∀ (q : Fin k) (hq : q.1 < r + 1), (fun l => x (q, l)) = u' q hq
        · have hx := congrFun (hc rFin (Nat.lt_succ_self r)) i
          have hnr : ¬ rFin.1 < r := by simp [rFin]
          simp only [u', hnr, ↓reduceDIte] at hx
          rw [hx]
        · rw [ite_eq_right hc, zero_mul, zero_mul]
      exact (Finset.sum_congr rfl fun x _ => hfixL x).trans
        ((ih (w i) (r + 1) (τ * σ) hr u').trans (Finset.sum_congr rfl fun x _ => (hfixR x).symm))

/-- **Sample-count compression lemma**: any depth-`≤ L` decision tree on `k` samples can be
compressed to a depth-`≤ L` decision tree on `k' = max 1 L` samples (whenever `k' ≤ k`) with the
exact same acceptance probability under EVERY product distribution `d^k` simultaneously. -/
theorem exists_compressed_tree {n k L : ℕ} {A : Type*} [Fintype A]
    (t : AlphabetDecisionTree (Fin k × Fin n) A Bool) (ht : t.depth ≤ L) (hk : max 1 L ≤ k) :
    ∃ t' : AlphabetDecisionTree (Fin (max 1 L) × Fin n) A Bool,
      t'.depth ≤ L ∧ ∀ d : PMF (Fin n → A),
        acceptProb t' (sampleProd d (max 1 L)) = acceptProb t (sampleProd d k) := by
  classical
  let k' := max 1 L
  have hlt : QueriesSamplesLt k' (compressTree 0 1 t) := by
    have h1 := queriesSamplesLt_compressTree 0 1 t (by omega)
    exact queriesSamplesLt_mono (by omega) h1
  let t' := shrinkTree (compressTree 0 1 t) hlt
  refine ⟨t', by rw [depth_shrinkTree, depth_compressTree]; exact ht, fun d => ?_⟩
  rw [← acceptProb_embed_samples hk t' d, mapQueries_shrinkTree hk]
  have hsum := sum_compressTree_eq d 0 1 t (Nat.zero_le k) (fun _ h => absurd h (Nat.not_lt_zero _))
  have h1 : ∀ s : AlphabetDecisionTree (Fin k × Fin n) A Bool,
      s.mapQueries (fun p => ((1 : Equiv.Perm (Fin k)) p.1, p.2)) = s := by
    intro s
    induction s with
    | leaf _ => rfl
    | node p children ih =>
      simp only [AlphabetDecisionTree.mapQueries_node, Equiv.Perm.one_apply, Prod.mk.eta]
      congr 1; funext a; exact ih a
  rw [h1 t] at hsum
  simp only [acceptProb_eq_sum, sampleProd_apply_toReal, Nat.not_lt_zero, not_false_eq_true,
    Finset.filter_true, IsEmpty.forall_iff, implies_true, ↓reduceIte] at hsum ⊢
  exact hsum

/-- Uniform sample-count upper bound: for any `P : DistPair f` and `ε ≥ 0`, if
`corrComplexityAt ε P ≤ L`, then `kCorrComplexity ε P (max 1 L) ≤ L`. -/
theorem kCorrComplexity_max_one_le {n L : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f)
    (hcorr : corrComplexityAt ε P ≤ L) :
    kCorrComplexity ε P (max 1 L) ≤ L := by
  obtain ⟨k, hk, t, ht, herr⟩ := (corrComplexityAt_le_iff hε P L).mp hcorr
  by_cases hkk : max 1 L ≤ k
  · obtain ⟨t', ht', hacc⟩ := exists_compressed_tree t ht hkk
    refine (kCorrComplexity_le_iff hε P (le_max_left 1 L) L).mpr ⟨t', ht', ?_⟩
    simpa [distinguishError_eq, hacc P.d0, hacc P.d1] using herr
  · have hle : k ≤ max 1 L := le_of_not_ge hkk
    exact (kCorrComplexity_anti hε P hk hle).trans
      ((kCorrComplexity_le_iff hε P hk L).mpr ⟨t, ht, herr⟩)

/-! ## Error Reduction for Correlated Samples (Fact 1.1) -/

/-- Quantitative error reduction by majority voting over `m` fresh blocks of `k` samples:
a depth-`d` tree with distinguishing error `≤ 1/2 - δ` yields a depth-`≤ m * d` tree on `m * k`
samples with distinguishing error `≤ exp (-2 * m * δ^2)`. -/
theorem exists_amplified_kCorr {n k m : ℕ} {A : Type*} [Fintype A]
    {d0 d1 : PMF (Fin n → A)} (t : AlphabetDecisionTree (Fin k × Fin n) A Bool)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (herr : distinguishError t (sampleProd d0 k) (sampleProd d1 k) ≤ 1 / 2 - δ) :
    ∃ T : AlphabetDecisionTree (Fin (m * k) × Fin n) A Bool,
      T.depth ≤ m * t.depth ∧
        distinguishError T (sampleProd d0 (m * k)) (sampleProd d1 (m * k)) ≤
          Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
  classical
  let p0 := acceptProb t (sampleProd d0 k)
  let p1 := acceptProb t (sampleProd d1 k)
  let θ := (p0 + p1) / 2
  have hgap : 2 * δ ≤ p1 - p0 := by
    rw [distinguishError_eq] at herr
    linarith
  have hθ0 : p0 + δ ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ p1 - δ := by dsimp [θ]; linarith
  let blockIdx (r : Fin m) (j : Fin k) : Fin (m * k) :=
    ⟨r.1 * k + j.1, by
      have hr : r.1 + 1 ≤ m := r.isLt
      have h1 : r.1 * k + k ≤ m * k := by
        calc r.1 * k + k = (r.1 + 1) * k := by ring
          _ ≤ m * k := Nat.mul_le_mul_right k hr
      omega⟩
  let blockTree (r : Fin m) : AlphabetDecisionTree (Fin (m * k) × Fin n) A Bool :=
    t.mapQueries fun p : Fin k × Fin n => (blockIdx r p.1, p.2)
  let T : AlphabetDecisionTree (Fin (m * k) × Fin n) A Bool :=
    (AlphabetDecisionTree.seqFin blockTree).map fun bs =>
      decide ((m : ℝ) * θ ≤ ∑ r : Fin m, if bs r = true then (1 : ℝ) else 0)
  have hdepth : T.depth ≤ m * t.depth := by
    rw [AlphabetDecisionTree.depth_map]
    exact AlphabetDecisionTree.depth_seqFin_le blockTree fun r => by simp [blockTree]
  -- Equivalence splitting `Fin (m * k) × Fin n → A` into `m` independent blocks.
  let splitEquiv : (Fin (m * k) × Fin n → A) ≃ (Fin m → Fin k × Fin n → A) :=
    { toFun := fun x r p => x (blockIdx r p.1, p.2)
      invFun := fun y p =>
        let r : Fin m :=
          ⟨p.1.1 / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq p.1.isLt (Nat.mul_comm m k))⟩
        let j : Fin k := ⟨p.1.1 % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk0 => by
          subst hk0; exact Fin.elim0 (p.1.cast (Nat.mul_zero m)))⟩
        y r (j, p.2)
      left_inv := fun x => by
        funext ⟨idx, i⟩
        have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by
          subst hk0; exact Fin.elim0 (idx.cast (Nat.mul_zero m))
        dsimp only
        congr 1
        refine Prod.ext (Fin.ext ?_) rfl
        simp only [blockIdx]
        rw [mul_comm, Nat.div_add_mod]
      right_inv := fun y => by
        funext r ⟨j, i⟩
        have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by subst hk0; exact Fin.elim0 j
        have hdiv : (r.1 * k + j.1) / k = r.1 := by
          rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt j.isLt, add_zero]
        have hmod : (r.1 * k + j.1) % k = j.1 := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hr_eq : (⟨(r.1 * k + j.1) / k,
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (blockIdx r j).isLt (Nat.mul_comm m k))⟩ :
              Fin m) = r :=
          Fin.ext hdiv
        have hj_eq : (⟨(r.1 * k + j.1) % k, Nat.mod_lt _ hkpos⟩ : Fin k) = j :=
          Fin.ext hmod
        dsimp only
        rw [hr_eq, hj_eq] }
  have hpi (d : PMF (Fin n → A)) :
      (sampleProd d (m * k)).map splitEquiv =
        Cslib.Probability.PMF.pi (fun _ : Fin m => sampleProd d k) := by
    ext y
    rw [PMF.map_apply, tsum_eq_single (splitEquiv.symm y)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, sampleProd_apply,
        Cslib.Probability.PMF.pi_apply]
      let eFin : Fin m × Fin k ≃ Fin (m * k) :=
        { toFun := fun p => blockIdx p.1 p.2
          invFun := fun idx =>
            (⟨idx.1 / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm m k))⟩,
             ⟨idx.1 % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk0 => by
               subst hk0; exact Fin.elim0 (idx.cast (Nat.mul_zero m)))⟩)
          left_inv := fun ⟨r, j⟩ => by
            have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 => by subst hk0; exact Fin.elim0 j
            refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
            · simp only [blockIdx]; rw [mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt j.isLt,
                add_zero]
            · simp only [blockIdx]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          right_inv := fun idx => by
            refine Fin.ext ?_
            simp only [blockIdx]; rw [mul_comm, Nat.div_add_mod] }
      rw [← Equiv.prod_comp eFin, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun j _ => ?_
      congr 1; funext i
      exact congrFun (congrFun (splitEquiv.apply_symm_apply y) r) (j, i)
    · intro x hx
      exact ite_eq_right fun h => hx (by rw [h]; simp)
  let score : Fin m → (Fin k × Fin n → A) → ℝ :=
    fun _ z => if t.eval z = true then 1 else 0
  have hscore : ∀ (r : Fin m) (z : Fin k × Fin n → A),
      z ∈ (sampleProd d0 k).support → score r z ∈ Set.Icc 0 1 := fun _ z _ => by
    dsimp [score]; split_ifs <;> norm_num
  have hscore1 : ∀ (r : Fin m) (z : Fin k × Fin n → A),
      z ∈ (sampleProd d1 k).support → score r z ∈ Set.Icc 0 1 := fun _ z _ => by
    dsimp [score]; split_ifs <;> norm_num
  have hacc0 : acceptProb T (sampleProd d0 (m * k)) ≤ Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
    rw [acceptProb_eq_toOuterMeasure]
    have hev : {x : Fin (m * k) × Fin n → A | T.eval x = true} =
        splitEquiv ⁻¹' {y | (m : ℝ) * θ ≤ ∑ r : Fin m, score r (y r)} := by
      ext x
      simp [T, blockTree, score, splitEquiv]
      rfl
    rw [hev, ← PMF.toOuterMeasure_map_apply, hpi d0]
    have hmean : ∑ r : Fin m, ∑ z, (sampleProd d0 k z).toReal * score r z = (m : ℝ) * p0 := by
      simp [score, p0, acceptProb_eq_sum]
    have hsub : {y : Fin m → Fin k × Fin n → A | (m : ℝ) * θ ≤ ∑ r : Fin m, score r (y r)} ⊆
        {y | (∑ r : Fin m, ∑ z, (sampleProd d0 k z).toReal * score r z) +
          (Fintype.card (Fin m) : ℝ) * δ ≤ ∑ r : Fin m, score r (y r)} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, hmean, Fintype.card_fin] at hy ⊢
      nlinarith
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
    simpa [Fintype.card_fin] using
      Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin m => sampleProd d0 k)
        score hscore hδ
  have hrej1 : 1 - acceptProb T (sampleProd d1 (m * k)) ≤ Real.exp (-2 * (m : ℝ) * δ ^ 2) := by
    rw [← rejectProb_eq_one_sub]
    have heq : (∑ x : Fin (m * k) × Fin n → A,
          (sampleProd d1 (m * k) x).toReal * if T.eval x = false then 1 else 0) =
        ((sampleProd d1 (m * k)).toOuterMeasure {x | T.eval x = false}).toReal := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ => by
          by_cases hx : T.eval x = false <;> simp [Set.indicator, hx, PMF.apply_ne_top]]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : T.eval x = false <;> simp [Set.indicator, hx]
    rw [heq]
    have hev : {x : Fin (m * k) × Fin n → A | T.eval x = false} =
        splitEquiv ⁻¹' {y | ∑ r : Fin m, score r (y r) < (m : ℝ) * θ} := by
      ext x
      simp [T, blockTree, score, splitEquiv]
      rfl
    rw [hev, ← PMF.toOuterMeasure_map_apply, hpi d1]
    have hmean : ∑ r : Fin m, ∑ z, (sampleProd d1 k z).toReal * score r z = (m : ℝ) * p1 := by
      simp [score, p1, acceptProb_eq_sum]
    have hsub : {y : Fin m → Fin k × Fin n → A | ∑ r : Fin m, score r (y r) < (m : ℝ) * θ} ⊆
        {y | ∑ r : Fin m, score r (y r) ≤
          (∑ r : Fin m, ∑ z, (sampleProd d1 k z).toReal * score r z) -
          (Fintype.card (Fin m) : ℝ) * δ} := by
      intro y hy
      simp only [Set.mem_ofPred_eq, hmean, Fintype.card_fin] at hy ⊢
      nlinarith
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
    simpa [Fintype.card_fin] using
      Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin m => sampleProd d1 k)
        score hscore1 hδ
  refine ⟨T, hdepth, ?_⟩
  rw [distinguishError_eq]
  linarith

/-- **Fact 1.1 (Error reduction for correlated samples)**: for every `P : DistPair f`,
`0 < ε ≤ 1 / 2`, and `0 < δ ≤ 1 / 2`,
`Corr_ε(f, P) ≤ (log (1 / ε) / δ^2) * Corr_{1/2 - δ}(f, P)`. -/
theorem fact_1_1_corr_error_reduction {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} (P : DistPair f) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (corrComplexityAt ε P : ℝ) ≤
      (Real.log (1 / ε) / δ ^ 2) * (corrComplexityAt (1 / 2 - δ) P : ℝ) := by
  have h12δ : 0 ≤ 1 / 2 - δ := by linarith
  obtain ⟨k, hk, t, ht, herr⟩ :=
    (corrComplexityAt_le_iff h12δ P (corrComplexityAt (1 / 2 - δ) P)).mp le_rfl
  let m : ℕ := Nat.ceil (Real.log (1 / ε) / (2 * δ ^ 2))
  have hlog2 : (1 / 2 : ℝ) < Real.log (1 / ε) := by
    have h2le : (2 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]; linarith
    have hlog_half : Real.log (1 / 2 : ℝ) < -1 / 2 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      linarith
    have hlog_two : (1 / 2 : ℝ) < Real.log 2 := by
      have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
      linarith
    have := Real.log_le_log (by norm_num) h2le
    linarith
  have h2δ2 : 2 * δ ^ 2 ≤ 1 / 2 := by nlinarith
  have hratio_gt1 : 1 < Real.log (1 / ε) / (2 * δ ^ 2) := by
    rw [one_lt_div (by positivity)]
    linarith
  have hm_ge : Real.log (1 / ε) / (2 * δ ^ 2) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_lt_of_le hratio_gt1 hm_ge
    exact_mod_cast this.le
  have hm_le : (m : ℝ) ≤ Real.log (1 / ε) / δ ^ 2 := by
    have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (1 / ε) / (2 * δ ^ 2))
    have hmul : 2 * (Real.log (1 / ε) / (2 * δ ^ 2)) = Real.log (1 / ε) / δ ^ 2 := by
      field_simp
    linarith
  obtain ⟨T, hTd, hTerr⟩ := exists_amplified_kCorr (m := m) t hδ0.le herr
  have hexp_le : Real.exp (-2 * (m : ℝ) * δ ^ 2) ≤ ε := by
    have h1 : -2 * (m : ℝ) * δ ^ 2 ≤ Real.log ε := by
      have h2 : Real.log (1 / ε) ≤ 2 * (m : ℝ) * δ ^ 2 := by
        have := (div_le_iff₀ (show (0 : ℝ) < 2 * δ ^ 2 by positivity)).mp hm_ge
        linarith
      rw [one_div, Real.log_inv] at h2
      linarith
    calc Real.exp (-2 * (m : ℝ) * δ ^ 2) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr h1
      _ = ε := Real.exp_log hε0
  have hcorr_le : corrComplexityAt ε P ≤ m * corrComplexityAt (1 / 2 - δ) P :=
    (corrComplexityAt_le_iff hε0.le P _).mpr
      ⟨m * k, Nat.mul_pos hm_pos hk, T, hTd.trans (Nat.mul_le_mul_left m ht),
        hTerr.trans hexp_le⟩
  calc (corrComplexityAt ε P : ℝ)
      ≤ ((m * corrComplexityAt (1 / 2 - δ) P : ℕ) : ℝ) := by exact_mod_cast hcorr_le
    _ = (m : ℝ) * (corrComplexityAt (1 / 2 - δ) P : ℝ) := by push_cast; rfl
    _ ≤ (Real.log (1 / ε) / δ ^ 2) * (corrComplexityAt (1 / 2 - δ) P : ℝ) :=
        mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg _)

/-- Concrete amplification helper: amplifying `Corr_{1/2 - δ}(f, P)` using `m` repetitions reduces
the error to `exp (-2 * m * δ^2)` at `m` times the query cost. -/
theorem corrComplexityAt_exp_le {n m : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} (P : DistPair f) (hm : 1 ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    corrComplexityAt (Real.exp (-2 * (m : ℝ) * δ ^ 2)) P ≤
      m * corrComplexityAt (1 / 2 - δ) P := by
  obtain ⟨k, hk, t, ht, herr⟩ :=
    (corrComplexityAt_le_iff (by linarith) P (corrComplexityAt (1 / 2 - δ) P)).mp le_rfl
  obtain ⟨T, hTd, hTerr⟩ := exists_amplified_kCorr (m := m) t hδ0 herr
  exact (corrComplexityAt_le_iff (Real.exp_pos _).le P _).mpr
    ⟨m * k, Nat.mul_pos hm hk, T, hTd.trans (Nat.mul_le_mul_left m ht), hTerr⟩

/-- `Corr_ε(f, P)` is antitone in `ε`. -/
theorem corrComplexityAt_anti {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} (P : DistPair f) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h : ε₁ ≤ ε₂) :
    corrComplexityAt ε₂ P ≤ corrComplexityAt ε₁ P := by
  obtain ⟨k, hk, t, ht, herr⟩ :=
    (corrComplexityAt_le_iff hε₁ P (corrComplexityAt ε₁ P)).mp le_rfl
  exact (corrComplexityAt_le_iff (hε₁.trans h) P _).mpr ⟨k, hk, t, ht, herr.trans h⟩

end Papers.lipics_icalp_2020_9

