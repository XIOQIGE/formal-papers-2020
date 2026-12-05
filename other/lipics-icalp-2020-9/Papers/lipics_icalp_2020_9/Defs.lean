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

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Computability.QueryComplexity.Yao
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Cslib.Probability.PMF
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Sample Compression, and Correlated-Sample Error Reduction

This module introduces the query complexity definitions used throughout the formalization of
"The Power of Many Samples in Query Complexity" (ICALP 2020):

- General-alphabet deterministic decision trees (`AlphabetDecisionTree`) and their exact
  isomorphism with `Cslib.DecisionTree` over `Bool`.
- Partial functions `PartialFun n Σ` and partial Boolean functions `PartialBoolFun n`, together
  with balanced input distribution pairs `DistPair f`, product sample distributions `sampleProd`,
  bi-correlated pair distributions `pairProd`, and balanced mixtures `mix`.
- Partial randomized query complexity `partialRandomizedComplexity` (bridged to
  `Cslib.QueryComplexity.randomizedComplexity` on total Boolean functions), distributional
  complexity `distComplexity`, correlated-samples complexity `corrComplexityAt` / `corrComplexity`,
  bi-correlated samples complexity `biCorrComplexityAt` / `biCorrComplexity`, and selection
  complexity `kSelComplexity` / `selComplexityAt` / `selComplexity`.
- An on-the-fly sample-index compression lemma showing that any depth-`d` tree on `k` i.i.d.
  samples can be transformed into a depth-`d` tree querying only the first `min k (max 1 d)`
  samples with the exact same output law under every product distribution.
- Error reduction for correlated samples (**Fact 1.1**).
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_9

/-! ## General-Alphabet Decision Trees -/

/-- A deterministic decision tree over variables indexed by `ι` with finite alphabet `Σ` and
outputs in `β`. -/
inductive AlphabetDecisionTree (ι : Type*) (A : Type*) (β : Type*) where
  /-- Output `b` without making further queries. -/
  | leaf (b : β)
  /-- Query variable `i` and continue with `children (x i)`. -/
  | node (i : ι) (children : A → AlphabetDecisionTree ι A β)

namespace AlphabetDecisionTree

variable {ι κ A β γ : Type*}

/-- Evaluate an alphabet decision tree on an input assignment `x : ι → Σ`. -/
@[expose] def eval : AlphabetDecisionTree ι A β → (ι → A) → β
  | leaf b, _ => b
  | node i children, x => (children (x i)).eval x

@[simp] theorem eval_leaf (b : β) (x : ι → A) : (leaf b : AlphabetDecisionTree ι A β).eval x = b :=
  rfl

@[simp] theorem eval_node (i : ι) (children : A → AlphabetDecisionTree ι A β) (x : ι → A) :
    (node i children).eval x = (children (x i)).eval x :=
  rfl

/-- Structural depth (worst-case number of queries) of an alphabet decision tree. -/
@[expose] def depth [Fintype A] : AlphabetDecisionTree ι A β → ℕ
  | leaf _ => 0
  | node _ children => Finset.univ.sup (fun a => (children a).depth) + 1

@[simp] theorem depth_leaf [Fintype A] (b : β) :
    (leaf b : AlphabetDecisionTree ι A β).depth = 0 :=
  rfl

@[simp] theorem depth_node [Fintype A] (i : ι) (children : A → AlphabetDecisionTree ι A β) :
    (node i children).depth = Finset.univ.sup (fun a => (children a).depth) + 1 :=
  rfl

/-- Every child of a node has depth strictly less than the node. -/
theorem depth_child_add_one_le [Fintype A] (i : ι) (children : A → AlphabetDecisionTree ι A β)
    (a : A) : (children a).depth + 1 ≤ (node i children).depth :=
  Nat.add_le_add_right (Finset.le_sup (f := fun s => (children s).depth) (Finset.mem_univ a)) 1

/-- Relabel queried coordinates along `f : ι → κ`. -/
@[expose] def mapQueries (f : ι → κ) :
    AlphabetDecisionTree ι A β → AlphabetDecisionTree κ A β
  | leaf b => leaf b
  | node i children => node (f i) fun a => (children a).mapQueries f

@[simp] theorem eval_mapQueries (f : ι → κ) (t : AlphabetDecisionTree ι A β) (x : κ → A) :
    (t.mapQueries f).eval x = t.eval (x ∘ f) := by
  induction t with
  | leaf b => rfl
  | node i children ih => exact ih (x (f i))

@[simp] theorem depth_mapQueries [Fintype A] (f : ι → κ) (t : AlphabetDecisionTree ι A β) :
    (t.mapQueries f).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i children ih =>
    simp only [mapQueries, depth_node]
    congr 1
    exact Finset.sup_congr rfl fun a _ => ih a

/-- Relabel leaf outputs along `f : β → γ`. -/
@[expose] def map (f : β → γ) : AlphabetDecisionTree ι A β → AlphabetDecisionTree ι A γ
  | leaf b => leaf (f b)
  | node i children => node i fun a => (children a).map f

@[simp] theorem eval_map (f : β → γ) (t : AlphabetDecisionTree ι A β) (x : ι → A) :
    (t.map f).eval x = f (t.eval x) := by
  induction t with
  | leaf b => rfl
  | node i children ih => exact ih (x i)

@[simp] theorem depth_map [Fintype A] (f : β → γ) (t : AlphabetDecisionTree ι A β) :
    (t.map f).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i children ih =>
    simp only [map, depth_node]
    congr 1
    exact Finset.sup_congr rfl fun a _ => ih a

/-- Sequence a tree with a leaf-dependent continuation. -/
@[expose] def bind :
    AlphabetDecisionTree ι A β → (β → AlphabetDecisionTree ι A γ) →
      AlphabetDecisionTree ι A γ
  | leaf b, k => k b
  | node i children, k => node i fun a => (children a).bind k

@[simp] theorem eval_bind (t : AlphabetDecisionTree ι A β)
    (k : β → AlphabetDecisionTree ι A γ) (x : ι → A) :
    (t.bind k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf b => rfl
  | node i children ih => exact ih (x i)

/-- Uniform continuation depth bound adds to the first tree's depth. -/
theorem depth_bind_le [Fintype A] (t : AlphabetDecisionTree ι A β)
    (k : β → AlphabetDecisionTree ι A γ) {d : ℕ} (hk : ∀ b, (k b).depth ≤ d) :
    (t.bind k).depth ≤ t.depth + d := by
  induction t with
  | leaf b => simpa [bind] using hk b
  | node i children ih =>
    simp only [bind, depth_node]
    have hsup : Finset.univ.sup (fun a => ((children a).bind k).depth) ≤
        Finset.univ.sup (fun a => (children a).depth) + d :=
      Finset.sup_le fun a _ => (ih a).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun s => (children s).depth) (Finset.mem_univ a)) d)
    omega

/-- Run `m` trees sequentially and collect all outputs. -/
@[expose] def seqFin :
    {m : ℕ} → (Fin m → AlphabetDecisionTree ι A β) → AlphabetDecisionTree ι A (Fin m → β)
  | 0, _ => leaf Fin.elim0
  | _ + 1, ts => (ts 0).bind fun b =>
      (seqFin fun j => ts j.succ).bind fun bs => leaf (Fin.cons b bs)

@[simp] theorem eval_seqFin {m : ℕ} (ts : Fin m → AlphabetDecisionTree ι A β) (x : ι → A) :
    (seqFin ts).eval x = fun j => (ts j).eval x := by
  induction m with
  | zero => exact funext fun j => j.elim0
  | succ m ih =>
    simp only [seqFin, eval_bind, ih, eval_leaf]
    exact funext (Fin.cases rfl fun _ => rfl)

/-- Running `m` trees of depth at most `d` sequentially has depth at most `m * d`. -/
theorem depth_seqFin_le [Fintype A] {m d : ℕ} (ts : Fin m → AlphabetDecisionTree ι A β)
    (hts : ∀ j, (ts j).depth ≤ d) : (seqFin ts).depth ≤ m * d := by
  induction m with
  | zero => simp [seqFin]
  | succ m ih =>
    refine (depth_bind_le _ _ fun b =>
      (depth_bind_le _ _ fun _ => (depth_leaf _).le).trans
        (ih _ fun j => hts j.succ)).trans ?_
    have h0 := hts 0
    rw [Nat.succ_mul]
    omega

/-- Convert a binary `Cslib.DecisionTree` to an `AlphabetDecisionTree` over `Bool`. -/
@[expose] def ofDecisionTree : Cslib.DecisionTree ι β → AlphabetDecisionTree ι Bool β
  | .leaf b => leaf b
  | .node i t0 t1 => node i fun b => cond b (ofDecisionTree t1) (ofDecisionTree t0)

/-- Convert an `AlphabetDecisionTree` over `Bool` back to a `Cslib.DecisionTree`. -/
@[expose] def toDecisionTree : AlphabetDecisionTree ι Bool β → Cslib.DecisionTree ι β
  | leaf b => .leaf b
  | node i children => .node i (toDecisionTree (children false)) (toDecisionTree (children true))

@[simp] theorem eval_ofDecisionTree (t : Cslib.DecisionTree ι β) (x : ι → Bool) :
    (ofDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf b => rfl
  | node i t0 t1 ih0 ih1 =>
    cases hx : x i <;> simp [ofDecisionTree, hx, ih0, ih1]

@[simp] theorem eval_toDecisionTree (t : AlphabetDecisionTree ι Bool β) (x : ι → Bool) :
    (toDecisionTree t).eval x = t.eval x := by
  induction t with
  | leaf b => rfl
  | node i children ih =>
    cases hx : x i <;> simp [toDecisionTree, hx, ih]

@[simp] theorem depth_ofDecisionTree (t : Cslib.DecisionTree ι β) :
    (ofDecisionTree t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i t0 t1 ih0 ih1 =>
    simp only [ofDecisionTree, depth_node, Cslib.DecisionTree.depth_node]
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
    have hsup : Finset.univ.sup (fun a : Bool =>
        (cond a (ofDecisionTree t1) (ofDecisionTree t0)).depth) = max t0.depth t1.depth := by
      rw [huniv, Finset.sup_insert, Finset.sup_singleton]
      simp [ih0, ih1]
    rw [hsup]

@[simp] theorem depth_toDecisionTree (t : AlphabetDecisionTree ι Bool β) :
    (toDecisionTree t).depth = t.depth := by
  induction t with
  | leaf b => rfl
  | node i children ih =>
    simp only [toDecisionTree, Cslib.DecisionTree.depth_node, depth_node]
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
    have hsup : Finset.univ.sup (fun a : Bool => (children a).depth) =
        max (children false).depth (children true).depth := by
      rw [huniv, Finset.sup_insert, Finset.sup_singleton]
    rw [hsup, ih false, ih true]

/-- Query every variable in a list `l` starting from a fallback assignment `a`, then output `g`
of the observed input. -/
@[expose] def queryList [DecidableEq ι] :
    List ι → ((ι → A) → β) → (ι → A) → AlphabetDecisionTree ι A β
  | [], g, a => leaf (g a)
  | i :: l, g, a => node i fun s => queryList l g (Function.update a i s)

/-- `queryList` agrees with `g` whenever `l` covers all coordinates. -/
theorem eval_queryList [DecidableEq ι] (l : List ι) (g : (ι → A) → β) (a x : ι → A) :
    (queryList l g a).eval x = g (fun j => if j ∈ l then x j else a j) := by
  induction l generalizing a with
  | nil => simp [queryList]
  | cons i l ih =>
    simp only [queryList, eval_node, ih]
    congr 1
    funext j
    by_cases hjl : j ∈ l
    · simp [hjl]
    · by_cases hji : j = i
      · subst hji; simp
      · simp [hjl, hji]

/-- `queryList` has depth at most the length of the list. -/
theorem depth_queryList_le [DecidableEq ι] [Fintype A] (l : List ι) (g : (ι → A) → β)
    (a : ι → A) : (queryList l g a).depth ≤ l.length := by
  induction l generalizing a with
  | nil => simp [queryList]
  | cons i l ih =>
    simp only [queryList, depth_node, List.length_cons]
    exact Nat.add_le_add_right (Finset.sup_le fun s _ => ih (Function.update a i s)) 1

/-- Every function on a finite coordinate set is computed exactly by a tree of depth at most
`Fintype.card ι`. -/
theorem exists_eval_eq_depth_le [Fintype ι] [Fintype A] [Nonempty A] (g : (ι → A) → β) :
    ∃ t : AlphabetDecisionTree ι A β, (∀ x, t.eval x = g x) ∧ t.depth ≤ Fintype.card ι := by
  classical
  let s₀ : A := Classical.arbitrary A
  refine ⟨queryList (Finset.univ : Finset ι).toList g (fun _ => s₀), fun x => ?_, ?_⟩
  · rw [eval_queryList]
    congr 1
    funext j
    simp
  · simpa [Finset.length_toList] using
      depth_queryList_le (Finset.univ : Finset ι).toList g (fun _ => s₀)

/-- Restrict a decision tree on `α ⊕ κ` by fixing all coordinates in `α` to a concrete assignment
`u : α → Σ`. -/
@[expose] def fixLeft {α : Type*} (u : α → A) :
    AlphabetDecisionTree (α ⊕ κ) A β → AlphabetDecisionTree κ A β
  | leaf b => leaf b
  | node (Sum.inl a) children => (children (u a)).fixLeft u
  | node (Sum.inr k) children => node k fun s => (children s).fixLeft u

@[simp] theorem eval_fixLeft {α : Type*} (u : α → A) (t : AlphabetDecisionTree (α ⊕ κ) A β)
    (y : κ → A) : (t.fixLeft u).eval y = t.eval (Sum.elim u y) := by
  induction t with
  | leaf b => rfl
  | node i children ih =>
    cases i with
    | inl a => simpa [fixLeft] using ih (u a)
    | inr k => simpa [fixLeft] using ih (y k)

/-- Fixing coordinates cannot increase depth. -/
theorem depth_fixLeft_le [Fintype A] {α : Type*} (u : α → A)
    (t : AlphabetDecisionTree (α ⊕ κ) A β) : (t.fixLeft u).depth ≤ t.depth := by
  induction t with
  | leaf b => simp [fixLeft]
  | node i children ih =>
    cases i with
    | inl a =>
      simp only [fixLeft]
      exact (ih (u a)).trans ((depth_child_add_one_le _ _ _).trans' (Nat.le_succ _))
    | inr k =>
      simp only [fixLeft, depth_node]
      exact Nat.add_le_add_right (Finset.sup_le fun s _ =>
        (ih s).trans (Finset.le_sup (f := fun a => (children a).depth) (Finset.mem_univ s))) 1

end AlphabetDecisionTree

/-! ## Partial Functions and Input Distribution Pairs -/

/-- A partial Boolean-valued function over `Σ^n` (`none` represents `*`). -/
abbrev PartialFun (n : ℕ) (A : Type*) : Type _ := (Fin n → A) → Option Bool

/-- A partial Boolean function over `{0, 1}^n`. -/
abbrev PartialBoolFun (n : ℕ) : Type := Cslib.BitString n → Option Bool

/-- Embed a total Boolean function as a partial Boolean function. -/
@[expose] def ofTotal {n : ℕ} (f : Cslib.BooleanFunction n) : PartialBoolFun n :=
  fun x => some (f x)

/-- Negate a partial function on its domain while keeping `none` unchanged. -/
@[expose] def negPartial {n : ℕ} {A : Type*} (f : PartialFun n A) : PartialFun n A :=
  fun x => (f x).map (!·)

/-- A balanced input distribution pair `(d0, d1)` supported on `f⁻¹(0)` and `f⁻¹(1)`. -/
@[ext] structure DistPair {n : ℕ} {A : Type*} (f : PartialFun n A) where
  /-- Input distribution supported on `0`-inputs of `f`. -/
  d0 : PMF (Fin n → A)
  /-- Input distribution supported on `1`-inputs of `f`. -/
  d1 : PMF (Fin n → A)
  /-- Every input in `d0`'s support has `f x = some false`. -/
  supp_d0 : ∀ x ∈ d0.support, f x = some false
  /-- Every input in `d1`'s support has `f x = some true`. -/
  supp_d1 : ∀ x ∈ d1.support, f x = some true

/-- Balanced mixture `(1 / 2) * d0 + (1 / 2) * d1` of two distributions. -/
@[expose] noncomputable def mix {α : Type*} (d0 d1 : PMF α) : PMF α :=
  (PMF.ofFintype (fun _ : Bool => (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)])).bind
      fun b => cond b d1 d0

/-- Probability mass of `mix d0 d1` at `x` in `ℝ`. -/
theorem mix_apply_toReal {α : Type*} (d0 d1 : PMF α) (x : α) :
    (mix d0 d1 x).toReal = ((d0 x).toReal + (d1 x).toReal) / 2 := by
  rw [mix, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp only [PMF.ofFintype_apply, Bool.cond_false, Bool.cond_true]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (d1.apply_ne_top x))
    (ENNReal.mul_ne_top (by simp) (d0.apply_ne_top x))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- Support of `mix d0 d1` is the union of the supports of `d0` and `d1`. -/
theorem mem_support_mix_iff {α : Type*} (d0 d1 : PMF α) (x : α) :
    x ∈ (mix d0 d1).support ↔ x ∈ d0.support ∨ x ∈ d1.support := by
  rw [mix, PMF.mem_support_bind_iff]
  have h2 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  simp only [PMF.mem_support_iff, PMF.ofFintype_apply, Bool.exists_bool, Bool.cond_false,
    Bool.cond_true, h2, true_and, ne_eq, not_false_eq_true]

/-- The `k`-fold independent product distribution on `Fin k × Fin n → A`. -/
@[expose] noncomputable def sampleProd {n : ℕ} {A : Type*} [Fintype A]
    (d : PMF (Fin n → A)) (k : ℕ) : PMF (Fin k × Fin n → A) :=
  (Cslib.Probability.PMF.pi fun _ : Fin k => d).map Function.uncurry

/-- Explicit product formula for `sampleProd d k` at `x`. -/
theorem sampleProd_apply {n : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A)) (k : ℕ)
    (x : Fin k × Fin n → A) :
    sampleProd d k x = ∏ j : Fin k, d (fun i => x (j, i)) := by
  rw [sampleProd, PMF.map_apply,
    tsum_eq_single (Function.curry x) fun y hy => by
      exact ite_eq_right fun h => absurd (by rw [h]; rfl) hy]
  simp only [Function.uncurry_curry, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
  rfl

/-- Real probability mass of `sampleProd d k` at `x`. -/
theorem sampleProd_apply_toReal {n : ℕ} {A : Type*} [Fintype A] (d : PMF (Fin n → A)) (k : ℕ)
    (x : Fin k × Fin n → A) :
    (sampleProd d k x).toReal = ∏ j : Fin k, (d (fun i => x (j, i))).toReal := by
  rw [sampleProd_apply, ENNReal.toReal_prod]

/-- The `k`-fold bi-correlated product distribution `(d0 × d1)^k` on
`Fin k × Bool × Fin n → A`, where slot `false` is drawn from `d0` and slot `true` from `d1`. -/
@[expose] noncomputable def pairProd {n : ℕ} {A : Type*} [Fintype A]
    (d0 d1 : PMF (Fin n → A)) (k : ℕ) : PMF (Fin k × Bool × Fin n → A) :=
  (Cslib.Probability.PMF.pi fun p : Fin k × Bool => cond p.2 d1 d0).map
    fun f (j, b, i) => f (j, b) i

/-- Explicit product formula for `pairProd d0 d1 k`. -/
theorem pairProd_apply {n : ℕ} {A : Type*} [Fintype A] (d0 d1 : PMF (Fin n → A)) (k : ℕ)
    (x : Fin k × Bool × Fin n → A) :
    pairProd d0 d1 k x = ∏ p : Fin k × Bool, cond p.2 d1 d0 (fun i => x (p.1, p.2, i)) := by
  let y₀ : Fin k × Bool → Fin n → A := fun p i => x (p.1, p.2, i)
  rw [pairProd, PMF.map_apply, tsum_eq_single y₀ fun y hy =>
    ite_eq_right fun h => hy (by funext ⟨j, b⟩ i; exact (congrFun h (j, b, i)).symm)]
  simp [y₀, Cslib.Probability.PMF.pi_apply]

/-- Real probability mass of `pairProd d0 d1 k`. -/
theorem pairProd_apply_toReal {n : ℕ} {A : Type*} [Fintype A] (d0 d1 : PMF (Fin n → A)) (k : ℕ)
    (x : Fin k × Bool × Fin n → A) :
    (pairProd d0 d1 k x).toReal =
      ∏ p : Fin k × Bool, (cond p.2 d1 d0 (fun i => x (p.1, p.2, i))).toReal := by
  rw [pairProd_apply, ENNReal.toReal_prod]

/-! ## Acceptance Probability, Distinguishing Error, and Complexity Measures -/

/-- Acceptance probability `Pr_{x ∼ μ}[t(x) = true]`. -/
@[expose] noncomputable def acceptProb {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (t : AlphabetDecisionTree ι A Bool) (μ : PMF (ι → A)) : ℝ :=
  ∑ x : ι → A, (μ x).toReal * if t.eval x = true then 1 else 0

theorem acceptProb_nonneg {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (t : AlphabetDecisionTree ι A Bool) (μ : PMF (ι → A)) : 0 ≤ acceptProb t μ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

theorem acceptProb_le_one {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (t : AlphabetDecisionTree ι A Bool) (μ : PMF (ι → A)) : acceptProb t μ ≤ 1 := by
  calc acceptProb t μ ≤ ∑ x : ι → A, (μ x).toReal :=
        Finset.sum_le_sum fun x _ => by
          split_ifs <;> nlinarith [ENNReal.toReal_nonneg (a := μ x)]
    _ = 1 := Cslib.Probability.PMF.sum_toReal μ

/-- `acceptProb` equals the real outer measure of `{x | t.eval x = true}`. -/
theorem acceptProb_eq_toOuterMeasure {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (t : AlphabetDecisionTree ι A Bool) (μ : PMF (ι → A)) :
    acceptProb t μ = (μ.toOuterMeasure {x | t.eval x = true}).toReal := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ => by
      by_cases hx : t.eval x = true <;> simp [Set.indicator, hx, μ.apply_ne_top]]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : t.eval x = true <;> simp [Set.indicator, hx]

/-- Probability of outputting `false` under `μ` equals `1 - acceptProb t μ`. -/
theorem rejectProb_eq_one_sub {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (t : AlphabetDecisionTree ι A Bool) (μ : PMF (ι → A)) :
    (∑ x : ι → A, (μ x).toReal * if t.eval x = false then 1 else 0) = 1 - acceptProb t μ := by
  rw [eq_sub_iff_add_eq, acceptProb, ← Finset.sum_add_distrib]
  calc ∑ x : ι → A, ((μ x).toReal * (if t.eval x = false then 1 else 0) +
          (μ x).toReal * (if t.eval x = true then 1 else 0))
      = ∑ x : ι → A, (μ x).toReal :=
        Finset.sum_congr rfl fun x _ => by cases t.eval x <;> simp
    _ = 1 := Cslib.Probability.PMF.sum_toReal μ

/-- Flipping the output of a Boolean tree replaces `acceptProb` by `1 - acceptProb`. -/
theorem acceptProb_map_not {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (t : AlphabetDecisionTree ι A Bool) (μ : PMF (ι → A)) :
    acceptProb (t.map (!·)) μ = 1 - acceptProb t μ := by
  rw [← rejectProb_eq_one_sub, acceptProb]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases h : t.eval x <;> simp [h]

/-- Balanced distinguishing error between `μ₀` (label `false`) and `μ₁` (label `true`). -/
@[expose] noncomputable def distinguishError {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (t : AlphabetDecisionTree ι A Bool) (μ₀ μ₁ : PMF (ι → A)) : ℝ :=
  (acceptProb t μ₀ + (1 - acceptProb t μ₁)) / 2

theorem distinguishError_nonneg {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (t : AlphabetDecisionTree ι A Bool) (μ₀ μ₁ : PMF (ι → A)) :
    0 ≤ distinguishError t μ₀ μ₁ := by
  unfold distinguishError
  linarith [acceptProb_nonneg t μ₀, acceptProb_le_one t μ₁]

/-- For a balanced pair `P : DistPair f`, `distinguishError` equals the distributional error
of `t` for computing `f` under `mix P.d0 P.d1`. -/
theorem distinguishError_eq_mix_error {n : ℕ} {A : Type*} [Fintype A] {f : PartialFun n A}
    (P : DistPair f) (t : AlphabetDecisionTree (Fin n) A Bool) :
    distinguishError t P.d0 P.d1 =
      ∑ x : Fin n → A, (mix P.d0 P.d1 x).toReal * if f x = some (t.eval x) then 0 else 1 := by
  have h0 : acceptProb t P.d0 =
      ∑ x, (P.d0 x).toReal * if f x = some (t.eval x) then 0 else 1 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ P.d0.support
    · rw [P.supp_d0 x hx]
      cases t.eval x <;> simp
    · simp [(P.d0.apply_eq_zero_iff x).mpr hx]
  have h1 : 1 - acceptProb t P.d1 =
      ∑ x, (P.d1 x).toReal * if f x = some (t.eval x) then 0 else 1 := by
    rw [← rejectProb_eq_one_sub]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ P.d1.support
    · rw [P.supp_d1 x hx]
      cases t.eval x <;> simp
    · simp [(P.d1.apply_eq_zero_iff x).mpr hx]
  simp only [distinguishError, h0, h1, mix_apply_toReal, add_div, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- Partial randomized query complexity `R_ε(f)` of a partial Boolean function `f`, defined via
`Cslib.RandomizedCost.ecomplexity` on `Cslib.DecisionTree.randomizedCost`. -/
@[expose] noncomputable def partialRandomizedComplexity
    {n : ℕ} (ε : ℝ≥0) (f : PartialBoolFun n) : ℕ :=
  ((Cslib.DecisionTree.randomizedCost (Fin n) Bool).ecomplexity (ε : ℝ)
    (fun x b => f x = some b) {x | (f x).isSome}).toNat

/-- Every partial Boolean function on `n` bits has a deterministic decision tree of depth `≤ n`
computing it on its domain. -/
theorem exists_det_tree_partial {n : ℕ} (f : PartialBoolFun n) :
    ∃ t : Cslib.DecisionTree (Fin n) Bool,
      (∀ x, (f x).isSome → f x = some (t.eval x)) ∧ t.depth ≤ n := by
  obtain ⟨t, ht, hd⟩ := AlphabetDecisionTree.exists_eval_eq_depth_le (ι := Fin n) (A := Bool)
    (fun x => (f x).getD false)
  refine ⟨t.toDecisionTree, fun x hx => ?_, ?_⟩
  · rw [AlphabetDecisionTree.eval_toDecisionTree, ht x]
    cases hfx : f x with
    | none => simp [hfx] at hx
    | some b => rfl
  · simpa [AlphabetDecisionTree.depth_toDecisionTree, Fintype.card_fin] using hd

/-- The `ℕ∞`-valued `ecomplexity` of any partial Boolean function on `n` bits is at most `n`. -/
theorem ecomplexity_partial_le_n {n : ℕ} (ε : ℝ≥0) (f : PartialBoolFun n) :
    (Cslib.DecisionTree.randomizedCost (Fin n) Bool).ecomplexity (ε : ℝ)
      (fun x b => f x = some b) {x | (f x).isSome} ≤ n := by
  obtain ⟨t, ht, hd⟩ := exists_det_tree_partial f
  refine (Cslib.RandomizedCost.ecomplexity_le_detComplexity (by exact_mod_cast ε.coe_nonneg)).trans
    ?_
  refine le_trans (iInf_le_of_le ⟨t, ht⟩ le_rfl) ?_
  exact Nat.cast_le.mpr hd

/-- Characterization of `partialRandomizedComplexity ε f ≤ d` in terms of `ecomplexity`. -/
theorem partialRandomizedComplexity_le_iff_ecomplexity_le {n : ℕ} (ε : ℝ≥0)
    (f : PartialBoolFun n) (d : ℕ) :
    partialRandomizedComplexity ε f ≤ d ↔
      (Cslib.DecisionTree.randomizedCost (Fin n) Bool).ecomplexity (ε : ℝ)
        (fun x b => f x = some b) {x | (f x).isSome} ≤ d := by
  have hne : (Cslib.DecisionTree.randomizedCost (Fin n) Bool).ecomplexity (ε : ℝ)
      (fun x b => f x = some b) {x | (f x).isSome} ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top n) (ecomplexity_partial_le_n ε f)
  unfold partialRandomizedComplexity
  constructor
  · intro h
    rw [← ENat.natCast_toNat hne]
    exact_mod_cast h
  · intro h
    exact ENat.toNat_le_of_le_natCast h

/-- `partialRandomizedComplexity ε f ≤ d` iff every input distribution supported on `f`'s domain
admits a deterministic tree of depth `≤ d` with distributional error `≤ ε`. -/
theorem partialRandomizedComplexity_le_iff_forall_dist {n : ℕ} (ε : ℝ≥0)
    (f : PartialBoolFun n) (d : ℕ) :
    partialRandomizedComplexity ε f ≤ d ↔
      ∀ ν : PMF (Cslib.BitString n), (∀ x ∈ ν.support, (f x).isSome) →
        ∃ t : Cslib.DecisionTree (Fin n) Bool, t.depth ≤ d ∧
          (Cslib.DecisionTree.randomizedCost (Fin n) Bool).distributionalError t ν
            (fun x b => f x = some b) ≤ ε := by
  rw [partialRandomizedComplexity_le_iff_ecomplexity_le,
    Cslib.RandomizedCost.ecomplexity_le_iff_forall_distributionalComplexity_le
      ⟨.leaf false, Nat.zero_le d⟩]
  refine forall₂_congr fun ν _ => ?_
  rw [Cslib.RandomizedCost.distributionalComplexity_le_iff]
  exact ⟨fun ⟨t, herr, hd⟩ => ⟨t, hd, herr⟩, fun ⟨t, hd, herr⟩ => ⟨t, herr, hd⟩⟩

/-- Distributional error in `RandomizedCost` equals the finite weighted error sum. -/
theorem randomizedCost_distributionalError_eq_sum {n : ℕ}
    (t : Cslib.DecisionTree (Fin n) Bool) (ν : PMF (Cslib.BitString n))
    (R : Cslib.BitString n → Bool → Prop) [∀ x b, Decidable (R x b)] :
    (Cslib.DecisionTree.randomizedCost (Fin n) Bool).distributionalError t ν R =
      ∑ x : Cslib.BitString n, (ν x).toReal * if R x (t.eval x) then 0 else 1 := by
  rw [Cslib.RandomizedCost.distributionalError, Cslib.Probability.PMF.errorProb,
    PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ => by
      by_cases hx : R x (t.eval x) <;>
        simp [Set.indicator, Cslib.DecisionTree.randomizedCost, hx, ν.apply_ne_top]]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : R x (t.eval x) <;> simp [Set.indicator, Cslib.DecisionTree.randomizedCost, hx]

/-- Convert a `PMF` on a finite type to a `Convexity.StdSimplex ℝ`. -/
private noncomputable def pmfToStdSimplex {α : Type*} [Fintype α] (ν : PMF α) :
    Convexity.StdSimplex ℝ α where
  weights := Finsupp.onFinset Finset.univ (fun x => (ν x).toReal) fun _ _ => Finset.mem_univ _
  nonneg := fun x => ENNReal.toReal_nonneg
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Cslib.Probability.PMF.sum_toReal ν

/-- Convert a `Convexity.StdSimplex ℝ` on a finite type to a `PMF`. -/
private noncomputable def stdSimplexToPMF {α : Type*} [Fintype α]
    (ν : Convexity.StdSimplex ℝ α) : PMF α :=
  PMF.ofFintype (fun x => ENNReal.ofReal (ν.weights x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => ν.weights_nonneg x]
    have hsum : ∑ x : α, ν.weights x = 1 := by
      have htot := ν.total
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at htot
    rw [hsum, ENNReal.ofReal_one])

/-- For every total Boolean function `f`, `partialRandomizedComplexity ε (ofTotal f)` coincides
with `Cslib.QueryComplexity.randomizedComplexity ε f`. -/
theorem partialRandomizedComplexity_ofTotal_eq {n : ℕ} (ε : ℝ≥0)
    (f : Cslib.BooleanFunction n) :
    partialRandomizedComplexity ε (ofTotal f) = Cslib.QueryComplexity.randomizedComplexity ε f := by
  apply le_antisymm
  · rw [partialRandomizedComplexity_le_iff_forall_dist]
    intro ν _
    obtain ⟨t, herr, hd⟩ :=
      Cslib.QueryComplexity.exists_distributionalError_le_depth_eq_distributionalComplexity
        (ε := ε) (pmfToStdSimplex ν) f
    refine ⟨t, hd.le.trans (Cslib.QueryComplexity.distributionalComplexity_le_randomizedComplexity
      ε (pmfToStdSimplex ν) f), ?_⟩
    rw [randomizedCost_distributionalError_eq_sum]
    have herr' : ∑ x : Cslib.BitString n, (ν x).toReal * (if t.eval x = f x then 0 else 1) ≤ ε := by
      rw [Cslib.DecisionTree.distributionalError_eq_sum,
        Finsupp.sum_fintype _ _ (fun _ => by simp)] at herr
      exact herr
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) herr'
    simp only [ofTotal, Option.some.injEq, eq_comm]
  · rw [Cslib.QueryComplexity.randomizedComplexity_le_iff_forall_distributionalComplexity_le]
    intro ν
    have hle := (partialRandomizedComplexity_le_iff_forall_dist ε (ofTotal f)
      (partialRandomizedComplexity ε (ofTotal f))).mp le_rfl (stdSimplexToPMF ν)
      (fun _ _ => rfl)
    obtain ⟨t, hd, herr⟩ := hle
    refine (Cslib.QueryComplexity.distributionalComplexity_le_depth (t := t) ?_).trans hd
    rw [Cslib.DecisionTree.distributionalError_eq_sum,
      Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rw [randomizedCost_distributionalError_eq_sum] at herr
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) herr
    simp only [stdSimplexToPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (ν.weights_nonneg x),
      ofTotal, Option.some.injEq, eq_comm]

/-- Distributional query complexity `D_ε(f, P)` for a balanced input pair `P`. -/
noncomputable def distComplexity {n : ℕ} {A : Type*} [Fintype A] {f : PartialFun n A}
    (ε : ℝ) (P : DistPair f) : ℕ :=
  sInf {d : ℕ | ∃ t : AlphabetDecisionTree (Fin n) A Bool,
    t.depth ≤ d ∧ distinguishError t P.d0 P.d1 ≤ ε}

/-- `k`-sample correlated query complexity `D_ε(f^k, (1/2) d0^k + (1/2) d1^k)`. -/
noncomputable def kCorrComplexity {n : ℕ} {A : Type*} [Fintype A] {f : PartialFun n A}
    (ε : ℝ) (P : DistPair f) (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ t : AlphabetDecisionTree (Fin k × Fin n) A Bool,
    t.depth ≤ d ∧ distinguishError t (sampleProd P.d0 k) (sampleProd P.d1 k) ≤ ε}

/-- Correlated samples query complexity `Corr_ε(f, P) := min_{k ≥ 1} D_ε(f^k, ...)`. -/
noncomputable def corrComplexityAt {n : ℕ} {A : Type*} [Fintype A] {f : PartialFun n A}
    (ε : ℝ) (P : DistPair f) : ℕ :=
  sInf {d : ℕ | ∃ k ≥ 1, kCorrComplexity ε P k ≤ d}

/-- Distribution-free correlated samples complexity `Corr_ε(f) := max_P Corr_ε(f, P)`. -/
noncomputable def corrComplexity {n : ℕ} {A : Type*} [Fintype A]
    (ε : ℝ) (f : PartialFun n A) : ℕ :=
  sSup {d : ℕ | ∃ P : DistPair f, corrComplexityAt ε P = d}

/-- `k`-pair bi-correlated query complexity `D_ε(f^{2k}, (1/2) d01^k + (1/2) d10^k)`. -/
@[expose] noncomputable def kBiCorrComplexity {n : ℕ} {A : Type*} [Fintype A] {f : PartialFun n A}
    (ε : ℝ) (P : DistPair f) (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ t : AlphabetDecisionTree (Fin k × Bool × Fin n) A Bool,
    t.depth ≤ d ∧ distinguishError t (pairProd P.d0 P.d1 k) (pairProd P.d1 P.d0 k) ≤ ε}

/-- Bi-correlated samples complexity `biCorr_ε(f, P) := min_{k ≥ 1} k-biCorr_ε(f, P)`. -/
@[expose] noncomputable def biCorrComplexityAt {n : ℕ} {A : Type*} [Fintype A] {f : PartialFun n A}
    (ε : ℝ) (P : DistPair f) : ℕ :=
  sInf {d : ℕ | ∃ k ≥ 1, kBiCorrComplexity ε P k ≤ d}

/-- Distribution-free bi-correlated samples complexity `biCorr_ε(f) := max_P biCorr_ε(f, P)`. -/
@[expose] noncomputable def biCorrComplexity {n : ℕ} {A : Type*} [Fintype A]
    (ε : ℝ) (f : PartialFun n A) : ℕ :=
  sSup {d : ℕ | ∃ P : DistPair f, biCorrComplexityAt ε P = d}

/-- Error probability of a `k`-selection decision tree `t` for `(f, D)`. -/
@[expose] noncomputable def selectionError {n : ℕ} {A : Type*} [Fintype A]
    (f : PartialFun n A) {k : ℕ} (t : AlphabetDecisionTree (Fin k × Fin n) A (Fin k × Bool))
    (D : PMF (Fin n → A)) : ℝ :=
  ∑ x : Fin k × Fin n → A, (sampleProd D k x).toReal *
    if f (fun i => x ((t.eval x).1, i)) = some (t.eval x).2 then 0 else 1

/-- `k`-selection query complexity `k-Sel_ε(f, D)`. -/
@[expose] noncomputable def kSelComplexity {n : ℕ} {A : Type*} [Fintype A]
    (ε : ℝ) (f : PartialFun n A) (D : PMF (Fin n → A)) (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ t : AlphabetDecisionTree (Fin k × Fin n) A (Fin k × Bool),
    t.depth ≤ d ∧ selectionError f t D ≤ ε}

/-- Selection query complexity `Sel_ε(f, D) := min_{k ≥ 1} k-Sel_ε(f, D)`. -/
@[expose] noncomputable def selComplexityAt {n : ℕ} {A : Type*} [Fintype A]
    (ε : ℝ) (f : PartialFun n A) (D : PMF (Fin n → A)) : ℕ :=
  sInf {d : ℕ | ∃ k ≥ 1, kSelComplexity ε f D k ≤ d}

/-- Distribution-free selection query complexity `Sel_ε(f) := max_D Sel_ε(f, D)` over all
distributions `D` supported on `f`'s domain. -/
@[expose] noncomputable def selComplexity {n : ℕ} {A : Type*} [Fintype A]
    (ε : ℝ) (f : PartialFun n A) : ℕ :=
  sSup {d : ℕ | ∃ D : PMF (Fin n → A), (∀ x ∈ D.support, (f x).isSome) ∧
    selComplexityAt ε f D = d}

/-! ## Basic Attainment and Upper Bounds -/

/-- Querying all `n` coordinates of sample `0` solves `k`-correlated samples with `0` error. -/
theorem exists_zero_error_kCorr {n k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} (P : DistPair f) (hk : 1 ≤ k) :
    ∃ t : AlphabetDecisionTree (Fin k × Fin n) A Bool,
      t.depth ≤ n ∧ distinguishError t (sampleProd P.d0 k) (sampleProd P.d1 k) = 0 := by
  obtain ⟨t0, ht0, hd0⟩ := AlphabetDecisionTree.exists_eval_eq_depth_le (ι := Fin n) (A := A)
    (fun x => (f x).getD false)
  let j0 : Fin k := ⟨0, hk⟩
  let t := t0.mapQueries (fun i : Fin n => (j0, i))
  refine ⟨t, by simpa [t, Fintype.card_fin] using hd0, ?_⟩
  have ha0 : acceptProb t (sampleProd P.d0 k) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hsupp : x ∈ (sampleProd P.d0 k).support
    · have h0 : (fun i => x (j0, i)) ∈ P.d0.support := by
        rw [PMF.mem_support_iff, sampleProd_apply] at hsupp
        exact (PMF.mem_support_iff _ _).mpr
          (Finset.prod_ne_zero_iff.mp hsupp j0 (Finset.mem_univ _))
      have hev : t.eval x = false := by
        have hcomp : (x ∘ fun i => (j0, i)) = fun i => x (j0, i) := rfl
        rw [AlphabetDecisionTree.eval_mapQueries, hcomp, ht0, P.supp_d0 _ h0]
        rfl
      simp [hev]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hsupp]
  have ha1 : acceptProb t (sampleProd P.d1 k) = 1 := by
    rw [← Cslib.Probability.PMF.sum_toReal (sampleProd P.d1 k)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hsupp : x ∈ (sampleProd P.d1 k).support
    · have h1 : (fun i => x (j0, i)) ∈ P.d1.support := by
        rw [PMF.mem_support_iff, sampleProd_apply] at hsupp
        exact (PMF.mem_support_iff _ _).mpr
          (Finset.prod_ne_zero_iff.mp hsupp j0 (Finset.mem_univ _))
      have hev : t.eval x = true := by
        have hcomp : (x ∘ fun i => (j0, i)) = fun i => x (j0, i) := rfl
        rw [AlphabetDecisionTree.eval_mapQueries, hcomp, ht0, P.supp_d1 _ h1]
        rfl
      simp [hev]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hsupp]
  simp [distinguishError, ha0, ha1]

theorem kCorrComplexity_le_iff {n k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) (hk : 1 ≤ k) (d : ℕ) :
    kCorrComplexity ε P k ≤ d ↔
      ∃ t : AlphabetDecisionTree (Fin k × Fin n) A Bool,
        t.depth ≤ d ∧ distinguishError t (sampleProd P.d0 k) (sampleProd P.d1 k) ≤ ε := by
  obtain ⟨t0, hd0, herr0⟩ := exists_zero_error_kCorr P hk
  have hne : {m : ℕ | ∃ t : AlphabetDecisionTree (Fin k × Fin n) A Bool,
      t.depth ≤ m ∧ distinguishError t (sampleProd P.d0 k) (sampleProd P.d1 k) ≤ ε}.Nonempty :=
    ⟨n, t0, hd0, herr0.le.trans hε⟩
  constructor
  · intro h
    obtain ⟨t, ht, herr⟩ := Nat.sInf_mem hne
    exact ⟨t, ht.trans h, herr⟩
  · intro h
    exact Nat.sInf_le h

theorem kCorrComplexity_le_n {n k : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) (hk : 1 ≤ k) :
    kCorrComplexity ε P k ≤ n := by
  obtain ⟨t0, hd0, herr0⟩ := exists_zero_error_kCorr P hk
  exact (kCorrComplexity_le_iff hε P hk n).mpr ⟨t0, hd0, herr0.le.trans hε⟩

theorem corrComplexityAt_le_iff {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) (d : ℕ) :
    corrComplexityAt ε P ≤ d ↔
      ∃ k ≥ 1, ∃ t : AlphabetDecisionTree (Fin k × Fin n) A Bool,
        t.depth ≤ d ∧ distinguishError t (sampleProd P.d0 k) (sampleProd P.d1 k) ≤ ε := by
  have hne : {m : ℕ | ∃ k ≥ 1, kCorrComplexity ε P k ≤ m}.Nonempty :=
    ⟨n, 1, le_rfl, kCorrComplexity_le_n hε P le_rfl⟩
  constructor
  · intro h
    obtain ⟨k, hk, hk_le⟩ := Nat.sInf_mem hne
    exact ⟨k, hk, (kCorrComplexity_le_iff hε P hk d).mp (hk_le.trans h)⟩
  · rintro ⟨k, hk, t, ht, herr⟩
    exact Nat.sInf_le ⟨k, hk, (kCorrComplexity_le_iff hε P hk d).mpr ⟨t, ht, herr⟩⟩

theorem corrComplexityAt_le_n {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) :
    corrComplexityAt ε P ≤ n :=
  Nat.sInf_le ⟨1, le_rfl, kCorrComplexity_le_n hε P le_rfl⟩

theorem corrComplexity_le_iff {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (d : ℕ) :
    corrComplexity ε f ≤ d ↔ ∀ P : DistPair f, corrComplexityAt ε P ≤ d := by
  have hbdd : BddAbove {m : ℕ | ∃ P : DistPair f, corrComplexityAt ε P = m} :=
    ⟨n, by rintro _ ⟨P, rfl⟩; exact corrComplexityAt_le_n hε P⟩
  constructor
  · intro h P
    exact (le_csSup hbdd ⟨P, rfl⟩).trans h
  · intro h
    by_cases hne : {m : ℕ | ∃ P : DistPair f, corrComplexityAt ε P = m}.Nonempty
    · exact csSup_le hne (by rintro _ ⟨P, rfl⟩; exact h P)
    · unfold corrComplexity
      rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp

/-- Embedding a `k`-sample tree into `k'` samples (`k ≤ k'`) preserves acceptance probability. -/
theorem acceptProb_embed_samples {n k k' : ℕ} {A : Type*} [Fintype A]
    (hkk : k ≤ k') (t : AlphabetDecisionTree (Fin k × Fin n) A Bool) (d : PMF (Fin n → A)) :
    acceptProb (t.mapQueries fun p : Fin k × Fin n => (Fin.castLE hkk p.1, p.2))
      (sampleProd d k') = acceptProb t (sampleProd d k) := by
  classical
  rw [acceptProb_eq_toOuterMeasure, acceptProb_eq_toOuterMeasure]
  let proj : (Fin k' × Fin n → A) → (Fin k × Fin n → A) := fun x p => x (Fin.castLE hkk p.1, p.2)
  have hmap : (sampleProd d k').map proj = sampleProd d k := by
    have h1 : (Cslib.Probability.PMF.pi fun _ : Fin k' => d).map
        (fun y (j : Fin k) => y (Fin.castLE hkk j)) =
        Cslib.Probability.PMF.pi fun _ : Fin k => d := by
      ext z
      rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
      let e : (Fin k' → Fin n → A) ≃ (Fin k → Fin n → A) × (Fin (k' - k) → Fin n → A) :=
        { toFun := fun y => (fun j => y (Fin.castLE hkk j),
            fun j => y ⟨k + j.1, by omega⟩)
          invFun := fun p j => if h : j.1 < k then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - k, by omega⟩
          left_inv := fun y => by
            funext j
            by_cases h : j.1 < k
            · simp [h]
            · simp [h, Nat.add_sub_of_le (not_lt.mp h)]
          right_inv := fun ⟨a, b⟩ => by
            ext j i
            · simp [j.isLt]
            · have hnot : ¬ (k + j.1 < k) := by omega
              simp [hnot] }
      rw [← Equiv.sum_comp e.symm]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (a : Fin k → Fin n → A) (b : Fin (k' - k) → Fin n → A),
          (if z = (fun j => e.symm (a, b) (Fin.castLE hkk j)) then
            Cslib.Probability.PMF.pi (fun _ : Fin k' => d) (e.symm (a, b)) else 0) =
          (if z = a then (∏ j : Fin k, d (a j)) * (∏ j : Fin (k' - k), d (b j)) else 0) := by
        intro a b
        have heq : (fun j : Fin k => e.symm (a, b) (Fin.castLE hkk j)) = a := by
          funext j; simp [e, j.isLt]
        rw [heq]
        split_ifs with hz
        · rw [Cslib.Probability.PMF.pi_apply]
          let eFin : Fin k ⊕ Fin (k' - k) ≃ Fin k' :=
            (finSumFinEquiv).trans (finCongr (Nat.add_sub_of_le hkk))
          rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun j _ => ?_
            simp [e, eFin]
          · refine Finset.prod_congr rfl fun j _ => ?_
            simp [e, eFin]
        · rfl
      trans (∑ a : Fin k → Fin n → A, ∑ b : Fin (k' - k) → Fin n → A,
        if z = a then (∏ j : Fin k, d (a j)) * (∏ j : Fin (k' - k), d (b j)) else 0)
      · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by convert hterm a b
      rw [Finset.sum_eq_single z]
      · simp only [↓reduceIte, ← Finset.mul_sum]
        have hsum1 : ∑ b : Fin (k' - k) → Fin n → A, ∏ j : Fin (k' - k), d (b j) = 1 := by
          rw [← Fintype.prod_sum]
          refine Finset.prod_eq_one fun _ _ => ?_
          simpa [tsum_fintype] using d.tsum_coe
        rw [hsum1, mul_one]
      · intro a _ haz
        exact Finset.sum_eq_zero fun _ _ => ite_eq_right fun h => haz h.symm
      · intro h; exact absurd (Finset.mem_univ z) h
    have h2 : sampleProd d k' =
        (Cslib.Probability.PMF.pi fun _ : Fin k' => d).map Function.uncurry := rfl
    rw [h2, PMF.map_comp, show proj ∘ Function.uncurry =
        Function.uncurry ∘ (fun y (j : Fin k) => y (Fin.castLE hkk j)) by
      funext y ⟨j, i⟩; rfl, ← PMF.map_comp, h1]
    rfl
  rw [← hmap, PMF.toOuterMeasure_map_apply]
  congr 2
  ext x
  simp [proj]
  rfl

/-- `kCorrComplexity` is non-increasing in `k`. -/
theorem kCorrComplexity_anti {n k k' : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) (hk : 1 ≤ k) (hkk : k ≤ k') :
    kCorrComplexity ε P k' ≤ kCorrComplexity ε P k := by
  obtain ⟨t, ht, herr⟩ := (kCorrComplexity_le_iff hε P hk (kCorrComplexity ε P k)).mp le_rfl
  refine (kCorrComplexity_le_iff hε P (hk.trans hkk) _).mpr
    ⟨t.mapQueries fun p => (Fin.castLE hkk p.1, p.2), by simpa using ht, ?_⟩
  simpa [distinguishError, acceptProb_embed_samples hkk] using herr

/-- `Corr_ε(f, P) ≤ D_ε(f, P)`. -/
theorem corrComplexityAt_le_distComplexity {n : ℕ} {A : Type*} [Fintype A] [Nonempty A]
    {f : PartialFun n A} {ε : ℝ} (hε : 0 ≤ ε) (P : DistPair f) :
    corrComplexityAt ε P ≤ distComplexity ε P := by
  obtain ⟨t0, ht0, hd0⟩ := AlphabetDecisionTree.exists_eval_eq_depth_le (ι := Fin n) (A := A)
    (fun x => (f x).getD false)
  have hne : {d : ℕ | ∃ t : AlphabetDecisionTree (Fin n) A Bool,
      t.depth ≤ d ∧ distinguishError t P.d0 P.d1 ≤ ε}.Nonempty := by
    refine ⟨n, t0, by simpa [Fintype.card_fin] using hd0, ?_⟩
    have ha0 : acceptProb t0 P.d0 = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x ∈ P.d0.support
      · simp [ht0 x, P.supp_d0 x hx]
      · simp [(P.d0.apply_eq_zero_iff x).mpr hx]
    have ha1 : acceptProb t0 P.d1 = 1 := by
      rw [← Cslib.Probability.PMF.sum_toReal P.d1]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ P.d1.support
      · simp [ht0 x, P.supp_d1 x hx]
      · simp [(P.d1.apply_eq_zero_iff x).mpr hx]
    simpa [distinguishError, ha0, ha1] using hε
  obtain ⟨t, ht, herr⟩ := Nat.sInf_mem hne
  have ht' : t.depth ≤ distComplexity ε P := ht
  refine (corrComplexityAt_le_iff hε P _).mpr ⟨1, le_rfl,
    t.mapQueries (fun i : Fin n => ((0 : Fin 1), i)), by simpa using ht', ?_⟩
  have hacc (d : PMF (Fin n → A)) :
      acceptProb (t.mapQueries (fun i : Fin n => ((0 : Fin 1), i))) (sampleProd d 1) =
        acceptProb t d := by
    rw [acceptProb_eq_toOuterMeasure, acceptProb_eq_toOuterMeasure]
    let e : (Fin 1 × Fin n → A) ≃ (Fin n → A) :=
      { toFun := fun y i => y (0, i)
        invFun := fun x p => x p.2
        left_inv := fun y => by funext ⟨j, i⟩; rw [Fin.eq_zero j]
        right_inv := fun _ => rfl }
    have hmap : (sampleProd d 1).map e = d := by
      ext x
      rw [PMF.map_apply, tsum_eq_single (e.symm x) fun y hy =>
        ite_eq_right fun h => hy (by rw [h]; simp)]
      simp [e, sampleProd_apply]
    conv_rhs => rw [← hmap, PMF.toOuterMeasure_map_apply]
    congr 2
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, AlphabetDecisionTree.eval_mapQueries, e]
    rfl
  simpa [distinguishError, hacc P.d0, hacc P.d1] using herr

/-- Easy direction of Theorem 1.2: `Corr_ε(f) ≤ R_ε(f)` for every partial Boolean function `f`. -/
theorem corrComplexity_le_partialRandomizedComplexity {n : ℕ} (ε : ℝ≥0) (f : PartialBoolFun n) :
    corrComplexity (ε : ℝ) f ≤ partialRandomizedComplexity ε f := by
  rw [corrComplexity_le_iff ε.coe_nonneg]
  intro P
  have hmix_supp : ∀ x ∈ (mix P.d0 P.d1).support, (f x).isSome := by
    intro x hx
    rcases (mem_support_mix_iff P.d0 P.d1 x).mp hx with h0 | h1
    · simp [P.supp_d0 x h0]
    · simp [P.supp_d1 x h1]
  obtain ⟨t, hd, herr⟩ := (partialRandomizedComplexity_le_iff_forall_dist ε f _).mp le_rfl
    (mix P.d0 P.d1) hmix_supp
  refine (corrComplexityAt_le_distComplexity ε.coe_nonneg P).trans ?_
  refine Nat.sInf_le ⟨AlphabetDecisionTree.ofDecisionTree t, by simpa using hd, ?_⟩
  rw [distinguishError_eq_mix_error]
  rw [randomizedCost_distributionalError_eq_sum] at herr
  simpa only [AlphabetDecisionTree.eval_ofDecisionTree] using herr

/-! ## Public Characterization Lemmas -/

/-- Evaluation of `ofTotal f` at `x` is `some (f x)`. -/
theorem ofTotal_apply {n : ℕ} (f : Cslib.BooleanFunction n) (x : Cslib.BitString n) :
    ofTotal f x = some (f x) := rfl

/-- Evaluation of `negPartial f` at `x` is `(f x).map (!·)`. -/
theorem negPartial_apply {n : ℕ} (f : PartialBoolFun n) (x : Cslib.BitString n) :
    negPartial f x = (f x).map (!·) := rfl

/-- Mapping queries over a leaf leaves it unchanged. -/
theorem AlphabetDecisionTree.mapQueries_leaf {ι ι' A β : Type*} (g : ι → ι') (b : β) :
    (AlphabetDecisionTree.leaf b : AlphabetDecisionTree ι A β).mapQueries g = .leaf b := rfl

/-- Mapping queries over an internal node maps its query index and recurses on children. -/
theorem AlphabetDecisionTree.mapQueries_node {ι ι' A β : Type*} (g : ι → ι') (i : ι)
    (ch : A → AlphabetDecisionTree ι A β) :
    (AlphabetDecisionTree.node i ch).mapQueries g =
      .node (g i) (fun a => (ch a).mapQueries g) := rfl

/-- Sum formula for `acceptProb`. -/
theorem acceptProb_eq_sum {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (t : AlphabetDecisionTree ι A Bool) (d : PMF (ι → A)) :
    acceptProb t d = ∑ x : ι → A, (d x).toReal * if t.eval x = true then 1 else 0 := rfl

/-- Definition formula for `distinguishError`. -/
theorem distinguishError_eq {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    (t : AlphabetDecisionTree ι A Bool) (d0 d1 : PMF (ι → A)) :
    distinguishError t d0 d1 = (acceptProb t d0 + (1 - acceptProb t d1)) / 2 := rfl

/-- Sum formula for `selectionError`. -/
theorem selectionError_eq {n k : ℕ} {A : Type*} [Fintype A] (f : PartialFun n A)
    (t : AlphabetDecisionTree (Fin k × Fin n) A (Fin k × Bool)) (d : PMF (Fin n → A)) :
    selectionError f t d =
      ∑ x : Fin k × Fin n → A, (sampleProd d k x).toReal *
        if f (fun i => x ((t.eval x).1, i)) = some (t.eval x).2 then 0 else 1 := rfl

/-- Balanced mixture `mix` is symmetric in its two arguments. -/
theorem mix_comm {α : Type*} (d0 d1 : PMF α) : mix d0 d1 = mix d1 d0 := by
  ext x; simp [mix, add_comm]

/-- Supremum characterization of `biCorrComplexity`. -/
theorem biCorrComplexity_eq_sSup {n : ℕ} {A : Type*} [Fintype A]
    (ε : ℝ) (f : PartialFun n A) :
    biCorrComplexity ε f = sSup {d : ℕ | ∃ P : DistPair f, biCorrComplexityAt ε P = d} := rfl

/-- Supremum characterization of `selComplexity`. -/
theorem selComplexity_eq_sSup {n : ℕ} {A : Type*} [Fintype A]
    (ε : ℝ) (f : PartialFun n A) :
    selComplexity ε f =
      sSup {d : ℕ | ∃ D : PMF (Fin n → A), (∀ x ∈ D.support, (f x).isSome) ∧
        selComplexityAt ε f D = d} := rfl

/-- `toNat` characterization of `partialRandomizedComplexity`. -/
theorem partialRandomizedComplexity_eq_toNat {n : ℕ} (ε : ℝ≥0) (f : PartialBoolFun n) :
    partialRandomizedComplexity ε f =
      ((Cslib.DecisionTree.randomizedCost (Fin n) Bool).ecomplexity (ε : ℝ)
        (fun x b => f x = some b) {x | (f x).isSome}).toNat := rfl

end Papers.lipics_icalp_2020_9
