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
public import Papers.lipics_icalp_2020_9.Bootstrap
public import Papers.lipics_icalp_2020_9.Selection
public import Papers.lipics_icalp_2020_9.SelectionLowerBound
public import Papers.lipics_icalp_2020_9.FractionalBlockSensitivity
public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Computability.QueryComplexity.Threshold
import CslibFrontier.Computability.RandomizedCost
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Randomized Composition Theorem (`R(f ∘ g) = Ω(fbs(f) · R(g))`), Conjecture 1.5, and Witnesses

This module proves **Theorem 1.6** (`theorem_1_6_randomized_composition`, `theorem_1_6_total`),
states **Conjecture 1.5** (`RandomizedCompositionConjecture`), and provides concrete non-vacuity
witnesses on `Cslib.parity 3` and `Cslib.parity 5`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace Papers.lipics_icalp_2020_9


/-- Sequentially compose a `Cslib.DecisionTree` with continuation trees at its leaves. -/
private def composeDT {ι α β : Type*} :
    Cslib.DecisionTree ι α → (α → Cslib.DecisionTree ι β) → Cslib.DecisionTree ι β
  | .leaf a, k => k a
  | .node i l r, k => .node i (composeDT l k) (composeDT r k)

private theorem eval_composeDT {ι α β : Type*} (t : Cslib.DecisionTree ι α)
    (k : α → Cslib.DecisionTree ι β) (x : ι → Bool) :
    (composeDT t k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | node i l r ihl ihr =>
    cases hx : x i <;> simp [composeDT, Cslib.DecisionTree.eval, hx, ihl, ihr]

private theorem depth_composeDT_le {ι α β : Type*} (t : Cslib.DecisionTree ι α)
    (k : α → Cslib.DecisionTree ι β) {d : ℕ} (hd : ∀ a, (k a).depth ≤ d) :
    (composeDT t k).depth ≤ t.depth + d := by
  induction t with
  | leaf a => simpa [composeDT] using hd a
  | node i l r ihl ihr =>
    simp only [composeDT, Cslib.DecisionTree.depth_node]
    omega

/-- Run `k` decision trees sequentially and combine their Boolean outputs with `g`. -/
private def runAllDT {ι : Type*} :
    ∀ {k : ℕ}, (Fin k → Cslib.DecisionTree ι Bool) → ((Fin k → Bool) → Bool) →
      Cslib.DecisionTree ι Bool
  | 0, _, g => .leaf (g Fin.elim0)
  | _ + 1, ms, g =>
      composeDT (ms 0) fun b => runAllDT (fun i => ms i.succ) (fun v => g (Fin.cons b v))

private theorem eval_runAllDT {ι : Type*} {k : ℕ} (ms : Fin k → Cslib.DecisionTree ι Bool)
    (g : (Fin k → Bool) → Bool) (x : ι → Bool) :
    (runAllDT ms g).eval x = g (fun i => (ms i).eval x) := by
  induction k with
  | zero =>
    simp only [runAllDT, Cslib.DecisionTree.eval]
    congr 1; funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [runAllDT, eval_composeDT, ih]
    congr 1
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j; simp

private theorem depth_runAllDT_le {ι : Type*} {k d : ℕ} {ms : Fin k → Cslib.DecisionTree ι Bool}
    {g : (Fin k → Bool) → Bool} (h : ∀ i, (ms i).depth ≤ d) :
    (runAllDT ms g).depth ≤ k * d := by
  induction k with
  | zero => simp [runAllDT]
  | succ k ih =>
    simp only [runAllDT]
    have h1 := depth_composeDT_le (ms 0)
      (fun b => runAllDT (fun i => ms i.succ) (fun v => g (Fin.cons b v)))
      (fun _ => ih (fun i => h i.succ))
    have h0 := h 0
    have hmul : (k + 1) * d = d + k * d := by ring
    omega

/-- Negating a partial Boolean function preserves `partialRandomizedComplexity`. -/
theorem partialRandomizedComplexity_negPartial {n : ℕ} (ε : ℝ≥0) (f : PartialBoolFun n) :
    partialRandomizedComplexity ε (negPartial f) = partialRandomizedComplexity ε f := by
  have hle (h : PartialBoolFun n) :
      partialRandomizedComplexity ε (negPartial h) ≤ partialRandomizedComplexity ε h := by
    rw [partialRandomizedComplexity_le_iff_forall_dist]
    intro μ hμ
    have hμ' : ∀ x ∈ μ.support, (h x).isSome := by
      intro x hx
      have := hμ x hx
      cases hhx : h x <;> simp [negPartial_apply, hhx] at this ⊢
    obtain ⟨t, hd, herr⟩ :=
      (partialRandomizedComplexity_le_iff_forall_dist ε h _).mp le_rfl μ hμ'
    refine ⟨t.map (!·), by simpa using hd, ?_⟩
    rw [randomizedCost_distributionalError_eq_sum] at herr ⊢
    refine (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)).trans herr
    by_cases hx : x ∈ μ.support
    · have hs := hμ' x hx
      cases hhx : h x with
      | none => simp [hhx] at hs
      | some b =>
        simp only [negPartial_apply, hhx, Option.map_some, Cslib.DecisionTree.eval_map]
        cases b <;> cases t.eval x <;> simp
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
  have hneg : negPartial (negPartial f) = f := by
    funext x; cases hfx : f x <;> simp [negPartial_apply, hfx]
  exact le_antisymm (hle f) (by simpa [hneg] using hle (negPartial f))

/-- Majority amplification for `partialRandomizedComplexity`:
`R_{1/5}(f) ≤ 28 * R_{1/3}(f)`. -/
theorem partialRandomizedComplexity_one_fifth_le {n : ℕ} (f : PartialBoolFun n) :
    partialRandomizedComplexity ((1 : ℝ≥0) / 5) f ≤
      28 * partialRandomizedComplexity ((1 : ℝ≥0) / 3) f := by
  let C := Cslib.DecisionTree.randomizedCost (Fin n) Bool
  let d := partialRandomizedComplexity ((1 : ℝ≥0) / 3) f
  let A : Set (Cslib.BitString n) := {x | (f x).isSome}
  have hec_le : C.ecomplexity (((1 : ℝ≥0) / 3 : ℝ≥0) : ℝ) (fun x b => f x = some b) A ≤ d := by
    dsimp only [d, C, A]
    rw [partialRandomizedComplexity_eq_toNat]
    have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top n)
      (ecomplexity_partial_le_n ((1 : ℝ≥0) / 3) f)
    exact le_of_eq (ENat.natCast_toNat hfin).symm
  obtain ⟨μ, hsol, hcost⟩ := Cslib.RandomizedCost.ecomplexity_le_iff.mp hec_le
  -- Convert `Solves` to total form on `A` and apply `Cslib.RandomizedCost.Solves.amplify` with `r =
  -- 14`.
  have hsol_tot : C.Solves μ (((1 : ℝ≥0) / 3 : ℝ≥0) : ℝ) (fun x b => (f x).getD false = b) A := by
    intro x hx
    have h1 := hsol x hx
    have hdom : (f x).isSome := hx
    have hset : {t : Cslib.DecisionTree (Fin n) Bool | ¬ (f x).getD false = C.eval t x} =
        {t : Cslib.DecisionTree (Fin n) Bool | ¬ f x = some (C.eval t x)} := by
      ext t
      cases hfx : f x with
      | none => simp [hfx] at hdom
      | some b => simp
    simpa [Cslib.RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb, hset] using h1
  have h13_le : (((1 : ℝ≥0) / 3 : ℝ≥0) : ℝ) ≤ 1 / 2 := by push_cast; norm_num
  have hamp := Cslib.RandomizedCost.Solves.amplify (C := C) (runAll := @runAllDT (Fin n))
    (fun ms g x => eval_runAllDT ms g x) hsol_tot h13_le 14
  have hcost_amp :
      Cslib.Probability.PMF.maxCost C.cost (C.amplify (@runAllDT (Fin n)) μ 14) ≤ (28 * d : ℕ) := by
    have h := Cslib.RandomizedCost.maxCost_amplify_le (C := C) (runAll := @runAllDT (Fin n))
      (fun hms => depth_runAllDT_le hms) hcost 14
    have hmul : (2 : ℕ∞) * (14 : ℕ) * (d : ℕ∞) = (28 * d : ℕ) := by
      push_cast; ring
    exact h.trans_eq hmul
  have herr_num : (4 * (((1 : ℝ≥0) / 3 : ℝ≥0) : ℝ) * (1 - (((1 : ℝ≥0) / 3 : ℝ≥0) : ℝ))) ^ 14 ≤
      (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ) := by
    push_cast; norm_num
  have hsol_fifth : C.Solves (C.amplify (@runAllDT (Fin n)) μ 14)
      (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ) (fun x b => f x = some b) A := by
    intro x hx
    have h1 := (hamp x hx).trans herr_num
    have hdom : (f x).isSome := hx
    have hset : {t : Cslib.DecisionTree (Fin n) Bool | ¬ f x = some (C.eval t x)} =
        {t : Cslib.DecisionTree (Fin n) Bool | ¬ (f x).getD false = C.eval t x} := by
      ext t
      cases hfx : f x with
      | none => simp [hfx] at hdom
      | some b => simp
    simpa [Cslib.RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb, hset] using h1
  have hle_ec : C.ecomplexity (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ) (fun x b => f x = some b) A ≤
      (28 * d : ℕ) :=
    Cslib.RandomizedCost.ecomplexity_le_iff.mpr
      ⟨C.amplify (@runAllDT (Fin n)) μ 14, hsol_fifth, hcost_amp⟩
  rw [partialRandomizedComplexity_eq_toNat]
  exact ENat.toNat_le_of_le_natCast hle_ec

/-! ## Block Query Counting, Truncation, and Block-Fix Reduction -/

/-- Number of queries made by a `Cslib.DecisionTree` on `Fin (n * m)` to blocks in `B`. -/
private def blockQueryCount {n m : ℕ} (B : Cslib.QueryComplexity.Block n) :
    Cslib.DecisionTree (Fin (n * m)) Bool → Cslib.BitString (n * m) → ℕ
  | .leaf _, _ => 0
  | .node idx l r, x =>
      (if (finProdFinEquiv.symm idx).1 ∈ B then 1 else 0) +
        if x idx then blockQueryCount B r x else blockQueryCount B l x

private theorem blockQueryCount_eq_sum {n m : ℕ} (B : Cslib.QueryComplexity.Block n)
    (t : Cslib.DecisionTree (Fin (n * m)) Bool) (x : Cslib.BitString (n * m)) :
    blockQueryCount B t x = ∑ i ∈ B, blockQueryCount {i} t x := by
  induction t with
  | leaf _ => simp [blockQueryCount]
  | node idx l r ihl ihr =>
    simp only [blockQueryCount]
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases hmem : (finProdFinEquiv.symm idx).1 ∈ B
      · simp only [hmem, ↓reduceIte]
        rw [Finset.sum_eq_single (finProdFinEquiv.symm idx).1]
        · simp
        · intro i _ hne; simp only [Finset.mem_singleton, hne.symm, ↓reduceIte]
        · intro h; exact absurd hmem h
      · simp only [hmem, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : (finProdFinEquiv.symm idx).1 ≠ i := fun h => hmem (h ▸ hi)
        simp only [Finset.mem_singleton, hne, ↓reduceIte]
    · split_ifs <;> [exact ihr; exact ihl]

private theorem sum_blockQueryCount_le_depth {n m : ℕ} (t : Cslib.DecisionTree (Fin (n * m)) Bool)
    (x : Cslib.BitString (n * m)) :
    ∑ i : Fin n, blockQueryCount {i} t x ≤ t.depth := by
  induction t with
  | leaf _ => simp [blockQueryCount]
  | node idx l r ihl ihr =>
    simp only [blockQueryCount, Cslib.DecisionTree.depth_node]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n,
      if (finProdFinEquiv.symm idx).1 ∈ ({i} : Finset (Fin n)) then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (finProdFinEquiv.symm idx).1]
      · simp
      · intro i _ hne; simp only [Finset.mem_singleton, hne.symm, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    split_ifs
    · have : r.depth ≤ max l.depth r.depth := le_max_right _ _
      omega
    · have : l.depth ≤ max l.depth r.depth := le_max_left _ _
      omega

/-- Truncate a decision tree on `Fin (n * m)` so that it halts and outputs `true` if it tries to
make more than `L` queries to blocks in `B`. -/
private def truncateBlock {n m : ℕ} (B : Cslib.QueryComplexity.Block n) :
    ℕ → Cslib.DecisionTree (Fin (n * m)) Bool → Cslib.DecisionTree (Fin (n * m)) Bool
  | _, .leaf b => .leaf b
  | r, .node idx l r' =>
      if (finProdFinEquiv.symm idx).1 ∈ B then
        match r with
        | 0 => .leaf true
        | r₀ + 1 => .node idx (truncateBlock B r₀ l) (truncateBlock B r₀ r')
      else
        .node idx (truncateBlock B r l) (truncateBlock B r r')

private theorem eval_eq_false_of_truncateBlock_eq_false
    {n m : ℕ} (B : Cslib.QueryComplexity.Block n) (L : ℕ)
    (t : Cslib.DecisionTree (Fin (n * m)) Bool) (x : Cslib.BitString (n * m))
    (h : (truncateBlock B L t).eval x = false) : t.eval x = false := by
  induction t generalizing L with
  | leaf b => simpa [truncateBlock] using h
  | node idx l r ihl ihr =>
    simp only [truncateBlock] at h
    split_ifs at h with hmem
    · cases L with
      | zero => simp [Cslib.DecisionTree.eval] at h
      | succ L₀ =>
        simp only [Cslib.DecisionTree.eval] at h ⊢
        cases hx : x idx
        · simp only [hx, Bool.cond_false] at h ⊢; exact ihl L₀ h
        · simp only [hx, Bool.cond_true] at h ⊢; exact ihr L₀ h
    · simp only [Cslib.DecisionTree.eval] at h ⊢
      cases hx : x idx
      · simp only [hx, Bool.cond_false] at h ⊢; exact ihl L h
      · simp only [hx, Bool.cond_true] at h ⊢; exact ihr L h

private theorem eval_truncateBlock_eq_true_imp {n m : ℕ} (B : Cslib.QueryComplexity.Block n) (L : ℕ)
    (t : Cslib.DecisionTree (Fin (n * m)) Bool) (x : Cslib.BitString (n * m))
    (h : (truncateBlock B L t).eval x = true) :
    t.eval x = true ∨ L < blockQueryCount B t x := by
  induction t generalizing L with
  | leaf b => left; simpa [truncateBlock] using h
  | node idx l r ihl ihr =>
    simp only [truncateBlock] at h
    simp only [Cslib.DecisionTree.eval, blockQueryCount]
    split_ifs at h with hmem
    · simp only [hmem, ↓reduceIte]
      cases L with
      | zero => right; omega
      | succ L₀ =>
        simp only [Cslib.DecisionTree.eval] at h
        cases hx : x idx
        · simp only [hx, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rcases ihl L₀ h with ht | hq
          · exact Or.inl ht
          · exact Or.inr (by omega)
        · simp only [hx, Bool.cond_true, ↓reduceIte] at h ⊢
          rcases ihr L₀ h with ht | hq
          · exact Or.inl ht
          · exact Or.inr (by omega)
    · simp only [hmem, ↓reduceIte, zero_add]
      simp only [Cslib.DecisionTree.eval] at h
      cases hx : x idx
      · simp only [hx, Bool.cond_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ihl L h
      · simp only [hx, Bool.cond_true, ↓reduceIte] at h ⊢
        exact ihr L h

/-- Fix all blocks outside `B` to `u` and map queries inside `B` into a `|B|`-bi-correlated tree
using slot `y i` for block `i ∈ B`. -/
private def fixOutsideBlock {n m : ℕ} (B : Cslib.QueryComplexity.Block n) (eB : Fin B.card ≃ B)
    (y : Cslib.BitString n) (u : {i : Fin n // i ∉ B} → Cslib.BitString m) :
    Cslib.DecisionTree (Fin (n * m)) Bool →
      AlphabetDecisionTree (Fin B.card × Bool × Fin m) Bool Bool
  | .leaf b => .leaf b
  | .node idx l r =>
      let p := finProdFinEquiv.symm idx
      if h : p.1 ∈ B then
        .node (eB.symm ⟨p.1, h⟩, y p.1, p.2) fun a =>
          if a then fixOutsideBlock B eB y u r else fixOutsideBlock B eB y u l
      else
        if u ⟨p.1, h⟩ p.2 then fixOutsideBlock B eB y u r else fixOutsideBlock B eB y u l

private theorem depth_fixOutsideBlock_truncateBlock_le {n m : ℕ} (B : Cslib.QueryComplexity.Block n)
    (eB : Fin B.card ≃ B) (y : Cslib.BitString n)
    (u : {i : Fin n // i ∉ B} → Cslib.BitString m) (L : ℕ)
    (t : Cslib.DecisionTree (Fin (n * m)) Bool) :
    (fixOutsideBlock B eB y u (truncateBlock B L t)).depth ≤ L := by
  induction t generalizing L with
  | leaf _ => simp [truncateBlock, fixOutsideBlock]
  | node idx l r ihl ihr =>
    simp only [truncateBlock]
    by_cases hmem : (finProdFinEquiv.symm idx).1 ∈ B
    · simp only [hmem, ↓reduceIte]
      cases L with
      | zero => simp [fixOutsideBlock]
      | succ L₀ =>
        simp only [fixOutsideBlock, hmem, ↓reduceDIte, AlphabetDecisionTree.depth_node]
        have hsup : Finset.univ.sup (fun a : Bool =>
            (if a then fixOutsideBlock B eB y u (truncateBlock B L₀ r)
              else fixOutsideBlock B eB y u (truncateBlock B L₀ l)).depth) ≤ L₀ := by
          refine Finset.sup_le fun a _ => ?_
          cases a <;> simp [ihl L₀, ihr L₀]
        omega
    · simp only [hmem, ↓reduceIte, fixOutsideBlock, ↓reduceDIte]
      split_ifs
      · exact ihr L
      · exact ihl L

/-- Combine a bi-correlated input `z` on blocks in `B` (using slot `y i` for `i ∈ B`) with fixed
blocks `u` outside `B` into a single input in `Cslib.BitString (n * m)`. -/
private def combineBlockInput {n m : ℕ} (B : Cslib.QueryComplexity.Block n) (eB : Fin B.card ≃ B)
    (y : Cslib.BitString n) (u : {i : Fin n // i ∉ B} → Cslib.BitString m)
    (z : Fin B.card × Bool × Fin m → Bool) : Cslib.BitString (n * m) := fun idx =>
  let p := finProdFinEquiv.symm idx
  if h : p.1 ∈ B then z (eB.symm ⟨p.1, h⟩, y p.1, p.2) else u ⟨p.1, h⟩ p.2

private theorem eval_fixOutsideBlock {n m : ℕ}
    (B : Cslib.QueryComplexity.Block n) (eB : Fin B.card ≃ B)
    (y : Cslib.BitString n) (u : {i : Fin n // i ∉ B} → Cslib.BitString m)
    (z : Fin B.card × Bool × Fin m → Bool) (t : Cslib.DecisionTree (Fin (n * m)) Bool) :
    (fixOutsideBlock B eB y u t).eval z = t.eval (combineBlockInput B eB y u z) := by
  induction t with
  | leaf _ => rfl
  | node idx l r ihl ihr =>
    simp only [fixOutsideBlock, Cslib.DecisionTree.eval, combineBlockInput]
    by_cases hmem : (finProdFinEquiv.symm idx).1 ∈ B
    · simp only [hmem, ↓reduceDIte, AlphabetDecisionTree.eval_node]
      cases hval : z (eB.symm ⟨(finProdFinEquiv.symm idx).1, hmem⟩,
          y (finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)
      · simp [ihl]
      · simp [ihr]
    · simp only [hmem, ↓reduceDIte]
      cases hu : u ⟨(finProdFinEquiv.symm idx).1, hmem⟩ (finProdFinEquiv.symm idx).2
      · simp [ihl]
      · simp [ihr]

/-- Product distribution `D_y` on `Cslib.BitString (n * m)` where block `i` is drawn independently
from `if y i then P.d1 else P.d0`. -/
private noncomputable def blockProdDist {n m : ℕ} {g : PartialBoolFun m} (P : DistPair g)
    (y : Cslib.BitString n) : PMF (Cslib.BitString (n * m)) :=
  (Cslib.Probability.PMF.pi fun i : Fin n => if y i then P.d1 else P.d0).map
    fun x idx => x (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

private theorem blockProdDist_apply_toReal {n m : ℕ} {g : PartialBoolFun m} (P : DistPair g)
    (y : Cslib.BitString n) (x : Cslib.BitString (n * m)) :
    (blockProdDist P y x).toReal =
      ∏ i : Fin n, ((if y i then P.d1 else P.d0) (fun j => x (finProdFinEquiv (i, j)))).toReal := by
  unfold blockProdDist
  rw [PMF.map_apply]
  let x' : Fin n → Cslib.BitString m := fun i j => x (finProdFinEquiv (i, j))
  rw [tsum_eq_single x']
  · have hx : x = fun idx => x' (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by
      funext idx
      change x idx = x (finProdFinEquiv (finProdFinEquiv.symm idx))
      rw [finProdFinEquiv.apply_symm_apply]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hx), Cslib.Probability.PMF.pi_apply,
      ENNReal.toReal_prod]
  · intro w hw
    refine ite_eq_right fun h => hw ?_
    funext i j
    have := congrFun h (finProdFinEquiv (i, j))
    simpa [x'] using this.symm

private theorem blockProdDist_compose_val {n m : ℕ} {f : PartialBoolFun n} {g : PartialBoolFun m}
    (P : DistPair g) (y : Cslib.BitString n) (x : Cslib.BitString (n * m))
    (hx : x ∈ (blockProdDist P y).support) :
    composePartial f g x = f y := by
  classical
  have hpos : (blockProdDist P y x).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hx) (PMF.apply_ne_top _ _)).ne'
  rw [blockProdDist_apply_toReal] at hpos
  have hg : ∀ i : Fin n, g (fun j => x (finProdFinEquiv (i, j))) = some (y i) := by
    intro i
    have hi : ((if y i then P.d1 else P.d0) (fun j => x (finProdFinEquiv (i, j)))).toReal ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hpos i (Finset.mem_univ _)
    have hsupp : (fun j => x (finProdFinEquiv (i, j))) ∈ (if y i then P.d1 else P.d0).support := by
      rw [PMF.mem_support_iff]; intro h0; exact hi (by simp [h0])
    cases hy : y i
    · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hsupp
      exact P.supp_d0 _ hsupp
    · simp only [hy, ↓reduceIte] at hsupp
      exact P.supp_d1 _ hsupp
  rw [composePartial_eq]
  have hsome : ∀ i : Fin n, (g (fun j => x (finProdFinEquiv (i, j)))).isSome := fun i => by
    simp [hg i]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hsome)]
  congr 1; funext i; simp [hg i]

/-- Product distribution on the complement blocks `i ∉ B`. -/
private noncomputable def outsideDist {n m : ℕ} {g : PartialBoolFun m} (P : DistPair g)
    (B : Cslib.QueryComplexity.Block n) (y : Cslib.BitString n) :
    PMF ({i : Fin n // i ∉ B} → Cslib.BitString m) :=
  Cslib.Probability.PMF.pi fun i : {i : Fin n // i ∉ B} => if y i.1 then P.d1 else P.d0

/-- Marginal factorization: averaging `acceptProb (fixOutsideBlock B eB y u t)` over
`u ∼ outsideDist P B y` equals the acceptance probability of `t` under `blockProdDist P y`
(for `pairProd P.d0 P.d1`) or `blockProdDist P (flipBlock B y)` (for `pairProd P.d1 P.d0`). -/
private theorem sum_outsideDist_acceptProb_eq {n m : ℕ} {g : PartialBoolFun m} (P : DistPair g)
    (B : Cslib.QueryComplexity.Block n) (eB : Fin B.card ≃ B)
    (y : Cslib.BitString n) (flipped : Bool)
    (t : Cslib.DecisionTree (Fin (n * m)) Bool) :
    (∑ u : {i : Fin n // i ∉ B} → Cslib.BitString m,
        (outsideDist P B y u).toReal *
          acceptProb (fixOutsideBlock B eB y u t)
            (if flipped then pairProd P.d1 P.d0 B.card else pairProd P.d0 P.d1 B.card)) =
      ∑ x : Cslib.BitString (n * m),
        (blockProdDist P (if flipped then Cslib.BitString.flipBlock B y else y) x).toReal *
          if t.eval x = true then 1 else 0 := by
  classical
  -- Decompose `z : Fin B.card × Bool × Fin m → Bool` into the used slot `a` (`y i`) and the
  -- unused slot `b` (`!y i`).
  let eZ : (Fin B.card × Bool × Fin m → Bool) ≃
      (Fin B.card × Fin m → Bool) × (Fin B.card × Fin m → Bool) :=
    { toFun := fun z =>
        (fun p => z (p.1, y (eB p.1).1, p.2), fun p => z (p.1, !y (eB p.1).1, p.2))
      invFun := fun ab p =>
        if p.2.1 = y (eB p.1).1 then ab.1 (p.1, p.2.2) else ab.2 (p.1, p.2.2)
      left_inv := fun z => by
        funext ⟨r, b, j⟩
        by_cases h : b = y (eB r).1
        · subst h; simp
        · have hb : b = !y (eB r).1 := by cases hy : y (eB r).1 <;> cases b <;> simp_all
          subst hb; simp [h]
      right_inv := fun ⟨a, b⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨r, j⟩; simp
        · funext ⟨r, j⟩; simp }
  let dA := if flipped then P.d1 else P.d0
  let dB := if flipped then P.d0 else P.d1
  have hpair_eq : (if flipped then pairProd P.d1 P.d0 B.card else pairProd P.d0 P.d1 B.card) =
      pairProd dA dB B.card := by cases flipped <;> rfl
  rw [hpair_eq]
  -- Simplify each inner `acceptProb` by integrating out the unused slot `b`.
  have hinner (u : {i : Fin n // i ∉ B} → Cslib.BitString m) :
      acceptProb (fixOutsideBlock B eB y u t) (pairProd dA dB B.card) =
        ∑ a : Fin B.card × Fin m → Bool,
          (∏ r : Fin B.card, ((if y (eB r).1 then dB else dA) (fun j => a (r, j))).toReal) *
            if t.eval (combineBlockInput B eB y u (eZ.symm (a, fun _ => false))) = true
            then 1 else 0 := by
    rw [acceptProb_eq_sum]
    rw [← Equiv.sum_comp eZ.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have heval_indep (b : Fin B.card × Fin m → Bool) :
        (fixOutsideBlock B eB y u t).eval (eZ.symm (a, b)) =
          t.eval (combineBlockInput B eB y u (eZ.symm (a, fun _ => false))) := by
      rw [eval_fixOutsideBlock]
      congr 1; funext idx
      simp only [combineBlockInput]
      split_ifs with hmem
      · simp [eZ]
      · rfl
    have hprob (b : Fin B.card × Fin m → Bool) :
        (pairProd dA dB B.card (eZ.symm (a, b))).toReal =
          (∏ r : Fin B.card, ((if y (eB r).1 then dB else dA) (fun j => a (r, j))).toReal) *
          (∏ r : Fin B.card, ((if y (eB r).1 then dA else dB) (fun j => b (r, j))).toReal) := by
      rw [pairProd_apply_toReal, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Fintype.prod_bool]
      cases hy : y (eB r).1 <;> simp [eZ, hy, mul_comm]
    simp_rw [heval_indep, hprob, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_mul]
    have hsum1 : ∑ b : Fin B.card × Fin m → Bool,
        ∏ r : Fin B.card, ((if y (eB r).1 then dA else dB) (fun j => b (r, j))).toReal = 1 := by
      let eCur : (Fin B.card → Cslib.BitString m) ≃ (Fin B.card × Fin m → Bool) :=
        (Equiv.curry _ _ _).symm
      have hrew : ∀ y0 : Fin B.card → Cslib.BitString m,
          (∏ r : Fin B.card,
            ((if y (eB r).1 then dA else dB) (fun j => eCur y0 (r, j))).toReal) =
          ∏ r : Fin B.card, ((if y (eB r).1 then dA else dB) (y0 r)).toReal := fun _ => rfl
      rw [← Equiv.sum_comp eCur]
      simp_rw [hrew]
      have hps := Fintype.prod_sum
        (fun (r : Fin B.card) (v : Cslib.BitString m) =>
          ((if y (eB r).1 then dA else dB) v).toReal)
      rw [← hps]
      refine Finset.prod_eq_one fun r _ => ?_
      exact Cslib.Probability.PMF.sum_toReal (if y (eB r).1 then dA else dB)
    rw [hsum1, one_mul]
  simp_rw [hinner, Finset.mul_sum]
  -- Biject `(u, a)` with `x : Cslib.BitString (n * m)`.
  let eX : ({i : Fin n // i ∉ B} → Cslib.BitString m) × (Fin B.card × Fin m → Bool) ≃
      Cslib.BitString (n * m) :=
    { toFun := fun ua => combineBlockInput B eB y ua.1 (eZ.symm (ua.2, fun _ => false))
      invFun := fun x =>
        (fun i j => x (finProdFinEquiv (i.1, j)),
         fun p => x (finProdFinEquiv ((eB p.1).1, p.2)))
      left_inv := fun ⟨u, a⟩ => by
        refine Prod.ext ?_ ?_
        · funext ⟨i, hi⟩ j
          simp [combineBlockInput, hi]
        · funext ⟨r, j⟩
          have hmem : (eB r).1 ∈ B := (eB r).2
          simp [combineBlockInput, hmem, eZ]
      right_inv := fun x => by
        funext idx
        simp only [combineBlockInput]
        by_cases hmem : (finProdFinEquiv.symm idx).1 ∈ B
        · simp only [hmem, ↓reduceDIte, eZ, Equiv.coe_fn_symm_mk, ↓reduceIte,
            Equiv.apply_symm_apply]
          exact congrArg x (finProdFinEquiv.apply_symm_apply idx)
        · simp only [hmem, ↓reduceDIte]
          exact congrArg x (finProdFinEquiv.apply_symm_apply idx) }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eX]
  refine Finset.sum_congr rfl fun ⟨u, a⟩ _ => ?_
  rw [← mul_assoc]
  congr 1
  -- Match the product weights on `B` and `Bᶜ`.
  rw [blockProdDist_apply_toReal]
  have hdisj : Disjoint B (Finset.univ \ B) := Finset.disjoint_sdiff
  have hunion : B ∪ (Finset.univ \ B) = Finset.univ :=
    Finset.union_sdiff_of_subset (Finset.subset_univ _)
  rw [← hunion, Finset.prod_union hdisj, mul_comm]
  congr 1
  · -- Inside `B`: compare `eB` image.
    rw [← Finset.prod_coe_sort B, ← Equiv.prod_comp eB]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hmem : (eB r).1 ∈ B := (eB r).2
    have hfun : (fun j => eX (u, a) (finProdFinEquiv ((eB r).1, j))) = fun j => a (r, j) := by
      funext j; simp [eX, combineBlockInput, hmem, eZ]
    rw [hfun]
    cases flipped <;> cases hy : y (eB r).1 <;>
      simp [dA, dB, Cslib.BitString.flipBlock, hmem, hy]
  · -- Outside `B`.
    unfold outsideDist
    rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    let eOut : {i : Fin n // i ∉ B} ≃ {i : Fin n // i ∈ Finset.univ \ B} :=
      { toFun := fun i => ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        invFun := fun i => ⟨i.1, (Finset.mem_sdiff.mp i.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← Finset.prod_coe_sort (Finset.univ \ B), ← Equiv.prod_comp eOut]
    refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
    have hfun : (fun j => eX (u, a) (finProdFinEquiv (i, j))) = u ⟨i, hi⟩ := by
      funext j; simp [eX, combineBlockInput, hi]
    simp only [eOut, Equiv.coe_fn_mk]
    rw [hfun]
    cases flipped <;> simp [Cslib.BitString.flipBlock, hi]

/-! ## Theorem 1.6: Randomized Composition Theorem (`R(f ∘ g) ≥ Ω(fbs(f) · R(g))`) -/

/-- Helper lemma: `fbs(f) * biCorr_{1/3}(g) ≤ 5 * R_{1/5}(f ∘ g)` whenever `f` has a `0`-input
achieving `fbs(f)`. -/
private theorem fbs_mul_biCorr_le_five_mul_one_fifth_of_false {n m : ℕ}
    (f : PartialBoolFun n) (g : PartialBoolFun m)
    (yStar : Cslib.BitString n) (hyStar : fbsAt f yStar = fbs f)
    (hfy : f yStar = some false) (hfbs_pos : 0 < fbs f) :
    fbs f * (biCorrComplexity (1 / 3 : ℝ) g : ℝ) ≤
      5 * (partialRandomizedComplexity ((1 : ℝ≥0) / 5) (composePartial f g) : ℝ) := by
  classical
  let q := partialRandomizedComplexity ((1 : ℝ≥0) / 5) (composePartial f g)
  -- Obtain a randomized decision tree `μ` solving `f ∘ g` with error `≤ 1/5` and depth `≤ q`.
  let C := Cslib.DecisionTree.randomizedCost (Fin (n * m)) Bool
  let A : Set (Cslib.BitString (n * m)) := {x | (composePartial f g x).isSome}
  have hec_le : C.ecomplexity (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ)
      (fun x b => composePartial f g x = some b) A ≤ q := by
    dsimp only [q, C, A]
    rw [partialRandomizedComplexity_eq_toNat]
    have hfin := ne_top_of_le_ne_top (ENat.natCast_ne_top (n * m))
      (ecomplexity_partial_le_n ((1 : ℝ≥0) / 5) (composePartial f g))
    exact le_of_eq (ENat.natCast_toNat hfin).symm
  obtain ⟨μ, hsol, hcost⟩ := Cslib.RandomizedCost.ecomplexity_le_iff.mp hec_le
  have hdepth_supp : ∀ t ∈ μ.support, t.depth ≤ q := fun t ht => by
    exact_mod_cast (Cslib.Probability.PMF.le_maxCost ht).trans hcost
  -- Helper: `Summable` for any bounded function against `(μ t).toReal`, and `tsum = 1`.
  have hsum_mu : Summable (fun t => (μ t).toReal) :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have htsum_mu : ∑' t, (μ t).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun t => PMF.apply_ne_top μ t), μ.tsum_coe, ENNReal.toReal_one]
  have hsumm_bdd (F : Cslib.DecisionTree (Fin (n * m)) Bool → ℝ) (M : ℝ) (hM : 0 ≤ M)
      (hnn : ∀ t, 0 ≤ F t) (hbdd : ∀ t ∈ μ.support, F t ≤ M) :
      Summable (fun t => (μ t).toReal * F t) := by
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg ENNReal.toReal_nonneg (hnn t))
      (fun t => ?_) (hsum_mu.mul_right M)
    by_cases ht : t ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (hbdd t ht) ENNReal.toReal_nonneg
    · simp [(PMF.apply_eq_zero_iff _ _).mpr ht]
  -- Prove `biCorrComplexityAt (1/3) P ≤ floor (5 * q / fbs f)` for every `P : DistPair g`.
  have hbound_P (P : DistPair g) :
      (biCorrComplexityAt (1 / 3 : ℝ) P : ℝ) ≤ 5 * (q : ℝ) / fbs f := by
    -- Expected error of `μ` on any `D_z` where `f z = some b` is `≤ 1/5`.
    have herr_Dz (z : Cslib.BitString n) (b : Bool) (hfz : f z = some b) :
        ∑' t, (μ t).toReal *
          (∑ x : Cslib.BitString (n * m), (blockProdDist P z x).toReal *
            if t.eval x = b then 0 else 1) ≤ 1 / 5 := by
      have hsumm_x (x : Cslib.BitString (n * m)) :
          Summable (fun t => (μ t).toReal *
            ((blockProdDist P z x).toReal * if t.eval x = b then 0 else 1)) := by
        refine hsumm_bdd _ 1 zero_le_one (fun t => mul_nonneg ENNReal.toReal_nonneg
          (by split_ifs <;> norm_num)) (fun t _ => ?_)
        have hle1 : (blockProdDist P z x).toReal ≤ 1 := by
          have := PMF.coe_le_one (blockProdDist P z) x
          exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).mpr this
        split_ifs <;> linarith [ENNReal.toReal_nonneg (a := blockProdDist P z x)]
      have hswap : (∑' t, (μ t).toReal *
            (∑ x : Cslib.BitString (n * m), (blockProdDist P z x).toReal *
              if t.eval x = b then 0 else 1)) =
          ∑ x : Cslib.BitString (n * m), (blockProdDist P z x).toReal *
            ∑' t, (μ t).toReal * if t.eval x = b then 0 else 1 := by
        have hrew : (fun t => (μ t).toReal *
            (∑ x : Cslib.BitString (n * m), (blockProdDist P z x).toReal *
              if t.eval x = b then 0 else 1)) =
            fun t => ∑ x : Cslib.BitString (n * m),
              (μ t).toReal * ((blockProdDist P z x).toReal * if t.eval x = b then 0 else 1) := by
          funext t; rw [Finset.mul_sum]
        rw [hrew, Summable.tsum_finsetSum (fun x _ => hsumm_x x)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← tsum_mul_left]
        congr 1; funext t; ring
      rw [hswap]
      calc ∑ x : Cslib.BitString (n * m), (blockProdDist P z x).toReal *
            (∑' t, (μ t).toReal * if t.eval x = b then 0 else 1)
          ≤ ∑ x : Cslib.BitString (n * m), (blockProdDist P z x).toReal * (1 / 5 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : x ∈ (blockProdDist P z).support
            · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              have hcomp := blockProdDist_compose_val (f := f) P z x hx
              have hdom : x ∈ A := by simp [A, hcomp, hfz]
              have h1 := hsol x hdom
              have h15 : (((1 : ℝ≥0) / 5 : ℝ≥0) : ℝ) = 1 / 5 := by push_cast; norm_num
              rw [h15] at h1
              have htsum_eq : (∑' t, (μ t).toReal * if t.eval x = b then 0 else 1) =
                  (μ.toOuterMeasure {t | ¬ composePartial f g x = some (C.eval t x)}).toReal := by
                rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq (fun t => by
                  by_cases h : t ∈ {t | ¬ composePartial f g x = some (C.eval t x)}
                  · simp [h, PMF.apply_ne_top]
                  · simp [h])]
                congr 1; funext t
                rw [hcomp, hfz]
                by_cases he : t.eval x = b
                · simp [C, Cslib.DecisionTree.randomizedCost, he]
                · simp [C, Cslib.DecisionTree.randomizedCost, he, Ne.symm he]
              rw [htsum_eq]
              exact h1
            · simp [(PMF.apply_eq_zero_iff _ _).mpr hx]
        _ = 1 / 5 := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    -- Expected query count to block `i` under `t ∼ μ, x ∼ D_{yStar}`.
    let qBlock (i : Fin n) : ℝ :=
      ∑' t, (μ t).toReal *
        ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
          (blockQueryCount {i} t x : ℝ)
    have hsumm_q (i : Fin n) : Summable (fun t => (μ t).toReal *
        ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
          (blockQueryCount {i} t x : ℝ)) := by
      refine hsumm_bdd _ (q : ℝ) (Nat.cast_nonneg q)
        (fun t => Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
        (fun t ht => ?_)
      calc ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
            (blockQueryCount {i} t x : ℝ)
          ≤ ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal * (q : ℝ) := by
            refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have hle1 : blockQueryCount {i} t x ≤ ∑ j : Fin n, blockQueryCount {j} t x :=
              Finset.single_le_sum (f := fun j => blockQueryCount {j} t x)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have hle2 := (hle1.trans (sum_blockQueryCount_le_depth t x)).trans (hdepth_supp t ht)
            exact_mod_cast hle2
        _ = (q : ℝ) := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    have hq_nn (i : Fin n) : 0 ≤ qBlock i :=
      tsum_nonneg fun t => mul_nonneg ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
    have hsum_q_le : ∑ i : Fin n, qBlock i ≤ (q : ℝ) := by
      rw [← Summable.tsum_finsetSum (fun i _ => hsumm_q i)]
      have hpoint (t : Cslib.DecisionTree (Fin (n * m)) Bool) :
          (∑ i : Fin n, (μ t).toReal *
            ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
              (blockQueryCount {i} t x : ℝ)) ≤ (μ t).toReal * (t.depth : ℝ) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        rw [Finset.sum_comm]
        calc ∑ x : Cslib.BitString (n * m), ∑ i : Fin n,
              (blockProdDist P yStar x).toReal * (blockQueryCount {i} t x : ℝ)
            ≤ ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal * (t.depth : ℝ) := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              exact_mod_cast sum_blockQueryCount_le_depth t x
          _ = (t.depth : ℝ) := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      have hsumm_lhs : Summable (fun t => ∑ i : Fin n, (μ t).toReal *
          ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
            (blockQueryCount {i} t x : ℝ)) :=
        summable_sum fun i _ => hsumm_q i
      have hsumm_rhs : Summable (fun t => (μ t).toReal * (q : ℝ)) := hsum_mu.mul_right (q : ℝ)
      have hle_t (t : Cslib.DecisionTree (Fin (n * m)) Bool) :
          (∑ i : Fin n, (μ t).toReal *
            ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
              (blockQueryCount {i} t x : ℝ)) ≤ (μ t).toReal * (q : ℝ) := by
        by_cases ht : t ∈ μ.support
        · exact (hpoint t).trans (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (hdepth_supp t ht)) ENNReal.toReal_nonneg)
        · simp [(PMF.apply_eq_zero_iff _ _).mpr ht]
      calc (∑' t, ∑ i : Fin n, (μ t).toReal *
            ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
              (blockQueryCount {i} t x : ℝ))
          ≤ ∑' t, (μ t).toReal * (q : ℝ) := hsumm_lhs.tsum_le_tsum hle_t hsumm_rhs
        _ = (q : ℝ) := by rw [tsum_mul_right, htsum_mu, one_mul]
    -- Pick optimal weighting `w*` at `yStar` and extract a rarely queried sensitive block `B₁`.
    obtain ⟨wStar, hwStar, hwStar_sum⟩ := exists_isFbsWeighting_eq_fbsAt f yStar
    rw [hyStar] at hwStar_sum
    have hweighted_le :
        ∑ B : Cslib.QueryComplexity.Block n, wStar B * (∑ i ∈ B, qBlock i) ≤ (q : ℝ) := by
      have hswap : ∑ B : Cslib.QueryComplexity.Block n, wStar B * (∑ i ∈ B, qBlock i) =
          ∑ i : Fin n, qBlock i *
            ∑ B ∈ Finset.univ.filter (fun B : Cslib.QueryComplexity.Block n => i ∈ B), wStar B := by
        have h1 : ∀ B : Cslib.QueryComplexity.Block n, wStar B * (∑ i ∈ B, qBlock i) =
            ∑ i : Fin n, if i ∈ B then wStar B * qBlock i else 0 := fun B => by
          rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
      rw [hswap]
      calc ∑ i : Fin n, qBlock i *
              ∑ B ∈ Finset.univ.filter (fun B : Cslib.QueryComplexity.Block n => i ∈ B), wStar B
          ≤ ∑ i : Fin n, qBlock i * 1 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hwStar.2.2 i) (hq_nn i)
        _ = ∑ i : Fin n, qBlock i := by simp
        _ ≤ (q : ℝ) := hsum_q_le
    have hex_B1 : ∃ B₁ : Cslib.QueryComplexity.Block n,
        0 < wStar B₁ ∧ ∑ i ∈ B₁, qBlock i ≤ (q : ℝ) / fbs f := by
      by_contra hnone
      push Not at hnone
      have hpos_B : ∃ B : Cslib.QueryComplexity.Block n, 0 < wStar B := by
        by_contra hall
        push Not at hall
        have h0 : ∑ B : Cslib.QueryComplexity.Block n, wStar B = 0 :=
          Finset.sum_eq_zero fun B _ => le_antisymm (hall B) (hwStar.1 B)
        linarith
      obtain ⟨B₀, hB₀⟩ := hpos_B
      have hlt : ∑ B : Cslib.QueryComplexity.Block n, wStar B * ((q : ℝ) / fbs f) <
          ∑ B : Cslib.QueryComplexity.Block n, wStar B * (∑ i ∈ B, qBlock i) := by
        refine Finset.sum_lt_sum (fun B _ => ?_) ⟨B₀, Finset.mem_univ _,
          mul_lt_mul_of_pos_left (hnone B₀ hB₀) hB₀⟩
        by_cases hB : 0 < wStar B
        · exact mul_le_mul_of_nonneg_left (hnone B hB).le hB.le
        · have h0 : wStar B = 0 := le_antisymm (not_lt.mp hB) (hwStar.1 B)
          simp [h0]
      rw [← Finset.sum_mul, hwStar_sum, mul_div_cancel₀ _ hfbs_pos.ne'] at hlt
      linarith
    obtain ⟨B₁, hwB1_pos, hqB1_le⟩ := hex_B1
    have hB1_sens : IsPartialSensitiveBlock f yStar B₁ := by
      by_contra hns
      have := hwStar.2.1 B₁ hns
      linarith
    have hB1_ne : B₁.Nonempty := nonempty_of_isPartialSensitiveBlock hB1_sens
    have hB1_card_pos : 1 ≤ B₁.card := Finset.card_pos.mpr hB1_ne
    have hfyB1 : f (Cslib.BitString.flipBlock B₁ yStar) = some true := by
      rcases hB1_sens with ⟨b, h1, h2⟩
      rw [hfy] at h1
      have hb : b = false := Option.some.inj h1.symm
      simpa [hb] using h2
    -- Set truncation budget `L := Nat.floor (5 * (q / fbs f))`.
    let L : ℕ := Nat.floor (5 * ((q : ℝ) / fbs f))
    have hL_le : (L : ℝ) ≤ 5 * (q : ℝ) / fbs f := by
      have h1 := Nat.floor_le (by positivity : (0 : ℝ) ≤ 5 * ((q : ℝ) / fbs f))
      have hmul : 5 * ((q : ℝ) / fbs f) = 5 * (q : ℝ) / fbs f := by ring
      dsimp [L]; linarith
    have hL_gt : 5 * (∑ i ∈ B₁, qBlock i) < (L : ℝ) + 1 := by
      have h1 := Nat.lt_floor_add_one (5 * ((q : ℝ) / fbs f))
      dsimp [L]; linarith
    -- Show `E_{t ∼ μ}[Pr_{D_{yStar}}[trunc t = true] + Pr_{D_{yStar^{B₁}}}[trunc t = false]] ≤
    -- 3/5`.
    have herr_tr_false :
        ∑' t, (μ t).toReal *
          (∑ x : Cslib.BitString (n * m),
            (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
              if (truncateBlock B₁ L t).eval x = true then 0 else 1) ≤ 1 / 5 := by
      have hle_t (t : Cslib.DecisionTree (Fin (n * m)) Bool) :
          (μ t).toReal *
            (∑ x : Cslib.BitString (n * m),
              (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
                if (truncateBlock B₁ L t).eval x = true then 0 else 1) ≤
          (μ t).toReal *
            (∑ x : Cslib.BitString (n * m),
              (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
                if t.eval x = true then 0 else 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
        cases htr : (truncateBlock B₁ L t).eval x
        · have ht := eval_eq_false_of_truncateBlock_eq_false B₁ L t x htr
          simp [ht]
        · simp only [↓reduceIte]; split_ifs <;> norm_num
      have hsumm1 := hsumm_bdd (fun t => ∑ x : Cslib.BitString (n * m),
          (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
            if (truncateBlock B₁ L t).eval x = true then 0 else 1) 1 zero_le_one
        (fun _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
        (fun _ _ => by
          calc _ ≤ ∑ x : Cslib.BitString (n * m),
                  (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal * 1 :=
                Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                  ENNReal.toReal_nonneg
            _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal])
      have hsumm2 := hsumm_bdd (fun t => ∑ x : Cslib.BitString (n * m),
          (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
            if t.eval x = true then 0 else 1) 1 zero_le_one
        (fun _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
        (fun _ _ => by
          calc _ ≤ ∑ x : Cslib.BitString (n * m),
                  (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal * 1 :=
                Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                  ENNReal.toReal_nonneg
            _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal])
      exact (hsumm1.tsum_le_tsum hle_t hsumm2).trans
        (herr_Dz (Cslib.BitString.flipBlock B₁ yStar) true hfyB1)
    have herr_tr_true :
        ∑' t, (μ t).toReal *
          (∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
            if (truncateBlock B₁ L t).eval x = true then 1 else 0) ≤ 2 / 5 := by
      have hmarkov :
          ((L : ℝ) + 1) * ∑' t, (μ t).toReal *
            (∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
              if L < blockQueryCount B₁ t x then 1 else 0) ≤ ∑ i ∈ B₁, qBlock i := by
        rw [← tsum_mul_left, ← Summable.tsum_finsetSum (fun i _ => hsumm_q i)]
        have hsumm_lhs : Summable (fun t => ((L : ℝ) + 1) * ((μ t).toReal *
            ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
              if L < blockQueryCount B₁ t x then 1 else 0)) :=
          (hsumm_bdd _ 1 zero_le_one
            (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
              (by split_ifs <;> norm_num))
            (fun _ _ => by
              calc _ ≤ ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal * 1 :=
                    Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
                      (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
                _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal])).mul_left _
        have hsumm_rhs : Summable (fun t => ∑ i ∈ B₁, (μ t).toReal *
            ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
              (blockQueryCount {i} t x : ℝ)) :=
          summable_sum fun i _ => hsumm_q i
        refine hsumm_lhs.tsum_le_tsum (fun t => ?_) hsumm_rhs
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hrew : ((L : ℝ) + 1) * ((μ t).toReal *
            ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
              if L < blockQueryCount B₁ t x then 1 else 0) =
            (μ t).toReal * ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
              if L < blockQueryCount B₁ t x then ((L : ℝ) + 1) else 0 := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) ENNReal.toReal_nonneg
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hsum_eq : ∑ i ∈ B₁, (blockQueryCount {i} t x : ℝ) = (blockQueryCount B₁ t x : ℝ) := by
          rw [blockQueryCount_eq_sum B₁ t x]; push_cast; rfl
        rw [hsum_eq]
        split_ifs with hlt
        · exact_mod_cast hlt
        · exact Nat.cast_nonneg _
      have hprob_over : ∑' t, (μ t).toReal *
          (∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
            if L < blockQueryCount B₁ t x then 1 else 0) ≤ 1 / 5 := by
        have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
        nlinarith
      have hsumm_tr := hsumm_bdd (fun t => ∑ x : Cslib.BitString (n * m),
          (blockProdDist P yStar x).toReal *
            if (truncateBlock B₁ L t).eval x = true then 1 else 0) 1 zero_le_one
        (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (by split_ifs <;> norm_num))
        (fun _ _ => by
          calc _ ≤ ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal * 1 :=
                Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                  ENNReal.toReal_nonneg
            _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal])
      have hsumm_ev := hsumm_bdd (fun t => ∑ x : Cslib.BitString (n * m),
          (blockProdDist P yStar x).toReal * if t.eval x = false then 0 else 1) 1 zero_le_one
        (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (by split_ifs <;> norm_num))
        (fun _ _ => by
          calc _ ≤ ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal * 1 :=
                Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                  ENNReal.toReal_nonneg
            _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal])
      have hsumm_ov := hsumm_bdd (fun t => ∑ x : Cslib.BitString (n * m),
          (blockProdDist P yStar x).toReal * if L < blockQueryCount B₁ t x then 1 else 0)
        1 zero_le_one
        (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (by split_ifs <;> norm_num))
        (fun _ _ => by
          calc _ ≤ ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal * 1 :=
                Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                  ENNReal.toReal_nonneg
            _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal])
      have hub_t (t : Cslib.DecisionTree (Fin (n * m)) Bool) :
          (μ t).toReal * (∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
            if (truncateBlock B₁ L t).eval x = true then 1 else 0) ≤
          (μ t).toReal * (∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
            if t.eval x = false then 0 else 1) +
          (μ t).toReal * (∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
            if L < blockQueryCount B₁ t x then 1 else 0) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) ENNReal.toReal_nonneg
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases htr : (truncateBlock B₁ L t).eval x = true
        · rcases eval_truncateBlock_eq_true_imp B₁ L t x htr with ht | hq
          · simp [htr, ht]
            split_ifs <;> norm_num
          · simp [htr, hq]
            split_ifs <;> norm_num
        · simp [htr]
          split_ifs <;> norm_num
      have htot := hsumm_tr.tsum_le_tsum hub_t (hsumm_ev.add hsumm_ov)
      rw [hsumm_ev.tsum_add hsumm_ov] at htot
      linarith [herr_Dz yStar false hfy]
    -- Average over `t ∼ μ` and `u ∼ outsideDist P B₁ yStar` to obtain a deterministic
    -- `B₁.card`-bi-correlated tree of depth `≤ L` with distinguishing error `≤ 3/10 ≤ 1/3`.
    let eB : Fin B₁.card ≃ B₁ := B₁.equivFin.symm
    let errTree (t : Cslib.DecisionTree (Fin (n * m)) Bool) : ℝ :=
      ∑ u : {i : Fin n // i ∉ B₁} → Cslib.BitString m,
        (outsideDist P B₁ yStar u).toReal *
          distinguishError (fixOutsideBlock B₁ eB yStar u (truncateBlock B₁ L t))
            (pairProd P.d0 P.d1 B₁.card) (pairProd P.d1 P.d0 B₁.card)
    have herrTree_eq (t : Cslib.DecisionTree (Fin (n * m)) Bool) :
        errTree t =
          ((∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
              if (truncateBlock B₁ L t).eval x = true then 1 else 0) +
           (∑ x : Cslib.BitString (n * m),
              (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
                if (truncateBlock B₁ L t).eval x = true then 0 else 1)) / 2 := by
      have h0 := sum_outsideDist_acceptProb_eq P B₁ eB yStar false (truncateBlock B₁ L t)
      have h1 := sum_outsideDist_acceptProb_eq P B₁ eB yStar true (truncateBlock B₁ L t)
      simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
      have hrej : (∑ x : Cslib.BitString (n * m),
            (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
              if (truncateBlock B₁ L t).eval x = true then 0 else 1) =
          1 - ∑ x : Cslib.BitString (n * m),
            (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
              if (truncateBlock B₁ L t).eval x = true then 1 else 0 := by
        have hadd : (∑ x : Cslib.BitString (n * m),
              (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
                if (truncateBlock B₁ L t).eval x = true then 0 else 1) +
            (∑ x : Cslib.BitString (n * m),
              (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
                if (truncateBlock B₁ L t).eval x = true then 1 else 0) = 1 := by
          rw [← Finset.sum_add_distrib]
          have : ∀ x : Cslib.BitString (n * m),
              (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
                (if (truncateBlock B₁ L t).eval x = true then 0 else 1) +
              (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
                (if (truncateBlock B₁ L t).eval x = true then 1 else 0) =
              (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal := fun x => by
            split_ifs <;> ring
          simp_rw [this]
          exact Cslib.Probability.PMF.sum_toReal _
        linarith
      rw [hrej, ← h0, ← h1]
      dsimp [errTree]
      simp_rw [distinguishError_eq]
      have hsum1 := Cslib.Probability.PMF.sum_toReal (outsideDist P B₁ yStar)
      have hrew : (∑ u : {i : Fin n // i ∉ B₁} → Cslib.BitString m,
            (outsideDist P B₁ yStar u).toReal *
              ((acceptProb (fixOutsideBlock B₁ eB yStar u (truncateBlock B₁ L t))
                  (pairProd P.d0 P.d1 B₁.card) +
                (1 - acceptProb (fixOutsideBlock B₁ eB yStar u (truncateBlock B₁ L t))
                  (pairProd P.d1 P.d0 B₁.card))) / 2)) =
          ((∑ u, (outsideDist P B₁ yStar u).toReal *
              acceptProb (fixOutsideBlock B₁ eB yStar u (truncateBlock B₁ L t))
                (pairProd P.d0 P.d1 B₁.card)) +
           ((∑ u, (outsideDist P B₁ yStar u).toReal) -
            (∑ u, (outsideDist P B₁ yStar u).toReal *
              acceptProb (fixOutsideBlock B₁ eB yStar u (truncateBlock B₁ L t))
                (pairProd P.d1 P.d0 B₁.card)))) / 2 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hrew, hsum1]
    have hsumm_errTree : Summable (fun t => (μ t).toReal * errTree t) := by
      refine hsumm_bdd errTree 1 zero_le_one
        (fun t => Finset.sum_nonneg fun u _ =>
          mul_nonneg ENNReal.toReal_nonneg (distinguishError_nonneg _ _ _))
        (fun t _ => ?_)
      rw [herrTree_eq]
      have h1 : (∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal *
          if (truncateBlock B₁ L t).eval x = true then 1 else 0) ≤ 1 := by
        calc _ ≤ ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal * 1 :=
              Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                ENNReal.toReal_nonneg
          _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
      have h2 : (∑ x : Cslib.BitString (n * m),
          (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
            if (truncateBlock B₁ L t).eval x = true then 0 else 1) ≤ 1 := by
        calc _ ≤ ∑ x : Cslib.BitString (n * m),
                (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal * 1 :=
              Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                ENNReal.toReal_nonneg
          _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
      linarith
    have htsum_errTree_le : ∑' t, (μ t).toReal * errTree t ≤ 3 / 10 := by
      have hsummA := hsumm_bdd (fun t => ∑ x : Cslib.BitString (n * m),
          (blockProdDist P yStar x).toReal *
            if (truncateBlock B₁ L t).eval x = true then 1 else 0) 1 zero_le_one
        (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (by split_ifs <;> norm_num))
        (fun _ _ => by
          calc _ ≤ ∑ x : Cslib.BitString (n * m), (blockProdDist P yStar x).toReal * 1 :=
                Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                  ENNReal.toReal_nonneg
            _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal])
      have hsummB := hsumm_bdd (fun t => ∑ x : Cslib.BitString (n * m),
          (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
            if (truncateBlock B₁ L t).eval x = true then 0 else 1) 1 zero_le_one
        (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
          (by split_ifs <;> norm_num))
        (fun _ _ => by
          calc _ ≤ ∑ x : Cslib.BitString (n * m),
                  (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal * 1 :=
                Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
                  ENNReal.toReal_nonneg
            _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal])
      have heq_sum : (∑' t, (μ t).toReal * errTree t) =
          ((∑' t, (μ t).toReal * (∑ x : Cslib.BitString (n * m),
              (blockProdDist P yStar x).toReal *
                if (truncateBlock B₁ L t).eval x = true then 1 else 0)) +
           (∑' t, (μ t).toReal * (∑ x : Cslib.BitString (n * m),
              (blockProdDist P (Cslib.BitString.flipBlock B₁ yStar) x).toReal *
                if (truncateBlock B₁ L t).eval x = true then 0 else 1))) / 2 := by
        rw [← hsummA.tsum_add hsummB, ← tsum_div_const]
        congr 1; funext t
        rw [herrTree_eq]; ring
      rw [heq_sum]
      linarith
    -- Pick a deterministic tree `t₀ ∈ μ.support` with `errTree t₀ ≤ 3/10`.
    have hex_t0 : ∃ t₀, errTree t₀ ≤ 3 / 10 := by
      by_contra hnone
      push Not at hnone
      obtain ⟨t₀, ht₀⟩ := μ.support_nonempty
      have ht0_pos : 0 < (μ t₀).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ht₀) (PMF.apply_ne_top _ _)
      have hlt : ∑' t, (μ t).toReal * (3 / 10 : ℝ) < ∑' t, (μ t).toReal * errTree t :=
        (hsum_mu.mul_right (3 / 10 : ℝ)).tsum_lt_tsum (i := t₀)
          (fun t => mul_le_mul_of_nonneg_left (hnone t).le ENNReal.toReal_nonneg)
          (mul_lt_mul_of_pos_left (hnone t₀) ht0_pos) hsumm_errTree
      rw [tsum_mul_right, htsum_mu, one_mul] at hlt
      linarith
    obtain ⟨t₀, ht₀⟩ := hex_t0
    -- Pick a deterministic `u₀` with `distinguishError ≤ 3/10 ≤ 1/3`.
    have hex_u0 : ∃ u₀ : {i : Fin n // i ∉ B₁} → Cslib.BitString m,
        distinguishError (fixOutsideBlock B₁ eB yStar u₀ (truncateBlock B₁ L t₀))
          (pairProd P.d0 P.d1 B₁.card) (pairProd P.d1 P.d0 B₁.card) ≤ 1 / 3 := by
      by_contra hnone
      push Not at hnone
      obtain ⟨u₀, hu₀⟩ := (outsideDist P B₁ yStar).support_nonempty
      have hu0_pos : 0 < (outsideDist P B₁ yStar u₀).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hu₀) (PMF.apply_ne_top _ _)
      have hlt : ∑ u : {i : Fin n // i ∉ B₁} → Cslib.BitString m,
            (outsideDist P B₁ yStar u).toReal * (1 / 3 : ℝ) < errTree t₀ :=
        Finset.sum_lt_sum
          (fun u _ => mul_le_mul_of_nonneg_left (hnone u).le ENNReal.toReal_nonneg)
          ⟨u₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hnone u₀) hu0_pos⟩
      rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul] at hlt
      linarith
    obtain ⟨u₀, hu₀⟩ := hex_u0
    have hbi_le : biCorrComplexityAt (1 / 3 : ℝ) P ≤ L :=
      (biCorrComplexityAt_le_iff (by norm_num) P L).mpr
        ⟨B₁.card, hB1_card_pos, fixOutsideBlock B₁ eB yStar u₀ (truncateBlock B₁ L t₀),
         depth_fixOutsideBlock_truncateBlock_le B₁ eB yStar u₀ L t₀, hu₀⟩
    exact (Nat.cast_le.mpr hbi_le).trans hL_le
  -- Conclude `biCorrComplexity (1/3) g ≤ floor (5 * q / fbs f)`.
  have hbi_all : biCorrComplexity (1 / 3 : ℝ) g ≤ Nat.floor (5 * (q : ℝ) / fbs f) := by
    rw [biCorrComplexity_le_iff (by norm_num)]
    intro P
    exact Nat.le_floor (hbound_P P)
  have hbi_real : (biCorrComplexity (1 / 3 : ℝ) g : ℝ) ≤ 5 * (q : ℝ) / fbs f :=
    (Nat.cast_le.mpr hbi_all).trans (Nat.floor_le (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hbi_real hfbs_pos.le
  rwa [mul_div_cancel₀ _ hfbs_pos.ne'] at hmul

/-- Universal constant `C_comp := corrToRandConst * 144 * 140` in Theorem 1.6. -/
@[expose] def compConst : ℕ := corrToRandConst * 144 * 140

/-- **Theorem 1.6 (Randomized Composition Theorem)**:
For all partial Boolean functions `f : PartialBoolFun n` and `g : PartialBoolFun m`,
`fbs(f) * R_{1/3}(g) ≤ compConst * R_{1/3}(f ∘ g)`. -/
theorem theorem_1_6_randomized_composition {n m : ℕ}
    (f : PartialBoolFun n) (g : PartialBoolFun m) :
    fbs f * (partialRandomizedComplexity ((1 : ℝ≥0) / 3) g : ℝ) ≤
      (compConst : ℝ) * (partialRandomizedComplexity ((1 : ℝ≥0) / 3) (composePartial f g) : ℝ) := by
  rcases eq_or_lt_of_le (fbs_nonneg f) with hfbs0 | hfbs_pos
  · rw [← hfbs0, zero_mul]; positivity
  · obtain ⟨yStar, hyStar⟩ := exists_input_fbsAt_eq_fbs f
    obtain ⟨wStar, hwStar, hwStar_sum⟩ := exists_isFbsWeighting_eq_fbsAt f yStar
    rw [hyStar] at hwStar_sum
    have hex_B : ∃ B : Cslib.QueryComplexity.Block n, 0 < wStar B := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ B : Cslib.QueryComplexity.Block n, wStar B = 0 :=
        Finset.sum_eq_zero fun B _ => le_antisymm (hnone B) (hwStar.1 B)
      linarith
    obtain ⟨B₀, hB₀⟩ := hex_B
    have hsens : IsPartialSensitiveBlock f yStar B₀ := by
      by_contra hns; linarith [hwStar.2.1 B₀ hns]
    rcases hsens with ⟨b₀, hfy, _⟩
    have hbi_bound :
        fbs f * (biCorrComplexity (1 / 3 : ℝ) g : ℝ) ≤
          5 * (partialRandomizedComplexity ((1 : ℝ≥0) / 5) (composePartial f g) : ℝ) := by
      cases b₀ with
      | false =>
        exact fbs_mul_biCorr_le_five_mul_one_fifth_of_false f g yStar hyStar hfy hfbs_pos
      | true =>
        have hfy_neg : negPartial f yStar = some false := by simp [negPartial_apply, hfy]
        have hyStar_neg : fbsAt (negPartial f) yStar = fbs (negPartial f) := by
          rw [fbs_negPartial, fbsAt_negPartial, hyStar]
        have h1 := fbs_mul_biCorr_le_five_mul_one_fifth_of_false (negPartial f) g yStar
          hyStar_neg hfy_neg (by rwa [fbs_negPartial])
        rw [fbs_negPartial, composePartial_negPartial, partialRandomizedComplexity_negPartial] at h1
        exact h1
    have hamp : (partialRandomizedComplexity ((1 : ℝ≥0) / 5) (composePartial f g) : ℝ) ≤
        28 * (partialRandomizedComplexity ((1 : ℝ≥0) / 3) (composePartial f g) : ℝ) := by
      exact_mod_cast partialRandomizedComplexity_one_fifth_le (composePartial f g)
    have hR_le_bi : (partialRandomizedComplexity ((1 : ℝ≥0) / 3) g : ℝ) ≤
        (corrToRandConst * 144 : ℝ) * (biCorrComplexity (1 / 3 : ℝ) g : ℝ) := by
      have h1 := partialRandomizedComplexity_le_mul_corrComplexity g
      have h2 := (lemma_5_1_dist_free g).2
      have h3 : partialRandomizedComplexity ((1 : ℝ≥0) / 3) g ≤
          corrToRandConst * 144 * biCorrComplexity (1 / 3 : ℝ) g := by
        calc partialRandomizedComplexity ((1 : ℝ≥0) / 3) g
            ≤ corrToRandConst * corrComplexity (1 / 3 : ℝ) g := h1
          _ ≤ corrToRandConst * (144 * biCorrComplexity (1 / 3 : ℝ) g) :=
              Nat.mul_le_mul_left corrToRandConst h2
          _ = corrToRandConst * 144 * biCorrComplexity (1 / 3 : ℝ) g := by ring
      exact_mod_cast h3
    calc fbs f * (partialRandomizedComplexity ((1 : ℝ≥0) / 3) g : ℝ)
        ≤ fbs f * ((corrToRandConst * 144 : ℝ) * (biCorrComplexity (1 / 3 : ℝ) g : ℝ)) :=
          mul_le_mul_of_nonneg_left hR_le_bi hfbs_pos.le
      _ = (corrToRandConst * 144 : ℝ) * (fbs f * (biCorrComplexity (1 / 3 : ℝ) g : ℝ)) := by ring
      _ ≤ (corrToRandConst * 144 : ℝ) *
            (5 * (partialRandomizedComplexity ((1 : ℝ≥0) / 5) (composePartial f g) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbi_bound (by positivity)
      _ ≤ (corrToRandConst * 144 : ℝ) *
            (5 * (28 * (partialRandomizedComplexity ((1 : ℝ≥0) / 3) (composePartial f g) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hamp (by norm_num)) (by positivity)
      _ = (compConst : ℝ) *
            (partialRandomizedComplexity ((1 : ℝ≥0) / 3) (composePartial f g) : ℝ) := by
          dsimp [compConst]; push_cast; ring

/-- **Theorem 1.6 (Total Boolean functions)**: Stated directly in terms of
`Cslib.QueryComplexity.randomizedComplexity` and `composeTotal`. -/
theorem theorem_1_6_total {n m : ℕ} (f : Cslib.BooleanFunction n) (g : Cslib.BooleanFunction m) :
    fbs (ofTotal f) * (Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3) g : ℝ) ≤
      (compConst : ℝ) *
        (Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3) (composeTotal f g) : ℝ) := by
  rw [← partialRandomizedComplexity_ofTotal_eq, ← partialRandomizedComplexity_ofTotal_eq,
    ← composePartial_ofTotal]
  exact theorem_1_6_randomized_composition (ofTotal f) (ofTotal g)

/-! ## Conjecture 1.5 (Randomized Composition Conjecture) -/

/-- **Conjecture 1.5 (Randomized Composition Conjecture, open)**:
There exists a universal constant `C > 0` such that for all total Boolean functions `f, g`,
`R_{1/3}(f) * R_{1/3}(g) ≤ C * R_{1/3}(f ∘ g)`. Stated purely as a `Prop` (not an axiom). -/
@[expose] def RandomizedCompositionConjecture : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (n m : ℕ) (f : Cslib.BooleanFunction n) (g : Cslib.BooleanFunction m),
    Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3) f *
      Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3) g ≤
        C * Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3) (composeTotal f g)

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `fbs` and `Theorem 1.6`: `fbs (XOR_3) = 3` and
`3 * R_{1/3}(XOR_3) ≤ compConst * R_{1/3}(XOR_3 ∘ XOR_3)`. -/
theorem witness_fbs_parity_three :
    fbs (ofTotal (Cslib.parity 3)) = 3 ∧
      (3 : ℝ) * (Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3) (Cslib.parity 3) : ℝ) ≤
        (compConst : ℝ) *
          (Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3)
            (composeTotal (Cslib.parity 3) (Cslib.parity 3)) : ℝ) := by
  have hge : (3 : ℝ) ≤ fbs (ofTotal (Cslib.parity 3)) := by
    have h1 := blockSensitivity_le_fbs (Cslib.parity 3)
    rw [Cslib.QueryComplexity.blockSensitivity_parity] at h1
    exact_mod_cast h1
  have hle : fbs (ofTotal (Cslib.parity 3)) ≤ (3 : ℝ) := fbs_le_n _
  have heq : fbs (ofTotal (Cslib.parity 3)) = 3 := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  have h16 := theorem_1_6_total (Cslib.parity 3) (Cslib.parity 3)
  rwa [heq] at h16

/-- Non-vacuity witness for Theorems 1.2, 1.3, and Corollary 1.4 on `XOR_5`:
Shaltiel's distribution pair exists on `XOR_5`, separates `Sel` from `Corr`, and satisfies
both Theorem 1.2 and Corollary 1.4. -/
theorem witness_parity_five :
    ∃ P : DistPair (ofTotal (Cslib.parity 5)),
      corrComplexityAt (1 / 3 : ℝ) P ≤ 40000 ∧
      3 ≤ selComplexityAt (1 / 3 : ℝ) (ofTotal (Cslib.parity 5)) (mix P.d0 P.d1) ∧
      selComplexityAt (1 / 2 - 1 / 200 : ℝ) (ofTotal (Cslib.parity 5)) (mix P.d0 P.d1) ≤ 1 ∧
      corrComplexity (1 / 3 : ℝ) (ofTotal (Cslib.parity 5)) ≤
        Cslib.QueryComplexity.randomizedComplexity ((1 : ℝ≥0) / 3) (Cslib.parity 5) := by
  refine ⟨xorSelectionDist 5 (by decide), corrComplexityAt_xorSelectionDist_le (n := 5) (by decide),
    selComplexityAt_xorSelectionDist_ge (n := 5) (by decide),
    (one_query_xorSelectionDist (n := 5) (by decide)).1,
    (theorem_1_2_total (Cslib.parity 5)).1⟩

end Papers.lipics_icalp_2020_9
