module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacine Al-Najjar, Walid Ben-Ameur, Jeremie
   Leguay, "On the Approximability of Robust Network Design", arXiv:2009.12291,
   https://arxiv.org/abs/2009.12291, DOI: https://doi.org/10.1016/j.tcs.2021.01.026. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12291.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Series-Parallel Gadget `G_γ`: Definitions, Sizes, and Degrees

This module defines the recursive reduction `f_γ` of Section 2 of Al-Najjar, Ben-Ameur, and Leguay
(`arXiv:2009.12291`), mapping an exact-3-SAT formula `φ` (normalized and variable-compacted) to a
binary-encoded dynamic minimum-congestion instance `G_γ(φ)` via an autonomous one-step operator
`stepGadget`, and proves its exact vertex/edge/maximum-degree invariants.

## Main definitions

* `Papers.«arxiv-2009.12291».Compact3CNF`, `Papers.«arxiv-2009.12291».compact3CNFOfCNF`:
  normalized, variable-compacted exact-3-CNF formula with `≥ 2` clauses.
* `Papers.«arxiv-2009.12291».GadgetState`, `Papers.«arxiv-2009.12291».baseGadget`,
  `Papers.«arxiv-2009.12291».stepGadget`, `Papers.«arxiv-2009.12291».iterateGadget`,
  `Papers.«arxiv-2009.12291».gadgetReduction`: recursive homogeneous-cone gadget `G_γ`.

## Main results

* `Papers.«arxiv-2009.12291».iterateGadget_invariants`: structural invariants of `G_γ`.
* `Papers.«arxiv-2009.12291».numVertices_iterateGadget_le`,
  `Papers.«arxiv-2009.12291».maxDegree_iterateGadget_eq`: exact size and maximum degree
  `Δ(G_γ) = m ^ γ` and `|V(G_γ)| / Δ(G_γ) ≤ 3 ^ γ`.
-/

public section

namespace Papers.arxiv_2009_12291

open PaperLib PaperLib.RobustNetwork Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

private theorem list_getD_mem {α : Type*} {l : List α} {i : ℕ} (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

/-! ### 1. Normalized, variable-compacted exact-3-CNF formulas -/

/-- A fixed satisfiable 2-clause exact-3-CNF formula used to normalize empty formulas. -/
def sat2CNF : CNF ℕ :=
  [[(0, true), (0, true), (0, true)], [(0, true), (0, true), (0, true)]]

theorem sat2CNF_eq :
    sat2CNF = [[(0, true), (0, true), (0, true)], [(0, true), (0, true), (0, true)]] := by rfl

@[simp]
theorem sat2CNF_length : sat2CNF.length = 2 := by rfl

/-- Normalize `φ` so that every exact-3-CNF has at least 2 clauses while preserving
satisfiability and unsatisfiability value. -/
def normCNF (φ : CNF ℕ) : CNF ℕ :=
  if φ.length = 0 then sat2CNF else if φ.length = 1 then φ ++ φ else φ

theorem normCNF_eq_ite (φ : CNF ℕ) :
    normCNF φ = if φ.length = 0 then sat2CNF else if φ.length = 1 then φ ++ φ else φ := by rfl

/-- A normalized, variable-compacted exact-3-CNF formula with `numVars` variables (`0 .. r - 1`)
and explicit 3-literal `clauses`. -/
@[ext]
structure Compact3CNF where
  /-- Number of compacted variables `r`. -/
  numVars : ℕ
  /-- List of 3-literal clauses `((v₁, b₁), (v₂, b₂), (v₃, b₃))`. -/
  clauses : List ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool))
  deriving DecidableEq

/-- Binary Turing-machine encoding of `Compact3CNF`. -/
enc_structure encCompact3CNF : Compact3CNF where
  numVars : encUnary,
  clauses : (encList (encPair (encPair encUnary encBool)
    (encPair (encPair encUnary encBool) (encPair encUnary encBool))))

/-- Extract a `Compact3CNF` from an arbitrary `CNF ℕ` by normalizing to `≥ 2` clauses and
compacting variable names to `0 .. vars.length - 1`. -/
@[expose] def compact3CNFOfCNF (φ : CNF ℕ) : Compact3CNF :=
  let ψ := normCNF φ
  let ψc := ψ.compact
  ⟨ψ.vars.length, ψc.map fun c => (c.getD 0 (0, true), c.getD 1 (0, true), c.getD 2 (0, true))⟩

theorem compact3CNFOfCNF_numVars (φ : CNF ℕ) :
    (compact3CNFOfCNF φ).numVars = (normCNF φ).vars.length := by rfl

theorem compact3CNFOfCNF_clauses (φ : CNF ℕ) :
    (compact3CNFOfCNF φ).clauses =
      (normCNF φ).compact.map fun c =>
        (c.getD 0 (0, true), c.getD 1 (0, true), c.getD 2 (0, true)) := by rfl

/-- Evaluate a literal `(v, b)` under `σ : ℕ → Bool`. -/
def evalLit (σ : ℕ → Bool) (l : ℕ × Bool) : Bool :=
  σ l.1 == l.2

@[simp]
theorem evalLit_eq (σ : ℕ → Bool) (l : ℕ × Bool) : evalLit σ l = (σ l.1 == l.2) := by rfl

/-- Evaluate a 3-literal clause under `σ`. -/
def evalClause3 (σ : ℕ → Bool) (cl : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) : Bool :=
  evalLit σ cl.1 || evalLit σ cl.2.1 || evalLit σ cl.2.2

theorem evalClause3_eq (σ : ℕ → Bool) (cl : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    evalClause3 σ cl = (evalLit σ cl.1 || evalLit σ cl.2.1 || evalLit σ cl.2.2) := by rfl

/-- Number of clauses in `F` falsified by `σ`. -/
def Compact3CNF.countUnsat (F : Compact3CNF) (σ : ℕ → Bool) : ℕ :=
  F.clauses.countP fun cl => !evalClause3 σ cl

theorem Compact3CNF.countUnsat_eq (F : Compact3CNF) (σ : ℕ → Bool) :
    F.countUnsat σ = F.clauses.countP fun cl => !evalClause3 σ cl := by rfl

/-- Satisfiability of a `Compact3CNF`. -/
@[expose] def Compact3CNF.Satisfiable (F : Compact3CNF) : Prop :=
  ∃ σ : ℕ → Bool, ∀ cl ∈ F.clauses, evalClause3 σ cl = true

/-- Access the `j`-th literal (`j ∈ {0, 1, 2}`) of a 3-literal clause. -/
def clauseLit (cl : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) : ℕ → ℕ × Bool
  | 0 => cl.1
  | 1 => cl.2.1
  | _ => cl.2.2

@[simp] theorem clauseLit_zero (cl : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    clauseLit cl 0 = cl.1 := by rfl
@[simp] theorem clauseLit_one (cl : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    clauseLit cl 1 = cl.2.1 := by rfl
@[simp] theorem clauseLit_two (cl : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    clauseLit cl 2 = cl.2.2 := by rfl

theorem clauseLit_eq (cl : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) (j : ℕ) :
    clauseLit cl j = match j with | 0 => cl.1 | 1 => cl.2.1 | _ => cl.2.2 := by rfl

/-- Auxiliary-variable index of a literal `(v, b)` inside a `GadgetState` block:
`1 + v` for positive (`b = true`), `1 + r + v` for negative (`b = false`). -/
def litAuxIdx (r : ℕ) (l : ℕ × Bool) : ℕ :=
  if l.2 then 1 + l.1 else 1 + r + l.1

theorem litAuxIdx_eq (r : ℕ) (l : ℕ × Bool) :
    litAuxIdx r l = if l.2 then 1 + l.1 else 1 + r + l.1 := by rfl

theorem litAuxIdx_pos (r : ℕ) (l : ℕ × Bool) : 1 ≤ litAuxIdx r l := by
  unfold litAuxIdx; split_ifs <;> omega

theorem litAuxIdx_lt {r : ℕ} {l : ℕ × Bool} (h : l.1 < r) : litAuxIdx r l < 1 + 2 * r := by
  unfold litAuxIdx; split_ifs <;> omega

theorem normCNF_length_ge_two (φ : CNF ℕ) : 2 ≤ (normCNF φ).length := by
  unfold normCNF
  split_ifs with h0 h1
  · simp [sat2CNF]
  · simp [h1]
  · omega

theorem normCNF_exactThree {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    ∀ c ∈ normCNF φ, c.length = 3 := by
  unfold normCNF
  split_ifs with h0 h1
  · intro c hc
    simp only [sat2CNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  · intro c hc; rcases List.mem_append.mp hc with hc | hc <;> exact h3 c hc
  · exact h3

theorem normCNF_satisfiable_iff (φ : CNF ℕ) : (normCNF φ).Satisfiable ↔ φ.Satisfiable := by
  unfold normCNF
  split_ifs with h0 h1
  · have hnil : φ = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    constructor
    · intro _; exact ⟨fun _ => true, by simp [CNF.eval]⟩
    · intro _; exact ⟨fun _ => true, by simp [sat2CNF, CNF.eval, Clause.eval]⟩
  · constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, (CNF.eval_eq_true_iff σ φ).2 fun c hc => ?_⟩
      exact (CNF.eval_eq_true_iff σ (φ ++ φ)).1 hσ c (List.mem_append_left _ hc)
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, (CNF.eval_eq_true_iff σ (φ ++ φ)).2 fun c hc => ?_⟩
      rcases List.mem_append.1 hc with hc | hc <;> exact (CNF.eval_eq_true_iff σ φ).1 hσ c hc
  · rfl

theorem normCNF_unsatVal_eq {φ : CNF ℕ} (hne : φ ≠ []) :
    (normCNF φ).unsatVal = φ.unsatVal := by
  unfold normCNF
  have h0 : φ.length ≠ 0 := by simp [hne]
  simp only [h0, ↓reduceIte]
  split_ifs with h1
  · unfold CNF.unsatVal
    have hcount (σ : ℕ → Bool) : (φ ++ φ).countUnsat σ = 2 * φ.countUnsat σ := by
      simp [CNF.countUnsat, List.countP_append]; omega
    simp only [hcount, List.length_append, h1, Nat.cast_mul, Nat.cast_ofNat]
    simp
  · rfl

theorem compact3CNFOfCNF_props {φ : CNF ℕ} (h3 : ∀ c ∈ φ, c.length = 3) :
    let F := compact3CNFOfCNF φ
    2 ≤ F.clauses.length ∧
    F.numVars = 3 * F.clauses.length ∧
    (∀ cl ∈ F.clauses, ∀ j < 3, (clauseLit cl j).1 < F.numVars) ∧
    (F.Satisfiable ↔ φ.Satisfiable) ∧
    (∀ σ : ℕ → Bool, ∃ τ : ℕ → Bool, F.countUnsat σ = (normCNF φ).countUnsat τ) := by
  set ψ := normCNF φ
  have hψ3 : ∀ c ∈ ψ, c.length = 3 := normCNF_exactThree h3
  have hψ2 : 2 ≤ ψ.length := normCNF_length_ge_two φ
  set F := compact3CNFOfCNF φ
  have hFlen : F.clauses.length = ψ.length := by
    simp [F, compact3CNFOfCNF, ψ, CNF.compact, CNF.relabel]
  have hvars : ψ.vars.length = 3 * ψ.length := by
    have : ψ.vars.length = (ψ.map List.length).sum := by
      simp [CNF.vars, List.length_flatten, Function.comp_def]
    rw [this, List.map_congr_left hψ3, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  have hcl_eval : ∀ (τ : ℕ → Bool) (c : Clause ℕ), c.length = 3 →
      evalClause3 τ (c.getD 0 (0, true), c.getD 1 (0, true), c.getD 2 (0, true)) = c.eval τ := by
    intro τ c hc
    rcases c with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, _ | _⟩⟩⟩ <;> simp at hc
    simp [evalClause3, evalLit, Clause.eval, Literal.eval, Bool.or_assoc]
  refine ⟨by omega, by rw [hFlen]; exact hvars, ?_, ?_, ?_⟩
  · intro cl hcl j hj
    simp only [F, compact3CNFOfCNF, List.mem_map] at hcl
    obtain ⟨c, hc, rfl⟩ := hcl
    have hc3 : c.length = 3 := by
      simp only [CNF.compact, CNF.relabel, List.mem_map] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      exact (Clause.length_relabel _ d).trans (hψ3 d hd)
    have hmem : clauseLit (c.getD 0 (0, true), c.getD 1 (0, true), c.getD 2 (0, true)) j ∈ c := by
      match j with
      | 0 => exact list_getD_mem _ (by omega)
      | 1 => exact list_getD_mem _ (by omega)
      | 2 => exact list_getD_mem _ (by omega)
      | n + 3 => omega
    have hvmem : (clauseLit (c.getD 0 (0, true), c.getD 1 (0, true), c.getD 2 (0, true)) j).1 ∈
        ψ.compact.vars :=
      List.mem_map.mpr ⟨_, List.mem_flatten.mpr ⟨c, hc, hmem⟩, rfl⟩
    exact CNF.mem_vars_compact_lt ψ hvmem
  · rw [← normCNF_satisfiable_iff φ, ← CNF.satisfiable_compact (φ := ψ)]
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, (CNF.eval_eq_true_iff σ ψ.compact).2 fun c hc => ?_⟩
      have hc3 : c.length = 3 := by
        simp only [CNF.compact, CNF.relabel, List.mem_map] at hc
        obtain ⟨d, hd, rfl⟩ := hc
        exact (Clause.length_relabel _ d).trans (hψ3 d hd)
      rw [← hcl_eval σ c hc3]
      exact hσ _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, fun cl hcl => ?_⟩
      simp only [F, compact3CNFOfCNF, List.mem_map] at hcl
      obtain ⟨c, hc, rfl⟩ := hcl
      have hc3 : c.length = 3 := by
        simp only [CNF.compact, CNF.relabel, List.mem_map] at hc
        obtain ⟨d, hd, rfl⟩ := hc
        exact (Clause.length_relabel _ d).trans (hψ3 d hd)
      rw [hcl_eval σ c hc3]
      exact (CNF.eval_eq_true_iff σ ψ.compact).1 hσ c hc
  · intro σ
    have hcount_compact : F.countUnsat σ = ψ.compact.countUnsat σ := by
      simp only [Compact3CNF.countUnsat, F, compact3CNFOfCNF, List.countP_map, CNF.countUnsat]
      refine List.countP_congr fun c hc => ?_
      have hc3 : c.length = 3 := by
        simp only [CNF.compact, CNF.relabel, List.mem_map] at hc
        obtain ⟨d, hd, rfl⟩ := hc
        exact (Clause.length_relabel _ d).trans (hψ3 d hd)
      simp only [Function.comp_apply]
      rw [hcl_eval σ c hc3]
    rw [hcount_compact]
    -- `ψ.compact` is `ψ.relabel f`, so `countUnsat σ` equals `ψ.countUnsat (σ ∘ f)`.
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ψ.compact = ψ.relabel f := ⟨_, rfl⟩
    refine ⟨σ ∘ f, ?_⟩
    rw [hf, CNF.countUnsat_relabel]

/-! ### 2. Homogeneous-cone recursive gadget `G_γ` -/

/-- State of the recursive homogeneous-cone gadget `G_γ(F)`: vertices (`s = 0`, `t = 1`),
edges, commodities (with commodity `0 = (0, 1)`), auxiliary variables (with `ψ_0 = ξ_top`),
homogeneous linear inequalities `A d + B ψ ≤ 0`, and `mPow = m ^ γ`. -/
@[ext]
structure GadgetState where
  /-- Number of vertices `|V(G_γ)|`. -/
  numVertices : ℕ
  /-- Undirected edges `(u, v)`. -/
  edges : List (ℕ × ℕ)
  /-- Source-sink pairs `(s, t)` for each commodity (`0`-th is `(0, 1)`). -/
  commodities : List (ℕ × ℕ)
  /-- Number of auxiliary variables `ψ` (`0`-th is `ξ_top`). -/
  numAux : ℕ
  /-- Homogeneous constraints `A d + B ψ ≤ 0` defining `𝒦_γ(ξ_top)`. -/
  constraints : List LinearInequality
  /-- Cached clause-count power `m ^ γ`. -/
  mPow : ℕ
  deriving DecidableEq

/-- Binary Turing-machine encoding of `GadgetState`. -/
enc_structure encGadgetState : GadgetState where
  numVertices : encNat,
  edges : (encList (encPair encNat encNat)),
  commodities : (encList (encPair encNat encNat)),
  numAux : encUnary,
  constraints : (encList encLinearInequality),
  mPow : encNat

/-- Dense row of length `len` formed by summing `(col, coeff)` entries. -/
def sparseRow (len : ℕ) (entries : List (ℕ × ℤ)) : List ℤ :=
  (List.range len).map fun col =>
    entries.foldl (fun acc p => if p.1 = col then acc + p.2 else acc) 0

theorem sparseRow_eq (len : ℕ) (entries : List (ℕ × ℤ)) :
    sparseRow len entries =
      (List.range len).map fun col =>
        entries.foldl (fun acc p => if p.1 = col then acc + p.2 else acc) 0 := by rfl

@[simp]
theorem sparseRow_length (len : ℕ) (entries : List (ℕ × ℤ)) :
    (sparseRow len entries).length = len := by
  simp [sparseRow]

/-- Base gadget `G_0`: single edge `(0, 1)`, single commodity `(0, 1)`, single constraint
`d_0 - ξ_top ≤ 0`, and `mPow = 1`. -/
def baseGadget : GadgetState where
  numVertices := 2
  edges := [(0, 1)]
  commodities := [(0, 1)]
  numAux := 1
  constraints := [⟨[1, -1], 0⟩]
  mPow := 1

@[simp] theorem baseGadget_numVertices : baseGadget.numVertices = 2 := by rfl
@[simp] theorem baseGadget_edges : baseGadget.edges = [(0, 1)] := by rfl
@[simp] theorem baseGadget_commodities : baseGadget.commodities = [(0, 1)] := by rfl
@[simp] theorem baseGadget_numAux : baseGadget.numAux = 1 := by rfl
@[simp] theorem baseGadget_constraints : baseGadget.constraints = [⟨[1, -1], 0⟩] := by rfl
@[simp] theorem baseGadget_mPow : baseGadget.mPow = 1 := by rfl

/-- Map vertex `v` of copy `(i, j)` (`i < m`, `j < 3`) of `G_γ` (with `V_γ` vertices) into
`G_{γ+1}` (identifying `s_γ = 0, t_γ = 1` with the path `0 → 2+2i → 2+2i+1 → 1`). -/
def mapGadgetVert (m vPrev i j v : ℕ) : ℕ :=
  if v = 0 then
    if j = 0 then 0 else if j = 1 then 2 + 2 * i else 2 + 2 * i + 1
  else if v = 1 then
    if j = 0 then 2 + 2 * i else if j = 1 then 2 + 2 * i + 1 else 1
  else
    2 + 2 * m + (3 * i + j) * (vPrev - 2) + (v - 2)

theorem mapGadgetVert_eq (m vPrev i j v : ℕ) :
    mapGadgetVert m vPrev i j v =
      if v = 0 then
        if j = 0 then 0 else if j = 1 then 2 + 2 * i else 2 + 2 * i + 1
      else if v = 1 then
        if j = 0 then 2 + 2 * i else if j = 1 then 2 + 2 * i + 1 else 1
      else
        2 + 2 * m + (3 * i + j) * (vPrev - 2) + (v - 2) := by rfl

/-- Lift a homogeneous constraint `c` from `G_γ` (with `hPrev` demands and `aPrev` aux vars) into
copy `idx < 3 * m` of `G_{γ+1}` (with `hNew` demands, `r` variables, and `aPrev` aux vars per
copy). -/
def liftConstraint (m r hPrev aPrev idx : ℕ) (c : LinearInequality) : LinearInequality :=
  let dPart := c.coeffs.take hPrev
  let dPad := dPart ++ List.replicate (hPrev - dPart.length) 0
  let aPart := (c.coeffs.drop hPrev).take aPrev
  let aPad := aPart ++ List.replicate (aPrev - aPart.length) 0
  ⟨[0] ++ List.replicate (idx * hPrev) 0 ++ dPad ++
      List.replicate ((3 * m - 1 - idx) * hPrev) 0 ++
    List.replicate (1 + 2 * r + idx * aPrev) 0 ++ aPad ++
      List.replicate ((3 * m - 1 - idx) * aPrev) 0, 0⟩

theorem liftConstraint_eq (m r hPrev aPrev idx : ℕ) (c : LinearInequality) :
    liftConstraint m r hPrev aPrev idx c =
      let dPart := c.coeffs.take hPrev
      let dPad := dPart ++ List.replicate (hPrev - dPart.length) 0
      let aPart := (c.coeffs.drop hPrev).take aPrev
      let aPad := aPart ++ List.replicate (aPrev - aPart.length) 0
      ⟨[0] ++ List.replicate (idx * hPrev) 0 ++ dPad ++
          List.replicate ((3 * m - 1 - idx) * hPrev) 0 ++
        List.replicate (1 + 2 * r + idx * aPrev) 0 ++ aPad ++
          List.replicate ((3 * m - 1 - idx) * aPrev) 0, 0⟩ := by rfl

/-- Autonomous one-step operator `G_γ ↦ G_{γ+1}` for a normalized compact 3-CNF `F`. -/
@[expose] def stepGadget (F : Compact3CNF) (G : GadgetState) : GadgetState :=
  let m := F.clauses.length
  let r := F.numVars
  let hPrev := G.commodities.length
  let aPrev := G.numAux
  let vNew := 2 + 2 * m + 3 * m * (G.numVertices - 2)
  let hNew := 1 + 3 * m * hPrev
  let aNew := 1 + 2 * r + 3 * m * aPrev
  let mPowNew := m * G.mPow
  let totCols := hNew + aNew
  let copyIndices : List (ℕ × ℕ) :=
    (List.range m).flatMap fun i => [(i, 0), (i, 1), (i, 2)]
  let edgesNew : List (ℕ × ℕ) :=
    copyIndices.flatMap fun ij =>
      G.edges.map fun e =>
        (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
         mapGadgetVert m G.numVertices ij.1 ij.2 e.2)
  let commsNew : List (ℕ × ℕ) :=
    (0, 1) :: copyIndices.flatMap fun ij =>
      G.commodities.map fun h =>
        (mapGadgetVert m G.numVertices ij.1 ij.2 h.1,
         mapGadgetVert m G.numVertices ij.1 ij.2 h.2)
  let topRow : LinearInequality :=
    ⟨sparseRow totCols [(0, (pcpGapDen : ℤ)), (hNew, -((mPowNew : ℕ) : ℤ))], 0⟩
  let litNonnegRows : List LinearInequality :=
    (List.range (2 * r)).map fun k => ⟨sparseRow totCols [(hNew + 1 + k, -1)], 0⟩
  let litSumRows : List LinearInequality :=
    (List.range r).flatMap fun k =>
      [⟨sparseRow totCols [(hNew + 1 + k, 1), (hNew + 1 + r + k, 1), (hNew, -1)], 0⟩,
       ⟨sparseRow totCols [(hNew + 1 + k, -1), (hNew + 1 + r + k, -1), (hNew, 1)], 0⟩]
  let bindRows : List LinearInequality :=
    (List.range m).flatMap fun i =>
      let cl := F.clauses.getD i ((0, true), (0, true), (0, true))
      (List.range 3).flatMap fun j =>
        let idx := 3 * i + j
        let l := clauseLit cl j
        let colCopy := hNew + 1 + 2 * r + idx * aPrev
        let colLit := hNew + litAuxIdx r l
        [⟨sparseRow totCols [(colCopy, 1), (colLit, -1)], 0⟩,
         ⟨sparseRow totCols [(colCopy, -1), (colLit, 1)], 0⟩]
  let liftedRows : List LinearInequality :=
    (List.range (3 * m)).flatMap fun idx =>
      G.constraints.map (liftConstraint m r hPrev aPrev idx)
  ⟨vNew, edgesNew, commsNew, aNew,
    topRow :: (litNonnegRows ++ litSumRows ++ bindRows ++ liftedRows), mPowNew⟩

@[simp]
theorem stepGadget_numVertices (F : Compact3CNF) (G : GadgetState) :
    (stepGadget F G).numVertices =
      2 + 2 * F.clauses.length + 3 * F.clauses.length * (G.numVertices - 2) := by rfl

@[simp]
theorem stepGadget_numAux (F : Compact3CNF) (G : GadgetState) :
    (stepGadget F G).numAux = 1 + 2 * F.numVars + 3 * F.clauses.length * G.numAux := by rfl

@[simp]
theorem stepGadget_mPow (F : Compact3CNF) (G : GadgetState) :
    (stepGadget F G).mPow = F.clauses.length * G.mPow := by rfl

theorem stepGadget_edges (F : Compact3CNF) (G : GadgetState) :
    (stepGadget F G).edges =
      ((List.range F.clauses.length).flatMap fun i => [(i, 0), (i, 1), (i, 2)]).flatMap
        fun ij => G.edges.map fun e =>
          (mapGadgetVert F.clauses.length G.numVertices ij.1 ij.2 e.1,
           mapGadgetVert F.clauses.length G.numVertices ij.1 ij.2 e.2) := by rfl

theorem stepGadget_commodities (F : Compact3CNF) (G : GadgetState) :
    (stepGadget F G).commodities =
      (0, 1) ::
        (((List.range F.clauses.length).flatMap fun i => [(i, 0), (i, 1), (i, 2)]).flatMap
          fun ij => G.commodities.map fun h =>
            (mapGadgetVert F.clauses.length G.numVertices ij.1 ij.2 h.1,
             mapGadgetVert F.clauses.length G.numVertices ij.1 ij.2 h.2)) := by rfl

@[simp]
theorem stepGadget_commodities_length (F : Compact3CNF) (G : GadgetState) :
    (stepGadget F G).commodities.length = 1 + 3 * F.clauses.length * G.commodities.length := by
  rw [stepGadget_commodities, List.length_cons, List.length_flatMap,
    List.map_congr_left (fun _ _ => List.length_map _), List.map_const', List.sum_replicate,
    smul_eq_mul]
  have hcopy : ((List.range F.clauses.length).flatMap fun i => [(i, 0), (i, 1), (i, 2)]).length =
      3 * F.clauses.length := by
    simp [List.length_flatMap, List.sum_replicate]; ring
  rw [hcopy]; omega

theorem stepGadget_constraints (F : Compact3CNF) (G : GadgetState) :
    (stepGadget F G).constraints =
      let m := F.clauses.length
      let r := F.numVars
      let hPrev := G.commodities.length
      let aPrev := G.numAux
      let hNew := 1 + 3 * m * hPrev
      let aNew := 1 + 2 * r + 3 * m * aPrev
      let totCols := hNew + aNew
      let topRow : LinearInequality :=
        ⟨sparseRow totCols [(0, (pcpGapDen : ℤ)), (hNew, -((m * G.mPow : ℕ) : ℤ))], 0⟩
      let litNonnegRows : List LinearInequality :=
        (List.range (2 * r)).map fun k => ⟨sparseRow totCols [(hNew + 1 + k, -1)], 0⟩
      let litSumRows : List LinearInequality :=
        (List.range r).flatMap fun k =>
          [⟨sparseRow totCols [(hNew + 1 + k, 1), (hNew + 1 + r + k, 1), (hNew, -1)], 0⟩,
           ⟨sparseRow totCols [(hNew + 1 + k, -1), (hNew + 1 + r + k, -1), (hNew, 1)], 0⟩]
      let bindRows : List LinearInequality :=
        (List.range m).flatMap fun i =>
          let cl := F.clauses.getD i ((0, true), (0, true), (0, true))
          (List.range 3).flatMap fun j =>
            let idx := 3 * i + j
            let l := clauseLit cl j
            let colCopy := hNew + 1 + 2 * r + idx * aPrev
            let colLit := hNew + litAuxIdx r l
            [⟨sparseRow totCols [(colCopy, 1), (colLit, -1)], 0⟩,
             ⟨sparseRow totCols [(colCopy, -1), (colLit, 1)], 0⟩]
      let liftedRows : List LinearInequality :=
        (List.range (3 * m)).flatMap fun idx =>
          G.constraints.map (liftConstraint m r hPrev aPrev idx)
      topRow :: (litNonnegRows ++ litSumRows ++ bindRows ++ liftedRows) := by rfl

/-- `γ`-fold iteration of `stepGadget` starting from `baseGadget`. -/
@[expose] def iterateGadget (F : Compact3CNF) (γ : ℕ) : GadgetState :=
  (stepGadget F)^[γ] baseGadget

@[simp]
theorem iterateGadget_zero (F : Compact3CNF) : iterateGadget F 0 = baseGadget := by rfl

@[simp]
theorem iterateGadget_succ (F : Compact3CNF) (γ : ℕ) :
    iterateGadget F (γ + 1) = stepGadget F (iterateGadget F γ) :=
  Function.iterate_succ_apply' (stepGadget F) γ baseGadget

@[simp]
theorem iterateGadget_numAux_pos (F : Compact3CNF) (γ : ℕ) :
    0 < (iterateGadget F γ).numAux := by
  cases γ <;> simp

@[simp]
theorem iterateGadget_commodities_length_pos (F : Compact3CNF) (γ : ℕ) :
    0 < (iterateGadget F γ).commodities.length := by
  cases γ <;> simp

/-- Convert a homogeneous-cone `GadgetState` into a binary-encoded congestion instance by fixing
`ξ_top = 1` and assigning unit capacity `1` to every edge. -/
@[expose] def toEncodedInstance (G : GadgetState) : EncodedCongestionInstance :=
  let h := G.commodities.length
  let tot := h + G.numAux
  let pinHi : LinearInequality := ⟨sparseRow tot [(h, 1)], 1⟩
  let pinLo : LinearInequality := ⟨sparseRow tot [(h, -1)], -1⟩
  ⟨⟨G.numVertices, G.edges, G.commodities⟩,
    List.replicate G.edges.length 1,
    ⟨h, G.numAux, G.constraints ++ [pinHi, pinLo]⟩⟩

@[simp]
theorem toEncodedInstance_network (G : GadgetState) :
    (toEncodedInstance G).network = ⟨G.numVertices, G.edges, G.commodities⟩ := by rfl

@[simp]
theorem toEncodedInstance_capacities (G : GadgetState) :
    (toEncodedInstance G).capacities = List.replicate G.edges.length 1 := by rfl

@[simp]
theorem toEncodedInstance_polytope_numDemands (G : GadgetState) :
    (toEncodedInstance G).polytope.numDemands = G.commodities.length := by rfl

@[simp]
theorem toEncodedInstance_polytope_numAux (G : GadgetState) :
    (toEncodedInstance G).polytope.numAux = G.numAux := by rfl

theorem toEncodedInstance_polytope_constraints (G : GadgetState) :
    (toEncodedInstance G).polytope.constraints =
      G.constraints ++
        [⟨sparseRow (G.commodities.length + G.numAux) [(G.commodities.length, 1)], 1⟩,
         ⟨sparseRow (G.commodities.length + G.numAux) [(G.commodities.length, -1)], -1⟩] := by rfl

/-- Complete reduction `f_γ : CNF ℕ → EncodedCongestionInstance` of Lemma 2.1. -/
@[expose] def gadgetReduction (γ : ℕ) (φ : CNF ℕ) : EncodedCongestionInstance :=
  toEncodedInstance (iterateGadget (compact3CNFOfCNF φ) γ)

theorem gadgetReduction_eq (γ : ℕ) (φ : CNF ℕ) :
    gadgetReduction γ φ = toEncodedInstance (iterateGadget (compact3CNFOfCNF φ) γ) := by rfl

/-! ### 3. Exact structural invariants: vertex/edge counts, valid endpoints, and max degree -/

/-- Structural invariants of `iterateGadget F γ`. -/
theorem iterateGadget_invariants (F : Compact3CNF) (γ : ℕ) :
    let G := iterateGadget F γ
    2 ≤ G.numVertices ∧
    G.edges.length = (3 * F.clauses.length) ^ γ ∧
    G.mPow = F.clauses.length ^ γ ∧
    (∀ e ∈ G.edges, e.1 < G.numVertices ∧ e.2 < G.numVertices ∧ e.1 ≠ e.2) ∧
    (∀ h ∈ G.commodities, h.1 < G.numVertices ∧ h.2 < G.numVertices ∧ h.1 ≠ h.2) ∧
    G.commodities.getD 0 (0, 0) = (0, 1) ∧
    (∀ c ∈ G.constraints, c.coeffs.length = G.commodities.length + G.numAux ∧ c.bound = 0) := by
  set m := F.clauses.length
  induction γ with
  | zero =>
      refine ⟨le_rfl, by simp [iterateGadget, baseGadget], by simp [iterateGadget, baseGadget],
        ?_, ?_, rfl, ?_⟩
      · intro e he
        simp only [iterateGadget, Function.iterate_zero_apply, baseGadget_edges,
          baseGadget_numVertices, List.mem_singleton] at he ⊢
        subst he; decide
      · intro h hh
        simp only [iterateGadget, Function.iterate_zero_apply, baseGadget_commodities,
          baseGadget_numVertices, List.mem_singleton] at hh ⊢
        subst hh; decide
      · intro c hc
        simp only [iterateGadget_zero, baseGadget_constraints, List.mem_singleton] at hc
        subst hc; exact ⟨rfl, rfl⟩
  | succ γ ih =>
      obtain ⟨hv2, hedg, hmpow, he_v, hh_v, hcomm0, hc_len⟩ := ih
      set G := iterateGadget F γ
      have hstep_eq : iterateGadget F (γ + 1) = stepGadget F G := by
        simp [iterateGadget, G, Function.iterate_succ_apply']
      rw [hstep_eq]
      have hcopy_len : ((List.range m).flatMap fun i => [(i, 0), (i, 1), (i, 2)]).length =
        3 * m := by
        simp [List.length_flatMap, List.sum_replicate]; ring
      have hmap_valid : ∀ i < m, ∀ j < 3, ∀ v < G.numVertices,
          mapGadgetVert m G.numVertices i j v < 2 + 2 * m + 3 * m * (G.numVertices - 2) := by
        intro i hi j hj v hv
        unfold mapGadgetVert
        split_ifs <;> try omega
        have h1 : 3 * i + j < 3 * m := by omega
        have h2 : (3 * i + j) * (G.numVertices - 2) + (v - 2) < 3 * m * (G.numVertices - 2) := by
          have hv_sub : v - 2 < G.numVertices - 2 := by omega
          have hmul : (3 * i + j + 1) * (G.numVertices - 2) ≤ 3 * m * (G.numVertices - 2) :=
            Nat.mul_le_mul_right _ (by omega)
          have hadd : (3 * i + j) * (G.numVertices - 2) + (G.numVertices - 2) =
              (3 * i + j + 1) * (G.numVertices - 2) := by ring
          omega
        omega
      have hmap_inj : ∀ i < m, ∀ j < 3, ∀ u < G.numVertices, ∀ v < G.numVertices,
          u ≠ v → mapGadgetVert m G.numVertices i j u ≠ mapGadgetVert m G.numVertices i j v := by
        intro i hi j hj u hu v hv hne
        unfold mapGadgetVert
        split_ifs <;> omega
      have hsparse_len : ∀ len entries, (sparseRow len entries).length = len :=
        fun len entries => by
        simp [sparseRow]
      refine ⟨by dsimp [stepGadget]; omega, ?_, ?_, ?_, ?_, rfl, ?_⟩
      · dsimp [stepGadget]
        rw [List.length_flatMap, List.map_congr_left (fun _ _ => List.length_map _),
          List.map_const', List.sum_replicate, smul_eq_mul, hcopy_len, hedg, pow_succ, mul_comm]
      · dsimp [stepGadget]; rw [hmpow, pow_succ, mul_comm]
      · intro e he
        simp only [stepGadget, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at he
        obtain ⟨ij, ⟨i, hi, rfl | rfl | rfl⟩, e0, he0, rfl⟩ := he <;>
          obtain ⟨h1, h2, hne⟩ := he_v e0 he0 <;>
          exact ⟨hmap_valid _ hi _ (by omega) _ h1, hmap_valid _ hi _ (by omega) _ h2,
            hmap_inj _ hi _ (by omega) _ h1 _ h2 hne⟩
      · intro h hh
        simp only [stepGadget, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_range,
          List.not_mem_nil, or_false] at hh
        rcases hh with rfl | ⟨ij, ⟨i, hi, rfl | rfl | rfl⟩, h0, hh0, rfl⟩
        · rw [stepGadget_numVertices]; omega
        · obtain ⟨h1, h2, hne⟩ := hh_v h0 hh0
          exact ⟨hmap_valid _ hi _ (by omega) _ h1, hmap_valid _ hi _ (by omega) _ h2,
            hmap_inj _ hi _ (by omega) _ h1 _ h2 hne⟩
        · obtain ⟨h1, h2, hne⟩ := hh_v h0 hh0
          exact ⟨hmap_valid _ hi _ (by omega) _ h1, hmap_valid _ hi _ (by omega) _ h2,
            hmap_inj _ hi _ (by omega) _ h1 _ h2 hne⟩
        · obtain ⟨h1, h2, hne⟩ := hh_v h0 hh0
          exact ⟨hmap_valid _ hi _ (by omega) _ h1, hmap_valid _ hi _ (by omega) _ h2,
            hmap_inj _ hi _ (by omega) _ h1 _ h2 hne⟩
      · intro c hc
        dsimp [stepGadget] at hc
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap,
          List.mem_range, List.not_mem_nil, or_false] at hc
        have hcomms_len :
            (stepGadget F G).commodities.length = 1 + 3 * m * G.commodities.length := by
          dsimp [stepGadget]
          rw [List.length_flatMap,
            List.map_congr_left (fun _ _ => List.length_map _),
            List.map_const', List.sum_replicate, smul_eq_mul, hcopy_len]; omega
        rw [hcomms_len]
        rcases hc with rfl | (((⟨k, _, rfl⟩ | ⟨k, _, rfl | rfl⟩) | ⟨i, _, j, _, rfl | rfl⟩) |
            ⟨idx, hidx, c0, hc0, rfl⟩)
        · exact ⟨hsparse_len _ _, rfl⟩
        · exact ⟨hsparse_len _ _, rfl⟩
        · exact ⟨hsparse_len _ _, rfl⟩
        · exact ⟨hsparse_len _ _, rfl⟩
        · exact ⟨hsparse_len _ _, rfl⟩
        · exact ⟨hsparse_len _ _, rfl⟩
        · obtain ⟨hcl, hcb⟩ := hc_len c0 hc0
          refine ⟨?_, rfl⟩
          simp only [liftConstraint, stepGadget_numAux, List.length_append, List.length_cons,
            List.length_nil, List.length_replicate, List.length_take, List.length_drop, hcl]
          have hmul_h : idx * G.commodities.length + G.commodities.length +
              (3 * m - 1 - idx) * G.commodities.length = 3 * m * G.commodities.length := by
            have hsum : idx + 1 + (3 * m - 1 - idx) = 3 * m := by omega
            calc idx * G.commodities.length + G.commodities.length +
                  (3 * m - 1 - idx) * G.commodities.length
                = (idx + 1 + (3 * m - 1 - idx)) * G.commodities.length := by ring
              _ = 3 * m * G.commodities.length := by rw [hsum]
          have hmul_a : idx * G.numAux + G.numAux +
              (3 * m - 1 - idx) * G.numAux = 3 * m * G.numAux := by
            have hsum : idx + 1 + (3 * m - 1 - idx) = 3 * m := by omega
            calc idx * G.numAux + G.numAux + (3 * m - 1 - idx) * G.numAux
                = (idx + 1 + (3 * m - 1 - idx)) * G.numAux := by ring
              _ = 3 * m * G.numAux := by rw [hsum]
          dsimp only [m] at hmul_h hmul_a ⊢
          omega

/-- Exact vertex-count recurrence and upper bound `|V(G_γ)| ≤ 3 ^ γ * m ^ γ` for `m ≥ 2, γ ≥ 1`. -/
theorem numVertices_iterateGadget_le (F : Compact3CNF) (hm : 2 ≤ F.clauses.length) (γ : ℕ) :
    let G := iterateGadget F γ
    (γ = 0 → G.numVertices = 2) ∧
    (1 ≤ γ → F.clauses.length ^ γ ≤ G.numVertices ∧
      G.numVertices ≤ (3 * F.clauses.length) ^ γ) ∧
    (1 ≤ γ → 2 ≤ G.numVertices / F.clauses.length ^ γ) := by
  set m := F.clauses.length
  have hrec : ∀ k, (iterateGadget F (k + 1)).numVertices =
      2 + 2 * m + 3 * m * ((iterateGadget F k).numVertices - 2) := fun k => by
    simp [iterateGadget, stepGadget, Function.iterate_succ_apply', m]
  have h1 : (iterateGadget F 1).numVertices = 2 + 2 * m := by
    rw [hrec 0]; simp [iterateGadget, baseGadget]
  have hbounds : ∀ k, 1 ≤ k → 2 * m ^ k ≤ (iterateGadget F k).numVertices ∧
      (iterateGadget F k).numVertices ≤ (3 * m) ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; rw [h1]; constructor
          · simp
          · simp; omega
        · obtain ⟨hlb, hub⟩ := ih (by omega)
          rw [hrec k]
          have hv2 : 2 ≤ (iterateGadget F k).numVertices :=
            (iterateGadget_invariants F k).1
          constructor
          · have hsub : 2 * m ^ k - 2 ≤ (iterateGadget F k).numVertices - 2 := by omega
            have hmul := Nat.mul_le_mul_left (3 * m) hsub
            have h2m : 2 ≤ 2 * m ^ k := by
              have : 1 ≤ m ^ k := Nat.one_le_pow _ _ (by omega)
              omega
            have h6m : 6 * m ≤ 6 * m ^ (k + 1) := by
              have : m ≤ m ^ (k + 1) := by
                rw [pow_succ]; exact Nat.le_mul_of_pos_left m (Nat.one_le_pow _ _ (by omega))
              omega
            have heq : 3 * m * (2 * m ^ k - 2) + 2 + 2 * m = 6 * m ^ (k + 1) - 4 * m + 2 := by
              have h1' : 3 * m * (2 * m ^ k - 2) = 6 * m ^ (k + 1) - 6 * m := by
                rw [Nat.mul_sub_left_distrib, show 3 * m * (2 * m ^ k) = 6 * m ^ (k + 1) by
                  rw [pow_succ]; ring, show 3 * m * 2 = 6 * m by ring]
              omega
            have h6 : 2 * m ^ (k + 1) ≤ 6 * m ^ (k + 1) - 4 * m + 2 := by omega
            omega
          · have hsub : (iterateGadget F k).numVertices - 2 ≤ (3 * m) ^ k - 2 := by omega
            have h23 : 2 ≤ (3 * m) ^ k := by
              have : 3 * m ≤ (3 * m) ^ k := by
                have hk1 : 1 ≤ k := by omega
                calc 3 * m = (3 * m) ^ 1 := (pow_one _).symm
                  _ ≤ (3 * m) ^ k := Nat.pow_le_pow_right (by omega) hk1
              omega
            have hstep : 2 + 2 * m + 3 * m * ((3 * m) ^ k - 2) ≤ (3 * m) ^ (k + 1) := by
              rw [Nat.mul_sub_left_distrib, pow_succ, mul_comm ((3 * m) ^ k) (3 * m)]
              have : 6 * m ≤ 3 * m * (3 * m) ^ k := by nlinarith
              omega
            exact (Nat.add_le_add_left (Nat.mul_le_mul_left (3 * m) hsub) _).trans hstep
  refine ⟨fun h => by subst h; rfl, fun hk => ?_, fun hk => ?_⟩
  · obtain ⟨hlb, hub⟩ := hbounds γ hk
    exact ⟨by nlinarith, hub⟩
  · obtain ⟨hlb, _⟩ := hbounds γ hk
    exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity))).mpr (by linarith)

private theorem mapGadgetVert_eq_zero_iff {m vPrev i j v : ℕ} (hj : j < 3) :
    mapGadgetVert m vPrev i j v = 0 ↔ j = 0 ∧ v = 0 := by
  unfold mapGadgetVert
  rcases j with _ | _ | _ | j
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all
  · omega

private theorem mapGadgetVert_eq_one_iff {m vPrev i j v : ℕ} (hj : j < 3) :
    mapGadgetVert m vPrev i j v = 1 ↔ j = 2 ∧ v = 1 := by
  unfold mapGadgetVert
  rcases j with _ | _ | _ | j
  · split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all; omega
  · omega

private theorem mapGadgetVert_eq_even_iff {m vPrev i i₀ j v : ℕ} (hi₀ : i₀ < m) (hj : j < 3) :
    mapGadgetVert m vPrev i j v = 2 + 2 * i₀ ↔ i = i₀ ∧ ((j = 0 ∧ v = 1) ∨ (j = 1 ∧ v = 0)) := by
  unfold mapGadgetVert
  rcases j with _ | _ | _ | j
  · split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all <;> omega
  · omega

private theorem mapGadgetVert_eq_odd_iff {m vPrev i i₀ j v : ℕ} (hi₀ : i₀ < m) (hj : j < 3) :
    mapGadgetVert m vPrev i j v = 2 + 2 * i₀ + 1 ↔
      i = i₀ ∧ ((j = 1 ∧ v = 1) ∨ (j = 2 ∧ v = 0)) := by
  unfold mapGadgetVert
  rcases j with _ | _ | _ | j
  · split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all <;> omega
  · split_ifs <;> simp_all; omega
  · omega

private theorem mapGadgetVert_eq_internal_iff {m vPrev i i₀ j j₀ v u₀ : ℕ}
    (hi : i < m) (hj : j < 3) (hj₀ : j₀ < 3) (hv : v < vPrev)
    (hu₀ : 2 ≤ u₀) (hu₀_lt : u₀ < vPrev) :
    mapGadgetVert m vPrev i j v = 2 + 2 * m + (3 * i₀ + j₀) * (vPrev - 2) + (u₀ - 2) ↔
      i = i₀ ∧ j = j₀ ∧ v = u₀ := by
  have hgt : 0 < vPrev - 2 := by omega
  constructor
  · intro heq
    unfold mapGadgetVert at heq
    by_cases hv0 : v = 0
    · subst hv0; simp only [↓reduceIte] at heq; split_ifs at heq <;> omega
    · by_cases hv1 : v = 1
      · subst hv1; simp only [Nat.one_ne_zero, ↓reduceIte] at heq; split_ifs at heq <;> omega
      · simp only [hv0, hv1, ↓reduceIte] at heq
        have hm : (3 * i + j) * (vPrev - 2) + (v - 2) =
            (3 * i₀ + j₀) * (vPrev - 2) + (u₀ - 2) := by omega
        have hdiv := congrArg (· / (vPrev - 2)) hm
        rw [mul_comm (3 * i + j), mul_comm (3 * i₀ + j₀),
          Nat.mul_add_div hgt, Nat.mul_add_div hgt,
          Nat.div_eq_of_lt (by omega : v - 2 < vPrev - 2),
          Nat.div_eq_of_lt (by omega : u₀ - 2 < vPrev - 2)] at hdiv
        have hij : 3 * i + j = 3 * i₀ + j₀ := by omega
        have hi_eq : i = i₀ := by omega
        have hj_eq : j = j₀ := by omega
        subst hi_eq; subst hj_eq
        exact ⟨rfl, rfl, by omega⟩
  · rintro ⟨rfl, rfl, rfl⟩
    unfold mapGadgetVert
    have h0 : v ≠ 0 := by omega
    have h1 : v ≠ 1 := by omega
    simp only [h0, h1, ↓reduceIte]

/-- Exact vertex degrees in `G_γ`: `deg(0) = deg(1) = m ^ γ`, and `deg(v) ≤ m ^ γ` for all `v`. -/
theorem vertexDegree_iterateGadget (F : Compact3CNF) (hm : 2 ≤ F.clauses.length) (γ : ℕ) :
    let N : EncodedNetwork := ⟨(iterateGadget F γ).numVertices,
      (iterateGadget F γ).edges, (iterateGadget F γ).commodities⟩
    vertexDegree N 0 = F.clauses.length ^ γ ∧
    vertexDegree N 1 = F.clauses.length ^ γ ∧
    ∀ v < N.numVertices, vertexDegree N v ≤ F.clauses.length ^ γ := by
  set m := F.clauses.length
  have hdeg_append : ∀ (l1 l2 : List (ℕ × ℕ)) (v : ℕ),
      (l1 ++ l2).foldl (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 =
        v then 1 else 0)) 0 =
      l1.foldl (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) 0 +
      l2.foldl (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) 0 := by
    intro l1 l2 v
    have hshift : ∀ (l : List (ℕ × ℕ)) (acc : ℕ),
        l.foldl (fun a e => a + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) acc =
        acc + l.foldl (fun a e => a + (if e.1 = v then 1 else 0) + (if e.2 =
          v then 1 else 0)) 0 := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons e es ih =>
          intro acc
          simp only [List.foldl_cons, zero_add]
          rw [ih, ih ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0))]
          omega
    rw [List.foldl_append, hshift]
  have hdeg_flatMap : ∀ {α : Type} (xs : List α) (g : α → List (ℕ × ℕ)) (v : ℕ),
      (xs.flatMap g).foldl (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 =
        v then 1 else 0)) 0 =
      (xs.map fun x => (g x).foldl
        (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) 0).sum := by
    intro α xs g v
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, hdeg_append, ih]
  have hsum_flatMap : ∀ {α : Type} (xs : List α) (g : α → List ℕ),
      (xs.flatMap g).sum = (xs.map fun x => (g x).sum).sum := by
    intro α xs g
    induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons, ih]
  have hdeg_map_inj : ∀ (es : List (ℕ × ℕ)) (f : ℕ → ℕ) (v u : ℕ),
      (∀ e ∈ es, (f e.1 = v ↔ e.1 = u) ∧ (f e.2 = v ↔ e.2 = u)) →
      (es.map fun e => (f e.1, f e.2)).foldl
        (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) 0 =
      es.foldl (fun acc e => acc + (if e.1 = u then 1 else 0) + (if e.2 = u then 1 else 0)) 0 := by
    intro es f v u hf
    induction es with
    | nil => rfl
    | cons e es ih =>
        have h1 : ∀ l : List (ℕ × ℕ), ∀ a,
            l.foldl (fun acc x => acc + (if x.1 = v then 1 else 0) + (if x.2 = v then 1 else 0)) a =
            a + l.foldl (fun acc x => acc + (if x.1 = v then 1 else 0) + (if x.2 =
              v then 1 else 0)) 0 := by
          intro l; induction l with
          | nil => intro a; simp
          | cons x xs ihx =>
              intro a; simp only [List.foldl_cons, zero_add]
              rw [ihx, ihx ((if x.1 = v then 1 else 0) + (if x.2 = v then 1 else 0))]; omega
        have h2 : ∀ l : List (ℕ × ℕ), ∀ a,
            l.foldl (fun acc x => acc + (if x.1 = u then 1 else 0) + (if x.2 = u then 1 else 0)) a =
            a + l.foldl (fun acc x => acc + (if x.1 = u then 1 else 0) + (if x.2 =
              u then 1 else 0)) 0 := by
          intro l; induction l with
          | nil => intro a; simp
          | cons x xs ihx =>
              intro a; simp only [List.foldl_cons, zero_add]
              rw [ihx, ihx ((if x.1 = u then 1 else 0) + (if x.2 = u then 1 else 0))]; omega
        simp only [List.map_cons, List.foldl_cons, zero_add]
        rw [h1, h2, ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
        have ⟨ha, hb⟩ := hf e List.mem_cons_self
        simp [ha, hb]
  have hdeg_map_zero : ∀ (es : List (ℕ × ℕ)) (f : ℕ → ℕ) (v : ℕ),
      (∀ e ∈ es, f e.1 ≠ v ∧ f e.2 ≠ v) →
      (es.map fun e => (f e.1, f e.2)).foldl
        (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) 0 = 0 := by
    intro es f v hf
    induction es with
    | nil => rfl
    | cons e es ih =>
        have ⟨ha, hb⟩ := hf e List.mem_cons_self
        simp only [List.map_cons, List.foldl_cons, zero_add, ha, hb, ↓reduceIte]
        exact ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
  induction γ with
  | zero =>
      refine ⟨by rw [vertexDegree_eq_foldl]; simp [iterateGadget, baseGadget],
        by rw [vertexDegree_eq_foldl]; simp [iterateGadget, baseGadget], fun v hv => ?_⟩
      rw [vertexDegree_eq_foldl]
      dsimp [iterateGadget, baseGadget] at hv ⊢
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> simp
  | succ γ ih =>
      obtain ⟨hd0, hd1, hdle⟩ := ih
      rw [vertexDegree_eq_foldl] at hd0 hd1
      set G := iterateGadget F γ
      have hGinv := iterateGadget_invariants F γ
      have hstep_eq : iterateGadget F (γ + 1) = stepGadget F G := by
        simp [iterateGadget, G, Function.iterate_succ_apply']
      rw [hstep_eq]
      simp only [vertexDegree_eq_foldl, stepGadget]
      have hcopy_eq : ∀ (v : ℕ),
          (((List.range m).flatMap fun i => [(i, 0), (i, 1), (i, 2)]).flatMap fun ij =>
            G.edges.map fun e =>
              (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
               mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
            (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) 0 =
          ((List.range m).map fun i =>
            (([(i, 0), (i, 1), (i, 2)] : List (ℕ × ℕ)).map fun ij =>
              (G.edges.map fun e =>
                (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
                 mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
                (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 =
                  v then 1 else 0)) 0).sum).sum := by
        intro v
        rw [hdeg_flatMap, List.map_flatMap, hsum_flatMap]
      have hdeg0_step :
          ((List.range m).map fun i =>
            (([(i, 0), (i, 1), (i, 2)] : List (ℕ × ℕ)).map fun ij =>
              (G.edges.map fun e =>
                (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
                 mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
                (fun acc e => acc + (if e.1 = 0 then 1 else 0) + (if e.2 =
                  0 then 1 else 0)) 0).sum).sum = m ^ (γ + 1) := by
        have hrow : ∀ i ∈ List.range m,
            (([(i, 0), (i, 1), (i, 2)] : List (ℕ × ℕ)).map fun ij =>
              (G.edges.map fun e =>
                (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
                 mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
                (fun acc e => acc + (if e.1 = 0 then 1 else 0) + (if e.2 =
                  0 then 1 else 0)) 0).sum = m ^ γ := by
          intro i _
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have h0 := hdeg_map_inj G.edges (mapGadgetVert m G.numVertices i 0) 0 0
            (fun e _ => ⟨by simp [mapGadgetVert_eq_zero_iff], by simp [mapGadgetVert_eq_zero_iff]⟩)
          have h1 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i 1) 0
            (fun e _ => ⟨by simp [mapGadgetVert_eq_zero_iff], by simp [mapGadgetVert_eq_zero_iff]⟩)
          have h2 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i 2) 0
            (fun e _ => ⟨by simp [mapGadgetVert_eq_zero_iff], by simp [mapGadgetVert_eq_zero_iff]⟩)
          rw [h0, h1, h2, hd0]; omega
        rw [List.map_congr_left hrow, List.map_const', List.length_range, List.sum_replicate,
          smul_eq_mul, pow_succ, mul_comm]
      have hdeg1_step :
          ((List.range m).map fun i =>
            (([(i, 0), (i, 1), (i, 2)] : List (ℕ × ℕ)).map fun ij =>
              (G.edges.map fun e =>
                (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
                 mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
                (fun acc e => acc + (if e.1 = 1 then 1 else 0) + (if e.2 =
                  1 then 1 else 0)) 0).sum).sum = m ^ (γ + 1) := by
        have hrow : ∀ i ∈ List.range m,
            (([(i, 0), (i, 1), (i, 2)] : List (ℕ × ℕ)).map fun ij =>
              (G.edges.map fun e =>
                (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
                 mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
                (fun acc e => acc + (if e.1 = 1 then 1 else 0) + (if e.2 =
                  1 then 1 else 0)) 0).sum = m ^ γ := by
          intro i _
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have h0 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i 0) 1
            (fun e _ => ⟨by simp [mapGadgetVert_eq_one_iff], by simp [mapGadgetVert_eq_one_iff]⟩)
          have h1 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i 1) 1
            (fun e _ => ⟨by simp [mapGadgetVert_eq_one_iff], by simp [mapGadgetVert_eq_one_iff]⟩)
          have h2 := hdeg_map_inj G.edges (mapGadgetVert m G.numVertices i 2) 1 1
            (fun e _ => ⟨by simp [mapGadgetVert_eq_one_iff], by simp [mapGadgetVert_eq_one_iff]⟩)
          rw [h0, h1, h2, hd1]; omega
        rw [List.map_congr_left hrow, List.map_const', List.length_range, List.sum_replicate,
          smul_eq_mul, pow_succ, mul_comm]
      have hsum_single : ∀ (l : List ℕ) (i₀ : ℕ) (f : ℕ → ℕ), l.Nodup → i₀ ∈ l →
          (∀ x ∈ l, x ≠ i₀ → f x = 0) → (l.map f).sum = f i₀ := by
        intro l i₀ f hnd hmem hz
        induction l with
        | nil => cases hmem
        | cons a as ihs =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · have h0s : (as.map f).sum = 0 := List.sum_eq_zero fun y hy => by
                obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
                exact hz x (List.mem_cons_of_mem _ hx)
                  (fun h => (List.nodup_cons.mp hnd).1 (h ▸ hx))
              omega
            · have ha0 : f a = 0 := hz a List.mem_cons_self
                (fun h => (List.nodup_cons.mp hnd).1 (h.symm ▸ hmem'))
              rw [ha0, zero_add]
              exact ihs (List.nodup_cons.mp hnd).2 hmem' fun x hx =>
                hz x (List.mem_cons_of_mem _ hx)
      refine ⟨(hcopy_eq 0).trans hdeg0_step, (hcopy_eq 1).trans hdeg1_step, ?_⟩
      intro v hv
      rw [hcopy_eq v]
      by_cases hv0 : v = 0
      · subst hv0; exact le_of_eq hdeg0_step
      · by_cases hv1 : v = 1
        · subst hv1; exact le_of_eq hdeg1_step
        · by_cases hv_mid : v < 2 + 2 * m
          · set i₀ := (v - 2) / 2
            have hi₀ : i₀ < m := by omega
            by_cases heven : v = 2 + 2 * i₀
            · have hzero_other : ∀ i ∈ List.range m, i ≠ i₀ →
                  (([(i, 0), (i, 1), (i, 2)] : List (ℕ × ℕ)).map fun ij =>
                    (G.edges.map fun e =>
                      (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
                       mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
                      (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 =
                        v then 1 else 0)) 0).sum = 0 := by
                intro i _ hne
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [heven]
                have h0 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i 0) (2 + 2 * i₀)
                  (fun e _ => ⟨by simp [mapGadgetVert_eq_even_iff hi₀, hne],
                    by simp [mapGadgetVert_eq_even_iff hi₀, hne]⟩)
                have h1 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i 1) (2 + 2 * i₀)
                  (fun e _ => ⟨by simp [mapGadgetVert_eq_even_iff hi₀, hne],
                    by simp [mapGadgetVert_eq_even_iff hi₀, hne]⟩)
                have h2 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i 2) (2 + 2 * i₀)
                  (fun e _ => ⟨by simp [mapGadgetVert_eq_even_iff hi₀, hne],
                    by simp [mapGadgetVert_eq_even_iff hi₀, hne]⟩)
                rw [h0, h1, h2]
              have hval_i₀ :
                  (([(i₀, 0), (i₀, 1), (i₀, 2)] : List (ℕ × ℕ)).map fun ij =>
                    (G.edges.map fun e =>
                      (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
                       mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
                      (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 =
                        v then 1 else 0)) 0).sum = 2 * m ^ γ := by
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [heven]
                have h0 := hdeg_map_inj G.edges (mapGadgetVert m G.numVertices i₀ 0) (2 + 2 * i₀) 1
                  (fun e _ => ⟨by simp [mapGadgetVert_eq_even_iff hi₀],
                    by simp [mapGadgetVert_eq_even_iff hi₀]⟩)
                have h1 := hdeg_map_inj G.edges (mapGadgetVert m G.numVertices i₀ 1) (2 + 2 * i₀) 0
                  (fun e _ => ⟨by simp [mapGadgetVert_eq_even_iff hi₀],
                    by simp [mapGadgetVert_eq_even_iff hi₀]⟩)
                have h2 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i₀ 2) (2 + 2 * i₀)
                  (fun e _ => ⟨by simp [mapGadgetVert_eq_even_iff hi₀],
                    by simp [mapGadgetVert_eq_even_iff hi₀]⟩)
                rw [h0, h1, h2, hd0, hd1]; omega
              rw [hsum_single (List.range m) i₀ _ List.nodup_range (List.mem_range.mpr hi₀)
                hzero_other, hval_i₀, pow_succ, mul_comm]
              exact Nat.mul_le_mul_left (m ^ γ) hm
            · have hodd : v = 2 + 2 * i₀ + 1 := by omega
              have hzero_other : ∀ i ∈ List.range m, i ≠ i₀ →
                  (([(i, 0), (i, 1), (i, 2)] : List (ℕ × ℕ)).map fun ij =>
                    (G.edges.map fun e =>
                      (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
                       mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
                      (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 =
                        v then 1 else 0)) 0).sum = 0 := by
                intro i _ hne
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [hodd]
                have h0 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i 0)
                  (2 + 2 * i₀ + 1) (fun e _ => ⟨by simp [mapGadgetVert_eq_odd_iff hi₀, hne],
                    by simp [mapGadgetVert_eq_odd_iff hi₀, hne]⟩)
                have h1 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i 1)
                  (2 + 2 * i₀ + 1) (fun e _ => ⟨by simp [mapGadgetVert_eq_odd_iff hi₀, hne],
                    by simp [mapGadgetVert_eq_odd_iff hi₀, hne]⟩)
                have h2 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i 2)
                  (2 + 2 * i₀ + 1) (fun e _ => ⟨by simp [mapGadgetVert_eq_odd_iff hi₀, hne],
                    by simp [mapGadgetVert_eq_odd_iff hi₀, hne]⟩)
                rw [h0, h1, h2]
              have hval_i₀ :
                  (([(i₀, 0), (i₀, 1), (i₀, 2)] : List (ℕ × ℕ)).map fun ij =>
                    (G.edges.map fun e =>
                      (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
                       mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
                      (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 =
                        v then 1 else 0)) 0).sum = 2 * m ^ γ := by
                simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
                rw [hodd]
                have h0 := hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i₀ 0)
                  (2 + 2 * i₀ + 1) (fun e _ => ⟨by simp [mapGadgetVert_eq_odd_iff hi₀],
                    by simp [mapGadgetVert_eq_odd_iff hi₀]⟩)
                have h1 := hdeg_map_inj G.edges (mapGadgetVert m G.numVertices i₀ 1)
                  (2 + 2 * i₀ + 1) 1 (fun e _ => ⟨by simp [mapGadgetVert_eq_odd_iff hi₀],
                    by simp [mapGadgetVert_eq_odd_iff hi₀]⟩)
                have h2 := hdeg_map_inj G.edges (mapGadgetVert m G.numVertices i₀ 2)
                  (2 + 2 * i₀ + 1) 0 (fun e _ => ⟨by simp [mapGadgetVert_eq_odd_iff hi₀],
                    by simp [mapGadgetVert_eq_odd_iff hi₀]⟩)
                rw [h0, h1, h2, hd0, hd1]; omega
              rw [hsum_single (List.range m) i₀ _ List.nodup_range (List.mem_range.mpr hi₀)
                hzero_other, hval_i₀, pow_succ, mul_comm]
              exact Nat.mul_le_mul_left (m ^ γ) hm
          · -- Internal vertex of a unique copy `(i₀, j₀)` with `vPrev ≥ 3`.
            have hv_ge : 2 + 2 * m ≤ v := by omega
            have hG_gt2 : 0 < G.numVertices - 2 := by
              by_contra h0; have : G.numVertices - 2 = 0 := by omega
              rw [this, mul_zero, add_zero] at hv; omega
            set off := v - (2 + 2 * m)
            set idx₀ := off / (G.numVertices - 2)
            set u₀ := off % (G.numVertices - 2) + 2
            have hidx₀ : idx₀ < 3 * m := by
              have hlt : off < 3 * m * (G.numVertices - 2) := by dsimp only [off, m] at *; omega
              exact (Nat.div_lt_iff_lt_mul hG_gt2).mpr hlt
            have hu₀_lt : u₀ < G.numVertices := by
              have := Nat.mod_lt off hG_gt2; omega
            have hu₀_ge : 2 ≤ u₀ := by omega
            set i₀ := idx₀ / 3
            set j₀ := idx₀ % 3
            have hi₀ : i₀ < m := by omega
            have hj₀ : j₀ < 3 := by omega
            have hv_form : v = 2 + 2 * m + (3 * i₀ + j₀) * (G.numVertices - 2) + (u₀ - 2) := by
              have h1 : idx₀ * (G.numVertices - 2) + off % (G.numVertices - 2) = off := by
                rw [mul_comm]; exact Nat.div_add_mod off (G.numVertices - 2)
              have h2 : 3 * i₀ + j₀ = idx₀ := Nat.div_add_mod idx₀ 3
              have hu_sub : u₀ - 2 = off % (G.numVertices - 2) := by omega
              rw [h2, hu_sub, add_assoc (2 + 2 * m), h1]
              dsimp only [off]
              omega
            have hzero_other : ∀ i ∈ List.range m, i ≠ i₀ →
                (([(i, 0), (i, 1), (i, 2)] : List (ℕ × ℕ)).map fun ij =>
                  (G.edges.map fun e =>
                    (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
                     mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
                    (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 =
                      v then 1 else 0)) 0).sum = 0 := by
              intro i hi hne
              have hi_lt : i < m := List.mem_range.mp hi
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have hzero_j : ∀ j < 3, (G.edges.map fun e =>
                  (mapGadgetVert m G.numVertices i j e.1,
                   mapGadgetVert m G.numVertices i j e.2)).foldl
                  (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 =
                    v then 1 else 0)) 0 = 0 := by
                intro j hj
                refine hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i j) v fun e he => ?_
                obtain ⟨he1, he2, _⟩ := hGinv.2.2.2.1 e he
                change e.1 < G.numVertices at he1
                change e.2 < G.numVertices at he2
                rw [hv_form]
                exact ⟨fun h => hne ((mapGadgetVert_eq_internal_iff hi_lt hj hj₀ he1 hu₀_ge
                  hu₀_lt).mp h).1, fun h => hne ((mapGadgetVert_eq_internal_iff hi_lt hj hj₀ he2
                  hu₀_ge hu₀_lt).mp h).1⟩
              rw [hzero_j 0 (by omega), hzero_j 1 (by omega), hzero_j 2 (by omega)]
            have hval_i₀ :
                (([(i₀, 0), (i₀, 1), (i₀, 2)] : List (ℕ × ℕ)).map fun ij =>
                  (G.edges.map fun e =>
                    (mapGadgetVert m G.numVertices ij.1 ij.2 e.1,
                     mapGadgetVert m G.numVertices ij.1 ij.2 e.2)).foldl
                    (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 =
                      v then 1 else 0)) 0).sum ≤ m ^ γ := by
              have hmatch : ∀ j < 3, (G.edges.map fun e =>
                  (mapGadgetVert m G.numVertices i₀ j e.1,
                   mapGadgetVert m G.numVertices i₀ j e.2)).foldl
                  (fun acc e => acc + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) 0 =
                  if j = j₀ then vertexDegree ⟨G.numVertices, G.edges,
                    G.commodities⟩ u₀ else 0 := by
                intro j hj
                rw [vertexDegree_eq_foldl]
                split_ifs with hjj
                · subst hjj
                  refine hdeg_map_inj G.edges (mapGadgetVert m G.numVertices i₀ j₀) v u₀
                    fun e he => ?_
                  obtain ⟨he1, he2, _⟩ := hGinv.2.2.2.1 e he
                  change e.1 < G.numVertices at he1
                  change e.2 < G.numVertices at he2
                  rw [hv_form]
                  exact ⟨by rw [mapGadgetVert_eq_internal_iff hi₀ hj₀ hj₀ he1 hu₀_ge hu₀_lt]; simp,
                    by rw [mapGadgetVert_eq_internal_iff hi₀ hj₀ hj₀ he2 hu₀_ge hu₀_lt]; simp⟩
                · refine hdeg_map_zero G.edges (mapGadgetVert m G.numVertices i₀ j) v
                    fun e he => ?_
                  obtain ⟨he1, he2, _⟩ := hGinv.2.2.2.1 e he
                  change e.1 < G.numVertices at he1
                  change e.2 < G.numVertices at he2
                  rw [hv_form]
                  exact ⟨fun h => hjj ((mapGadgetVert_eq_internal_iff hi₀ hj hj₀ he1 hu₀_ge
                    hu₀_lt).mp h).2.1, fun h => hjj ((mapGadgetVert_eq_internal_iff hi₀ hj hj₀ he2
                    hu₀_ge hu₀_lt).mp h).2.1⟩
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              rw [hmatch 0 (by omega), hmatch 1 (by omega), hmatch 2 (by omega)]
              have := hdle u₀ hu₀_lt
              split_ifs <;> omega
            rw [hsum_single (List.range m) i₀ _ List.nodup_range (List.mem_range.mpr hi₀)
              hzero_other]
            exact hval_i₀.trans (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega))

/-- Exact maximum degree `Δ(G_γ) = m ^ γ` for all `m ≥ 2` and `γ : ℕ`. -/
theorem maxDegree_iterateGadget_eq (F : Compact3CNF) (hm : 2 ≤ F.clauses.length) (γ : ℕ) :
    maxDegree ⟨(iterateGadget F γ).numVertices,
      (iterateGadget F γ).edges, (iterateGadget F γ).commodities⟩ = F.clauses.length ^ γ := by
  set N : EncodedNetwork := ⟨(iterateGadget F γ).numVertices,
    (iterateGadget F γ).edges, (iterateGadget F γ).commodities⟩
  obtain ⟨hd0, _, hdle⟩ := vertexDegree_iterateGadget F hm γ
  have hinv := iterateGadget_invariants F γ
  have h0_lt : 0 < N.numVertices := by
    have : 2 ≤ N.numVertices := hinv.1
    omega
  have hfold : ∀ (l : List ℕ) (acc : ℕ),
      (∀ v ∈ l, vertexDegree N v ≤ F.clauses.length ^ γ) →
      acc ≤ F.clauses.length ^ γ →
      l.foldl (fun a v => max a (vertexDegree N v)) acc ≤ F.clauses.length ^ γ ∧
      (∀ v ∈ l, vertexDegree N v ≤ l.foldl (fun a v => max a (vertexDegree N v)) acc) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact ⟨hacc, fun _ h => by cases h⟩
    | cons x xs ih =>
        intro acc hl hacc
        rw [List.foldl_cons]
        have hstep := ih (max acc (vertexDegree N x))
          (fun v hv => hl v (List.mem_cons_of_mem _ hv))
          (max_le hacc (hl x List.mem_cons_self))
        refine ⟨hstep.1, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · have hmono : ∀ (ys : List ℕ) (a : ℕ),
              a ≤ ys.foldl (fun b y => max b (vertexDegree N y)) a := by
            intro ys
            induction ys with
            | nil => intro a; exact le_rfl
            | cons y ys ihy =>
                intro a; rw [List.foldl_cons]
                exact (le_max_left a _).trans (ihy _)
          exact (le_max_right acc _).trans (hmono xs _)
        · exact hstep.2 v hv'
  obtain ⟨hle, hge⟩ := hfold (List.range N.numVertices) 0
    (fun v hv => hdle v (List.mem_range.mp hv)) (Nat.zero_le _)
  rw [maxDegree_eq_foldl]
  exact le_antisymm hle (hd0 ▸ hge 0 (List.mem_range.mpr h0_lt))

end Papers.arxiv_2009_12291
