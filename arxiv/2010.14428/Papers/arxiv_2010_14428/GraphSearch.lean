module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas B. Martinsen, Anastasios M. Lekkas,
   Sébastien Gros, "Optimal model-based trajectory planning with static polygonal constraints",
   arXiv:2010.14428 (v1), https://arxiv.org/abs/2010.14428, DOI:
   https://doi.org/10.1109/TCST.2021.3094617. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_14428.ValueFunction
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Fintype.Basic

/-!
# Best-First Graph Search and Global Optimality for Triangle-Sequence Planning

Formalizes the search termination conditions (Theorem 1, Eq. `(9)`), the best-first graph search
procedure (Algorithm 1), the frontier prefix invariant (Lemma 4), finite termination under
Assumption 3, and global optimality (Theorem 2) from Section 2 (`content/method.tex`) of
Martinsen–Lekkas–Gros (`arXiv:2010.14428v1`).

## Main declarations

* `Papers.arxiv_2010_14428.ControlProblem.optimal_termination_junction`,
  `Papers.arxiv_2010_14428.ControlProblem.optimal_termination_jointInf`,
  `Papers.arxiv_2010_14428.ControlProblem.optimal_termination_infHeuristic`,
  `Papers.arxiv_2010_14428.ControlProblem.optimal_termination_zeroHeuristic`:
  Repaired Theorem 1 (Eq. `(9)`).
* `Papers.arxiv_2010_14428.PlannerState`, `Papers.arxiv_2010_14428.PlannerState.init`,
  `Papers.arxiv_2010_14428.PlannerState.initWithGoalCheck`,
  `Papers.arxiv_2010_14428.popMinBy`, `Papers.arxiv_2010_14428.StepOutcome`,
  `Papers.arxiv_2010_14428.alg1Step`, `Papers.arxiv_2010_14428.alg1Run`:
  Algorithm 1.
* `Papers.arxiv_2010_14428.IsMinimalGoalWalk`, `Papers.arxiv_2010_14428.ValidFrontierSeq`,
  `Papers.arxiv_2010_14428.AlgInvariant`, `Papers.arxiv_2010_14428.algInvariant_init`,
  `Papers.arxiv_2010_14428.algInvariant_initWithGoalCheck`,
  `Papers.arxiv_2010_14428.algInvariant_step`:
  Repaired Lemma 4.
* `Papers.arxiv_2010_14428.simplePotential`, `Papers.arxiv_2010_14428.simplePotential_step_lt`,
  `Papers.arxiv_2010_14428.alg1Run_terminates`:
  Termination under Assumption 3.
* `Papers.arxiv_2010_14428.optimal_algorithm_of_step`,
  `Papers.arxiv_2010_14428.ControlProblem.jointInfLowerBound_sound`,
  `Papers.arxiv_2010_14428.ControlProblem.alg1_optimal_for_controlProblem`:
  Repaired Theorem 2 and end-to-end instantiation on `ControlProblem`.

## Source correspondence

* `content/method.tex`:
  - Theorem 1 (Eq. `(9)`): `optimal_termination_junction`, `optimal_termination_jointInf`,
    `optimal_termination_infHeuristic`, `optimal_termination_zeroHeuristic`.
  - Algorithm 1: `PlannerState`, `PlannerState.init`, `PlannerState.initWithGoalCheck`,
    `popMinBy`, `StepOutcome`, `alg1Step`, `alg1Run`.
  - Lemma 4: `IsMinimalGoalWalk`, `ValidFrontierSeq`, `AlgInvariant`, `algInvariant_init`,
    `algInvariant_initWithGoalCheck`, `algInvariant_step`.
  - Assumption 3 termination: `simplePotential`, `simplePotential_step_lt`, `alg1Run_terminates`.
  - Theorem 2: `optimal_algorithm_of_step`, `ControlProblem.jointInfLowerBound_sound`,
    `ControlProblem.alg1_optimal_for_controlProblem`.
-/

public section

namespace Papers.arxiv_2010_14428

section OptimalTermination

variable {State U Tri : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]

/-- Repaired Theorem 1 (junction-state form): if `Q(x₀, S*, x_f) ≤ V(x₀, S') + h(x(t_M), x_f)` for
a feasible trajectory `(x, u, t)` on `S' ++ R` reaching `x_f` in an autonomous problem with
admissible heuristic `h`, then `S*` has cost no greater than `(x, u, t)`. -/
theorem ControlProblem.optimal_termination_junction {P : ControlProblem State U Tri}
    (hAut : P.IsAutonomous) {h : State → State → ℝ} (hAd : P.IsAdmissibleHeuristic h)
    {x₀ x_f : State} {S_star S' R : List Tri} (hS' : S' ≠ []) (hR : R ≠ [])
    {x : ℝ → State} {u : ℝ → U} {t : Fin ((S' ++ R).length + 1) → ℝ}
    (htraj : FeasibleTraj P x₀ (S' ++ R) x u t)
    (hfin : x (t (Fin.last (S' ++ R).length)) = x_f)
    (hterm : P.fixedValue x₀ S_star x_f ≤
      P.freeLowerBoundAt h x₀ S' (x (t ⟨S'.length, by rw [List.length_append]; omega⟩)) x_f) :
    P.fixedValue x₀ S_star x_f ≤ (trajCost P (S' ++ R) x u t : EReal) :=
  hterm.trans (P.fixedValue_ge_junction_lowerBound hAut hAd hS' hR htraj hfin)

/-- Repaired Theorem 1 (joint interface infimum form): if
`Q(x₀, S*, x_f) ≤ \inf_{x_M} (Q(x₀, S', x_M) + h(x_M, x_f))` (Eq. `(9)`), then no non-empty
suffix extension `S' ++ R` improves upon `S*`. -/
theorem ControlProblem.optimal_termination_jointInf {P : ControlProblem State U Tri}
    (hAut : P.IsAutonomous) {h : State → State → ℝ} (hAd : P.IsAdmissibleHeuristic h)
    {x₀ x_f : State} {S_star S' : List Tri} (hS' : S' ≠ [])
    (hterm : P.fixedValue x₀ S_star x_f ≤ P.jointInfLowerBound h x₀ S' x_f)
    {R : List Tri} (hR : R ≠ []) :
    P.fixedValue x₀ S_star x_f ≤ P.fixedValue x₀ (S' ++ R) x_f :=
  hterm.trans (P.fixedValue_ge_jointInfLowerBound hAut hAd x₀ x_f hS' hR)

/-- Repaired Theorem 1 (terminal-triangle infimum form): if
`Q(x₀, S*, x_f) ≤ V(x₀, S') + \inf_{x_M ∈ T_{M-1}} h(x_M, x_f)`, then no non-empty suffix
extension `S' ++ R` improves upon `S*`. -/
theorem ControlProblem.optimal_termination_infHeuristic {P : ControlProblem State U Tri}
    (hAut : P.IsAutonomous) {h : State → State → ℝ} (hAd : P.IsAdmissibleHeuristic h)
    {x₀ x_f : State} {S_star S' : List Tri} (hS' : S' ≠ [])
    (hterm : P.fixedValue x₀ S_star x_f ≤
      P.freeValue x₀ S' + (⨅ x_M ∈ P.triRegion (S'.getLast hS'), (h x_M x_f : EReal)))
    {R : List Tri} (hR : R ≠ []) :
    P.fixedValue x₀ S_star x_f ≤ P.fixedValue x₀ (S' ++ R) x_f :=
  hterm.trans (P.fixedValue_ge_infHeuristicLowerBound hAut hAd x₀ x_f hS' hR)

/-- Theorem 1 for the zero heuristic (`h = 0`): under non-negative running cost,
`Q(x₀, S*, x_f) ≤ V(x₀, S')` implies `Q(x₀, S*, x_f) ≤ Q(x₀, S' ++ R, x_f)`. -/
theorem ControlProblem.optimal_termination_zeroHeuristic {P : ControlProblem State U Tri}
    (hJ : P.NonnegCost) {x₀ x_f : State} {S_star S' : List Tri} (hS' : S' ≠ [])
    (hterm : P.fixedValue x₀ S_star x_f ≤ P.freeValue x₀ S') (R : List Tri) :
    P.fixedValue x₀ S_star x_f ≤ P.fixedValue x₀ (S' ++ R) x_f :=
  hterm.trans (P.fixedValue_ge_freeValue_of_zero_heuristic hJ x₀ x_f hS' R)

end OptimalTermination

section Algorithm1

variable {Tri : Type*}

/-- Search state of Algorithm 1: frontier `openList` of incomplete triangle sequences, incumbent
best complete sequence `bestSeq`, and its cost `bestCost`. -/
@[ext]
structure PlannerState (Tri : Type*) where
  /-- Frontier of incomplete triangle sequences awaiting expansion. -/
  openList : List (List Tri)
  /-- Best complete triangle sequence found so far (`none` if none has been reached). -/
  bestSeq : Option (List Tri)
  /-- Cost `Q(x₀, S*, x_f)` of the incumbent sequence (`⊤` when `bestSeq = none`). -/
  bestCost : EReal

/-- Initial search state `open_list = {[T₀]}`, `S* = none`, `bestCost = ⊤` (Algorithm 1). -/
noncomputable def PlannerState.init (T₀ : Tri) : PlannerState Tri :=
  ⟨[[T₀]], none, ⊤⟩

/-- Definitional unfolding of `PlannerState.init`. -/
lemma PlannerState.init_def (T₀ : Tri) :
    PlannerState.init T₀ = ⟨[[T₀]], none, ⊤⟩ := by
  rfl

/-- Frontier of `PlannerState.init`. -/
@[simp]
lemma PlannerState.init_openList (T₀ : Tri) :
    (PlannerState.init T₀).openList = [[T₀]] := by
  rfl

/-- Incumbent sequence of `PlannerState.init`. -/
@[simp]
lemma PlannerState.init_bestSeq (T₀ : Tri) :
    (PlannerState.init T₀).bestSeq = none := by
  rfl

/-- Incumbent cost of `PlannerState.init`. -/
@[simp]
lemma PlannerState.init_bestCost (T₀ : Tri) :
    (PlannerState.init T₀).bestCost = ⊤ := by
  rfl

/-- Initial search state that immediately records `[T₀]` as complete if `isGoal T₀ = true`, and
otherwise matches `PlannerState.init T₀`. -/
noncomputable def PlannerState.initWithGoalCheck (isGoal : Tri → Bool) (costQ : List Tri → EReal)
    (T₀ : Tri) : PlannerState Tri :=
  if isGoal T₀ then ⟨[], some [T₀], costQ [T₀]⟩ else ⟨[[T₀]], none, ⊤⟩

/-- Definitional unfolding of `PlannerState.initWithGoalCheck`. -/
lemma PlannerState.initWithGoalCheck_def (isGoal : Tri → Bool) (costQ : List Tri → EReal)
    (T₀ : Tri) :
    PlannerState.initWithGoalCheck isGoal costQ T₀ =
      if isGoal T₀ then ⟨[], some [T₀], costQ [T₀]⟩ else ⟨[[T₀]], none, ⊤⟩ := by
  rfl

/-- Simplification of `PlannerState.initWithGoalCheck` when `T₀` is a goal triangle. -/
@[simp]
lemma PlannerState.initWithGoalCheck_of_goal {isGoal : Tri → Bool} {costQ : List Tri → EReal}
    {T₀ : Tri} (hg : isGoal T₀ = true) :
    PlannerState.initWithGoalCheck isGoal costQ T₀ = ⟨[], some [T₀], costQ [T₀]⟩ := by
  simp [PlannerState.initWithGoalCheck_def, hg]

/-- Simplification of `PlannerState.initWithGoalCheck` when `T₀` is not a goal triangle. -/
@[simp]
lemma PlannerState.initWithGoalCheck_of_not_goal {isGoal : Tri → Bool} {costQ : List Tri → EReal}
    {T₀ : Tri} (hg : isGoal T₀ = false) :
    PlannerState.initWithGoalCheck isGoal costQ T₀ = PlannerState.init T₀ := by
  simp [PlannerState.initWithGoalCheck_def, PlannerState.init_def, hg]

/-- Pops a sequence `S` from `L` minimizing `lb S`, returning `some (S, rest)` with `S :: rest` a
permutation of `L`, or `none` if `L = []`. -/
noncomputable def popMinBy (lb : List Tri → EReal) :
    List (List Tri) → Option (List Tri × List (List Tri))
  | [] => none
  | S :: L =>
    match popMinBy lb L with
    | none => some (S, [])
    | some (S_min, rest) =>
      if lb S ≤ lb S_min then
        some (S, S_min :: rest)
      else
        some (S_min, S :: rest)

/-- `popMinBy` on the empty list returns `none`. -/
@[simp]
lemma popMinBy_nil (lb : List Tri → EReal) :
    popMinBy lb [] = none := by
  rfl

/-- `popMinBy` returns `none` if and only if the input list is empty. -/
@[simp]
lemma popMinBy_eq_none_iff {lb : List Tri → EReal} {L : List (List Tri)} :
    popMinBy lb L = none ↔ L = [] := by
  cases L with
  | nil => simp [popMinBy]
  | cons S tail =>
    simp only [popMinBy, reduceCtorEq, iff_false]
    cases popMinBy lb tail with
    | none => simp
    | some p =>
      by_cases hle : lb S ≤ lb p.1 <;> simp [hle]

/-- Any result `popMinBy lb L = some (S, rest)` yields a permutation `S :: rest` of `L`. -/
lemma popMinBy_perm {lb : List Tri → EReal} {L : List (List Tri)} {S : List Tri}
    {rest : List (List Tri)} (hpop : popMinBy lb L = some (S, rest)) :
    (S :: rest).Perm L := by
  induction L generalizing S rest with
  | nil => simp at hpop
  | cons head tail ih =>
    simp only [popMinBy] at hpop
    cases htail : popMinBy lb tail with
    | none =>
      rw [htail] at hpop
      simp only [Option.some.injEq, Prod.mk.injEq] at hpop
      have hnil : tail = [] := popMinBy_eq_none_iff.mp htail
      rw [← hpop.1, ← hpop.2, hnil]
    | some p =>
      rw [htail] at hpop
      have ih_perm : (p.1 :: p.2).Perm tail := ih htail
      by_cases hle : lb head ≤ lb p.1
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
        rw [← hpop.1, ← hpop.2]
        exact ih_perm.cons head
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
        rw [← hpop.1, ← hpop.2]
        exact (List.Perm.swap p.1 head p.2).symm.trans (ih_perm.cons head)

/-- The sequence popped by `popMinBy` belongs to `L`. -/
lemma popMinBy_mem {lb : List Tri → EReal} {L : List (List Tri)} {S : List Tri}
    {rest : List (List Tri)} (hpop : popMinBy lb L = some (S, rest)) :
    S ∈ L :=
  (popMinBy_perm hpop).mem_iff.mp List.mem_cons_self

/-- Membership equivalence for `popMinBy`: `X ∈ L ↔ X = S ∨ X ∈ rest`. -/
lemma popMinBy_mem_iff {lb : List Tri → EReal} {L : List (List Tri)} {S : List Tri}
    {rest : List (List Tri)} (hpop : popMinBy lb L = some (S, rest)) (X : List Tri) :
    X ∈ L ↔ X = S ∨ X ∈ rest := by
  rw [← (popMinBy_perm hpop).mem_iff, List.mem_cons]

/-- The sequence `S` popped by `popMinBy` minimizes `lb` over all elements of `L`. -/
lemma popMinBy_min {lb : List Tri → EReal} {L : List (List Tri)} {S : List Tri}
    {rest : List (List Tri)} (hpop : popMinBy lb L = some (S, rest)) :
    ∀ S' ∈ L, lb S ≤ lb S' := by
  induction L generalizing S rest with
  | nil => simp at hpop
  | cons head tail ih =>
    simp only [popMinBy] at hpop
    cases htail : popMinBy lb tail with
    | none =>
      rw [htail] at hpop
      simp only [Option.some.injEq, Prod.mk.injEq] at hpop
      have hnil : tail = [] := popMinBy_eq_none_iff.mp htail
      rw [← hpop.1, hnil]
      intro S' hS'
      simp only [List.mem_singleton] at hS'
      rw [hS']
    | some p =>
      rw [htail] at hpop
      have ih_min := ih htail
      by_cases hle : lb head ≤ lb p.1
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
        rw [← hpop.1]
        intro S' hS'
        rcases List.mem_cons.mp hS' with rfl | hmem
        · exact le_rfl
        · exact hle.trans (ih_min S' hmem)
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hpop
        rw [← hpop.1]
        intro S' hS'
        rcases List.mem_cons.mp hS' with rfl | hmem
        · exact le_of_not_ge hle
        · exact ih_min S' hmem

/-- Outcome of a single `while`-loop iteration in Algorithm 1. -/
inductive StepOutcome (Tri : Type*) where
  /-- Search terminated with incumbent sequence `bestSeq` and cost `bestCost`. -/
  | terminated (bestSeq : Option (List Tri)) (bestCost : EReal)
  /-- Search continues with updated planner state `next`. -/
  | continue (next : PlannerState Tri)

/-- Candidate neighbor triangles of `S.getLast`, filtering out already-visited triangles when
`simpleOnly = true` (Assumption 3). -/
def expandCandidates [DecidableEq Tri] (simpleOnly : Bool) (neighbors : Tri → List Tri)
    (S : List Tri) : List Tri :=
  match S.getLast? with
  | none => []
  | some T_last =>
    let nbrs := neighbors T_last
    if simpleOnly then nbrs.filter (fun T_n ↦ decide (T_n ∉ S)) else nbrs

/-- Definitional unfolding of `expandCandidates`. -/
lemma expandCandidates_def [DecidableEq Tri] (simpleOnly : Bool) (neighbors : Tri → List Tri)
    (S : List Tri) :
    expandCandidates simpleOnly neighbors S =
      match S.getLast? with
      | none => []
      | some T_last =>
        let nbrs := neighbors T_last
        if simpleOnly then nbrs.filter (fun T_n ↦ decide (T_n ∉ S)) else nbrs := by
  rfl

/-- Membership characterization of `expandCandidates` on a non-empty sequence `S`. -/
lemma mem_expandCandidates_iff [DecidableEq Tri] {simpleOnly : Bool} {neighbors : Tri → List Tri}
    {S : List Tri} (hS : S ≠ []) (T_n : Tri) :
    T_n ∈ expandCandidates simpleOnly neighbors S ↔
      T_n ∈ neighbors (S.getLast hS) ∧ (simpleOnly = true → T_n ∉ S) := by
  rw [expandCandidates_def, List.getLast?_eq_some_getLast hS]
  cases simpleOnly <;> simp

/-- Inner-loop update of Algorithm 1 for a single neighbor `T_n` of `S`
(`content/method.tex:299-306`). -/
noncomputable def expandNeighbor (isGoal : Tri → Bool) (costQ : List Tri → EReal)
    (S : List Tri) (st : PlannerState Tri) (T_n : Tri) : PlannerState Tri :=
  let S_n := S ++ [T_n]
  if isGoal T_n then
    let c_n := costQ S_n
    if c_n < st.bestCost then
      { st with bestSeq := some S_n, bestCost := c_n }
    else
      st
  else
    { st with openList := S_n :: st.openList }

/-- Definitional unfolding of `expandNeighbor`. -/
lemma expandNeighbor_def (isGoal : Tri → Bool) (costQ : List Tri → EReal)
    (S : List Tri) (st : PlannerState Tri) (T_n : Tri) :
    expandNeighbor isGoal costQ S st T_n =
      let S_n := S ++ [T_n]
      if isGoal T_n then
        let c_n := costQ S_n
        if c_n < st.bestCost then
          { st with bestSeq := some S_n, bestCost := c_n }
        else
          st
      else
        { st with openList := S_n :: st.openList } := by
  rfl

/-- Folds `expandNeighbor` across a list of candidate neighbors `nbrs`. -/
noncomputable def expandNeighbors (isGoal : Tri → Bool) (costQ : List Tri → EReal)
    (S : List Tri) (nbrs : List Tri) (st : PlannerState Tri) : PlannerState Tri :=
  nbrs.foldl (expandNeighbor isGoal costQ S) st

/-- Definitional unfolding of `expandNeighbors`. -/
lemma expandNeighbors_def (isGoal : Tri → Bool) (costQ : List Tri → EReal)
    (S : List Tri) (nbrs : List Tri) (st : PlannerState Tri) :
    expandNeighbors isGoal costQ S nbrs st =
      nbrs.foldl (expandNeighbor isGoal costQ S) st := by
  rfl

/-- One iteration of Algorithm 1: pops the minimum-lower-bound sequence `S` from `st.openList`,
terminates when `openList` is empty or `st.bestCost ≤ lb S` (Eq. `(9)`), and otherwise expands all
candidate neighbors of `S`. -/
noncomputable def alg1Step [DecidableEq Tri] (simpleOnly : Bool := false)
    (neighbors : Tri → List Tri) (isGoal : Tri → Bool) (lb : List Tri → EReal)
    (costQ : List Tri → EReal) (st : PlannerState Tri) : StepOutcome Tri :=
  match popMinBy lb st.openList with
  | none => .terminated st.bestSeq st.bestCost
  | some (S, rest) =>
    if st.bestSeq.isSome && decide (st.bestCost ≤ lb S) then
      .terminated st.bestSeq st.bestCost
    else
      let nbrs := expandCandidates simpleOnly neighbors S
      let st₀ : PlannerState Tri := ⟨rest, st.bestSeq, st.bestCost⟩
      .continue (expandNeighbors isGoal costQ S nbrs st₀)

/-- Definitional unfolding of `alg1Step`. -/
lemma alg1Step_def [DecidableEq Tri] (simpleOnly : Bool) (neighbors : Tri → List Tri)
    (isGoal : Tri → Bool) (lb : List Tri → EReal) (costQ : List Tri → EReal)
    (st : PlannerState Tri) :
    alg1Step simpleOnly neighbors isGoal lb costQ st =
      match popMinBy lb st.openList with
      | none => .terminated st.bestSeq st.bestCost
      | some (S, rest) =>
        if st.bestSeq.isSome && decide (st.bestCost ≤ lb S) then
          .terminated st.bestSeq st.bestCost
        else
          let nbrs := expandCandidates simpleOnly neighbors S
          let st₀ : PlannerState Tri := ⟨rest, st.bestSeq, st.bestCost⟩
          .continue (expandNeighbors isGoal costQ S nbrs st₀) := by
  rfl

/-- Fuel-bounded execution of Algorithm 1, running up to `fuel` steps and returning
`(bestSeq, bestCost)`. -/
noncomputable def alg1Run [DecidableEq Tri] (fuel : ℕ) (simpleOnly : Bool := false)
    (neighbors : Tri → List Tri) (isGoal : Tri → Bool) (lb : List Tri → EReal)
    (costQ : List Tri → EReal) (st : PlannerState Tri) : Option (List Tri) × EReal :=
  match fuel with
  | 0 => (st.bestSeq, st.bestCost)
  | fuel + 1 =>
    match alg1Step simpleOnly neighbors isGoal lb costQ st with
    | .terminated bestSeq bestCost => (bestSeq, bestCost)
    | .continue next => alg1Run fuel simpleOnly neighbors isGoal lb costQ next

/-- Zero-fuel base equation for `alg1Run`. -/
@[simp]
lemma alg1Run_zero [DecidableEq Tri] (simpleOnly : Bool) (neighbors : Tri → List Tri)
    (isGoal : Tri → Bool) (lb : List Tri → EReal) (costQ : List Tri → EReal)
    (st : PlannerState Tri) :
    alg1Run 0 simpleOnly neighbors isGoal lb costQ st = (st.bestSeq, st.bestCost) := by
  rfl

/-- Successor-fuel unfolding for `alg1Run`. -/
@[simp]
lemma alg1Run_succ [DecidableEq Tri] (fuel : ℕ) (simpleOnly : Bool) (neighbors : Tri → List Tri)
    (isGoal : Tri → Bool) (lb : List Tri → EReal) (costQ : List Tri → EReal)
    (st : PlannerState Tri) :
    alg1Run (fuel + 1) simpleOnly neighbors isGoal lb costQ st =
      match alg1Step simpleOnly neighbors isGoal lb costQ st with
      | .terminated bestSeq bestCost => (bestSeq, bestCost)
      | .continue next => alg1Run fuel simpleOnly neighbors isGoal lb costQ next := by
  rfl

end Algorithm1

section InvariantAndOptimality

variable {Tri : Type*}

/-- A non-empty walk `W` in `adj` starting at `T₀` and visiting a goal triangle (`isGoal`) for the
first time at its final entry. -/
def IsMinimalGoalWalk (adj : SimpleGraph Tri) (T₀ : Tri) (isGoal : Tri → Bool)
    (W : List Tri) : Prop :=
  ∃ hW : W ≠ [],
    W.head hW = T₀ ∧
    W.IsChain adj.Adj ∧
    isGoal (W.getLast hW) = true ∧
    ∀ i (hi : i + 1 < W.length), isGoal W[i] = false

/-- Definitional unfolding of `IsMinimalGoalWalk`. -/
lemma isMinimalGoalWalk_def (adj : SimpleGraph Tri) (T₀ : Tri) (isGoal : Tri → Bool)
    (W : List Tri) :
    IsMinimalGoalWalk adj T₀ isGoal W =
      ∃ hW : W ≠ [],
        W.head hW = T₀ ∧
        W.IsChain adj.Adj ∧
        isGoal (W.getLast hW) = true ∧
        ∀ i (hi : i + 1 < W.length), isGoal W[i] = false := by
  rfl

/-- Frontier invariant for incomplete sequences in `openList`: non-empty walks from `T₀` in `adj`
that have not yet reached any goal triangle (and are duplicate-free when `simpleOnly = true`). -/
def ValidFrontierSeq (adj : SimpleGraph Tri) (T₀ : Tri) (isGoal : Tri → Bool)
    (simpleOnly : Bool) (S : List Tri) : Prop :=
  ∃ hS : S ≠ [],
    S.head hS = T₀ ∧
    S.IsChain adj.Adj ∧
    (∀ x ∈ S, isGoal x = false) ∧
    (simpleOnly = true → S.Nodup)

/-- Definitional unfolding of `ValidFrontierSeq`. -/
lemma validFrontierSeq_def (adj : SimpleGraph Tri) (T₀ : Tri) (isGoal : Tri → Bool)
    (simpleOnly : Bool) (S : List Tri) :
    ValidFrontierSeq adj T₀ isGoal simpleOnly S =
      ∃ hS : S ≠ [],
        S.head hS = T₀ ∧
        S.IsChain adj.Adj ∧
        (∀ x ∈ S, isGoal x = false) ∧
        (simpleOnly = true → S.Nodup) := by
  rfl

/-- Repaired Lemma 4 loop invariant for Algorithm 1:
(a) `bestSeq = none → bestCost = ⊤`, and `bestSeq = some S* → bestCost = costQ S*` with `S*` a
    minimal goal walk (duplicate-free when `simpleOnly = true`);
(b) every sequence in `st.openList` is a valid incomplete frontier walk;
(c) every minimal goal walk `W` (duplicate-free when `simpleOnly = true`) either has a prefix in
    `st.openList` or satisfies `st.bestCost ≤ costQ W`. -/
def AlgInvariant (adj : SimpleGraph Tri) (T₀ : Tri) (isGoal : Tri → Bool)
    (costQ : List Tri → EReal) (simpleOnly : Bool) (st : PlannerState Tri) : Prop :=
  (st.bestSeq = none → st.bestCost = ⊤) ∧
  (∀ S_star, st.bestSeq = some S_star →
    st.bestCost = costQ S_star ∧
    IsMinimalGoalWalk adj T₀ isGoal S_star ∧
    (simpleOnly = true → S_star.Nodup)) ∧
  (∀ S ∈ st.openList, ValidFrontierSeq adj T₀ isGoal simpleOnly S) ∧
  (∀ W, IsMinimalGoalWalk adj T₀ isGoal W → (simpleOnly = true → W.Nodup) →
    (∃ S' ∈ st.openList, S' <+: W) ∨ st.bestCost ≤ costQ W)

/-- Definitional unfolding of `AlgInvariant`. -/
lemma algInvariant_def (adj : SimpleGraph Tri) (T₀ : Tri) (isGoal : Tri → Bool)
    (costQ : List Tri → EReal) (simpleOnly : Bool) (st : PlannerState Tri) :
    AlgInvariant adj T₀ isGoal costQ simpleOnly st =
      ((st.bestSeq = none → st.bestCost = ⊤) ∧
      (∀ S_star, st.bestSeq = some S_star →
        st.bestCost = costQ S_star ∧
        IsMinimalGoalWalk adj T₀ isGoal S_star ∧
        (simpleOnly = true → S_star.Nodup)) ∧
      (∀ S ∈ st.openList, ValidFrontierSeq adj T₀ isGoal simpleOnly S) ∧
      (∀ W, IsMinimalGoalWalk adj T₀ isGoal W → (simpleOnly = true → W.Nodup) →
        (∃ S' ∈ st.openList, S' <+: W) ∨ st.bestCost ≤ costQ W)) := by
  rfl

private lemma singleton_validFrontierSeq {adj : SimpleGraph Tri} {T₀ : Tri} {isGoal : Tri → Bool}
    (hnot : isGoal T₀ = false) (simpleOnly : Bool) :
    ValidFrontierSeq adj T₀ isGoal simpleOnly [T₀] := by
  rw [validFrontierSeq_def]
  refine ⟨List.cons_ne_nil T₀ [], rfl, List.isChain_singleton T₀, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    rwa [hx]
  · intro _
    exact List.nodup_singleton T₀

private lemma singleton_isMinimalGoalWalk {adj : SimpleGraph Tri} {T₀ : Tri} {isGoal : Tri → Bool}
    (hgoal : isGoal T₀ = true) :
    IsMinimalGoalWalk adj T₀ isGoal [T₀] := by
  rw [isMinimalGoalWalk_def]
  refine ⟨List.cons_ne_nil T₀ [], rfl, List.isChain_singleton T₀, hgoal, ?_⟩
  intro i hi
  simp at hi

/-- Initial invariant (Lemma 4 base case) for `PlannerState.init T₀` when `T₀` is not a goal
triangle (`x_f ∉ T₀`). -/
theorem algInvariant_init (adj : SimpleGraph Tri) {T₀ : Tri} {isGoal : Tri → Bool}
    (hnot : isGoal T₀ = false) (costQ : List Tri → EReal) (simpleOnly : Bool) :
    AlgInvariant adj T₀ isGoal costQ simpleOnly (PlannerState.init T₀) := by
  rw [algInvariant_def, PlannerState.init_def]
  refine ⟨fun _ ↦ rfl, fun S_star h ↦ by simp at h, ?_, ?_⟩
  · intro S hS
    simp only [List.mem_singleton] at hS
    rw [hS]
    exact singleton_validFrontierSeq hnot simpleOnly
  · intro W hWalk _
    obtain ⟨hW, hhead, _, _, _⟩ := hWalk
    left
    refine ⟨[T₀], List.mem_singleton.mpr rfl, ?_⟩
    cases W with
    | nil => exact absurd rfl hW
    | cons w ws =>
      simp only [List.head_cons] at hhead
      rw [hhead]
      exact ⟨ws, rfl⟩

/-- Unconditional initial invariant for `PlannerState.initWithGoalCheck`. -/
theorem algInvariant_initWithGoalCheck (adj : SimpleGraph Tri) (T₀ : Tri) (isGoal : Tri → Bool)
    (costQ : List Tri → EReal) (simpleOnly : Bool) :
    AlgInvariant adj T₀ isGoal costQ simpleOnly
      (PlannerState.initWithGoalCheck isGoal costQ T₀) := by
  cases hg : isGoal T₀
  · rw [PlannerState.initWithGoalCheck_of_not_goal hg]
    exact algInvariant_init adj hg costQ simpleOnly
  · rw [PlannerState.initWithGoalCheck_of_goal hg, algInvariant_def]
    refine ⟨fun h ↦ by simp at h, ?_, fun S hS ↦ by simp at hS, ?_⟩
    · intro S_star hS
      simp only [Option.some.injEq] at hS
      rw [← hS]
      exact ⟨rfl, singleton_isMinimalGoalWalk hg, fun _ ↦ List.nodup_singleton T₀⟩
    · intro W hWalk _
      obtain ⟨hW, hhead, _, _, hmin⟩ := hWalk
      right
      have hlen1 : W.length ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have h0 := hmin 0 (by omega)
        have hw0 : W[0] = W.head hW := (List.head_eq_getElem hW).symm
        rw [hw0, hhead, hg] at h0
        simp at h0
      cases W with
      | nil => exact absurd rfl hW
      | cons w ws =>
        cases ws with
        | nil =>
          simp only [List.head_cons] at hhead
          rw [hhead]
        | cons w₂ ws₂ =>
          simp at hlen1

private lemma validFrontierSeq_append_not_goal {adj : SimpleGraph Tri} {T₀ : Tri}
    {isGoal : Tri → Bool} {simpleOnly : Bool} {S : List Tri}
    (hS_valid : ValidFrontierSeq adj T₀ isGoal simpleOnly S) {T_n : Tri}
    (hadj : adj.Adj (S.getLast (by obtain ⟨h, _⟩ := hS_valid; exact h)) T_n)
    (hnot : isGoal T_n = false) (hnodup : simpleOnly = true → T_n ∉ S) :
    ValidFrontierSeq adj T₀ isGoal simpleOnly (S ++ [T_n]) := by
  obtain ⟨hS, hhead, hchain, hall_not, hs_nodup⟩ := hS_valid
  rw [validFrontierSeq_def]
  refine ⟨List.append_ne_nil_of_left_ne_nil hS [T_n], ?_, ?_, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hS, hhead]
  · refine hchain.append (List.isChain_singleton T_n) fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast hS, Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rwa [← hx, ← hy]
  · intro x hx
    rcases List.mem_append.mp hx with hmem | hmem
    · exact hall_not x hmem
    · rw [List.mem_singleton.mp hmem]; exact hnot
  · intro hsimp
    rw [List.nodup_append]
    refine ⟨hs_nodup hsimp, List.nodup_singleton T_n, fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton.mp hb] at hab
    exact hnodup hsimp (hab ▸ ha)

private lemma isMinimalGoalWalk_append_goal {adj : SimpleGraph Tri} {T₀ : Tri}
    {isGoal : Tri → Bool} {simpleOnly : Bool} {S : List Tri}
    (hS_valid : ValidFrontierSeq adj T₀ isGoal simpleOnly S) {T_n : Tri}
    (hadj : adj.Adj (S.getLast (by obtain ⟨h, _⟩ := hS_valid; exact h)) T_n)
    (hgoal : isGoal T_n = true) :
    IsMinimalGoalWalk adj T₀ isGoal (S ++ [T_n]) := by
  obtain ⟨hS, hhead, hchain, hall_not, _⟩ := hS_valid
  rw [isMinimalGoalWalk_def]
  refine ⟨List.append_ne_nil_of_left_ne_nil hS [T_n], ?_, ?_, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hS, hhead]
  · refine hchain.append (List.isChain_singleton T_n) fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast hS, Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    rwa [← hx, ← hy]
  · rw [List.getLast_append_singleton]; exact hgoal
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    have hi_lt : i < S.length := by omega
    rw [List.getElem_append_left hi_lt]
    exact hall_not S[i] (List.getElem_mem hi_lt)

private lemma expandNeighbor_openList_of_goal {isGoal : Tri → Bool} {costQ : List Tri → EReal}
    {S : List Tri} {st : PlannerState Tri} {T_n : Tri} (hg : isGoal T_n = true) :
    (expandNeighbor isGoal costQ S st T_n).openList = st.openList := by
  rw [expandNeighbor_def]
  simp only [hg, ↓reduceIte]
  split_ifs <;> rfl

private lemma expandNeighbors_bestCost_le {isGoal : Tri → Bool} {costQ : List Tri → EReal}
    {S : List Tri} {nbrs : List Tri} {st : PlannerState Tri} :
    (expandNeighbors isGoal costQ S nbrs st).bestCost ≤ st.bestCost := by
  rw [expandNeighbors_def]
  induction nbrs generalizing st with
  | nil => exact le_rfl
  | cons T_n tl ih =>
    simp only [List.foldl_cons]
    refine (ih (st := expandNeighbor isGoal costQ S st T_n)).trans ?_
    rw [expandNeighbor_def]
    dsimp only
    cases isGoal T_n
    · exact le_rfl
    · simp only [↓reduceIte]
      by_cases hlt : costQ (S ++ [T_n]) < st.bestCost
      · simp only [hlt, ↓reduceIte]; exact hlt.le
      · simp only [hlt, ↓reduceIte]; exact le_rfl

private lemma expandNeighbors_bestCost_le_of_mem {isGoal : Tri → Bool} {costQ : List Tri → EReal}
    {S : List Tri} {nbrs : List Tri} {st : PlannerState Tri} {T_n : Tri}
    (hmem : T_n ∈ nbrs) (hgoal : isGoal T_n = true) :
    (expandNeighbors isGoal costQ S nbrs st).bestCost ≤ costQ (S ++ [T_n]) := by
  rw [expandNeighbors_def]
  induction nbrs generalizing st with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · have h1 : (expandNeighbor isGoal costQ S st T_n).bestCost ≤ costQ (S ++ [T_n]) := by
        rw [expandNeighbor_def]
        simp only [hgoal, ↓reduceIte]
        by_cases hlt : costQ (S ++ [T_n]) < st.bestCost
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          exact le_of_not_gt hlt
      exact (expandNeighbors_bestCost_le (isGoal := isGoal) (costQ := costQ) (S := S)
        (nbrs := tl)).trans h1
    · exact ih hmem_tl

private lemma expandNeighbors_mem_openList_iff {isGoal : Tri → Bool} {costQ : List Tri → EReal}
    {S : List Tri} {nbrs : List Tri} {st : PlannerState Tri} {X : List Tri} :
    X ∈ (expandNeighbors isGoal costQ S nbrs st).openList ↔
      X ∈ st.openList ∨ ∃ T_n ∈ nbrs, isGoal T_n = false ∧ X = S ++ [T_n] := by
  rw [expandNeighbors_def]
  induction nbrs generalizing st with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (st := expandNeighbor isGoal costQ S st hd)]
    cases hg : isGoal hd
    · rw [expandNeighbor_def]
      simp only [hg, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro ((rfl | hmem) | ⟨T_n, hmem, hnot, rfl⟩)
        · exact Or.inr ⟨hd, Or.inl rfl, hg, rfl⟩
        · exact Or.inl hmem
        · exact Or.inr ⟨T_n, Or.inr hmem, hnot, rfl⟩
      · rintro (hmem | ⟨T_n, rfl | hmem, hnot, rfl⟩)
        · exact Or.inl (Or.inr hmem)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨T_n, hmem, hnot, rfl⟩
    · rw [expandNeighbor_openList_of_goal hg]
      constructor
      · rintro (hmem | ⟨T_n, hmem, hnot, rfl⟩)
        · exact Or.inl hmem
        · exact Or.inr ⟨T_n, List.mem_cons_of_mem hd hmem, hnot, rfl⟩
      · rintro (hmem | ⟨T_n, hmem, hnot, rfl⟩)
        · exact Or.inl hmem
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · simp [hg] at hnot
          · exact Or.inr ⟨T_n, hmem', hnot, rfl⟩

private lemma expandNeighbors_incumbent_inv {adj : SimpleGraph Tri} {T₀ : Tri}
    {isGoal : Tri → Bool} {costQ : List Tri → EReal} {simpleOnly : Bool} {S : List Tri}
    (hS_valid : ValidFrontierSeq adj T₀ isGoal simpleOnly S)
    {nbrs : List Tri}
    (hnbr_adj : ∀ T_n ∈ nbrs,
      adj.Adj (S.getLast (by obtain ⟨h, _⟩ := hS_valid; exact h)) T_n ∧
        (simpleOnly = true → T_n ∉ S))
    {st : PlannerState Tri}
    (hnone : st.bestSeq = none → st.bestCost = ⊤)
    (hsome : ∀ S_star, st.bestSeq = some S_star →
      st.bestCost = costQ S_star ∧
      IsMinimalGoalWalk adj T₀ isGoal S_star ∧
      (simpleOnly = true → S_star.Nodup)) :
    let st' := expandNeighbors isGoal costQ S nbrs st
    (st'.bestSeq = none → st'.bestCost = ⊤) ∧
    (∀ S_star, st'.bestSeq = some S_star →
      st'.bestCost = costQ S_star ∧
      IsMinimalGoalWalk adj T₀ isGoal S_star ∧
      (simpleOnly = true → S_star.Nodup)) := by
  rw [expandNeighbors_def]
  induction nbrs generalizing st with
  | nil => exact ⟨hnone, hsome⟩
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    refine ih (fun T_n hmem ↦ hnbr_adj T_n (List.mem_cons_of_mem hd hmem)) ?_ ?_
    · cases hg : isGoal hd
      · rw [expandNeighbor_def]
        simp only [hg, Bool.false_eq_true, ↓reduceIte]
        exact hnone
      · by_cases hlt : costQ (S ++ [hd]) < st.bestCost
        · rw [expandNeighbor_def]
          simp [hg, hlt]
        · rw [expandNeighbor_def]
          simp only [hg, ↓reduceIte, hlt]
          exact hnone
    · intro S_star hS_star
      cases hg : isGoal hd
      · rw [expandNeighbor_def] at hS_star ⊢
        simp only [hg, Bool.false_eq_true, ↓reduceIte] at hS_star ⊢
        exact hsome S_star hS_star
      · by_cases hlt : costQ (S ++ [hd]) < st.bestCost
        · rw [expandNeighbor_def] at hS_star ⊢
          simp only [hg, ↓reduceIte, hlt, Option.some.injEq] at hS_star ⊢
          rw [← hS_star]
          obtain ⟨hadj, hnotS⟩ := hnbr_adj hd List.mem_cons_self
          have ⟨_, _, _, _, hs_nodup⟩ := hS_valid
          refine ⟨rfl, isMinimalGoalWalk_append_goal hS_valid hadj hg, fun hsimp ↦ ?_⟩
          rw [List.nodup_append]
          refine ⟨hs_nodup hsimp, List.nodup_singleton hd, fun a ha b hb hab ↦ ?_⟩
          rw [List.mem_singleton.mp hb] at hab
          exact hnotS hsimp (hab ▸ ha)
        · rw [expandNeighbor_def] at hS_star ⊢
          simp only [hg, ↓reduceIte, hlt] at hS_star ⊢
          exact hsome S_star hS_star

private lemma prefix_extend_of_minimalGoalWalk {adj : SimpleGraph Tri} {T₀ : Tri}
    {isGoal : Tri → Bool} {simpleOnly : Bool} {S W : List Tri}
    (hS_valid : ValidFrontierSeq adj T₀ isGoal simpleOnly S)
    (hWalk : IsMinimalGoalWalk adj T₀ isGoal W)
    (hpref : S <+: W) :
    ∃ (hlt : S.length < W.length),
      adj.Adj (S.getLast (by obtain ⟨h, _⟩ := hS_valid; exact h)) W[S.length] ∧
      S ++ [W[S.length]] <+: W ∧
      (isGoal W[S.length] = true → S ++ [W[S.length]] = W) := by
  obtain ⟨hS, _, _, hall_not, _⟩ := hS_valid
  obtain ⟨hW, _, hchain, hgoal, hmin⟩ := hWalk
  obtain ⟨R, rfl⟩ := hpref
  have hR_ne : R ≠ [] := by
    intro hnil
    subst hnil
    simp only [List.append_nil] at hgoal
    have h1 := hall_not (S.getLast hS) (List.getLast_mem hS)
    rw [hgoal] at h1
    simp at h1
  have hR_pos : 0 < R.length := List.length_pos_of_ne_nil hR_ne
  have hlt : S.length < (S ++ R).length := by rw [List.length_append]; omega
  have hlen_pos : 0 < S.length := List.length_pos_of_ne_nil hS
  have hlast_eq : S.getLast hS = (S ++ R)[S.length - 1] := by
    rw [List.getLast_eq_getElem hS, List.getElem_append_left (by omega)]
  have hnext_eq : (S ++ R)[S.length] = R[0] := by
    rw [List.getElem_append_right le_rfl]
    simp
  have hadj : adj.Adj (S.getLast hS) (S ++ R)[S.length] := by
    rw [hlast_eq]
    have hrel := List.isChain_iff_getElem.mp hchain (S.length - 1) (by omega)
    have hidx : S.length - 1 + 1 = S.length := by omega
    simpa only [hidx] using hrel
  have hpref' : S ++ [(S ++ R)[S.length]] <+: S ++ R := by
    rw [hnext_eq]
    cases R with
    | nil => exact absurd rfl hR_ne
    | cons r rs =>
      simp only [List.getElem_cons_zero]
      exact ⟨rs, by simp⟩
  refine ⟨hlt, hadj, hpref', fun hg ↦ ?_⟩
  have hR_len : R.length = 1 := by
    by_contra hneq
    have hlt2 : S.length + 1 < (S ++ R).length := by rw [List.length_append]; omega
    have h0 := hmin S.length hlt2
    rw [hg] at h0
    simp at h0
  cases R with
  | nil => exact absurd rfl hR_ne
  | cons r rs =>
    cases rs with
    | nil => simp [hnext_eq]
    | cons r₂ rs₂ => simp at hR_len

/-- Step preservation of `AlgInvariant` (Lemma 4 inductive step) whenever `neighbors` enumerates
the neighbors of each triangle in `adj`. -/
theorem algInvariant_step [DecidableEq Tri] {adj : SimpleGraph Tri} {T₀ : Tri}
    {isGoal : Tri → Bool} {costQ : List Tri → EReal} {simpleOnly : Bool}
    {neighbors : Tri → List Tri} (hnbr : ∀ u v, v ∈ neighbors u ↔ adj.Adj u v)
    {lb : List Tri → EReal} {st st' : PlannerState Tri}
    (hinv : AlgInvariant adj T₀ isGoal costQ simpleOnly st)
    (hstep : alg1Step simpleOnly neighbors isGoal lb costQ st = .continue st') :
    AlgInvariant adj T₀ isGoal costQ simpleOnly st' := by
  rw [alg1Step_def] at hstep
  cases hpop : popMinBy lb st.openList with
  | none =>
    rw [hpop] at hstep
    simp at hstep
  | some p =>
    rcases p with ⟨S, rest⟩
    rw [hpop] at hstep
    dsimp only at hstep
    by_cases hstop : (st.bestSeq.isSome && decide (st.bestCost ≤ lb S)) = true
    · simp [hstop] at hstep
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte, StepOutcome.continue.injEq] at hstep
      rw [← hstep]
      obtain ⟨hnone, hsome, hfront, hcov⟩ := hinv
      have hS_mem : S ∈ st.openList := popMinBy_mem hpop
      have hS_valid : ValidFrontierSeq adj T₀ isGoal simpleOnly S := hfront S hS_mem
      have ⟨hS, _, _, _, _⟩ := hS_valid
      let nbrs := expandCandidates simpleOnly neighbors S
      have hnbr_adj : ∀ T_n ∈ nbrs,
          adj.Adj (S.getLast hS) T_n ∧ (simpleOnly = true → T_n ∉ S) := by
        intro T_n hmem
        rw [mem_expandCandidates_iff hS] at hmem
        exact ⟨(hnbr _ _).mp hmem.1, hmem.2⟩
      have hinc := expandNeighbors_incumbent_inv (isGoal := isGoal) (costQ := costQ)
        (st := (⟨rest, st.bestSeq, st.bestCost⟩ : PlannerState Tri))
        hS_valid hnbr_adj hnone hsome
      rw [algInvariant_def]
      refine ⟨hinc.1, hinc.2, ?_, ?_⟩
      · intro X hX
        rw [expandNeighbors_mem_openList_iff] at hX
        rcases hX with hrest | ⟨T_n, hmem, hnot, rfl⟩
        · have hX_mem : X ∈ st.openList := (popMinBy_mem_iff hpop X).mpr (Or.inr hrest)
          exact hfront X hX_mem
        · obtain ⟨hadj, hnotS⟩ := hnbr_adj T_n hmem
          exact validFrontierSeq_append_not_goal hS_valid hadj hnot hnotS
      · intro W hWalk hW_nodup
        rcases hcov W hWalk hW_nodup with ⟨S', hS'_mem, hpref⟩ | hdom
        · rcases (popMinBy_mem_iff hpop S').mp hS'_mem with hEq | hrest
          · subst hEq
            obtain ⟨hlt, hadj, hpref', hgoal_eq⟩ :=
              prefix_extend_of_minimalGoalWalk hS_valid hWalk hpref
            let T_next := W[S'.length]
            have hT_mem : T_next ∈ nbrs := by
              rw [mem_expandCandidates_iff hS]
              refine ⟨(hnbr _ _).mpr hadj, fun hsimp ↦ ?_⟩
              have hnodup' : (S' ++ [T_next]).Nodup := (hW_nodup hsimp).sublist hpref'.sublist
              rw [List.nodup_append] at hnodup'
              intro hmemS
              exact hnodup'.2.2 T_next hmemS T_next (List.mem_singleton.mpr rfl) rfl
            cases hg : isGoal T_next
            · left
              refine ⟨S' ++ [T_next], ?_, hpref'⟩
              rw [expandNeighbors_mem_openList_iff]
              exact Or.inr ⟨T_next, hT_mem, hg, rfl⟩
            · right
              have heqW : S' ++ [T_next] = W := hgoal_eq hg
              rw [← heqW]
              exact expandNeighbors_bestCost_le_of_mem hT_mem hg
          · left
            refine ⟨S', ?_, hpref⟩
            rw [expandNeighbors_mem_openList_iff]
            exact Or.inl hrest
        · right
          exact expandNeighbors_bestCost_le.trans hdom

/-- Repaired Theorem 2: when `alg1Step` terminates with `some S*` from a state satisfying
`AlgInvariant`, and `lb` is a valid lower bound on `costQ` for non-empty prefixes of minimal goal
walks, `S*` is a minimal goal walk achieving minimum cost `costQ S*` among all minimal goal walks
(duplicate-free when `simpleOnly = true`). -/
theorem optimal_algorithm_of_step [DecidableEq Tri] {adj : SimpleGraph Tri} {T₀ : Tri}
    {isGoal : Tri → Bool} {costQ : List Tri → EReal} {simpleOnly : Bool}
    {neighbors : Tri → List Tri} {lb : List Tri → EReal} {st : PlannerState Tri}
    {S_star : List Tri} {c : EReal}
    (hinv : AlgInvariant adj T₀ isGoal costQ simpleOnly st)
    (hsound : ∀ S' W, S' ≠ [] → S' <+: W → IsMinimalGoalWalk adj T₀ isGoal W →
      (simpleOnly = true → W.Nodup) → lb S' ≤ costQ W)
    (hterm : alg1Step simpleOnly neighbors isGoal lb costQ st = .terminated (some S_star) c) :
    c = costQ S_star ∧
    IsMinimalGoalWalk adj T₀ isGoal S_star ∧
    (simpleOnly = true → S_star.Nodup) ∧
    ∀ W, IsMinimalGoalWalk adj T₀ isGoal W → (simpleOnly = true → W.Nodup) →
      costQ S_star ≤ costQ W := by
  obtain ⟨_, hsome, hfront, hcov⟩ := hinv
  rw [alg1Step_def] at hterm
  cases hpop : popMinBy lb st.openList with
  | none =>
    rw [hpop] at hterm
    simp only [StepOutcome.terminated.injEq] at hterm
    rcases hterm with ⟨hseq, rfl⟩
    obtain ⟨hcost, hwalk, hnodup⟩ := hsome S_star hseq
    refine ⟨hcost, hwalk, hnodup, fun W hW hW_nodup ↦ ?_⟩
    rw [← hcost]
    rcases hcov W hW hW_nodup with ⟨S', hS', _⟩ | hdom
    · rw [popMinBy_eq_none_iff.mp hpop] at hS'
      simp at hS'
    · exact hdom
  | some p =>
    rcases p with ⟨S, rest⟩
    rw [hpop] at hterm
    dsimp only at hterm
    by_cases hstop : (st.bestSeq.isSome && decide (st.bestCost ≤ lb S)) = true
    · simp only [hstop, ↓reduceIte, StepOutcome.terminated.injEq] at hterm
      rcases hterm with ⟨hseq, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hstop
      obtain ⟨hcost, hwalk, hnodup⟩ := hsome S_star hseq
      refine ⟨hcost, hwalk, hnodup, fun W hW hW_nodup ↦ ?_⟩
      rw [← hcost]
      rcases hcov W hW hW_nodup with ⟨S', hS', hpref⟩ | hdom
      · obtain ⟨hS'_ne, _⟩ := hfront S' hS'
        exact hstop.2.trans
          ((popMinBy_min hpop S' hS').trans (hsound S' W hS'_ne hpref hW hW_nodup))
      · exact hdom
    · simp [hstop] at hterm

end InvariantAndOptimality

section FiniteTermination

variable {Tri : Type*}

/-- Termination potential for `simpleOnly = true` (Assumption 3) on a triangulation of `N`
triangles: each frontier path `S` has weight `(N + 1) ^ (N - S.length)`. -/
def simplePotential (N : ℕ) (L : List (List Tri)) : ℕ :=
  (L.map fun S ↦ (N + 1) ^ (N - S.length)).sum

/-- Definitional unfolding of `simplePotential`. -/
lemma simplePotential_def (N : ℕ) (L : List (List Tri)) :
    simplePotential N L = (L.map fun S ↦ (N + 1) ^ (N - S.length)).sum := by
  rfl

private lemma simplePotential_perm {N : ℕ} {L₁ L₂ : List (List Tri)} (hperm : L₁.Perm L₂) :
    simplePotential N L₁ = simplePotential N L₂ :=
  (hperm.map _).sum_eq

private lemma simplePotential_expandNeighbors_le {N : ℕ} {isGoal : Tri → Bool}
    {costQ : List Tri → EReal} {S : List Tri} {nbrs : List Tri} {st : PlannerState Tri} :
    simplePotential N (expandNeighbors isGoal costQ S nbrs st).openList ≤
      nbrs.length * (N + 1) ^ (N - (S.length + 1)) + simplePotential N st.openList := by
  rw [expandNeighbors_def]
  induction nbrs generalizing st with
  | nil => simp [simplePotential_def]
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    refine (ih (st := expandNeighbor isGoal costQ S st hd)).trans ?_
    cases hg : isGoal hd
    · rw [expandNeighbor_def]
      simp only [hg, Bool.false_eq_true, ↓reduceIte, simplePotential_def, List.map_cons,
        List.sum_cons, List.length_append, List.length_singleton]
      ring_nf
      exact le_rfl
    · rw [expandNeighbor_openList_of_goal hg]
      have hnonneg : 0 ≤ (N + 1) ^ (N - (S.length + 1)) := Nat.zero_le _
      linarith

/-- Under Assumption 3 (`simpleOnly = true`) on a finite triangulation `[Fintype Tri]`, every
`.continue` transition of `alg1Step` preserves duplicate-freeness of frontier paths and strictly
decreases `simplePotential (Fintype.card Tri) st.openList`. -/
theorem simplePotential_step_lt [Fintype Tri] [DecidableEq Tri] {neighbors : Tri → List Tri}
    (hnbr_nodup : ∀ T, (neighbors T).Nodup)
    {isGoal : Tri → Bool} {lb : List Tri → EReal} {costQ : List Tri → EReal}
    {st st' : PlannerState Tri}
    (hopen : ∀ S ∈ st.openList, S ≠ [] ∧ S.Nodup)
    (hstep : alg1Step true neighbors isGoal lb costQ st = .continue st') :
    (∀ S ∈ st'.openList, S ≠ [] ∧ S.Nodup) ∧
    simplePotential (Fintype.card Tri) st'.openList <
      simplePotential (Fintype.card Tri) st.openList := by
  set N := Fintype.card Tri
  rw [alg1Step_def] at hstep
  cases hpop : popMinBy lb st.openList with
  | none =>
    rw [hpop] at hstep
    simp at hstep
  | some p =>
    rcases p with ⟨S, rest⟩
    rw [hpop] at hstep
    dsimp only at hstep
    by_cases hstop : (st.bestSeq.isSome && decide (st.bestCost ≤ lb S)) = true
    · simp [hstop] at hstep
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte, StepOutcome.continue.injEq] at hstep
      rw [← hstep]
      have hS_mem : S ∈ st.openList := popMinBy_mem hpop
      obtain ⟨hS_ne, hS_nodup⟩ := hopen S hS_mem
      let nbrs := expandCandidates true neighbors S
      change (∀ X ∈ (expandNeighbors isGoal costQ S nbrs
            (⟨rest, st.bestSeq, st.bestCost⟩ : PlannerState Tri)).openList,
          X ≠ [] ∧ X.Nodup) ∧
        simplePotential N (expandNeighbors isGoal costQ S nbrs
          (⟨rest, st.bestSeq, st.bestCost⟩ : PlannerState Tri)).openList <
        simplePotential N st.openList
      have hnbrs_nodup : nbrs.Nodup := by
        dsimp [nbrs]
        rw [expandCandidates_def, List.getLast?_eq_some_getLast hS_ne]
        dsimp only
        exact (hnbr_nodup _).filter _
      have hnbrs_notS : ∀ T_n ∈ nbrs, T_n ∉ S := by
        intro T_n hmem
        exact ((mem_expandCandidates_iff hS_ne T_n).mp hmem).2 rfl
      refine ⟨?_, ?_⟩
      · intro X hX
        rw [expandNeighbors_mem_openList_iff] at hX
        rcases hX with hrest | ⟨T_n, hmem, _, rfl⟩
        · exact hopen X ((popMinBy_mem_iff hpop X).mpr (Or.inr hrest))
        · refine ⟨List.append_ne_nil_of_left_ne_nil hS_ne [T_n], ?_⟩
          rw [List.nodup_append]
          refine ⟨hS_nodup, List.nodup_singleton T_n, fun a ha b hb hab ↦ ?_⟩
          rw [List.mem_singleton.mp hb] at hab
          exact hnbrs_notS T_n hmem (hab ▸ ha)
      · have hperm_pot : simplePotential N st.openList =
            (N + 1) ^ (N - S.length) + simplePotential N rest := by
          rw [← simplePotential_perm (popMinBy_perm hpop)]
          simp [simplePotential_def]
        have hS_len_pos : 1 ≤ S.length := List.length_pos_of_ne_nil hS_ne
        have hS_len_le : S.length ≤ N := hS_nodup.length_le_card
        have hexp_le : simplePotential N
              (expandNeighbors isGoal costQ S nbrs
                (⟨rest, st.bestSeq, st.bestCost⟩ : PlannerState Tri)).openList ≤
            nbrs.length * (N + 1) ^ (N - (S.length + 1)) + simplePotential N rest :=
          simplePotential_expandNeighbors_le
        rw [hperm_pot]
        rcases Nat.eq_or_lt_of_le hS_len_le with hfull | hlt
        · have hnbrs_nil : nbrs = [] := by
            cases hnb : nbrs with
            | nil => rfl
            | cons T_n tl =>
              exfalso
              have hmem_nb : T_n ∈ nbrs := by rw [hnb]; exact List.mem_cons_self
              have hnot_in : T_n ∉ S := hnbrs_notS T_n hmem_nb
              have hnodup2 : (T_n :: S).Nodup := List.nodup_cons.mpr ⟨hnot_in, hS_nodup⟩
              have hlen2 : (T_n :: S).length ≤ N := hnodup2.length_le_card
              simp only [List.length_cons, hfull] at hlen2
              omega
          have hlen0 : nbrs.length = 0 := by rw [hnbrs_nil]; rfl
          rw [hlen0, Nat.zero_mul, Nat.zero_add] at hexp_le
          have hpos : 0 < (N + 1) ^ (N - S.length) := Nat.pow_pos (Nat.succ_pos N)
          omega
        · have hnbrs_len : nbrs.length ≤ N := hnbrs_nodup.length_le_card
          have hpow_eq : (N + 1) ^ (N - S.length) = (N + 1) * (N + 1) ^ (N - (S.length + 1)) := by
            have hd : N - S.length = (N - (S.length + 1)) + 1 := by omega
            rw [hd, pow_succ']
          have hpow_pos : 0 < (N + 1) ^ (N - (S.length + 1)) := Nat.pow_pos (Nat.succ_pos N)
          have hmul_lt : nbrs.length * (N + 1) ^ (N - (S.length + 1)) <
              (N + 1) * (N + 1) ^ (N - (S.length + 1)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hnbrs_len) hpow_pos
          omega

private def ReachesTerm [DecidableEq Tri] (simpleOnly : Bool) (neighbors : Tri → List Tri)
    (isGoal : Tri → Bool) (lb : List Tri → EReal) (costQ : List Tri → EReal) :
    ℕ → PlannerState Tri → Prop
  | 0, _ => False
  | f + 1, s =>
    match alg1Step simpleOnly neighbors isGoal lb costQ s with
    | .terminated _ _ => True
    | .continue next => ReachesTerm simpleOnly neighbors isGoal lb costQ f next

private lemma reachesTerm_add [DecidableEq Tri] {simpleOnly : Bool} {neighbors : Tri → List Tri}
    {isGoal : Tri → Bool} {lb : List Tri → EReal} {costQ : List Tri → EReal} :
    ∀ (f k : ℕ) (s : PlannerState Tri),
      ReachesTerm simpleOnly neighbors isGoal lb costQ f s →
      ReachesTerm simpleOnly neighbors isGoal lb costQ (f + k) s
  | 0, _, _, h => False.elim h
  | f + 1, k, s, h => by
    have hadd : f + 1 + k = f + k + 1 := by omega
    rw [hadd]
    simp only [ReachesTerm] at h ⊢
    cases hs : alg1Step simpleOnly neighbors isGoal lb costQ s with
    | terminated _ _ => trivial
    | «continue» next =>
      rw [hs] at h
      exact reachesTerm_add f k next h

private lemma alg1Run_add_eq_of_reachesTerm [DecidableEq Tri] {simpleOnly : Bool}
    {neighbors : Tri → List Tri} {isGoal : Tri → Bool} {lb : List Tri → EReal}
    {costQ : List Tri → EReal} :
    ∀ (f k : ℕ) (s : PlannerState Tri),
      ReachesTerm simpleOnly neighbors isGoal lb costQ f s →
      alg1Run (f + k) simpleOnly neighbors isGoal lb costQ s =
        alg1Run f simpleOnly neighbors isGoal lb costQ s
  | 0, _, _, h => False.elim h
  | f + 1, k, s, h => by
    have hadd : f + 1 + k = f + k + 1 := by omega
    rw [hadd, alg1Run_succ, alg1Run_succ]
    simp only [ReachesTerm] at h
    cases hs : alg1Step simpleOnly neighbors isGoal lb costQ s with
    | terminated bs bc => rfl
    | «continue» next =>
      rw [hs] at h
      exact alg1Run_add_eq_of_reachesTerm f k next h

private lemma alg1Run_terminates_aux [Fintype Tri] [DecidableEq Tri] {adj : SimpleGraph Tri}
    {T₀ : Tri} {neighbors : Tri → List Tri} (hnbr : ∀ u v, v ∈ neighbors u ↔ adj.Adj u v)
    (hnbr_nodup : ∀ T, (neighbors T).Nodup)
    {isGoal : Tri → Bool} {lb : List Tri → EReal} {costQ : List Tri → EReal}
    {st : PlannerState Tri} (hinv : AlgInvariant adj T₀ isGoal costQ true st)
    (hopen : ∀ S ∈ st.openList, S ≠ [] ∧ S.Nodup) :
    ∃ st_k bestSeq bestCost,
      AlgInvariant adj T₀ isGoal costQ true st_k ∧
      alg1Step true neighbors isGoal lb costQ st_k = .terminated bestSeq bestCost ∧
      ReachesTerm true neighbors isGoal lb costQ
        (simplePotential (Fintype.card Tri) st.openList + 1) st ∧
      alg1Run (simplePotential (Fintype.card Tri) st.openList + 1) true neighbors isGoal lb costQ
        st = (bestSeq, bestCost) := by
  generalize hpot : simplePotential (Fintype.card Tri) st.openList = m
  induction m using Nat.strong_induction_on generalizing st with
  | ind m ih =>
    rw [alg1Run_succ]
    cases hstep : alg1Step true neighbors isGoal lb costQ st with
    | terminated bestSeq bestCost =>
      refine ⟨st, bestSeq, bestCost, hinv, hstep, ?_, rfl⟩
      simp [ReachesTerm, hstep]
    | «continue» next =>
      have hinv' := algInvariant_step hnbr hinv hstep
      obtain ⟨hopen', hlt⟩ := simplePotential_step_lt hnbr_nodup hopen hstep
      rw [hpot] at hlt
      obtain ⟨st_k, bestSeq, bestCost, hinv_k, hterm_k, hreach_k, hrun_k⟩ :=
        ih (simplePotential (Fintype.card Tri) next.openList) hlt hinv' hopen' rfl
      have hfuel_ge : simplePotential (Fintype.card Tri) next.openList + 1 ≤ m := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hfuel_ge
      refine ⟨st_k, bestSeq, bestCost, hinv_k, hterm_k, ?_, ?_⟩
      · simp only [ReachesTerm, hstep, hd]
        exact reachesTerm_add _ d next hreach_k
      · rw [hd]
        dsimp only
        rw [alg1Run_add_eq_of_reachesTerm _ d next hreach_k]
        exact hrun_k

/-- Fuel-bounded `alg1Run` with fuel `simplePotential (Fintype.card Tri) st.openList + 1` always
reaches a terminating state `st_k` (preserving `AlgInvariant` when `neighbors` matches `adj`). -/
theorem alg1Run_terminates [Fintype Tri] [DecidableEq Tri] {adj : SimpleGraph Tri} {T₀ : Tri}
    {neighbors : Tri → List Tri} (hnbr : ∀ u v, v ∈ neighbors u ↔ adj.Adj u v)
    (hnbr_nodup : ∀ T, (neighbors T).Nodup)
    {isGoal : Tri → Bool} {lb : List Tri → EReal} {costQ : List Tri → EReal}
    {st : PlannerState Tri} (hinv : AlgInvariant adj T₀ isGoal costQ true st)
    (hopen : ∀ S ∈ st.openList, S ≠ [] ∧ S.Nodup) :
    ∃ st_k bestSeq bestCost,
      AlgInvariant adj T₀ isGoal costQ true st_k ∧
      alg1Step true neighbors isGoal lb costQ st_k = .terminated bestSeq bestCost ∧
      alg1Run (simplePotential (Fintype.card Tri) st.openList + 1) true neighbors isGoal lb costQ
        st = (bestSeq, bestCost) := by
  obtain ⟨st_k, bestSeq, bestCost, hinv_k, hterm_k, _, hrun_k⟩ :=
    alg1Run_terminates_aux hnbr hnbr_nodup hinv hopen
  exact ⟨st_k, bestSeq, bestCost, hinv_k, hterm_k, hrun_k⟩

end FiniteTermination

section ControlProblemInstantiation

variable {State U Tri : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]

private lemma jointInfLowerBound_le_fixedValue_self {P : ControlProblem State U Tri}
    {h : State → State → ℝ} (hAd : P.IsAdmissibleHeuristic h) (x₀ x_f : State)
    {W : List Tri} (hW : W ≠ []) :
    P.jointInfLowerBound h x₀ W x_f ≤ P.fixedValue x₀ W x_f := by
  rw [ControlProblem.jointInfLowerBound_def, ControlProblem.fixedValue_def]
  rw [ControlProblem.isAdmissibleHeuristic_def] at hAd
  refine le_sInf ?_
  rintro c ⟨x, u, t, htraj, hfin, rfl⟩
  let T_f := W.getLast hW
  have hmem_tri : x_f ∈ P.triRegion T_f := hfin ▸ htraj.last_mem_triRegion
  have hmem_state : x_f ∈ P.stateSet :=
    hfin ▸ htraj.state_mem (t (Fin.last W.length)) ⟨htraj.t_mono (Fin.zero_le _), le_rfl⟩
  have hmem_ctrl : u (t 0) ∈ P.controlSet :=
    htraj.control_mem (t 0) ⟨le_rfl, htraj.t_mono (Fin.zero_le _)⟩
  let t' : Fin 2 → ℝ := fun _ ↦ P.t₀
  let x' : ℝ → State := fun _ ↦ x_f
  let u' : ℝ → U := fun _ ↦ u (t 0)
  have htraj' : FeasibleTraj P x_f [T_f] x' u' t' :=
    { seq_nonempty := List.cons_ne_nil T_f []
      t_zero := rfl
      t_mono := fun _ _ _ ↦ le_rfl
      init_eq := rfl
      cont := continuousOn_const
      state_mem := fun _ _ ↦ hmem_state
      control_mem := fun _ _ ↦ hmem_ctrl
      f_int := IntervalIntegrable.refl
      J_int := IntervalIntegrable.refl
      hasDeriv := ⟨∅, fun s hs ↦ by simp [t'] at hs⟩
      tri_mem := fun i _ _ ↦ by
        fin_cases i
        exact hmem_tri }
  have hcost0 : trajCost P [T_f] x' u' t' = 0 := by
    rw [trajCost_def]
    simp [t', intervalIntegral.integral_same]
  have hQ0 : P.fixedValue x_f [T_f] x_f ≤ (0 : EReal) := by
    rw [ControlProblem.fixedValue_def]
    refine sInf_le ⟨x', u', t', htraj', rfl, ?_⟩
    rw [hcost0]
    rfl
  have hh0 : (h x_f x_f : EReal) ≤ 0 :=
    (hAd x_f x_f [T_f] (List.cons_ne_nil T_f [])).trans hQ0
  refine (iInf_le _ x_f).trans ?_
  have hQ_le : P.fixedValue x₀ W x_f ≤ (trajCost P W x u t : EReal) := by
    rw [ControlProblem.fixedValue_def]
    exact sInf_le ⟨x, u, t, htraj, hfin, rfl⟩
  calc P.fixedValue x₀ W x_f + (h x_f x_f : EReal)
      ≤ (trajCost P W x u t : EReal) + 0 := add_le_add hQ_le hh0
    _ = (trajCost P W x u t : EReal) := add_zero _

/-- Soundness of `P.jointInfLowerBound h x₀ · x_f` for `P.fixedValue x₀ · x_f` across all non-empty
prefixes of minimal goal walks (covering both strict prefixes and full walks). -/
theorem ControlProblem.jointInfLowerBound_sound {P : ControlProblem State U Tri}
    (hAut : P.IsAutonomous) {h : State → State → ℝ} (hAd : P.IsAdmissibleHeuristic h)
    (x₀ x_f : State) {S' W : List Tri} (hS' : S' ≠ []) (hpref : S' <+: W) :
    P.jointInfLowerBound h x₀ S' x_f ≤ P.fixedValue x₀ W x_f := by
  obtain ⟨R, rfl⟩ := hpref
  cases R with
  | nil =>
    rw [List.append_nil]
    exact jointInfLowerBound_le_fixedValue_self hAd x₀ x_f hS'
  | cons r rs =>
    exact P.fixedValue_ge_jointInfLowerBound hAut hAd x₀ x_f hS' (List.cons_ne_nil r rs)

/-- End-to-end optimality of Algorithm 1 (Theorem 2) instantiated on a `ControlProblem` with
`lb = P.jointInfLowerBound h x₀ · x_f` and `costQ = P.fixedValue x₀ · x_f`: whenever `alg1Step`
terminates with `some S*` from a state satisfying `AlgInvariant`, `S*` is a minimal goal walk
achieving minimum trajectory cost `Q(x₀, S*, x_f)` among all minimal goal walks (simple walks when
`simpleOnly = true`). -/
theorem ControlProblem.alg1_optimal_for_controlProblem [DecidableEq Tri]
    {P : ControlProblem State U Tri} (hAut : P.IsAutonomous) {h : State → State → ℝ}
    (hAd : P.IsAdmissibleHeuristic h) {T₀ : Tri} {isGoal : Tri → Bool} {simpleOnly : Bool}
    {neighbors : Tri → List Tri} {x₀ x_f : State} {st : PlannerState Tri} {S_star : List Tri}
    {c : EReal}
    (hinv : AlgInvariant P.adj T₀ isGoal (fun S ↦ P.fixedValue x₀ S x_f) simpleOnly st)
    (hterm : alg1Step simpleOnly neighbors isGoal
      (fun S ↦ P.jointInfLowerBound h x₀ S x_f)
      (fun S ↦ P.fixedValue x₀ S x_f) st = .terminated (some S_star) c) :
    c = P.fixedValue x₀ S_star x_f ∧
    IsMinimalGoalWalk P.adj T₀ isGoal S_star ∧
    (simpleOnly = true → S_star.Nodup) ∧
    ∀ W, IsMinimalGoalWalk P.adj T₀ isGoal W → (simpleOnly = true → W.Nodup) →
      P.fixedValue x₀ S_star x_f ≤ P.fixedValue x₀ W x_f :=
  optimal_algorithm_of_step hinv
    (fun _S' _ hS' hpref _ _ ↦ P.jointInfLowerBound_sound hAut hAd x₀ x_f hS' hpref)
    hterm

/-- End-to-end termination and global optimality of fuel-bounded `alg1Run` under Assumption 3
(`simpleOnly = true`) on a finite triangulation `[Fintype Tri]` starting from
`PlannerState.initWithGoalCheck`: with fuel `simplePotential (Fintype.card Tri) st₀.openList + 1`,
if `alg1Run` returns `(some S*, c)`, then `S*` is a simple minimal goal walk achieving minimum
trajectory cost `Q(x₀, S*, x_f)` among all simple minimal goal walks. -/
theorem ControlProblem.alg1Run_optimal_for_controlProblem [Fintype Tri] [DecidableEq Tri]
    {P : ControlProblem State U Tri} (hAut : P.IsAutonomous) {h : State → State → ℝ}
    (hAd : P.IsAdmissibleHeuristic h) {T₀ : Tri} {isGoal : Tri → Bool}
    {neighbors : Tri → List Tri} (hnbr : ∀ u v, v ∈ neighbors u ↔ P.adj.Adj u v)
    (hnbr_nodup : ∀ T, (neighbors T).Nodup) {x₀ x_f : State} {S_star : List Tri} {c : EReal}
    (hrun :
      let st₀ := PlannerState.initWithGoalCheck isGoal (fun S ↦ P.fixedValue x₀ S x_f) T₀
      alg1Run (simplePotential (Fintype.card Tri) st₀.openList + 1) true neighbors isGoal
        (fun S ↦ P.jointInfLowerBound h x₀ S x_f)
        (fun S ↦ P.fixedValue x₀ S x_f) st₀ = (some S_star, c)) :
    c = P.fixedValue x₀ S_star x_f ∧
    IsMinimalGoalWalk P.adj T₀ isGoal S_star ∧
    S_star.Nodup ∧
    ∀ W, IsMinimalGoalWalk P.adj T₀ isGoal W → W.Nodup →
      P.fixedValue x₀ S_star x_f ≤ P.fixedValue x₀ W x_f := by
  let costQ : List Tri → EReal := fun S ↦ P.fixedValue x₀ S x_f
  let st₀ := PlannerState.initWithGoalCheck isGoal costQ T₀
  have hinv₀ : AlgInvariant P.adj T₀ isGoal costQ true st₀ :=
    algInvariant_initWithGoalCheck P.adj T₀ isGoal costQ true
  have hopen₀ : ∀ S ∈ st₀.openList, S ≠ [] ∧ S.Nodup := by
    intro S hS
    obtain ⟨_, _, hfront, _⟩ := hinv₀
    obtain ⟨hS_ne, _, _, _, hS_nd⟩ := hfront S hS
    exact ⟨hS_ne, hS_nd rfl⟩
  obtain ⟨st_k, bestSeq, bestCost, hinv_k, hterm_k, hrun_k⟩ :=
    alg1Run_terminates (lb := fun S ↦ P.jointInfLowerBound h x₀ S x_f) hnbr hnbr_nodup hinv₀ hopen₀
  dsimp only [st₀, costQ] at hrun hrun_k
  rw [hrun] at hrun_k
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrun_k
  obtain ⟨hc, hw, hnd, hopt⟩ := P.alg1_optimal_for_controlProblem hAut hAd hinv_k hterm_k
  exact ⟨hc, hw, hnd rfl, fun W hW hWnd ↦ hopt W hW (fun _ ↦ hWnd)⟩

end ControlProblemInstantiation

end Papers.arxiv_2010_14428
