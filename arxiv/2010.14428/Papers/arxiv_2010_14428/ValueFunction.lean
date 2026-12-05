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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Triangle-Sequence Optimal Control Value Functions and Lower Bounds

Formalizes the optimal trajectory planning value functions `V` (`freeValue`) and `Q` (`fixedValue`)
over triangle sequences from Section 2 (`content/method.tex`) of Martinsen–Lekkas–Gros
(`arXiv:2010.14428v1`), together with fixed-vs-free endpoint comparison, non-negative cost
monotonicity, trajectory splitting and splicing, repaired lower bounds under admissible heuristics,
and triangle-once / path-convergence pruning assumptions.

## Main declarations

* `Papers.arxiv_2010_14428.ControlProblem`, `Papers.arxiv_2010_14428.FeasibleTraj`,
  `Papers.arxiv_2010_14428.trajCost`, `Papers.arxiv_2010_14428.ControlProblem.freeValue`,
  `Papers.arxiv_2010_14428.ControlProblem.fixedValue`.
* `Papers.arxiv_2010_14428.ControlProblem.freeValue_le_fixedValue`,
  `Papers.arxiv_2010_14428.ControlProblem.freeValue_eq_iInf_fixedValue`:
  Lemma 1 (Eqs. `(5)–(6)`).
* `Papers.arxiv_2010_14428.ControlProblem.NonnegCost`,
  `Papers.arxiv_2010_14428.ControlProblem.freeValue_mono_append`,
  `Papers.arxiv_2010_14428.ControlProblem.freeValue_mono_prefix`:
  Assumption 1 and Lemma 2.
* `Papers.arxiv_2010_14428.ControlProblem.IsCompleteSeq`,
  `Papers.arxiv_2010_14428.ControlProblem.IsIncompleteSeq`,
  `Papers.arxiv_2010_14428.ControlProblem.IsAdmissibleHeuristic`,
  `Papers.arxiv_2010_14428.ControlProblem.fixedValue_ge_junction_lowerBound`,
  `Papers.arxiv_2010_14428.ControlProblem.fixedValue_ge_jointInfLowerBound`,
  `Papers.arxiv_2010_14428.ControlProblem.fixedValue_ge_infHeuristicLowerBound`,
  `Papers.arxiv_2010_14428.ControlProblem.fixedValue_ge_freeValue_of_zero_heuristic`:
  Definition 1, Assumption 2, and sharp repairs of Lemma 3 (Eqs. `(7)–(8)`).
* `Papers.arxiv_2010_14428.ControlProblem.IsSimpleSeq`,
  `Papers.arxiv_2010_14428.ControlProblem.HasConvergentPaths`,
  `Papers.arxiv_2010_14428.ControlProblem.fixedValue_append_le_of_convergentPaths`:
  Assumptions 3 and 4 and pruning bounds.

## Source correspondence

* `content/method.tex`:
  - Eqs. `(3)` and `(4)`: `ControlProblem`, `FeasibleTraj`, `trajCost`, `freeValue`, `fixedValue`.
  - Lemma 1 (Eqs. `(5)–(6)`): `freeValue_le_fixedValue`, `freeValue_eq_iInf_fixedValue`.
  - Assumption 1 and Lemma 2: `NonnegCost`, `freeValue_mono_append`, `freeValue_mono_prefix`.
  - Definition 1 (Triangle sequence completeness): `IsCompleteSeq`, `IsIncompleteSeq`.
  - Assumption 2 and Lemma 3 (Eqs. `(7)–(8)`): `IsAdmissibleHeuristic`,
    `fixedValue_ge_junction_lowerBound`, `fixedValue_ge_jointInfLowerBound`,
    `fixedValue_ge_infHeuristicLowerBound`, `fixedValue_ge_freeValue_of_zero_heuristic`.
  - Assumptions 3 and 4: `IsSimpleSeq`, `HasConvergentPaths`,
    `fixedValue_append_le_of_convergentPaths`.

## Formalization notes

* Evaluating `\underline{Q}` (Eq. `(7)`) solely at the free-endpoint minimizer `\boldsymbol{x}_M`
  of `V` (`content/method.tex:187-228`, Lemma 3 / Eq. `(8)`) fails in general under Assumption 1
  and Assumption 2 (counterexample in `ErrataCounterexamples.lean`; see `README.md` under
  `## Formalization Notes`). Here we prove the repaired lower bounds at actual junction states
  (`fixedValue_ge_junction_lowerBound`), via interface infima (`fixedValue_ge_jointInfLowerBound`,
  `fixedValue_ge_infHeuristicLowerBound`), and for the zero heuristic
  (`fixedValue_ge_freeValue_of_zero_heuristic`).
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2010_14428

section ProblemDefs

variable {State U Tri : Type*}

/-- Continuous-time dynamical trajectory optimization problem on a triangulated planar workspace,
modeling `(\dot{x} = f(x, u))`, running cost `J(t, x, u)`, state and control constraints, a
planar position projection `pos`, triangles `tri`, and an adjacency graph `adj`. -/
structure ControlProblem (State U Tri : Type*) [NormedAddCommGroup State] [NormedSpace ℝ State]
    where
  /-- Right-hand side vector field `f(x, u)` of `\dot{x} = f(x, u)`. -/
  f : State → U → State
  /-- Instantaneous cost integrand `J(t, x, u)` along the trajectory. -/
  J : ℝ → State → U → ℝ
  /-- Additional admissible state constraints. -/
  stateSet : Set State
  /-- Admissible control input set. -/
  controlSet : Set U
  /-- Planar coordinate projection evaluated against workspace triangles. -/
  pos : State → EuclideanSpace ℝ (Fin 2)
  /-- Triangle map from triangle indices to non-degenerate planar simplices. -/
  tri : Tri → Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))
  /-- Adjacency graph on triangle indices. -/
  adj : SimpleGraph Tri
  /-- Initial trajectory time `t₀`. -/
  t₀ : ℝ

variable [NormedAddCommGroup State] [NormedSpace ℝ State]

/-- State-space region constrained to triangle `T` via `pos ⁻¹' (P.tri T).closedInterior`. -/
noncomputable def ControlProblem.triRegion (P : ControlProblem State U Tri) (T : Tri) :
    Set State :=
  P.pos ⁻¹' (P.tri T).closedInterior

/-- Definitional unfolding of `ControlProblem.triRegion`. -/
lemma ControlProblem.triRegion_def (P : ControlProblem State U Tri) (T : Tri) :
    P.triRegion T = P.pos ⁻¹' (P.tri T).closedInterior := by
  rfl

/-- Membership characterization for `ControlProblem.triRegion`. -/
@[simp]
lemma ControlProblem.mem_triRegion_iff {P : ControlProblem State U Tri} {T : Tri} {x : State} :
    x ∈ P.triRegion T ↔ P.pos x ∈ (P.tri T).closedInterior :=
  Iff.rfl

/-- A control problem has time-invariant running cost (`J(t, x, u) = J(0, x, u)`). -/
def ControlProblem.IsAutonomous (P : ControlProblem State U Tri) : Prop :=
  ∀ t x u, P.J t x u = P.J 0 x u

/-- Definitional unfolding of `ControlProblem.IsAutonomous`. -/
lemma ControlProblem.isAutonomous_def (P : ControlProblem State U Tri) :
    P.IsAutonomous = ∀ t x u, P.J t x u = P.J 0 x u := by
  rfl

/-- Assumption 1: the running cost `J` is everywhere non-negative. -/
def ControlProblem.NonnegCost (P : ControlProblem State U Tri) : Prop :=
  ∀ t x u, 0 ≤ P.J t x u

/-- Definitional unfolding of `ControlProblem.NonnegCost`. -/
lemma ControlProblem.nonnegCost_def (P : ControlProblem State U Tri) :
    P.NonnegCost = ∀ t x u, 0 ≤ P.J t x u := by
  rfl

/-- A non-empty walk in the triangulation adjacency graph `P.adj`. -/
def ControlProblem.IsTriWalk (P : ControlProblem State U Tri) (S : List Tri) : Prop :=
  S ≠ [] ∧ S.IsChain P.adj.Adj

/-- Definitional unfolding of `ControlProblem.IsTriWalk`. -/
lemma ControlProblem.isTriWalk_def (P : ControlProblem State U Tri) (S : List Tri) :
    P.IsTriWalk S = (S ≠ [] ∧ S.IsChain P.adj.Adj) := by
  rfl

/-- Definition 1 (Triangle sequence completeness): `S` is non-empty, `x₀` lies in the first
triangle, and `x_f` lies in the last triangle. -/
def ControlProblem.IsCompleteSeq (P : ControlProblem State U Tri) (x₀ x_f : State)
    (S : List Tri) : Prop :=
  ∃ hS : S ≠ [], x₀ ∈ P.triRegion (S.head hS) ∧ x_f ∈ P.triRegion (S.getLast hS)

/-- Definitional unfolding of `ControlProblem.IsCompleteSeq`. -/
lemma ControlProblem.isCompleteSeq_def (P : ControlProblem State U Tri) (x₀ x_f : State)
    (S : List Tri) :
    P.IsCompleteSeq x₀ x_f S =
      ∃ hS : S ≠ [], x₀ ∈ P.triRegion (S.head hS) ∧ x_f ∈ P.triRegion (S.getLast hS) := by
  rfl

/-- Definition 1 (Triangle sequence incompleteness): `S` is non-empty, `x₀` lies in the first
triangle, and `x_f` does not lie in the last triangle. -/
def ControlProblem.IsIncompleteSeq (P : ControlProblem State U Tri) (x₀ x_f : State)
    (S : List Tri) : Prop :=
  ∃ hS : S ≠ [], x₀ ∈ P.triRegion (S.head hS) ∧ x_f ∉ P.triRegion (S.getLast hS)

/-- Definitional unfolding of `ControlProblem.IsIncompleteSeq`. -/
lemma ControlProblem.isIncompleteSeq_def (P : ControlProblem State U Tri) (x₀ x_f : State)
    (S : List Tri) :
    P.IsIncompleteSeq x₀ x_f S =
      ∃ hS : S ≠ [], x₀ ∈ P.triRegion (S.head hS) ∧ x_f ∉ P.triRegion (S.getLast hS) := by
  rfl

/-- Assumption 3: no triangle is visited more than once in `S`. -/
def ControlProblem.IsSimpleSeq (_P : ControlProblem State U Tri) (S : List Tri) : Prop :=
  S.Nodup

/-- Definitional unfolding of `ControlProblem.IsSimpleSeq`. -/
lemma ControlProblem.isSimpleSeq_def (P : ControlProblem State U Tri) (S : List Tri) :
    P.IsSimpleSeq S = S.Nodup := by
  rfl

/-- A feasible piecewise-differentiable trajectory `(x, u, t)` starting at `x₀` through the
non-empty triangle sequence `S`. -/
structure FeasibleTraj (P : ControlProblem State U Tri) (x₀ : State) (S : List Tri)
    (x : ℝ → State) (u : ℝ → U) (t : Fin (S.length + 1) → ℝ) : Prop where
  /-- Sequence `S` is non-empty. -/
  seq_nonempty : S ≠ []
  /-- Initial time equals `P.t₀`. -/
  t_zero : t 0 = P.t₀
  /-- Switching times are monotonically non-decreasing. -/
  t_mono : Monotone t
  /-- Initial state condition `x(t₀) = x₀`. -/
  init_eq : x (t 0) = x₀
  /-- State trajectory is continuous over the full horizon. -/
  cont : ContinuousOn x (Icc (t 0) (t (Fin.last S.length)))
  /-- State trajectory remains in `P.stateSet`. -/
  state_mem : ∀ s ∈ Icc (t 0) (t (Fin.last S.length)), x s ∈ P.stateSet
  /-- Control input remains in `P.controlSet`. -/
  control_mem : ∀ s ∈ Icc (t 0) (t (Fin.last S.length)), u s ∈ P.controlSet
  /-- Dynamics `s ↦ f(x(s), u(s))` are interval-integrable. -/
  f_int : IntervalIntegrable (fun s ↦ P.f (x s) (u s)) volume (t 0) (t (Fin.last S.length))
  /-- Running cost `s ↦ J(s, x(s), u(s))` is interval-integrable. -/
  J_int : IntervalIntegrable (fun s ↦ P.J s (x s) (u s)) volume (t 0) (t (Fin.last S.length))
  /-- ODE `\dot{x} = f(x, u)` holds on the open horizon outside finitely many breakpoints. -/
  hasDeriv : ∃ F : Finset ℝ,
    ∀ s ∈ Ioo (t 0) (t (Fin.last S.length)) \ (F : Set ℝ), HasDerivAt x (P.f (x s) (u s)) s
  /-- Each segment `[t_i, t_{i+1}]` stays within triangle `S[i]`. -/
  tri_mem : ∀ i : Fin S.length,
    ∀ s ∈ Icc (t i.castSucc) (t i.succ), x s ∈ P.triRegion (S[i])

/-- Total path-integral cost `\sum_{i=0}^{N} \int_{t_i}^{t_{i+1}} J(\tau, x(\tau), u(\tau)) d\tau`.
-/
noncomputable def trajCost (P : ControlProblem State U Tri) (S : List Tri) (x : ℝ → State)
    (u : ℝ → U) (t : Fin (S.length + 1) → ℝ) : ℝ :=
  ∑ i : Fin S.length, ∫ s in t i.castSucc..t i.succ, P.J s (x s) (u s)

/-- Definitional unfolding of `trajCost`. -/
lemma trajCost_def (P : ControlProblem State U Tri) (S : List Tri) (x : ℝ → State) (u : ℝ → U)
    (t : Fin (S.length + 1) → ℝ) :
    trajCost P S x u t = ∑ i : Fin S.length, ∫ s in t i.castSucc..t i.succ, P.J s (x s) (u s) := by
  rfl

/-- Free-endpoint value function `V(x₀, S)` (Eq. `(3)`) in `EReal`, equal to `⊤` when no feasible
trajectory exists. -/
noncomputable def ControlProblem.freeValue (P : ControlProblem State U Tri) (x₀ : State)
    (S : List Tri) : EReal :=
  sInf {c : EReal | ∃ x u t, FeasibleTraj P x₀ S x u t ∧ (trajCost P S x u t : EReal) = c}

/-- Definitional unfolding of `ControlProblem.freeValue`. -/
lemma ControlProblem.freeValue_def (P : ControlProblem State U Tri) (x₀ : State) (S : List Tri) :
    P.freeValue x₀ S =
      sInf {c : EReal |
        ∃ x u t, FeasibleTraj P x₀ S x u t ∧ (trajCost P S x u t : EReal) = c} := by
  rfl

/-- Fixed-endpoint value function `Q(x₀, S, x_f)` (Eq. `(4)`) in `EReal`, equal to `⊤` when no
feasible trajectory reaches `x_f`. -/
noncomputable def ControlProblem.fixedValue (P : ControlProblem State U Tri) (x₀ : State)
    (S : List Tri) (x_f : State) : EReal :=
  sInf {c : EReal | ∃ x u t,
    FeasibleTraj P x₀ S x u t ∧ x (t (Fin.last S.length)) = x_f ∧ (trajCost P S x u t : EReal) = c}

/-- Definitional unfolding of `ControlProblem.fixedValue`. -/
lemma ControlProblem.fixedValue_def (P : ControlProblem State U Tri) (x₀ : State) (S : List Tri)
    (x_f : State) :
    P.fixedValue x₀ S x_f =
      sInf {c : EReal | ∃ x u t,
        FeasibleTraj P x₀ S x u t ∧
          x (t (Fin.last S.length)) = x_f ∧ (trajCost P S x u t : EReal) = c} := by
  rfl

end ProblemDefs

section ValueLemmas

variable {State U Tri : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]

private lemma sum_intervalIntegral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {n : ℕ} (t : Fin (n + 1) → ℝ)
    (ht : ∀ i : Fin n, IntervalIntegrable g volume (t i.castSucc) (t i.succ)) :
    (∑ i : Fin n, ∫ s in t i.castSucc..t i.succ, g s) = ∫ s in t 0..t (Fin.last n), g s := by
  induction n with
  | zero => simp [Fin.last]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    let t' : Fin (k + 1) → ℝ := fun i ↦ t ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
    have ht' : ∀ i : Fin k, IntervalIntegrable g volume (t' i.castSucc) (t' i.succ) := fun i ↦
      ht ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
    have h_ih := ih t' ht'
    have h_left : (∑ i : Fin k, ∫ s in t i.castSucc.castSucc..t i.castSucc.succ, g s) =
        ∫ s in t 0..t (Fin.last k).castSucc, g s := h_ih
    have hint1 : IntervalIntegrable g volume (t 0) (t (Fin.last k).castSucc) := by
      have ht0 := IntervalIntegrable.trans_iterate
        (a := fun m ↦ t ⟨min m k, by omega⟩) (n := k) (fun m hm ↦ by
          have h1 : min m k = m := Nat.min_eq_left hm.le
          have h2 : min (m + 1) k = m + 1 := Nat.min_eq_left hm
          have heq := ht ⟨m, Nat.lt_succ_of_lt hm⟩
          simpa [h1, h2] using heq)
      simpa [Fin.last] using ht0
    have hint2 : IntervalIntegrable g volume (t (Fin.last k).castSucc) (t (Fin.last (k + 1))) :=
      ht (Fin.last k)
    rw [h_left]
    exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2

/-- The segment sum `trajCost` equals the single integral over `[t 0, t (Fin.last S.length)]`. -/
theorem trajCost_eq_integral {P : ControlProblem State U Tri} {x₀ : State} {S : List Tri}
    {x : ℝ → State} {u : ℝ → U} {t : Fin (S.length + 1) → ℝ}
    (htraj : FeasibleTraj P x₀ S x u t) :
    trajCost P S x u t = ∫ s in t 0..t (Fin.last S.length), P.J s (x s) (u s) := by
  refine sum_intervalIntegral_eq t fun i ↦ ?_
  refine htraj.J_int.mono_set ?_
  rw [uIcc_of_le (htraj.t_mono (Fin.zero_le _)),
    uIcc_of_le (htraj.t_mono (Fin.castSucc_le_succ i))]
  exact Icc_subset_Icc (htraj.t_mono (Fin.zero_le _)) (htraj.t_mono (Fin.le_last _))

/-- Along any feasible trajectory, the total cost `trajCost` is non-negative if `J ≥ 0`. -/
theorem trajCost_nonneg {P : ControlProblem State U Tri} (hJ : P.NonnegCost) {x₀ : State}
    {S : List Tri} {x : ℝ → State} {u : ℝ → U} {t : Fin (S.length + 1) → ℝ}
    (htraj : FeasibleTraj P x₀ S x u t) :
    0 ≤ trajCost P S x u t := by
  rw [trajCost_eq_integral htraj]
  exact intervalIntegral.integral_nonneg (htraj.t_mono (Fin.zero_le _)) fun s _ ↦ hJ s (x s) (u s)

/-- Lemma 1 (Eq. `(5)`): for every terminal state `x_f`, `V(x₀, S) ≤ Q(x₀, S, x_f)`. -/
theorem ControlProblem.freeValue_le_fixedValue (P : ControlProblem State U Tri) (x₀ : State)
    (S : List Tri) (x_f : State) :
    P.freeValue x₀ S ≤ P.fixedValue x₀ S x_f := by
  refine sInf_le_sInf ?_
  rintro c ⟨x, u, t, htraj, _, rfl⟩
  exact ⟨x, u, t, htraj, rfl⟩

/-- Any feasible trajectory ends inside the last triangle `S.getLast hS`. -/
theorem FeasibleTraj.last_mem_triRegion {P : ControlProblem State U Tri} {x₀ : State}
    {S : List Tri} {x : ℝ → State} {u : ℝ → U} {t : Fin (S.length + 1) → ℝ}
    (htraj : FeasibleTraj P x₀ S x u t) :
    x (t (Fin.last S.length)) ∈ P.triRegion (S.getLast htraj.seq_nonempty) := by
  have hlen : 0 < S.length := List.length_pos_of_ne_nil htraj.seq_nonempty
  let ilast : Fin S.length := ⟨S.length - 1, Nat.sub_lt hlen Nat.one_pos⟩
  have hsuc : ilast.succ = Fin.last S.length := by ext; simp [ilast]; omega
  have hmem := htraj.tri_mem ilast (t (Fin.last S.length)) ?_
  · have hget : S[ilast] = S.getLast htraj.seq_nonempty := (List.getLast_eq_getElem _).symm
    rwa [hget] at hmem
  · rw [hsuc]
    exact ⟨htraj.t_mono (Fin.le_last _), le_rfl⟩

/-- Equation `(6)` in Lemma 1:
`V(x₀, S) = ⨅ x_f ∈ P.triRegion (S.getLast hS), Q(x₀, S, x_f)`. -/
theorem ControlProblem.freeValue_eq_iInf_fixedValue (P : ControlProblem State U Tri) (x₀ : State)
    {S : List Tri} (hS : S ≠ []) :
    P.freeValue x₀ S = ⨅ x_f ∈ P.triRegion (S.getLast hS), P.fixedValue x₀ S x_f := by
  apply le_antisymm
  · refine le_iInf fun x_f ↦ le_iInf fun _ ↦ P.freeValue_le_fixedValue x₀ S x_f
  · refine le_sInf ?_
    rintro c ⟨x, u, t, htraj, rfl⟩
    have hmem : x (t (Fin.last S.length)) ∈ P.triRegion (S.getLast hS) :=
      htraj.last_mem_triRegion
    refine iInf_le_of_le (x (t (Fin.last S.length))) ?_
    refine iInf_le_of_le hmem ?_
    exact sInf_le ⟨x, u, t, htraj, rfl, rfl⟩

/-- `V(x₀, S) ≥ 0` under Assumption 1. -/
theorem ControlProblem.freeValue_nonneg {P : ControlProblem State U Tri} (hJ : P.NonnegCost)
    (x₀ : State) (S : List Tri) :
    0 ≤ P.freeValue x₀ S := by
  refine le_sInf ?_
  rintro c ⟨x, u, t, htraj, rfl⟩
  exact EReal.coe_nonneg.mpr (trajCost_nonneg hJ htraj)

/-- `Q(x₀, S, x_f) ≥ 0` under Assumption 1. -/
theorem ControlProblem.fixedValue_nonneg {P : ControlProblem State U Tri} (hJ : P.NonnegCost)
    (x₀ : State) (S : List Tri) (x_f : State) :
    0 ≤ P.fixedValue x₀ S x_f :=
  (P.freeValue_nonneg hJ x₀ S).trans (P.freeValue_le_fixedValue x₀ S x_f)

/-- Restriction of a feasible trajectory on `S₁ ++ S₂` (`S₁ ≠ []`) to the prefix `S₁`. -/
theorem FeasibleTraj.restrict_prefix {P : ControlProblem State U Tri} {x₀ : State}
    {S₁ S₂ : List Tri} (h₁ : S₁ ≠ []) {x : ℝ → State} {u : ℝ → U}
    {t : Fin ((S₁ ++ S₂).length + 1) → ℝ} (htraj : FeasibleTraj P x₀ (S₁ ++ S₂) x u t) :
    FeasibleTraj P x₀ S₁ x u (fun i ↦ t ⟨i.1, by rw [List.length_append]; omega⟩) := by
  let t₁ : Fin (S₁.length + 1) → ℝ := fun i ↦ t ⟨i.1, by rw [List.length_append]; omega⟩
  have hle01 : t₁ 0 ≤ t₁ (Fin.last S₁.length) := htraj.t_mono (Fin.zero_le _)
  have hle_last : t₁ (Fin.last S₁.length) ≤ t (Fin.last (S₁ ++ S₂).length) :=
    htraj.t_mono (Fin.mk_le_mk.mpr (by rw [List.length_append]; omega))
  refine
    { seq_nonempty := h₁
      t_zero := htraj.t_zero
      t_mono := fun i j hij ↦ htraj.t_mono hij
      init_eq := htraj.init_eq
      cont := htraj.cont.mono (Icc_subset_Icc le_rfl hle_last)
      state_mem := fun s hs ↦ htraj.state_mem s ⟨hs.1, hs.2.trans hle_last⟩
      control_mem := fun s hs ↦ htraj.control_mem s ⟨hs.1, hs.2.trans hle_last⟩
      f_int := by
        refine htraj.f_int.mono_set ?_
        change uIcc (t₁ 0) (t₁ (Fin.last S₁.length)) ⊆ uIcc (t 0) (t (Fin.last (S₁ ++ S₂).length))
        rw [uIcc_of_le hle01, uIcc_of_le (htraj.t_mono (Fin.zero_le _))]
        exact Icc_subset_Icc le_rfl hle_last
      J_int := by
        refine htraj.J_int.mono_set ?_
        change uIcc (t₁ 0) (t₁ (Fin.last S₁.length)) ⊆ uIcc (t 0) (t (Fin.last (S₁ ++ S₂).length))
        rw [uIcc_of_le hle01, uIcc_of_le (htraj.t_mono (Fin.zero_le _))]
        exact Icc_subset_Icc le_rfl hle_last
      hasDeriv := by
        obtain ⟨F, hF⟩ := htraj.hasDeriv
        exact ⟨F, fun s hs ↦ hF s ⟨⟨hs.1.1, hs.1.2.trans_le hle_last⟩, hs.2⟩⟩
      tri_mem := fun i s hs ↦ by
        have hi_lt : i.1 < (S₁ ++ S₂).length := by rw [List.length_append]; omega
        have hidx : (S₁ ++ S₂)[i.1] = S₁[i.1] := List.getElem_append_left i.isLt
        change x s ∈ P.triRegion S₁[i.1]
        rw [← hidx]
        exact htraj.tri_mem ⟨i.1, hi_lt⟩ s hs }

/-- Total cost on `S₁ ++ S₂` decomposes as the prefix cost on `S₁` plus the remaining integral
from `t_mid` to `t_end`. -/
theorem trajCost_append_eq {P : ControlProblem State U Tri} {x₀ : State} {S₁ S₂ : List Tri}
    (h₁ : S₁ ≠ []) {x : ℝ → State} {u : ℝ → U} {t : Fin ((S₁ ++ S₂).length + 1) → ℝ}
    (htraj : FeasibleTraj P x₀ (S₁ ++ S₂) x u t) :
    trajCost P (S₁ ++ S₂) x u t =
      trajCost P S₁ x u (fun i ↦ t ⟨i.1, by rw [List.length_append]; omega⟩) +
        ∫ s in t ⟨S₁.length, by rw [List.length_append]; omega⟩..t (Fin.last (S₁ ++ S₂).length),
          P.J s (x s) (u s) := by
  have hpre := htraj.restrict_prefix h₁
  rw [trajCost_eq_integral htraj, trajCost_eq_integral hpre]
  let idxM : Fin ((S₁ ++ S₂).length + 1) := ⟨S₁.length, by rw [List.length_append]; omega⟩
  have hint1 : IntervalIntegrable (fun s ↦ P.J s (x s) (u s)) volume (t 0) (t idxM) :=
    hpre.J_int
  have hint2 : IntervalIntegrable (fun s ↦ P.J s (x s) (u s)) volume
      (t idxM) (t (Fin.last (S₁ ++ S₂).length)) := by
    refine htraj.J_int.mono_set ?_
    rw [uIcc_of_le (htraj.t_mono (Fin.le_last _)),
      uIcc_of_le (htraj.t_mono (Fin.zero_le _))]
    exact Icc_subset_Icc (htraj.t_mono (Fin.zero_le _)) le_rfl
  exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm

/-- Lemma 2: under Assumption 1, extending a non-empty triangle sequence `S₁` by `S₂` cannot
decrease `V(x₀, ·)`. -/
theorem ControlProblem.freeValue_mono_prefix {P : ControlProblem State U Tri} (hJ : P.NonnegCost)
    (x₀ : State) {S₁ : List Tri} (h₁ : S₁ ≠ []) (S₂ : List Tri) :
    P.freeValue x₀ S₁ ≤ P.freeValue x₀ (S₁ ++ S₂) := by
  refine le_sInf ?_
  rintro c ⟨x, u, t, htraj, rfl⟩
  let t₁ : Fin (S₁.length + 1) → ℝ := fun i ↦ t ⟨i.1, by rw [List.length_append]; omega⟩
  have hpre := htraj.restrict_prefix h₁
  have hcost := trajCost_append_eq h₁ htraj
  have hsuf_nonneg :
      0 ≤ ∫ s in t ⟨S₁.length, by rw [List.length_append]; omega⟩..t (Fin.last (S₁ ++ S₂).length),
        P.J s (x s) (u s) :=
    intervalIntegral.integral_nonneg (htraj.t_mono (Fin.le_last _)) fun s _ ↦ hJ s (x s) (u s)
  have hle_real : trajCost P S₁ x u t₁ ≤ trajCost P (S₁ ++ S₂) x u t := by
    dsimp [t₁]; linarith
  have hle1 : P.freeValue x₀ S₁ ≤ (trajCost P S₁ x u t₁ : EReal) :=
    sInf_le ⟨x, u, t₁, hpre, rfl⟩
  exact hle1.trans (EReal.coe_le_coe_iff.mpr hle_real)

/-- Single-triangle extension form of Lemma 2:
`V(x₀, [T₀, ..., T_{N-1}]) ≤ V(x₀, [T₀, ..., T_N])`. -/
theorem ControlProblem.freeValue_mono_append {P : ControlProblem State U Tri} (hJ : P.NonnegCost)
    (x₀ : State) {S : List Tri} (hS : S ≠ []) (T : Tri) :
    P.freeValue x₀ S ≤ P.freeValue x₀ (S ++ [T]) :=
  P.freeValue_mono_prefix hJ x₀ hS [T]

end ValueLemmas

section SplittingAndLowerBounds

variable {State U Tri : Type*} [NormedAddCommGroup State] [NormedSpace ℝ State]

/-- Time-shifted suffix trajectory on `S₂` starting from the junction state at index `S₁.length`
when the running cost `P.J` is autonomous. -/
theorem FeasibleTraj.restrict_suffix {P : ControlProblem State U Tri} (hAut : P.IsAutonomous)
    {x₀ : State} {S₁ S₂ : List Tri} (h₂ : S₂ ≠ []) {x : ℝ → State} {u : ℝ → U}
    {t : Fin ((S₁ ++ S₂).length + 1) → ℝ} (htraj : FeasibleTraj P x₀ (S₁ ++ S₂) x u t) :
    let idxM : Fin ((S₁ ++ S₂).length + 1) := ⟨S₁.length, by rw [List.length_append]; omega⟩
    let δ : ℝ := t idxM - P.t₀
    FeasibleTraj P (x (t idxM)) S₂ (fun s ↦ x (s + δ)) (fun s ↦ u (s + δ))
      (fun j ↦ t ⟨S₁.length + j.1, by rw [List.length_append]; omega⟩ - δ) := by
  intro idxM δ
  let t₂ : Fin (S₂.length + 1) → ℝ :=
    fun j ↦ t ⟨S₁.length + j.1, by rw [List.length_append]; omega⟩ - δ
  have ht₂_zero : t₂ 0 = P.t₀ := by
    simp only [t₂, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.add_zero, δ, idxM]; ring
  have ht₂_last : t₂ (Fin.last S₂.length) + δ = t (Fin.last (S₁ ++ S₂).length) := by
    have hidx : (⟨S₁.length + S₂.length, by rw [List.length_append]; omega⟩ :
        Fin ((S₁ ++ S₂).length + 1)) = Fin.last (S₁ ++ S₂).length := by
      ext; simp [List.length_append]
    simp only [t₂, Fin.val_last, hidx]; ring
  have ht₂_mono : Monotone t₂ := fun i j hij ↦
    sub_le_sub_right (htraj.t_mono (Nat.add_le_add_left hij S₁.length)) δ
  have ht0_le : t 0 ≤ t idxM := htraj.t_mono (Fin.zero_le idxM)
  have ht_add_zero : t₂ 0 + δ = t idxM := by rw [ht₂_zero]; dsimp [δ]; ring
  have h_sub : (fun s ↦ s + δ) '' Icc (t₂ 0) (t₂ (Fin.last S₂.length)) ⊆
      Icc (t 0) (t (Fin.last (S₁ ++ S₂).length)) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨by linarith [htraj.t_zero, ht₂_zero ▸ hs.1], by linarith [hs.2, ht₂_last]⟩
  have hle1 : t₂ 0 + δ ≤ t₂ (Fin.last S₂.length) + δ := by
    linarith [ht₂_mono (Fin.zero_le (Fin.last S₂.length))]
  have hf_sub : IntervalIntegrable (fun s ↦ P.f (x s) (u s)) volume
      (t₂ 0 + δ) (t₂ (Fin.last S₂.length) + δ) := by
    refine htraj.f_int.mono_set ?_
    rw [uIcc_of_le hle1, uIcc_of_le (htraj.t_mono (Fin.zero_le _))]
    exact Icc_subset_Icc (ht_add_zero ▸ ht0_le) ht₂_last.le
  have hJ_sub : IntervalIntegrable (fun s ↦ P.J s (x s) (u s)) volume
      (t₂ 0 + δ) (t₂ (Fin.last S₂.length) + δ) := by
    refine htraj.J_int.mono_set ?_
    rw [uIcc_of_le hle1, uIcc_of_le (htraj.t_mono (Fin.zero_le _))]
    exact Icc_subset_Icc (ht_add_zero ▸ ht0_le) ht₂_last.le
  refine FeasibleTraj.mk h₂ ht₂_zero ht₂_mono ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have harg : t ⟨S₁.length + (0 : Fin (S₂.length + 1)).1,
        by rw [List.length_append]; omega⟩ - δ + δ = t idxM := by
      simp [δ, idxM]
    change x (t ⟨S₁.length + (0 : Fin (S₂.length + 1)).1,
      by rw [List.length_append]; omega⟩ - δ + δ) = x (t idxM)
    rw [harg]
  · exact htraj.cont.comp (continuous_id.add continuous_const).continuousOn
      (fun s hs ↦ h_sub ⟨s, hs, rfl⟩)
  · exact fun s hs ↦ htraj.state_mem (s + δ) (h_sub ⟨s, hs, rfl⟩)
  · exact fun s hs ↦ htraj.control_mem (s + δ) (h_sub ⟨s, hs, rfl⟩)
  · have hcomp := hf_sub.comp_add_right δ (eNorm_lt_top.ne)
    simpa only [add_sub_cancel_right] using hcomp
  · have hshift := hJ_sub.comp_add_right δ (eNorm_lt_top.ne)
    have hshift' : IntervalIntegrable (fun s ↦ P.J (s + δ) (x (s + δ)) (u (s + δ))) volume
        (t₂ 0) (t₂ (Fin.last S₂.length)) := by
      simpa only [add_sub_cancel_right] using hshift
    refine hshift'.congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [hAut (s + δ), hAut s]
  · obtain ⟨F, hF⟩ := htraj.hasDeriv
    refine ⟨F.image (· - δ), fun s hs ↦ ?_⟩
    have hmem_Ioo : s + δ ∈ Ioo (t 0) (t (Fin.last (S₁ ++ S₂).length)) :=
      ⟨by linarith [hs.1.1, ht_add_zero, ht0_le], by linarith [hs.1.2, ht₂_last]⟩
    have hnotF : s + δ ∉ (F : Set ℝ) := by
      intro hmem
      apply hs.2
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨s + δ, hmem, by ring⟩
    have hd := hF (s + δ) ⟨hmem_Ioo, hnotF⟩
    have hlin : HasDerivAt (fun r : ℝ ↦ r + δ) 1 s := (hasDerivAt_id' s).add_const δ
    exact (hd.scomp s hlin).congr_deriv (one_smul ℝ _)
  · intro i s hs
    have hi_lt : S₁.length + i.1 < (S₁ ++ S₂).length := by rw [List.length_append]; omega
    have hidx : (S₁ ++ S₂)[S₁.length + i.1] = S₂[i.1] := by
      rw [List.getElem_append_right (Nat.le_add_right S₁.length i.1)]
      simp
    change x (s + δ) ∈ P.triRegion S₂[i.1]
    rw [← hidx]
    have hs1 : t ⟨S₁.length + i.castSucc.1, by rw [List.length_append]; omega⟩ ≤ s + δ :=
      sub_le_iff_le_add.mp hs.1
    have hs2 : s + δ ≤ t ⟨S₁.length + i.succ.1, by rw [List.length_append]; omega⟩ :=
      le_sub_iff_add_le.mp hs.2
    exact htraj.tri_mem ⟨S₁.length + i.1, hi_lt⟩ (s + δ) ⟨hs1, hs2⟩

/-- Total cost of an autonomous trajectory on `S₁ ++ S₂` equals the prefix cost plus the shifted
suffix cost. -/
theorem trajCost_append_split {P : ControlProblem State U Tri} (hAut : P.IsAutonomous)
    {x₀ : State} {S₁ S₂ : List Tri} (h₁ : S₁ ≠ []) (h₂ : S₂ ≠ []) {x : ℝ → State} {u : ℝ → U}
    {t : Fin ((S₁ ++ S₂).length + 1) → ℝ} (htraj : FeasibleTraj P x₀ (S₁ ++ S₂) x u t) :
    let idxM : Fin ((S₁ ++ S₂).length + 1) := ⟨S₁.length, by rw [List.length_append]; omega⟩
    let δ : ℝ := t idxM - P.t₀
    trajCost P (S₁ ++ S₂) x u t =
      trajCost P S₁ x u (fun i ↦ t ⟨i.1, by rw [List.length_append]; omega⟩) +
        trajCost P S₂ (fun s ↦ x (s + δ)) (fun s ↦ u (s + δ))
          (fun j ↦ t ⟨S₁.length + j.1, by rw [List.length_append]; omega⟩ - δ) := by
  intro idxM δ
  have hsuf := htraj.restrict_suffix hAut h₂
  rw [trajCost_append_eq h₁ htraj, trajCost_eq_integral hsuf]
  congr 1
  have ha : t idxM = (t ⟨S₁.length + 0, by rw [List.length_append]; omega⟩ - δ) + δ := by
    simp [idxM]
  have hb : t (Fin.last (S₁ ++ S₂).length) =
      (t ⟨S₁.length + (Fin.last S₂.length).1, by rw [List.length_append]; omega⟩ - δ) + δ := by
    have hidx : (⟨S₁.length + S₂.length, by rw [List.length_append]; omega⟩ :
        Fin ((S₁ ++ S₂).length + 1)) = Fin.last (S₁ ++ S₂).length := by
      ext; simp [List.length_append]
    simp only [Fin.val_last, hidx, sub_add_cancel]
  have hcomp := intervalIntegral.integral_comp_add_right (fun s ↦ P.J s (x s) (u s)) δ
    (a := t ⟨S₁.length + 0, by rw [List.length_append]; omega⟩ - δ)
    (b := t ⟨S₁.length + (Fin.last S₂.length).1, by rw [List.length_append]; omega⟩ - δ)
  conv_lhs => rw [ha, hb, ← hcomp]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [hAut (s + δ), hAut s]

/-- Splices two compatible autonomous feasible trajectories `(x₁, u₁, t₁)` on `S₁` (ending at
`x_M`) and `(x₂, u₂, t₂)` on `S₂` (starting at `x_M`) into a feasible trajectory on `S₁ ++ S₂`. -/
theorem FeasibleTraj.splice {P : ControlProblem State U Tri} (hAut : P.IsAutonomous)
    {x₀ x_M : State} {S₁ S₂ : List Tri} {x₁ x₂ : ℝ → State} {u₁ u₂ : ℝ → U}
    {t₁ : Fin (S₁.length + 1) → ℝ} {t₂ : Fin (S₂.length + 1) → ℝ}
    (h₁ : FeasibleTraj P x₀ S₁ x₁ u₁ t₁) (h₂ : FeasibleTraj P x_M S₂ x₂ u₂ t₂)
    (hjoin : x₁ (t₁ (Fin.last S₁.length)) = x_M) :
    let t_mid : ℝ := t₁ (Fin.last S₁.length)
    let δ : ℝ := t_mid - P.t₀
    let t : Fin ((S₁ ++ S₂).length + 1) → ℝ := fun k ↦
      if hk : k.1 ≤ S₁.length then t₁ ⟨k.1, Nat.lt_succ_of_le hk⟩
      else t₂ ⟨k.1 - S₁.length, by
        have := Nat.lt_of_lt_of_eq k.isLt (by rw [List.length_append]); omega⟩ + δ
    let x : ℝ → State := fun s ↦ if s ≤ t_mid then x₁ s else x₂ (s - δ)
    let u : ℝ → U := fun s ↦ if s ≤ t_mid then u₁ s else u₂ (s - δ)
    FeasibleTraj P x₀ (S₁ ++ S₂) x u t ∧
      x (t (Fin.last (S₁ ++ S₂).length)) = x₂ (t₂ (Fin.last S₂.length)) ∧
      trajCost P (S₁ ++ S₂) x u t = trajCost P S₁ x₁ u₁ t₁ + trajCost P S₂ x₂ u₂ t₂ := by
  intro t_mid δ t x u
  have hlen : (S₁ ++ S₂).length = S₁.length + S₂.length := List.length_append
  have ht_zero : t 0 = P.t₀ := by simp [t, h₁.t_zero]
  have ht_last : t (Fin.last (S₁ ++ S₂).length) = t₂ (Fin.last S₂.length) + δ := by
    have hnot : ¬ (S₁ ++ S₂).length ≤ S₁.length := by
      have := List.length_pos_of_ne_nil h₂.seq_nonempty
      rw [hlen]; omega
    simp only [t, Fin.val_last, hnot, ↓reduceDIte]
    congr 1; congr 1; ext; simp [hlen]
  have h_mid_le_last : t_mid ≤ t₂ (Fin.last S₂.length) + δ := by
    have := h₂.t_mono (Fin.zero_le (Fin.last S₂.length))
    rw [h₂.t_zero] at this
    dsimp [δ]; linarith
  have ht_mono : Monotone t := by
    intro i j hij
    by_cases hi : i.1 ≤ S₁.length <;> by_cases hj : j.1 ≤ S₁.length
    · simp only [t, hi, ↓reduceDIte, hj]
      exact h₁.t_mono hij
    · simp only [t, hi, ↓reduceDIte, hj]
      have h1 : t₁ ⟨i.1, Nat.lt_succ_of_le hi⟩ ≤ t_mid := h₁.t_mono (Fin.mk_le_mk.mpr hi)
      have hjlt : j.1 - S₁.length < S₂.length + 1 := by
        have := Nat.lt_of_lt_of_eq j.isLt (by rw [hlen]); omega
      have h2 : P.t₀ ≤ t₂ ⟨j.1 - S₁.length, hjlt⟩ := by
        simpa [h₂.t_zero] using h₂.t_mono (Fin.zero_le _)
      dsimp [δ]; linarith
    · exfalso; exact hi (Nat.le_trans hij hj)
    · simp only [t, hi, ↓reduceDIte, hj]
      exact add_le_add (h₂.t_mono (Fin.mk_le_mk.mpr (Nat.sub_le_sub_right hij S₁.length))) le_rfl
  have hx_at_mid : x₂ (t_mid - δ) = x₁ t_mid := by
    have hsub : t_mid - δ = P.t₀ := by dsimp [δ]; ring
    rw [hsub, ← h₂.t_zero, h₂.init_eq, hjoin]
  have hx_eq_left : EqOn x x₁ (Icc (t 0) t_mid) := fun s hs ↦ by simp [x, hs.2]
  have hx_eq_right : EqOn x (fun s ↦ x₂ (s - δ)) (Icc t_mid (t₂ (Fin.last S₂.length) + δ)) := by
    intro s hs
    by_cases hle : s ≤ t_mid
    · have hseq : s = t_mid := le_antisymm hle hs.1
      simp [x, hseq, hx_at_mid]
    · simp [x, hle]
  have hcont_left : ContinuousOn x (Icc (t 0) t_mid) :=
    (h₁.cont.mono (by rw [h₁.t_zero, ht_zero])).congr hx_eq_left
  have hcont_right : ContinuousOn x (Icc t_mid (t₂ (Fin.last S₂.length) + δ)) := by
    have hcomp : ContinuousOn (fun s ↦ x₂ (s - δ)) (Icc t_mid (t₂ (Fin.last S₂.length) + δ)) := by
      refine h₂.cont.comp (continuous_id.sub continuous_const).continuousOn ?_
      intro s hs
      rw [h₂.t_zero]
      exact ⟨by dsimp [δ]; linarith [hs.1], by linarith [hs.2]⟩
    exact hcomp.congr hx_eq_right
  have hcont : ContinuousOn x (Icc (t 0) (t (Fin.last (S₁ ++ S₂).length))) := by
    rw [ht_last]
    have h0le : t 0 ≤ t_mid := by rw [ht_zero, ← h₁.t_zero]; exact h₁.t_mono (Fin.zero_le _)
    rw [← Icc_union_Icc_eq_Icc h0le h_mid_le_last]
    exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
  have h_sub_right : ∀ s ∈ Ioc t_mid (t₂ (Fin.last S₂.length) + δ),
      s - δ ∈ Icc (t₂ 0) (t₂ (Fin.last S₂.length)) := by
    intro s hs
    rw [h₂.t_zero]
    exact ⟨by dsimp [δ]; linarith [hs.1], by linarith [hs.2]⟩
  have hf_int1 : IntervalIntegrable (fun s ↦ P.f (x s) (u s)) volume (t 0) t_mid := by
    refine (h₁.f_int.congr ?_).mono_set ?_
    · intro s hs
      rw [uIoc_of_le (h₁.t_mono (Fin.zero_le _))] at hs
      have hle : s ≤ t_mid := hs.2
      simp only [x, u, hle, ↓reduceIte]
    · rw [uIcc_of_le (by rw [ht_zero, ← h₁.t_zero]; exact h₁.t_mono (Fin.zero_le _)),
        uIcc_of_le (h₁.t_mono (Fin.zero_le _)), ht_zero, h₁.t_zero]
  have hf_int2 : IntervalIntegrable (fun s ↦ P.f (x s) (u s)) volume
      t_mid (t₂ (Fin.last S₂.length) + δ) := by
    have hshift : IntervalIntegrable (fun s ↦ P.f (x₂ (s - δ)) (u₂ (s - δ))) volume
        (t₂ 0 + δ) (t₂ (Fin.last S₂.length) + δ) :=
      h₂.f_int.comp_sub_right δ (eNorm_lt_top.ne)
    have hadd0 : t₂ 0 + δ = t_mid := by rw [h₂.t_zero]; dsimp [δ]; ring
    rw [hadd0] at hshift
    refine hshift.congr ?_
    intro s hs
    rw [uIoc_of_le h_mid_le_last] at hs
    simp [x, u, not_le.mpr hs.1]
  have hJ_int1 : IntervalIntegrable (fun s ↦ P.J s (x s) (u s)) volume (t 0) t_mid := by
    refine (h₁.J_int.congr ?_).mono_set ?_
    · intro s hs
      rw [uIoc_of_le (h₁.t_mono (Fin.zero_le _))] at hs
      have hle : s ≤ t_mid := hs.2
      simp only [x, u, hle, ↓reduceIte]
    · rw [uIcc_of_le (by rw [ht_zero, ← h₁.t_zero]; exact h₁.t_mono (Fin.zero_le _)),
        uIcc_of_le (h₁.t_mono (Fin.zero_le _)), ht_zero, h₁.t_zero]
  have hJ_int2 : IntervalIntegrable (fun s ↦ P.J s (x s) (u s)) volume
      t_mid (t₂ (Fin.last S₂.length) + δ) := by
    have hshift : IntervalIntegrable (fun s ↦ P.J (s - δ) (x₂ (s - δ)) (u₂ (s - δ))) volume
        (t₂ 0 + δ) (t₂ (Fin.last S₂.length) + δ) :=
      h₂.J_int.comp_sub_right δ (eNorm_lt_top.ne)
    have hadd0 : t₂ 0 + δ = t_mid := by rw [h₂.t_zero]; dsimp [δ]; ring
    rw [hadd0] at hshift
    refine hshift.congr ?_
    intro s hs
    rw [uIoc_of_le h_mid_le_last] at hs
    simp only [x, u, not_le.mpr hs.1, ↓reduceIte]
    rw [hAut (s - δ), hAut s]
  have htraj : FeasibleTraj P x₀ (S₁ ++ S₂) x u t :=
    { seq_nonempty := List.append_ne_nil_of_left_ne_nil h₁.seq_nonempty S₂
      t_zero := ht_zero
      t_mono := ht_mono
      init_eq := by
        have hle : t₁ 0 ≤ t_mid := h₁.t_mono (Fin.zero_le _)
        simp only [x, ht_zero, ← h₁.t_zero, hle, ↓reduceIte, h₁.init_eq]
      cont := hcont
      state_mem := fun s hs ↦ by
        rw [ht_last] at hs
        by_cases hle : s ≤ t_mid
        · simp only [x, hle, ↓reduceIte]
          exact h₁.state_mem s ⟨by linarith [hs.1, ht_zero, h₁.t_zero], hle⟩
        · simp only [x, hle, ↓reduceIte]
          exact h₂.state_mem (s - δ) (h_sub_right s ⟨lt_of_not_ge hle, hs.2⟩)
      control_mem := fun s hs ↦ by
        rw [ht_last] at hs
        by_cases hle : s ≤ t_mid
        · simp only [u, hle, ↓reduceIte]
          exact h₁.control_mem s ⟨by linarith [hs.1, ht_zero, h₁.t_zero], hle⟩
        · simp only [u, hle, ↓reduceIte]
          exact h₂.control_mem (s - δ) (h_sub_right s ⟨lt_of_not_ge hle, hs.2⟩)
      f_int := ht_last ▸ hf_int1.trans hf_int2
      J_int := ht_last ▸ hJ_int1.trans hJ_int2
      hasDeriv := by
        obtain ⟨F₁, hF₁⟩ := h₁.hasDeriv
        obtain ⟨F₂, hF₂⟩ := h₂.hasDeriv
        refine ⟨insert t_mid (F₁ ∪ F₂.image (· + δ)), fun s hs ↦ ?_⟩
        rw [ht_last] at hs
        have hne : s ≠ t_mid := fun h ↦ hs.2 (by simp [h])
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmem : s ∈ Ioo (t₁ 0) t_mid \ (F₁ : Set ℝ) := by
            refine ⟨⟨by linarith [hs.1.1, ht_zero, h₁.t_zero], hlt⟩, fun h ↦ hs.2 ?_⟩
            simp [h]
          have hd := hF₁ s hmem
          have heq : x =ᶠ[nhds s] x₁ := by
            filter_upwards [Iio_mem_nhds hlt] with r hr
            simp [x, hr.le]
          simp only [x, u, hlt.le, ↓reduceIte]
          exact hd.congr_of_eventuallyEq heq
        · have hmem : s - δ ∈ Ioo (t₂ 0) (t₂ (Fin.last S₂.length)) \ (F₂ : Set ℝ) := by
            refine ⟨⟨by rw [h₂.t_zero]; dsimp [δ]; linarith, by linarith [hs.1.2]⟩, fun h ↦ hs.2 ?_⟩
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
            exact Or.inr (Or.inr ⟨s - δ, h, by ring⟩)
          have hd := hF₂ (s - δ) hmem
          have hlin : HasDerivAt (fun r : ℝ ↦ r - δ) 1 s := (hasDerivAt_id' s).sub_const δ
          have hd_shift : HasDerivAt (fun r ↦ x₂ (r - δ)) (P.f (x₂ (s - δ)) (u₂ (s - δ))) s :=
            (hd.scomp s hlin).congr_deriv (one_smul ℝ _)
          have heq : x =ᶠ[nhds s] (fun r ↦ x₂ (r - δ)) := by
            filter_upwards [Ioi_mem_nhds hgt] with r hr
            simp [x, not_le.mpr hr]
          simp only [x, u, not_le.mpr hgt, ↓reduceIte]
          exact hd_shift.congr_of_eventuallyEq heq
      tri_mem := fun i s hs ↦ by
        by_cases hi : i.1 < S₁.length
        · have hidx : (S₁ ++ S₂)[i] = S₁[i.1] := List.getElem_append_left hi
          rw [hidx]
          have hti : t i.castSucc = t₁ ⟨i.1, Nat.lt_succ_of_lt hi⟩ := by simp [t, hi.le]
          have hti1 : t i.succ = t₁ ⟨i.1 + 1, by omega⟩ := by simp [t, hi]
          have hle_mid : s ≤ t_mid := hs.2.trans (hti1 ▸ h₁.t_mono (Fin.mk_le_mk.mpr hi))
          simp only [x, hle_mid, ↓reduceIte]
          exact h₁.tri_mem ⟨i.1, hi⟩ s ⟨hti ▸ hs.1, hti1 ▸ hs.2⟩
        · have hi' : S₁.length ≤ i.1 := not_lt.mp hi
          have hi_lt : i.1 - S₁.length < S₂.length := by
            have := Nat.lt_of_lt_of_eq i.isLt (by rw [hlen]); omega
          have hidx : (S₁ ++ S₂)[i] = S₂[i.1 - S₁.length] := List.getElem_append_right hi'
          rw [hidx]
          let j : Fin S₂.length := ⟨i.1 - S₁.length, hi_lt⟩
          have hti : t i.castSucc = t₂ j.castSucc + δ := by
            by_cases heq : i.1 = S₁.length
            · have heq' : j.castSucc = 0 := Fin.ext (by simp [j, heq])
              have hk : (⟨i.castSucc.1, Nat.lt_succ_of_le (by simp [heq])⟩ :
                  Fin (S₁.length + 1)) = Fin.last S₁.length := Fin.ext (by simp [heq])
              have hle_cast : i.castSucc.1 ≤ S₁.length := by simp [heq]
              simp only [t, hle_cast, ↓reduceDIte, hk, heq', h₂.t_zero]
              change t_mid = P.t₀ + δ
              dsimp [δ]; ring
            · have hn : ¬ i.castSucc.1 ≤ S₁.length := by simp; omega
              simp only [t, hn, ↓reduceDIte]
              congr 2
          have hti1 : t i.succ = t₂ j.succ + δ := by
            have hn : ¬ i.succ.1 ≤ S₁.length := by simp; omega
            have hidx_eq : (⟨i.succ.1 - S₁.length, by
                have := Nat.lt_of_lt_of_eq i.succ.isLt (by rw [hlen]); omega⟩ :
                Fin (S₂.length + 1)) = j.succ := Fin.ext (by simp [j]; omega)
            simp only [t, hn, ↓reduceDIte, hidx_eq]
          by_cases hle : s ≤ t_mid
          · have h_at_mid : s = t_mid := by
              linarith [hs.1, hti, h₂.t_mono (Fin.zero_le j.castSucc), h₂.t_zero]
            have hsub2 : t₂ j.castSucc = P.t₀ := by
              dsimp [δ] at hti
              linarith [hs.1, hti, h₂.t_mono (Fin.zero_le j.castSucc), h₂.t_zero]
            have hmem0 := h₂.tri_mem j P.t₀ ⟨by rw [hsub2], by
              rw [← hsub2]; exact h₂.t_mono (Fin.castSucc_le_succ j)⟩
            have heq : x s = x_M := by
              simp only [x, h_at_mid, le_rfl, ↓reduceIte]
              exact hjoin
            have heq2 : x₂ P.t₀ = x_M := by rw [← h₂.t_zero, h₂.init_eq]
            change x s ∈ P.triRegion S₂[j.1]
            rwa [heq, ← heq2]
          · simp only [x, hle, ↓reduceIte]
            exact h₂.tri_mem j (s - δ) ⟨by linarith [hs.1, hti], by linarith [hs.2, hti1]⟩ }
  refine ⟨htraj, ?_, ?_⟩
  · by_cases hlt : t_mid < t₂ (Fin.last S₂.length) + δ
    · have hnle : ¬ t₂ (Fin.last S₂.length) + δ ≤ t_mid := not_le.mpr hlt
      simp only [x, ht_last, hnle, ↓reduceIte, add_sub_cancel_right]
    · have heq : t₂ (Fin.last S₂.length) + δ = t_mid := le_antisymm (not_lt.mp hlt) h_mid_le_last
      have hlast2 : t₂ (Fin.last S₂.length) = P.t₀ := by dsimp [δ] at heq; linarith
      simp only [x, ht_last, heq, le_rfl, ↓reduceIte]
      exact hjoin.trans (h₂.init_eq.symm.trans (by rw [h₂.t_zero, hlast2]))
  · rw [trajCost_eq_integral htraj, trajCost_eq_integral h₁, trajCost_eq_integral h₂, ht_last]
    rw [← intervalIntegral.integral_add_adjacent_intervals hJ_int1 hJ_int2]
    congr 1
    · have hle1 : P.t₀ ≤ t_mid := by rw [← h₁.t_zero]; exact h₁.t_mono (Fin.zero_le _)
      rw [ht_zero, h₁.t_zero]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hle1] at hs
      simp [x, u, hs.2]
    · have hadd0 : t_mid = t₂ 0 + δ := by rw [h₂.t_zero]; dsimp [δ]; ring
      rw [hadd0]
      have hcongr1 : ∫ s in t₂ 0 + δ..t₂ (Fin.last S₂.length) + δ, P.J s (x s) (u s) =
          ∫ s in t₂ 0 + δ..t₂ (Fin.last S₂.length) + δ, P.J 0 (x₂ (s - δ)) (u₂ (s - δ)) := by
        refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
        rw [← hadd0, uIoc_of_le h_mid_le_last] at hs
        simp only [x, u, not_le.mpr hs.1, ↓reduceIte, hAut s]
      rw [hcongr1]
      have hcomp := intervalIntegral.integral_comp_sub_right (fun s ↦ P.J 0 (x₂ s) (u₂ s)) δ
        (a := t₂ 0 + δ) (b := t₂ (Fin.last S₂.length) + δ)
      simp only [add_sub_cancel_right] at hcomp
      rw [hcomp]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hAut s]

private lemma ereal_le_of_forall_gt {a : EReal} {r : ℝ}
    (h : ∀ z : ℝ, r < z → a ≤ (z : EReal)) : a ≤ (r : EReal) := by
  by_contra hlt
  rw [not_le] at hlt
  by_cases htop : a = ⊤
  · have := h (r + 1) (by linarith)
    rw [htop] at this
    exact (EReal.coe_lt_top (r + 1)).not_ge this
  have hbot : a ≠ ⊥ := fun hb ↦ by rw [hb] at hlt; exact (EReal.bot_lt_coe r).not_gt hlt
  have hrlt : r < a.toReal := EReal.coe_lt_coe_iff.mp (by rwa [EReal.coe_toReal htop hbot])
  let z : ℝ := (r + a.toReal) / 2
  have hz1 : r < z := by dsimp [z]; linarith
  have hz2 : z < a.toReal := by dsimp [z]; linarith
  have hle := h z hz1
  have hlt2 : (z : EReal) < a := by
    rw [← EReal.coe_toReal htop hbot]
    exact EReal.coe_lt_coe_iff.mpr hz2
  exact hlt2.not_ge hle

/-- Triangle inequality for fixed-endpoint value functions (`Q(x₀, S₁ ++ S₂, x_f) ≤ Q(x₀, S₁, x_M)
+ Q(x_M, S₂, x_f)`) for autonomous nonnegative problems. -/
theorem ControlProblem.fixedValue_append_le {P : ControlProblem State U Tri} (hJ : P.NonnegCost)
    (hAut : P.IsAutonomous) (x₀ x_M x_f : State) (S₁ S₂ : List Tri) :
    P.fixedValue x₀ (S₁ ++ S₂) x_f ≤ P.fixedValue x₀ S₁ x_M + P.fixedValue x_M S₂ x_f := by
  have h1_nonneg : 0 ≤ P.fixedValue x₀ S₁ x_M := P.fixedValue_nonneg hJ x₀ S₁ x_M
  have h2_nonneg : 0 ≤ P.fixedValue x_M S₂ x_f := P.fixedValue_nonneg hJ x_M S₂ x_f
  by_cases htop1 : P.fixedValue x₀ S₁ x_M = ⊤
  · rw [htop1, EReal.top_add_of_ne_bot (ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero h2_nonneg))]
    exact le_top
  by_cases htop2 : P.fixedValue x_M S₂ x_f = ⊤
  · rw [htop2, EReal.add_top_of_ne_bot (ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero h1_nonneg))]
    exact le_top
  have hbot1 : P.fixedValue x₀ S₁ x_M ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero h1_nonneg)
  have hbot2 : P.fixedValue x_M S₂ x_f ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero h2_nonneg)
  let r₁ := (P.fixedValue x₀ S₁ x_M).toReal
  let r₂ := (P.fixedValue x_M S₂ x_f).toReal
  rw [← EReal.coe_toReal htop1 hbot1, ← EReal.coe_toReal htop2 hbot2, ← EReal.coe_add]
  refine ereal_le_of_forall_gt fun z hz ↦ ?_
  have hε : 0 < z - (r₁ + r₂) := sub_pos.mpr hz
  let ε := (z - (r₁ + r₂)) / 2
  have h1_lt : P.fixedValue x₀ S₁ x_M < ((r₁ + ε : ℝ) : EReal) := by
    rw [← EReal.coe_toReal htop1 hbot1, EReal.coe_lt_coe_iff]
    dsimp [r₁, ε]; linarith
  have h2_lt : P.fixedValue x_M S₂ x_f < ((r₂ + ε : ℝ) : EReal) := by
    rw [← EReal.coe_toReal htop2 hbot2, EReal.coe_lt_coe_iff]
    dsimp [r₂, ε]; linarith
  obtain ⟨c₁, ⟨x₁, u₁, t₁, htraj₁, hfin₁, rfl⟩, hc₁⟩ := sInf_lt_iff.mp h1_lt
  obtain ⟨c₂, ⟨x₂, u₂, t₂, htraj₂, hfin₂, rfl⟩, hc₂⟩ := sInf_lt_iff.mp h2_lt
  obtain ⟨htraj, hfin, hcost⟩ := htraj₁.splice hAut htraj₂ hfin₁
  have hfin' : _ = x_f := hfin.trans hfin₂
  have hle : P.fixedValue x₀ (S₁ ++ S₂) x_f ≤ (trajCost P (S₁ ++ S₂) _ _ _ : EReal) :=
    sInf_le ⟨_, _, _, htraj, hfin', rfl⟩
  refine hle.trans ?_
  rw [hcost, EReal.coe_add]
  have hc₁' : trajCost P S₁ x₁ u₁ t₁ < r₁ + ε := EReal.coe_lt_coe_iff.mp hc₁
  have hc₂' : trajCost P S₂ x₂ u₂ t₂ < r₂ + ε := EReal.coe_lt_coe_iff.mp hc₂
  rw [← EReal.coe_add]
  have hε_sum : r₁ + ε + (r₂ + ε) = z := by dsimp [ε]; ring
  exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- Bellman lower bound for `fixedValue` on `S₁ ++ S₂` (`S₁, S₂ ≠ []`) when `P` is autonomous:
`⨅ x_M, Q(x₀, S₁, x_M) + Q(x_M, S₂, x_f) ≤ Q(x₀, S₁ ++ S₂, x_f)`. -/
theorem ControlProblem.iInf_fixedValue_le_append {P : ControlProblem State U Tri}
    (hAut : P.IsAutonomous) (x₀ x_f : State) {S₁ S₂ : List Tri} (h₁ : S₁ ≠ []) (h₂ : S₂ ≠ []) :
    (⨅ x_M : State, P.fixedValue x₀ S₁ x_M + P.fixedValue x_M S₂ x_f) ≤
      P.fixedValue x₀ (S₁ ++ S₂) x_f := by
  refine le_sInf ?_
  rintro c ⟨x, u, t, htraj, hfin, rfl⟩
  let idxM : Fin ((S₁ ++ S₂).length + 1) := ⟨S₁.length, by rw [List.length_append]; omega⟩
  let δ : ℝ := t idxM - P.t₀
  let x_M := x (t idxM)
  have hpre := htraj.restrict_prefix h₁
  have hsuf := htraj.restrict_suffix hAut h₂
  have hcost := trajCost_append_split hAut h₁ h₂ htraj
  have hpre_fin : x (t ⟨(Fin.last S₁.length).1, by rw [List.length_append]; omega⟩) = x_M := rfl
  have hsuf_fin : x (t ⟨S₁.length + (Fin.last S₂.length).1,
      by rw [List.length_append]; omega⟩ - δ + δ) = x_f := by
    have hidx : (⟨S₁.length + (Fin.last S₂.length).1, by rw [List.length_append]; omega⟩ :
        Fin ((S₁ ++ S₂).length + 1)) = Fin.last (S₁ ++ S₂).length :=
      Fin.ext (by simp [List.length_append])
    rw [hidx, sub_add_cancel]
    exact hfin
  have hle1 : P.fixedValue x₀ S₁ x_M ≤
      (trajCost P S₁ x u (fun i ↦ t ⟨i.1, by rw [List.length_append]; omega⟩) : EReal) :=
    sInf_le ⟨x, u, fun i ↦ t ⟨i.1, by rw [List.length_append]; omega⟩, hpre, hpre_fin, rfl⟩
  have hle2 : P.fixedValue x_M S₂ x_f ≤
      (trajCost P S₂ (fun s ↦ x (s + δ)) (fun s ↦ u (s + δ))
        (fun j ↦ t ⟨S₁.length + j.1, by rw [List.length_append]; omega⟩ - δ) : EReal) :=
    sInf_le ⟨_, _, _, hsuf, hsuf_fin, rfl⟩
  refine iInf_le_of_le x_M ?_
  refine (add_le_add hle1 hle2).trans ?_
  rw [← EReal.coe_add, ← hcost]

/-- Dynamic programming splitting identity for autonomous nonnegative problems:
`Q(x₀, S₁ ++ S₂, x_f) = ⨅ x_M, Q(x₀, S₁, x_M) + Q(x_M, S₂, x_f)`. -/
theorem ControlProblem.fixedValue_append_eq_iInf {P : ControlProblem State U Tri}
    (hJ : P.NonnegCost) (hAut : P.IsAutonomous) (x₀ x_f : State) {S₁ S₂ : List Tri}
    (h₁ : S₁ ≠ []) (h₂ : S₂ ≠ []) :
    P.fixedValue x₀ (S₁ ++ S₂) x_f =
      ⨅ x_M : State, P.fixedValue x₀ S₁ x_M + P.fixedValue x_M S₂ x_f :=
  le_antisymm
    (le_iInf fun x_M ↦ P.fixedValue_append_le hJ hAut x₀ x_M x_f S₁ S₂)
    (P.iInf_fixedValue_le_append hAut x₀ x_f h₁ h₂)

/-- Assumption 2: `h(x_M, x_f)` lower-bounds `Q(x_M, S, x_f)` for every non-empty triangle
sequence `S`. -/
def ControlProblem.IsAdmissibleHeuristic (P : ControlProblem State U Tri)
    (h : State → State → ℝ) : Prop :=
  ∀ x_M x_f : State, ∀ S : List Tri, S ≠ [] → (h x_M x_f : EReal) ≤ P.fixedValue x_M S x_f

/-- Definitional unfolding of `ControlProblem.IsAdmissibleHeuristic`. -/
lemma ControlProblem.isAdmissibleHeuristic_def (P : ControlProblem State U Tri)
    (h : State → State → ℝ) :
    P.IsAdmissibleHeuristic h =
      ∀ x_M x_f : State, ∀ S : List Tri, S ≠ [] →
        (h x_M x_f : EReal) ≤ P.fixedValue x_M S x_f := by
  rfl

/-- Heuristic lower-bound formula `\underline{Q}` (Eq. `(7)`) parameterized by the junction state
`x_M`: `V(x₀, S) + h(x_M, x_f)`. -/
noncomputable def ControlProblem.freeLowerBoundAt (P : ControlProblem State U Tri)
    (h : State → State → ℝ) (x₀ : State) (S : List Tri) (x_M x_f : State) : EReal :=
  P.freeValue x₀ S + (h x_M x_f : EReal)

/-- Definitional unfolding of `ControlProblem.freeLowerBoundAt`. -/
lemma ControlProblem.freeLowerBoundAt_def (P : ControlProblem State U Tri) (h : State → State → ℝ)
    (x₀ : State) (S : List Tri) (x_M x_f : State) :
    P.freeLowerBoundAt h x₀ S x_M x_f = P.freeValue x₀ S + (h x_M x_f : EReal) := by
  rfl

/-- Joint-infimum lower bound `\inf_{x_M} (Q(x₀, S, x_M) + h(x_M, x_f))`. -/
noncomputable def ControlProblem.jointInfLowerBound (P : ControlProblem State U Tri)
    (h : State → State → ℝ) (x₀ : State) (S : List Tri) (x_f : State) : EReal :=
  ⨅ x_M : State, P.fixedValue x₀ S x_M + (h x_M x_f : EReal)

/-- Definitional unfolding of `ControlProblem.jointInfLowerBound`. -/
lemma ControlProblem.jointInfLowerBound_def (P : ControlProblem State U Tri)
    (h : State → State → ℝ) (x₀ : State) (S : List Tri) (x_f : State) :
    P.jointInfLowerBound h x₀ S x_f =
      ⨅ x_M : State, P.fixedValue x₀ S x_M + (h x_M x_f : EReal) := by
  rfl

/-- Repaired Lemma 3 (Eq. `(8)`, junction-state form): for any feasible trajectory on `S₁ ++ S₂`
reaching `x_f` with autonomous running cost and admissible heuristic `h`, evaluating
`\underline{Q}` at the actual junction state `x_M = x(t_{M})` lower-bounds the trajectory cost. -/
theorem ControlProblem.fixedValue_ge_junction_lowerBound {P : ControlProblem State U Tri}
    (hAut : P.IsAutonomous) {h : State → State → ℝ} (hAd : P.IsAdmissibleHeuristic h)
    {x₀ x_f : State} {S₁ S₂ : List Tri} (h₁ : S₁ ≠ []) (h₂ : S₂ ≠ []) {x : ℝ → State}
    {u : ℝ → U} {t : Fin ((S₁ ++ S₂).length + 1) → ℝ} (htraj : FeasibleTraj P x₀ (S₁ ++ S₂) x u t)
    (hfin : x (t (Fin.last (S₁ ++ S₂).length)) = x_f) :
    let idxM : Fin ((S₁ ++ S₂).length + 1) := ⟨S₁.length, by rw [List.length_append]; omega⟩
    P.freeLowerBoundAt h x₀ S₁ (x (t idxM)) x_f ≤ (trajCost P (S₁ ++ S₂) x u t : EReal) := by
  intro idxM
  let δ : ℝ := t idxM - P.t₀
  let x_M := x (t idxM)
  have hpre := htraj.restrict_prefix h₁
  have hsuf := htraj.restrict_suffix hAut h₂
  have hcost := trajCost_append_split hAut h₁ h₂ htraj
  have hsuf_fin : x (t ⟨S₁.length + (Fin.last S₂.length).1,
      by rw [List.length_append]; omega⟩ - δ + δ) = x_f := by
    have hidx : (⟨S₁.length + (Fin.last S₂.length).1, by rw [List.length_append]; omega⟩ :
        Fin ((S₁ ++ S₂).length + 1)) = Fin.last (S₁ ++ S₂).length :=
      Fin.ext (by simp [List.length_append])
    rw [hidx, sub_add_cancel]
    exact hfin
  have hV : P.freeValue x₀ S₁ ≤
      (trajCost P S₁ x u (fun i ↦ t ⟨i.1, by rw [List.length_append]; omega⟩) : EReal) :=
    sInf_le ⟨x, u, fun i ↦ t ⟨i.1, by rw [List.length_append]; omega⟩, hpre, rfl⟩
  have hQ2 : P.fixedValue x_M S₂ x_f ≤
      (trajCost P S₂ (fun s ↦ x (s + δ)) (fun s ↦ u (s + δ))
        (fun j ↦ t ⟨S₁.length + j.1, by rw [List.length_append]; omega⟩ - δ) : EReal) :=
    sInf_le ⟨_, _, _, hsuf, hsuf_fin, rfl⟩
  have hh : (h x_M x_f : EReal) ≤
      (trajCost P S₂ (fun s ↦ x (s + δ)) (fun s ↦ u (s + δ))
        (fun j ↦ t ⟨S₁.length + j.1, by rw [List.length_append]; omega⟩ - δ) : EReal) :=
    (hAd x_M x_f S₂ h₂).trans hQ2
  refine (add_le_add hV hh).trans ?_
  rw [← EReal.coe_add, ← hcost]

/-- Repaired Lemma 3 (Eq. `(8)`, joint interface infimum):
`\inf_{x_M} (Q(x₀, S₁, x_M) + h(x_M, x_f)) ≤ Q(x₀, S₁ ++ S₂, x_f)`. -/
theorem ControlProblem.fixedValue_ge_jointInfLowerBound {P : ControlProblem State U Tri}
    (hAut : P.IsAutonomous) {h : State → State → ℝ} (hAd : P.IsAdmissibleHeuristic h)
    (x₀ x_f : State) {S₁ S₂ : List Tri} (h₁ : S₁ ≠ []) (h₂ : S₂ ≠ []) :
    P.jointInfLowerBound h x₀ S₁ x_f ≤ P.fixedValue x₀ (S₁ ++ S₂) x_f := by
  refine le_trans (iInf_mono fun x_M ↦ add_le_add_right (hAd x_M x_f S₂ h₂) _) ?_
  exact P.iInf_fixedValue_le_append hAut x₀ x_f h₁ h₂

/-- Repaired Lemma 3 (Eq. `(8)`, terminal-triangle infimum):
`V(x₀, S₁) + \inf_{x_M \in T_{M-1}} h(x_M, x_f) ≤ Q(x₀, S₁ ++ S₂, x_f)`. -/
theorem ControlProblem.fixedValue_ge_infHeuristicLowerBound {P : ControlProblem State U Tri}
    (hAut : P.IsAutonomous) {h : State → State → ℝ} (hAd : P.IsAdmissibleHeuristic h)
    (x₀ x_f : State) {S₁ S₂ : List Tri} (h₁ : S₁ ≠ []) (h₂ : S₂ ≠ []) :
    P.freeValue x₀ S₁ + (⨅ x_M ∈ P.triRegion (S₁.getLast h₁), (h x_M x_f : EReal)) ≤
      P.fixedValue x₀ (S₁ ++ S₂) x_f := by
  refine le_sInf ?_
  rintro c ⟨x, u, t, htraj, hfin, rfl⟩
  let idxM : Fin ((S₁ ++ S₂).length + 1) := ⟨S₁.length, by rw [List.length_append]; omega⟩
  have hpre := htraj.restrict_prefix h₁
  have hmem : x (t idxM) ∈ P.triRegion (S₁.getLast h₁) := hpre.last_mem_triRegion
  have hinf : (⨅ x_M ∈ P.triRegion (S₁.getLast h₁), (h x_M x_f : EReal)) ≤
      (h (x (t idxM)) x_f : EReal) :=
    iInf_le_of_le (x (t idxM)) (iInf_le _ hmem)
  have hj := P.fixedValue_ge_junction_lowerBound hAut hAd h₁ h₂ htraj hfin
  exact (add_le_add_right hinf _).trans hj

/-- Special case of Lemma 3 (Eq. `(8)`) for the zero heuristic `h = 0` (used in the
minimum-energy example): `V(x₀, S₁) ≤ Q(x₀, S₁ ++ S₂, x_f)`. -/
theorem ControlProblem.fixedValue_ge_freeValue_of_zero_heuristic {P : ControlProblem State U Tri}
    (hJ : P.NonnegCost) (x₀ x_f : State) {S₁ : List Tri} (h₁ : S₁ ≠ []) (S₂ : List Tri) :
    P.freeValue x₀ S₁ ≤ P.fixedValue x₀ (S₁ ++ S₂) x_f :=
  (P.freeValue_mono_prefix hJ x₀ h₁ S₂).trans (P.freeValue_le_fixedValue x₀ (S₁ ++ S₂) x_f)

/-- Assumption 4: states in `T` within Euclidean distance `ε` share an optimal suffix `S*` to `x_f`
whose fixed-endpoint values differ by at most `δ`. -/
def ControlProblem.HasConvergentPaths (P : ControlProblem State U Tri) (ε δ : ℝ) (T : Tri)
    (x_f : State) (S_star : List Tri) : Prop :=
  ∀ x₁ ∈ P.triRegion T, ∀ x₂ ∈ P.triRegion T, dist x₁ x₂ ≤ ε →
    |((P.fixedValue x₁ S_star x_f).toReal - (P.fixedValue x₂ S_star x_f).toReal)| ≤ δ

/-- Definitional unfolding of `ControlProblem.HasConvergentPaths`. -/
lemma ControlProblem.hasConvergentPaths_def (P : ControlProblem State U Tri) (ε δ : ℝ) (T : Tri)
    (x_f : State) (S_star : List Tri) :
    P.HasConvergentPaths ε δ T x_f S_star =
      (∀ x₁ ∈ P.triRegion T, ∀ x₂ ∈ P.triRegion T, dist x₁ x₂ ≤ ε →
        |((P.fixedValue x₁ S_star x_f).toReal - (P.fixedValue x₂ S_star x_f).toReal)| ≤ δ) := by
  rfl

/-- Exact equal-endpoint pruning bound (`content/method.tex:401-405`): if `Q(x₀, S₁, x_M) ≤
Q(x₀, S₂, x_M)` at the shared junction state `x_M`, then `S₁ ++ R` is at least as good as `S₂`
extended through `x_M` along `R`. -/
theorem ControlProblem.fixedValue_append_le_of_fixedValue_le {P : ControlProblem State U Tri}
    (hJ : P.NonnegCost) (hAut : P.IsAutonomous) {x₀ x_M x_f : State} {S₁ S₂ R : List Tri}
    (hle : P.fixedValue x₀ S₁ x_M ≤ P.fixedValue x₀ S₂ x_M) :
    P.fixedValue x₀ (S₁ ++ R) x_f ≤ P.fixedValue x₀ S₂ x_M + P.fixedValue x_M R x_f :=
  (P.fixedValue_append_le hJ hAut x₀ x_M x_f S₁ R).trans (add_le_add_left hle _)

/-- Approximate pruning bound under Assumption 4 (`content/method.tex:405-409`). -/
theorem ControlProblem.fixedValue_append_le_of_convergentPaths {P : ControlProblem State U Tri}
    (hJ : P.NonnegCost) (hAut : P.IsAutonomous) {ε δ : ℝ} {T : Tri} {x₀ x₁ x₂ x_f : State}
    {S₁ S₂ S_star : List Tri}
    (hconv : P.HasConvergentPaths ε δ T x_f S_star)
    (hx₁ : x₁ ∈ P.triRegion T) (hx₂ : x₂ ∈ P.triRegion T) (hdist : dist x₁ x₂ ≤ ε)
    (hfin1 : P.fixedValue x₀ S₁ x₁ ≠ ⊤) (hfin2 : P.fixedValue x₀ S₂ x₂ ≠ ⊤)
    (hfin_s1 : P.fixedValue x₁ S_star x_f ≠ ⊤)
    (hle : P.fixedValue x₀ S₁ x₁ ≤ P.fixedValue x₀ S₂ x₂) :
    (P.fixedValue x₀ (S₁ ++ S_star) x_f).toReal ≤
      (P.fixedValue x₀ S₂ x₂).toReal + (P.fixedValue x₂ S_star x_f).toReal + δ := by
  have h1 := P.fixedValue_append_le hJ hAut x₀ x₁ x_f S₁ S_star
  have hb_app : P.fixedValue x₀ (S₁ ++ S_star) x_f ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (P.fixedValue_nonneg hJ x₀ _ x_f))
  have hb1 : P.fixedValue x₀ S₁ x₁ ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (P.fixedValue_nonneg hJ x₀ S₁ x₁))
  have hbs1 : P.fixedValue x₁ S_star x_f ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (P.fixedValue_nonneg hJ x₁ S_star x_f))
  have h1_real : (P.fixedValue x₀ (S₁ ++ S_star) x_f).toReal ≤
      (P.fixedValue x₀ S₁ x₁).toReal + (P.fixedValue x₁ S_star x_f).toReal := by
    have hle_r := EReal.toReal_le_toReal h1 hb_app (EReal.add_ne_top hfin1 hfin_s1)
    rwa [EReal.toReal_add hfin1 hb1 hfin_s1 hbs1] at hle_r
  have hle_real : (P.fixedValue x₀ S₁ x₁).toReal ≤ (P.fixedValue x₀ S₂ x₂).toReal :=
    EReal.toReal_le_toReal hle hb1 hfin2
  have hdiff := (abs_le.mp (hconv x₁ hx₁ x₂ hx₂ hdist)).2
  linarith

end SplittingAndLowerBounds

end Papers.arxiv_2010_14428
