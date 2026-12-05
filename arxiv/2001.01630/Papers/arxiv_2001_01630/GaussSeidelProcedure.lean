module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Øystein S. Klemetsdal, Atgeirr F.
   Rasmussen, Olav Møyner, Knut-Andreas Lie, "Efficient Reordered Nonlinear Gauss--Seidel Solvers
   With Higher Order For Black-Oil Models", arXiv:2001.01630, https://arxiv.org/abs/2001.01630v1,
   DOI: https://doi.org/10.1007/s10596-019-09844-5. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2001_01630.FluxReordering

/-!
# Nonlinear Gauss--Seidel Solver, Component-Wise Solution Procedure & Inactive-Cell Skipping

Formalization of Section 5.3 (*Nonlinear Gauss--Seidel solvers*) and Section 6 (*Solution
procedure*, including the inactive-component skip rule) for Øystein S. Klemetsdal, Atgeirr F.
Rasmussen, Olav Møyner, and Knut-Andreas Lie, *"Efficient Reordered Nonlinear Gauss--Seidel Solvers
With Higher Order For Black-Oil Models"*, *Computational Geosciences* (`arXiv:2001.01630v1`):

1. **Single-cell and single-pass nonlinear Gauss--Seidel sweeps**:
   fixed-point invariance (`gaussSeidelCellStep_eq_self`, `gaussSeidelSweep_eq_self_of_fixed`),
   support locality (`gaussSeidelSweep_eq_of_notMem`), preservation of previously solved upstream
   residuals (`gaussSeidelCellStep_preserves_upstream`), and single-pass exact convergence on
   acyclic intercell flux digraphs (`gaussSeidelSweep_solves_acyclic`).
2. **Multi-iteration nonlinear Gauss--Seidel inside counter-current SCC supernodes**:
   `iterateGaussSeidelSweep`, support invariance outside the cycle
   (`iterateGaussSeidelSweep_eq_of_notMem`), and fixed-point preservation
   (`iterateGaussSeidelSweep_eq_self_of_fixed`).
3. **Topologically ordered supernode sweep and inactive-component skipping**:
   soundness of skipping converged components whose upstream neighbors did not change during the
   time step (`inactive_component_skip_sound`), conditional component solver
   (`conditionalComponentStep`, `componentSweep`), and end-to-end global transport convergence
   across condensed SCC supernodes (`componentSweep_solves_all`), illustrated by an explicit
   four-cell counter-current + inactive-cell reservoir witness
   (`exists_fin_four_supernode_sweep_and_skip_witness`).

## Main declarations

* `Papers.arxiv_2001_01630.gaussSeidelCellStep_eq_self`,
  `Papers.arxiv_2001_01630.gaussSeidelSweep_eq_self_of_fixed`,
  `gaussSeidelSweep_eq_of_notMem`, `gaussSeidelSweep_solves_acyclic`.
* `iterateGaussSeidelSweep`, `iterateGaussSeidelSweep_eq_of_notMem`,
  `iterateGaussSeidelSweep_eq_self_of_fixed`.
* `inactive_component_skip_sound`, `conditionalComponentStep`, `componentSweep`,
  `componentSweep_solves_all`, `exists_fin_four_supernode_sweep_and_skip_witness`.

## Source correspondence

* `paper.tex` (`arXiv:2001.01630v1`):
  - Section 5.3 (lines 375–377, ): `gaussSeidelCellStep_eq_self`,
    `gaussSeidelSweep_eq_self_of_fixed`, `gaussSeidelSweep_eq_of_notMem`,
    `gaussSeidelCellStep_preserves_upstream`, `gaussSeidelSweep_solves_acyclic`,
    `iterateGaussSeidelSweep`, `iterateGaussSeidelSweep_eq_of_notMem`,
    `iterateGaussSeidelSweep_eq_self_of_fixed`.
  - Section 6 (lines 378–380, ):
    `inactive_component_skip_sound`, `conditionalComponentStep`, `componentSweep`,
    `componentSweep_solves_all`, `exists_fin_four_supernode_sweep_and_skip_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset Relation

namespace Papers.arxiv_2001_01630

/-! ### 1. Nonlinear Gauss--Seidel Cell Steps & Single-Pass Acyclic Exactness -/

section NonlinearGaussSeidel

variable {Cell W : Type*} [DecidableEq Cell]

/-- When `solveCell i S = S i`, a single Gauss--Seidel step at cell `i` leaves `S` unchanged. -/
theorem gaussSeidelCellStep_eq_self (solveCell : (i : Cell) → (Cell → W) → W)
    {i : Cell} {S : Cell → W} (hfix : solveCell i S = S i) :
    gaussSeidelCellStep solveCell i S = S := by
  ext j
  by_cases hij : j = i
  · subst hij; simp [hfix]
  · simp [hij]

/-- Any cell `c` not appearing in `order` is left untouched by `gaussSeidelSweep`. -/
theorem gaussSeidelSweep_eq_of_notMem (solveCell : (i : Cell) → (Cell → W) → W)
    (order : List Cell) (S : Cell → W) {c : Cell} (hc : c ∉ order) :
    gaussSeidelSweep solveCell order S c = S c := by
  induction order generalizing S with
  | nil => rfl
  | cons i rest ih =>
    have hne : c ≠ i := fun heq ↦ hc (heq ▸ List.mem_cons_self)
    have hrest : c ∉ rest := fun hmem ↦ hc (List.mem_cons_of_mem i hmem)
    rw [gaussSeidelSweep_cons, ih _ hrest, gaussSeidelCellStep_of_ne solveCell hne]

/-- If every cell in `order` is already a fixed point of `solveCell`, then `gaussSeidelSweep`
leaves `S` unchanged. -/
theorem gaussSeidelSweep_eq_self_of_fixed (solveCell : (i : Cell) → (Cell → W) → W)
    (order : List Cell) (S : Cell → W) (hfix : ∀ i ∈ order, solveCell i S = S i) :
    gaussSeidelSweep solveCell order S = S := by
  induction order with
  | nil => rfl
  | cons i rest ih =>
    rw [gaussSeidelSweep_cons,
      gaussSeidelCellStep_eq_self solveCell (hfix i List.mem_cons_self),
      ih fun j hj ↦ hfix j (List.mem_cons_of_mem i hj)]

/-- Updating cell `i` via `gaussSeidelCellStep` preserves `R _ j = 0` for every cell `j ≠ i`
that has no incoming arc from `i` (`¬ D.Adj i j`). -/
theorem gaussSeidelCellStep_preserves_upstream {F : Type*} [Zero F]
    {D : Digraph Cell} {R : (Cell → W) → (Cell → F)}
    (solveCell : (i : Cell) → (Cell → W) → W)
    (hlocal : IsUpstreamLocal D R) {i j : Cell} {S : Cell → W}
    (hne : j ≠ i) (hnadj : ¬ D.Adj i j) (hRj : R S j = 0) :
    R (gaussSeidelCellStep solveCell i S) j = 0 := by
  have heq : R (gaussSeidelCellStep solveCell i S) j = R S j := by
    refine isUpstreamLocal_iff.mp hlocal j _ _
      (gaussSeidelCellStep_of_ne solveCell hne S) fun u hu ↦ ?_
    have hui : u ≠ i := fun heq ↦ hnadj (heq ▸ hu)
    exact gaussSeidelCellStep_of_ne solveCell hui S
  rw [heq, hRj]

/-- **Single-pass exactness of reordered nonlinear Gauss--Seidel on acyclic flux graphs**:
if `R` is upstream-local with respect to `D`, `order : List Cell` is a topological ordering of all
cells (`order.Nodup`, `∀ c, c ∈ order`, and `D.Adj u v → order.idxOf u < order.idxOf v`),
and `solveCell i S` solves the local single-cell residual
(`R (gaussSeidelCellStep solveCell i S) i = 0`), then a single forward sweep
`gaussSeidelSweep solveCell order S₀` annihilates `R _ i = 0` for every cell `i : Cell`. -/
theorem gaussSeidelSweep_solves_acyclic {F : Type*} [Zero F]
    {D : Digraph Cell} {R : (Cell → W) → (Cell → F)}
    (solveCell : (i : Cell) → (Cell → W) → W) (order : List Cell) (S₀ : Cell → W)
    (hlocal : IsUpstreamLocal D R) (hnodup : order.Nodup) (hcov : ∀ c : Cell, c ∈ order)
    (htopo : ∀ ⦃u v : Cell⦄, D.Adj u v → order.idxOf u < order.idxOf v)
    (hsolve : ∀ (i : Cell) (S : Cell → W), R (gaussSeidelCellStep solveCell i S) i = 0)
    (i : Cell) :
    R (gaussSeidelSweep solveCell order S₀) i = 0 := by
  have hpref : ∀ (pre suf : List Cell) (S : Cell → W),
      order = pre ++ suf → (∀ c ∈ pre, R S c = 0) →
      ∀ c : Cell, R (gaussSeidelSweep solveCell suf S) c = 0 := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro S hord hpre c
      rw [gaussSeidelSweep_nil]
      have hc : c ∈ pre := by
        have hmem := hcov c
        rw [hord, List.append_nil] at hmem
        exact hmem
      exact hpre c hc
    | cons x rest ih =>
      intro S hord hpre c
      rw [gaussSeidelSweep_cons]
      refine ih (pre ++ [x]) (gaussSeidelCellStep solveCell x S)
        (by rw [hord, List.append_assoc, List.singleton_append]) (fun y hy ↦ ?_) c
      rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy_pre | rfl
      · have hx_not_pre : x ∉ pre := by
          have hnd := hnodup
          rw [hord, List.nodup_append] at hnd
          exact fun hx_mem ↦ hnd.2.2 x hx_mem x List.mem_cons_self rfl
        have hyx : y ≠ x := fun heq ↦ hx_not_pre (heq ▸ hy_pre)
        have hnadj : ¬ D.Adj x y := by
          intro hadj
          have hlt := htopo hadj
          have hidx_y : order.idxOf y < pre.length := by
            rw [hord, List.idxOf_append_of_mem hy_pre]
            exact List.idxOf_lt_length_of_mem hy_pre
          have hidx_x : order.idxOf x = pre.length := by
            rw [hord, List.idxOf_append_of_notMem hx_not_pre, List.idxOf_cons_self, add_zero]
          omega
        exact gaussSeidelCellStep_preserves_upstream solveCell hlocal hyx hnadj (hpre y hy_pre)
      · exact hsolve y S
  exact hpref [] order S₀ rfl (fun _ h ↦ by simp at h) i

/-- Multi-iteration nonlinear Gauss--Seidel loop (`k` sweeps) over a coupled supernode/cycle
`cycle : List Cell`. -/
def iterateGaussSeidelSweep (solveCell : (i : Cell) → (Cell → W) → W)
    (cycle : List Cell) (k : ℕ) (S : Cell → W) : Cell → W :=
  (gaussSeidelSweep solveCell cycle)^[k] S

theorem iterateGaussSeidelSweep_def (solveCell : (i : Cell) → (Cell → W) → W)
    (cycle : List Cell) (k : ℕ) (S : Cell → W) :
    iterateGaussSeidelSweep solveCell cycle k S = (gaussSeidelSweep solveCell cycle)^[k] S := rfl

@[simp, grind =]
theorem iterateGaussSeidelSweep_zero (solveCell : (i : Cell) → (Cell → W) → W)
    (cycle : List Cell) (S : Cell → W) :
    iterateGaussSeidelSweep solveCell cycle 0 S = S := rfl

@[simp, grind =]
theorem iterateGaussSeidelSweep_succ (solveCell : (i : Cell) → (Cell → W) → W)
    (cycle : List Cell) (k : ℕ) (S : Cell → W) :
    iterateGaussSeidelSweep solveCell cycle (k + 1) S =
      iterateGaussSeidelSweep solveCell cycle k (gaussSeidelSweep solveCell cycle S) := rfl

/-- Any cell `c ∉ cycle` outside the coupled supernode is left completely unchanged by arbitrary
many nonlinear Gauss--Seidel iterations on `cycle`. -/
theorem iterateGaussSeidelSweep_eq_of_notMem (solveCell : (i : Cell) → (Cell → W) → W)
    (cycle : List Cell) (k : ℕ) (S : Cell → W) {c : Cell} (hc : c ∉ cycle) :
    iterateGaussSeidelSweep solveCell cycle k S c = S c := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [iterateGaussSeidelSweep_succ, ih, gaussSeidelSweep_eq_of_notMem solveCell cycle S hc]

/-- Fixed-point preservation across `k` nonlinear Gauss--Seidel iterations on `cycle`. -/
theorem iterateGaussSeidelSweep_eq_self_of_fixed (solveCell : (i : Cell) → (Cell → W) → W)
    (cycle : List Cell) (k : ℕ) (S : Cell → W) (hfix : ∀ i ∈ cycle, solveCell i S = S i) :
    iterateGaussSeidelSweep solveCell cycle k S = S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterateGaussSeidelSweep_succ,
      gaussSeidelSweep_eq_self_of_fixed solveCell cycle S hfix, ih]

end NonlinearGaussSeidel

/-! ### 2. Topologically Ordered Component Sweep & Inactive-Component Skipping -/

section SolutionProcedureAndSkip

variable {Cell W F : Type*}

/-- **Soundness of inactive-component skipping**: if `R` is upstream-local with respect to `D`,
every cell `i ∈ comp` was already converged at the start of the time step (`R S_init i = 0`),
and neither `comp` nor any incoming neighbor `j` with `D.Adj j i` (`i ∈ comp`) was modified
between `S_init` and `S_curr`, then `R S_curr i = 0` for all `i ∈ comp` without invoking the
nonlinear solver on `comp`. -/
theorem inactive_component_skip_sound [Zero F] {D : Digraph Cell} {R : (Cell → W) → (Cell → F)}
    {comp : Set Cell} {S_init S_curr : Cell → W}
    (hlocal : IsUpstreamLocal D R)
    (hconv_init : ∀ i ∈ comp, R S_init i = 0)
    (hself_unchanged : ∀ i ∈ comp, S_curr i = S_init i)
    (hup_unchanged : ∀ i ∈ comp, ∀ j : Cell, D.Adj j i → S_curr j = S_init j) :
    ∀ i ∈ comp, R S_curr i = 0 := by
  intro i hi
  have heq : R S_curr i = R S_init i :=
    isUpstreamLocal_iff.mp hlocal i S_curr S_init (hself_unchanged i hi) (hup_unchanged i hi)
  rw [heq, hconv_init i hi]

/-- Conditional supernode solver step: skips calling `solveComp comp S` when `skipCond comp S`
holds, and otherwise applies `solveComp comp S`. -/
def conditionalComponentStep (skipCond : List Cell → (Cell → W) → Bool)
    (solveComp : List Cell → (Cell → W) → (Cell → W))
    (comp : List Cell) (S : Cell → W) : Cell → W :=
  if skipCond comp S then S else solveComp comp S

theorem conditionalComponentStep_def (skipCond : List Cell → (Cell → W) → Bool)
    (solveComp : List Cell → (Cell → W) → (Cell → W))
    (comp : List Cell) (S : Cell → W) :
    conditionalComponentStep skipCond solveComp comp S =
      if skipCond comp S then S else solveComp comp S := rfl

/-- Sequential component-by-component sweep across a topologically ordered list of condensed
supernodes `components : List (List Cell)`. -/
def componentSweep (skipCond : List Cell → (Cell → W) → Bool)
    (solveComp : List Cell → (Cell → W) → (Cell → W))
    (components : List (List Cell)) (S₀ : Cell → W) : Cell → W :=
  components.foldl (fun acc comp ↦ conditionalComponentStep skipCond solveComp comp acc) S₀

theorem componentSweep_def (skipCond : List Cell → (Cell → W) → Bool)
    (solveComp : List Cell → (Cell → W) → (Cell → W))
    (components : List (List Cell)) (S₀ : Cell → W) :
    componentSweep skipCond solveComp components S₀ =
      components.foldl (fun acc comp ↦ conditionalComponentStep skipCond solveComp comp acc)
        S₀ := rfl

/-- **Global transport exactness of the conditional supernode solution procedure**:
given a topologically ordered sequence of supernode components `components : List (List Cell)`
covering all grid cells (`∀ c, ∃ comp ∈ components, c ∈ comp`) such that:
1. every component solver `solveComp comp S` only modifies cells inside `comp` and drives
   `∀ i ∈ comp, R (solveComp comp S) i = 0`;
2. whenever `skipCond comp S = true`, every cell `i ∈ comp` already satisfies `R S i = 0`; and
3. no directed arc of `D` points from a later component to an earlier component,
a single forward pass `componentSweep skipCond solveComp components S₀` yields a global root
`∀ i : Cell, R _ i = 0`. -/
theorem componentSweep_solves_all [Zero F] {D : Digraph Cell} {R : (Cell → W) → (Cell → F)}
    (skipCond : List Cell → (Cell → W) → Bool)
    (solveComp : List Cell → (Cell → W) → (Cell → W))
    (components : List (List Cell)) (S₀ : Cell → W)
    (hlocal : IsUpstreamLocal D R)
    (hcov : ∀ c : Cell, ∃ comp ∈ components, c ∈ comp)
    (htopo : ∀ (pre mid suf : List (List Cell)) (C₁ C₂ : List Cell),
      components = pre ++ C₁ :: mid ++ C₂ :: suf →
      ∀ u ∈ C₂, ∀ v ∈ C₁, ¬ D.Adj u v)
    (hsupport : ∀ (comp : List Cell) (S : Cell → W) (c : Cell),
      c ∉ comp → solveComp comp S c = S c)
    (hsolve : ∀ (comp : List Cell) (S : Cell → W) (i : Cell),
      i ∈ comp → R (solveComp comp S) i = 0)
    (hskip : ∀ (comp : List Cell) (S : Cell → W),
      skipCond comp S = true → ∀ i ∈ comp, R S i = 0)
    (i : Cell) :
    R (componentSweep skipCond solveComp components S₀) i = 0 := by
  have hstep_support : ∀ (comp : List Cell) (S : Cell → W) (c : Cell),
      c ∉ comp → conditionalComponentStep skipCond solveComp comp S c = S c := by
    intro comp S c hc
    rw [conditionalComponentStep_def]
    split_ifs
    · rfl
    · exact hsupport comp S c hc
  have hstep_solve : ∀ (comp : List Cell) (S : Cell → W) (x : Cell),
      x ∈ comp → R (conditionalComponentStep skipCond solveComp comp S) x = 0 := by
    intro comp S x hx
    rw [conditionalComponentStep_def]
    split_ifs with hsk
    · exact hskip comp S hsk x hx
    · exact hsolve comp S x hx
  have hpref : ∀ (pre suf : List (List Cell)) (S : Cell → W),
      components = pre ++ suf →
      (∀ C ∈ pre, ∀ x ∈ C, R S x = 0) →
      ∀ x : Cell, R (componentSweep skipCond solveComp suf S) x = 0 := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro S hcomp hpre x
      rw [componentSweep_def, List.foldl_nil]
      obtain ⟨C, hC_mem, hxC⟩ := hcov x
      rw [hcomp, List.append_nil] at hC_mem
      exact hpre C hC_mem x hxC
    | cons C rest ih =>
      intro S hcomp hpre x
      rw [componentSweep_def, List.foldl_cons]
      refine ih (pre ++ [C]) (conditionalComponentStep skipCond solveComp C S)
        (by rw [hcomp, List.append_assoc, List.singleton_append]) (fun C' hC' y hy ↦ ?_) x
      rw [List.mem_append, List.mem_singleton] at hC'
      rcases hC' with hC'_pre | rfl
      · by_cases hyC : y ∈ C
        · exact hstep_solve C S y hyC
        · have heq : R (conditionalComponentStep skipCond solveComp C S) y = R S y := by
            refine isUpstreamLocal_iff.mp hlocal y _ _
              (hstep_support C S y hyC) fun u hu ↦ ?_
            have huC : u ∉ C := by
              intro hu_mem
              obtain ⟨p₁, p₂, hp⟩ := List.append_of_mem hC'_pre
              have hdecomp : components = p₁ ++ C' :: p₂ ++ C :: rest := by
                rw [hcomp, hp]
              exact htopo p₁ p₂ rest C' C hdecomp u hu_mem y hy hu
            exact hstep_support C S u huC
          rw [heq, hpre C' hC'_pre y hy]
      · exact hstep_solve C' S y hy
  exact hpref [] components S₀ rfl (fun _ h ↦ by simp at h) i

/-- Concrete four-cell reservoir witness (`Fin 4`) combining:
- cell `0` (inflow cell, initially unconverged, solved in 1 step),
- cells `{1, 2}` (counter-current two-cell cycle resolved by a two-pass nonlinear Gauss--Seidel
  loop `iterateGaussSeidelSweep solveCell [1, 2] 2`), and
- cell `3` (isolated/inactive component already converged at $S_0$ with no modified upstream
  neighbors, skipped via `inactive_component_skip_sound` without invoking the solver). -/
theorem exists_fin_four_supernode_sweep_and_skip_witness :
    ∃ (D : Digraph (Fin 4)) (R : (Fin 4 → ℝ) → (Fin 4 → ℝ))
      (solveCell : Fin 4 → (Fin 4 → ℝ) → ℝ) (S₀ S_final : Fin 4 → ℝ),
      IsUpstreamLocal D R ∧
      D.Adj 1 2 ∧ D.Adj 2 1 ∧
      R S₀ 3 = 0 ∧
      S_final = componentSweep
        (fun comp S ↦ decide (∀ i ∈ comp, R S i = 0))
        (fun comp S ↦ iterateGaussSeidelSweep solveCell comp 2 S)
        [[0], [1, 2], [3]] S₀ ∧
      S_final 3 = S₀ 3 ∧
      ∀ i : Fin 4, R S_final i = 0 := by
  let D : Digraph (Fin 4) :=
    ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)⟩
  let R : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun S i ↦
    match i with
    | 0 => S 0 - 1
    | 1 => S 1 - S 0 - max 0 (S 2 - 1)
    | 2 => S 2 - S 1
    | 3 => S 3
  let solveCell : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i S ↦
    match i with
    | 0 => 1
    | 1 => S 0 + max 0 (S 2 - 1)
    | 2 => S 1
    | 3 => 0
  let S₀ : Fin 4 → ℝ := fun | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
  let components : List (List (Fin 4)) := [[0], [1, 2], [3]]
  let skipCond : List (Fin 4) → (Fin 4 → ℝ) → Bool :=
    fun comp S ↦ decide (∀ i ∈ comp, R S i = 0)
  let solveComp : List (Fin 4) → (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
    fun comp S ↦ iterateGaussSeidelSweep solveCell comp 2 S
  let S_final : Fin 4 → ℝ := componentSweep skipCond solveComp components S₀
  have hlocal : IsUpstreamLocal D R := by
    rw [isUpstreamLocal_iff]
    intro i S₁ S₂ hself hup
    fin_cases i <;> dsimp only [R]
    · exact congrArg (fun x ↦ x - 1) hself
    · have h0 : S₁ 0 = S₂ 0 := hup 0 (Or.inl ⟨rfl, rfl⟩)
      have h2 : S₁ 2 = S₂ 2 := hup 2 (Or.inr (Or.inr ⟨rfl, rfl⟩))
      change S₁ 1 - S₁ 0 - max 0 (S₁ 2 - 1) = S₂ 1 - S₂ 0 - max 0 (S₂ 2 - 1)
      change S₁ 1 = S₂ 1 at hself
      rw [hself, h0, h2]
    · have h1 : S₁ 1 = S₂ 1 := hup 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      change S₁ 2 - S₁ 1 = S₂ 2 - S₂ 1
      change S₁ 2 = S₂ 2 at hself
      rw [hself, h1]
    · exact hself
  have h12 : D.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h21 : D.Adj 2 1 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have hR3_init : R S₀ 3 = 0 := rfl
  have hS_final : ∀ i : Fin 4, S_final i = match i with | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0 := by
    intro i
    dsimp only [S_final, componentSweep, components, List.foldl, conditionalComponentStep,
      skipCond, solveComp]
    fin_cases i <;>
      simp [R, solveCell, S₀]
  have hS3 : S_final 3 = S₀ 3 := by
    rw [hS_final 3]
  have hS_all : ∀ i : Fin 4, R S_final i = 0 := by
    intro i
    fin_cases i <;> dsimp only [R] <;> simp only [hS_final] <;> norm_num
  exact ⟨D, R, solveCell, S₀, S_final, hlocal, h12, h21, hR3_init, rfl, hS3, hS_all⟩

end SolutionProcedureAndSkip

end Papers.arxiv_2001_01630
