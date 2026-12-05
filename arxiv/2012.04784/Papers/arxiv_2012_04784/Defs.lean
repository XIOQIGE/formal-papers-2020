module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salihah Alwadani, Heinz H. Bauschke, Julian
   P. Revalski, Xianfu Wang, "The difference vectors for convex sets and a resolution of the
   geometry conjecture", arXiv:2012.04784, https://arxiv.org/abs/2012.04784. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.FiniteOrderIsometry
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Difference Vectors and Cycles of Convex Sets

Shared definitions, product-space setups, cyclic compositions, shift operators, and basic
projection/normal-cone APIs for the formalization of Alwadani, Bauschke, Revalski, and Wang,
*The difference vectors for convex sets and a resolution of the geometry conjecture*
(`arXiv:2012.04784`).

## Main declarations

Unless prefixed, all declarations live in `namespace Papers.arxiv_2012_04784`:
- `IsConvexSetFamily`: standing assumption that $C_0, \dots, C_{m-1} \subseteq X$ are nonempty,
  closed, and convex (`finalandarxiv.tex:624`).
- `cyclicStep`, `cyclicProj`, `fixedSetF`: cyclic projection compositions and their fixed-point
  sets $F_i = \mathrm{Fix}(P_i \cdots P_{i+1})$.
- `bC`, `bD`, `bR`, `bP_D`, `bQ`, `bT`, `bZ`: product convex set $\mathbf{C}$, diagonal subspace
  $\mathbf{\Delta}$, circular right-shift $\mathbf{R}$, diagonal projector $P_{\mathbf{\Delta}}$,
  weighted shift $\mathbf{Q}$, skew operator $\mathbf{T}$, and cycle set $\mathbf{Z}$.
- Basic projection and normal-cone factorization lemmas `nearestPointProj_bC_apply`,
  `mem_convexNormalCone_bC_iff`, and `mem_bZ_iff`.

## Source correspondence

- `finalandarxiv.tex`: Section 1.1 (, lines
  617–637) and Section 2.1–2.2 (lines 756–908).

## Formalization Notes

None in this module.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace MonotoneOperator

namespace Papers.arxiv_2012_04784

section FamilyAndCycles

variable {m : ℕ} {X : Type*}

/-- Standing assumption that `C : Fin m → Set X` is a family of nonempty, closed, convex subsets
of a real inner product space `X`. -/
def IsConvexSetFamily [NormedAddCommGroup X] [InnerProductSpace ℝ X] (C : Fin m → Set X) : Prop :=
  ∀ i : Fin m, (C i).Nonempty ∧ IsClosed (C i) ∧ Convex ℝ (C i)

/-- Definitional unfolding of `IsConvexSetFamily`. -/
theorem isConvexSetFamily_def [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (C : Fin m → Set X) :
    IsConvexSetFamily C = ∀ i : Fin m, (C i).Nonempty ∧ IsClosed (C i) ∧ Convex ℝ (C i) := by
  rfl

/-- Characterization of `IsConvexSetFamily`. -/
@[simp, grind =]
theorem isConvexSetFamily_iff [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {C : Fin m → Set X} :
    IsConvexSetFamily C ↔ ∀ i : Fin m, (C i).Nonempty ∧ IsClosed (C i) ∧ Convex ℝ (C i) :=
  Iff.rfl

/-- Each set `C i` in a `IsConvexSetFamily` is nonempty. -/
theorem IsConvexSetFamily.nonempty [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C) (i : Fin m) : (C i).Nonempty :=
  (hC i).1

/-- Each set `C i` in a `IsConvexSetFamily` is closed. -/
theorem IsConvexSetFamily.isClosed [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C) (i : Fin m) : IsClosed (C i) :=
  (hC i).2.1

/-- Each set `C i` in a `IsConvexSetFamily` is convex. -/
theorem IsConvexSetFamily.convex [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {C : Fin m → Set X} (hC : IsConvexSetFamily C) (i : Fin m) : Convex ℝ (C i) :=
  (hC i).2.2

/-- Recursive `k`-step cyclic nearest-point projection starting at `C start` and advancing
around `Fin m`. -/
noncomputable def cyclicStep [NeZero m] [SeminormedAddCommGroup X]
    (C : Fin m → Set X) (start : Fin m) : ℕ → X → X
  | 0, x => x
  | k + 1, x => Metric.nearestPointProj (C (start + Fin.ofNat m k)) (cyclicStep C start k x)

/-- Definitional base equation for `cyclicStep`. -/
@[simp, grind =]
theorem cyclicStep_zero [NeZero m] [SeminormedAddCommGroup X]
    (C : Fin m → Set X) (start : Fin m) (x : X) :
    cyclicStep C start 0 x = x := by rfl

/-- Definitional successor equation for `cyclicStep`. -/
@[simp, grind =]
theorem cyclicStep_succ [NeZero m] [SeminormedAddCommGroup X]
    (C : Fin m → Set X) (start : Fin m) (k : ℕ) (x : X) :
    cyclicStep C start (k + 1) x =
      Metric.nearestPointProj (C (start + Fin.ofNat m k)) (cyclicStep C start k x) := by rfl

/-- The full `m`-fold cyclic composition `P_i ∘ ⋯ ∘ P_{i+1}` ending at index `i`. -/
noncomputable def cyclicProj [NeZero m] [SeminormedAddCommGroup X]
    (C : Fin m → Set X) (i : Fin m) (x : X) : X :=
  cyclicStep C (i + 1) m x

/-- Definitional unfolding of `cyclicProj`. -/
theorem cyclicProj_def [NeZero m] [SeminormedAddCommGroup X]
    (C : Fin m → Set X) (i : Fin m) :
    cyclicProj C i = fun x ↦ cyclicStep C (i + 1) m x := by rfl

/-- Evaluation of `cyclicProj`. -/
@[simp, grind =]
theorem cyclicProj_apply [NeZero m] [SeminormedAddCommGroup X]
    (C : Fin m → Set X) (i : Fin m) (x : X) :
    cyclicProj C i x = cyclicStep C (i + 1) m x := by rfl

/-- The fixed-point set `F_i = Fix(P_i ∘ ⋯ ∘ P_{i+1})` of the cyclic projection composition
ending at `i : Fin m`. -/
noncomputable def fixedSetF [NeZero m] [SeminormedAddCommGroup X]
    (C : Fin m → Set X) (i : Fin m) : Set X :=
  Function.fixedPoints (cyclicProj C i)

/-- Definitional unfolding of `fixedSetF`. -/
theorem fixedSetF_def [NeZero m] [SeminormedAddCommGroup X]
    (C : Fin m → Set X) (i : Fin m) :
    fixedSetF C i = Function.fixedPoints (cyclicProj C i) := by rfl

/-- Membership characterization for `fixedSetF`. -/
@[simp, grind =]
theorem mem_fixedSetF_iff [NeZero m] [SeminormedAddCommGroup X]
    {C : Fin m → Set X} {i : Fin m} {x : X} :
    x ∈ fixedSetF C i ↔ cyclicProj C i x = x := Iff.rfl

end FamilyAndCycles

section ProductSpaceOperators

variable (m : ℕ) (X : Type*)

/-- Product set `bC = C_0 × ⋯ × C_{m-1}` in `PiLp 2 (fun _ : Fin m ↦ X)`. -/
def bC {m : ℕ} {X : Type*} (C : Fin m → Set X) : Set (PiLp 2 (fun _ : Fin m ↦ X)) :=
  {x | ∀ i : Fin m, x i ∈ C i}

/-- Definitional unfolding of `bC`. -/
theorem bC_def {m : ℕ} {X : Type*} (C : Fin m → Set X) :
    bC C = {x : PiLp 2 (fun _ : Fin m ↦ X) | ∀ i : Fin m, x i ∈ C i} := by rfl

/-- Membership characterization for `bC`. -/
@[simp, grind =]
theorem mem_bC_iff {m : ℕ} {X : Type*} {C : Fin m → Set X}
    {x : PiLp 2 (fun _ : Fin m ↦ X)} :
    x ∈ bC C ↔ ∀ i : Fin m, x i ∈ C i := Iff.rfl

/-- Diagonal subspace `bD = {(x, ..., x) | x ∈ X}` in `PiLp 2 (fun _ : Fin m ↦ X)`. -/
def bD [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    Submodule ℝ (PiLp 2 (fun _ : Fin m ↦ X)) :=
  MonotoneOperator.diagonalSubmodule m X

/-- Definitional unfolding of `bD`. -/
theorem bD_def [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    bD m X = MonotoneOperator.diagonalSubmodule m X := by rfl

/-- Membership characterization for `bD`. -/
@[simp, grind =]
theorem mem_bD_iff [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {x : PiLp 2 (fun _ : Fin m ↦ X)} :
    x ∈ bD m X ↔ ∀ i j : Fin m, x i = x j := by
  rw [bD_def, MonotoneOperator.mem_diagonalSubmodule_iff]

/-- Orthogonal complement characterization for `bD`. -/
theorem mem_bD_orthogonal_iff [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {y : PiLp 2 (fun _ : Fin m ↦ X)} :
    y ∈ (bD m X)ᗮ ↔ ∑ i : Fin m, y i = 0 := by
  rw [bD_def, MonotoneOperator.mem_orthogonal_diagonalSubmodule_iff]

/-- Circular right-shift operator `bR : (x_0, ..., x_{m-1}) ↦ (x_{m-1}, x_0, ..., x_{m-2})`. -/
noncomputable def bR [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X) :=
  MonotoneOperator.circularShiftCLM m X

/-- Definitional unfolding of `bR`. -/
theorem bR_def [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    bR m X = MonotoneOperator.circularShiftCLM m X := by rfl

/-- Coordinatewise evaluation of `bR`. -/
@[simp, grind =]
theorem bR_apply [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin m) :
    bR m X x i = x (i - 1) := by
  rw [bR_def, MonotoneOperator.circularShiftCLM_apply]

/-- Averaging projector `bP_D = (1/m) ∑_{k=0}^{m-1} bR^k` onto `bD`. -/
noncomputable def bP_D [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X) :=
  MonotoneOperator.avgProj (bR m X) m

/-- Definitional unfolding of `bP_D`. -/
theorem bP_D_def [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    bP_D m X = MonotoneOperator.avgProj (bR m X) m := by rfl

/-- Coordinatewise evaluation of `bP_D`. -/
@[simp, grind =]
theorem bP_D_apply [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (x : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin m) :
    bP_D m X x i = (m : ℝ)⁻¹ • ∑ j : Fin m, x j := by
  rw [bP_D_def, bR_def, MonotoneOperator.avgProj_circularShiftCLM_apply]

/-- Weighted shift operator `bQ = (1/m) ∑_{k=1}^{m-1} k bR^k`. -/
noncomputable def bQ [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X) :=
  MonotoneOperator.weightShiftOp (bR m X) m

/-- Definitional unfolding of `bQ`. -/
theorem bQ_def [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    bQ m X = MonotoneOperator.weightShiftOp (bR m X) m := by rfl

/-- Skew-symmetric displacement operator `bT = (1/(2m)) ∑_{k=1}^{m-1} (m - 2k) bR^k`. -/
noncomputable def bT [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    PiLp 2 (fun _ : Fin m ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ X) :=
  MonotoneOperator.skewDispOp (bR m X) m

/-- Definitional unfolding of `bT`. -/
theorem bT_def [NeZero m] [NormedAddCommGroup X] [InnerProductSpace ℝ X] :
    bT m X = MonotoneOperator.skewDispOp (bR m X) m := by rfl

/-- The set of all cycles `bZ = Fix(P_{bC} ∘ bR)`. -/
noncomputable def bZ {m : ℕ} [NeZero m] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (C : Fin m → Set X) :
    Set (PiLp 2 (fun _ : Fin m ↦ X)) :=
  Function.fixedPoints (fun x ↦ Metric.nearestPointProj (bC C) (bR m X x))

/-- Definitional unfolding of `bZ`. -/
theorem bZ_def {m : ℕ} [NeZero m] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (C : Fin m → Set X) :
    bZ C = Function.fixedPoints (fun x ↦ Metric.nearestPointProj (bC C) (bR m X x)) := by rfl

/-- Membership characterization for `bZ`. -/
@[simp, grind =]
theorem mem_bZ_iff {m : ℕ} [NeZero m] {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {C : Fin m → Set X}
    {z : PiLp 2 (fun _ : Fin m ↦ X)} :
    z ∈ bZ C ↔ Metric.nearestPointProj (bC C) (bR m X z) = z := Iff.rfl

end ProductSpaceOperators

section ProductSpaceAPI

/-- Nonemptiness of `bC C` when each `C i` is nonempty. -/
theorem nonempty_bC {m : ℕ} {X : Type*} {C : Fin m → Set X}
    (hC : ∀ i, (C i).Nonempty) : (bC C).Nonempty := by
  classical
  exact ⟨WithLp.toLp 2 (fun i ↦ (hC i).some), fun i ↦ (hC i).some_mem⟩

/-- Closedness of `bC C` when each `C i` is closed. -/
theorem isClosed_bC {m : ℕ} {X : Type*} [SeminormedAddCommGroup X]
    {C : Fin m → Set X} (hC : ∀ i, IsClosed (C i)) : IsClosed (bC C) := by
  have hset : bC C = ⋂ i : Fin m, {x : PiLp 2 (fun _ : Fin m ↦ X) | x i ∈ C i} := by
    ext x
    simp
  rw [hset]
  exact isClosed_iInter fun i ↦ (hC i).preimage (PiLp.continuous_apply 2 (fun _ : Fin m ↦ X) i)

section InnerProductAPI

variable {m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Convexity of `bC C` when each `C i` is convex. -/
theorem convex_bC {C : Fin m → Set X} (hC : ∀ i, Convex ℝ (C i)) : Convex ℝ (bC C) := by
  intro x hx y hy a b ha hb hab i
  simpa using hC i (hx i) (hy i) ha hb hab

/-- `bC C` is nonempty, closed, and convex whenever `IsConvexSetFamily C`. -/
theorem IsConvexSetFamily.bC_props {C : Fin m → Set X} (hC : IsConvexSetFamily C) :
    (bC C).Nonempty ∧ IsClosed (bC C) ∧ Convex ℝ (bC C) :=
  ⟨nonempty_bC fun i ↦ hC.nonempty i,
    isClosed_bC fun i ↦ hC.isClosed i,
    convex_bC fun i ↦ hC.convex i⟩

/-- Coordinatewise characterization of the convex normal cone to `bC C`. -/
theorem mem_convexNormalCone_bC_iff {C : Fin m → Set X}
    {z v : PiLp 2 (fun _ : Fin m ↦ X)} :
    v ∈ VariationalAnalysis.convexNormalCone (bC C) z ↔
      ∀ i : Fin m, v i ∈ VariationalAnalysis.convexNormalCone (C i) (z i) := by
  classical
  simp only [VariationalAnalysis.mem_convexNormalCone_iff, mem_bC_iff]
  constructor
  · intro ⟨hz, hle⟩ i
    refine ⟨hz i, fun y hy ↦ ?_⟩
    let w : PiLp 2 (fun _ : Fin m ↦ X) := WithLp.toLp 2 (fun j ↦ if j = i then y else z j)
    have hw : ∀ j, w j ∈ C j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [w] using hy
      · simp [w, hji, hz j]
    have hineq := hle w hw
    rw [PiLp.inner_apply] at hineq
    simp only [PiLp.sub_apply] at hineq
    have hsum : (∑ j : Fin m, ⟪v j, w j - z j⟫_ℝ) = ⟪v i, y - z i⟫_ℝ := by
      refine (Finset.sum_eq_single i ?_ ?_).trans (by simp [w])
      · intro j _ hji
        simp [w, hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rwa [hsum] at hineq
  · intro hv
    refine ⟨fun i ↦ (hv i).1, fun w hw ↦ ?_⟩
    rw [PiLp.inner_apply]
    exact Finset.sum_nonpos fun i _ ↦ (hv i).2 (w i) (hw i)

/-- Coordinatewise characterization of the convex normal cone to `bD m X`. -/
theorem mem_convexNormalCone_bD_iff {z v : PiLp 2 (fun _ : Fin m ↦ X)} :
    v ∈ VariationalAnalysis.convexNormalCone (bD m X : Set _) z ↔
      z ∈ bD m X ∧ v ∈ (bD m X)ᗮ := by
  simp only [VariationalAnalysis.mem_convexNormalCone_iff, SetLike.mem_coe,
    Submodule.mem_orthogonal]
  refine ⟨fun ⟨hz, hle⟩ ↦ ⟨hz, fun w hw ↦ ?_⟩,
    fun ⟨hz, hv⟩ ↦ ⟨hz, fun y hy ↦ by
      have hsub : y - z ∈ bD m X := (bD m X).sub_mem hy hz
      rw [real_inner_comm, hv (y - z) hsub]⟩⟩
  have h1 := hle (z + w) ((bD m X).add_mem hz hw)
  have h2 := hle (z - w) ((bD m X).sub_mem hz hw)
  rw [add_sub_cancel_left] at h1
  rw [sub_sub_cancel_left, inner_neg_right] at h2
  rw [real_inner_comm]
  linarith

/-- On a complete Hilbert space `X`, `Metric.nearestPointProj (bC C)` acts coordinatewise. -/
@[simp]
theorem nearestPointProj_bC_apply [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) (x : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin m) :
    Metric.nearestPointProj (bC C) x i = Metric.nearestPointProj (C i) (x i) := by
  obtain ⟨hCb_ne, hCb_cl, hCb_cv⟩ := hC.bC_props
  let p : PiLp 2 (fun _ : Fin m ↦ X) :=
    WithLp.toLp 2 (fun j ↦ Metric.nearestPointProj (C j) (x j))
  have hunp : x ∈ Metric.unpSet (bC C) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hCb_ne hCb_cl hCb_cv]
    trivial
  have hp_mem : p ∈ Metric.metricProjSet (bC C) x := by
    rw [Metric.mem_metricProjSet_iff_inner_le_zero hCb_cv]
    refine ⟨fun j ↦ ?_, fun q hq ↦ ?_⟩
    · have hunpj : x j ∈ Metric.unpSet (C j) := by
        rw [Metric.unpSet_eq_univ_of_isClosed_convex
          (hC.nonempty j) (hC.isClosed j) (hC.convex j)]
        trivial
      exact Metric.nearestPointProj_mem_of_mem_unpSet hunpj
    · rw [PiLp.inner_apply]
      refine Finset.sum_nonpos fun j _ ↦ ?_
      have hnormj := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
        (hC.nonempty j) (hC.isClosed j) (hC.convex j) (x j)
      simpa [p] using hnormj.2 (q j) (hq j)
  have heq : p = Metric.nearestPointProj (bC C) x :=
    Metric.eq_nearestPointProj_of_mem_unpSet hunp hp_mem
  simpa [p] using congrArg (fun v : PiLp 2 (fun _ : Fin m ↦ X) ↦ v i) heq.symm

/-- On a complete Hilbert space `X`, `Metric.nearestPointProj (bD m X : Set _)` equals
`bP_D m X`. -/
@[simp]
theorem nearestPointProj_bD_eq_bP_D [NeZero m] [CompleteSpace X]
    (x : PiLp 2 (fun _ : Fin m ↦ X)) :
    Metric.nearestPointProj (bD m X : Set _) x = bP_D m X x := by
  rw [bP_D_def, bR_def, MonotoneOperator.avgProj_eq_nearestPointProj
    (MonotoneOperator.isometry_circularShiftCLM m X)
    (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne m)))
    (MonotoneOperator.pow_circularShiftCLM_eq_one m X),
    bD_def, ← MonotoneOperator.fixSubmodule_circularShiftCLM_eq_diagonalSubmodule m X]

/-- Coordinatewise characterization of `Metric.nearestPointProj (bD m X : Set _)`. -/
theorem nearestPointProj_bD_apply [NeZero m] [CompleteSpace X]
    (x : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin m) :
    Metric.nearestPointProj (bD m X : Set _) x i = (m : ℝ)⁻¹ • ∑ j : Fin m, x j := by
  rw [nearestPointProj_bD_eq_bP_D, bP_D_apply]

/-- Cycle membership written coordinatewise: `z ∈ bZ C ↔ ∀ i, z i = P_{C_i}(z (i - 1))`. -/
theorem mem_bZ_iff_coord [NeZero m] [CompleteSpace X] {C : Fin m → Set X}
    (hC : IsConvexSetFamily C) {z : PiLp 2 (fun _ : Fin m ↦ X)} :
    z ∈ bZ C ↔ ∀ i : Fin m, z i = Metric.nearestPointProj (C i) (z (i - 1)) := by
  rw [mem_bZ_iff, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [nearestPointProj_bC_apply hC, bR_apply, eq_comm]

end InnerProductAPI

end ProductSpaceAPI

end Papers.arxiv_2012_04784
