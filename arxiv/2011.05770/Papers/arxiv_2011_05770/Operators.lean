module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Avni, Jonathan Breuer, Gil Kalai, Barry
   Simon, "Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees",
   arXiv:2011.05770v1, https://arxiv.org/abs/2011.05770. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2011_05770.Basic
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.DiagonalMeasure
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.Probability.Moments.WeakConvergence

/-!
# Periodic and Cover Jacobi Operators and Density of States

Constructs bounded self-adjoint scalar and matrix-valued Jacobi operators on `ℓ²` over covers of
the `ℓ`-petal rose (`coverOfPerm ℓ σ`), finite-cover Hermitian matrices, spectral measures, and the
tree density of states in `arXiv:2011.05770v1`:

* `BlockJacobiParams`, `blockJacobiOp`, `blockJacobiOp_isSelfAdjoint`, `norm_blockJacobiOp_le`:
  matrix-valued (and scalar `p = 1`) Jacobi operators on `ℓ²(V, EuclideanSpace ℂ (Fin p))`, with
  norm bound `‖b‖ + 2 ∑ j, ‖a j‖`.
* `walkWeight`, `inner_blockJacobiOp_pow_single_eq`, `sum_inner_blockJacobiOp_pow_single_eq`:
  graphical walk-moment expansions `(1.2)`–`(1.5)`.
* `spectralMeasureAt`, `dosMeasure`, `dosMeasure_eq_average_spectralMeasureAt`: spectral measures
  at vertices, the tree density of states `(1.1)`, and compact spectral support in `[-Γ, Γ]`.
* `blockJacobiMatrix`, `eigenvalueCountingMeasure`, `integral_pow_eigenvalueCountingMeasure`,
  `tendsto_of_tendsto_moments`: finite-cover Hermitian matrices, normalized eigenvalue counting
  measures `(1.6)`, and weak convergence via the method of moments.

## Source correspondence

* Section 1: `(1.1)` (`dosMeasure`), `(1.2)`–`(1.5)`
  (`inner_blockJacobiOp_pow_single_eq`, `integral_pow_spectralMeasureAt`), `(1.6)`
  (`integral_pow_eigenvalueCountingMeasure`).
* Section 2: `norm_blockJacobiOp_le`, `tendsto_of_tendsto_moments`.

## Formalization notes

None in the definitions and results below.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace lp Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2011_05770

section BlockJacobiOperators

/-- Matrix-valued period-1 Jacobi parameters (`p × p` Hermitian diagonal `b` and edge matrices
`a j`, reducing to scalar Jacobi parameters `(b, a_1, ..., a_ℓ)` when `p = 1`). -/
@[ext] structure BlockJacobiParams (ℓ p : ℕ) where
  /-- On-site `p × p` matrix potential `b`. -/
  b : Matrix (Fin p) (Fin p) ℂ
  /-- `b` is Hermitian. -/
  hb : b.IsHermitian
  /-- Hopping `p × p` matrices `a₁, ..., a_ℓ` across positive edges `e_1^+, ..., e_ℓ^+`. -/
  a : Fin ℓ → Matrix (Fin p) (Fin p) ℂ

/-- Construct `BlockJacobiParams ℓ 1` from a real diagonal `b` and hopping weights `a`. -/
def scalarJacobiParams {ℓ : ℕ} (b : ℝ) (a : Fin ℓ → ℝ) : BlockJacobiParams ℓ 1 where
  b := Matrix.of fun _ _ ↦ (b : ℂ)
  hb := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  a := fun j ↦ Matrix.of fun _ _ ↦ (a j : ℂ)

@[simp] theorem scalarJacobiParams_b {ℓ : ℕ} (b : ℝ) (a : Fin ℓ → ℝ) (i j : Fin 1) :
    (scalarJacobiParams b a).b i j = (b : ℂ) := rfl

@[simp] theorem scalarJacobiParams_a {ℓ : ℕ} (b : ℝ) (a : Fin ℓ → ℝ) (k : Fin ℓ) (i j : Fin 1) :
    (scalarJacobiParams b a).a k i j = (a k : ℂ) := rfl

/-- The Hilbert space `ℓ²(V, ℂ^p)` carrying vector-valued square-summable functions on `V`. -/
abbrev VecL2 (V : Type*) (p : ℕ) : Type _ :=
  ℓ²(V, EuclideanSpace ℂ (Fin p))

/-- Norm bound `Γ = ‖b‖ + 2 ∑ j, ‖a j‖` for a block Jacobi operator (using the Euclidean matrix
operator norm). -/
noncomputable def blockJacobiNormBound {ℓ p : ℕ} (P : BlockJacobiParams ℓ p) : ℝ :=
  ‖P.b‖ + 2 * ∑ j : Fin ℓ, ‖P.a j‖

theorem blockJacobiNormBound_def {ℓ p : ℕ} (P : BlockJacobiParams ℓ p) :
    blockJacobiNormBound P = ‖P.b‖ + 2 * ∑ j : Fin ℓ, ‖P.a j‖ := rfl

theorem blockJacobiNormBound_nonneg {ℓ p : ℕ} (P : BlockJacobiParams ℓ p) :
    0 ≤ blockJacobiNormBound P :=
  add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

/-- Step matrix weight associated to a single walk step `s : Option (Fin ℓ × Bool)`:
`none` contributes `b`, `some (j, true)` contributes `a j`, and `some (j, false)` contributes
`(a j)ᴴ`. -/
def stepMatrix {ℓ p : ℕ} (P : BlockJacobiParams ℓ p) :
    Option (Fin ℓ × Bool) → Matrix (Fin p) (Fin p) ℂ
  | none => P.b
  | some (j, true) => P.a j
  | some (j, false) => (P.a j)ᴴ

@[simp] theorem stepMatrix_none {ℓ p : ℕ} (P : BlockJacobiParams ℓ p) :
    stepMatrix P none = P.b := rfl

@[simp] theorem stepMatrix_some_true {ℓ p : ℕ} (P : BlockJacobiParams ℓ p) (j : Fin ℓ) :
    stepMatrix P (some (j, true)) = P.a j := rfl

@[simp] theorem stepMatrix_some_false {ℓ p : ℕ} (P : BlockJacobiParams ℓ p) (j : Fin ℓ) :
    stepMatrix P (some (j, false)) = (P.a j)ᴴ := rfl

@[simp] theorem stepMatrix_conjTranspose {ℓ p : ℕ} (P : BlockJacobiParams ℓ p)
    (s : Option (Fin ℓ × Bool)) :
    (stepMatrix P s)ᴴ =
      match s with
      | none => P.b
      | some (j, b) => stepMatrix P (some (j, !b)) := by
  cases s with
  | none => exact P.hb.eq
  | some jb =>
    rcases jb with ⟨j, b⟩
    cases b <;> simp

/-- Walk product weight `ρ(ω) = ρ_1(ω) ⋯ ρ_k(ω)` as a `p × p` matrix along a walk step sequence.
-/
def walkMatrixWeight {ℓ p : ℕ} (P : BlockJacobiParams ℓ p) :
    List (Option (Fin ℓ × Bool)) → Matrix (Fin p) (Fin p) ℂ
  | [] => 1
  | s :: steps => stepMatrix P s * walkMatrixWeight P steps

@[simp] theorem walkMatrixWeight_nil {ℓ p : ℕ} (P : BlockJacobiParams ℓ p) :
    walkMatrixWeight P [] = 1 := rfl

@[simp] theorem walkMatrixWeight_cons {ℓ p : ℕ} (P : BlockJacobiParams ℓ p)
    (s : Option (Fin ℓ × Bool)) (steps : List (Option (Fin ℓ × Bool))) :
    walkMatrixWeight P (s :: steps) = stepMatrix P s * walkMatrixWeight P steps := rfl

@[simp] theorem walkMatrixWeight_append {ℓ p : ℕ} (P : BlockJacobiParams ℓ p)
    (s₁ s₂ : List (Option (Fin ℓ × Bool))) :
    walkMatrixWeight P (s₁ ++ s₂) = walkMatrixWeight P s₁ * walkMatrixWeight P s₂ := by
  induction s₁ with
  | nil => simp
  | cons s s₁ ih => simp [ih, mul_assoc]

/-- Opposite step in a walk: `none` stays at the vertex, `some (j, b)` reverses orientation
`some (j, !b)`. -/
def revStep {ℓ : ℕ} : Option (Fin ℓ × Bool) → Option (Fin ℓ × Bool)
  | none => none
  | some (j, b) => some (j, !b)

@[simp] theorem revStep_none {ℓ : ℕ} : revStep (ℓ := ℓ) none = none := rfl

@[simp] theorem revStep_some {ℓ : ℕ} (j : Fin ℓ) (b : Bool) :
    revStep (some (j, b)) = some (j, !b) := rfl

@[simp] theorem revStep_revStep {ℓ : ℕ} (s : Option (Fin ℓ × Bool)) :
    revStep (revStep s) = s := by
  cases s <;> simp [revStep]

theorem stepMatrix_revStep {ℓ p : ℕ} (P : BlockJacobiParams ℓ p) (s : Option (Fin ℓ × Bool)) :
    stepMatrix P (revStep s) = (stepMatrix P s)ᴴ := by
  cases s with
  | none => exact P.hb.eq.symm
  | some jb =>
    rcases jb with ⟨j, b⟩
    cases b <;> simp

/-- Equiv inverting a step sequence via `revStep`. -/
def revStepsEquiv (ℓ k : ℕ) :
    (Fin k → Option (Fin ℓ × Bool)) ≃ (Fin k → Option (Fin ℓ × Bool)) where
  toFun steps i := revStep (steps (Fin.rev i))
  invFun steps i := revStep (steps (Fin.rev i))
  left_inv steps := by ext i; simp
  right_inv steps := by ext i; simp

private lemma list_ofFn_rev {α : Type*} {k : ℕ} (f : Fin k → α) :
    List.ofFn (fun i : Fin k ↦ f (Fin.rev i)) = (List.ofFn f).reverse := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i hi1 hi2
    have hik : i < k := by simpa using hi1
    simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega

theorem walkWord_ofFn_revStepsEquiv {ℓ k : ℕ} (steps : Fin k → Option (Fin ℓ × Bool)) :
    walkWord (List.ofFn (revStepsEquiv ℓ k steps)) =
      (walkWord (List.ofFn steps))⁻¹ := by
  have hrev_map : List.ofFn (fun i : Fin k ↦ revStep (steps (Fin.rev i))) =
      ((List.ofFn steps).map revStep).reverse := by
    rw [List.map_ofFn, ← list_ofFn_rev]
    rfl
  change walkWord (List.ofFn fun i ↦ revStep (steps (Fin.rev i))) = _
  rw [hrev_map]
  induction (List.ofFn steps) with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons, List.reverse_cons, walkWord_append, ih]
    cases s with
    | none => simp
    | some p =>
      rcases p with ⟨j, b⟩
      rw [revStep_some, walkWord_cons_some, walkWord_cons_some, walkWord_nil, mul_one,
        mul_inv_rev]
      congr 1

theorem walkMatrixWeight_ofFn_revStepsEquiv {ℓ p k : ℕ} (P : BlockJacobiParams ℓ p)
    (steps : Fin k → Option (Fin ℓ × Bool)) :
    walkMatrixWeight P (List.ofFn (revStepsEquiv ℓ k steps)) =
      (walkMatrixWeight P (List.ofFn steps))ᴴ := by
  have hrev_map : List.ofFn (fun i : Fin k ↦ revStep (steps (Fin.rev i))) =
      ((List.ofFn steps).map revStep).reverse := by
    rw [List.map_ofFn, ← list_ofFn_rev]
    rfl
  change walkMatrixWeight P (List.ofFn fun i ↦ revStep (steps (Fin.rev i))) = _
  rw [hrev_map]
  induction (List.ofFn steps) with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons, List.reverse_cons, walkMatrixWeight_append, ih, walkMatrixWeight_cons,
      walkMatrixWeight_cons, walkMatrixWeight_nil, mul_one, Matrix.conjTranspose_mul,
      stepMatrix_revStep]

private lemma lp_norm_rpow_eq_tsum {V E : Type*} [NormedAddCommGroup E] (f : ℓ²(V, E)) :
    ‖f‖ ^ (2 : ℝ≥0∞).toReal = ∑' v, ‖f v‖ ^ (2 : ℝ≥0∞).toReal :=
  lp.norm_rpow_eq_tsum (by norm_num) f

private lemma lp_norm_map_eq {V E : Type*} [NormedAddCommGroup E] (f g : ℓ²(V, E))
    (h : ‖f‖ ^ (2 : ℝ≥0∞).toReal = ‖g‖ ^ (2 : ℝ≥0∞).toReal) : ‖f‖ = ‖g‖ :=
  Real.rpow_left_injOn (by norm_num) (norm_nonneg _) (norm_nonneg _) h

/-- Reindexing unitary shift `S_π : ℓ²(V, E) →L[ℂ] ℓ²(V, E)` sending `f ↦ (v ↦ f (π v))`. -/
noncomputable def permShiftCLM {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : Equiv.Perm V) : ℓ²(V, E) →L[ℂ] ℓ²(V, E) :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun f ↦ ⟨(fun v ↦ f (π v) : PreLp (fun _ : V ↦ E)),
        memℓp_gen (by
          have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
          exact π.summable_iff.mpr ((lp.memℓp f).summable hpos))⟩
      map_add' := fun f g ↦ lp.ext rfl
      map_smul' := fun c f ↦ lp.ext rfl
      norm_map' := fun f ↦ by
        refine lp_norm_map_eq _ f ?_
        rw [lp_norm_rpow_eq_tsum, lp_norm_rpow_eq_tsum]
        exact π.tsum_eq fun v ↦ ‖f v‖ ^ (2 : ℝ≥0∞).toReal }

@[simp] theorem permShiftCLM_apply {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : Equiv.Perm V) (f : ℓ²(V, E)) (v : V) :
    permShiftCLM π f v = f (π v) := rfl

theorem norm_permShiftCLM_le {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : Equiv.Perm V) :
    ‖(permShiftCLM π : ℓ²(V, E) →L[ℂ] ℓ²(V, E))‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

@[simp] theorem permShiftCLM_single {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq V] (π : Equiv.Perm V) (v : V) (x : E) :
    permShiftCLM π (lp.single 2 v x) = lp.single 2 (π⁻¹ v) x := by
  ext w
  rw [permShiftCLM_apply, lp.single_apply, lp.single_apply]
  by_cases hw : π⁻¹ v = w
  · have hw' : π w = v := (Equiv.Perm.inv_eq_iff_eq.mp hw).symm
    simp [hw', hw]
  · have hw' : π w ≠ v := fun h ↦ hw (Equiv.Perm.inv_eq_iff_eq.mpr h.symm)
    have hw'' : π.symm v ≠ w := hw
    simp [hw', hw'']

@[simp] theorem permShiftCLM_adjoint {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (π : Equiv.Perm V) :
    (permShiftCLM (E := E) π)† = permShiftCLM π⁻¹ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [permShiftCLM_apply]
  refine (Equiv.tsum_eq π fun v ↦ ⟪f (π⁻¹ v), g v⟫_ℂ).symm.trans ?_
  refine tsum_congr fun v ↦ ?_
  simp

/-- Matrix multiplication applied fiberwise at every vertex of `VecL2 V p`. -/
noncomputable def blockDiagCLM {V : Type*} {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    VecL2 V p →L[ℂ] VecL2 V p :=
  let T : EuclideanSpace ℂ (Fin p) →L[ℂ] EuclideanSpace ℂ (Fin p) :=
    Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) M
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨(fun v ↦ T (f v) : PreLp (fun _ : V ↦ EuclideanSpace ℂ (Fin p))),
        memℓp_gen (by
          have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
          have hmem := (lp.memℓp f).summable hpos
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun v ↦ ?_)
            (hmem.mul_left (‖T‖ ^ (2 : ℝ≥0∞).toReal))
          have hle : ‖T (f v)‖ ≤ ‖T‖ * ‖f v‖ := T.le_opNorm _
          simpa [ENNReal.toReal_ofNat, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2)⟩
      map_add' := fun f g ↦ lp.ext (funext fun v ↦ T.map_add (f v) (g v))
      map_smul' := fun c f ↦ lp.ext (funext fun v ↦ T.map_smul c (f v)) }
    ‖M‖
    fun f ↦ by
      have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hT : ‖T‖ = ‖M‖ := Matrix.l2_opNorm_toEuclideanCLM M
      rw [← hT]
      refine (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        hpos).1 ?_
      rw [lp_norm_rpow_eq_tsum, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
        lp_norm_rpow_eq_tsum, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun v ↦ ?_) ?_ ?_
      · have hle : ‖T (f v)‖ ≤ ‖T‖ * ‖f v‖ := T.le_opNorm _
        simpa [ENNReal.toReal_ofNat, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
      · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun v ↦ ?_)
          (((lp.memℓp f).summable hpos).mul_left (‖T‖ ^ (2 : ℝ≥0∞).toReal))
        have hle : ‖T (f v)‖ ≤ ‖T‖ * ‖f v‖ := T.le_opNorm _
        simpa [ENNReal.toReal_ofNat, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
      · exact ((lp.memℓp f).summable hpos).mul_left _

@[simp] theorem blockDiagCLM_apply {V : Type*} {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ)
    (f : VecL2 V p) (v : V) :
    blockDiagCLM M f v = Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) M (f v) := rfl

theorem norm_blockDiagCLM_le {V : Type*} {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    ‖(blockDiagCLM (V := V) M : VecL2 V p →L[ℂ] VecL2 V p)‖ ≤ ‖M‖ := by
  dsimp only [blockDiagCLM]
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

@[simp] theorem blockDiagCLM_single {V : Type*} {p : ℕ} [DecidableEq V]
    (M : Matrix (Fin p) (Fin p) ℂ) (v : V) (x : EuclideanSpace ℂ (Fin p)) :
    blockDiagCLM M (lp.single 2 v x) =
      lp.single 2 v (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) M x) := by
  ext w
  rw [blockDiagCLM_apply, lp.single_apply, lp.single_apply]
  by_cases hw : v = w
  · simp [hw]
  · simp [hw]

@[simp] theorem blockDiagCLM_adjoint {V : Type*} {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ) :
    (blockDiagCLM (V := V) M)† = blockDiagCLM Mᴴ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  simp only [lp.inner_eq_tsum, blockDiagCLM_apply]
  refine tsum_congr fun v ↦ ?_
  have hadj : (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) M)† =
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) Mᴴ :=
    (map_star (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) M).symm
  change ⟪Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) Mᴴ (f v), g v⟫_ℂ =
    ⟪f v, Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) M (g v)⟫_ℂ
  rw [← hadj, ContinuousLinearMap.adjoint_inner_left]

/-- Matrix-valued period-1 Jacobi operator on `coverOfPerm ℓ σ`:
`(H f)(v) = b * (f v) + ∑ j, (a_j * f(σ_j v) + a_jᴴ * f(σ_j⁻¹ v))`. -/
noncomputable def blockJacobiOp {V : Type*} {ℓ p : ℕ} (σ : Fin ℓ → Equiv.Perm V)
    (P : BlockJacobiParams ℓ p) : VecL2 V p →L[ℂ] VecL2 V p :=
  blockDiagCLM P.b + ∑ j : Fin ℓ,
    (blockDiagCLM (P.a j) ∘L permShiftCLM (σ j) +
      blockDiagCLM (P.a j)ᴴ ∘L permShiftCLM (σ j)⁻¹)

theorem blockJacobiOp_apply {V : Type*} {ℓ p : ℕ} (σ : Fin ℓ → Equiv.Perm V)
    (P : BlockJacobiParams ℓ p) (f : VecL2 V p) (v : V) :
    blockJacobiOp σ P f v = Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) P.b (f v) + ∑ j : Fin ℓ,
      (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) (P.a j) (f (σ j v)) +
        Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) (P.a j)ᴴ (f ((σ j)⁻¹ v))) := by
  have h1 : blockJacobiOp σ P f v = blockDiagCLM (V := V) P.b f v +
      (∑ j : Fin ℓ, (blockDiagCLM (V := V) (P.a j) ∘L permShiftCLM (σ j) +
        blockDiagCLM (V := V) (P.a j)ᴴ ∘L permShiftCLM (σ j)⁻¹)) f v := rfl
  have h2 : (∑ j : Fin ℓ, (blockDiagCLM (V := V) (P.a j) ∘L permShiftCLM (σ j) +
        blockDiagCLM (V := V) (P.a j)ᴴ ∘L permShiftCLM (σ j)⁻¹)) f v =
      ∑ j : Fin ℓ, (blockDiagCLM (V := V) (P.a j) (permShiftCLM (σ j) f) v +
        blockDiagCLM (V := V) (P.a j)ᴴ (permShiftCLM (σ j)⁻¹ f) v) := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    change ⇑(∑ j : Fin ℓ, (blockDiagCLM (V := V) (P.a j) (permShiftCLM (σ j) f) +
        blockDiagCLM (V := V) (P.a j)ᴴ (permShiftCLM (σ j)⁻¹ f))) v = _
    rw [lp.coeFn_sum, Finset.sum_apply]
    rfl
  rw [h1, h2]
  simp only [blockDiagCLM_apply, permShiftCLM_apply]

/-- Single-step action of `blockJacobiOp σ P` on `lp.single 2 v x` expressed via `stepTarget` and
`stepMatrix (revStep s)`. -/
theorem blockJacobiOp_single_eq_sum_stepTarget {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (v : V)
    (x : EuclideanSpace ℂ (Fin p)) :
    blockJacobiOp σ P (lp.single 2 v x) =
      ∑ s : Option (Fin ℓ × Bool),
        lp.single 2 (stepTarget σ v s)
          (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) (stepMatrix P (revStep s)) x) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [blockJacobiOp, add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    permShiftCLM_single, blockDiagCLM_single, stepTarget_none, stepTarget_some, Fintype.sum_bool,
    Bool.cond_true, Bool.cond_false, revStep_none, revStep_some, stepMatrix_none, inv_inv]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Bool.not_true, Bool.not_false, stepMatrix_some_true, stepMatrix_some_false, add_comm]

/-- `blockJacobiOp σ P` is self-adjoint when `P.b` is Hermitian. -/
theorem blockJacobiOp_isSelfAdjoint {V : Type*} {ℓ p : ℕ} (σ : Fin ℓ → Equiv.Perm V)
    (P : BlockJacobiParams ℓ p) :
    IsSelfAdjoint (blockJacobiOp σ P) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  simp only [blockJacobiOp, map_add, map_sum, ContinuousLinearMap.adjoint_comp,
    blockDiagCLM_adjoint, permShiftCLM_adjoint, inv_inv, Matrix.conjTranspose_conjTranspose,
    P.hb.eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : permShiftCLM (σ j)⁻¹ ∘L blockDiagCLM (V := V) (P.a j)ᴴ =
      blockDiagCLM (V := V) (P.a j)ᴴ ∘L permShiftCLM (σ j)⁻¹ := by
    ext f v
    rfl
  have h2 : permShiftCLM (σ j) ∘L blockDiagCLM (V := V) (P.a j) =
      blockDiagCLM (V := V) (P.a j) ∘L permShiftCLM (σ j) := by
    ext f v
    rfl
  rw [h1, h2, add_comm]

instance blockJacobiOp_isStarNormal {V : Type*} {ℓ p : ℕ} (σ : Fin ℓ → Equiv.Perm V)
    (P : BlockJacobiParams ℓ p) :
    IsStarNormal (blockJacobiOp σ P) :=
  (blockJacobiOp_isSelfAdjoint σ P).isStarNormal

/-- Operator norm bound `‖J‖ ≤ ‖b‖ + 2 ∑ j, ‖a_j‖`. -/
theorem norm_blockJacobiOp_le {V : Type*} {ℓ p : ℕ} (σ : Fin ℓ → Equiv.Perm V)
    (P : BlockJacobiParams ℓ p) :
    ‖blockJacobiOp σ P‖ ≤ blockJacobiNormBound P := by
  have hadj : ∀ j : Fin ℓ, ‖(P.a j)ᴴ‖ = ‖P.a j‖ := fun j ↦
    Matrix.l2_opNorm_conjTranspose (P.a j)
  calc ‖blockJacobiOp σ P‖
      ≤ ‖blockDiagCLM (V := V) P.b‖ + ∑ j : Fin ℓ,
          (‖blockDiagCLM (V := V) (P.a j) ∘L permShiftCLM (σ j)‖ +
           ‖blockDiagCLM (V := V) (P.a j)ᴴ ∘L permShiftCLM (σ j)⁻¹‖) := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_add_le _ _)
    _ ≤ ‖P.b‖ + ∑ j : Fin ℓ, (‖P.a j‖ * 1 + ‖(P.a j)ᴴ‖ * 1) := by
        gcongr with j
        · exact norm_blockDiagCLM_le P.b
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (norm_blockDiagCLM_le _) (norm_permShiftCLM_le _) (norm_nonneg _)
              (norm_nonneg _))
        · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (norm_blockDiagCLM_le _) (norm_permShiftCLM_le _) (norm_nonneg _)
              (norm_nonneg _))
    _ = blockJacobiNormBound P := by
        simp [hadj, Finset.mul_sum, two_mul, blockJacobiNormBound]

/-- Expansion of `(blockJacobiOp σ P)^k (single 2 v x)` over all `k`-step walks starting at `v`. -/
theorem blockJacobiOp_pow_single {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (k : ℕ) (v : V)
    (x : EuclideanSpace ℂ (Fin p)) :
    ((blockJacobiOp σ P) ^ k) (lp.single 2 v x) =
      ∑ steps : Fin k → Option (Fin ℓ × Bool),
        lp.single 2 (walkEnd σ v (List.ofFn steps))
          (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)
            (walkMatrixWeight P (List.ofFn (revStepsEquiv ℓ k steps))) x) := by
  induction k generalizing v x with
  | zero =>
    simp [Finset.univ_unique]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ih v x, map_sum]
    have hsnoc := @Equiv.sum_comp (Option (Fin ℓ × Bool) × (Fin k → Option (Fin ℓ × Bool)))
      (Fin (k + 1) → Option (Fin ℓ × Bool)) (VecL2 V p) _ _ _
      (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Option (Fin ℓ × Bool)))
      (fun steps ↦ lp.single 2 (walkEnd σ v (List.ofFn steps))
        (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)
          (walkMatrixWeight P (List.ofFn (revStepsEquiv ℓ (k + 1) steps))) x))
    rw [← hsnoc, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun steps _ ↦ ?_
    rw [blockJacobiOp_single_eq_sum_stepTarget]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hwe : List.ofFn (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Option (Fin ℓ × Bool))
        (s, steps)) = List.ofFn steps ++ [s] := by
      simpa [Fin.snocEquiv, List.concat_eq_append] using
        List.ofFn_succ' (Fin.snoc steps s)
    have hrev_snoc : List.ofFn (revStepsEquiv ℓ (k + 1)
        (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Option (Fin ℓ × Bool)) (s, steps))) =
        revStep s :: List.ofFn (revStepsEquiv ℓ k steps) := by
      refine List.ext_getElem ?_ ?_
      · simp
      · intro i hi1 hi2
        rcases i with _ | i
        · simp [revStepsEquiv, Fin.snocEquiv]
        · have hi' : i < k := by
            have hi1' : i + 1 < k + 1 := by simpa using hi1
            omega
          have hidx : Fin.rev (⟨i + 1, Nat.succ_lt_succ hi'⟩ : Fin (k + 1)) =
              Fin.castSucc (Fin.rev ⟨i, hi'⟩) := by
            ext
            simp [Fin.val_rev]
          simp only [revStepsEquiv, Equiv.coe_fn_mk, List.getElem_ofFn, hidx, Fin.snocEquiv,
            Fin.snoc_castSucc, List.getElem_cons_succ]
    rw [hwe, walkEnd_append, hrev_snoc, walkMatrixWeight_cons, map_mul]
    simp only [walkEnd_cons, walkEnd_nil]
    rfl

end BlockJacobiOperators

section WalkMomentExpansions

private lemma inner_lp_single_single {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DecidableEq V] (v w : V) (x y : E) :
    ⟪lp.single (E := fun _ : V ↦ E) 2 v x, lp.single (E := fun _ : V ↦ E) 2 w y⟫_ℂ =
      if v = w then ⟪x, y⟫_ℂ else 0 := by
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : v = w
  · subst h
    simp
  · simp [h]

/-- Returning to `v` is invariant under reversing walk steps via `revStepsEquiv`. -/
theorem walkEnd_ofFn_revStepsEquiv_eq_self_iff {V : Type*} {ℓ k : ℕ}
    (σ : Fin ℓ → Equiv.Perm V) (v : V) (steps : Fin k → Option (Fin ℓ × Bool)) :
    walkEnd σ v (List.ofFn (revStepsEquiv ℓ k steps)) = v ↔
      walkEnd σ v (List.ofFn steps) = v := by
  rw [walkEnd_eq_walkPerm, walkWord_ofFn_revStepsEquiv, map_inv, MulOpposite.unop_inv,
    walkEnd_eq_walkPerm]
  change ((walkPerm σ (walkWord (List.ofFn steps))).unop).symm v = v ↔ _
  rw [Equiv.symm_apply_eq, eq_comm]

/-- Graphical walk-moment expansion `(1.3)`–`(1.5)` for `⟪δ_{v,x}, H^k δ_{v,x}⟫`. -/
theorem inner_blockJacobiOp_pow_single_eq {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (k : ℕ) (v : V)
    (x : EuclideanSpace ℂ (Fin p)) :
    ⟪lp.single 2 v x, ((blockJacobiOp σ P) ^ k) (lp.single 2 v x)⟫_ℂ =
      ∑ steps : Fin k → Option (Fin ℓ × Bool),
        if walkEnd σ v (List.ofFn steps) = v then
          ⟪x, Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)
            (walkMatrixWeight P (List.ofFn steps)) x⟫_ℂ
        else 0 := by
  rw [blockJacobiOp_pow_single, inner_sum]
  have hterm (steps : Fin k → Option (Fin ℓ × Bool)) :
      ⟪lp.single (E := fun _ : V ↦ EuclideanSpace ℂ (Fin p)) 2 v x,
          lp.single (E := fun _ : V ↦ EuclideanSpace ℂ (Fin p)) 2
            (walkEnd σ v (List.ofFn steps))
            (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)
              (walkMatrixWeight P (List.ofFn (revStepsEquiv ℓ k steps))) x)⟫_ℂ =
        if walkEnd σ v (List.ofFn steps) = v then
          ⟪x, Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)
            (walkMatrixWeight P (List.ofFn (revStepsEquiv ℓ k steps))) x⟫_ℂ
        else 0 := by
    rw [inner_lp_single_single]
    by_cases h : walkEnd σ v (List.ofFn steps) = v
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  rw [← Equiv.sum_comp (revStepsEquiv ℓ k)]
  refine Finset.sum_congr rfl fun steps _ ↦ ?_
  have hrev_idem : revStepsEquiv ℓ k (revStepsEquiv ℓ k steps) = steps :=
    (revStepsEquiv ℓ k).left_inv steps
  rw [hrev_idem]
  by_cases h : walkEnd σ v (List.ofFn steps) = v
  · have h' : walkEnd σ v (List.ofFn (revStepsEquiv ℓ k steps)) = v :=
      (walkEnd_ofFn_revStepsEquiv_eq_self_iff σ v steps).mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : walkEnd σ v (List.ofFn (revStepsEquiv ℓ k steps)) ≠ v :=
      mt (walkEnd_ofFn_revStepsEquiv_eq_self_iff σ v steps).mp h
    simp only [h, h', ↓reduceIte]

private lemma inner_euclideanSingle_toEuclideanCLM {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ)
    (r : Fin p) :
    ⟪EuclideanSpace.single r (1 : ℂ),
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) M (EuclideanSpace.single r (1 : ℂ))⟫_ℂ =
      M r r := by
  rw [PiLp.inner_apply]
  have hsingle (i : Fin p) :
      ⟪(EuclideanSpace.single r (1 : ℂ)).ofLp i,
        (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ) M
          (EuclideanSpace.single r (1 : ℂ))).ofLp i⟫_ℂ =
        if i = r then M r r else 0 := by
    rw [Matrix.ofLp_toEuclideanCLM]
    by_cases hi : i = r
    · subst hi
      simp [EuclideanSpace.single, Matrix.mulVec_single]
    · simp [EuclideanSpace.single, hi]
  simp_rw [hsingle]
  simp

/-- Fiberwise trace walk-moment expansion of `∑ r, ⟪δ_{v, e_r}, H^k δ_{v, e_r}⟫`. -/
theorem sum_inner_blockJacobiOp_pow_single_eq {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (k : ℕ) (v : V) :
    ∑ r : Fin p, ⟪lp.single 2 v (EuclideanSpace.single r (1 : ℂ)),
        ((blockJacobiOp σ P) ^ k) (lp.single 2 v (EuclideanSpace.single r (1 : ℂ)))⟫_ℂ =
      ∑ steps : Fin k → Option (Fin ℓ × Bool),
        if walkEnd σ v (List.ofFn steps) = v then
          (walkMatrixWeight P (List.ofFn steps)).trace
        else 0 := by
  simp_rw [inner_blockJacobiOp_pow_single_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun steps _ ↦ ?_
  by_cases h : walkEnd σ v (List.ofFn steps) = v
  · simp [h, inner_euclideanSingle_toEuclideanCLM, Matrix.trace]
  · simp [h]

/-- Scalar walk weight `ρ(ω) = ρ_1(ω) ⋯ ρ_k(ω)` for `(1.4)`–`(1.5)`. -/
def walkWeight {ℓ : ℕ} (b : ℝ) (a : Fin ℓ → ℝ) : List (Option (Fin ℓ × Bool)) → ℝ
  | [] => 1
  | none :: steps => b * walkWeight b a steps
  | some (j, _) :: steps => a j * walkWeight b a steps

@[simp] theorem walkWeight_nil {ℓ : ℕ} (b : ℝ) (a : Fin ℓ → ℝ) :
    walkWeight b a [] = 1 := rfl

@[simp] theorem walkWeight_cons_none {ℓ : ℕ} (b : ℝ) (a : Fin ℓ → ℝ)
    (steps : List (Option (Fin ℓ × Bool))) :
    walkWeight b a (none :: steps) = b * walkWeight b a steps := rfl

@[simp] theorem walkWeight_cons_some {ℓ : ℕ} (b : ℝ) (a : Fin ℓ → ℝ) (j : Fin ℓ) (d : Bool)
    (steps : List (Option (Fin ℓ × Bool))) :
    walkWeight b a (some (j, d) :: steps) = a j * walkWeight b a steps := rfl

@[simp] theorem walkWeight_append {ℓ : ℕ} (b : ℝ) (a : Fin ℓ → ℝ)
    (s₁ s₂ : List (Option (Fin ℓ × Bool))) :
    walkWeight b a (s₁ ++ s₂) = walkWeight b a s₁ * walkWeight b a s₂ := by
  induction s₁ with
  | nil => simp
  | cons s s₁ ih =>
    cases s with
    | none => simp [ih, mul_assoc]
    | some p =>
      rcases p with ⟨j, d⟩
      simp [ih, mul_assoc]

@[simp] theorem walkMatrixWeight_scalarJacobiParams_apply {ℓ : ℕ} (b : ℝ) (a : Fin ℓ → ℝ)
    (steps : List (Option (Fin ℓ × Bool))) :
    walkMatrixWeight (scalarJacobiParams b a) steps 0 0 = (walkWeight b a steps : ℂ) := by
  induction steps with
  | nil => simp
  | cons s steps ih =>
    rw [walkMatrixWeight_cons, Matrix.mul_apply, Fintype.sum_unique, Fin.default_eq_zero, ih]
    cases s with
    | none => simp
    | some p =>
      rcases p with ⟨j, d⟩
      cases d <;> simp [Matrix.conjTranspose_apply]

@[simp] theorem walkMatrixWeight_scalarJacobiParams_trace {ℓ : ℕ} (b : ℝ) (a : Fin ℓ → ℝ)
    (steps : List (Option (Fin ℓ × Bool))) :
    (walkMatrixWeight (scalarJacobiParams b a) steps).trace = (walkWeight b a steps : ℂ) := by
  rw [Matrix.trace, Fintype.sum_unique, Fin.default_eq_zero, Matrix.diag_apply,
    walkMatrixWeight_scalarJacobiParams_apply]

/-- Scalar `(1.3)`–`(1.5)` walk expansion `⟪δ_v, H^k δ_v⟫ = ∑ ω, ρ(ω)`. -/
theorem inner_blockJacobiOp_pow_single_scalar_eq {V : Type*} {ℓ : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (b : ℝ) (a : Fin ℓ → ℝ) (k : ℕ) (v : V) :
    ⟪lp.single 2 v (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)),
        ((blockJacobiOp σ (scalarJacobiParams b a)) ^ k)
          (lp.single 2 v (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)))⟫_ℂ =
      ∑ steps : Fin k → Option (Fin ℓ × Bool),
        if walkEnd σ v (List.ofFn steps) = v then
          (walkWeight b a (List.ofFn steps) : ℂ)
        else 0 := by
  have h := sum_inner_blockJacobiOp_pow_single_eq σ (scalarJacobiParams b a) k v
  simpa [Fintype.sum_unique, Fin.default_eq_zero] using h

theorem walkEnd_cayleyPerm_eq_self_iff {ℓ : ℕ} (u : FreeGroup (Fin ℓ))
    (steps : List (Option (Fin ℓ × Bool))) :
    walkEnd (cayleyPerm ℓ) u steps = u ↔ walkWord steps = 1 := by
  rw [walkEnd_cayleyPerm, mul_eq_left]

/-- Translation invariance of closed-walk moments on `cayleyTree ℓ`. -/
theorem inner_blockJacobiOp_pow_single_cayleyPerm_eq {ℓ p : ℕ} (P : BlockJacobiParams ℓ p)
    (k : ℕ) (u : FreeGroup (Fin ℓ)) (x : EuclideanSpace ℂ (Fin p)) :
    ⟪lp.single 2 u x, ((blockJacobiOp (cayleyPerm ℓ) P) ^ k) (lp.single 2 u x)⟫_ℂ =
      ∑ steps : Fin k → Option (Fin ℓ × Bool),
        if walkWord (List.ofFn steps) = 1 then
          ⟪x, Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)
            (walkMatrixWeight P (List.ofFn steps)) x⟫_ℂ
        else 0 := by
  simp_rw [inner_blockJacobiOp_pow_single_eq, walkEnd_cayleyPerm_eq_self_iff]

/-- If closed `k`-walks at `v` have trivial free-group words, the fiber trace equals the tree value.
-/
theorem sum_inner_blockJacobiOp_pow_single_eq_tree_of_walkEnd_iff {V : Type*} {ℓ p : ℕ}
    [DecidableEq V] (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (k : ℕ) (v : V)
    (hiff : ∀ steps : Fin k → Option (Fin ℓ × Bool),
      walkEnd σ v (List.ofFn steps) = v ↔ walkWord (List.ofFn steps) = 1) :
    ∑ r : Fin p, ⟪lp.single 2 v (EuclideanSpace.single r (1 : ℂ)),
        ((blockJacobiOp σ P) ^ k) (lp.single 2 v (EuclideanSpace.single r (1 : ℂ)))⟫_ℂ =
      ∑ r : Fin p, ⟪lp.single 2 (1 : FreeGroup (Fin ℓ)) (EuclideanSpace.single r (1 : ℂ)),
        ((blockJacobiOp (cayleyPerm ℓ) P) ^ k)
          (lp.single 2 (1 : FreeGroup (Fin ℓ)) (EuclideanSpace.single r (1 : ℂ)))⟫_ℂ := by
  rw [sum_inner_blockJacobiOp_pow_single_eq, sum_inner_blockJacobiOp_pow_single_eq]
  refine Finset.sum_congr rfl fun steps _ ↦ ?_
  by_cases h : walkWord (List.ofFn steps) = 1
  · have h1 : walkEnd σ v (List.ofFn steps) = v := (hiff steps).mpr h
    have h2 : walkEnd (cayleyPerm ℓ) 1 (List.ofFn steps) = 1 :=
      (walkEnd_cayleyPerm_eq_self_iff _ _).mpr h
    simp only [h1, h2, ↓reduceIte]
  · have h1 : walkEnd σ v (List.ofFn steps) ≠ v := mt (hiff steps).mp h
    have h2 : walkEnd (cayleyPerm ℓ) 1 (List.ofFn steps) ≠ 1 :=
      mt (walkEnd_cayleyPerm_eq_self_iff _ _).mp h
    simp only [h1, h2, ↓reduceIte]

end WalkMomentExpansions

section SpectralMeasureAndDOS

private lemma norm_single_euclideanSingle {V : Type*} [DecidableEq V] {p : ℕ}
    (v : V) (r : Fin p) :
    ‖lp.single (E := fun _ : V ↦ EuclideanSpace ℂ (Fin p)) 2 v
      (EuclideanSpace.single r (1 : ℂ))‖ = 1 := by
  simp [lp.norm_single, EuclideanSpace.single, PiLp.norm_single]

/-- Spectral probability measure `dμ_{v,r}` of `blockJacobiOp σ P` on `ℝ` at basis vector
`lp.single 2 v (EuclideanSpace.single r 1)`. -/
noncomputable def spectralMeasureAt {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (v : V) (r : Fin p) :
    ProbabilityMeasure ℝ :=
  let a := blockJacobiOp σ P
  let ξ : VecL2 V p := lp.single 2 v (EuclideanSpace.single r (1 : ℂ))
  ⟨(a.diagMeasure ξ).map (fun z : spectrum ℂ a ↦ z.1.re), ⟨by
    have hm : Measurable (fun z : spectrum ℂ a ↦ z.1.re) :=
      Complex.continuous_re.measurable.comp continuous_subtype_val.measurable
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      ContinuousLinearMap.diagMeasure_univ, ← ofReal_norm,
      norm_single_euclideanSingle]
    simp⟩⟩

/-- `spectralMeasureAt σ P v r` is supported in `[-Γ, Γ]`. -/
theorem spectralMeasureAt_compl_Icc_eq_zero {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (v : V) (r : Fin p) :
    (spectralMeasureAt σ P v r : Measure ℝ)
      (Set.Icc (-blockJacobiNormBound P) (blockJacobiNormBound P))ᶜ = 0 := by
  dsimp only [spectralMeasureAt, ProbabilityMeasure.coe_mk]
  set a := blockJacobiOp σ P
  have hm : Measurable (fun z : spectrum ℂ a ↦ z.1.re) :=
    Complex.continuous_re.measurable.comp continuous_subtype_val.measurable
  rw [Measure.map_apply hm measurableSet_Icc.compl]
  have hempty : (fun z : spectrum ℂ a ↦ z.1.re) ⁻¹'
      (Set.Icc (-blockJacobiNormBound P) (blockJacobiNormBound P))ᶜ = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_not, ← abs_le]
    refine (Complex.abs_re_le_norm z.1).trans ?_
    exact (spectrum.norm_le_norm_mul_of_mem z.2).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (norm_blockJacobiOp_le σ P))
  rw [hempty, measure_empty]

/-- Every monomial is integrable against `spectralMeasureAt σ P v r`. -/
theorem integrable_pow_spectralMeasureAt {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (v : V) (r : Fin p) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (spectralMeasureAt σ P v r : Measure ℝ) := by
  refine TauCeti.integrable_pow_of_ae_abs_le (R := blockJacobiNormBound P) ?_ k
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ |x| ≤ blockJacobiNormBound P} =
      (Set.Icc (-blockJacobiNormBound P) (blockJacobiNormBound P))ᶜ := by
    ext x
    simp [abs_le]
  rw [hsub]
  exact spectralMeasureAt_compl_Icc_eq_zero σ P v r

/-- Complexified `(1.2)`: `((∫ x^k dμ_{v,r} : ℝ) : ℂ) = ⟪δ_{v,e_r}, H^k δ_{v,e_r}⟫`. -/
theorem ofReal_integral_pow_spectralMeasureAt {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (v : V) (r : Fin p) (k : ℕ) :
    ((∫ x : ℝ, x ^ k ∂(spectralMeasureAt σ P v r : Measure ℝ) : ℝ) : ℂ) =
      ⟪lp.single 2 v (EuclideanSpace.single r (1 : ℂ)),
        ((blockJacobiOp σ P) ^ k) (lp.single 2 v (EuclideanSpace.single r (1 : ℂ)))⟫_ℂ := by
  dsimp only [spectralMeasureAt, ProbabilityMeasure.coe_mk]
  set a := blockJacobiOp σ P
  set ξ : VecL2 V p := lp.single 2 v (EuclideanSpace.single r (1 : ℂ))
  have ha_sa : IsSelfAdjoint a := blockJacobiOp_isSelfAdjoint σ P
  have hm : AEMeasurable (fun z : spectrum ℂ a ↦ z.1.re) (a.diagMeasure ξ) :=
    (Complex.continuous_re.measurable.comp continuous_subtype_val.measurable).aemeasurable
  have hf_meas : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ k)
      ((a.diagMeasure ξ).map (fun z : spectrum ℂ a ↦ z.1.re)) :=
    (Complex.continuous_ofReal.pow k).aestronglyMeasurable
  calc ((∫ x : ℝ, x ^ k ∂((a.diagMeasure ξ).map (fun z : spectrum ℂ a ↦ z.1.re)) : ℝ) : ℂ)
      = ∫ x : ℝ, ((x ^ k : ℝ) : ℂ)
          ∂((a.diagMeasure ξ).map (fun z : spectrum ℂ a ↦ z.1.re)) :=
        integral_complex_ofReal.symm
    _ = ∫ x : ℝ, (x : ℂ) ^ k ∂((a.diagMeasure ξ).map (fun z : spectrum ℂ a ↦ z.1.re)) := by
        simp [Complex.ofReal_pow]
    _ = ∫ z : spectrum ℂ a, (z.1.re : ℂ) ^ k ∂(a.diagMeasure ξ) :=
        MeasureTheory.integral_map hm hf_meas
    _ = ∫ z : spectrum ℂ a, (z.1 : ℂ) ^ k ∂(a.diagMeasure ξ) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        have him : z.1.im = 0 := ha_sa.im_eq_zero_of_mem_spectrum z.2
        have hre : (z.1.re : ℂ) = z.1 := Complex.ext rfl him.symm
        dsimp only
        rw [hre]
    _ = ⟪ξ, cfc (fun w : ℂ ↦ w ^ k) a ξ⟫_ℂ :=
        ContinuousLinearMap.integral_diagMeasure_eq_inner_cfc a ξ (fun w : ℂ ↦ w ^ k)
          (hf := (continuous_pow k).continuousOn)
    _ = ⟪ξ, (a ^ k) ξ⟫_ℂ := by
        rw [cfc_pow_id a k]

/-- Moment identity `(1.2)`: `∫ x^k dμ_{v,r} = Re ⟪δ_{v,e_r}, H^k δ_{v,e_r}⟫`. -/
theorem integral_pow_spectralMeasureAt {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (v : V) (r : Fin p) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(spectralMeasureAt σ P v r : Measure ℝ) =
      Complex.re ⟪lp.single 2 v (EuclideanSpace.single r (1 : ℂ)),
        ((blockJacobiOp σ P) ^ k) (lp.single 2 v (EuclideanSpace.single r (1 : ℂ)))⟫_ℂ := by
  simpa using congrArg Complex.re (ofReal_integral_pow_spectralMeasureAt σ P v r k)

/-- Two compactly supported probability measures on `ℝ` with identical moments are equal. -/
theorem probabilityMeasure_eq_of_forall_integral_pow_eq {μ ν : ProbabilityMeasure ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hμK : (μ : Measure ℝ) Kᶜ = 0) (hνK : (ν : Measure ℝ) Kᶜ = 0)
    (hmom : ∀ k : ℕ, ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ)) :
    μ = ν := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hμ_int : ∀ k : ℕ, ∀ᶠ _i : ℕ in atTop, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) :=
    fun k ↦ Eventually.of_forall fun _ ↦
      TauCeti.integrable_pow_of_ae_abs_le (R := max R 0) (by
        filter_upwards [ae_iff.mpr hμK] with x hx
        exact (hR x hx).trans (le_max_left _ _)) k
  have hconv : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) :=
    ProbabilityMeasure.tendsto_of_tendsto_integral_pow hK hνK hμ_int fun k ↦ by
      simp [hmom k]
  exact tendsto_nhds_unique tendsto_const_nhds hconv

/-- Vertex spectral measures of `blockJacobiOp (cayleyPerm ℓ) P` are translation-invariant. -/
theorem spectralMeasureAt_cayleyPerm_eq {ℓ p : ℕ} (P : BlockJacobiParams ℓ p)
    (u v : FreeGroup (Fin ℓ)) (r : Fin p) :
    spectralMeasureAt (cayleyPerm ℓ) P u r = spectralMeasureAt (cayleyPerm ℓ) P v r := by
  refine probabilityMeasure_eq_of_forall_integral_pow_eq isCompact_Icc
    (spectralMeasureAt_compl_Icc_eq_zero (cayleyPerm ℓ) P u r)
    (spectralMeasureAt_compl_Icc_eq_zero (cayleyPerm ℓ) P v r) fun k ↦ ?_
  simp only [integral_pow_spectralMeasureAt, inner_blockJacobiOp_pow_single_cayleyPerm_eq]

/-- The tree density of states `dk` (`(1.1)`) for a period-1 block Jacobi operator on `T_{2ℓ}`. -/
noncomputable def dosMeasure (ℓ p : ℕ) [NeZero p] (P : BlockJacobiParams ℓ p) :
    ProbabilityMeasure ℝ :=
  ⟨((p : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ r : Fin p, (spectralMeasureAt (cayleyPerm ℓ) P (1 : FreeGroup (Fin ℓ)) r : Measure ℝ),
    ⟨by
      have hp : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne p
      simp [ENNReal.inv_mul_cancel hp (by simp)]⟩⟩

/-- Equation `(1.1)`: `dosMeasure` equals the normalized sum of spectral measures picking any tree
representative `u r` per fiber coordinate `r : Fin p`. -/
theorem dosMeasure_eq_average_spectralMeasureAt {ℓ p : ℕ} [NeZero p] (P : BlockJacobiParams ℓ p)
    (u : Fin p → FreeGroup (Fin ℓ)) :
    (dosMeasure ℓ p P : Measure ℝ) =
      ((p : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ r : Fin p, (spectralMeasureAt (cayleyPerm ℓ) P (u r) r : Measure ℝ) := by
  dsimp only [dosMeasure, ProbabilityMeasure.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [spectralMeasureAt_cayleyPerm_eq P 1 (u r) r]

/-- `dosMeasure ℓ p P` is concentrated on the compact interval `[-Γ, Γ]`. -/
theorem dosMeasure_compl_Icc_eq_zero {ℓ p : ℕ} [NeZero p] (P : BlockJacobiParams ℓ p) :
    (dosMeasure ℓ p P : Measure ℝ)
      (Set.Icc (-blockJacobiNormBound P) (blockJacobiNormBound P))ᶜ = 0 := by
  dsimp only [dosMeasure, ProbabilityMeasure.coe_mk]
  simp [spectralMeasureAt_compl_Icc_eq_zero]

/-- Every monomial is integrable against `dosMeasure ℓ p P`. -/
theorem integrable_pow_dosMeasure {ℓ p : ℕ} [NeZero p] (P : BlockJacobiParams ℓ p) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (dosMeasure ℓ p P : Measure ℝ) := by
  refine TauCeti.integrable_pow_of_ae_abs_le (R := blockJacobiNormBound P) ?_ k
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ |x| ≤ blockJacobiNormBound P} =
      (Set.Icc (-blockJacobiNormBound P) (blockJacobiNormBound P))ᶜ := by
    ext x
    simp [abs_le]
  rw [hsub]
  exact dosMeasure_compl_Icc_eq_zero P

/-- `k`-th moment of `dosMeasure ℓ p P` via vertex spectral inner products. -/
theorem integral_pow_dosMeasure_eq_inner {ℓ p : ℕ} [NeZero p] (P : BlockJacobiParams ℓ p)
    (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(dosMeasure ℓ p P : Measure ℝ) =
      (p : ℝ)⁻¹ * Complex.re (∑ r : Fin p,
        ⟪lp.single 2 (1 : FreeGroup (Fin ℓ)) (EuclideanSpace.single r (1 : ℂ)),
          ((blockJacobiOp (cayleyPerm ℓ) P) ^ k)
            (lp.single 2 (1 : FreeGroup (Fin ℓ)) (EuclideanSpace.single r (1 : ℂ)))⟫_ℂ) := by
  dsimp only [dosMeasure, ProbabilityMeasure.coe_mk]
  have hp : ((p : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact_mod_cast NeZero.ne p
  rw [integral_smul_measure, integral_finsetSum_measure
    (fun r _ ↦ integrable_pow_spectralMeasureAt (cayleyPerm ℓ) P 1 r k)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_pow_spectralMeasureAt]
  congr 1
  generalize (Finset.univ : Finset (Fin p)) = s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons r s hrs ih => rw [Finset.sum_cons, Finset.sum_cons, Complex.add_re, ih]

/-- `k`-th moment of `dosMeasure ℓ p P` via closed walks `(1.3)`–`(1.5)` on `T_{2ℓ}`. -/
theorem integral_pow_dosMeasure {ℓ p : ℕ} [NeZero p] (P : BlockJacobiParams ℓ p) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(dosMeasure ℓ p P : Measure ℝ) =
      (p : ℝ)⁻¹ * Complex.re (∑ steps : Fin k → Option (Fin ℓ × Bool),
        if walkWord (List.ofFn steps) = 1 then
          (walkMatrixWeight P (List.ofFn steps)).trace
        else 0) := by
  rw [integral_pow_dosMeasure_eq_inner, sum_inner_blockJacobiOp_pow_single_eq]
  simp_rw [walkEnd_cayleyPerm_eq_self_iff]

/-- Equation `(2.2)`: second moment of the scalar tree DOS is `b^2 + 2 ∑ m, a_m^2`. -/
theorem integral_sq_dosMeasure_scalar {ℓ : ℕ} (b : ℝ) (a : Fin ℓ → ℝ) :
    ∫ x : ℝ, x ^ 2 ∂(dosMeasure ℓ 1 (scalarJacobiParams b a) : Measure ℝ) =
      b ^ 2 + 2 * ∑ m : Fin ℓ, a m ^ 2 := by
  rw [integral_pow_dosMeasure_eq_inner, Fintype.sum_unique, Fin.default_eq_zero,
    inner_blockJacobiOp_pow_single_scalar_eq]
  simp only [Nat.cast_one, inv_one, one_mul]
  have hsum : (∑ x : Fin 2 → Option (Fin ℓ × Bool),
      if walkEnd (cayleyPerm ℓ) 1 (List.ofFn x) = 1 then
        (walkWeight b a (List.ofFn x) : ℂ) else 0) =
      ∑ s₁ : Option (Fin ℓ × Bool), ∑ s₂ : Option (Fin ℓ × Bool),
        if walkWord [s₁, s₂] = 1 then (walkWeight b a [s₁, s₂] : ℂ) else 0 := by
    let e : (Fin 2 → Option (Fin ℓ × Bool)) ≃
        Option (Fin ℓ × Bool) × Option (Fin ℓ × Bool) :=
      { toFun := fun f ↦ (f 0, f 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun ⟨s₁, s₂⟩ _ ↦ ?_
    have hof : List.ofFn (e.symm (s₁, s₂)) = [s₁, s₂] := by simp [e, List.ofFn_succ]
    simp only [hof, walkEnd_cayleyPerm_eq_self_iff]
  rw [hsum]
  have hterm (s₁ s₂ : Option (Fin ℓ × Bool)) :
      (if walkWord [s₁, s₂] = 1 then
          (walkWeight b a [s₁, s₂] : ℂ) else 0) =
        ((match s₁, s₂ with
          | none, none => b ^ 2
          | some (j₁, d₁), some (j₂, d₂) => if j₂ = j₁ ∧ d₂ = !d₁ then a j₁ ^ 2 else 0
          | _, _ => 0 : ℝ) : ℂ) := by
    cases s₁ with
    | none =>
      cases s₂ with
      | none => simp [sq]
      | some p₂ =>
        rcases p₂ with ⟨j₂, d₂⟩
        have hne : walkWord [none, some (j₂, d₂)] ≠ 1 := by
          rw [walkWord_cons_none, walkWord_cons_some, walkWord_nil, mul_one, FreeGroup.one_eq_mk]
          intro h
          have hred : FreeGroup.IsReduced [(j₂, d₂)] := List.isChain_singleton _
          have hw := FreeGroup.IsReduced.eq_of_mk_eq hred FreeGroup.IsReduced.nil h
          simp at hw
        simp only [hne, ↓reduceIte]
        simp
    | some p₁ =>
      rcases p₁ with ⟨j₁, d₁⟩
      cases s₂ with
      | none =>
        have hne : walkWord [some (j₁, d₁), none] ≠ 1 := by
          rw [walkWord_cons_some, walkWord_cons_none, walkWord_nil, mul_one, FreeGroup.one_eq_mk]
          intro h
          have hred : FreeGroup.IsReduced [(j₁, d₁)] := List.isChain_singleton _
          have hw := FreeGroup.IsReduced.eq_of_mk_eq hred FreeGroup.IsReduced.nil h
          simp at hw
        simp only [hne, ↓reduceIte]
        simp
      | some p₂ =>
        rcases p₂ with ⟨j₂, d₂⟩
        by_cases hpair : j₂ = j₁ ∧ d₂ = !d₁
        · rcases hpair with ⟨rfl, rfl⟩
          have hw1 : walkWord [some (j₂, d₁), some (j₂, !d₁)] = 1 := by
            rw [walkWord_cons_some, walkWord_cons_some, walkWord_nil, mul_one]
            have hinv : FreeGroup.mk [(j₂, !d₁)] = (FreeGroup.mk [(j₂, d₁)])⁻¹ :=
              (FreeGroup.inv_mk_singleton (j₂, d₁)).symm
            rw [hinv, mul_inv_cancel]
          simp only [hw1, ↓reduceIte]
          simp [sq]
        · have hne : walkWord [some (j₁, d₁), some (j₂, d₂)] ≠ 1 := by
            rw [walkWord_cons_some, walkWord_cons_some, walkWord_nil, mul_one, FreeGroup.mul_mk,
              List.singleton_append, FreeGroup.one_eq_mk]
            intro h
            have hred : FreeGroup.IsReduced [(j₁, d₁), (j₂, d₂)] := by
              rw [FreeGroup.isReduced_cons_cons]
              refine ⟨fun hj ↦ ?_, List.isChain_singleton _⟩
              by_contra hd
              exact hpair ⟨hj.symm, by cases d₁ <;> cases d₂ <;> simp_all⟩
            have hw := FreeGroup.IsReduced.eq_of_mk_eq hred FreeGroup.IsReduced.nil h
            simp at hw
          simp only [hne, ↓reduceIte]
          simp [hpair]
  simp_rw [hterm, ← Complex.ofReal_sum]
  simp only [Complex.ofReal_re]
  have hrow : ∀ s₁ : Option (Fin ℓ × Bool),
      (∑ s₂ : Option (Fin ℓ × Bool),
        match s₁, s₂ with
        | none, none => b ^ 2
        | some (j₁, d₁), some (j₂, d₂) => if j₂ = j₁ ∧ d₂ = !d₁ then a j₁ ^ 2 else 0
        | _, _ => 0) =
        match s₁ with
        | none => b ^ 2
        | some (j, _) => a j ^ 2 := by
    intro s₁
    cases s₁ with
    | none => simp [Fintype.sum_option]
    | some p₁ =>
      rcases p₁ with ⟨j₁, d₁⟩
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp only [zero_add]
      rw [Finset.sum_eq_single j₁]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact absurd (Finset.mem_univ j₁) hmem
  simp_rw [hrow, Fintype.sum_option, Fintype.sum_prod_type]
  simp [mul_comm, Finset.mul_sum]

end SpectralMeasureAndDOS

section FiniteCoverEigenvalueCounting

/-- Finite-dimensional matrix representation of `blockJacobiOp σ P` in the standard basis
`V × Fin p`. -/
def blockJacobiMatrix {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) :
    Matrix (V × Fin p) (V × Fin p) ℂ :=
  Matrix.of fun (v, i) (w, j) ↦
    (if v = w then P.b i j else 0) +
      ∑ k : Fin ℓ, ((if σ k v = w then P.a k i j else 0) +
        (if (σ k)⁻¹ v = w then (P.a k)ᴴ i j else 0))

theorem blockJacobiMatrix_apply {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (v w : V) (i j : Fin p) :
    blockJacobiMatrix σ P (v, i) (w, j) =
      (if v = w then P.b i j else 0) +
        ∑ k : Fin ℓ, ((if σ k v = w then P.a k i j else 0) +
          (if (σ k)⁻¹ v = w then (P.a k)ᴴ i j else 0)) := rfl

/-- `blockJacobiMatrix σ P` is Hermitian when `P.b` is Hermitian. -/
theorem blockJacobiMatrix_isHermitian {V : Type*} {ℓ p : ℕ} [DecidableEq V]
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) :
    (blockJacobiMatrix σ P).IsHermitian := by
  ext ⟨v, i⟩ ⟨w, j⟩
  simp only [Matrix.conjTranspose_apply, blockJacobiMatrix_apply, star_add, star_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases h : w = v
    · subst h
      have hb : star (P.b j i) = P.b i j := congrFun (congrFun P.hb.eq i) j
      simp [hb]
    · simp [h, Ne.symm h]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · have heq : (σ k)⁻¹ w = v ↔ σ k v = w := by rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]
      by_cases hc : (σ k)⁻¹ w = v
      · have hc' : σ k v = w := heq.mp hc
        simp only [hc, hc', ↓reduceIte, star_star]
      · have hc' : σ k v ≠ w := mt heq.mpr hc
        simp only [hc, hc', ↓reduceIte, star_zero]
    · have heq : σ k w = v ↔ (σ k)⁻¹ v = w := by rw [Equiv.Perm.inv_eq_iff_eq, eq_comm]
      by_cases hc : σ k w = v
      · have hc' : (σ k)⁻¹ v = w := heq.mp hc
        simp only [hc, hc', ↓reduceIte]
      · have hc' : (σ k)⁻¹ v ≠ w := mt heq.mpr hc
        simp only [hc, hc', ↓reduceIte, star_zero]

/-- Canonical linear isometry `ℓ²(V, ℂ^p) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (V × Fin p)` for finite `V`. -/
noncomputable def vecL2EquivEuclideanSpace (V : Type*) [Fintype V] (p : ℕ) :
    VecL2 V p ≃ₗᵢ[ℂ] EuclideanSpace ℂ (V × Fin p) where
  toFun f := WithLp.toLp 2 fun x : V × Fin p ↦ (f x.1).ofLp x.2
  invFun g := ⟨(fun v : V ↦ WithLp.toLp 2 fun i : Fin p ↦ g.ofLp (v, i) :
      PreLp fun _ : V ↦ EuclideanSpace ℂ (Fin p)),
    memℓp_gen (hasSum_fintype fun v : V ↦
      ‖WithLp.toLp 2 fun i : Fin p ↦ g.ofLp (v, i)‖ ^ (2 : ℝ≥0∞).toReal).summable⟩
  left_inv f := lp.ext (funext fun v ↦ PiLp.ext fun i ↦ rfl)
  right_inv g := PiLp.ext fun ⟨v, i⟩ ↦ rfl
  map_add' f g := PiLp.ext fun ⟨v, i⟩ ↦ rfl
  map_smul' c f := PiLp.ext fun ⟨v, i⟩ ↦ rfl
  norm_map' f := by
    refine Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) (norm_nonneg _) (norm_nonneg _) ?_
    have hn1 : ‖WithLp.toLp 2 (fun x : V × Fin p ↦ (f x.1).ofLp x.2)‖ ^ (2 : ℝ) =
        ∑ x : V × Fin p, ‖(f x.1).ofLp x.2‖ ^ 2 := by
      simpa [Real.rpow_natCast] using
        EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (fun x : V × Fin p ↦ (f x.1).ofLp x.2))
    have hn2 : ‖f‖ ^ (2 : ℝ) = ∑ v : V, ‖f v‖ ^ 2 := by
      simpa [Real.rpow_natCast, ENNReal.toReal_ofNat] using lp_norm_rpow_eq_tsum f
    have hn3 : ∀ v : V, ‖f v‖ ^ 2 = ∑ i : Fin p, ‖(f v).ofLp i‖ ^ 2 := fun v ↦ by
      simpa using EuclideanSpace.norm_sq_eq (f v)
    have hsum : ∑ x : V × Fin p, ‖(f x.1).ofLp x.2‖ ^ 2 =
        ∑ v : V, ‖f v‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun v _ ↦ (hn3 v).symm
    exact hn1.trans (hsum.trans hn2.symm)

@[simp] theorem vecL2EquivEuclideanSpace_apply {V : Type*} [Fintype V] {p : ℕ}
    (f : VecL2 V p) (v : V) (i : Fin p) :
    (vecL2EquivEuclideanSpace V p f).ofLp (v, i) = (f v).ofLp i := rfl

@[simp] theorem vecL2EquivEuclideanSpace_symm_apply {V : Type*} [Fintype V] {p : ℕ}
    (g : EuclideanSpace ℂ (V × Fin p)) (v : V) (i : Fin p) :
    ((vecL2EquivEuclideanSpace V p).symm g v).ofLp i = g.ofLp (v, i) := rfl

@[simp] theorem vecL2EquivEuclideanSpace_single {V : Type*} [Fintype V] [DecidableEq V]
    {p : ℕ} (v : V) (r : Fin p) :
    vecL2EquivEuclideanSpace V p (lp.single 2 v (EuclideanSpace.single r (1 : ℂ))) =
      EuclideanSpace.single (v, r) (1 : ℂ) := by
  ext ⟨w, j⟩
  rw [vecL2EquivEuclideanSpace_apply, lp.single_apply]
  by_cases hv : v = w
  · subst hv
    by_cases hr : r = j
    · subst hr; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hr]
  · simp [EuclideanSpace.single, Ne.symm hv]

theorem vecL2EquivEuclideanSpace_blockJacobiOp {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ p : ℕ} (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (f : VecL2 V p) :
    vecL2EquivEuclideanSpace V p (blockJacobiOp σ P f) =
      Matrix.toEuclideanCLM (n := V × Fin p) (𝕜 := ℂ) (blockJacobiMatrix σ P)
        (vecL2EquivEuclideanSpace V p f) := by
  ext ⟨v, i⟩
  rw [vecL2EquivEuclideanSpace_apply, blockJacobiOp_apply]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockJacobiMatrix_apply, add_mul,
    vecL2EquivEuclideanSpace_apply]
  simp_rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_eq_single v]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · intro hv
      exact absurd (Finset.mem_univ v) hv
  · calc (∑ k : Fin ℓ, ∑ j : Fin p, P.a k i j * (f (σ k v)).ofLp j) +
          (∑ k : Fin ℓ, ∑ j : Fin p, (P.a k)ᴴ i j * (f ((σ k)⁻¹ v)).ofLp j)
        = (∑ k : Fin ℓ, ∑ x : V, ∑ j : Fin p,
            (if σ k v = x then P.a k i j else 0) * (f x).ofLp j) +
          (∑ k : Fin ℓ, ∑ x : V, ∑ j : Fin p,
            (if (σ k)⁻¹ v = x then (P.a k)ᴴ i j else 0) * (f x).ofLp j) := by
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
            (Finset.sum_congr rfl fun k _ ↦ ?_)
          · rw [Finset.sum_eq_single (σ k v)]
            · simp
            · intro x _ hx; simp [Ne.symm hx]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · rw [Finset.sum_eq_single ((σ k)⁻¹ v)]
            · simp
            · intro x _ hx
              have hx' : (Equiv.symm (σ k)) v ≠ x := hx.symm
              simp [hx']
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
      _ = (∑ x : V, ∑ j : Fin p, ∑ k : Fin ℓ,
            (if σ k v = x then P.a k i j else 0) * (f x).ofLp j) +
          (∑ x : V, ∑ j : Fin p, ∑ k : Fin ℓ,
            (if (σ k)⁻¹ v = x then (P.a k)ᴴ i j else 0) * (f x).ofLp j) := by
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      _ = (∑ x : V, ∑ j : Fin p,
            (∑ k : Fin ℓ, if σ k v = x then P.a k i j else 0) * (f x).ofLp j) +
          (∑ x : V, ∑ j : Fin p,
            (∑ k : Fin ℓ, if (σ k)⁻¹ v = x then (P.a k)ᴴ i j else 0) * (f x).ofLp j) := by
          simp_rw [Finset.sum_mul]
      _ = ∑ x : V, ∑ j : Fin p,
            ((∑ k : Fin ℓ, if σ k v = x then P.a k i j else 0) +
              (∑ k : Fin ℓ, if (σ k)⁻¹ v = x then (P.a k)ᴴ i j else 0)) * (f x).ofLp j := by
          simp_rw [← Finset.sum_add_distrib, ← add_mul, ← Finset.sum_add_distrib]

theorem vecL2EquivEuclideanSpace_blockJacobiOp_pow {V : Type*} [Fintype V] [DecidableEq V]
    {ℓ p : ℕ} (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (k : ℕ) (f : VecL2 V p) :
    vecL2EquivEuclideanSpace V p (((blockJacobiOp σ P) ^ k) f) =
      Matrix.toEuclideanCLM (n := V × Fin p) (𝕜 := ℂ) ((blockJacobiMatrix σ P) ^ k)
        (vecL2EquivEuclideanSpace V p f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp,
      Function.comp_apply, vecL2EquivEuclideanSpace_blockJacobiOp, ih]
    ext ⟨v, i⟩
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec]

/-- Operator norm bound `‖blockJacobiMatrix σ P‖ ≤ ‖b‖ + 2 ∑ j, ‖a_j‖`. -/
theorem norm_blockJacobiMatrix_le {V : Type*} [Fintype V] [DecidableEq V] {ℓ p : ℕ}
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) :
    ‖blockJacobiMatrix σ P‖ ≤ blockJacobiNormBound P := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (ContinuousLinearMap.opNorm_le_bound _ (blockJacobiNormBound_nonneg P) fun g ↦ ?_)
  let e := vecL2EquivEuclideanSpace V p
  have heq : Matrix.toEuclideanCLM (n := V × Fin p) (𝕜 := ℂ) (blockJacobiMatrix σ P) g =
      e (blockJacobiOp σ P (e.symm g)) := by
    rw [vecL2EquivEuclideanSpace_blockJacobiOp, e.apply_symm_apply]
  rw [heq, e.norm_map]
  calc ‖blockJacobiOp σ P (e.symm g)‖ ≤ ‖blockJacobiOp σ P‖ * ‖e.symm g‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖blockJacobiOp σ P‖ * ‖g‖ := by rw [e.symm.norm_map]
    _ ≤ blockJacobiNormBound P * ‖g‖ :=
        mul_le_mul_of_nonneg_right (norm_blockJacobiOp_le σ P) (norm_nonneg _)

/-- Trace of `(blockJacobiMatrix σ P)^k` equals the double sum of diagonal inner products of
`(blockJacobiOp σ P)^k`. -/
theorem trace_blockJacobiMatrix_pow_eq {V : Type*} [Fintype V] [DecidableEq V] {ℓ p : ℕ}
    (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (k : ℕ) :
    ((blockJacobiMatrix σ P) ^ k).trace =
      ∑ v : V, ∑ r : Fin p,
        ⟪lp.single 2 v (EuclideanSpace.single r (1 : ℂ)),
          ((blockJacobiOp σ P) ^ k) (lp.single 2 v (EuclideanSpace.single r (1 : ℂ)))⟫_ℂ := by
  let e := vecL2EquivEuclideanSpace V p
  rw [Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  have hinner : ⟪lp.single 2 v (EuclideanSpace.single r (1 : ℂ)),
      ((blockJacobiOp σ P) ^ k) (lp.single 2 v (EuclideanSpace.single r (1 : ℂ)))⟫_ℂ =
      ⟪e (lp.single 2 v (EuclideanSpace.single r (1 : ℂ))),
        e (((blockJacobiOp σ P) ^ k) (lp.single 2 v (EuclideanSpace.single r (1 : ℂ))))⟫_ℂ :=
    (e.inner_map_map _ _).symm
  rw [hinner, vecL2EquivEuclideanSpace_single, vecL2EquivEuclideanSpace_blockJacobiOp_pow,
    vecL2EquivEuclideanSpace_single, PiLp.inner_apply]
  have hsingle (x : V × Fin p) :
      ⟪(EuclideanSpace.single (v, r) (1 : ℂ)).ofLp x,
        (Matrix.toEuclideanCLM (n := V × Fin p) (𝕜 := ℂ) ((blockJacobiMatrix σ P) ^ k)
          (EuclideanSpace.single (v, r) (1 : ℂ))).ofLp x⟫_ℂ =
        if x = (v, r) then ((blockJacobiMatrix σ P) ^ k) (v, r) (v, r) else 0 := by
    rw [Matrix.ofLp_toEuclideanCLM]
    by_cases hx : x = (v, r)
    · subst hx
      simp [EuclideanSpace.single, Matrix.mulVec_single]
    · simp [EuclideanSpace.single, hx]
  simp_rw [hsingle]
  simp

/-- Normalized eigenvalue counting measure `N` of `blockJacobiMatrix σ P`. -/
noncomputable def eigenvalueCountingMeasure {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {ℓ p : ℕ} [NeZero p] (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) :
    ProbabilityMeasure ℝ :=
  (blockJacobiMatrix σ P).spectralMeasure (blockJacobiMatrix_isHermitian σ P)

/-- `eigenvalueCountingMeasure σ P` is supported in `[-Γ, Γ]` uniformly over all covers `σ`. -/
theorem eigenvalueCountingMeasure_compl_Icc_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {ℓ p : ℕ} [NeZero p] (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) :
    (eigenvalueCountingMeasure σ P : Measure ℝ)
      (Set.Icc (-blockJacobiNormBound P) (blockJacobiNormBound P))ᶜ = 0 := by
  dsimp only [eigenvalueCountingMeasure]
  set M := blockJacobiMatrix σ P
  have hM := blockJacobiMatrix_isHermitian σ P
  rw [Matrix.spectralMeasure_apply M hM measurableSet_Icc.compl]
  have hsum : ∑ i : V × Fin p,
      (Set.Icc (-blockJacobiNormBound P) (blockJacobiNormBound P))ᶜ.indicator (1 : ℝ → ℝ≥0∞)
        (hM.eigenvalues i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnorm : ‖(hM.eigenvalues i : ℂ)‖ ≤ blockJacobiNormBound P := by
      have hv := hM.eigenvectorBasis.orthonormal.1 i
      have hev := hM.mulVec_eigenvectorBasis i
      have h1 : ‖(hM.eigenvalues i : ℂ)‖ =
          ‖(hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i‖ := by
        rw [norm_smul, hv, mul_one]
      rw [h1]
      have hmul : (hM.eigenvalues i : ℂ) • hM.eigenvectorBasis i =
          Matrix.toEuclideanCLM (n := V × Fin p) (𝕜 := ℂ) M (hM.eigenvectorBasis i) := by
        ext x
        change _ = (M *ᵥ ⇑(hM.eigenvectorBasis i)) x
        rw [hev]
        simp [Complex.real_smul]
      rw [hmul]
      calc ‖Matrix.toEuclideanCLM (n := V × Fin p) (𝕜 := ℂ) M (hM.eigenvectorBasis i)‖
          ≤ ‖Matrix.toEuclideanCLM (n := V × Fin p) (𝕜 := ℂ) M‖ * ‖hM.eigenvectorBasis i‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖M‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hv, mul_one]
        _ ≤ blockJacobiNormBound P := norm_blockJacobiMatrix_le σ P
    have habs : |hM.eigenvalues i| ≤ blockJacobiNormBound P := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm
    simp [abs_le.mp habs]
  rw [hsum, mul_zero]

/-- Every monomial is integrable against `eigenvalueCountingMeasure σ P`. -/
theorem integrable_pow_eigenvalueCountingMeasure {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {ℓ p : ℕ} [NeZero p] (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p)
    (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (eigenvalueCountingMeasure σ P : Measure ℝ) := by
  refine TauCeti.integrable_pow_of_ae_abs_le (R := blockJacobiNormBound P) ?_ k
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ |x| ≤ blockJacobiNormBound P} =
      (Set.Icc (-blockJacobiNormBound P) (blockJacobiNormBound P))ᶜ := by
    ext x
    simp [abs_le]
  rw [hsub]
  exact eigenvalueCountingMeasure_compl_Icc_eq_zero σ P

/-- Equation `(1.6)` (trace form): `k`-th moment of `eigenvalueCountingMeasure σ P` via vertex
spectral inner products. -/
theorem integral_pow_eigenvalueCountingMeasure {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {ℓ p : ℕ} [NeZero p] (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(eigenvalueCountingMeasure σ P : Measure ℝ) =
      ((Fintype.card V * p : ℕ) : ℝ)⁻¹ * Complex.re (∑ v : V, ∑ r : Fin p,
        ⟪lp.single 2 v (EuclideanSpace.single r (1 : ℂ)),
          ((blockJacobiOp σ P) ^ k) (lp.single 2 v (EuclideanSpace.single r (1 : ℂ)))⟫_ℂ) := by
  rw [eigenvalueCountingMeasure, Matrix.integral_pow_spectralMeasure, Fintype.card_prod,
    Fintype.card_fin, trace_blockJacobiMatrix_pow_eq]
  rfl

/-- Equation `(1.6)` (walk sum form): `k`-th moment of `eigenvalueCountingMeasure σ P` expressed
as normalized sum over closed `k`-walks on the finite cover. -/
theorem integral_pow_eigenvalueCountingMeasure_eq_walkSum {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {ℓ p : ℕ} [NeZero p] (σ : Fin ℓ → Equiv.Perm V) (P : BlockJacobiParams ℓ p)
    (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(eigenvalueCountingMeasure σ P : Measure ℝ) =
      ((Fintype.card V * p : ℕ) : ℝ)⁻¹ * Complex.re (∑ v : V,
        ∑ steps : Fin k → Option (Fin ℓ × Bool),
          if walkEnd σ v (List.ofFn steps) = v then
            (walkMatrixWeight P (List.ofFn steps)).trace
          else 0) := by
  rw [integral_pow_eigenvalueCountingMeasure]
  simp_rw [sum_inner_blockJacobiOp_pow_single_eq]

/-- Weak convergence to `dosMeasure ℓ p P` along any filter where all moments converge. -/
theorem tendsto_of_tendsto_moments {ι : Type*} {l : Filter ι} {ℓ p : ℕ} [NeZero p]
    {P : BlockJacobiParams ℓ p} {μs : ι → ProbabilityMeasure ℝ}
    (hsupp : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(dosMeasure ℓ p P : Measure ℝ)))) :
    Tendsto μs l (𝓝 (dosMeasure ℓ p P)) :=
  ProbabilityMeasure.tendsto_of_tendsto_integral_pow isCompact_Icc
    (dosMeasure_compl_Icc_eq_zero P) hsupp hmom

end FiniteCoverEigenvalueCounting

end Papers.arxiv_2011_05770
