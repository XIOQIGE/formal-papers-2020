module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aathira Prasad, Puduru Viswanadha Reddy,
   "Open-loop potential difference games with inequality constraints", arXiv:2011.01674,
   https://arxiv.org/abs/2011.01674. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2011_01674.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4: Linear Quadratic Open-Loop Potential Difference Games and LCP Reduction

This module formalizes Section 4 (through eq. (44)) of Prasad and Reddy (`arXiv:2011.01674`):

1. Matrix–vector multiplication (`matVec`) and quadratic forms (`quadForm`) on `EuclideanSpace`
   with gradient and smoothness API.
2. Linear quadratic non-zero sum difference game (`LQGameData`, `NZDG1`, eq. (28)),
   associated LQ optimal control problem (`LQOCPData`, `OCP1`, eq. (29)), and Assumption 4.1.
3. Theorem 4.2 (`theorem_4_2_lq_restrictions`, `theorem_4_2_line_integral_stage`,
   `theorem_4_2_line_integral_term`): symmetry conditions characterizing when `NZDG1` is an
   open-loop potential difference game and explicit construction of `OCP1` (eqs. (30)–(34)).
4. Section 4.1: first-order LQ KKT system (`SatisfiesLQTPBVP`, `SatisfiesLQKKT`, eq. (35)) and
   equivalence with `NZDG.SatisfiesOCPKKT`, affine co-state Riccati recursions
   (`AffineRiccatiData`, eqs. (36)–(37)), Remark 4.4 existence and uniqueness
   (`remark_4_4_tpbvp_solution`, `remark_4_4_tpbvp_unique`), transition matrices `psiMat`/`phiMat`
   (eqs. (39)–(40)), and reduction to `pLCP(x_0)` and `LCP(x_0)` (`lcp_and_plcp0_iff_lq_kkt`,
   eqs. (42)–(44)).
-/

public section

open scoped BigOperators InnerProductSpace Gradient ContDiff Matrix

namespace Papers.arxiv_2011_01674

/-! ### 1. Matrix–Vector Multiplication and Quadratic Forms on `EuclideanSpace` -/

section MatrixVector

variable {α β γ : Type*}

/-- Matrix–vector multiplication on `EuclideanSpace ℝ`. -/
def matVec [Fintype β] (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) : EuclideanSpace ℝ α :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

/-- Definitional equality for `matVec`. -/
theorem matVec_def [Fintype β] (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    matVec A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by rfl

/-- Coordinate evaluation of `matVec`. -/
@[simp] theorem matVec_apply [Fintype β] (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) (i : α) :
    matVec A x i = (A *ᵥ x.ofLp) i := by rfl

/-- Additivity of `matVec` in the vector argument. -/
@[simp] theorem matVec_add [Fintype β] (A : Matrix α β ℝ) (x y : EuclideanSpace ℝ β) :
    matVec A (x + y) = matVec A x + matVec A y := by ext i; simp [Matrix.mulVec_add]

/-- Subtraction of `matVec` in the vector argument. -/
@[simp] theorem matVec_sub [Fintype β] (A : Matrix α β ℝ) (x y : EuclideanSpace ℝ β) :
    matVec A (x - y) = matVec A x - matVec A y := by ext i; simp [Matrix.mulVec_sub]

/-- Negation of `matVec` in the vector argument. -/
@[simp] theorem matVec_neg [Fintype β] (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    matVec A (-x) = -matVec A x := by ext i; simp [Matrix.mulVec_neg]

/-- Scalar homogeneity of `matVec` in the vector argument. -/
@[simp] theorem matVec_smul [Fintype β] (A : Matrix α β ℝ) (c : ℝ) (x : EuclideanSpace ℝ β) :
    matVec A (c • x) = c • matVec A x := by ext i; simp [Matrix.mulVec_smul]

/-- `matVec` maps `0` to `0`. -/
@[simp] theorem matVec_zero [Fintype β] (A : Matrix α β ℝ) : matVec A 0 = 0 := by ext i; simp

/-- `matVec` with the zero matrix vanishes. -/
@[simp] theorem zero_matVec [Fintype β] (x : EuclideanSpace ℝ β) :
    matVec (0 : Matrix α β ℝ) x = 0 := by ext i; simp

/-- `matVec` with the identity matrix is the identity. -/
@[simp] theorem matVec_one [Fintype α] [DecidableEq α] (x : EuclideanSpace ℝ α) :
    matVec (1 : Matrix α α ℝ) x = x := by ext i; simp

/-- Additivity of `matVec` in the matrix argument. -/
@[simp] theorem add_matVec [Fintype β] (A B : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    matVec (A + B) x = matVec A x + matVec B x := by ext i; simp [Matrix.add_mulVec]

/-- Subtraction of `matVec` in the matrix argument. -/
@[simp] theorem sub_matVec [Fintype β] (A B : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    matVec (A - B) x = matVec A x - matVec B x := by ext i; simp [Matrix.sub_mulVec]

/-- Negation of `matVec` in the matrix argument. -/
@[simp] theorem neg_matVec [Fintype β] (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    matVec (-A) x = -matVec A x := by ext i; simp [Matrix.neg_mulVec]

/-- Associativity of matrix multiplication with `matVec`. -/
@[simp] theorem matVec_mul [Fintype β] [Fintype γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ)
    (x : EuclideanSpace ℝ γ) : matVec (A * B) x = matVec A (matVec B x) := by
  ext i; simp only [matVec_apply]; rw [← Matrix.mulVec_mulVec]; rfl

/-- `matVec` distributes over finite sums of vectors. -/
theorem matVec_sum [Fintype β] {ι : Type*} (A : Matrix α β ℝ) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ β) :
    matVec A (∑ k ∈ s, f k) = ∑ k ∈ s, matVec A (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `matVec` distributes over finite sums of matrices. -/
theorem sum_matVec [Fintype β] {ι : Type*} (s : Finset ι) (A : ι → Matrix α β ℝ)
    (x : EuclideanSpace ℝ β) :
    matVec (∑ k ∈ s, A k) x = ∑ k ∈ s, matVec (A k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Adjoint identity `⟪y, A x⟫ = ⟪Aᵀ y, x⟫` on `EuclideanSpace ℝ`. -/
theorem inner_matVec_eq_transpose [Fintype α] [Fintype β] (A : Matrix α β ℝ)
    (y : EuclideanSpace ℝ α) (x : EuclideanSpace ℝ β) :
    ⟪y, matVec A x⟫_ℝ = ⟪matVec Aᵀ y, x⟫_ℝ := by
  simp only [PiLp.inner_apply, matVec_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    RCLike.inner_apply, conj_trivial]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic form `xᵀ A x = ⟪x, matVec A x⟫_ℝ` on `EuclideanSpace ℝ`. -/
noncomputable def quadForm [Fintype α] (A : Matrix α α ℝ) (x : EuclideanSpace ℝ α) : ℝ :=
  ⟪x, matVec A x⟫_ℝ

/-- Definitional equality for `quadForm`. -/
theorem quadForm_def [Fintype α] (A : Matrix α α ℝ) (x : EuclideanSpace ℝ α) :
    quadForm A x = ⟪x, matVec A x⟫_ℝ := by rfl

/-- `matVec A` packaged as a continuous linear map. -/
noncomputable def matVecCLM [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α :=
  LinearMap.toContinuousLinearMap
    { toFun := matVec A, map_add' := matVec_add A, map_smul' := fun _ _ ↦ by simp }

/-- Evaluation of `matVecCLM`. -/
@[simp] theorem matVecCLM_apply [Fintype α] [Fintype β] (A : Matrix α β ℝ)
    (x : EuclideanSpace ℝ β) : matVecCLM A x = matVec A x := by rfl

/-- Smoothness of `matVec A`. -/
theorem contDiff_matVec [Fintype α] [Fintype β] (A : Matrix α β ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (matVec A) := (matVecCLM A).contDiff

/-- Smoothness of `quadForm A`. -/
theorem contDiff_quadForm [Fintype α] (A : Matrix α α ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (quadForm A) := contDiff_id.inner ℝ (contDiff_matVec A)

/-- Gradient of `x ↦ ⟪c, x⟫_ℝ` is `c`. -/
theorem hasGradientAt_inner_const [Fintype α] (c x : EuclideanSpace ℝ α) :
    HasGradientAt (fun y ↦ ⟪c, y⟫_ℝ) c x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ α) c).hasFDerivAt

/-- Gradient of `x ↦ (1 / 2) * quadForm A x` is `matVec A x` for symmetric `A`. -/
theorem hasGradientAt_quadForm [Fintype α] {A : Matrix α α ℝ} (hA : A.IsSymm)
    (x : EuclideanSpace ℝ α) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * quadForm A y) (matVec A x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * quadForm A y)
      ((1 / 2 : ℝ) • (fderivInnerCLM ℝ (x, matVec A x)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ α)).prod (matVecCLM A))) x :=
    ((hasFDerivAt_id x).inner ℝ (matVecCLM A).hasFDerivAt).const_mul (1 / 2 : ℝ)
  convert h1 using 1
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    matVecCLM_apply, fderivInnerCLM_apply, smul_eq_mul]
  have hsym : ⟪x, matVec A h⟫_ℝ = ⟪matVec A x, h⟫_ℝ := by
    rw [inner_matVec_eq_transpose, hA.eq]
  rw [hsym, real_inner_comm h (matVec A x)]
  ring

/-- Gradient of a quadratic-plus-affine function `(1 / 2) * quadForm A y + ⟪b, y⟫ + c`. -/
private theorem gradient_quad_affine [Fintype α] {A : Matrix α α ℝ} (hA : A.IsSymm)
    (b x : EuclideanSpace ℝ α) (c : ℝ) :
    gradient (fun y ↦ (1 / 2 : ℝ) * quadForm A y + ⟪b, y⟫_ℝ + c) x = matVec A x + b := by
  have hg : HasGradientAt (fun y ↦ (1 / 2 : ℝ) * quadForm A y + ⟪b, y⟫_ℝ + c)
      (matVec A x + b) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hq := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_quadForm hA x)
    have hl := hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_inner_const b x)
    have hsum := (hq.add hl).add (hasFDerivAt_const (𝕜 := ℝ) c x)
    convert hsum using 1
    ext y; simp
  exact hg.gradient

end MatrixVector

/-! ### 2. LQ Game Data (`NZDG1`), LQ OCP Data (`OCP1`), and Assumption 4.1 -/

/-- Data defining an `N`-player finite-horizon linear quadratic non-zero sum difference game
(`NZDG1`, Section 4, eq. (28)). -/
structure LQGameData (N K n r : ℕ) (m s : Fin N → ℕ) where
  /-- Initial state `x_0 ∈ ℝ^n`. -/
  x0 : StateVec n
  /-- Admissible `u`-action sets `U_k^i ⊂ ℝ^{m_i}`. -/
  U : Fin K → (i : Fin N) → Set (EuclideanSpace ℝ (Fin (m i)))
  /-- State dynamics matrices `A_k ∈ ℝ^{n × n}`. -/
  A : Fin K → Matrix (Fin n) (Fin n) ℝ
  /-- Joint control input matrices `B_k ∈ ℝ^{n × m}`. -/
  B : Fin K → Matrix (Fin n) (JointIdx m) ℝ
  /-- State constraint matrices `M_k ∈ ℝ^{r × n}`. -/
  M : Fin (K + 1) → Matrix (Fin r) (Fin n) ℝ
  /-- Coupled control constraint matrices `N_k ∈ ℝ^{r × s}`. -/
  Nmat : Fin (K + 1) → Matrix (Fin r) (JointIdx s) ℝ
  /-- Constraint offset vectors `r_k ∈ ℝ^r`. -/
  rVec : Fin (K + 1) → ConCod r
  /-- State quadratic cost matrices `Q_k^i ∈ ℝ^{n × n}`. -/
  Q : Fin (K + 1) → Fin N → Matrix (Fin n) (Fin n) ℝ
  /-- State linear cost vectors `p_k^i ∈ ℝ^n`. -/
  p : Fin (K + 1) → Fin N → StateVec n
  /-- Unconstrained control quadratic cost matrices `R_k^i ∈ ℝ^{m × m}`. -/
  R : Fin K → Fin N → Matrix (JointIdx m) (JointIdx m) ℝ
  /-- Constrained control quadratic cost matrices `D_k^i ∈ ℝ^{s × s}`. -/
  D : Fin (K + 1) → Fin N → Matrix (JointIdx s) (JointIdx s) ℝ
  /-- Constrained control linear cost vectors `d_k^i ∈ ℝ^s`. -/
  d : Fin (K + 1) → Fin N → JointVec s
  /-- State–control cross-term matrices `L_k^i ∈ ℝ^{n × s}`. -/
  L : Fin (K + 1) → Fin N → Matrix (Fin n) (JointIdx s) ℝ
  /-- Symmetry of `Q_k^i`. -/
  Q_symm : ∀ k i, (Q k i).IsSymm
  /-- Symmetry of `R_k^i`. -/
  R_symm : ∀ k i, (R k i).IsSymm
  /-- Symmetry of `D_k^i`. -/
  D_symm : ∀ k i, (D k i).IsSymm

/-- Data defining the quadratic cost parameters of the associated LQ optimal control problem
(`OCP1`, Section 4, eq. (29)). -/
structure LQOCPData (K n : ℕ) {N : ℕ} (m s : Fin N → ℕ) where
  /-- State quadratic cost matrices `Q_k ∈ ℝ^{n × n}`. -/
  Q : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ
  /-- State linear cost vectors `p_k ∈ ℝ^n`. -/
  p : Fin (K + 1) → StateVec n
  /-- Unconstrained control quadratic cost matrices `R_k ∈ ℝ^{m × m}`. -/
  R : Fin K → Matrix (JointIdx m) (JointIdx m) ℝ
  /-- Constrained control quadratic cost matrices `D_k ∈ ℝ^{s × s}`. -/
  D : Fin (K + 1) → Matrix (JointIdx s) (JointIdx s) ℝ
  /-- Constrained control linear cost vectors `d_k ∈ ℝ^s`. -/
  d : Fin (K + 1) → JointVec s
  /-- State–control cross-term matrices `L_k ∈ ℝ^{n × s}`. -/
  L : Fin (K + 1) → Matrix (Fin n) (JointIdx s) ℝ
  /-- Symmetry of `Q_k`. -/
  Q_symm : ∀ k, (Q k).IsSymm
  /-- Symmetry of `R_k`. -/
  R_symm : ∀ k, (R k).IsSymm
  /-- Symmetry of `D_k`. -/
  D_symm : ∀ k, (D k).IsSymm

namespace LQGameData

variable {N K n r : ℕ} {m s : Fin N → ℕ}

/-- Convert `LQGameData` into the general `NZDG` carrier matching eq. (28). -/
noncomputable def toNZDG (G : LQGameData N K n r m s) : NZDG N K n r m s where
  x0 := G.x0
  U := G.U
  f k x u := matVec (G.A k) x + matVec (G.B k) u
  h k x v := matVec (G.M k) x + matVec (G.Nmat k) v + G.rVec k
  g k i x u v :=
    (1 / 2 : ℝ) * quadForm (G.Q k.castSucc i) x + ⟪G.p k.castSucc i, x⟫_ℝ +
    (1 / 2 : ℝ) * quadForm (G.R k i) u +
    (1 / 2 : ℝ) * quadForm (G.D k.castSucc i) v + ⟪G.d k.castSucc i, v⟫_ℝ +
    ⟪x, matVec (G.L k.castSucc i) v⟫_ℝ
  gK i x v :=
    (1 / 2 : ℝ) * quadForm (G.Q (Fin.last K) i) x + ⟪G.p (Fin.last K) i, x⟫_ℝ +
    (1 / 2 : ℝ) * quadForm (G.D (Fin.last K) i) v + ⟪G.d (Fin.last K) i, v⟫_ℝ +
    ⟪x, matVec (G.L (Fin.last K) i) v⟫_ℝ

/-- Initial state of `G.toNZDG`. -/
@[simp] theorem toNZDG_x0 (G : LQGameData N K n r m s) : G.toNZDG.x0 = G.x0 := by rfl

/-- Admissible `u`-action sets of `G.toNZDG`. -/
@[simp] theorem toNZDG_U (G : LQGameData N K n r m s) : G.toNZDG.U = G.U := by rfl

/-- Dynamics of `G.toNZDG`. -/
@[simp] theorem toNZDG_f (G : LQGameData N K n r m s) (k : Fin K) (x : StateVec n)
    (u : JointVec m) : G.toNZDG.f k x u = matVec (G.A k) x + matVec (G.B k) u := by rfl

/-- Constraint map of `G.toNZDG`. -/
@[simp] theorem toNZDG_h (G : LQGameData N K n r m s) (k : Fin (K + 1)) (x : StateVec n)
    (v : JointVec s) :
    G.toNZDG.h k x v = matVec (G.M k) x + matVec (G.Nmat k) v + G.rVec k := by rfl

/-- Stage cost of `G.toNZDG`. -/
@[simp] theorem toNZDG_g (G : LQGameData N K n r m s) (k : Fin K) (i : Fin N) (x : StateVec n)
    (u : JointVec m) (v : JointVec s) :
    G.toNZDG.g k i x u v =
      (1 / 2 : ℝ) * quadForm (G.Q k.castSucc i) x + ⟪G.p k.castSucc i, x⟫_ℝ +
      (1 / 2 : ℝ) * quadForm (G.R k i) u +
      (1 / 2 : ℝ) * quadForm (G.D k.castSucc i) v + ⟪G.d k.castSucc i, v⟫_ℝ +
      ⟪x, matVec (G.L k.castSucc i) v⟫_ℝ := by rfl

/-- Terminal cost of `G.toNZDG`. -/
@[simp] theorem toNZDG_gK (G : LQGameData N K n r m s) (i : Fin N) (x : StateVec n)
    (v : JointVec s) :
    G.toNZDG.gK i x v =
      (1 / 2 : ℝ) * quadForm (G.Q (Fin.last K) i) x + ⟪G.p (Fin.last K) i, x⟫_ℝ +
      (1 / 2 : ℝ) * quadForm (G.D (Fin.last K) i) v + ⟪G.d (Fin.last K) i, v⟫_ℝ +
      ⟪x, matVec (G.L (Fin.last K) i) v⟫_ℝ := by rfl

/-- Standing feasibility assumption for the LQ game (Assumption 4.1, `ass:LQfeasibility`). -/
structure Assumption41 (G : LQGameData N K n r m s) where
  /-- Reachable state sets `X_k` are convex. -/
  convex_reachableStates : ∀ k : Fin (K + 1), Convex ℝ (G.toNZDG.reachableStates k)
  /-- Player `i`'s feasible `v`-action slices are nonempty whenever `v_k^{-i} ≥ 0`. -/
  feasibleV_nonempty : ∀ (k : Fin (K + 1)) (i : Fin N) (x : StateVec n) (v : JointVec s),
    x ∈ G.toNZDG.reachableStates k → (∀ p ≠ i, VecNonneg (playerVec v p)) →
    (G.toNZDG.feasibleVSlice k i x v).Nonempty
  /-- Player `i`'s feasible `v`-action slices are convex. -/
  feasibleV_convex : ∀ (k : Fin (K + 1)) (i : Fin N) (x : StateVec n) (v : JointVec s),
    x ∈ G.toNZDG.reachableStates k → Convex ℝ (G.toNZDG.feasibleVSlice k i x v)
  /-- Player `i`'s feasible `v`-action slices are bounded. -/
  feasibleV_bounded : ∀ (k : Fin (K + 1)) (i : Fin N) (x : StateVec n) (v : JointVec s),
    x ∈ G.toNZDG.reachableStates k → Bornology.IsBounded (G.toNZDG.feasibleVSlice k i x v)

end LQGameData

namespace LQOCPData

variable {K n N : ℕ} {m s : Fin N → ℕ}

/-- Convert `LQOCPData` into `NZDG.PotentialCosts` (eq. (29)), verifying `C^2` regularity. -/
noncomputable def toPotentialCosts (O : LQOCPData K n m s) : NZDG.PotentialCosts K n m s where
  P k x u v :=
    (1 / 2 : ℝ) * quadForm (O.Q k.castSucc) x + ⟪O.p k.castSucc, x⟫_ℝ +
    (1 / 2 : ℝ) * quadForm (O.R k) u +
    (1 / 2 : ℝ) * quadForm (O.D k.castSucc) v + ⟪O.d k.castSucc, v⟫_ℝ +
    ⟪x, matVec (O.L k.castSucc) v⟫_ℝ
  PK x v :=
    (1 / 2 : ℝ) * quadForm (O.Q (Fin.last K)) x + ⟪O.p (Fin.last K), x⟫_ℝ +
    (1 / 2 : ℝ) * quadForm (O.D (Fin.last K)) v + ⟪O.d (Fin.last K), v⟫_ℝ +
    ⟪x, matVec (O.L (Fin.last K)) v⟫_ℝ
  contDiff_P k := by
    have hx : ContDiff ℝ 2 (fun p : (StateVec n × JointVec m) × JointVec s ↦ p.1.1) :=
      contDiff_fst.comp contDiff_fst
    have hu : ContDiff ℝ 2 (fun p : (StateVec n × JointVec m) × JointVec s ↦ p.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hv : ContDiff ℝ 2 (fun p : (StateVec n × JointVec m) × JointVec s ↦ p.2) := contDiff_snd
    exact (((((contDiff_const.mul ((contDiff_quadForm (O.Q k.castSucc)).comp hx)).add
      (contDiff_const.inner ℝ hx)).add
      (contDiff_const.mul ((contDiff_quadForm (O.R k)).comp hu))).add
      (contDiff_const.mul ((contDiff_quadForm (O.D k.castSucc)).comp hv))).add
      (contDiff_const.inner ℝ hv)).add
      (hx.inner ℝ ((contDiff_matVec (O.L k.castSucc)).comp hv))
  contDiff_PK := by
    have hx : ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ p.1) := contDiff_fst
    have hv : ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ p.2) := contDiff_snd
    exact ((((contDiff_const.mul ((contDiff_quadForm (O.Q (Fin.last K))).comp hx)).add
      (contDiff_const.inner ℝ hx)).add
      (contDiff_const.mul ((contDiff_quadForm (O.D (Fin.last K))).comp hv))).add
      (contDiff_const.inner ℝ hv)).add
      (hx.inner ℝ ((contDiff_matVec (O.L (Fin.last K))).comp hv))

/-- Stage potential cost evaluation for `O.toPotentialCosts`. -/
@[simp] theorem toPotentialCosts_P (O : LQOCPData K n m s) (k : Fin K) (x : StateVec n)
    (u : JointVec m) (v : JointVec s) :
    O.toPotentialCosts.P k x u v =
      (1 / 2 : ℝ) * quadForm (O.Q k.castSucc) x + ⟪O.p k.castSucc, x⟫_ℝ +
      (1 / 2 : ℝ) * quadForm (O.R k) u +
      (1 / 2 : ℝ) * quadForm (O.D k.castSucc) v + ⟪O.d k.castSucc, v⟫_ℝ +
      ⟪x, matVec (O.L k.castSucc) v⟫_ℝ := by rfl

/-- Terminal potential cost evaluation for `O.toPotentialCosts`. -/
@[simp] theorem toPotentialCosts_PK (O : LQOCPData K n m s) (x : StateVec n) (v : JointVec s) :
    O.toPotentialCosts.PK x v =
      (1 / 2 : ℝ) * quadForm (O.Q (Fin.last K)) x + ⟪O.p (Fin.last K), x⟫_ℝ +
      (1 / 2 : ℝ) * quadForm (O.D (Fin.last K)) v + ⟪O.d (Fin.last K), v⟫_ℝ +
      ⟪x, matVec (O.L (Fin.last K)) v⟫_ℝ := by rfl

end LQOCPData

/-! ### 3. Theorem 4.2: Parameter Symmetry Conditions and Potential Construction -/

namespace LQGameData

variable {N K n r : ℕ} {m s : Fin N → ℕ}

/-- Parameter symmetry conditions of Theorem 4.2 (eqs. (30a)–(30b), `eq:potcond1`). -/
def SatisfiesPotentialCond (G : LQGameData N K n r m s) : Prop :=
  (∀ (k : Fin K) (i j : Fin N), i ≠ j →
    ∀ (a : Fin (m i)) (b : Fin (m j)), G.R k i ⟨i, a⟩ ⟨j, b⟩ = G.R k j ⟨i, a⟩ ⟨j, b⟩) ∧
  (∀ (k : Fin (K + 1)) (i j : Fin N),
    G.Q k i = G.Q k j ∧ G.p k i = G.p k j ∧ G.L k i = G.L k j) ∧
  (∀ (k : Fin (K + 1)) (i j : Fin N), i ≠ j →
    ∀ (a : Fin (s i)) (b : Fin (s j)), G.D k i ⟨i, a⟩ ⟨j, b⟩ = G.D k j ⟨i, a⟩ ⟨j, b⟩)

/-- Definitional equality for `SatisfiesPotentialCond`. -/
theorem satisfiesPotentialCond_def (G : LQGameData N K n r m s) :
    G.SatisfiesPotentialCond =
      ((∀ (k : Fin K) (i j : Fin N), i ≠ j →
          ∀ (a : Fin (m i)) (b : Fin (m j)), G.R k i ⟨i, a⟩ ⟨j, b⟩ = G.R k j ⟨i, a⟩ ⟨j, b⟩) ∧
        (∀ (k : Fin (K + 1)) (i j : Fin N),
          G.Q k i = G.Q k j ∧ G.p k i = G.p k j ∧ G.L k i = G.L k j) ∧
        (∀ (k : Fin (K + 1)) (i j : Fin N), i ≠ j →
          ∀ (a : Fin (s i)) (b : Fin (s j)), G.D k i ⟨i, a⟩ ⟨j, b⟩ = G.D k j ⟨i, a⟩ ⟨j, b⟩)) := by
  rfl

/-- Potential LQ OCP parameters constructed from `G` under Theorem 4.2 (eqs. (31a)–(31b)). -/
def potentialOCPData [NeZero N] (G : LQGameData N K n r m s)
    (hpot : G.SatisfiesPotentialCond) : LQOCPData K n m s where
  Q k := G.Q k 0
  p k := G.p k 0
  R k := Matrix.of fun p q : JointIdx m ↦ G.R k p.1 p q
  D k := Matrix.of fun p q : JointIdx s ↦ G.D k p.1 p q
  d k := WithLp.toLp 2 (fun p : JointIdx s ↦ G.d k p.1 p)
  L k := G.L k 0
  Q_symm k := G.Q_symm k 0
  R_symm k := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hsym : G.R k j ⟨j, b⟩ ⟨i, a⟩ = G.R k j ⟨i, a⟩ ⟨j, b⟩ := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (G.R_symm k j).eq ⟨i, a⟩) ⟨j, b⟩
    rw [hsym]; by_cases hij : i = j
    · subst hij; rfl
    · exact (hpot.1 k i j hij a b).symm
  D_symm k := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hsym : G.D k j ⟨j, b⟩ ⟨i, a⟩ = G.D k j ⟨i, a⟩ ⟨j, b⟩ := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (G.D_symm k j).eq ⟨i, a⟩) ⟨j, b⟩
    rw [hsym]; by_cases hij : i = j
    · subst hij; rfl
    · exact (hpot.2.2 k i j hij a b).symm

/-- `Q` matrix of `potentialOCPData` matches `G.Q k i`. -/
theorem potentialOCPData_Q [NeZero N] (G : LQGameData N K n r m s)
    (hpot : G.SatisfiesPotentialCond) (k : Fin (K + 1)) (i : Fin N) :
    (G.potentialOCPData hpot).Q k = G.Q k i := (hpot.2.1 k 0 i).1

/-- `p` vector of `potentialOCPData` matches `G.p k i`. -/
theorem potentialOCPData_p [NeZero N] (G : LQGameData N K n r m s)
    (hpot : G.SatisfiesPotentialCond) (k : Fin (K + 1)) (i : Fin N) :
    (G.potentialOCPData hpot).p k = G.p k i := (hpot.2.1 k 0 i).2.1

/-- `L` matrix of `potentialOCPData` matches `G.L k i`. -/
theorem potentialOCPData_L [NeZero N] (G : LQGameData N K n r m s)
    (hpot : G.SatisfiesPotentialCond) (k : Fin (K + 1)) (i : Fin N) :
    (G.potentialOCPData hpot).L k = G.L k i := (hpot.2.1 k 0 i).2.2

/-- Row-block `i` of `R` in `potentialOCPData` matches `G.R k i`. -/
@[simp] theorem potentialOCPData_R [NeZero N] (G : LQGameData N K n r m s)
    (hpot : G.SatisfiesPotentialCond) (k : Fin K) (i : Fin N) (a : Fin (m i)) (q : JointIdx m) :
    (G.potentialOCPData hpot).R k ⟨i, a⟩ q = G.R k i ⟨i, a⟩ q := by rfl

/-- Row-block `i` of `D` in `potentialOCPData` matches `G.D k i`. -/
@[simp] theorem potentialOCPData_D [NeZero N] (G : LQGameData N K n r m s)
    (hpot : G.SatisfiesPotentialCond) (k : Fin (K + 1)) (i : Fin N) (a : Fin (s i))
    (q : JointIdx s) : (G.potentialOCPData hpot).D k ⟨i, a⟩ q = G.D k i ⟨i, a⟩ q := by rfl

/-- Player-`i` block of `d` in `potentialOCPData` matches `G.d k i`. -/
@[simp] theorem potentialOCPData_d [NeZero N] (G : LQGameData N K n r m s)
    (hpot : G.SatisfiesPotentialCond) (k : Fin (K + 1)) (i : Fin N) (a : Fin (s i)) :
    (G.potentialOCPData hpot).d k ⟨i, a⟩ = G.d k i ⟨i, a⟩ := by rfl

end LQGameData

private theorem intervalIntegral_affine_zero_one (a b : ℝ) :
    (∫ z in (0 : ℝ)..1, (z * a + b)) = (1 / 2 : ℝ) * a + b := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * a * t ^ 2 + b * t) (x * a + b) x := fun x _ ↦ by
    have h1 := ((hasDerivAt_const x ((1 / 2 : ℝ) * a)).mul (hasDerivAt_pow 2 x)).add
      ((hasDerivAt_const x b).mul (hasDerivAt_id x))
    exact h1.congr_deriv (by norm_num; ring)
  have hint : IntervalIntegrable (fun z : ℝ ↦ z * a + b) MeasureTheory.volume 0 1 :=
    ((continuous_id.mul continuous_const).add continuous_const).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Straight-line integral recovery of the stage potential function `P_k` (Theorem 4.2,
eqs. (32)–(33)). -/
theorem theorem_4_2_line_integral_stage {N K n : ℕ} {m s : Fin N → ℕ}
    (O : LQOCPData K n m s) (k : Fin K) (ck : ℝ)
    (x : StateVec n) (u : JointVec m) (v : JointVec s) :
    ck + ∫ z in (0 : ℝ)..1,
      (⟪x, matVec (O.Q k.castSucc) (z • x) + O.p k.castSucc +
          matVec (O.L k.castSucc) (z • v)⟫_ℝ +
        ⟪u, matVec (O.R k) (z • u)⟫_ℝ +
        ⟪v, matVec (O.D k.castSucc) (z • v) + O.d k.castSucc +
          matVec (O.L k.castSucc)ᵀ (z • x)⟫_ℝ) =
      ck + O.toPotentialCosts.P k x u v := by
  have hint : ∀ z : ℝ,
      ⟪x, matVec (O.Q k.castSucc) (z • x) + O.p k.castSucc +
          matVec (O.L k.castSucc) (z • v)⟫_ℝ +
        ⟪u, matVec (O.R k) (z • u)⟫_ℝ +
        ⟪v, matVec (O.D k.castSucc) (z • v) + O.d k.castSucc +
          matVec (O.L k.castSucc)ᵀ (z • x)⟫_ℝ =
      z * (quadForm (O.Q k.castSucc) x + quadForm (O.R k) u + quadForm (O.D k.castSucc) v +
          2 * ⟪x, matVec (O.L k.castSucc) v⟫_ℝ) +
        (⟪O.p k.castSucc, x⟫_ℝ + ⟪O.d k.castSucc, v⟫_ℝ) := fun z ↦ by
    simp only [matVec_smul, inner_add_right, inner_smul_right, quadForm_def]
    have hL : ⟪v, matVec (O.L k.castSucc)ᵀ x⟫_ℝ = ⟪x, matVec (O.L k.castSucc) v⟫_ℝ := by
      rw [real_inner_comm, ← inner_matVec_eq_transpose]
    rw [hL, real_inner_comm x (O.p k.castSucc), real_inner_comm v (O.d k.castSucc)]; ring
  simp_rw [hint]; rw [intervalIntegral_affine_zero_one, LQOCPData.toPotentialCosts_P]; ring

/-- Straight-line integral recovery of the terminal potential function `P_K` (Theorem 4.2,
eq. (34)). -/
theorem theorem_4_2_line_integral_term {N K n : ℕ} {m s : Fin N → ℕ}
    (O : LQOCPData K n m s) (cK : ℝ) (x : StateVec n) (v : JointVec s) :
    cK + ∫ z in (0 : ℝ)..1,
      (⟪x, matVec (O.Q (Fin.last K)) (z • x) + O.p (Fin.last K) +
          matVec (O.L (Fin.last K)) (z • v)⟫_ℝ +
        ⟪v, matVec (O.D (Fin.last K)) (z • v) + O.d (Fin.last K) +
          matVec (O.L (Fin.last K))ᵀ (z • x)⟫_ℝ) =
      cK + O.toPotentialCosts.PK x v := by
  have hint : ∀ z : ℝ,
      ⟪x, matVec (O.Q (Fin.last K)) (z • x) + O.p (Fin.last K) +
          matVec (O.L (Fin.last K)) (z • v)⟫_ℝ +
        ⟪v, matVec (O.D (Fin.last K)) (z • v) + O.d (Fin.last K) +
          matVec (O.L (Fin.last K))ᵀ (z • x)⟫_ℝ =
      z * (quadForm (O.Q (Fin.last K)) x + quadForm (O.D (Fin.last K)) v +
          2 * ⟪x, matVec (O.L (Fin.last K)) v⟫_ℝ) +
        (⟪O.p (Fin.last K), x⟫_ℝ + ⟪O.d (Fin.last K), v⟫_ℝ) := fun z ↦ by
    simp only [matVec_smul, inner_add_right, inner_smul_right, quadForm_def]
    have hL : ⟪v, matVec (O.L (Fin.last K))ᵀ x⟫_ℝ = ⟪x, matVec (O.L (Fin.last K)) v⟫_ℝ := by
      rw [real_inner_comm, ← inner_matVec_eq_transpose]
    rw [hL, real_inner_comm x (O.p (Fin.last K)), real_inner_comm v (O.d (Fin.last K))]; ring
  simp_rw [hint]; rw [intervalIntegral_affine_zero_one, LQOCPData.toPotentialCosts_PK]; ring

private theorem quadForm_sub_updatePlayerVec {N : ℕ} {d : Fin N → ℕ}
    {A B : Matrix (JointIdx d) (JointIdx d) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (i : Fin N) (hrow : ∀ (a : Fin (d i)) (q : JointIdx d), A ⟨i, a⟩ q = B ⟨i, a⟩ q)
    (u : JointVec d) (w : EuclideanSpace ℝ (Fin (d i))) :
    quadForm A (updatePlayerVec u i w) - quadForm B (updatePlayerVec u i w) =
      quadForm A u - quadForm B u := by
  have hcol : ∀ (p : JointIdx d) (b : Fin (d i)), A p ⟨i, b⟩ = B p ⟨i, b⟩ := fun p b ↦ by
    have hA' : A p ⟨i, b⟩ = A ⟨i, b⟩ p := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA.eq ⟨i, b⟩) p
    have hB' : B p ⟨i, b⟩ = B ⟨i, b⟩ p := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hB.eq ⟨i, b⟩) p
    rw [hA', hB', hrow b p]
  have hdiff : ∀ z : JointVec d,
      quadForm A z - quadForm B z =
        ∑ p : JointIdx d, ∑ q : JointIdx d, (A p q - B p q) * z q * z p := fun z ↦ by
    simp only [quadForm_def, PiLp.inner_apply, matVec_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hdiff, hdiff]
  refine Finset.sum_congr rfl fun ⟨p₁, p₂⟩ _ ↦ Finset.sum_congr rfl fun ⟨q₁, q₂⟩ _ ↦ ?_
  by_cases hp : p₁ = i
  · subst hp; simp [hrow p₂ ⟨q₁, q₂⟩]
  · by_cases hq : q₁ = i
    · subst hq; simp [hcol ⟨p₁, p₂⟩ q₂]
    · simp [hp, hq]

private theorem inner_sub_updatePlayerVec {N : ℕ} {d : Fin N → ℕ}
    {a b : JointVec d} (i : Fin N) (hblk : ∀ j : Fin (d i), a ⟨i, j⟩ = b ⟨i, j⟩)
    (v : JointVec d) (z : EuclideanSpace ℝ (Fin (d i))) :
    ⟪a, updatePlayerVec v i z⟫_ℝ - ⟪b, updatePlayerVec v i z⟫_ℝ = ⟪a, v⟫_ℝ - ⟪b, v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ⟨p₁, p₂⟩ _ ↦ ?_
  by_cases hp : p₁ = i
  · subst hp; simp [hblk p₂]
  · simp [hp]

/-- **Theorem 4.2** (`th:LQ Restrictions`, eqs. (30)–(31)): under `G.SatisfiesPotentialCond`,
the LQ game `G.toNZDG` is an open-loop potential difference game with potential costs
`(G.potentialOCPData hpot).toPotentialCosts` whose parameters satisfy eq. (31). -/
theorem theorem_4_2_lq_restrictions {N K n r : ℕ} {m s : Fin N → ℕ} [NeZero N]
    (G : LQGameData N K n r m s) (hpot : G.SatisfiesPotentialCond) :
    let O := G.potentialOCPData hpot
    (∀ k i, O.Q k = G.Q k i ∧ O.L k = G.L k i ∧ O.p k = G.p k i ∧
      (∀ a q, O.D k ⟨i, a⟩ q = G.D k i ⟨i, a⟩ q) ∧ (∀ a, O.d k ⟨i, a⟩ = G.d k i ⟨i, a⟩)) ∧
    (∀ k i a q, O.R k ⟨i, a⟩ q = G.R k i ⟨i, a⟩ q) ∧
    G.toNZDG.IsOLPDGWith O.toPotentialCosts ∧
    G.toNZDG.IsOLPDG := by
  dsimp only
  set O := G.potentialOCPData hpot
  have hQ : ∀ k i, O.Q k = G.Q k i := G.potentialOCPData_Q hpot
  have hp : ∀ k i, O.p k = G.p k i := G.potentialOCPData_p hpot
  have hL : ∀ k i, O.L k = G.L k i := G.potentialOCPData_L hpot
  have hR' : ∀ k i a q, O.R k ⟨i, a⟩ q = G.R k i ⟨i, a⟩ q := G.potentialOCPData_R hpot
  have hD' : ∀ k i a q, O.D k ⟨i, a⟩ q = G.D k i ⟨i, a⟩ q := G.potentialOCPData_D hpot
  have hd' : ∀ k i a, O.d k ⟨i, a⟩ = G.d k i ⟨i, a⟩ := G.potentialOCPData_d hpot
  have holpdg : G.toNZDG.IsOLPDGWith O.toPotentialCosts := by
    rw [NZDG.isOLPDGWith_iff]
    intro uStar vStar hopt
    rw [NZDG.isOCPOptimal_iff] at hopt
    rw [NZDG.isOpenLoopNashEquilibrium_iff]
    refine ⟨hopt.1, fun i wi zi hadm ↦ ?_⟩
    have hle := hopt.2 (updateUProfile uStar i wi) (updateVProfile vStar i zi) hadm
    have hstage : ∀ k : Fin K,
        O.toPotentialCosts.P k (G.toNZDG.stateTraj (updateUProfile uStar i wi) k.castSucc)
          (updateUProfile uStar i wi k) (updateVProfile vStar i zi k.castSucc) -
        G.toNZDG.g k i (G.toNZDG.stateTraj (updateUProfile uStar i wi) k.castSucc)
          (updateUProfile uStar i wi k) (updateVProfile vStar i zi k.castSucc) =
        O.toPotentialCosts.P k (G.toNZDG.stateTraj uStar k.castSucc) (uStar k)
          (vStar k.castSucc) -
        G.toNZDG.g k i (G.toNZDG.stateTraj uStar k.castSucc) (uStar k) (vStar k.castSucc) :=
        fun k ↦ by
      simp only [LQOCPData.toPotentialCosts_P, LQGameData.toNZDG_g,
        hQ k.castSucc i, hp k.castSucc i, hL k.castSucc i,
        updateUProfile_apply, updateVProfile_apply]
      have hR := quadForm_sub_updatePlayerVec (O.R_symm k) (G.R_symm k i) i
        (hR' k i) (uStar k) (wi k)
      have hD := quadForm_sub_updatePlayerVec (O.D_symm k.castSucc) (G.D_symm k.castSucc i) i
        (hD' k.castSucc i) (vStar k.castSucc) (zi k.castSucc)
      have hd := inner_sub_updatePlayerVec i (hd' k.castSucc i) (vStar k.castSucc) (zi k.castSucc)
      linarith
    have hterm :
        O.toPotentialCosts.PK (G.toNZDG.stateTraj (updateUProfile uStar i wi) (Fin.last K))
          (updateVProfile vStar i zi (Fin.last K)) -
        G.toNZDG.gK i (G.toNZDG.stateTraj (updateUProfile uStar i wi) (Fin.last K))
          (updateVProfile vStar i zi (Fin.last K)) =
        O.toPotentialCosts.PK (G.toNZDG.stateTraj uStar (Fin.last K)) (vStar (Fin.last K)) -
        G.toNZDG.gK i (G.toNZDG.stateTraj uStar (Fin.last K)) (vStar (Fin.last K)) := by
      simp only [LQOCPData.toPotentialCosts_PK, LQGameData.toNZDG_gK,
        hQ (Fin.last K) i, hp (Fin.last K) i, hL (Fin.last K) i, updateVProfile_apply]
      have hD := quadForm_sub_updatePlayerVec (O.D_symm (Fin.last K)) (G.D_symm (Fin.last K) i) i
        (hD' (Fin.last K) i) (vStar (Fin.last K)) (zi (Fin.last K))
      have hd := inner_sub_updatePlayerVec i (hd' (Fin.last K) i)
        (vStar (Fin.last K)) (zi (Fin.last K))
      linarith
    simp only [NZDG.potentialObj_apply, NZDG.playerObj_apply] at hle ⊢
    have hfin := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ ↦ hstage k
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hfin
    linarith
  exact ⟨fun k i ↦ ⟨hQ k i, hL k i, hp k i, hD' k i, hd' k i⟩,
    hR', holpdg, (NZDG.isOLPDG_iff _).mpr ⟨O.toPotentialCosts, holpdg⟩⟩

/-! ### 4. Section 4.1: LQ KKT System, Affine Co-State Riccati, Remark 4.4, and LCP Reduction -/

section Section41

variable {N K n r : ℕ} {m s : Fin N → ℕ}

/-- Two-point boundary value problem (TPBVP) subsystem of the LQ KKT conditions
(eqs. (35a)–(35d)). -/
def SatisfiesLQTPBVP (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (x : Fin (K + 1) → StateVec n) (u : UProfile K m) (v : VProfile K s)
    (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r) : Prop :=
  (∀ k : Fin K, matVec (O.R k) (u k) + matVec (G.B k)ᵀ (lam k.succ) = 0) ∧
  (x 0 = G.x0 ∧
    ∀ k : Fin K, x k.succ = matVec (G.A k) (x k.castSucc) + matVec (G.B k) (u k)) ∧
  (∀ k : Fin K,
    lam k.castSucc = matVec (O.Q k.castSucc) (x k.castSucc) + O.p k.castSucc +
      matVec (O.L k.castSucc) (v k.castSucc) + matVec (G.A k)ᵀ (lam k.succ) -
      matVec (G.M k.castSucc)ᵀ (mu k.castSucc)) ∧
  (lam (Fin.last K) = matVec (O.Q (Fin.last K)) (x (Fin.last K)) + O.p (Fin.last K) +
    matVec (O.L (Fin.last K)) (v (Fin.last K)) - matVec (G.M (Fin.last K))ᵀ (mu (Fin.last K)))

/-- Definitional equality for `SatisfiesLQTPBVP`. -/
theorem satisfiesLQTPBVP_def (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (x : Fin (K + 1) → StateVec n) (u : UProfile K m) (v : VProfile K s)
    (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r) :
    SatisfiesLQTPBVP G O x u v lam mu =
      ((∀ k : Fin K, matVec (O.R k) (u k) + matVec (G.B k)ᵀ (lam k.succ) = 0) ∧
      (x 0 = G.x0 ∧
        ∀ k : Fin K, x k.succ = matVec (G.A k) (x k.castSucc) + matVec (G.B k) (u k)) ∧
      (∀ k : Fin K,
        lam k.castSucc = matVec (O.Q k.castSucc) (x k.castSucc) + O.p k.castSucc +
          matVec (O.L k.castSucc) (v k.castSucc) + matVec (G.A k)ᵀ (lam k.succ) -
          matVec (G.M k.castSucc)ᵀ (mu k.castSucc)) ∧
      (lam (Fin.last K) = matVec (O.Q (Fin.last K)) (x (Fin.last K)) + O.p (Fin.last K) +
        matVec (O.L (Fin.last K)) (v (Fin.last K)) -
        matVec (G.M (Fin.last K))ᵀ (mu (Fin.last K)))) := by rfl

/-- Full first-order KKT conditions for `OCP1` (eqs. (35a)–(35f)). -/
def SatisfiesLQKKT (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (u : UProfile K m) (v : VProfile K s)
    (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r) : Prop :=
  SatisfiesLQTPBVP G O (G.toNZDG.stateTraj u) u v lam mu ∧
  (∀ k : Fin (K + 1),
    VecComp (matVec (O.D k) (v k) + O.d k + matVec (O.L k)ᵀ (G.toNZDG.stateTraj u k) -
      matVec (G.Nmat k)ᵀ (mu k)) (v k)) ∧
  (∀ k : Fin (K + 1),
    VecComp (matVec (G.M k) (G.toNZDG.stateTraj u k) + matVec (G.Nmat k) (v k) + G.rVec k)
      (mu k))

/-- Definitional equality for `SatisfiesLQKKT`. -/
theorem satisfiesLQKKT_def (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (u : UProfile K m) (v : VProfile K s)
    (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r) :
    SatisfiesLQKKT G O u v lam mu =
      (SatisfiesLQTPBVP G O (G.toNZDG.stateTraj u) u v lam mu ∧
      (∀ k : Fin (K + 1),
        VecComp (matVec (O.D k) (v k) + O.d k + matVec (O.L k)ᵀ (G.toNZDG.stateTraj u k) -
          matVec (G.Nmat k)ᵀ (mu k)) (v k)) ∧
      (∀ k : Fin (K + 1),
        VecComp (matVec (G.M k) (G.toNZDG.stateTraj u k) + matVec (G.Nmat k) (v k) + G.rVec k)
          (mu k))) := by rfl

private theorem gradient_instLagrangian_u (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (k : Fin K) (x : StateVec n) (u : JointVec m) (v : JointVec s) (lamNext : StateVec n)
    (mu : ConCod r) :
    gradient (fun u' ↦ G.toNZDG.instLagrangian O.toPotentialCosts k x u' v lamNext mu) u =
      matVec (O.R k) u + matVec (G.B k)ᵀ lamNext := by
  have hfun : (fun u' ↦ G.toNZDG.instLagrangian O.toPotentialCosts k x u' v lamNext mu) =
      fun u' ↦ (1 / 2 : ℝ) * quadForm (O.R k) u' + ⟪matVec (G.B k)ᵀ lamNext, u'⟫_ℝ +
        ((1 / 2 : ℝ) * quadForm (O.Q k.castSucc) x + ⟪O.p k.castSucc, x⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (O.D k.castSucc) v + ⟪O.d k.castSucc, v⟫_ℝ +
          ⟪x, matVec (O.L k.castSucc) v⟫_ℝ + ⟪lamNext, matVec (G.A k) x⟫_ℝ -
          ⟪mu, matVec (G.M k.castSucc) x + matVec (G.Nmat k.castSucc) v +
            G.rVec k.castSucc⟫_ℝ) := funext fun u' ↦ by
    simp only [NZDG.instLagrangian_apply, LQOCPData.toPotentialCosts_P, LQGameData.toNZDG_f,
      LQGameData.toNZDG_h, inner_add_right, ← inner_matVec_eq_transpose]; ring
  rw [hfun, gradient_quad_affine (O.R_symm k)]

private theorem gradient_instLagrangian_x (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (k : Fin K) (x : StateVec n) (u : JointVec m) (v : JointVec s) (lamNext : StateVec n)
    (mu : ConCod r) :
    gradient (fun x' ↦ G.toNZDG.instLagrangian O.toPotentialCosts k x' u v lamNext mu) x =
      matVec (O.Q k.castSucc) x + O.p k.castSucc + matVec (O.L k.castSucc) v +
        matVec (G.A k)ᵀ lamNext - matVec (G.M k.castSucc)ᵀ mu := by
  have hfun : (fun x' ↦ G.toNZDG.instLagrangian O.toPotentialCosts k x' u v lamNext mu) =
      fun x' ↦ (1 / 2 : ℝ) * quadForm (O.Q k.castSucc) x' +
        ⟪O.p k.castSucc + matVec (O.L k.castSucc) v + matVec (G.A k)ᵀ lamNext -
          matVec (G.M k.castSucc)ᵀ mu, x'⟫_ℝ +
        ((1 / 2 : ℝ) * quadForm (O.R k) u + (1 / 2 : ℝ) * quadForm (O.D k.castSucc) v +
          ⟪O.d k.castSucc, v⟫_ℝ + ⟪lamNext, matVec (G.B k) u⟫_ℝ -
          ⟪mu, matVec (G.Nmat k.castSucc) v + G.rVec k.castSucc⟫_ℝ) := funext fun x' ↦ by
    simp only [NZDG.instLagrangian_apply, LQOCPData.toPotentialCosts_P, LQGameData.toNZDG_f,
      LQGameData.toNZDG_h, inner_add_right, inner_add_left, inner_sub_left,
      ← inner_matVec_eq_transpose, real_inner_comm (matVec (O.L k.castSucc) v) x']; ring
  rw [hfun, gradient_quad_affine (O.Q_symm k.castSucc)]; abel

private theorem gradient_termLagrangian_x (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (x : StateVec n) (v : JointVec s) (mu : ConCod r) :
    gradient (fun x' ↦ G.toNZDG.termLagrangian O.toPotentialCosts x' v mu) x =
      matVec (O.Q (Fin.last K)) x + O.p (Fin.last K) + matVec (O.L (Fin.last K)) v -
        matVec (G.M (Fin.last K))ᵀ mu := by
  have hfun : (fun x' ↦ G.toNZDG.termLagrangian O.toPotentialCosts x' v mu) =
      fun x' ↦ (1 / 2 : ℝ) * quadForm (O.Q (Fin.last K)) x' +
        ⟪O.p (Fin.last K) + matVec (O.L (Fin.last K)) v - matVec (G.M (Fin.last K))ᵀ mu, x'⟫_ℝ +
        ((1 / 2 : ℝ) * quadForm (O.D (Fin.last K)) v + ⟪O.d (Fin.last K), v⟫_ℝ -
          ⟪mu, matVec (G.Nmat (Fin.last K)) v + G.rVec (Fin.last K)⟫_ℝ) := funext fun x' ↦ by
    simp only [NZDG.termLagrangian_apply, LQOCPData.toPotentialCosts_PK, LQGameData.toNZDG_h,
      inner_add_right, inner_add_left, inner_sub_left, ← inner_matVec_eq_transpose,
      real_inner_comm (matVec (O.L (Fin.last K)) v) x']; ring
  rw [hfun, gradient_quad_affine (O.Q_symm (Fin.last K))]; abel

private theorem gradient_instLagrangian_v (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (k : Fin K) (x : StateVec n) (u : JointVec m) (v : JointVec s) (lamNext : StateVec n)
    (mu : ConCod r) :
    gradient (fun v' ↦ G.toNZDG.instLagrangian O.toPotentialCosts k x u v' lamNext mu) v =
      matVec (O.D k.castSucc) v + O.d k.castSucc + matVec (O.L k.castSucc)ᵀ x -
        matVec (G.Nmat k.castSucc)ᵀ mu := by
  have hfun : (fun v' ↦ G.toNZDG.instLagrangian O.toPotentialCosts k x u v' lamNext mu) =
      fun v' ↦ (1 / 2 : ℝ) * quadForm (O.D k.castSucc) v' +
        ⟪O.d k.castSucc + matVec (O.L k.castSucc)ᵀ x - matVec (G.Nmat k.castSucc)ᵀ mu, v'⟫_ℝ +
        ((1 / 2 : ℝ) * quadForm (O.Q k.castSucc) x + ⟪O.p k.castSucc, x⟫_ℝ +
          (1 / 2 : ℝ) * quadForm (O.R k) u + ⟪lamNext, matVec (G.A k) x + matVec (G.B k) u⟫_ℝ -
          ⟪mu, matVec (G.M k.castSucc) x + G.rVec k.castSucc⟫_ℝ) := funext fun v' ↦ by
    simp only [NZDG.instLagrangian_apply, LQOCPData.toPotentialCosts_P, LQGameData.toNZDG_f,
      LQGameData.toNZDG_h, inner_add_right, inner_add_left, inner_sub_left,
      ← inner_matVec_eq_transpose]; ring
  rw [hfun, gradient_quad_affine (O.D_symm k.castSucc)]; abel

private theorem gradient_termLagrangian_v (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (x : StateVec n) (v : JointVec s) (mu : ConCod r) :
    gradient (fun v' ↦ G.toNZDG.termLagrangian O.toPotentialCosts x v' mu) v =
      matVec (O.D (Fin.last K)) v + O.d (Fin.last K) + matVec (O.L (Fin.last K))ᵀ x -
        matVec (G.Nmat (Fin.last K))ᵀ mu := by
  have hfun : (fun v' ↦ G.toNZDG.termLagrangian O.toPotentialCosts x v' mu) =
      fun v' ↦ (1 / 2 : ℝ) * quadForm (O.D (Fin.last K)) v' +
        ⟪O.d (Fin.last K) + matVec (O.L (Fin.last K))ᵀ x -
          matVec (G.Nmat (Fin.last K))ᵀ mu, v'⟫_ℝ +
        ((1 / 2 : ℝ) * quadForm (O.Q (Fin.last K)) x + ⟪O.p (Fin.last K), x⟫_ℝ -
          ⟪mu, matVec (G.M (Fin.last K)) x + G.rVec (Fin.last K)⟫_ℝ) := funext fun v' ↦ by
    simp only [NZDG.termLagrangian_apply, LQOCPData.toPotentialCosts_PK, LQGameData.toNZDG_h,
      inner_add_right, inner_add_left, inner_sub_left, ← inner_matVec_eq_transpose]; ring
  rw [hfun, gradient_quad_affine (O.D_symm (Fin.last K))]; abel

/-- Equivalence between the explicit LQ KKT conditions (eq. (35)) and the abstract
`NZDG.SatisfiesOCPKKT` conditions for `OCP1`. -/
theorem satisfiesLQKKT_iff_satisfiesOCPKKT (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (u : UProfile K m) (v : VProfile K s)
    (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r) :
    SatisfiesLQKKT G O u v lam mu ↔ G.toNZDG.SatisfiesOCPKKT O.toPotentialCosts u v lam mu := by
  rw [satisfiesLQKKT_def, satisfiesLQTPBVP_def, NZDG.satisfiesOCPKKT_def]
  simp_rw [gradient_instLagrangian_u, gradient_instLagrangian_x, gradient_termLagrangian_x,
    gradient_instLagrangian_v, gradient_termLagrangian_v, LQGameData.toNZDG_h]
  constructor
  · rintro ⟨⟨hu, -, hlam, hlamK⟩, hvc, hhc⟩
    exact ⟨hu, hlam, hlamK, hhc, fun k ↦ hvc k.castSucc, hvc (Fin.last K)⟩
  · rintro ⟨hu, hlam, hlamK, hhc, hvc, hvcK⟩
    exact ⟨⟨hu, ⟨G.toNZDG.stateTraj_zero u, fun k ↦ G.toNZDG.stateTraj_succ u k⟩, hlam, hlamK⟩,
      fun k ↦ Fin.lastCases hvcK hvc k, hhc⟩

/-! #### Affine Co-State Riccati System (eqs. (36)–(37)) and Remark 4.4 -/

/-- Auxiliary matrix `S_k = B_k R_k⁻¹ B_kᵀ` appearing in eqs. (36)–(37). -/
noncomputable def Smat (G : LQGameData N K n r m s) (O : LQOCPData K n m s) (k : Fin K) :
    Matrix (Fin n) (Fin n) ℝ :=
  G.B k * (O.R k)⁻¹ * (G.B k)ᵀ

/-- Definitional equality for `Smat`. -/
theorem Smat_def (G : LQGameData N K n r m s) (O : LQOCPData K n m s) (k : Fin K) :
    Smat G O k = G.B k * (O.R k)⁻¹ * (G.B k)ᵀ := by rfl

/-- Solution data for the coupled backward Riccati equations (36a)–(36b) under Assumptions 4.3
and 4.5 (`asm:Affine Co-state`, `asm:Gamma Inv`). -/
structure AffineRiccatiData (G : LQGameData N K n r m s) (O : LQOCPData K n m s) where
  /-- Invertibility of `R_k` for each `k < K`. -/
  R_inv : ∀ k : Fin K, IsUnit (O.R k).det
  /-- Riccati matrices `H_k ∈ ℝ^{n × n}` for `k ≤ K`. -/
  H : Fin (K + 1) → Matrix (Fin n) (Fin n) ℝ
  /-- Auxiliary matrices `Γ_{k+1}^k = I + S_k H_{k+1}` for `k < K`. -/
  Gamma : Fin K → Matrix (Fin n) (Fin n) ℝ
  /-- Defining identity `Γ_{k+1}^k = I + S_k H_{k+1}` (eq. (36a)). -/
  Gamma_eq : ∀ k : Fin K, Gamma k = 1 + Smat G O k * H k.succ
  /-- Invertibility of `Γ_{k+1}^k` (Assumption 4.5). -/
  Gamma_inv : ∀ k : Fin K, IsUnit (Gamma k).det
  /-- Terminal condition `H_K = Q_K`. -/
  H_last : H (Fin.last K) = O.Q (Fin.last K)
  /-- Backward Riccati recursion `H_k = Q_k + A_kᵀ H_{k+1} (Γ_{k+1}^k)⁻¹ A_k` (eq. (36b)). -/
  H_step : ∀ k : Fin K, H k.castSucc = O.Q k.castSucc + (G.A k)ᵀ * H k.succ * (Gamma k)⁻¹ * G.A k

/-- Stage forcing vector `p_k + L_k v_k - M_kᵀ μ_k` appearing in eqs. (36c), (39), (40). -/
def stageRHS (G : LQGameData N K n r m s) (O : LQOCPData K n m s) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) (k : Fin (K + 1)) : StateVec n :=
  O.p k + matVec (O.L k) (v k) - matVec (G.M k)ᵀ (mu k)

/-- Definitional equality for `stageRHS`. -/
theorem stageRHS_def (G : LQGameData N K n r m s) (O : LQOCPData K n m s) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) (k : Fin (K + 1)) :
    stageRHS G O v mu k = O.p k + matVec (O.L k) (v k) - matVec (G.M k)ᵀ (mu k) := by rfl

section Riccati

variable {G : LQGameData N K n r m s} {O : LQOCPData K n m s}

/-- Backward co-state transition matrix `G_{k+1} = A_kᵀ - A_kᵀ H_{k+1} (Γ_{k+1}^k)⁻¹ S_k`. -/
noncomputable def Gmat (D : AffineRiccatiData G O) (k : Fin K) : Matrix (Fin n) (Fin n) ℝ :=
  (G.A k)ᵀ - (G.A k)ᵀ * D.H k.succ * (D.Gamma k)⁻¹ * Smat G O k

/-- Definitional equality for `Gmat`. -/
theorem Gmat_def (D : AffineRiccatiData G O) (k : Fin K) :
    Gmat D k = (G.A k)ᵀ - (G.A k)ᵀ * D.H k.succ * (D.Gamma k)⁻¹ * Smat G O k := by rfl

/-- Closed-loop forward state matrix `Ā_k = (Γ_{k+1}^k)⁻¹ A_k`. -/
noncomputable def Abar (D : AffineRiccatiData G O) (k : Fin K) : Matrix (Fin n) (Fin n) ℝ :=
  (D.Gamma k)⁻¹ * G.A k

/-- Definitional equality for `Abar`. -/
theorem Abar_def (D : AffineRiccatiData G O) (k : Fin K) :
    Abar D k = (D.Gamma k)⁻¹ * G.A k := by rfl

/-- Closed-loop forward forcing matrix `B̄_k = -(Γ_{k+1}^k)⁻¹ S_k`. -/
noncomputable def Bbar (D : AffineRiccatiData G O) (k : Fin K) : Matrix (Fin n) (Fin n) ℝ :=
  -((D.Gamma k)⁻¹ * Smat G O k)

/-- Definitional equality for `Bbar`. -/
theorem Bbar_def (D : AffineRiccatiData G O) (k : Fin K) :
    Bbar D k = -((D.Gamma k)⁻¹ * Smat G O k) := by rfl

private noncomputable def betaSeqAux (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) : (d : ℕ) → d ≤ K → StateVec n
  | 0, _ => stageRHS G O v mu (Fin.last K)
  | d + 1, hd =>
    let k : Fin K := ⟨K - (d + 1), by omega⟩
    stageRHS G O v mu k.castSucc + matVec (Gmat D k) (betaSeqAux D v mu d (by omega))

private theorem betaSeqAux_congr (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) {d₁ d₂ : ℕ} (h : d₁ = d₂) (h₁ : d₁ ≤ K) (h₂ : d₂ ≤ K) :
    betaSeqAux D v mu d₁ h₁ = betaSeqAux D v mu d₂ h₂ := by subst h; rfl

/-- Backward co-state offset sequence `{β_k, k = 0, ..., K}` (eq. (36c)). -/
noncomputable def betaSeq (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) (k : Fin (K + 1)) : StateVec n :=
  betaSeqAux D v mu (K - k.1) (Nat.sub_le K k.1)

/-- Terminal value `β_K = p_K + L_K v_K - M_Kᵀ μ_K`. -/
@[simp] theorem betaSeq_last (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) :
    betaSeq D v mu (Fin.last K) = stageRHS G O v mu (Fin.last K) := by
  simp [betaSeq, betaSeqAux]

/-- Backward recursion step `β_k = stageRHS_k + G_{k+1} β_{k+1}` (eq. (36c)). -/
@[simp] theorem betaSeq_castSucc (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) (k : Fin K) :
    betaSeq D v mu k.castSucc =
      stageRHS G O v mu k.castSucc + matVec (Gmat D k) (betaSeq D v mu k.succ) := by
  have hsub : K - k.castSucc.1 = (K - k.succ.1) + 1 := by simp; omega
  have hle : (K - k.succ.1) + 1 ≤ K := by simp; omega
  rw [betaSeq, betaSeqAux_congr D v mu hsub (Nat.sub_le K k.castSucc.1) hle]
  simp only [betaSeqAux]
  have hk : (⟨K - (K - k.succ.1 + 1), by omega⟩ : Fin K) = k := by ext; simp; omega
  rw [hk]; rfl

/-- Forward state trajectory `{x_k^*, k = 0, ..., K}` defined by eq. (37a). -/
noncomputable def affineStateTraj (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) : Fin (K + 1) → StateVec n :=
  fun k ↦ Nat.rec (motive := fun j ↦ j ≤ K → StateVec n)
    (fun _ ↦ G.x0)
    (fun j ih hj ↦
      let jf : Fin K := ⟨j, Nat.lt_of_succ_le hj⟩
      matVec (Abar D jf) (ih (Nat.le_of_succ_le hj)) +
        matVec (Bbar D jf) (betaSeq D v mu jf.succ))
    k.1 (Nat.le_of_lt_succ k.2)

/-- Initial state of `affineStateTraj` is `G.x0`. -/
@[simp] theorem affineStateTraj_zero (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) : affineStateTraj D v mu 0 = G.x0 := by rfl

/-- One-step forward recursion of `affineStateTraj` (eq. (37a)). -/
@[simp] theorem affineStateTraj_succ (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) (k : Fin K) :
    affineStateTraj D v mu k.succ =
      matVec (Abar D k) (affineStateTraj D v mu k.castSucc) +
        matVec (Bbar D k) (betaSeq D v mu k.succ) := by rfl

/-- Open-loop control profile `{u_k^*, k = 0, ..., K - 1}` defined by eq. (37b). -/
noncomputable def affineControl (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) : UProfile K m :=
  fun k ↦
    -(matVec ((O.R k)⁻¹ * (G.B k)ᵀ)
      (matVec (D.H k.succ) (affineStateTraj D v mu k.succ) + betaSeq D v mu k.succ))

/-- Evaluation of `affineControl` at stage `k` (eq. (37b)). -/
@[simp] theorem affineControl_apply (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) (k : Fin K) :
    affineControl D v mu k =
      -(matVec ((O.R k)⁻¹ * (G.B k)ᵀ)
        (matVec (D.H k.succ) (affineStateTraj D v mu k.succ) + betaSeq D v mu k.succ)) := by rfl

/-- **Remark 4.4 (Existence)**: `(affineStateTraj, affineControl, H x + β)` solves the LQ
two-point boundary value problem (35a)–(35d). -/
theorem remark_4_4_tpbvp_solution (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) :
    SatisfiesLQTPBVP G O (affineStateTraj D v mu) (affineControl D v mu) v
      (fun k ↦ matVec (D.H k) (affineStateTraj D v mu k) + betaSeq D v mu k) mu := by
  rw [satisfiesLQTPBVP_def]
  refine ⟨fun k ↦ ?_, ⟨rfl, fun k ↦ ?_⟩, fun k ↦ ?_, ?_⟩
  · simp only [affineControl_apply, matVec_neg, ← matVec_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv (O.R k) (D.R_inv k), Matrix.one_mul, neg_add_cancel]
  · have hmulG : matVec (D.Gamma k) (affineStateTraj D v mu k.succ) =
        matVec (G.A k) (affineStateTraj D v mu k.castSucc) -
          matVec (Smat G O k) (betaSeq D v mu k.succ) := by
      simp only [affineStateTraj_succ, matVec_add, Abar_def, Bbar_def, neg_matVec, matVec_neg,
        ← matVec_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (D.Gamma k) (D.Gamma_inv k),
        Matrix.one_mul, sub_eq_add_neg]
    rw [D.Gamma_eq k, add_matVec, matVec_one, matVec_mul] at hmulG
    have hBu : matVec (G.B k) (affineControl D v mu k) =
        -(matVec (Smat G O k)
          (matVec (D.H k.succ) (affineStateTraj D v mu k.succ) + betaSeq D v mu k.succ)) := by
      rw [affineControl_apply, matVec_neg, ← matVec_mul, ← Matrix.mul_assoc, Smat_def]
    rw [hBu, matVec_add]
    have h1 := eq_sub_of_add_eq hmulG
    calc affineStateTraj D v mu k.succ
        = matVec (G.A k) (affineStateTraj D v mu k.castSucc) -
            matVec (Smat G O k) (betaSeq D v mu k.succ) -
            matVec (Smat G O k) (matVec (D.H k.succ) (affineStateTraj D v mu k.succ)) := h1
      _ = matVec (G.A k) (affineStateTraj D v mu k.castSucc) +
            -(matVec (Smat G O k) (matVec (D.H k.succ) (affineStateTraj D v mu k.succ)) +
              matVec (Smat G O k) (betaSeq D v mu k.succ)) := by abel
  · simp only [D.H_step k, add_matVec, betaSeq_castSucc, stageRHS_def, Gmat_def, sub_matVec,
      affineStateTraj_succ, matVec_add, Abar_def, Bbar_def, neg_matVec, matVec_neg,
      ← matVec_mul, Matrix.mul_assoc]
    abel
  · rw [D.H_last, betaSeq_last, stageRHS_def]; abel

/-- State trajectory of `affineControl D v mu` coincides with `affineStateTraj D v mu`. -/
theorem stateTraj_affineControl (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) :
    G.toNZDG.stateTraj (affineControl D v mu) = affineStateTraj D v mu := by
  have hsol := remark_4_4_tpbvp_solution D v mu
  rw [satisfiesLQTPBVP_def] at hsol
  rcases hsol with ⟨-, ⟨hx0, hxstep⟩, -, -⟩
  funext k
  refine Fin.induction (by simp [hx0]) (fun j ih ↦ ?_) k
  rw [NZDG.stateTraj_succ, LQGameData.toNZDG_f, ih, hxstep j]

/-- **Remark 4.4 (Uniqueness)** (`rem:unique`): under `AffineRiccatiData D`, the LQ two-point
boundary value problem (35a)–(35d) has a unique solution `(x, u, λ)`, equal to
`(affineStateTraj D v mu, affineControl D v mu, fun k ↦ H_k x_k + β_k)`. -/
theorem remark_4_4_tpbvp_unique (D : AffineRiccatiData G O)
    {x : Fin (K + 1) → StateVec n} {u : UProfile K m} {v : VProfile K s}
    {lam : Fin (K + 1) → StateVec n} {mu : Fin (K + 1) → ConCod r}
    (htpbvp : SatisfiesLQTPBVP G O x u v lam mu) :
    x = affineStateTraj D v mu ∧
    u = affineControl D v mu ∧
    lam = fun k ↦ matVec (D.H k) (x k) + betaSeq D v mu k := by
  rw [satisfiesLQTPBVP_def] at htpbvp
  rcases htpbvp with ⟨hu_eq, ⟨hx0, hxstep⟩, hlam_step, hlam_last⟩
  let lamBar : Fin (K + 1) → StateVec n :=
    fun k ↦ lam k - (matVec (D.H k) (x k) + betaSeq D v mu k)
  have hu_sol : ∀ k : Fin K, u k = -(matVec ((O.R k)⁻¹ * (G.B k)ᵀ) (lam k.succ)) := fun k ↦ by
    have h1 := congrArg (matVec (O.R k)⁻¹) (eq_neg_of_add_eq_zero_left (hu_eq k))
    simpa only [← matVec_mul, Matrix.nonsing_inv_mul (O.R k) (D.R_inv k), matVec_one,
      matVec_neg] using h1
  have hx_decoupled : ∀ k : Fin K,
      x k.succ = matVec (Abar D k) (x k.castSucc) +
        matVec (Bbar D k) (lamBar k.succ) +
        matVec (Bbar D k) (betaSeq D v mu k.succ) := fun k ↦ by
    have hlam_decomp : lam k.succ =
        lamBar k.succ + matVec (D.H k.succ) (x k.succ) + betaSeq D v mu k.succ := by
      simp only [lamBar]; abel
    have hx := hxstep k
    rw [hu_sol k, matVec_neg, ← matVec_mul, ← Matrix.mul_assoc, ← Smat_def,
      hlam_decomp, matVec_add, matVec_add] at hx
    have h1 : matVec (D.Gamma k) (x k.succ) =
        matVec (G.A k) (x k.castSucc) - matVec (Smat G O k) (lamBar k.succ) -
          matVec (Smat G O k) (betaSeq D v mu k.succ) := by
      rw [D.Gamma_eq k, add_matVec, matVec_one, matVec_mul]
      calc x k.succ + matVec (Smat G O k) (matVec (D.H k.succ) (x k.succ))
          = (matVec (G.A k) (x k.castSucc) +
              -(matVec (Smat G O k) (lamBar k.succ) +
                matVec (Smat G O k) (matVec (D.H k.succ) (x k.succ)) +
                matVec (Smat G O k) (betaSeq D v mu k.succ))) +
              matVec (Smat G O k) (matVec (D.H k.succ) (x k.succ)) := by rw [← hx]
        _ = matVec (G.A k) (x k.castSucc) - matVec (Smat G O k) (lamBar k.succ) -
              matVec (Smat G O k) (betaSeq D v mu k.succ) := by abel
    have h2 := congrArg (matVec (D.Gamma k)⁻¹) h1
    simp only [← matVec_mul, Matrix.nonsing_inv_mul (D.Gamma k) (D.Gamma_inv k), matVec_one,
      matVec_sub] at h2
    simp only [h2, Abar_def, Bbar_def, neg_matVec]; abel
  have hlamBar_step : ∀ k : Fin K, lamBar k.castSucc = matVec (Gmat D k) (lamBar k.succ) :=
      fun k ↦ by
    have hlam_decomp : lam k.succ =
        lamBar k.succ + matVec (D.H k.succ) (x k.succ) + betaSeq D v mu k.succ := by
      simp only [lamBar]; abel
    change lam k.castSucc -
      (matVec (D.H k.castSucc) (x k.castSucc) + betaSeq D v mu k.castSucc) = _
    simp only [hlam_step k, D.H_step k, add_matVec, betaSeq_castSucc, stageRHS_def, Gmat_def,
      sub_matVec, hlam_decomp, hx_decoupled k, matVec_add, Abar_def, Bbar_def, neg_matVec,
      matVec_neg, ← matVec_mul, Matrix.mul_assoc]
    abel
  have hlamBar_zero : ∀ k : Fin (K + 1), lamBar k = 0 := by
    have hind : ∀ (d : ℕ) (k : Fin (K + 1)), K - k.1 = d → lamBar k = 0 := by
      intro d
      induction d with
      | zero =>
        intro k hk
        have hkeq : k = Fin.last K := by ext; simp; omega
        rw [hkeq]; simp only [lamBar, hlam_last, D.H_last, betaSeq_last, stageRHS_def]; abel
      | succ d ih =>
        intro k hk
        let kf : Fin K := ⟨k.1, by omega⟩
        have hkeq : k = kf.castSucc := by ext; rfl
        rw [hkeq, hlamBar_step kf, ih kf.succ (by simp [kf]; omega), matVec_zero]
    exact fun k ↦ hind (K - k.1) k rfl
  have hlam_eq : lam = fun k ↦ matVec (D.H k) (x k) + betaSeq D v mu k :=
    funext fun k ↦ sub_eq_zero.mp (hlamBar_zero k)
  have hx_eq : x = affineStateTraj D v mu := funext fun k ↦ by
    refine Fin.induction (by simpa using hx0) (fun j ih ↦ ?_) k
    rw [hx_decoupled j, hlamBar_zero j.succ, matVec_zero, add_zero, ih, affineStateTraj_succ]
  exact ⟨hx_eq, funext fun k ↦ by rw [hu_sol k, hlam_eq, hx_eq, affineControl_apply], hlam_eq⟩

/-! #### Transition Matrices `ψ` and `φ` (eqs. (39)–(40)) -/

private noncomputable def psiMatAux (D : AffineRiccatiData G O) (τ : Fin (K + 1)) :
    (d : ℕ) → d ≤ τ.1 → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 1
  | d + 1, hd => Gmat D ⟨τ.1 - (d + 1), by omega⟩ * psiMatAux D τ d (by omega)

private theorem psiMatAux_congr (D : AffineRiccatiData G O) (τ : Fin (K + 1))
    {d₁ d₂ : ℕ} (h : d₁ = d₂) (h₁ : d₁ ≤ τ.1) (h₂ : d₂ ≤ τ.1) :
    psiMatAux D τ d₁ h₁ = psiMatAux D τ d₂ h₂ := by subst h; rfl

/-- Backward transition matrix `ψ(k, τ) = G_{k+1} ⋯ G_τ` for `k ≤ τ`, `I` for `k = τ`,
and `0` for `τ < k` (eq. (39)). -/
noncomputable def psiMat (D : AffineRiccatiData G O) (k τ : Fin (K + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  if k ≤ τ then psiMatAux D τ (τ.1 - k.1) (Nat.sub_le τ.1 k.1) else 0

/-- Diagonal value `ψ(k, k) = I`. -/
@[simp] theorem psiMat_self (D : AffineRiccatiData G O) (k : Fin (K + 1)) : psiMat D k k = 1 := by
  simp only [psiMat, le_rfl, ↓reduceIte]
  exact (psiMatAux_congr D k (Nat.sub_self k.1) _ (Nat.zero_le _)).trans rfl

/-- `ψ(k, τ) = 0` when `τ < k`. -/
theorem psiMat_of_lt (D : AffineRiccatiData G O) {k τ : Fin (K + 1)} (h : τ < k) :
    psiMat D k τ = 0 := by simp [psiMat, not_le.mpr h]

/-- Backward step `ψ(j, τ) = G_{j+1} ψ(j + 1, τ)` for `j + 1 ≤ τ`. -/
theorem psiMat_castSucc (D : AffineRiccatiData G O) {j : Fin K} {τ : Fin (K + 1)}
    (h : j.succ ≤ τ) : psiMat D j.castSucc τ = Gmat D j * psiMat D j.succ τ := by
  have hcast : j.castSucc ≤ τ := le_trans (Fin.castSucc_le_succ j) h
  have hjs : j.succ.1 = j.1 + 1 := Fin.val_succ j
  have hjc : j.castSucc.1 = j.1 := Fin.val_castSucc j
  have hval : j.1 + 1 ≤ τ.1 := h
  have hτ : τ.1 ≤ K := Nat.le_of_lt_succ τ.2
  simp only [psiMat, hcast, h, ↓reduceIte]
  have hsub : τ.1 - j.castSucc.1 = (τ.1 - j.succ.1) + 1 := by omega
  have hle : (τ.1 - j.succ.1) + 1 ≤ τ.1 := by omega
  rw [psiMatAux_congr D τ hsub (Nat.sub_le τ.1 j.castSucc.1) hle]
  simp only [psiMatAux]
  have hj : (⟨τ.1 - (τ.1 - j.succ.1 + 1), by omega⟩ : Fin K) = j := by ext; simp; omega
  rw [hj]

/-- Explicit representation of `β_k` via the backward transition matrix `ψ` (eq. (39)). -/
theorem betaSeq_eq_sum_psi (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) (k : Fin (K + 1)) :
    betaSeq D v mu k = ∑ τ ∈ Finset.Ici k, matVec (psiMat D k τ) (stageRHS G O v mu τ) := by
  have hind : ∀ (d : ℕ) (k : Fin (K + 1)), K - k.1 = d →
      betaSeq D v mu k = ∑ τ ∈ Finset.Ici k, matVec (psiMat D k τ) (stageRHS G O v mu τ) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hkeq : k = Fin.last K := by ext; simp; omega
      subst hkeq
      have hici : Finset.Ici (Fin.last K) = {Fin.last K} := by
        ext τ; simp only [Finset.mem_Ici, Finset.mem_singleton]
        exact ⟨fun h ↦ le_antisymm (Fin.le_last τ) h, fun h ↦ h ▸ le_rfl⟩
      rw [hici, Finset.sum_singleton, psiMat_self, matVec_one, betaSeq_last]
    | succ d ih =>
      intro k hk
      let j : Fin K := ⟨k.1, by omega⟩
      have hkeq : k = j.castSucc := by ext; rfl
      rw [hkeq, betaSeq_castSucc, ih j.succ (by simp [j]; omega), matVec_sum]
      have hici : Finset.Ici j.castSucc = insert j.castSucc (Finset.Ici j.succ) := by
        ext τ; simp only [Finset.mem_Ici, Finset.mem_insert]
        constructor
        · intro h
          rcases eq_or_lt_of_le h with rfl | hlt
          · exact Or.inl rfl
          · right; change j.1 + 1 ≤ τ.1; have : j.1 < τ.1 := hlt; omega
        · rintro (rfl | hge)
          · exact le_rfl
          · exact le_trans (Fin.castSucc_le_succ j) hge
      have hnotmem : j.castSucc ∉ Finset.Ici j.succ := by
        simp only [Finset.mem_Ici, not_le]; exact Fin.castSucc_lt_succ
      rw [hici, Finset.sum_insert hnotmem, psiMat_self, matVec_one]
      congr 1
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [← matVec_mul, psiMat_castSucc D (Finset.mem_Ici.mp hτ)]
  exact hind (K - k.1) k rfl

private noncomputable def phiMatAux (D : AffineRiccatiData G O) (ρ : Fin (K + 1)) :
    (d : ℕ) → ρ.1 + d ≤ K → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 1
  | d + 1, hd => Abar D ⟨ρ.1 + d, by omega⟩ * phiMatAux D ρ d (by omega)

private theorem phiMatAux_congr (D : AffineRiccatiData G O) (ρ : Fin (K + 1))
    {d₁ d₂ : ℕ} (h : d₁ = d₂) (h₁ : ρ.1 + d₁ ≤ K) (h₂ : ρ.1 + d₂ ≤ K) :
    phiMatAux D ρ d₁ h₁ = phiMatAux D ρ d₂ h₂ := by subst h; rfl

/-- Forward transition matrix `φ(ρ, k) = Ā_{k-1} ⋯ Ā_ρ` for `ρ ≤ k`, `I` for `ρ = k`,
and `0` for `k < ρ` (eq. (40)). -/
noncomputable def phiMat (D : AffineRiccatiData G O) (ρ k : Fin (K + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  if h : ρ ≤ k then phiMatAux D ρ (k.1 - ρ.1) (by omega) else 0

/-- Diagonal value `φ(k, k) = I`. -/
@[simp] theorem phiMat_self (D : AffineRiccatiData G O) (k : Fin (K + 1)) : phiMat D k k = 1 := by
  simp only [phiMat, le_rfl, ↓reduceDIte]
  exact (phiMatAux_congr D k (Nat.sub_self k.1) _ (by omega)).trans rfl

/-- `φ(ρ, k) = 0` when `k < ρ`. -/
theorem phiMat_of_lt (D : AffineRiccatiData G O) {ρ k : Fin (K + 1)} (h : k < ρ) :
    phiMat D ρ k = 0 := by simp [phiMat, not_le.mpr h]

/-- Forward step `φ(ρ, j + 1) = Ā_j φ(ρ, j)` for `ρ ≤ j`. -/
theorem phiMat_succ (D : AffineRiccatiData G O) {ρ : Fin (K + 1)} {j : Fin K}
    (h : ρ ≤ j.castSucc) : phiMat D ρ j.succ = Abar D j * phiMat D ρ j.castSucc := by
  have hsucc : ρ ≤ j.succ := le_trans h (Fin.castSucc_le_succ j)
  have hval : ρ.1 ≤ j.1 := h
  simp only [phiMat, hsucc, h, ↓reduceDIte]
  have hsub : j.succ.1 - ρ.1 = (j.castSucc.1 - ρ.1) + 1 := by simp; omega
  have hle : ρ.1 + ((j.castSucc.1 - ρ.1) + 1) ≤ K := by simp; omega
  rw [phiMatAux_congr D ρ hsub (by omega) hle]
  simp only [phiMatAux]
  have hj : (⟨ρ.1 + (j.castSucc.1 - ρ.1), by omega⟩ : Fin K) = j := by ext; simp; omega
  rw [hj]

/-- Block `[Φ₁]_{k, τ} = ∑_{ρ ≤ min(k, τ)} φ(ρ + 1, k + 1) B̄_ρ ψ(ρ + 1, τ + 1)` (eq. (41)). -/
noncomputable def phi1Block (D : AffineRiccatiData G O) (k τ : Fin K) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ ρ ∈ Finset.Iic (min k τ), phiMat D ρ.succ k.succ * Bbar D ρ * psiMat D ρ.succ τ.succ

/-- Definitional equality for `phi1Block`. -/
theorem phi1Block_def (D : AffineRiccatiData G O) (k τ : Fin K) :
    phi1Block D k τ =
      ∑ ρ ∈ Finset.Iic (min k τ), phiMat D ρ.succ k.succ * Bbar D ρ * psiMat D ρ.succ τ.succ := by
  rfl

private theorem affineStateTraj_eq_sum_beta (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) (k : Fin (K + 1)) :
    affineStateTraj D v mu k =
      matVec (phiMat D 0 k) G.x0 +
        ∑ ρ : Fin K, matVec (phiMat D ρ.succ k * Bbar D ρ) (betaSeq D v mu ρ.succ) := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) k
  · have hzero : ∀ ρ : Fin K, phiMat D ρ.succ 0 = 0 := fun ρ ↦ phiMat_of_lt D (Fin.succ_pos ρ)
    simp [hzero]
  · rw [affineStateTraj_succ, ih, matVec_add, ← matVec_mul,
      ← phiMat_succ D (Fin.zero_le j.castSucc), matVec_sum, add_assoc]
    congr 1
    have hsplit :
        ∑ ρ : Fin K, matVec (phiMat D ρ.succ j.succ * Bbar D ρ) (betaSeq D v mu ρ.succ) =
          matVec (Bbar D j) (betaSeq D v mu j.succ) +
          ∑ ρ ∈ Finset.univ.erase j,
            matVec (phiMat D ρ.succ j.succ * Bbar D ρ) (betaSeq D v mu ρ.succ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), phiMat_self, Matrix.one_mul]
    rw [hsplit, add_comm (matVec (Bbar D j) (betaSeq D v mu j.succ))]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      phiMat_of_lt D Fin.castSucc_lt_succ, Matrix.zero_mul, zero_matVec, matVec_zero, zero_add]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hne : ρ ≠ j := (Finset.mem_erase.mp hρ).1
    rw [← matVec_mul, ← Matrix.mul_assoc]
    by_cases hle : ρ.succ ≤ j.castSucc
    · rw [phiMat_succ D hle]
    · have hgt1 : j.castSucc < ρ.succ := not_le.mp hle
      have hgt2 : j.succ < ρ.succ := by
        have h1 : j.1 < ρ.1 + 1 := hgt1
        have h2 : ρ.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
        change j.1 + 1 < ρ.1 + 1; omega
      rw [phiMat_of_lt D hgt1, phiMat_of_lt D hgt2, Matrix.mul_zero, Matrix.zero_mul]

/-- Explicit forward state trajectory formula in terms of `φ`, `ψ`, and `stageRHS` (eq. (40)). -/
theorem affineStateTraj_eq_sum_phi (D : AffineRiccatiData G O) (v : VProfile K s)
    (mu : Fin (K + 1) → ConCod r) (k : Fin K) :
    affineStateTraj D v mu k.succ =
      matVec (phiMat D 0 k.succ) G.x0 +
        ∑ τ : Fin K, matVec (phi1Block D k τ) (stageRHS G O v mu τ.succ) := by
  rw [affineStateTraj_eq_sum_beta]
  congr 1
  have hbeta : ∀ ρ : Fin K,
      betaSeq D v mu ρ.succ =
        ∑ τ : Fin K, matVec (psiMat D ρ.succ τ.succ) (stageRHS G O v mu τ.succ) := fun ρ ↦ by
    rw [betaSeq_eq_sum_psi]
    have himg : Finset.Ici ρ.succ = (Finset.Ici ρ).map ⟨Fin.succ, Fin.succ_injective K⟩ := by
      ext τ; simp only [Finset.mem_Ici, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro h
        have h1 : ρ.1 + 1 ≤ τ.1 := h
        refine ⟨⟨τ.1 - 1, by omega⟩, ?_, by ext; simp; omega⟩
        change ρ.1 ≤ τ.1 - 1; omega
      · rintro ⟨t, ht, rfl⟩; exact Fin.succ_le_succ_iff.mpr ht
    rw [himg, Finset.sum_map]
    refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ ↦ ?_
    have hlt : τ.succ < ρ.succ := Fin.succ_lt_succ_iff.mpr (not_le.mp (by simpa using hτ))
    dsimp only [Function.Embedding.coeFn_mk]
    rw [psiMat_of_lt D hlt, zero_matVec]
  simp_rw [hbeta, matVec_sum, ← matVec_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [phi1Block_def, sum_matVec]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ ↦ ?_
  simp only [Finset.mem_Iic, le_min_iff, not_and_or, not_le] at hρ
  rcases hρ with hgt | hgt
  · rw [phiMat_of_lt D (Fin.succ_lt_succ_iff.mpr hgt), Matrix.zero_mul,
      Matrix.zero_mul, zero_matVec]
  · rw [psiMat_of_lt D (Fin.succ_lt_succ_iff.mpr hgt), Matrix.mul_zero, zero_matVec]

end Riccati

/-! #### Parametric LCP `pLCP(x_k)` and Large-Scale `LCP(x_0)` (eqs. (42)–(44)) -/

/-- Stage LCP index type `JointIdx s ⊕ Fin r` for `(v_k, μ_k)`. -/
public abbrev StageLCPIdx {N : ℕ} (s : Fin N → ℕ) (r : ℕ) := JointIdx s ⊕ Fin r

/-- Stacked LCP index type `Fin K × StageLCPIdx s r` for stages `k = 1, ..., K`. -/
public abbrev StackedLCPIdx (K : ℕ) {N : ℕ} (s : Fin N → ℕ) (r : ℕ) := Fin K × StageLCPIdx s r

/-- Pack `(v_k, μ_k)` into a stage LCP vector `StageLCPIdx s r → ℝ`. -/
def packStageLCP (v : JointVec s) (mu : ConCod r) : StageLCPIdx s r → ℝ :=
  Sum.elim v.ofLp mu.ofLp

/-- Evaluation of `packStageLCP` on `v`-coordinates. -/
@[simp] theorem packStageLCP_inl (v : JointVec s) (mu : ConCod r) (p : JointIdx s) :
    packStageLCP v mu (Sum.inl p) = v p := by rfl

/-- Evaluation of `packStageLCP` on `μ`-coordinates. -/
@[simp] theorem packStageLCP_inr (v : JointVec s) (mu : ConCod r) (q : Fin r) :
    packStageLCP v mu (Sum.inr q) = mu q := by rfl

/-- Pack `{(v_k, μ_k), k = 1, ..., K}` into the stacked LCP vector `y_K` (eq. (43)). -/
def packStackedLCP (v : VProfile K s) (mu : Fin (K + 1) → ConCod r) : StackedLCPIdx K s r → ℝ :=
  fun ⟨k, idx⟩ ↦ packStageLCP (v k.succ) (mu k.succ) idx

/-- Evaluation of `packStackedLCP`. -/
@[simp] theorem packStackedLCP_apply (v : VProfile K s) (mu : Fin (K + 1) → ConCod r)
    (k : Fin K) (idx : StageLCPIdx s r) :
    packStackedLCP v mu ⟨k, idx⟩ = packStageLCP (v k.succ) (mu k.succ) idx := by rfl

/-- Stage matrix `[D_k, -N_kᵀ; N_k, 0]` of `pLCP(x_k)` (eq. (42)). -/
def pLCPMat (G : LQGameData N K n r m s) (O : LQOCPData K n m s) (k : Fin (K + 1)) :
    Matrix (StageLCPIdx s r) (StageLCPIdx s r) ℝ :=
  Matrix.fromBlocks (O.D k) (-(G.Nmat k)ᵀ) (G.Nmat k) 0

/-- Definitional equality for `pLCPMat`. -/
theorem pLCPMat_def (G : LQGameData N K n r m s) (O : LQOCPData K n m s) (k : Fin (K + 1)) :
    pLCPMat G O k = Matrix.fromBlocks (O.D k) (-(G.Nmat k)ᵀ) (G.Nmat k) 0 := by rfl

/-- Stage state-coupling matrix `[L_kᵀ; M_k]` (block of `q̃` in eq. (43)). -/
def qTildeBlock (G : LQGameData N K n r m s) (O : LQOCPData K n m s) (k : Fin (K + 1)) :
    Matrix (StageLCPIdx s r) (Fin n) ℝ :=
  Matrix.of fun idx j ↦ match idx with | Sum.inl p => (O.L k)ᵀ p j | Sum.inr q => G.M k q j

/-- Stage offset vector `[d_k; r_k]` (block of `s̃` in eq. (43)). -/
def sTildeVec (G : LQGameData N K n r m s) (O : LQOCPData K n m s) (k : Fin (K + 1)) :
    StageLCPIdx s r → ℝ :=
  Sum.elim (O.d k).ofLp (G.rVec k).ofLp

/-- Stage affine vector `[L_kᵀ; M_k] x_k + [d_k; r_k]` of `pLCP(x_k)` (eq. (42)). -/
def pLCPVec (G : LQGameData N K n r m s) (O : LQOCPData K n m s) (k : Fin (K + 1))
    (x : StateVec n) : StageLCPIdx s r → ℝ :=
  qTildeBlock G O k *ᵥ x.ofLp + sTildeVec G O k

/-- Definitional equality for `pLCPVec`. -/
theorem pLCPVec_def (G : LQGameData N K n r m s) (O : LQOCPData K n m s) (k : Fin (K + 1))
    (x : StateVec n) : pLCPVec G O k x = qTildeBlock G O k *ᵥ x.ofLp + sTildeVec G O k := by rfl

/-- Stage forcing matrix `[L_k, -M_kᵀ]` coupling `(v_k, μ_k)` into `stageRHS`. -/
def stageRHSMat (G : LQGameData N K n r m s) (O : LQOCPData K n m s) (k : Fin (K + 1)) :
    Matrix (Fin n) (StageLCPIdx s r) ℝ :=
  Matrix.of fun i idx ↦ match idx with | Sum.inl p => O.L k i p | Sum.inr q => -(G.M k)ᵀ i q

/-- Block `[Φ₂]_{k, τ} = [Φ₁]_{k, τ} [L_{τ+1}, -M_{τ+1}ᵀ]` (eq. (41)). -/
noncomputable def phi2Block {G : LQGameData N K n r m s} {O : LQOCPData K n m s}
    (D : AffineRiccatiData G O) (k τ : Fin K) : Matrix (Fin n) (StageLCPIdx s r) ℝ :=
  phi1Block D k τ * stageRHSMat G O τ.succ

/-- Large-scale LCP matrix `M = M̃ + q̃ Φ₂` of `LCP(x_0)` (eq. (44)). -/
noncomputable def lcpMat {G : LQGameData N K n r m s} {O : LQOCPData K n m s}
    (D : AffineRiccatiData G O) : Matrix (StackedLCPIdx K s r) (StackedLCPIdx K s r) ℝ :=
  Matrix.of fun ⟨k, idx₁⟩ ⟨τ, idx₂⟩ ↦
    (if k = τ then pLCPMat G O k.succ idx₁ idx₂ else 0) +
      (qTildeBlock G O k.succ * phi2Block D k τ) idx₁ idx₂

/-- Large-scale LCP vector `q = q̃(Φ₀ x₀ + Φ₁ p_K) + s̃` of `LCP(x_0)` (eq. (44)). -/
noncomputable def lcpVec {G : LQGameData N K n r m s} {O : LQOCPData K n m s}
    (D : AffineRiccatiData G O) : StackedLCPIdx K s r → ℝ :=
  fun ⟨k, idx⟩ ↦
    (qTildeBlock G O k.succ *ᵥ
      (matVec (phiMat D 0 k.succ) G.x0 +
        ∑ τ : Fin K, matVec (phi1Block D k τ) (O.p τ.succ)).ofLp) idx +
      sTildeVec G O k.succ idx

private theorem stageRHS_eq_add_stageRHSMat (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (v : VProfile K s) (mu : Fin (K + 1) → ConCod r) (k : Fin (K + 1)) :
    (stageRHS G O v mu k).ofLp =
      (O.p k).ofLp + stageRHSMat G O k *ᵥ packStageLCP (v k) (mu k) := by
  ext i
  simp only [stageRHS_def, WithLp.ofLp_add, WithLp.ofLp_sub, Pi.add_apply, Pi.sub_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stageRHSMat, Matrix.of_apply,
    packStageLCP_inl, packStageLCP_inr, neg_mul, Finset.sum_neg_distrib, matVec_apply]
  ring

private theorem pLCP_eval_inl (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (k : Fin (K + 1)) (x : StateVec n) (v : JointVec s) (mu : ConCod r) (p : JointIdx s) :
    (pLCPMat G O k *ᵥ packStageLCP v mu + pLCPVec G O k x) (Sum.inl p) =
      (matVec (O.D k) v + O.d k + matVec (O.L k)ᵀ x - matVec (G.Nmat k)ᵀ mu) p := by
  simp only [Pi.add_apply, pLCPMat_def, pLCPVec_def, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    packStageLCP_inl, packStageLCP_inr, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib,
    qTildeBlock, Matrix.of_apply, sTildeVec, Sum.elim_inl, PiLp.add_apply, PiLp.sub_apply,
    matVec_apply]
  ring

private theorem pLCP_eval_inr (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (k : Fin (K + 1)) (x : StateVec n) (v : JointVec s) (mu : ConCod r) (q : Fin r) :
    (pLCPMat G O k *ᵥ packStageLCP v mu + pLCPVec G O k x) (Sum.inr q) =
      (matVec (G.M k) x + matVec (G.Nmat k) v + G.rVec k) q := by
  simp only [Pi.add_apply, pLCPMat_def, pLCPVec_def, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    packStageLCP_inl, packStageLCP_inr, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, qTildeBlock, Matrix.of_apply, sTildeVec, Sum.elim_inr, PiLp.add_apply, matVec_apply]
  ring

/-- Stage LCP equivalence: `pLCP(x_k)` is equivalent to the two stage complementarity conditions
(35e)–(35f) at stage `k`. -/
theorem isLCPSolution_pLCP_iff (G : LQGameData N K n r m s) (O : LQOCPData K n m s)
    (k : Fin (K + 1)) (x : StateVec n) (v : JointVec s) (mu : ConCod r) :
    Complementarity.IsLCPSolution (pLCPMat G O k) (pLCPVec G O k x) (packStageLCP v mu) ↔
      VecComp (matVec (O.D k) v + O.d k + matVec (O.L k)ᵀ x - matVec (G.Nmat k)ᵀ mu) v ∧
      VecComp (matVec (G.M k) x + matVec (G.Nmat k) v + G.rVec k) mu := by
  rw [Complementarity.isLCPSolution_iff, vecComp_iff, vecComp_iff]
  simp only [vecNonneg_iff, Sum.forall, packStageLCP_inl, packStageLCP_inr,
    pLCP_eval_inl, pLCP_eval_inr]
  constructor
  · rintro ⟨⟨hv, hmu⟩, ⟨h1, h2⟩, ⟨hm1, hm2⟩⟩
    exact ⟨⟨h1, hv, fun p ↦ by rw [mul_comm]; exact hm1 p⟩,
      ⟨h2, hmu, fun q ↦ by rw [mul_comm]; exact hm2 q⟩⟩
  · rintro ⟨⟨h1, hv, hm1⟩, ⟨h2, hmu, hm2⟩⟩
    exact ⟨⟨hv, hmu⟩, ⟨h1, h2⟩,
      ⟨fun p ↦ by rw [mul_comm]; exact hm1 p, fun q ↦ by rw [mul_comm]; exact hm2 q⟩⟩

/-- Coordinate evaluation of `lcpMat D *ᵥ packStackedLCP v mu + lcpVec D` recovers the stage
`pLCP(x_k^*)` expression at `x_k^* = affineStateTraj D v mu k.succ`. -/
theorem lcpMat_mulVec_add_lcpVec {G : LQGameData N K n r m s} {O : LQOCPData K n m s}
    (D : AffineRiccatiData G O) (v : VProfile K s) (mu : Fin (K + 1) → ConCod r)
    (k : Fin K) (idx : StageLCPIdx s r) :
    (lcpMat D *ᵥ packStackedLCP v mu + lcpVec D) ⟨k, idx⟩ =
      (pLCPMat G O k.succ *ᵥ packStageLCP (v k.succ) (mu k.succ) +
        pLCPVec G O k.succ (affineStateTraj D v mu k.succ)) idx := by
  have h1 : (lcpMat D *ᵥ packStackedLCP v mu) ⟨k, idx⟩ =
      (pLCPMat G O k.succ *ᵥ packStageLCP (v k.succ) (mu k.succ)) idx +
        ∑ τ : Fin K,
          ((qTildeBlock G O k.succ * phi2Block D k τ) *ᵥ
            packStageLCP (v τ.succ) (mu τ.succ)) idx := by
    simp only [lcpMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.of_apply,
      packStackedLCP_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro τ _ hτ; have hne : k ≠ τ := hτ.symm; simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have h2 : ∑ τ : Fin K,
        ((qTildeBlock G O k.succ * phi2Block D k τ) *ᵥ packStageLCP (v τ.succ) (mu τ.succ)) idx =
      (qTildeBlock G O k.succ *ᵥ
        (∑ τ : Fin K, phi1Block D k τ *ᵥ
          (stageRHSMat G O τ.succ *ᵥ packStageLCP (v τ.succ) (mu τ.succ)))) idx := by
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [phi2Block, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hstate : (affineStateTraj D v mu k.succ).ofLp =
      (matVec (phiMat D 0 k.succ) G.x0 +
        ∑ τ : Fin K, matVec (phi1Block D k τ) (O.p τ.succ)).ofLp +
      ∑ τ : Fin K, phi1Block D k τ *ᵥ
        (stageRHSMat G O τ.succ *ᵥ packStageLCP (v τ.succ) (mu τ.succ)) := by
    rw [affineStateTraj_eq_sum_phi D v mu k]
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply, matVec_apply,
      stageRHS_eq_add_stageRHSMat, Matrix.mulVec_add, Finset.sum_add_distrib]
    ring
  simp only [Pi.add_apply, h1, h2, lcpVec, pLCPVec_def, hstate, Matrix.mulVec_add]; ring

/-- **LCP Reduction Equivalence (eqs. (42)–(44))**: under `AffineRiccatiData D`, a pair `(v, μ)`
solves both `pLCP(x_0)` and `LCP(x_0)` if and only if
`(affineControl D v μ, v, H x^* + β, μ)` satisfies the full LQ KKT system `SatisfiesLQKKT`. -/
theorem lcp_and_plcp0_iff_lq_kkt {G : LQGameData N K n r m s} {O : LQOCPData K n m s}
    (D : AffineRiccatiData G O) (v : VProfile K s) (mu : Fin (K + 1) → ConCod r) :
    (Complementarity.IsLCPSolution (pLCPMat G O 0) (pLCPVec G O 0 G.x0)
        (packStageLCP (v 0) (mu 0)) ∧
      Complementarity.IsLCPSolution (lcpMat D) (lcpVec D) (packStackedLCP v mu)) ↔
      SatisfiesLQKKT G O (affineControl D v mu) v
        (fun k ↦ matVec (D.H k) (affineStateTraj D v mu k) + betaSeq D v mu k) mu := by
  have hstacked :
      Complementarity.IsLCPSolution (lcpMat D) (lcpVec D) (packStackedLCP v mu) ↔
        ∀ k : Fin K,
          Complementarity.IsLCPSolution (pLCPMat G O k.succ)
            (pLCPVec G O k.succ (affineStateTraj D v mu k.succ))
            (packStageLCP (v k.succ) (mu k.succ)) := by
    simp only [Complementarity.isLCPSolution_iff, Prod.forall, packStackedLCP_apply,
      lcpMat_mulVec_add_lcpVec, forall_and]
  rw [hstacked, satisfiesLQKKT_def, stateTraj_affineControl D v mu]
  simp only [remark_4_4_tpbvp_solution D v mu, true_and]
  have hall :
      (Complementarity.IsLCPSolution (pLCPMat G O 0)
          (pLCPVec G O 0 (affineStateTraj D v mu 0)) (packStageLCP (v 0) (mu 0)) ∧
        ∀ k : Fin K,
          Complementarity.IsLCPSolution (pLCPMat G O k.succ)
            (pLCPVec G O k.succ (affineStateTraj D v mu k.succ))
            (packStageLCP (v k.succ) (mu k.succ))) ↔
      ∀ k : Fin (K + 1),
        Complementarity.IsLCPSolution (pLCPMat G O k)
          (pLCPVec G O k (affineStateTraj D v mu k)) (packStageLCP (v k) (mu k)) :=
    ⟨fun ⟨h0, hs⟩ k ↦ Fin.cases h0 hs k, fun h ↦ ⟨h 0, fun k ↦ h k.succ⟩⟩
  rw [← affineStateTraj_zero D v mu, hall]
  simp_rw [isLCPSolution_pLCP_iff, forall_and]

end Section41

end Papers.arxiv_2011_01674
