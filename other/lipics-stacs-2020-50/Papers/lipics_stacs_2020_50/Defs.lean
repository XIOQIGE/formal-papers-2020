module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and
   Pedro Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Trace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Two-Eigenvalue Atom Algebra

Core definitions from Sections 2.1–2.4 and Section G of Sidhanth Mohanty, Ryan O'Donnell, and
Pedro Paredes, *The SDP Value for Random Two-Eigenvalue CSPs* (LIPIcs STACS 2020, 50:1–50:17,
DOI: `10.4230/LIPIcs.STACS.2020.50`).

## Main definitions

- `Papers.lipics_stacs_2020_50.TwoXORInstance`: finite loopless weighted 2XOR instance
  (Definition 3) with adjacency matrix (Definition 4), `optVal`, `eigVal` (Definition 5),
  `sdpVal`, and `sdpMatVal` (Definition 6).
- `Papers.lipics_stacs_2020_50.IsTwoEigenvalueAtom`: edge-weighted simple graph on `Fin r`
  whose adjacency matrix has exactly two distinct eigenvalues `lam₁ ≠ lam₂` (Definition 7).
- `Papers.lipics_stacs_2020_50.ConstraintLift`, `Papers.lipics_stacs_2020_50.instanceAdjMatrix`,
  `Papers.lipics_stacs_2020_50.InstanceDart`, `Papers.lipics_stacs_2020_50.nomadicMatrix`:
  $n$-fold constraint lifts of $K_{r,c}$, instance graphs with per-constraint vertex signs, and
  nomadic walk operators (Definitions 11, 12, 15, 17, 19, 20).
- `Papers.lipics_stacs_2020_50.IsEdgeUniformNegationLaw` and
  `Papers.lipics_stacs_2020_50.randomSignedLiftPMF`: random additive lifts with 1-wise
  edge-uniform vertex-sign negations, subsuming both variable negations and bipartite constraint
  negations.

## Main results

- `Papers.lipics_stacs_2020_50.TwoXORInstance.optVal_le_sdpVal`,
  `Papers.lipics_stacs_2020_50.TwoXORInstance.sdpVal_eq_sdpMatVal`,
  `Papers.lipics_stacs_2020_50.TwoXORInstance.sdpVal_le_eigVal`: relaxation hierarchy
  $\mathrm{OPT}(\mathcal{I}) \le \mathrm{SDP}(\mathcal{I}) \le \mathrm{EIG}(\mathcal{I})$ and
  dimension reduction $m = |V|$ (Definitions 5–6).
- `Papers.lipics_stacs_2020_50.TwoXORInstance.sdp_trace_le_card_mul_maxEigenvalue` and
  `Papers.lipics_stacs_2020_50.TwoXORInstance.card_mul_minEigenvalue_le_sdp_trace`: Fact 87.
- `Papers.lipics_stacs_2020_50.IsTwoEigenvalueAtom.quad_eq_zero` (Proposition 8),
  `Papers.lipics_stacs_2020_50.IsTwoEigenvalueAtom.sum_sq_eq` (Fact 9), and
  `Papers.lipics_stacs_2020_50.IsTwoEigenvalueAtom.sum_mul_eq_of_ne` (Fact 10).
-/

public section

namespace Papers.lipics_stacs_2020_50

open Matrix BigOperators
open scoped RealInnerProductSpace MatrixOrder

/-! ### Section 2.1: 2XOR instances and their relaxations (Definitions 3–6, Fact 87) -/

/-- A finite 2XOR optimization instance `(G, wt)` consisting of a finite loopless undirected
multigraph with real edge weights (typically `±1`). (Definition 3) -/
@[ext]
structure TwoXORInstance (V E : Type*) [Fintype V] [Fintype E] where
  /-- Ordered pair of endpoints of each edge; the objective is symmetric in the two endpoints. -/
  endpoints : E → V × V
  /-- Every edge joins two distinct vertices. -/
  loopless : ∀ e, (endpoints e).1 ≠ (endpoints e).2
  /-- Weight assigned to each edge. -/
  wt : E → ℝ

namespace TwoXORInstance

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Adjacency matrix `A` of a finite weighted 2XOR instance, where `A u v` is the sum of `wt e`
over all edges `e` with endpoints `{u, v}`. (Definition 4) -/
noncomputable def adjMatrix [DecidableEq V] (I : TwoXORInstance V E) : Matrix V V ℝ :=
  Matrix.of fun u v ↦
    ∑ e : E, ((if I.endpoints e = (u, v) then I.wt e else 0) +
      (if I.endpoints e = (v, u) then I.wt e else 0))

/-- Entry formula for `I.adjMatrix`. -/
theorem adjMatrix_apply [DecidableEq V] (I : TwoXORInstance V E) (u v : V) :
    I.adjMatrix u v =
      ∑ e : E, ((if I.endpoints e = (u, v) then I.wt e else 0) +
        (if I.endpoints e = (v, u) then I.wt e else 0)) := by
  unfold adjMatrix
  rfl

theorem adjMatrix_isSymm [DecidableEq V] (I : TwoXORInstance V E) : I.adjMatrix.IsSymm := by
  ext u v
  simp only [transpose_apply, adjMatrix_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

theorem adjMatrix_isHermitian [DecidableEq V] (I : TwoXORInstance V E) :
    I.adjMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact I.adjMatrix_isSymm

theorem adjMatrix_diag [DecidableEq V] (I : TwoXORInstance V E) (u : V) :
    I.adjMatrix u u = 0 := by
  simp only [adjMatrix_apply]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hne : I.endpoints e ≠ (u, u) := fun h ↦ I.loopless e (by simp [h])
  simp [hne]

/-- For any symmetric matrix `X`, `tr(A * X) = 2 ∑_{e ∈ E} wt(e) X_{u_e, v_e}`. -/
theorem trace_adjMatrix_mul [DecidableEq V] (I : TwoXORInstance V E)
    {X : Matrix V V ℝ} (hX : X.IsSymm) :
    (I.adjMatrix * X).trace =
      2 * ∑ e : E, I.wt e * X (I.endpoints e).1 (I.endpoints e).2 := by
  have hXsym : ∀ u v, X v u = X u v := fun u v ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hX u) v
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, adjMatrix_apply]
  have hstep1 :
      (∑ u : V, ∑ v : V,
        (∑ e : E, ((if I.endpoints e = (u, v) then I.wt e else 0) +
          (if I.endpoints e = (v, u) then I.wt e else 0))) * X v u) =
      ∑ u : V, ∑ v : V, ∑ e : E,
        ((if I.endpoints e = (u, v) then I.wt e else 0) * X v u +
          (if I.endpoints e = (v, u) then I.wt e else 0) * X v u) := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hstep1]
  have hswap :
      (∑ u : V, ∑ v : V, ∑ e : E,
        ((if I.endpoints e = (u, v) then I.wt e else 0) * X v u +
          (if I.endpoints e = (v, u) then I.wt e else 0) * X v u)) =
      ∑ e : E, ∑ u : V, ∑ v : V,
        ((if I.endpoints e = (u, v) then I.wt e else 0) * X v u +
          (if I.endpoints e = (v, u) then I.wt e else 0) * X v u) := by
    trans ∑ u : V, ∑ e : E, ∑ v : V,
        ((if I.endpoints e = (u, v) then I.wt e else 0) * X v u +
          (if I.endpoints e = (v, u) then I.wt e else 0) * X v u)
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsplit :
      (∑ u : V, ∑ v : V,
        ((if I.endpoints e = (u, v) then I.wt e else 0) * X v u +
          (if I.endpoints e = (v, u) then I.wt e else 0) * X v u)) =
      (∑ u : V, ∑ v : V, (if I.endpoints e = (u, v) then I.wt e else 0) * X v u) +
        (∑ u : V, ∑ v : V, (if I.endpoints e = (v, u) then I.wt e else 0) * X v u) := by
    simp_rw [Finset.sum_add_distrib]
  rw [hsplit]
  have h1 : ∑ u : V, ∑ v : V, (if I.endpoints e = (u, v) then I.wt e else 0) * X v u =
      I.wt e * X (I.endpoints e).1 (I.endpoints e).2 := by
    rw [Finset.sum_eq_single (I.endpoints e).1]
    · rw [Finset.sum_eq_single (I.endpoints e).2]
      · simp [hXsym]
      · intro v _ hv
        have hne : I.endpoints e ≠ ((I.endpoints e).1, v) := fun h ↦
          hv (congr_arg Prod.snd h).symm
        simp [hne]
      · simp
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hne : I.endpoints e ≠ (u, v) := fun h ↦ hu (congr_arg Prod.fst h).symm
      simp [hne]
    · simp
  have h2 : ∑ u : V, ∑ v : V, (if I.endpoints e = (v, u) then I.wt e else 0) * X v u =
      I.wt e * X (I.endpoints e).1 (I.endpoints e).2 := by
    rw [Finset.sum_eq_single (I.endpoints e).2]
    · rw [Finset.sum_eq_single (I.endpoints e).1]
      · simp
      · intro v _ hv
        have hne : I.endpoints e ≠ (v, (I.endpoints e).2) := fun h ↦
          hv (congr_arg Prod.fst h).symm
        simp [hne]
      · simp
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hne : I.endpoints e ≠ (v, u) := fun h ↦ hu (congr_arg Prod.snd h).symm
      simp [hne]
    · simp
  rw [h1, h2]
  ring

/-- Quadratic form identity: `x ⬝ᵥ (A *ᵥ x) = 2 ∑_{e ∈ E} wt(e) x_{u_e} x_{v_e}`. -/
theorem dotProduct_adjMatrix_mulVec [DecidableEq V] (I : TwoXORInstance V E) (x : V → ℝ) :
    x ⬝ᵥ (I.adjMatrix *ᵥ x) =
      2 * ∑ e : E, I.wt e * x (I.endpoints e).1 * x (I.endpoints e).2 := by
  let X : Matrix V V ℝ := Matrix.of fun u v ↦ x u * x v
  have hX : X.IsSymm := by
    ext u v
    simp [X, mul_comm]
  have htr : (I.adjMatrix * X).trace = x ⬝ᵥ (I.adjMatrix *ᵥ x) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, mulVec, X,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  rw [← htr, I.trace_adjMatrix_mul hX]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [X, Matrix.of_apply]
  ring

/-- Average edge objective for a Boolean assignment `x : V → ℤˣ` (taking values `±1`). -/
noncomputable def evalSign (I : TwoXORInstance V E) (x : V → ℤˣ) : ℝ :=
  (∑ e : E, I.wt e * ((x (I.endpoints e).1 : ℤ) : ℝ) * ((x (I.endpoints e).2 : ℤ) : ℝ)) /
    (Fintype.card E : ℝ)

theorem evalSign_eq (I : TwoXORInstance V E) (x : V → ℤˣ) :
    I.evalSign x =
      (∑ e : E, I.wt e * ((x (I.endpoints e).1 : ℤ) : ℝ) * ((x (I.endpoints e).2 : ℤ) : ℝ)) /
        (Fintype.card E : ℝ) := by
  unfold evalSign; rfl

/-- True 2XOR optimum value `OPT(I)`. (Definition 3) -/
noncomputable def optVal (I : TwoXORInstance V E) : ℝ :=
  sSup (Set.range I.evalSign)

theorem optVal_eq_sSup (I : TwoXORInstance V E) :
    I.optVal = sSup (Set.range I.evalSign) := by
  unfold optVal; rfl

/-- Average edge objective for a vector assignment `x : V → H` in a real inner product space. -/
noncomputable def evalVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (I : TwoXORInstance V E) (x : V → H) : ℝ :=
  (∑ e : E, I.wt e * ⟪x (I.endpoints e).1, x (I.endpoints e).2⟫) / (Fintype.card E : ℝ)

theorem evalVec_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (I : TwoXORInstance V E) (x : V → H) :
    I.evalVec x =
      (∑ e : E, I.wt e * ⟪x (I.endpoints e).1, x (I.endpoints e).2⟫) / (Fintype.card E : ℝ) := by
  unfold evalVec; rfl

/-- SDP value `SDP(I)` via unit vectors in `EuclideanSpace ℝ V`. (Definition 6) -/
noncomputable def sdpVal (I : TwoXORInstance V E) : ℝ :=
  sSup {r : ℝ | ∃ x : V → EuclideanSpace ℝ V, (∀ v, ‖x v‖ = 1) ∧ r = I.evalVec x}

theorem sdpVal_eq_sSup (I : TwoXORInstance V E) :
    I.sdpVal =
      sSup {r : ℝ | ∃ x : V → EuclideanSpace ℝ V, (∀ v, ‖x v‖ = 1) ∧ r = I.evalVec x} := by
  unfold sdpVal; rfl

/-- Matrix-form SDP value `(1 / (2|E|)) sup_{X ⪰ 0, X_{ii} = 1} tr(A * X)`. (Definition 6) -/
noncomputable def sdpMatVal [DecidableEq V] (I : TwoXORInstance V E) : ℝ :=
  sSup {r : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ v, X v v = 1) ∧
    r = (I.adjMatrix * X).trace / (2 * (Fintype.card E : ℝ))}

theorem sdpMatVal_eq_sSup [DecidableEq V] (I : TwoXORInstance V E) :
    I.sdpMatVal = sSup {r : ℝ | ∃ X : Matrix V V ℝ, X.PosSemidef ∧ (∀ v, X v v = 1) ∧
      r = (I.adjMatrix * X).trace / (2 * (Fintype.card E : ℝ))} := by
  unfold sdpMatVal; rfl

/-- Maximum eigenvalue of a real Hermitian matrix on a nonempty finite index type. -/
noncomputable def maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

/-- Minimum eigenvalue of a real Hermitian matrix on a nonempty finite index type. -/
noncomputable def minEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues

/-- Eigenvalue upper bound `EIG(I) = (|V| / (2|E|)) λ_max(A)`. (Definition 5) -/
noncomputable def eigVal [DecidableEq V] [Nonempty V] (I : TwoXORInstance V E) : ℝ :=
  ((Fintype.card V : ℝ) / (2 * (Fintype.card E : ℝ))) * maxEigenvalue I.adjMatrix_isHermitian

theorem eigVal_eq [DecidableEq V] [Nonempty V] (I : TwoXORInstance V E) :
    I.eigVal = ((Fintype.card V : ℝ) / (2 * (Fintype.card E : ℝ))) *
      maxEigenvalue I.adjMatrix_isHermitian := by
  unfold eigVal; rfl

theorem le_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    hA.eigenvalues i ≤ maxEigenvalue hA :=
  Finset.le_sup' hA.eigenvalues (Finset.mem_univ i)

theorem minEigenvalue_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (i : n) :
    minEigenvalue hA ≤ hA.eigenvalues i :=
  Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)

theorem exists_eigenvalue_eq_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ i : n, hA.eigenvalues i = maxEigenvalue hA := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  exact ⟨i, hi.symm⟩

theorem exists_eigenvalue_eq_minEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ i : n, hA.eigenvalues i = minEigenvalue hA := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  exact ⟨i, hi.symm⟩

private theorem dotProduct_isHermitian_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x : n → ℝ) :
    let y : n → ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x
    x ⬝ᵥ (A *ᵥ x) = ∑ i : n, hA.eigenvalues i * (y i) ^ 2 ∧
      x ⬝ᵥ x = ∑ i : n, (y i) ^ 2 := by
  intro y
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    have h := hA.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUT : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hvec : x ᵥ* U = y := by
    ext i
    simp [vecMul, mulVec, dotProduct, y, U, mul_comm]
  constructor
  · calc
      x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ x) := by
        conv_lhs => rw [hspec]
      _ = x ⬝ᵥ (U *ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ (Uᵀ *ᵥ x))) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ (Matrix.diagonal hA.eigenvalues *ᵥ y) := by
        rw [Matrix.dotProduct_mulVec, hvec]
      _ = ∑ i : n, hA.eigenvalues i * (y i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  · calc
      x ⬝ᵥ x = x ⬝ᵥ ((U * Uᵀ) *ᵥ x) := by rw [hUUT, Matrix.one_mulVec]
      _ = x ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
      _ = y ⬝ᵥ y := by
        rw [Matrix.dotProduct_mulVec, hvec]
      _ = ∑ i : n, (y i) ^ 2 := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- `maxEigenvalue hA • 1 - A` is positive semidefinite for any real Hermitian matrix `A`. -/
theorem posSemidef_maxEigenvalue_smul_one_sub {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (maxEigenvalue hA • (1 : Matrix n n ℝ) - A).PosSemidef := by
  have hH : (maxEigenvalue hA • (1 : Matrix n n ℝ) - A).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ hA
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x ↦ ?_⟩
  obtain ⟨h1, h2⟩ := dotProduct_isHermitian_eq_sum_eigenvalues hA x
  let y : n → ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x
  have h3 : star x ⬝ᵥ ((maxEigenvalue hA • (1 : Matrix n n ℝ) - A) *ᵥ x) =
      ∑ i : n, (maxEigenvalue hA - hA.eigenvalues i) * (y i) ^ 2 := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, h2, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h3]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hle := le_maxEigenvalue hA i
  positivity

/-- `A - minEigenvalue hA • 1` is positive semidefinite for any real Hermitian matrix `A`. -/
theorem posSemidef_sub_minEigenvalue_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (A - minEigenvalue hA • (1 : Matrix n n ℝ)).PosSemidef := by
  have hH : (A - minEigenvalue hA • (1 : Matrix n n ℝ)).IsHermitian := by
    refine Matrix.IsHermitian.sub hA ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun x ↦ ?_⟩
  obtain ⟨h1, h2⟩ := dotProduct_isHermitian_eq_sum_eigenvalues hA x
  let y : n → ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ *ᵥ x
  have h3 : star x ⬝ᵥ ((A - minEigenvalue hA • (1 : Matrix n n ℝ)) *ᵥ x) =
      ∑ i : n, (hA.eigenvalues i - minEigenvalue hA) * (y i) ^ 2 := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, h2, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [h3]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hle := minEigenvalue_le hA i
  positivity

/-- **Fact 87 (upper bound)**: For any real symmetric matrix `A` and any PSD matrix `X` with
all-ones diagonal, `tr(A * X) ≤ |n| · λ_max(A)`. -/
theorem sdp_trace_le_card_mul_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A X : Matrix n n ℝ} (hA : A.IsHermitian) (hX : X.PosSemidef) (hdiag : ∀ i, X i i = 1) :
    (A * X).trace ≤ (Fintype.card n : ℝ) * maxEigenvalue hA := by
  have h1 := posSemidef_maxEigenvalue_smul_one_sub hA
  have htr : 0 ≤ ((maxEigenvalue hA • (1 : Matrix n n ℝ) - A) * X).trace :=
    Matrix.PosSemidef.trace_mul_nonneg h1 hX
  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at htr
  have htrX : X.trace = (Fintype.card n : ℝ) := by
    simp [Matrix.trace, hdiag]
  rw [htrX] at htr
  linarith

/-- **Fact 87 (lower bound)**: For any real symmetric matrix `A` and any PSD matrix `X` with
all-ones diagonal, `|n| · λ_min(A) ≤ tr(A * X)`. -/
theorem card_mul_minEigenvalue_le_sdp_trace {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A X : Matrix n n ℝ} (hA : A.IsHermitian) (hX : X.PosSemidef) (hdiag : ∀ i, X i i = 1) :
    (Fintype.card n : ℝ) * minEigenvalue hA ≤ (A * X).trace := by
  have h1 := posSemidef_sub_minEigenvalue_smul_one hA
  have htr : 0 ≤ ((A - minEigenvalue hA • (1 : Matrix n n ℝ)) * X).trace :=
    Matrix.PosSemidef.trace_mul_nonneg h1 hX
  rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at htr
  have htrX : X.trace = (Fintype.card n : ℝ) := by
    simp [Matrix.trace, hdiag]
  rw [htrX] at htr
  linarith

/-- Gram matrix of a family of vectors in a real inner product space is positive semidefinite. -/
theorem posSemidef_gram {ι H : Type*} [Finite ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ι → H) :
    (Matrix.of fun u v ↦ ⟪x u, x v⟫).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c ↦ ?_⟩
  · ext u v
    simp [Matrix.conjTranspose_apply, real_inner_comm]
  · have hnorm : 0 ≤ ‖∑ u : ι, c u • x u‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at hnorm
    have hexp : ⟪∑ u : ι, c u • x u, ∑ v : ι, c v • x v⟫ =
        star c ⬝ᵥ ((Matrix.of fun u v ↦ ⟪x u, x v⟫) *ᵥ c) := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, real_inner_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    linarith

/-- Every `|V| × |V|` real PSD matrix `X` with unit diagonal is the Gram matrix of unit vectors
in `EuclideanSpace ℝ V`. -/
theorem exists_unitVec_gram_eq {X : Matrix V V ℝ}
    (hX : X.PosSemidef) (hdiag : ∀ v, X v v = 1) :
    ∃ x : V → EuclideanSpace ℝ V, (∀ v, ‖x v‖ = 1) ∧
      ∀ u v, ⟪x u, x v⟫ = X u v := by
  classical
  let S : Matrix V V ℝ := CFC.sqrt X
  have hSh : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).1
  have hSsq : S * S = X :=
    CFC.sqrt_mul_sqrt_self X (Matrix.nonneg_iff_posSemidef.mpr hX)
  refine ⟨fun u ↦ WithLp.toLp 2 (fun k ↦ S k u), ?_, ?_⟩
  · intro u
    have hsq : ‖WithLp.toLp 2 (fun k ↦ S k u)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp]
      have hdot : (fun k ↦ S k u) ⬝ᵥ star (fun k ↦ S k u) = (S * S) u u := by
        simp only [dotProduct, Matrix.mul_apply, Pi.star_apply, star_trivial]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hSk : S u k = S k u := by
          simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hSh k) u
        rw [hSk]
      rw [hdot, hSsq, hdiag u]
    have hnn : 0 ≤ ‖WithLp.toLp 2 (fun k ↦ S k u)‖ := norm_nonneg _
    nlinarith
  · intro u v
    rw [EuclideanSpace.inner_toLp_toLp]
    have hdot : (fun k ↦ S k v) ⬝ᵥ star (fun k ↦ S k u) = (S * S) u v := by
      simp only [dotProduct, Matrix.mul_apply, Pi.star_apply, star_trivial]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hSk : S u k = S k u := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hSh k) u
      rw [hSk, mul_comm]
    rw [hdot, hSsq]

/-- Equivalence between vector-form `sdpVal` and matrix-form `sdpMatVal` (Definition 6). -/
theorem sdpVal_eq_sdpMatVal [DecidableEq V] (I : TwoXORInstance V E) :
    I.sdpVal = I.sdpMatVal := by
  unfold sdpVal sdpMatVal
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    let X : Matrix V V ℝ := Matrix.of fun u v ↦ ⟪x u, x v⟫
    refine ⟨X, posSemidef_gram x, fun v ↦ ?_, ?_⟩
    · simp [X, hx v]
    · have hXsym : X.IsSymm := by
        ext u v
        simp [X, real_inner_comm]
      rw [I.trace_adjMatrix_mul hXsym, evalVec]
      simp only [X, Matrix.of_apply]
      ring
  · rintro ⟨X, hX, hdiag, rfl⟩
    obtain ⟨x, hx, hgram⟩ := exists_unitVec_gram_eq hX hdiag
    refine ⟨x, hx, ?_⟩
    have hXsym : X.IsSymm := by
      rw [Matrix.IsSymm]
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hX.1
    rw [I.trace_adjMatrix_mul hXsym, evalVec]
    simp_rw [hgram]
    ring

/-- Any unit-vector solution in any real Hilbert space is bounded above by `sdpVal` (justifying
that dimension `m = |V|` suffices in Definition 6). -/
theorem evalVec_le_sdpVal [Nonempty V] [Nonempty E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (I : TwoXORInstance V E) {x : V → H} (hx : ∀ v, ‖x v‖ = 1) :
    I.evalVec x ≤ I.sdpVal := by
  classical
  rw [I.sdpVal_eq_sdpMatVal]
  let X : Matrix V V ℝ := Matrix.of fun u v ↦ ⟪x u, x v⟫
  have hX : X.PosSemidef := posSemidef_gram x
  have hdiag : ∀ v, X v v = 1 := fun v ↦ by simp [X, hx v]
  have hXsym : X.IsSymm := by
    ext u v
    simp [X, real_inner_comm]
  have heq : I.evalVec x = (I.adjMatrix * X).trace / (2 * (Fintype.card E : ℝ)) := by
    rw [I.trace_adjMatrix_mul hXsym, evalVec]
    simp only [X, Matrix.of_apply]
    ring
  rw [heq]
  apply le_csSup
  · refine ⟨I.eigVal, ?_⟩
    rintro _ ⟨Y, hY, hYdiag, rfl⟩
    have hcard : (0 : ℝ) < 2 * (Fintype.card E : ℝ) := by positivity
    rw [eigVal, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (sdp_trace_le_card_mul_maxEigenvalue I.adjMatrix_isHermitian hY hYdiag) hcard.le
  · exact ⟨X, hX, hdiag, rfl⟩

/-- `OPT(I) ≤ SDP(I)` for any nonempty 2XOR instance (Definition 6). -/
theorem optVal_le_sdpVal [Nonempty V] [Nonempty E] (I : TwoXORInstance V E) :
    I.optVal ≤ I.sdpVal := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x, rfl⟩
  let f : V → ℝ := fun v ↦ ((x v : ℤ) : ℝ)
  have hf : ∀ v, ‖f v‖ = 1 := fun v ↦ by
    rcases Int.units_eq_one_or (x v) with h | h <;> simp [f, h]
  have heq : I.evalSign x = I.evalVec f := by
    simp only [evalSign, evalVec, f, RCLike.inner_apply, conj_trivial]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [heq]
  exact I.evalVec_le_sdpVal hf

/-- `SDP(I) ≤ EIG(I)` for any nonempty 2XOR instance (Definition 6). -/
theorem sdpVal_le_eigVal [DecidableEq V] [Nonempty V] [Nonempty E] (I : TwoXORInstance V E) :
    I.sdpVal ≤ I.eigVal := by
  rw [I.sdpVal_eq_sdpMatVal]
  apply csSup_le
  · refine ⟨(I.adjMatrix * (1 : Matrix V V ℝ)).trace / (2 * (Fintype.card E : ℝ)),
      1, Matrix.PosSemidef.one, fun v ↦ by simp, rfl⟩
  · rintro _ ⟨X, hX, hdiag, rfl⟩
    have hcard : (0 : ℝ) < 2 * (Fintype.card E : ℝ) := by positivity
    rw [eigVal, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (sdp_trace_le_card_mul_maxEigenvalue I.adjMatrix_isHermitian hX hdiag) hcard.le

/-- `OPT(I) ≤ EIG(I)` for any nonempty 2XOR instance (Definition 5). -/
theorem optVal_le_eigVal [DecidableEq V] [Nonempty V] [Nonempty E] (I : TwoXORInstance V E) :
    I.optVal ≤ I.eigVal :=
  I.optVal_le_sdpVal.trans I.sdpVal_le_eigVal

end TwoXORInstance

/-! ### Section 2.2: Two-eigenvalue graphs (Definition 7, Proposition 8, Facts 9–10) -/

/-- A real symmetric zero-diagonal matrix on `Fin r` whose spectrum consists of exactly two
distinct eigenvalues `lam₁` and `lam₂`. (Definition 7) -/
structure IsTwoEigenvalueAtom {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (lam₁ lam₂ : ℝ) : Prop where
  /-- The adjacency matrix is real symmetric (Hermitian). -/
  isHermitian : A.IsHermitian
  /-- The graph is simple (zero diagonal). -/
  diag_zero : ∀ i, A i i = 0
  /-- The two eigenvalues are distinct. -/
  ne : lam₁ ≠ lam₂
  /-- Every eigenvalue of `A` equals `lam₁` or `lam₂`. -/
  eigenvalues_mem : ∀ i, isHermitian.eigenvalues i = lam₁ ∨ isHermitian.eigenvalues i = lam₂
  /-- `lam₁` actually occurs as an eigenvalue. -/
  exists_eig₁ : ∃ i, isHermitian.eigenvalues i = lam₁
  /-- `lam₂` actually occurs as an eigenvalue. -/
  exists_eig₂ : ∃ i, isHermitian.eigenvalues i = lam₂

/-- A matrix whose entries lie in `{0, 1, -1}` (a `±1`-edge-weighted simple graph). -/
def IsPmOneMatrix {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1

theorem isPmOneMatrix_iff {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} :
    IsPmOneMatrix A ↔ ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1 := by
  unfold IsPmOneMatrix; rfl

namespace IsTwoEigenvalueAtom

variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}

/-- Symmetry of a two-eigenvalue atom. -/
theorem isSymm (h : IsTwoEigenvalueAtom A lam₁ lam₂) : A.IsSymm := by
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian

/-- Symmetry of a two-eigenvalue atom entrywise. -/
theorem apply_symm (h : IsTwoEigenvalueAtom A lam₁ lam₂) (i j : Fin r) : A i j = A j i := by
  simpa [Matrix.transpose_apply] using congr_fun (congr_fun h.isSymm j) i

/-- **Proposition 8**: `(A - lam₁ • 1) * (A - lam₂ • 1) = 0`. -/
theorem quad_eq_zero (h : IsTwoEigenvalueAtom A lam₁ lam₂) :
    (A - lam₁ • (1 : Matrix (Fin r) (Fin r) ℝ)) * (A - lam₂ • (1 : Matrix (Fin r) (Fin r) ℝ)) =
      0 := by
  have hH := h.isHermitian
  let U : Matrix (Fin r) (Fin r) ℝ := hH.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hUU : Uᵀ * U = 1 := by
    have hs := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hUUT : U * Uᵀ = 1 := by
    have hs := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hfac₁ : A - lam₁ • 1 = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₁) * Uᵀ := by
    conv_lhs => rw [hspec]
    have hdiag₁ : Matrix.diagonal (fun _ : Fin r ↦ lam₁) =
        lam₁ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hone : lam₁ • (1 : Matrix (Fin r) (Fin r) ℝ) =
        U * Matrix.diagonal (fun _ ↦ lam₁) * Uᵀ := by
      rw [hdiag₁, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUT]
    rw [hone, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hfac₂ : A - lam₂ • 1 = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₂) * Uᵀ := by
    conv_lhs => rw [hspec]
    have hdiag₂ : Matrix.diagonal (fun _ : Fin r ↦ lam₂) =
        lam₂ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    have hone : lam₂ • (1 : Matrix (Fin r) (Fin r) ℝ) =
        U * Matrix.diagonal (fun _ ↦ lam₂) * Uᵀ := by
      rw [hdiag₂, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUT]
    rw [hone, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hfac₁, hfac₂]
  have hmid :
      (U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₁) * Uᵀ) *
        (U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₂) * Uᵀ) =
      U * (Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₁) *
        Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₂)) * Uᵀ := by
    calc
      (U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₁) * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₂) * Uᵀ)
        = U * Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₁) * (Uᵀ * U) *
            Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₂) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₁) *
            Matrix.diagonal (fun i ↦ hH.eigenvalues i - lam₂)) * Uᵀ := by
          rw [hUU, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [hmid, Matrix.diagonal_mul_diagonal]
  have hdiag0 : (fun i ↦ (hH.eigenvalues i - lam₁) * (hH.eigenvalues i - lam₂)) = fun _ ↦ 0 := by
    ext i
    rcases h.eigenvalues_mem i with hi | hi <;> simp [hi]
  rw [hdiag0, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- Quadratic identity `A * A = (lam₁ + lam₂) • A - (lam₁ * lam₂) • 1`. (Consequence of Prop 8) -/
theorem sq_eq (h : IsTwoEigenvalueAtom A lam₁ lam₂) :
    A * A = (lam₁ + lam₂) • A - (lam₁ * lam₂) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hq := h.quad_eq_zero
  have hexp : (A - lam₁ • 1) * (A - lam₂ • 1) =
      A * A - (lam₁ + lam₂) • A + (lam₁ * lam₂) • 1 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, add_smul]
    abel
  rw [hexp] at hq
  calc
    A * A = (A * A - (lam₁ + lam₂) • A + (lam₁ * lam₂) • 1) +
        ((lam₁ + lam₂) • A - (lam₁ * lam₂) • 1) := by abel
    _ = (lam₁ + lam₂) • A - (lam₁ * lam₂) • 1 := by rw [hq, zero_add]

/-- **Fact 9**: For every vertex `v`, `∑ u, A u v ^ 2 = -(lam₁ * lam₂)`. -/
theorem sum_sq_eq (h : IsTwoEigenvalueAtom A lam₁ lam₂) (v : Fin r) :
    ∑ u : Fin r, (A u v) ^ 2 = -(lam₁ * lam₂) := by
  have hdiag := congr_fun (congr_fun h.sq_eq v) v
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, h.diag_zero v, mul_zero, zero_sub, mul_one] at hdiag
  rw [← hdiag]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [h.apply_symm u v, sq]

/-- **Fact 10**: For distinct vertices `u ≠ v`, `∑ w, A u w * A w v = (lam₁ + lam₂) * A u v`. -/
theorem sum_mul_eq_of_ne (h : IsTwoEigenvalueAtom A lam₁ lam₂) {u v : Fin r} (huv : u ≠ v) :
    ∑ w : Fin r, A u w * A w v = (lam₁ + lam₂) * A u v := by
  have hent := congr_fun (congr_fun h.sq_eq u) v
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne huv,
    smul_eq_mul, mul_zero, sub_zero] at hent
  exact hent

/-- Multiplicity of eigenvalue `lam₁` in a two-eigenvalue atom. -/
noncomputable def mult₁ (h : IsTwoEigenvalueAtom A lam₁ lam₂) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ h.isHermitian.eigenvalues i = lam₁).card

theorem mult₁_eq_card (h : IsTwoEigenvalueAtom A lam₁ lam₂) :
    h.mult₁ = (Finset.univ.filter fun i : Fin r ↦ h.isHermitian.eigenvalues i = lam₁).card := by
  unfold mult₁; rfl

/-- Multiplicity of eigenvalue `lam₂` in a two-eigenvalue atom. -/
noncomputable def mult₂ (h : IsTwoEigenvalueAtom A lam₁ lam₂) : ℕ :=
  (Finset.univ.filter fun i : Fin r ↦ h.isHermitian.eigenvalues i = lam₂).card

theorem mult₂_eq_card (h : IsTwoEigenvalueAtom A lam₁ lam₂) :
    h.mult₂ = (Finset.univ.filter fun i : Fin r ↦ h.isHermitian.eigenvalues i = lam₂).card := by
  unfold mult₂; rfl

theorem mult₁_pos (h : IsTwoEigenvalueAtom A lam₁ lam₂) : 0 < h.mult₁ := by
  obtain ⟨i, hi⟩ := h.exists_eig₁
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

theorem mult₂_pos (h : IsTwoEigenvalueAtom A lam₁ lam₂) : 0 < h.mult₂ := by
  obtain ⟨i, hi⟩ := h.exists_eig₂
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

theorem mult₁_add_mult₂ (h : IsTwoEigenvalueAtom A lam₁ lam₂) : h.mult₁ + h.mult₂ = r := by
  unfold mult₁ mult₂
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin r ↦ h.isHermitian.eigenvalues i = lam₁)
      (Finset.univ.filter fun i : Fin r ↦ h.isHermitian.eigenvalues i = lam₂) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact h.ne (h1.symm.trans h2)
  rw [← Finset.card_union_of_disjoint hdisj]
  have hunion :
      (Finset.univ.filter fun i : Fin r ↦ h.isHermitian.eigenvalues i = lam₁) ∪
        (Finset.univ.filter fun i : Fin r ↦ h.isHermitian.eigenvalues i = lam₂) = Finset.univ := by
    ext i
    simp [h.eigenvalues_mem i]
  rw [hunion, Finset.card_univ, Fintype.card_fin]

theorem two_le_card (h : IsTwoEigenvalueAtom A lam₁ lam₂) : 2 ≤ r := by
  have := h.mult₁_pos
  have := h.mult₂_pos
  have := h.mult₁_add_mult₂
  omega

/-- Zero trace gives `m₁ · lam₁ + m₂ · lam₂ = 0`. -/
theorem mult_trace_eq_zero (h : IsTwoEigenvalueAtom A lam₁ lam₂) :
    (h.mult₁ : ℝ) * lam₁ + (h.mult₂ : ℝ) * lam₂ = 0 := by
  have htr0 : A.trace = 0 := by
    simp [Matrix.trace, h.diag_zero]
  have htrE : A.trace = ∑ i : Fin r, h.isHermitian.eigenvalues i := by
    simpa using h.isHermitian.trace_eq_sum_eigenvalues
  have hsum : ∑ i : Fin r, h.isHermitian.eigenvalues i =
      (h.mult₁ : ℝ) * lam₁ + (h.mult₂ : ℝ) * lam₂ := by
    let s₁ := Finset.univ.filter fun i : Fin r ↦ h.isHermitian.eigenvalues i = lam₁
    let s₂ := Finset.univ.filter fun i : Fin r ↦ h.isHermitian.eigenvalues i = lam₂
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact h.ne (h1.symm.trans h2)
    have hunion : s₁ ∪ s₂ = Finset.univ := by
      ext i
      simp [s₁, s₂, h.eigenvalues_mem i]
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ i ∈ s₁, h.isHermitian.eigenvalues i = (s₁.card : ℝ) * lam₁ := by
      rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2), Finset.sum_const,
        nsmul_eq_mul]
    have hs2 : ∑ i ∈ s₂, h.isHermitian.eigenvalues i = (s₂.card : ℝ) * lam₂ := by
      rw [Finset.sum_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2), Finset.sum_const,
        nsmul_eq_mul]
    rw [hs1, hs2]
    rfl
  linarith

/-- Multiplicity identity `m₁ = r · lam₂ / (lam₂ - lam₁)`. -/
theorem mult₁_eq_formula (h : IsTwoEigenvalueAtom A lam₁ lam₂) :
    (h.mult₁ : ℝ) = (r : ℝ) * lam₂ / (lam₂ - lam₁) := by
  have hsum : (h.mult₁ : ℝ) + (h.mult₂ : ℝ) = (r : ℝ) := by
    exact_mod_cast h.mult₁_add_mult₂
  have htr := h.mult_trace_eq_zero
  have hne : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr h.ne.symm
  rw [eq_div_iff hne]
  have hmul : ((h.mult₁ : ℝ) + (h.mult₂ : ℝ)) * lam₂ = (r : ℝ) * lam₂ := by rw [hsum]
  linarith

/-- Multiplicity identity `m₂ = r · lam₁ / (lam₁ - lam₂)`. -/
theorem mult₂_eq_formula (h : IsTwoEigenvalueAtom A lam₁ lam₂) :
    (h.mult₂ : ℝ) = (r : ℝ) * lam₁ / (lam₁ - lam₂) := by
  have hsum : (h.mult₁ : ℝ) + (h.mult₂ : ℝ) = (r : ℝ) := by
    exact_mod_cast h.mult₁_add_mult₂
  have htr := h.mult_trace_eq_zero
  have hne : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr h.ne
  rw [eq_div_iff hne]
  have hmul : ((h.mult₁ : ℝ) + (h.mult₂ : ℝ)) * lam₁ = (r : ℝ) * lam₁ := by rw [hsum]
  linarith

/-- The two eigenvalues of a loopless two-eigenvalue atom have opposite signs, so
`-lam₁ * lam₂ > 0`. -/
theorem neg_mul_pos (h : IsTwoEigenvalueAtom A lam₁ lam₂) : 0 < -(lam₁ * lam₂) := by
  have hm1 : (0 : ℝ) < h.mult₁ := by exact_mod_cast h.mult₁_pos
  have hm2 : (0 : ℝ) < h.mult₂ := by exact_mod_cast h.mult₂_pos
  have htr := h.mult_trace_eq_zero
  have hne := h.ne
  have hlam1_ne : lam₁ ≠ 0 := by
    intro h0
    have h1 : (h.mult₁ : ℝ) * lam₁ = 0 := by simp [h0]
    have h2 : (h.mult₂ : ℝ) * lam₂ = 0 := by linarith
    have hlam2 : lam₂ = 0 := (mul_eq_zero.mp h2).resolve_left hm2.ne'
    exact hne (h0.trans hlam2.symm)
  have hlam2_eq : lam₂ = -((h.mult₁ : ℝ) / (h.mult₂ : ℝ)) * lam₁ := by
    field_simp [hm2.ne']
    linarith
  have hsq : 0 < lam₁ ^ 2 := sq_pos_of_ne_zero hlam1_ne
  have hratio : 0 < (h.mult₁ : ℝ) / (h.mult₂ : ℝ) := div_pos hm1 hm2
  have hprod : -(lam₁ * lam₂) = ((h.mult₁ : ℝ) / (h.mult₂ : ℝ)) * lam₁ ^ 2 := by
    conv_lhs => rw [hlam2_eq]
    ring
  rw [hprod]
  exact mul_pos hratio hsq

theorem lam₁_ne_zero (h : IsTwoEigenvalueAtom A lam₁ lam₂) : lam₁ ≠ 0 := by
  intro h0
  have := h.neg_mul_pos
  simp [h0] at this

theorem lam₂_ne_zero (h : IsTwoEigenvalueAtom A lam₁ lam₂) : lam₂ ≠ 0 := by
  intro h0
  have := h.neg_mul_pos
  simp [h0] at this

/-- For a `±1`-weighted two-eigenvalue atom, every vertex has exact nonzero degree `-lam₁*lam₂`. -/
theorem card_neighbors_eq (h : IsTwoEigenvalueAtom A lam₁ lam₂) (hpm : IsPmOneMatrix A)
    (v : Fin r) :
    ((Finset.univ.filter fun u : Fin r ↦ A u v ≠ 0).card : ℝ) = -(lam₁ * lam₂) := by
  rw [← h.sum_sq_eq v, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases hpm u v with h0 | h1 | hneg
  · simp [h0]
  · simp [h1]
  · simp [hneg]

/-- Conjugating a two-eigenvalue atom by a diagonal `±1` sign matrix preserves the two-eigenvalue
property (Remark 18). -/
theorem diagSign_conj (h : IsTwoEigenvalueAtom A lam₁ lam₂) (d : Fin r → ℤˣ) :
    IsTwoEigenvalueAtom
      (Matrix.of fun i j ↦ ((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ) * A i j) lam₁ lam₂ := by
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal fun i ↦ ((d i : ℤ) : ℝ)
  let B : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j ↦
    ((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ) * A i j
  have hBD : B = D * A * D := by
    ext i j
    simp only [B, D, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hDsq : D * D = 1 := by
    ext i j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · rcases Int.units_eq_one_or (d i) with h1 | h1 <;> simp [h1]
    · rfl
  have hchar : B.charpoly = A.charpoly := by
    rw [hBD]
    have hmul : (D * A * D).charpoly = (D * D * A).charpoly := by
      rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc]
    rw [hmul, hDsq, Matrix.one_mul]
  have hBh : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, B, Matrix.of_apply, h.apply_symm j i]
    ring
  have hBeig : hBh.eigenvalues = h.isHermitian.eigenvalues :=
    (Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff hBh h.isHermitian).mpr hchar
  refine ⟨hBh, fun i ↦ ?_, h.ne, fun i ↦ ?_, ?_, ?_⟩
  · simp [h.diag_zero i]
  · rw [hBeig]; exact h.eigenvalues_mem i
  · obtain ⟨i, hi⟩ := h.exists_eig₁
    exact ⟨i, by rw [hBeig]; exact hi⟩
  · obtain ⟨i, hi⟩ := h.exists_eig₂
    exact ⟨i, by rw [hBeig]; exact hi⟩

end IsTwoEigenvalueAtom

/-! ### Section 2.3–2.4: Constraint lifts, instance graphs, negations, and nomadic walks -/

/-- An `n`-fold lift of the complete bipartite base constraint graph `K_{r,c}`, specified by
a permutation `H i j ∈ S_n` matching variable group `i` with constraint group `j`.
(Definition 11) -/
abbrev ConstraintLift (r c n : ℕ) : Type :=
  Fin r → Fin c → Equiv.Perm (Fin n)

/-- Vertex type of the bipartite constraint graph `H` on `r` variable groups and `c` constraint
groups of size `n` each. (Definition 11) -/
abbrev ConstraintVertex (r c n : ℕ) : Type :=
  (Fin r × Fin n) ⊕ (Fin c × Fin n)

/-- The bipartite simple graph `H` associated to an `n`-fold lift of `K_{r,c}`. (Definition 11) -/
@[expose]
def ConstraintLift.bipartiteGraph {r c n : ℕ} (H : ConstraintLift r c n) :
    SimpleGraph (ConstraintVertex r c n) where
  Adj u v := match u, v with
    | Sum.inl (i, a), Sum.inr (j, b) => H i j a = b
    | Sum.inr (j, b), Sum.inl (i, a) => H i j a = b
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u with
    | inl ia => cases v with
      | inl _ => exact h
      | inr _ => exact h
    | inr jb => cases v with
      | inl _ => exact h
      | inr _ => exact h⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl _ => exact h
    | inr _ => exact h⟩

/-- Decidability of adjacency in `H.bipartiteGraph`. -/
instance ConstraintLift.instDecidableRelBipartiteGraph {r c n : ℕ} (H : ConstraintLift r c n) :
    DecidableRel H.bipartiteGraph.Adj := fun u v ↦ by
  cases u with
  | inl ia =>
    cases v with
    | inl ia' => exact isFalse id
    | inr jb => dsimp [ConstraintLift.bipartiteGraph]; infer_instance
  | inr jb =>
    cases v with
    | inl ia => dsimp [ConstraintLift.bipartiteGraph]; infer_instance
    | inr jb' => exact isFalse id

/-- A per-constraint vertex-sign assignment `ξ_{(j, b), i} ∈ {±1}`. (Definition 17) -/
abbrev SignAssignment (r c n : ℕ) : Type :=
  Fin c × Fin n → Fin r → ℤˣ

/-- The trivial (all-`+1`) sign assignment (unsigned additive lift). -/
def trivialSign (r c n : ℕ) : SignAssignment r c n :=
  fun _ _ ↦ 1

/-- The signed edge weight `ξ_{f, i} ξ_{f, i'} A_j[i, i']` contributed by constraint `f = (j, b)`
between variable groups `i` and `i'`. (Definitions 12 and 17) -/
def signedAtomWeight {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (ξ : SignAssignment r c n) (j : Fin c) (b : Fin n) (i i' : Fin r) : ℝ :=
  ((ξ (j, b) i : ℤ) : ℝ) * ((ξ (j, b) i' : ℤ) : ℝ) * A j i i'

theorem signedAtomWeight_eq {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (ξ : SignAssignment r c n) (j : Fin c) (b : Fin n) (i i' : Fin r) :
    signedAtomWeight A ξ j b i i' =
      ((ξ (j, b) i : ℤ) : ℝ) * ((ξ (j, b) i' : ℤ) : ℝ) * A j i i' := by
  unfold signedAtomWeight
  rfl

/-- Adjacency matrix `A_I` of the signed additive lift instance graph `I = A(H, ξ)` on vertex set
`Fin r × Fin n`. (Definitions 12 and 17) -/
def instanceAdjMatrix {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
  Matrix.of fun u v ↦
    ∑ j : Fin c,
      if H u.1 j u.2 = H v.1 j v.2 then
        signedAtomWeight A ξ j (H u.1 j u.2) u.1 v.1
      else 0

theorem instanceAdjMatrix_apply {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) (u v : Fin r × Fin n) :
    instanceAdjMatrix A H ξ u v =
      ∑ j : Fin c,
        if H u.1 j u.2 = H v.1 j v.2 then
          signedAtomWeight A ξ j (H u.1 j u.2) u.1 v.1
        else 0 := by
  unfold instanceAdjMatrix
  rfl

theorem instanceAdjMatrix_isSymm {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ j, (A j).IsSymm) (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    (instanceAdjMatrix A H ξ).IsSymm := by
  ext u v
  rw [Matrix.transpose_apply, instanceAdjMatrix_apply, instanceAdjMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h1 h2 h2
  · simp only [signedAtomWeight_eq, h1]
    have hAsym : A j v.1 u.1 = A j u.1 v.1 := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hA j) u.1) v.1
    rw [hAsym]
    ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem instanceAdjMatrix_isHermitian {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ j, (A j).IsSymm) (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    (instanceAdjMatrix A H ξ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact instanceAdjMatrix_isSymm hA H ξ

/-- Undirected nonzero edges of the instance graph `A(H, ξ)`, indexed by constraint `(j, b)` and
ordered atom edge `(i, i')` with `i < i'` and `A j i i' ≠ 0`. -/
@[ext]
structure InstanceEdge {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) where
  /-- Constraint group index. -/
  grp : Fin c
  /-- Lifted copy of the constraint vertex. -/
  copy : Fin n
  /-- Smaller variable group index in the atom. -/
  src : Fin r
  /-- Larger variable group index in the atom. -/
  tgt : Fin r
  /-- Canonical orientation `src < tgt` to avoid double-counting undirected edges. -/
  lt : src < tgt
  /-- The atom has a nonzero edge between `src` and `tgt`. -/
  nonzero : A grp src tgt ≠ 0

noncomputable instance InstanceEdge.instFintype {r c n : ℕ}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) :
    Fintype (InstanceEdge (n := n) A) := by
  classical
  refine Fintype.ofEquiv
    { p : Fin c × Fin n × Fin r × Fin r // p.2.2.1 < p.2.2.2 ∧ A p.1 p.2.2.1 p.2.2.2 ≠ 0 }
    ⟨fun p ↦ ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1, p.2.2⟩,
      fun e ↦ ⟨(e.grp, e.copy, e.src, e.tgt), e.lt, e.nonzero⟩,
      fun p ↦ by cases p; rfl, fun e ↦ by cases e; rfl⟩

/-- The `TwoXORInstance` associated to an additive lift `I = A(H, ξ)`. (Definitions 12 & 17) -/
noncomputable def instanceTwoXOR {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    TwoXORInstance (Fin r × Fin n) (InstanceEdge (n := n) A) where
  endpoints e := ((e.src, (H e.src e.grp).symm e.copy), (e.tgt, (H e.tgt e.grp).symm e.copy))
  loopless e h := e.lt.ne (congr_arg Prod.fst h)
  wt e := signedAtomWeight A ξ e.grp e.copy e.src e.tgt

/-- The adjacency matrix of `instanceTwoXOR A H ξ` agrees with `instanceAdjMatrix A H ξ`. -/
theorem instanceTwoXOR_adjMatrix {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ j, (A j).IsSymm) (hdiag : ∀ j i, A j i i = 0)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    (instanceTwoXOR A H ξ).adjMatrix = instanceAdjMatrix A H ξ := by
  classical
  ext u v
  rw [TwoXORInstance.adjMatrix_apply, instanceAdjMatrix_apply]
  rcases lt_trichotomy u.1 v.1 with hlt | heq | hgt
  · let I := instanceTwoXOR A H ξ
    have h_rhs_sum :
        ∑ e : InstanceEdge (n := n) A,
          ((if I.endpoints e = (u, v) then I.wt e else 0) +
           (if I.endpoints e = (v, u) then I.wt e else 0)) =
        ∑ e : InstanceEdge (n := n) A,
          if I.endpoints e = (u, v) then I.wt e else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hne : I.endpoints e ≠ (v, u) := by
        intro h
        have h1 : e.src = v.1 := congr_arg (fun p ↦ p.1.1) h
        have h2 : e.tgt = u.1 := congr_arg (fun p ↦ p.2.1) h
        exact absurd (h1 ▸ h2 ▸ e.lt) (not_lt.mpr hlt.le)
      simp [hne]
    rw [h_rhs_sum]
    have hmatch :
        ∀ j : Fin c,
          (∑ e ∈ Finset.univ.filter (fun e : InstanceEdge (n := n) A ↦ e.grp = j),
            if I.endpoints e = (u, v) then I.wt e else 0) =
          if H u.1 j u.2 = H v.1 j v.2 then
            signedAtomWeight A ξ j (H u.1 j u.2) u.1 v.1
          else 0 := by
      intro j
      by_cases hH : H u.1 j u.2 = H v.1 j v.2
      · by_cases hnz : A j u.1 v.1 ≠ 0
        · let e₀ : InstanceEdge (n := n) A := ⟨j, H u.1 j u.2, u.1, v.1, hlt, hnz⟩
          rw [Finset.sum_eq_single e₀]
          · have hep : I.endpoints e₀ = (u, v) := by
              refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
              · simp [I, instanceTwoXOR, e₀]
              · simp [I, instanceTwoXOR, e₀, hH]
            simp only [hep, ite_true]
            split_ifs
            rfl
          · intro e he hne
            have hgrp : e.grp = j := (Finset.mem_filter.mp he).2
            have hne_ep : I.endpoints e ≠ (u, v) := by
              intro hep
              apply hne
              have hs : e.src = u.1 := congr_arg (fun p ↦ p.1.1) hep
              have ht : e.tgt = v.1 := congr_arg (fun p ↦ p.2.1) hep
              have hc : (H e.src e.grp).symm e.copy = u.2 := congr_arg (fun p ↦ p.1.2) hep
              have hcopy : e.copy = H u.1 j u.2 := by
                rw [hs, hgrp] at hc
                exact (Equiv.symm_apply_eq _).mp hc
              exact InstanceEdge.ext hgrp hcopy hs ht
            simp [hne_ep]
          · intro hmem
            exfalso
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, rfl⟩)
        · push Not at hnz
          simp only [hH, ite_true, signedAtomWeight_eq, hnz, mul_zero]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hgrp : e.grp = j := (Finset.mem_filter.mp he).2
          have hne_ep : I.endpoints e ≠ (u, v) := by
            intro hep
            have hs : e.src = u.1 := congr_arg (fun p ↦ p.1.1) hep
            have ht : e.tgt = v.1 := congr_arg (fun p ↦ p.2.1) hep
            exact e.nonzero (by rw [hgrp, hs, ht]; exact hnz)
          simp [hne_ep]
      · simp only [hH, ite_false]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hgrp : e.grp = j := (Finset.mem_filter.mp he).2
        have hne_ep : I.endpoints e ≠ (u, v) := by
          intro hep
          have hs : e.src = u.1 := congr_arg (fun p ↦ p.1.1) hep
          have ht : e.tgt = v.1 := congr_arg (fun p ↦ p.2.1) hep
          have hc1 : (H e.src e.grp).symm e.copy = u.2 := congr_arg (fun p ↦ p.1.2) hep
          have hc2 : (H e.tgt e.grp).symm e.copy = v.2 := congr_arg (fun p ↦ p.2.2) hep
          rw [hs, hgrp] at hc1
          rw [ht, hgrp] at hc2
          have hb1 := (Equiv.symm_apply_eq _).mp hc1
          have hb2 := (Equiv.symm_apply_eq _).mp hc2
          exact hH (hb1.symm.trans hb2)
        simp [hne_ep]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : InstanceEdge (n := n) A ↦ e.grp)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun j _ ↦ hmatch j
  · let I := instanceTwoXOR A H ξ
    have h_lhs :
        ∑ e : InstanceEdge (n := n) A,
          ((if I.endpoints e = (u, v) then I.wt e else 0) +
           (if I.endpoints e = (v, u) then I.wt e else 0)) =
        0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have h1 : I.endpoints e ≠ (u, v) := fun h ↦
        e.lt.ne ((congr_arg (fun p ↦ p.1.1) h).trans (heq.trans (congr_arg (fun p ↦ p.2.1) h).symm))
      have h2 : I.endpoints e ≠ (v, u) := fun h ↦
        e.lt.ne ((congr_arg (fun p ↦ p.1.1) h).trans
          (heq.symm.trans (congr_arg (fun p ↦ p.2.1) h).symm))
      simp [h1, h2]
    rw [h_lhs]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [signedAtomWeight_eq, heq, hdiag]
  · let I := instanceTwoXOR A H ξ
    have h_rhs_sum :
        ∑ e : InstanceEdge (n := n) A,
          ((if I.endpoints e = (u, v) then I.wt e else 0) +
           (if I.endpoints e = (v, u) then I.wt e else 0)) =
        ∑ e : InstanceEdge (n := n) A,
          if I.endpoints e = (v, u) then I.wt e else 0 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hne : I.endpoints e ≠ (u, v) := by
        intro h
        have h1 : e.src = u.1 := congr_arg (fun p ↦ p.1.1) h
        have h2 : e.tgt = v.1 := congr_arg (fun p ↦ p.2.1) h
        exact absurd (h1 ▸ h2 ▸ e.lt) (not_lt.mpr hgt.le)
      simp [hne]
    rw [h_rhs_sum]
    have hmatch :
        ∀ j : Fin c,
          (∑ e ∈ Finset.univ.filter (fun e : InstanceEdge (n := n) A ↦ e.grp = j),
            if I.endpoints e = (v, u) then I.wt e else 0) =
          if H u.1 j u.2 = H v.1 j v.2 then
            signedAtomWeight A ξ j (H u.1 j u.2) u.1 v.1
          else 0 := by
      intro j
      have hAsym : A j v.1 u.1 = A j u.1 v.1 := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hA j) u.1) v.1
      by_cases hH : H u.1 j u.2 = H v.1 j v.2
      · by_cases hnz : A j v.1 u.1 ≠ 0
        · let e₀ : InstanceEdge (n := n) A := ⟨j, H u.1 j u.2, v.1, u.1, hgt, hnz⟩
          rw [Finset.sum_eq_single e₀]
          · have hep : I.endpoints e₀ = (v, u) := by
              refine Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_)
              · simp [I, instanceTwoXOR, e₀, hH]
              · simp [I, instanceTwoXOR, e₀]
            simp only [hep, ite_true]
            split_ifs
            simp only [I, instanceTwoXOR, e₀, signedAtomWeight_eq, hAsym]
            ring
          · intro e he hne
            have hgrp : e.grp = j := (Finset.mem_filter.mp he).2
            have hne_ep : I.endpoints e ≠ (v, u) := by
              intro hep
              apply hne
              have hs : e.src = v.1 := congr_arg (fun p ↦ p.1.1) hep
              have ht : e.tgt = u.1 := congr_arg (fun p ↦ p.2.1) hep
              have hc : (H e.tgt e.grp).symm e.copy = u.2 := congr_arg (fun p ↦ p.2.2) hep
              have hcopy : e.copy = H u.1 j u.2 := by
                rw [ht, hgrp] at hc
                exact (Equiv.symm_apply_eq _).mp hc
              exact InstanceEdge.ext hgrp hcopy hs ht
            simp [hne_ep]
          · intro hmem
            exfalso
            exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, rfl⟩)
        · push Not at hnz
          simp only [hH, ite_true, signedAtomWeight_eq, ← hAsym, hnz, mul_zero]
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hgrp : e.grp = j := (Finset.mem_filter.mp he).2
          have hne_ep : I.endpoints e ≠ (v, u) := by
            intro hep
            have hs : e.src = v.1 := congr_arg (fun p ↦ p.1.1) hep
            have ht : e.tgt = u.1 := congr_arg (fun p ↦ p.2.1) hep
            exact e.nonzero (by rw [hgrp, hs, ht]; exact hnz)
          simp [hne_ep]
      · simp only [hH, ite_false]
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hgrp : e.grp = j := (Finset.mem_filter.mp he).2
        have hne_ep : I.endpoints e ≠ (v, u) := by
          intro hep
          have hs : e.src = v.1 := congr_arg (fun p ↦ p.1.1) hep
          have ht : e.tgt = u.1 := congr_arg (fun p ↦ p.2.1) hep
          have hc1 : (H e.src e.grp).symm e.copy = v.2 := congr_arg (fun p ↦ p.1.2) hep
          have hc2 : (H e.tgt e.grp).symm e.copy = u.2 := congr_arg (fun p ↦ p.2.2) hep
          rw [hs, hgrp] at hc1
          rw [ht, hgrp] at hc2
          have hb1 := (Equiv.symm_apply_eq _).mp hc1
          have hb2 := (Equiv.symm_apply_eq _).mp hc2
          exact hH (hb2.symm.trans hb1)
        simp [hne_ep]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : InstanceEdge (n := n) A ↦ e.grp)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun j _ ↦ hmatch j

/-- Number of undirected edges in `instanceTwoXOR A H ξ` for `±1`-weighted two-eigenvalue atoms:
`2 · |E| = |V| · c · (-lam₁ * lam₂)`. -/
theorem two_mul_card_instanceEdge {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {lam₁ lam₂ : ℝ} (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) :
    2 * (Fintype.card (InstanceEdge (n := n) A) : ℝ) =
      ((r * n : ℕ) : ℝ) * (c : ℝ) * (-(lam₁ * lam₂)) := by
  classical
  let D := { p : Fin c × Fin n × Fin r × Fin r // A p.1 p.2.2.1 p.2.2.2 ≠ 0 }
  have hcardD : (Fintype.card D : ℝ) = ((r * n : ℕ) : ℝ) * (c : ℝ) * (-(lam₁ * lam₂)) := by
    have h1 : Fintype.card D =
        ∑ j : Fin c, ∑ _b : Fin n, ∑ v : Fin r,
          (Finset.univ.filter fun u : Fin r ↦ A j u v ≠ 0).card := by
      trans ∑ j : Fin c, ∑ _b : Fin n, ∑ v : Fin r, ∑ u : Fin r,
          if A j u v ≠ 0 then 1 else 0
      · simp only [D, Fintype.card_subtype, Finset.card_filter]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.card_filter]
    rw [h1]
    push_cast
    simp_rw [(hA _).card_neighbors_eq (hpm _)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2E : 2 * Fintype.card (InstanceEdge (n := n) A) = Fintype.card D := by
    have heqv : (InstanceEdge (n := n) A ⊕ InstanceEdge (n := n) A) ≃ D :=
      { toFun := fun s ↦ match s with
          | Sum.inl e => ⟨(e.grp, e.copy, e.src, e.tgt), e.nonzero⟩
          | Sum.inr e => ⟨(e.grp, e.copy, e.tgt, e.src), by
              rw [(hA e.grp).apply_symm e.tgt e.src]; exact e.nonzero⟩
        invFun := fun p ↦
          if hlt : p.1.2.2.1 < p.1.2.2.2 then
            Sum.inl ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, hlt, p.2⟩
          else
            Sum.inr ⟨p.1.1, p.1.2.1, p.1.2.2.2, p.1.2.2.1,
              lt_of_le_of_ne (not_lt.mp hlt)
                (fun heq ↦ p.2 (by rw [heq]; exact (hA p.1.1).diag_zero _)),
              by rw [(hA p.1.1).apply_symm]; exact p.2⟩
        left_inv := fun s ↦ by
          cases s with
          | inl e => simp [e.lt]
          | inr e =>
            have hnot : ¬ e.tgt < e.src := not_lt.mpr e.lt.le
            simp [hnot]
        right_inv := fun p ↦ by
          dsimp
          split_ifs <;> rfl }
    have hc := Fintype.card_congr heqv
    rw [Fintype.card_sum, ← two_mul] at hc
    exact hc
  rw [← hcardD, ← h2E]
  push_cast
  rfl

/-- Directed nonzero edges (darts) of the instance graph `A(H, ξ)`. (Definition 20) -/
@[ext]
structure InstanceDart {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) where
  /-- Constraint group index. -/
  grp : Fin c
  /-- Lifted copy of the constraint vertex. -/
  copy : Fin n
  /-- Source variable group in the atom. -/
  src : Fin r
  /-- Target variable group in the atom. -/
  tgt : Fin r
  /-- The atom has a nonzero edge between `src` and `tgt`. -/
  nonzero : A grp src tgt ≠ 0

instance InstanceDart.instDecidableEq {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) :
    DecidableEq (InstanceDart (n := n) A) := fun d₁ d₂ ↦
  if h : d₁.grp = d₂.grp ∧ d₁.copy = d₂.copy ∧ d₁.src = d₂.src ∧ d₁.tgt = d₂.tgt then
    isTrue (InstanceDart.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  else
    isFalse fun heq ↦ h ⟨congr_arg InstanceDart.grp heq, congr_arg InstanceDart.copy heq,
      congr_arg InstanceDart.src heq, congr_arg InstanceDart.tgt heq⟩

noncomputable instance InstanceDart.instFintype {r c n : ℕ}
    (A : Fin c → Matrix (Fin r) (Fin r) ℝ) :
    Fintype (InstanceDart (n := n) A) := by
  classical
  refine Fintype.ofEquiv
    { p : Fin c × Fin n × Fin r × Fin r // A p.1 p.2.2.1 p.2.2.2 ≠ 0 }
    ⟨fun p ↦ ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2⟩,
      fun d ↦ ⟨(d.grp, d.copy, d.src, d.tgt), d.nonzero⟩,
      fun p ↦ by cases p; rfl, fun d ↦ by cases d; rfl⟩

/-- Source variable vertex of a dart in lift `H`. -/
def InstanceDart.srcVertex {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (d : InstanceDart (n := n) A) (H : ConstraintLift r c n) : Fin r × Fin n :=
  (d.src, (H d.src d.grp).symm d.copy)

theorem InstanceDart.srcVertex_eq {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (d : InstanceDart (n := n) A) (H : ConstraintLift r c n) :
    d.srcVertex H = (d.src, (H d.src d.grp).symm d.copy) := by
  unfold InstanceDart.srcVertex; rfl

/-- Target variable vertex of a dart in lift `H`. -/
def InstanceDart.tgtVertex {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (d : InstanceDart (n := n) A) (H : ConstraintLift r c n) : Fin r × Fin n :=
  (d.tgt, (H d.tgt d.grp).symm d.copy)

theorem InstanceDart.tgtVertex_eq {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (d : InstanceDart (n := n) A) (H : ConstraintLift r c n) :
    d.tgtVertex H = (d.tgt, (H d.tgt d.grp).symm d.copy) := by
  unfold InstanceDart.tgtVertex; rfl

/-- Signed edge weight of a dart under sign assignment `ξ`. -/
def InstanceDart.weight {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (d : InstanceDart (n := n) A) (ξ : SignAssignment r c n) : ℝ :=
  signedAtomWeight A ξ d.grp d.copy d.src d.tgt

theorem InstanceDart.weight_eq {r c n : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (d : InstanceDart (n := n) A) (ξ : SignAssignment r c n) :
    d.weight ξ = signedAtomWeight A ξ d.grp d.copy d.src d.tgt := by
  unfold InstanceDart.weight; rfl

/-- Nomadic walk matrix `B` indexed by directed edges `InstanceDart A`. (Definition 20) -/
def nomadicMatrix {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    Matrix (InstanceDart (n := n) A) (InstanceDart (n := n) A) ℝ :=
  Matrix.of fun d₁ d₂ ↦
    if d₁.tgtVertex H = d₂.srcVertex H ∧ d₁.grp ≠ d₂.grp then d₂.weight ξ else 0

theorem nomadicMatrix_apply {r c n : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n)
    (d₁ d₂ : InstanceDart (n := n) A) :
    nomadicMatrix A H ξ d₁ d₂ =
      if d₁.tgtVertex H = d₂.srcVertex H ∧ d₁.grp ≠ d₂.grp then d₂.weight ξ else 0 := by
  unfold nomadicMatrix
  rfl

/-- Unsigned base nomadic walk matrix `|B₁|` for the `1`-lift `K_{r,c}` with all nonzero edge
weights replaced by `+1`. (Theorem 22 / Theorem 60) -/
def absBaseNomadicMatrix {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) :
    Matrix (InstanceDart (n := 1) A) (InstanceDart (n := 1) A) ℝ :=
  Matrix.of fun d₁ d₂ ↦
    if d₁.tgt = d₂.src ∧ d₁.grp ≠ d₂.grp then 1 else 0

theorem absBaseNomadicMatrix_apply {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (d₁ d₂ : InstanceDart (n := 1) A) :
    absBaseNomadicMatrix A d₁ d₂ = if d₁.tgt = d₂.src ∧ d₁.grp ≠ d₂.grp then 1 else 0 := by
  unfold absBaseNomadicMatrix
  rfl

/-! ### Random additive lifts and 1-wise edge-uniform negations (Definitions 15 & 17) -/

/-- Uniform distribution on all `n`-fold lifts of `K_{r,c}`. (Definition 15) -/
noncomputable def randomLiftPMF (r c n : ℕ) : PMF (ConstraintLift r c n) :=
  Cslib.Probability.PMF.uniformOfFintype (ConstraintLift r c n)

/-- Point mass of the uniform lift distribution `randomLiftPMF r c n`. -/
theorem randomLiftPMF_apply (r c n : ℕ) (H : ConstraintLift r c n) :
    randomLiftPMF r c n H = (Fintype.card (ConstraintLift r c n) : ENNReal)⁻¹ := by
  simp [randomLiftPMF, Cslib.Probability.PMF.uniformOfFintype_apply]

/-- A per-constraint vertex-sign law `ν` for atoms `A` is *1-wise edge-uniform* if for every
constraint group `j` and every nonzero edge `{i, i'}` of `A j`, the induced edge sign
`ξ_i · ξ_{i'}` has expectation `0` (equivalently, equals `+1` and `-1` with probability `1/2`).
(Repaired Definition 17; subsumes both variable negations and bipartite constraint negations.) -/
def IsEdgeUniformNegationLaw {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ)
    (ν : Fin c → PMF (Fin r → ℤˣ)) : Prop :=
  ∀ (j : Fin c) (i i' : Fin r), A j i i' ≠ 0 →
    ∑ s : Fin r → ℤˣ, (ν j s).toReal * ((s i : ℤ) : ℝ) * ((s i' : ℤ) : ℝ) = 0

theorem IsEdgeUniformNegationLaw.sum_eq_zero {r c : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {ν : Fin c → PMF (Fin r → ℤˣ)} (hν : IsEdgeUniformNegationLaw A ν)
    (j : Fin c) {i i' : Fin r} (hnz : A j i i' ≠ 0) :
    ∑ s : Fin r → ℤˣ, (ν j s).toReal * ((s i : ℤ) : ℝ) * ((s i' : ℤ) : ℝ) = 0 :=
  hν j i i' hnz

/-- Joint probability mass function of a random `n`-fold lift `H` together with independent
per-constraint vertex-sign negations drawn from `ν j` at every constraint `(j, b)`.
(Definitions 15 & 17) -/
noncomputable def randomSignedLiftPMF {r c : ℕ} (ν : Fin c → PMF (Fin r → ℤˣ)) (n : ℕ) :
    PMF (ConstraintLift r c n × SignAssignment r c n) :=
  ⟨fun p ↦ (randomLiftPMF r c n p.1) * ∏ f : Fin c × Fin n, ν f.1 (p.2 f), by
    have hsum_sign :
        ∑ ξ : SignAssignment r c n, ∏ f : Fin c × Fin n, ν f.1 (ξ f) = 1 := by
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun f _ ↦ ?_
      simpa [tsum_fintype] using (ν f.1).tsum_coe
    have hsum_pair :
        ∑ p : ConstraintLift r c n × SignAssignment r c n,
          randomLiftPMF r c n p.1 * ∏ f : Fin c × Fin n, ν f.1 (p.2 f) = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hsum_sign, mul_one]
      simpa [tsum_fintype] using (randomLiftPMF r c n).tsum_coe
    rw [← hsum_pair]
    exact hasSum_fintype _⟩

theorem randomSignedLiftPMF_apply {r c : ℕ} (ν : Fin c → PMF (Fin r → ℤˣ)) (n : ℕ)
    (H : ConstraintLift r c n) (ξ : SignAssignment r c n) :
    randomSignedLiftPMF ν n (H, ξ) =
      randomLiftPMF r c n H * ∏ f : Fin c × Fin n, ν f.1 (ξ f) := by
  unfold randomSignedLiftPMF
  rfl

/-- The variable-negation law: independent uniformly random `±1` sign on each variable slot. -/
noncomputable def variableNegationLaw (r c : ℕ) : Fin c → PMF (Fin r → ℤˣ) :=
  fun _ ↦ Cslib.Probability.PMF.uniformOfFintype (Fin r → ℤˣ)

/-- The variable-negation law is 1-wise edge-uniform for every loopless family of atoms. -/
theorem isEdgeUniformNegationLaw_variableNegationLaw {r c : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (hdiag : ∀ j i, A j i i = 0) :
    IsEdgeUniformNegationLaw A (variableNegationLaw r c) := by
  intro j i i' hnz
  have hne : i ≠ i' := fun h ↦ hnz (by rw [h]; exact hdiag j i')
  let flip : (Fin r → ℤˣ) ≃ (Fin r → ℤˣ) :=
    { toFun := fun s k ↦ if k = i then -s k else s k
      invFun := fun s k ↦ if k = i then -s k else s k
      left_inv := fun s ↦ by funext k; dsimp; split_ifs <;> simp
      right_inv := fun s ↦ by funext k; dsimp; split_ifs <;> simp }
  have hsum_neg :
      ∑ s : Fin r → ℤˣ,
        (variableNegationLaw r c j s).toReal * ((s i : ℤ) : ℝ) * ((s i' : ℤ) : ℝ) =
      -(∑ s : Fin r → ℤˣ,
        (variableNegationLaw r c j s).toReal * ((s i : ℤ) : ℝ) * ((s i' : ℤ) : ℝ)) := by
    conv_lhs => rw [← Equiv.sum_comp flip]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hp : (variableNegationLaw r c j (flip s)).toReal =
        (variableNegationLaw r c j s).toReal := by
      simp [variableNegationLaw, Cslib.Probability.PMF.uniformOfFintype_apply]
    rw [hp]
    simp only [flip, Equiv.coe_fn_mk, ite_true, hne.symm, ite_false, Units.val_neg, Int.cast_neg]
    ring
  linarith

/-- The constraint-negation law on bipartite atoms: negate all vertices on one side of the
bipartition with probability `1/2`, which negates every cross-edge uniformly. -/
noncomputable def bipartiteConstraintNegationLaw {r c : ℕ} (side : Fin c → Fin r → Bool) :
    Fin c → PMF (Fin r → ℤˣ) :=
  fun j ↦ (Cslib.Probability.PMF.uniformOfFintype ℤˣ).map fun σ i ↦ if side j i then σ else 1

/-- Bipartite constraint negation is 1-wise edge-uniform whenever every edge crosses the
bipartition. -/
theorem isEdgeUniformNegationLaw_bipartiteConstraint {r c : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (side : Fin c → Fin r → Bool)
    (hbip : ∀ j i i', A j i i' ≠ 0 → side j i ≠ side j i') :
    IsEdgeUniformNegationLaw A (bipartiteConstraintNegationLaw side) := by
  intro j i i' hnz
  have hne : side j i ≠ side j i' := hbip j i i' hnz
  let f : ℤˣ → (Fin r → ℤˣ) := fun σ k ↦ if side j k then σ else 1
  have hf_exp : ∀ s : Fin r → ℤˣ,
      (bipartiteConstraintNegationLaw side j s).toReal =
        ∑ σ : ℤˣ,
          if s = f σ then ((Cslib.Probability.PMF.uniformOfFintype ℤˣ σ).toReal) else 0 := by
    intro s
    simp only [bipartiteConstraintNegationLaw, PMF.map_apply, tsum_fintype, f]
    rw [ENNReal.toReal_sum (fun σ _ ↦ by
      split_ifs
      · exact (Cslib.Probability.PMF.uniformOfFintype ℤˣ).apply_ne_top σ
      · simp)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hf_exp, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ σ : ℤˣ,
      ∑ s : Fin r → ℤˣ,
        (if s = f σ then (Cslib.Probability.PMF.uniformOfFintype ℤˣ σ).toReal else 0) *
          ((s i : ℤ) : ℝ) * ((s i' : ℤ) : ℝ) =
      (Cslib.Probability.PMF.uniformOfFintype ℤˣ σ).toReal * ((σ : ℤ) : ℝ) := by
    intro σ
    rw [Finset.sum_eq_single (f σ)]
    · simp only [ite_true, f]
      cases hi : side j i <;> cases hi' : side j i'
      · exact absurd (hi.trans hi'.symm) hne
      · simp
      · simp
      · exact absurd (hi.trans hi'.symm) hne
    · intro s _ hs; simp [hs]
    · simp
  simp_rw [hinner]
  have hcard : Fintype.card ℤˣ = 2 := by decide
  simp_rw [show ∀ σ : ℤˣ, (Cslib.Probability.PMF.uniformOfFintype ℤˣ σ).toReal = (1 / 2 : ℝ) from
    fun σ ↦ by simp [Cslib.Probability.PMF.uniformOfFintype_apply, hcard]]
  have hsumZ : (∑ σ : ℤˣ, ((σ : ℤ) : ℝ)) = 0 := by
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} by decide, Finset.sum_pair (by decide)]; norm_num
  rw [← Finset.mul_sum, hsumZ, mul_zero]

end Papers.lipics_stacs_2020_50
