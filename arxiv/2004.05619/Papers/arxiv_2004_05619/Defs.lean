module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Relations among Open-loop
   Control Ability, Control Strategy Space and Closed-loop Performance for Linear Discrte-time
   Systems", arXiv:2004.05619 (v1), https://arxiv.org/abs/2004.05619v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions, Normalization, Input Constraints, and Controllability Regions (§2–§3)

This module formalizes Sections 2 and 3 of Mingwang Zhao, *"Relations among Open-loop Control
Ability, Control Strategy Space and Closed-loop Performance for Linear Discrte-time Systems"*
(`arXiv:2004.05619v1`):

1. **Linear Discrete-Time (LDT) Systems** (`eq:a0201`), the $N$-step controllability matrix $P_N$
   (`eq:a0202`), the $N$-step controllability Gramian $G_N$ (`eq:a0203`), and the state
   controllability rank/Gramian criteria on canonical `PaperLib` carriers
   (`Matrix.controlTrajectory`, `Matrix.controllabilityGramian`, `Matrix.IsControllable`,
   `Matrix.controllabilityRank`).
2. **Variable and System Model Normalization** (§2.1, `eq;a0304`, `eq;a0305`,
   `eq:a0206`–`eq:a0211`): input scaling $\Sigma(A, u^* B)$ and joint state-input diagonal
   similarity scaling $\Sigma(P^{-1} A P, u^* P^{-1} B)$, together with trajectory covariance,
   unit-interval domain equivalence $[-u^*, u^*] \leftrightarrow [-1, 1]$, and preservation of
   controllability.
3. **Input Amplitude, Fuel, and Energy Constraints** (§2.2, `eq:a0212`–`eq:a0217`):
   instantaneous amplitude constraints $U_{a,p}$, total horizon constraints $U_{t,p}$, single-input
   reduction (`eq:a0214`), and the unit amplitude ($U_{a,\infty}$), unit total fuel ($U_{t,1}$),
   and unit total energy ($U_{t,2}$) constraint sets.
4. **Controllability Regions** (§3, `eq:a0218`–`eq:a0221`):
   the narrow controllability (recover) region $R^c_*(N)$ (`eq:a0218`), the reachability region
   $R^d_*(N)$ (`eq:a0219`), the broad controllability region $R_*(N)$ (`eq:a0221`), the
   duality transformation $R^c_*(N)|_A = A^{-1} R^d_*(N)|_{A^{-1}}$ (`eq:a0220`), the unit-input
   controllability region $R(N) = R_{a,\infty}(N)$, and their convexity and central symmetry.
-/

public section

namespace Papers.arxiv_2004_05619

open Matrix BigOperators Set

variable {n r : Type*}

/-! ## §2 Linear Discrete-Time (LDT) Systems, Controllability Matrix, and Gramian -/

/-- A linear discrete-time (LDT) dynamical system $x_{k+1} = A x_k + B u_k$ (`eq:a0201`,
`paper03v3.tex:183`) with state dimension indexed by `n` and input dimension indexed by `r`. -/
@[ext]
structure LDTSystem (n r : Type*) where
  /-- The state transition matrix $A \in \mathbb{R}^{n \times n}$. -/
  A : Matrix n n ℝ
  /-- The input matrix $B \in \mathbb{R}^{n \times r}$. -/
  B : Matrix n r ℝ

/-- The state trajectory $x_k$ of an LDT system $\Sigma(A, B)$ from initial state $x_0$ under
input sequence $u : \mathbb{N} \to r \to \mathbb{R}$ (`eq:a0201`), delegating to the canonical
`Matrix.controlTrajectory` carrier. -/
def LDTSystem.trajectory [Fintype n] [Fintype r] (sys : LDTSystem n r)
    (x₀ : n → ℝ) (u : ℕ → r → ℝ) (k : ℕ) : n → ℝ :=
  Matrix.controlTrajectory sys.A sys.B x₀ u k

theorem LDTSystem.trajectory_def [Fintype n] [Fintype r] (sys : LDTSystem n r)
    (x₀ : n → ℝ) (u : ℕ → r → ℝ) (k : ℕ) :
    sys.trajectory x₀ u k = Matrix.controlTrajectory sys.A sys.B x₀ u k := by rfl

@[simp]
theorem LDTSystem.trajectory_zero [Fintype n] [Fintype r] (sys : LDTSystem n r)
    (x₀ : n → ℝ) (u : ℕ → r → ℝ) :
    sys.trajectory x₀ u 0 = x₀ := by rfl

@[simp]
theorem LDTSystem.trajectory_succ [Fintype n] [Fintype r] (sys : LDTSystem n r)
    (x₀ : n → ℝ) (u : ℕ → r → ℝ) (k : ℕ) :
    sys.trajectory x₀ u (k + 1) = sys.A *ᵥ sys.trajectory x₀ u k + sys.B *ᵥ u k := by rfl

/-- Closed-form variation-of-constants expansion for the LDT system trajectory (`eq:a0201`):
$x_N = A^N x_0 + \sum_{k=0}^{N-1} A^{N-1-k} B u_k$. -/
theorem LDTSystem.trajectory_eq_pow_add_sum [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (x₀ : n → ℝ) (u : ℕ → r → ℝ) (N : ℕ) :
    sys.trajectory x₀ u N =
      (sys.A ^ N) *ᵥ x₀ + ∑ k ∈ Finset.range N, (sys.A ^ (N - 1 - k) * sys.B) *ᵥ u k :=
  Matrix.controlTrajectory_eq_pow_add_sum sys.A sys.B x₀ u N

/-- The $N$-step controllability matrix $P_N = [B, AB, \dots, A^{N-1} B]$ (`eq:a0202`,
`paper03v3.tex:192`), indexed over `Fin N × r`. -/
def LDTSystem.controllabilityMatrixAt [Fintype n] [DecidableEq n]
    (sys : LDTSystem n r) (N : ℕ) : Matrix n (Fin N × r) ℝ :=
  Matrix.of fun i (p : Fin N × r) ↦ (sys.A ^ (p.1 : ℕ) * sys.B) i p.2

theorem LDTSystem.controllabilityMatrixAt_def [Fintype n] [DecidableEq n]
    (sys : LDTSystem n r) (N : ℕ) :
    sys.controllabilityMatrixAt N =
      Matrix.of fun i (p : Fin N × r) ↦ (sys.A ^ (p.1 : ℕ) * sys.B) i p.2 := by rfl

@[simp]
theorem LDTSystem.controllabilityMatrixAt_apply [Fintype n] [DecidableEq n]
    (sys : LDTSystem n r) (N : ℕ) (i : n) (p : Fin N × r) :
    sys.controllabilityMatrixAt N i p = (sys.A ^ (p.1 : ℕ) * sys.B) i p.2 := by rfl

/-- At horizon $N = \mathrm{card}(n)$, `controllabilityMatrixAt` coincides with the canonical
Kalman `Matrix.controllabilityMatrix sys.A sys.B`. -/
theorem LDTSystem.controllabilityMatrixAt_card [Fintype n] [DecidableEq n]
    (sys : LDTSystem n r) :
    sys.controllabilityMatrixAt (Fintype.card n) = Matrix.controllabilityMatrix sys.A sys.B := by
  rfl

/-- The $N$-step controllability Gramian matrix
$G_N = \sum_{i=0}^{N-1} A^i B (A^i B)^T$ (`eq:a0203`, `paper03v3.tex:194`), delegating to the
canonical `Matrix.controllabilityGramian` carrier. -/
def LDTSystem.controllabilityGramianAt [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) : Matrix n n ℝ :=
  Matrix.controllabilityGramian sys.A sys.B N

theorem LDTSystem.controllabilityGramianAt_def [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) :
    sys.controllabilityGramianAt N =
      ∑ k ∈ Finset.range N, (sys.A ^ k * sys.B) * (sys.A ^ k * sys.B)ᵀ :=
  Matrix.controllabilityGramian_def sys.A sys.B N

/-- State controllability of the LDT system $\Sigma(A, B)$, delegating to the canonical
`Matrix.IsControllable sys.A sys.B`. -/
def LDTSystem.IsControllable [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) : Prop :=
  Matrix.IsControllable sys.A sys.B

@[simp]
theorem LDTSystem.isControllable_iff [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) :
    sys.IsControllable ↔ Matrix.IsControllable sys.A sys.B := Iff.rfl

/-- The controllability index (rank of the controllable subspace) $n_c = \mathrm{rank}(P_n)$
(`paper03v3.tex:196, 334`), delegating to `Matrix.controllabilityRank sys.A sys.B`. -/
noncomputable def LDTSystem.controllabilityIndex [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) : ℕ :=
  Matrix.controllabilityRank sys.A sys.B

theorem LDTSystem.controllabilityIndex_def [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) :
    sys.controllabilityIndex = Matrix.controllabilityRank sys.A sys.B := by rfl

/-- Kalman rank and Gramian criterion (`paper03v3.tex:196`): for $N \ge \mathrm{card}(n)$,
state controllability of $\Sigma(A, B)$ is equivalent to $\mathrm{rank}(P_n) = \mathrm{card}(n)$
and to positive definiteness (full rank) of the $N$-step controllability Gramian $G_N$. -/
theorem LDTSystem.isControllable_iff_rank_and_posDef_gramian
    [Fintype n] [DecidableEq n] [Fintype r] (sys : LDTSystem n r) {N : ℕ}
    (hN : Fintype.card n ≤ N) :
    (sys.controllabilityIndex = Fintype.card n ↔ sys.IsControllable) ∧
      ((sys.controllabilityGramianAt N).PosDef ↔ sys.IsControllable) := by
  refine ⟨Matrix.controllabilityRank_eq_card_iff_isControllable sys.A sys.B, ?_⟩
  rw [LDTSystem.controllabilityGramianAt, Matrix.posDef_controllabilityGramian_iff,
    Matrix.reachableSubmoduleUpTo_eq_of_card_le hN, ← Matrix.isControllable_iff,
    LDTSystem.isControllable_iff]

/-! ## §2.1 Normalization of Variables and System Models -/

/-- Normalization of an input vector $u(k)$ by a positive rated bound $u^*$ (`eq;a0304`,
`paper03v3.tex:209`): $\tilde{u}_k = u(k) / u^*$. -/
noncomputable def normalizeInputVec (u_star : ℝ) (u : r → ℝ) : r → ℝ :=
  fun j ↦ u j / u_star

@[simp]
theorem normalizeInputVec_apply (u_star : ℝ) (u : r → ℝ) (j : r) :
    normalizeInputVec u_star u j = u j / u_star := by rfl

/-- The normalized input variable $\tilde{u}_{k,j} = u_{k,j} / u^*$ lies in $[-1, 1]$ if and only
if the physical input variable $u_{k,j}$ lies in the rated interval $[-u^*, u^*]$
(`paper03v3.tex:208-211`). -/
theorem normalizeInputVec_mem_Icc_iff {u_star : ℝ} (hu : 0 < u_star) (u : r → ℝ) (j : r) :
    normalizeInputVec u_star u j ∈ Icc (-1 : ℝ) 1 ↔ u j ∈ Icc (-u_star) u_star := by
  simp only [normalizeInputVec_apply, mem_Icc]
  rw [le_div_iff₀ hu, div_le_iff₀ hu, neg_one_mul, one_mul]

/-- Input-normalized LDT system model $\Sigma(A, u^* B)$ (`eq;a0305`, `paper03v3.tex:212`). -/
def LDTSystem.normalizeInputModel (sys : LDTSystem n r) (u_star : ℝ) : LDTSystem n r where
  A := sys.A
  B := u_star • sys.B

@[simp]
theorem LDTSystem.normalizeInputModel_A (sys : LDTSystem n r) (u_star : ℝ) :
    (sys.normalizeInputModel u_star).A = sys.A := by rfl

@[simp]
theorem LDTSystem.normalizeInputModel_B (sys : LDTSystem n r) (u_star : ℝ) :
    (sys.normalizeInputModel u_star).B = u_star • sys.B := by rfl

/-- Input normalization preserves the state trajectory (`eq;a0304`, `eq;a0305`):
evolving $\Sigma(A, u^* B)$ under normalized inputs $\tilde{u}_k = u_k / u^*$ produces the exact
same state trajectory as evolving $\Sigma(A, B)$ under physical inputs $u_k$. -/
theorem LDTSystem.trajectory_normalizeInputModel [Fintype n] [Fintype r]
    (sys : LDTSystem n r) {u_star : ℝ} (hu : u_star ≠ 0) (x₀ : n → ℝ)
    (u : ℕ → r → ℝ) (k : ℕ) :
    (sys.normalizeInputModel u_star).trajectory x₀ (fun t ↦ normalizeInputVec u_star (u t)) k =
      sys.trajectory x₀ u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [trajectory_succ, normalizeInputModel_A, normalizeInputModel_B, ih,
      smul_mulVec]
    congr 1
    have hscale : u_star • normalizeInputVec u_star (u k) = u k := by
      ext j
      simp [normalizeInputVec_apply, mul_div_cancel₀ _ hu]
    rw [← mulVec_smul, hscale]

/-- Diagonal state-variable normalization matrix $P = \mathrm{diag}(p_1, \dots, p_n)$
(`eq:a0208`, `eq:a0211`, `paper03v3.tex:234, 252`). -/
def stateScalingMatrix [DecidableEq n] (p : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal p

theorem stateScalingMatrix_def [DecidableEq n] (p : n → ℝ) :
    stateScalingMatrix p = Matrix.diagonal p := by rfl

/-- Inverse of the diagonal state-variable normalization matrix
$P^{-1} = \mathrm{diag}(p_i^{-1})$. -/
noncomputable def stateScalingInvMatrix [DecidableEq n] (p : n → ℝ) : Matrix n n ℝ :=
  Matrix.diagonal (fun i ↦ (p i)⁻¹)

theorem stateScalingInvMatrix_def [DecidableEq n] (p : n → ℝ) :
    stateScalingInvMatrix p = Matrix.diagonal (fun i ↦ (p i)⁻¹) := by rfl

theorem stateScalingMatrix_mul_inv [Fintype n] [DecidableEq n] {p : n → ℝ}
    (hp : ∀ i, p i ≠ 0) :
    stateScalingMatrix p * stateScalingInvMatrix p = 1 := by
  simp only [stateScalingMatrix_def, stateScalingInvMatrix_def, diagonal_mul_diagonal]
  convert diagonal_one (n := n) (α := ℝ) using 2
  ext i
  exact mul_inv_cancel₀ (hp i)

theorem stateScalingInvMatrix_mul [Fintype n] [DecidableEq n] {p : n → ℝ}
    (hp : ∀ i, p i ≠ 0) :
    stateScalingInvMatrix p * stateScalingMatrix p = 1 := by
  simp only [stateScalingMatrix_def, stateScalingInvMatrix_def, diagonal_mul_diagonal]
  convert diagonal_one (n := n) (α := ℝ) using 2
  ext i
  exact inv_mul_cancel₀ (hp i)

/-- Normalization of a state vector $x(k)$ by rated or expected bounds $p = (p_1, \dots, p_n)$
(`eq:a0206`, `eq:a0209`, `paper03v3.tex:224, 242`): $\tilde{x}_{k,i} = x_{k,i} / p_i$. -/
noncomputable def normalizeStateVec (p : n → ℝ) (x : n → ℝ) : n → ℝ :=
  fun i ↦ x i / p i

@[simp]
theorem normalizeStateVec_apply (p : n → ℝ) (x : n → ℝ) (i : n) :
    normalizeStateVec p x i = x i / p i := by rfl

theorem normalizeStateVec_eq_mulVec [Fintype n] [DecidableEq n] (p : n → ℝ) (x : n → ℝ) :
    normalizeStateVec p x = stateScalingInvMatrix p *ᵥ x := by
  ext i
  simp [normalizeStateVec_apply, stateScalingInvMatrix_def, mulVec_diagonal, div_eq_inv_mul]

/-- The normalized state component $\tilde{x}_{k,i} = x_{k,i} / p_i$ lies in $[-1, 1]$ if and only
if $x_{k,i} \in [-p_i, p_i]$ (`paper03v3.tex:228, 239`). -/
theorem normalizeStateVec_mem_Icc_iff {p : n → ℝ} (x : n → ℝ) {i : n} (hpi : 0 < p i) :
    normalizeStateVec p x i ∈ Icc (-1 : ℝ) 1 ↔ x i ∈ Icc (-p i) (p i) := by
  simp only [normalizeStateVec_apply, mem_Icc]
  rw [le_div_iff₀ hpi, div_le_iff₀ hpi, neg_one_mul, one_mul]

/-- Jointly state- and input-normalized LDT system model
$\Sigma(P^{-1} A P, u^* P^{-1} B)$ (`eq:a0207`, `eq:a0210`, `paper03v3.tex:230, 248`). -/
noncomputable def LDTSystem.normalizeModel [Fintype n] [DecidableEq n]
    (sys : LDTSystem n r) (p : n → ℝ) (u_star : ℝ) : LDTSystem n r where
  A := stateScalingInvMatrix p * sys.A * stateScalingMatrix p
  B := u_star • (stateScalingInvMatrix p * sys.B)

@[simp]
theorem LDTSystem.normalizeModel_A [Fintype n] [DecidableEq n]
    (sys : LDTSystem n r) (p : n → ℝ) (u_star : ℝ) :
    (sys.normalizeModel p u_star).A =
      stateScalingInvMatrix p * sys.A * stateScalingMatrix p := by rfl

@[simp]
theorem LDTSystem.normalizeModel_B [Fintype n] [DecidableEq n]
    (sys : LDTSystem n r) (p : n → ℝ) (u_star : ℝ) :
    (sys.normalizeModel p u_star).B =
      u_star • (stateScalingInvMatrix p * sys.B) := by rfl

/-- Explicit entrywise formula for the normalized state matrix
$(P^{-1} A P)_{i,j} = A_{i,j} p_j / p_i$ and normalized input matrix
$(u^* P^{-1} B)_{i,j} = u^* B_{i,j} / p_i$ (`eq:a0207`, `eq:a0210`). -/
theorem LDTSystem.normalizeModel_entries [Fintype n] [DecidableEq n]
    (sys : LDTSystem n r) (p : n → ℝ) (u_star : ℝ) (i j : n) (m : r) :
    (sys.normalizeModel p u_star).A i j = (p i)⁻¹ * sys.A i j * p j ∧
      (sys.normalizeModel p u_star).B i m = u_star * ((p i)⁻¹ * sys.B i m) := by
  simp [normalizeModel_A, normalizeModel_B, stateScalingInvMatrix_def, stateScalingMatrix_def,
    diagonal_mul, mul_diagonal]

/-- Trajectory covariance under joint state-input normalization (`eq:a0206`–`eq:a0210`):
if $x_k$ is the trajectory of $\Sigma(A, B)$ under physical inputs $u_k$, then the normalized
state $\tilde{x}_k = P^{-1} x_k$ is the trajectory of $\Sigma(P^{-1} A P, u^* P^{-1} B)$ from
$\tilde{x}_0 = P^{-1} x_0$ under normalized inputs $\tilde{u}_k = u_k / u^*$. -/
theorem LDTSystem.trajectory_normalizeModel [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) {p : n → ℝ} (hp : ∀ i, p i ≠ 0) {u_star : ℝ} (hu : u_star ≠ 0)
    (x₀ : n → ℝ) (u : ℕ → r → ℝ) (k : ℕ) :
    (sys.normalizeModel p u_star).trajectory (normalizeStateVec p x₀)
        (fun t ↦ normalizeInputVec u_star (u t)) k =
      normalizeStateVec p (sys.trajectory x₀ u k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [trajectory_succ, trajectory_succ, ih]
    simp only [normalizeStateVec_eq_mulVec, normalizeModel_A, normalizeModel_B, mulVec_add]
    congr 1
    · rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, stateScalingMatrix_mul_inv hp,
        Matrix.mul_one]
    · have hscale : u_star • normalizeInputVec u_star (u k) = u k := by
        ext j
        simp [normalizeInputVec_apply, mul_div_cancel₀ _ hu]
      rw [smul_mulVec, ← mulVec_smul, hscale, mulVec_mulVec]

/-- Input scaling by a nonzero scalar preserves state controllability (`eq;a0305`). -/
theorem LDTSystem.isControllable_normalizeInputModel [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) {u_star : ℝ} (hu : u_star ≠ 0) :
    (sys.normalizeInputModel u_star).IsControllable ↔ sys.IsControllable := by
  simp only [isControllable_iff, Matrix.isControllable_iff_forall_exists_control_zero,
    normalizeInputModel_A, normalizeInputModel_B]
  constructor
  · intro h x
    rcases h x with ⟨N, u, huN⟩
    refine ⟨N, fun t ↦ u_star • u t, ?_⟩
    have htr := sys.trajectory_normalizeInputModel hu 0 (fun t ↦ u_star • u t) N
    have hnorm : (fun t ↦ normalizeInputVec u_star (u_star • u t)) = u := by
      ext t j
      simp [normalizeInputVec_apply, mul_div_cancel_left₀ _ hu]
    rw [hnorm] at htr
    exact htr.symm.trans huN
  · intro h x
    rcases h x with ⟨N, u, huN⟩
    refine ⟨N, fun t ↦ normalizeInputVec u_star (u t), ?_⟩
    exact (sys.trajectory_normalizeInputModel hu 0 u N).trans huN

/-- Joint diagonal state-input normalization preserves nonsingularity of the state matrix $A$. -/
theorem LDTSystem.isUnit_det_normalizeModel [Fintype n] [DecidableEq n]
    (sys : LDTSystem n r) {p : n → ℝ} (hp : ∀ i, p i ≠ 0) (u_star : ℝ) :
    IsUnit (sys.normalizeModel p u_star).A.det ↔ IsUnit sys.A.det := by
  have hdet : (sys.normalizeModel p u_star).A.det = sys.A.det := by
    rw [normalizeModel_A, Matrix.det_mul, Matrix.det_mul,
      show (stateScalingInvMatrix p).det * sys.A.det * (stateScalingMatrix p).det =
        ((stateScalingInvMatrix p).det * (stateScalingMatrix p).det) * sys.A.det by ring,
      ← Matrix.det_mul, stateScalingInvMatrix_mul hp, Matrix.det_one, one_mul]
  rw [hdet]

/-- Joint diagonal state-input normalization with nonzero scaling factors preserves state
controllability (`eq:a0207`, `eq:a0210`). -/
theorem LDTSystem.isControllable_normalizeModel [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) {p : n → ℝ} (hp : ∀ i, p i ≠ 0) {u_star : ℝ} (hu : u_star ≠ 0) :
    (sys.normalizeModel p u_star).IsControllable ↔ sys.IsControllable := by
  simp only [isControllable_iff, Matrix.isControllable_iff_forall_exists_control_zero,
    ← LDTSystem.trajectory_def]
  have hzero : normalizeStateVec p (0 : n → ℝ) = 0 := by
    ext i
    simp [normalizeStateVec_apply]
  have hscale_inv : ∀ y : n → ℝ, normalizeStateVec p (stateScalingMatrix p *ᵥ y) = y := by
    intro y
    rw [normalizeStateVec_eq_mulVec, mulVec_mulVec, stateScalingInvMatrix_mul hp, one_mulVec]
  constructor
  · intro h x
    rcases h (normalizeStateVec p x) with ⟨N, u, huN⟩
    refine ⟨N, fun t ↦ u_star • u t, ?_⟩
    have htr := sys.trajectory_normalizeModel hp hu 0 (fun t ↦ u_star • u t) N
    have hnorm : (fun t ↦ normalizeInputVec u_star (u_star • u t)) = u := by
      ext t j
      simp [normalizeInputVec_apply, mul_div_cancel_left₀ _ hu]
    rw [hzero, hnorm, huN] at htr
    have hmul := congrArg (fun v ↦ stateScalingMatrix p *ᵥ v) htr
    simp only [normalizeStateVec_eq_mulVec, mulVec_mulVec, stateScalingMatrix_mul_inv hp,
      one_mulVec] at hmul
    exact hmul.symm
  · intro h y
    rcases h (stateScalingMatrix p *ᵥ y) with ⟨N, u, huN⟩
    refine ⟨N, fun t ↦ normalizeInputVec u_star (u t), ?_⟩
    have htr := sys.trajectory_normalizeModel hp hu 0 u N
    rw [hzero, huN, hscale_inv] at htr
    exact htr

/-! ## §2.2 Constraints on Amplitude, Fuel, and Energy of the Input Variables -/

/-- Instantaneous $\ell_p$ amplitude constraint set at a single sampling time (`eq:a0212`,
`paper03v3.tex:263`):
$U_{a,p}(U) = \left\{ u_k \in \mathbb{R}^r :
  \left(\sum_{i} |u_{k,i}|^p\right)^{1/p} \le U \right\}$. -/
def inputAmplitudeLpConstraint [Fintype r] (p U : ℝ) : Set (r → ℝ) :=
  {u : r → ℝ | 0 < p ∧ (∑ i : r, |u i| ^ p) ^ (1 / p) ≤ U}

theorem mem_inputAmplitudeLpConstraint_iff [Fintype r] (p U : ℝ) (u : r → ℝ) :
    u ∈ inputAmplitudeLpConstraint p U ↔
      0 < p ∧ (∑ i : r, |u i| ^ p) ^ (1 / p) ≤ U := Iff.rfl

/-- Horizon-$N$ sequence constraint induced by the instantaneous $\ell_p$ amplitude bound
(`eq:a0212`). -/
def horizonAmplitudeLpConstraint [Fintype r] (N : ℕ) (p U : ℝ) : Set (Fin N → r → ℝ) :=
  {u : Fin N → r → ℝ | 0 < p ∧ ∀ k : Fin N, u k ∈ inputAmplitudeLpConstraint p U}

theorem mem_horizonAmplitudeLpConstraint_iff [Fintype r] (N : ℕ) (p U : ℝ)
    (u : Fin N → r → ℝ) :
    u ∈ horizonAmplitudeLpConstraint N p U ↔
      0 < p ∧ ∀ k : Fin N, (∑ i : r, |u k i| ^ p) ^ (1 / p) ≤ U := by
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun k ↦ (h k).2⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun k ↦ ⟨hp, h k⟩⟩

/-- Total horizon $\ell_p$ input constraint set over control period $[0, N-1]$ (`eq:a0213`,
`paper03v3.tex:264`):
$U_{t,p}(N, U) = \left\{ U_N :
  \left(\sum_{k=0}^{N-1} \sum_i |u_{k,i}|^p\right)^{1/p} \le U \right\}$. -/
def totalInputLpConstraint [Fintype r] (N : ℕ) (p U : ℝ) : Set (Fin N → r → ℝ) :=
  {u : Fin N → r → ℝ | 0 < p ∧ (∑ k : Fin N, ∑ i : r, |u k i| ^ p) ^ (1 / p) ≤ U}

theorem mem_totalInputLpConstraint_iff [Fintype r] (N : ℕ) (p U : ℝ) (u : Fin N → r → ℝ) :
    u ∈ totalInputLpConstraint N p U ↔
      0 < p ∧ (∑ k : Fin N, ∑ i : r, |u k i| ^ p) ^ (1 / p) ≤ U := Iff.rfl

/-- For single-input systems ($r = \mathrm{Fin}\, 1$), the instantaneous $\ell_p$ constraints
(`eq:a0212`) for all $p > 0$ reduce to the same scalar amplitude bound $|u_k| \le U$
(`eq:a0214`, `paper03v3.tex:268`). -/
theorem inputAmplitudeLpConstraint_singleInput_eq {p U : ℝ} (hp : 0 < p) :
    inputAmplitudeLpConstraint (r := Fin 1) p U = {u : Fin 1 → ℝ | |u 0| ≤ U} := by
  ext u
  change (0 < p ∧ (∑ i : Fin 1, |u i| ^ p) ^ (1 / p) ≤ U) ↔ |u 0| ≤ U
  rw [Fin.sum_univ_one, ← Real.rpow_mul (abs_nonneg (u 0)),
    mul_one_div_cancel hp.ne', Real.rpow_one]
  exact and_iff_right hp

/-- The $\ell_\infty$ amplitude constraint $\|u_k\|_\infty \le U$ for all $k < N$ (`eq:a0215`,
`paper03v3.tex:272`). -/
def amplitudeInfConstraint (N : ℕ) (U : ℝ) : Set (Fin N → r → ℝ) :=
  {u : Fin N → r → ℝ | ∀ k : Fin N, ∀ j : r, |u k j| ≤ U}

@[simp]
theorem mem_amplitudeInfConstraint_iff (N : ℕ) (U : ℝ) (u : Fin N → r → ℝ) :
    u ∈ amplitudeInfConstraint N U ↔ ∀ k : Fin N, ∀ j : r, |u k j| ≤ U := Iff.rfl

/-- The total fuel ($\ell_1$) constraint $\|U_N\|_1 = \sum_{k=0}^{N-1} \sum_j |u_{k,j}| \le U$
(`eq:a0216`, `paper03v3.tex:273`). -/
def totalFuelConstraint [Fintype r] (N : ℕ) (U : ℝ) : Set (Fin N → r → ℝ) :=
  {u : Fin N → r → ℝ | ∑ k : Fin N, ∑ j : r, |u k j| ≤ U}

@[simp]
theorem mem_totalFuelConstraint_iff [Fintype r] (N : ℕ) (U : ℝ) (u : Fin N → r → ℝ) :
    u ∈ totalFuelConstraint N U ↔ ∑ k : Fin N, ∑ j : r, |u k j| ≤ U := Iff.rfl

/-- The total energy ($\ell_2$) constraint
$\|U_N\|_2 = \sqrt{\sum_{k=0}^{N-1} \sum_j |u_{k,j}|^2} \le U$ (`eq:a0217`,
`paper03v3.tex:274`). -/
def totalEnergyConstraint [Fintype r] (N : ℕ) (U : ℝ) : Set (Fin N → r → ℝ) :=
  {u : Fin N → r → ℝ | Real.sqrt (∑ k : Fin N, ∑ j : r, (u k j) ^ 2) ≤ U}

@[simp]
theorem mem_totalEnergyConstraint_iff [Fintype r] (N : ℕ) (U : ℝ) (u : Fin N → r → ℝ) :
    u ∈ totalEnergyConstraint N U ↔
      Real.sqrt (∑ k : Fin N, ∑ j : r, (u k j) ^ 2) ≤ U := Iff.rfl

/-- The unit input amplitude constraint $U_{a,\infty}$ ($U = 1$ in `eq:a0215`,
`paper03v3.tex:276, 301`). -/
def unitInputConstraint (N : ℕ) : Set (Fin N → r → ℝ) :=
  amplitudeInfConstraint (r := r) N 1

@[simp]
theorem mem_unitInputConstraint_iff (N : ℕ) (u : Fin N → r → ℝ) :
    u ∈ unitInputConstraint (r := r) N ↔ ∀ k : Fin N, ∀ j : r, |u k j| ≤ 1 := Iff.rfl

/-- The unit total fuel constraint $U_{t,1}$ ($U = 1$ in `eq:a0216`, `paper03v3.tex:276`). -/
def unitFuelConstraint [Fintype r] (N : ℕ) : Set (Fin N → r → ℝ) :=
  totalFuelConstraint (r := r) N 1

@[simp]
theorem mem_unitFuelConstraint_iff [Fintype r] (N : ℕ) (u : Fin N → r → ℝ) :
    u ∈ unitFuelConstraint (r := r) N ↔ ∑ k : Fin N, ∑ j : r, |u k j| ≤ 1 := Iff.rfl

/-- The unit total energy constraint $U_{t,2}$ ($U = 1$ in `eq:a0217`, `paper03v3.tex:276`). -/
def unitEnergyConstraint [Fintype r] (N : ℕ) : Set (Fin N → r → ℝ) :=
  totalEnergyConstraint (r := r) N 1

@[simp]
theorem mem_unitEnergyConstraint_iff [Fintype r] (N : ℕ) (u : Fin N → r → ℝ) :
    u ∈ unitEnergyConstraint (r := r) N ↔
      Real.sqrt (∑ k : Fin N, ∑ j : r, (u k j) ^ 2) ≤ 1 := Iff.rfl

/-! ## §3 Definitions of the Controllability Regions -/

/-- The narrow controllability region (recover region) $R^c_*(N)$ (`eq:a0218`,
`paper03v3.tex:282`):
$R^c_*(N) = \left\{ x : x = -\sum_{k=0}^{N-1} A^{-k-1} B u_k,\ u \in U_* \right\}$. -/
noncomputable def narrowControllabilityRegion [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (U_set : Set (Fin N → r → ℝ)) : Set (n → ℝ) :=
  {x : n → ℝ | ∃ u ∈ U_set,
    x = -∑ k : Fin N, ((sys.A⁻¹ ^ ((k : ℕ) + 1)) * sys.B) *ᵥ u k}

theorem mem_narrowControllabilityRegion_iff [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (U_set : Set (Fin N → r → ℝ)) (x : n → ℝ) :
    x ∈ narrowControllabilityRegion sys N U_set ↔
      ∃ u ∈ U_set, x = -∑ k : Fin N, ((sys.A⁻¹ ^ ((k : ℕ) + 1)) * sys.B) *ᵥ u k := by rfl

/-- The reachability region $R^d_*(N)$ (`eq:a0219`, `paper03v3.tex:284`):
$R^d_*(N) = \left\{ x : x = \sum_{k=0}^{N-1} A^{N-k-1} B u_k,\ u \in U_* \right\}$. -/
def reachabilityRegion [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (U_set : Set (Fin N → r → ℝ)) : Set (n → ℝ) :=
  {x : n → ℝ | ∃ u ∈ U_set,
    x = ∑ k : Fin N, ((sys.A ^ (N - 1 - (k : ℕ))) * sys.B) *ᵥ u k}

theorem mem_reachabilityRegion_iff [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (U_set : Set (Fin N → r → ℝ)) (x : n → ℝ) :
    x ∈ reachabilityRegion sys N U_set ↔
      ∃ u ∈ U_set, x = ∑ k : Fin N, ((sys.A ^ (N - 1 - (k : ℕ))) * sys.B) *ᵥ u k := by rfl

/-- The broad controllability region $R_*(N)$ (`eq:a0221`, `paper03v3.tex:293`):
$R_*(N) = \left\{ x : x = \sum_{k=0}^{N-1} A^k B z_k,\ z \in U_* \right\}$. -/
def controllabilityRegion [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (U_set : Set (Fin N → r → ℝ)) : Set (n → ℝ) :=
  {x : n → ℝ | ∃ z ∈ U_set,
    x = ∑ k : Fin N, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ z k}

theorem mem_controllabilityRegion_iff [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (U_set : Set (Fin N → r → ℝ)) (x : n → ℝ) :
    x ∈ controllabilityRegion sys N U_set ↔
      ∃ z ∈ U_set, x = ∑ k : Fin N, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ z k := by rfl

/-- Time-reversal of a horizon-$N$ input sequence: $(\mathrm{rev}\, u)_k = u_{N - 1 - k}$. -/
def reverseInputSeq {N : ℕ} (u : Fin N → r → ℝ) : Fin N → r → ℝ :=
  fun k ↦ u (Fin.rev k)

@[simp]
theorem reverseInputSeq_rev {N : ℕ} (u : Fin N → r → ℝ) :
    reverseInputSeq (reverseInputSeq u) = u := by
  ext k j
  simp [reverseInputSeq, Fin.rev_rev]

/-- When the constraint set $U_*$ is invariant under time-reversal $z_k = u_{N-1-k}$, the
reachability region $R^d_*(N)$ coincides with the broad controllability region $R_*(N)$
(`eq:a0219`, `eq:a0221`, `paper03v3.tex:285, 296`). -/
theorem reachabilityRegion_eq_controllabilityRegion [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) {U_set : Set (Fin N → r → ℝ)}
    (hrev : ∀ u, u ∈ U_set ↔ reverseInputSeq u ∈ U_set) :
    reachabilityRegion sys N U_set = controllabilityRegion sys N U_set := by
  ext x
  simp only [mem_reachabilityRegion_iff, mem_controllabilityRegion_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨reverseInputSeq u, (hrev u).mp hu, ?_⟩
    rw [← Equiv.sum_comp Fin.revPerm
      (fun k : Fin N ↦ ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ reverseInputSeq u k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [reverseInputSeq, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, Nat.sub_sub, add_comm]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨reverseInputSeq z, (hrev z).mp hz, ?_⟩
    rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin N ↦ ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ z k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [reverseInputSeq, Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub, add_comm]

/-- Second equality in `eq:a0218` and duality transformation `eq:a0220` (`paper03v3.tex:283, 289`):
when the constraint set $U_*$ is negation-invariant ($z = -u \in U_* \iff u \in U_*$), the narrow
controllability region of $\Sigma(A, B)$ satisfies
$\left. R^c_*(N) \right|_A = A^{-1} \cdot \left. R_*(N) \right|_{A^{-1}}$. -/
theorem narrowControllabilityRegion_eq_image_inv_controllabilityRegion
    [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) {U_set : Set (Fin N → r → ℝ)}
    (hneg : ∀ u, u ∈ U_set ↔ -u ∈ U_set) :
    narrowControllabilityRegion sys N U_set =
      (fun y : n → ℝ ↦ sys.A⁻¹ *ᵥ y) ''
        controllabilityRegion ⟨sys.A⁻¹, sys.B⟩ N U_set := by
  ext x
  simp only [mem_narrowControllabilityRegion_iff, mem_image, mem_controllabilityRegion_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨∑ k : Fin N, ((sys.A⁻¹ ^ (k : ℕ)) * sys.B) *ᵥ (-u) k, ⟨-u, (hneg u).mp hu, rfl⟩, ?_⟩
    rw [mulVec_sum]
    simp only [Pi.neg_apply, mulVec_neg, Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', mulVec_mulVec, Matrix.mul_assoc]
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨-z, (hneg z).mp hz, ?_⟩
    rw [mulVec_sum]
    simp only [Pi.neg_apply, mulVec_neg, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ', mulVec_mulVec, Matrix.mul_assoc]

/-- The controllability region under the unit input amplitude constraint $R(N) = R_{a,\infty}(N)$
(`paper03v3.tex:298, 307`). -/
def unitControllabilityRegion [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) : Set (n → ℝ) :=
  controllabilityRegion sys N (unitInputConstraint N)

theorem unitControllabilityRegion_def [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) :
    unitControllabilityRegion sys N = controllabilityRegion sys N (unitInputConstraint N) := by
  rfl

theorem mem_unitControllabilityRegion_iff [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x : n → ℝ) :
    x ∈ unitControllabilityRegion sys N ↔
      ∃ z : Fin N → r → ℝ, (∀ k j, |z k j| ≤ 1) ∧
        x = ∑ k : Fin N, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ z k := by rfl

/-- The controllability region under the unit total fuel constraint $R_{t,1}(N)$
(`paper03v3.tex:298`). -/
def unitFuelControllabilityRegion [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) : Set (n → ℝ) :=
  controllabilityRegion sys N (unitFuelConstraint N)

/-- The controllability region under the unit total energy constraint $R_{t,2}(N)$
(`paper03v3.tex:298`). -/
def unitEnergyControllabilityRegion [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) : Set (n → ℝ) :=
  controllabilityRegion sys N (unitEnergyConstraint N)

/-- The finite-horizon forced response linear map
$z \mapsto \sum_{k=0}^{N-1} (A^k B) z_k$ defining $R_*(N)$ as the linear image of $U_*$. -/
def horizonControllabilityLinearMap [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) : (Fin N → r → ℝ) →ₗ[ℝ] (n → ℝ) where
  toFun z := ∑ k : Fin N, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ z k
  map_add' z₁ z₂ := by
    simp only [Pi.add_apply, mulVec_add, Finset.sum_add_distrib]
  map_smul' c z := by
    simp only [Pi.smul_apply, mulVec_smul, RingHom.id_apply, Finset.smul_sum]

@[simp]
theorem horizonControllabilityLinearMap_apply [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (z : Fin N → r → ℝ) :
    horizonControllabilityLinearMap sys N z =
      ∑ k : Fin N, ((sys.A ^ (k : ℕ)) * sys.B) *ᵥ z k := by rfl

/-- The range of `horizonControllabilityLinearMap sys N` equals the canonical $N$-step reachable
submodule `Matrix.reachableSubmoduleUpTo sys.A sys.B N`. -/
theorem range_horizonControllabilityLinearMap [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) :
    LinearMap.range (horizonControllabilityLinearMap sys N) =
      Matrix.reachableSubmoduleUpTo sys.A sys.B N := by
  apply le_antisymm
  · rintro x ⟨z, rfl⟩
    rw [horizonControllabilityLinearMap_apply]
    exact Submodule.sum_mem _ fun k _ ↦
      Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := sys.A) (B := sys.B) k.isLt (z k)
  · rw [Matrix.reachableSubmoduleUpTo_def]
    refine iSup₂_le fun k hk ↦ ?_
    rintro x ⟨v, rfl⟩
    rw [Finset.mem_range] at hk
    refine ⟨fun t ↦ if t = ⟨k, hk⟩ then v else 0, ?_⟩
    rw [horizonControllabilityLinearMap_apply,
      Finset.sum_eq_single (⟨k, hk⟩ : Fin N)]
    · simp
    · intro t _ hne
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim

/-- If $\Sigma(A, B)$ is controllable and $N \ge \mathrm{card}(n)$, then
`horizonControllabilityLinearMap sys N` is surjective onto $\mathbb{R}^n$. -/
theorem surjective_horizonControllabilityLinearMap_of_isControllable
    [Fintype n] [DecidableEq n] [Fintype r] (sys : LDTSystem n r)
    (hctrl : sys.IsControllable) {N : ℕ} (hN : Fintype.card n ≤ N) :
    Function.Surjective (horizonControllabilityLinearMap sys N) := by
  rw [← LinearMap.range_eq_top, range_horizonControllabilityLinearMap,
    Matrix.reachableSubmoduleUpTo_eq_of_card_le hN]
  exact (Matrix.isControllable_iff).mp hctrl

/-- The broad controllability region $R_*(N)$ is the image of $U_*$ under
`horizonControllabilityLinearMap sys N`. -/
theorem controllabilityRegion_eq_image [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (U_set : Set (Fin N → r → ℝ)) :
    controllabilityRegion sys N U_set =
      horizonControllabilityLinearMap sys N '' U_set := by
  ext x
  simp [mem_controllabilityRegion_iff, eq_comm]

/-- For any convex input constraint set $U_*$, the controllability region $R_*(N)$ is a convex set
in $\mathbb{R}^n$ (`paper03v3.tex:300`). -/
theorem convex_controllabilityRegion [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) {U_set : Set (Fin N → r → ℝ)}
    (hU : Convex ℝ U_set) :
    Convex ℝ (controllabilityRegion sys N U_set) := by
  rw [controllabilityRegion_eq_image]
  exact hU.linear_image (horizonControllabilityLinearMap sys N)

/-- The unit input amplitude constraint set $U_{a,\infty}(N)$ is convex. -/
theorem convex_unitInputConstraint (N : ℕ) :
    Convex ℝ (unitInputConstraint (r := r) N) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab k j
  rw [mem_unitInputConstraint_iff] at hu₁ hu₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    |a * u₁ k j + b * u₂ k j|
      ≤ |a * u₁ k j| + |b * u₂ k j| := abs_add_le _ _
    _ = a * |u₁ k j| + b * |u₂ k j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hu₁ k j) ha)
        (mul_le_mul_of_nonneg_left (hu₂ k j) hb)
    _ = 1 := by ring_nf; exact hab

/-- The unit-input controllability region $R(N) = R_{a,\infty}(N)$ is convex
(`paper03v3.tex:300, 307`). -/
theorem convex_unitControllabilityRegion [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) :
    Convex ℝ (unitControllabilityRegion sys N) :=
  convex_controllabilityRegion sys N (convex_unitInputConstraint N)

/-- The origin $0 \in \mathbb{R}^n$ always belongs to $R(N) = R_{a,\infty}(N)$. -/
theorem zero_mem_unitControllabilityRegion [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) :
    (0 : n → ℝ) ∈ unitControllabilityRegion sys N := by
  refine ⟨0, fun _ _ ↦ by simp, ?_⟩
  simp

theorem neg_mem_unitControllabilityRegion [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) {x : n → ℝ}
    (hx : x ∈ unitControllabilityRegion sys N) :
    -x ∈ unitControllabilityRegion sys N := by
  rcases hx with ⟨z, hz, rfl⟩
  refine ⟨-z, fun k j ↦ by simp [hz k j], ?_⟩
  simp [mulVec_neg]

/-- Central symmetry of $R(N) = R_{a,\infty}(N)$: $x \in R(N) \iff -x \in R(N)$. -/
theorem neg_mem_unitControllabilityRegion_iff [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (x : n → ℝ) :
    -x ∈ unitControllabilityRegion sys N ↔ x ∈ unitControllabilityRegion sys N :=
  ⟨fun h ↦ by simpa using neg_mem_unitControllabilityRegion sys N h,
    neg_mem_unitControllabilityRegion sys N⟩

/-- Zero-extension of a finite-horizon input sequence `u : Fin N → r → ℝ` to `ℕ → r → ℝ`. -/
def extendFinInput {N : ℕ} (u : Fin N → r → ℝ) (k : ℕ) : r → ℝ :=
  if h : k < N then u ⟨k, h⟩ else 0

@[simp]
theorem extendFinInput_of_lt {N : ℕ} (u : Fin N → r → ℝ) {k : ℕ} (hk : k < N) :
    extendFinInput u k = u ⟨k, hk⟩ := by
  simp [extendFinInput, hk]

theorem extendFinInput_fin {N : ℕ} (u : Fin N → r → ℝ) (k : Fin N) :
    extendFinInput u (k : ℕ) = u k := by
  simp [extendFinInput, k.isLt]

/-- The state trajectory at step $N$ under `extendFinInput u` equals
$A^N x_0 + \sum_{k : \mathrm{Fin}\, N} (A^{N-1-k} B) u_k$. -/
theorem LDTSystem.trajectory_extendFinInput [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (x₀ : n → ℝ) {N : ℕ} (u : Fin N → r → ℝ) :
    sys.trajectory x₀ (extendFinInput u) N =
      (sys.A ^ N) *ᵥ x₀ + ∑ k : Fin N, ((sys.A ^ (N - 1 - (k : ℕ))) * sys.B) *ᵥ u k := by
  rw [sys.trajectory_eq_pow_add_sum, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [extendFinInput_fin]

/-- Dynamical characterization of the reachability region $R^d_*(N)$ (`eq:a0219`):
a state $x \in \mathbb{R}^n$ belongs to $R^d_*(N)$ if and only if there exists an admissible input
sequence $u \in U_*$ steering the initial state $0$ to $x_N = x$ at step $N$. -/
theorem mem_reachabilityRegion_iff_trajectory [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) (U_set : Set (Fin N → r → ℝ)) (x : n → ℝ) :
    x ∈ reachabilityRegion sys N U_set ↔
      ∃ u ∈ U_set, sys.trajectory 0 (extendFinInput u) N = x := by
  simp [mem_reachabilityRegion_iff, LDTSystem.trajectory_extendFinInput, eq_comm]

/-- For the unit input amplitude constraint $U_{a,\infty}(N)$, the reachability region $R^d(N)$ is
identical to the broad unit controllability region $R(N) = R_{a,\infty}(N)$
(`paper03v3.tex:296`). -/
theorem reachabilityRegion_unitInputConstraint [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (N : ℕ) :
    reachabilityRegion sys N (unitInputConstraint N) = unitControllabilityRegion sys N := by
  apply reachabilityRegion_eq_controllabilityRegion
  intro u
  simp only [mem_unitInputConstraint_iff, reverseInputSeq]
  exact ⟨fun h k j ↦ h k.rev j, fun h k j ↦ by simpa using h k.rev j⟩

private lemma matrix_pow_mul_inv_pow [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A.det) :
    ∀ m : ℕ, (A ^ m) * (A⁻¹ ^ m) = 1 ∧ (A⁻¹ ^ m) * (A ^ m) = 1
  | 0 => by simp
  | m + 1 => by
    rcases matrix_pow_mul_inv_pow hA m with ⟨h1, h2⟩
    constructor
    · calc
        (A ^ (m + 1)) * (A⁻¹ ^ (m + 1))
          = (A ^ m) * (A * A⁻¹) * (A⁻¹ ^ m) := by
              rw [pow_succ, pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hA, Matrix.mul_one, h1]
    · calc
        (A⁻¹ ^ (m + 1)) * (A ^ (m + 1))
          = (A⁻¹ ^ m) * (A⁻¹ * A) * (A ^ m) := by
              rw [pow_succ, pow_succ', ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ hA, Matrix.mul_one, h2]

/-- Dynamical characterization of the narrow controllability (recover) region $R^c_*(N)$
(`eq:a0218`): when the state matrix $A$ is nonsingular (`IsUnit sys.A.det`), an initial state
$x_0 \in \mathbb{R}^n$ belongs to $R^c_*(N)$ if and only if there exists an admissible input
sequence $u \in U_*$ stabilizing $x_0$ to the origin $x_N = 0$ in $N$ steps. -/
theorem mem_narrowControllabilityRegion_iff_trajectory_eq_zero
    [Fintype n] [DecidableEq n] [Fintype r]
    (sys : LDTSystem n r) (hA : IsUnit sys.A.det) (N : ℕ)
    (U_set : Set (Fin N → r → ℝ)) (x₀ : n → ℝ) :
    x₀ ∈ narrowControllabilityRegion sys N U_set ↔
      ∃ u ∈ U_set, sys.trajectory x₀ (extendFinInput u) N = 0 := by
  rw [mem_narrowControllabilityRegion_iff]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [LDTSystem.trajectory_extendFinInput]
  have hpow_mul : ∀ m : ℕ, m + 1 ≤ N →
      (sys.A ^ N) * (sys.A⁻¹ ^ (m + 1)) = sys.A ^ (N - 1 - m) := by
    intro m hm
    have hN : N = (N - 1 - m) + (m + 1) := by omega
    calc
      (sys.A ^ N) * (sys.A⁻¹ ^ (m + 1))
        = (sys.A ^ ((N - 1 - m) + (m + 1))) * (sys.A⁻¹ ^ (m + 1)) := by
            exact congrArg (fun t ↦ (sys.A ^ t) * (sys.A⁻¹ ^ (m + 1))) hN
      _ = (sys.A ^ (N - 1 - m)) * ((sys.A ^ (m + 1)) * (sys.A⁻¹ ^ (m + 1))) := by
            rw [pow_add, Matrix.mul_assoc]
      _ = sys.A ^ (N - 1 - m) := by
            rw [(matrix_pow_mul_inv_pow hA (m + 1)).1, Matrix.mul_one]
  constructor
  · intro hx
    rw [hx, mulVec_neg, mulVec_sum, neg_add_eq_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hpow_mul (k : ℕ) k.isLt]
  · intro htraj
    have h1 : (sys.A ^ N) *ᵥ x₀ =
        -∑ k : Fin N, ((sys.A ^ (N - 1 - (k : ℕ))) * sys.B) *ᵥ u k :=
      eq_neg_of_add_eq_zero_left htraj
    have h2 : (sys.A ^ N) *ᵥ (-∑ k : Fin N, ((sys.A⁻¹ ^ ((k : ℕ) + 1)) * sys.B) *ᵥ u k) =
        -∑ k : Fin N, ((sys.A ^ (N - 1 - (k : ℕ))) * sys.B) *ᵥ u k := by
      rw [mulVec_neg, mulVec_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mulVec_mulVec, ← Matrix.mul_assoc, hpow_mul (k : ℕ) k.isLt]
    have hinj : Function.Injective (sys.A ^ N).mulVec := by
      intro v w hvw
      have hleft : (sys.A⁻¹ ^ N) * (sys.A ^ N) = 1 :=
        (matrix_pow_mul_inv_pow hA N).2
      calc
        v = (1 : Matrix n n ℝ) *ᵥ v := (one_mulVec v).symm
        _ = ((sys.A⁻¹ ^ N) * (sys.A ^ N)) *ᵥ v := by rw [hleft]
        _ = (sys.A⁻¹ ^ N) *ᵥ ((sys.A ^ N) *ᵥ v) := (mulVec_mulVec v _ _).symm
        _ = (sys.A⁻¹ ^ N) *ᵥ ((sys.A ^ N) *ᵥ w) := by rw [hvw]
        _ = ((sys.A⁻¹ ^ N) * (sys.A ^ N)) *ᵥ w := mulVec_mulVec w _ _
        _ = (1 : Matrix n n ℝ) *ᵥ w := by rw [hleft]
        _ = w := one_mulVec w
    exact hinj (h1.trans h2.symm)

end Papers.arxiv_2004_05619
