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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2011_01674.Defs
public import Papers.arxiv_2011_01674.LQGame

/-!
# Section 5: Smart Grid System with Energy Storage

This module formalizes Section 5 of Prasad and Reddy (`arXiv:2011.01674`), modeling a multi-user
smart grid resource allocation problem with decentralized battery energy storage as an `N`-player
linear quadratic non-zero sum difference game with coupled inequality constraints (`NZDG1`):

1. Parametric smart-grid game data (`SmartGridData`), direct dynamics (`sgStateTraj`,
   `sgPrevState`), storage inequality constraints (`IsAdmissible`), and player objectives
   (`playerObj`).
2. Exact reduction (`toLQGameData`, `toUProfile`, `toVProfile`) to `LQGameData` on the doubled
   state space `ℝ^(S + S)` with `1 + N` coupled inequality constraints, proving exact trajectory,
   admissibility, and objective equivalence (`sg_stateTraj_equiv`, `sg_admissible_iff`,
   `sg_playerObj_eq`).
3. Verification of the Theorem 4.2 potential symmetry conditions (`sg_satisfiesPotentialCond`),
   deduction of the open-loop potential difference game property (`sg_is_olpdg`), and explicit
   formulas and positive definiteness for the assembled `OCP1` matrices.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2011_01674

/-! ### 1. Stacked State Vectors and Smart-Grid Game Data -/

/-- Stack two resource vectors `x, y ∈ ℝ^S` into the doubled state vector `[x; y] ∈ ℝ^(S + S)`. -/
def stackState {S : ℕ} (x y : StateVec S) : StateVec (S + S) :=
  WithLp.toLp 2 (Fin.addCases x.ofLp y.ofLp)

/-- Definitional equality for `stackState`. -/
theorem stackState_def {S : ℕ} (x y : StateVec S) :
    stackState x y = WithLp.toLp 2 (Fin.addCases x.ofLp y.ofLp) := by rfl

private theorem fin_addCases_addNat {S : ℕ} {α : Type*} (f g : Fin S → α) (j : Fin S) :
    Fin.addCases f g (j.addNat S) = g j := by
  have h : j.addNat S = Fin.natAdd S j := Fin.ext (Nat.add_comm _ _)
  rw [h, Fin.addCases_right]

/-- Top-block coordinate evaluation of `stackState`. -/
@[simp] theorem stackState_castAdd {S : ℕ} (x y : StateVec S) (j : Fin S) :
    stackState x y (Fin.castAdd S j) = x j := by
  simp only [stackState, WithLp.ofLp_toLp, Fin.addCases_left]

/-- Bottom-block coordinate evaluation of `stackState` at `j.addNat S`. -/
@[simp] theorem stackState_addNat {S : ℕ} (x y : StateVec S) (j : Fin S) :
    stackState x y (j.addNat S) = y j :=
  fin_addCases_addNat x.ofLp y.ofLp j

/-- Bottom-block coordinate evaluation of `stackState` at `Fin.natAdd S j`. -/
theorem stackState_natAdd {S : ℕ} (x y : StateVec S) (j : Fin S) :
    stackState x y (Fin.natAdd S j) = y j := by
  simp only [stackState, WithLp.ofLp_toLp, Fin.addCases_right]

/-- Open-loop consumption/contribution profile `{I_k^i, k ∈ {0, ..., K - 1}, i ∈ Fin N}`. -/
public abbrev IProf (K : ℕ) {N : ℕ} (m : Fin N → ℕ) :=
  Fin K → (i : Fin N) → EuclideanSpace ℝ (Fin (m i))

/-- Open-loop battery storage profile `{K_k^i, k ∈ {0, ..., K}, i ∈ Fin N}`. -/
public abbrev KProf (K N : ℕ) := Fin (K + 1) → Fin N → ℝ

/-- Parameters of the `N`-user, `K`-stage, `S`-resource smart-grid game with decentralized
battery storage (Section 5). -/
structure SmartGridData (N K S : ℕ) (m : Fin N → ℕ) where
  /-- Initial grid resource vector `X_0 ∈ ℝ^S`. -/
  X0 : StateVec S
  /-- Previous-step initial resource vector `X_{-1} ∈ ℝ^S`. -/
  Xneg1 : StateVec S
  /-- Autonomous depletion/replenishment matrices `\tilde{A}_k ∈ ℝ^{S × S}`. -/
  Atilde : Fin K → Matrix (Fin S) (Fin S) ℝ
  /-- User consumption/contribution weight matrices `\tilde{B}_k^i ∈ ℝ^{S × m_i}`. -/
  Btilde : Fin K → (i : Fin N) → Matrix (Fin S) (Fin (m i)) ℝ
  /-- Target demand matrices `P_k^i ∈ ℝ^{m_i × S}`. -/
  Pdem : Fin K → (i : Fin N) → Matrix (Fin (m i)) (Fin S) ℝ
  /-- Unsatisfied demand cost weights `r_k^i > 0` (`\tilde{R}_k^i = r_k^i I_{m_i}`). -/
  rCost : Fin K → Fin N → ℝ
  /-- Resource imbalance cost weights `q_k > 0` (`\tilde{Q}_k = q_k I_S`). -/
  qCost : Fin K → ℝ
  /-- Terminal salvage cost weight `q_K > 0` (`\tilde{Q}_K = q_K I_S`). -/
  qKCost : ℝ
  /-- Battery storage cost per unit `b_k^i`. -/
  bCost : Fin (K + 1) → Fin N → ℝ
  /-- Player-specific storage incentive weights `a_k^i`. -/
  aInc : Fin (K + 1) → Fin N → ℝ
  /-- Common grid-resource storage incentive matrices `\tilde{L}_k ∈ ℝ^{S × N}`. -/
  Ltilde : Fin (K + 1) → Matrix (Fin S) (Fin N) ℝ
  /-- Islanded-mode storage reserve margins `\epsilon_k > 0`. -/
  eps : Fin (K + 1) → ℝ
  /-- Maximum battery capacities `K_{max}^i`. -/
  Kmax : Fin N → ℝ
  /-- Positivity of unsatisfied demand weights `r_k^i`. -/
  rCost_pos : ∀ k i, 0 < rCost k i
  /-- Positivity of resource imbalance weights `q_k`. -/
  qCost_pos : ∀ k, 0 < qCost k
  /-- Positivity of terminal salvage weight `q_K`. -/
  qKCost_pos : 0 < qKCost
  /-- Positivity of reserve margins `\epsilon_k`. -/
  eps_pos : ∀ k, 0 < eps k

namespace SmartGridData

variable {N K S : ℕ} {m : Fin N → ℕ}

/-! ### 2. Direct Smart-Grid Dynamics, Constraints, and Objectives -/

/-- Resource trajectory `{X_k, k = 0, ..., K}` governed by
`X_{k+1} = \tilde{A}_k X_k + ∑_i \tilde{B}_k^i I_k^i`. -/
def sgStateTraj (SG : SmartGridData N K S m) (I : IProf K m) : Fin (K + 1) → StateVec S :=
  fun k ↦ Nat.rec (motive := fun j ↦ j ≤ K → StateVec S)
    (fun _ ↦ SG.X0)
    (fun j ih hj ↦
      let k' : Fin K := ⟨j, Nat.lt_of_succ_le hj⟩
      matVec (SG.Atilde k') (ih (Nat.le_of_succ_le hj)) +
        ∑ i : Fin N, matVec (SG.Btilde k' i) (I k' i))
    k.1 (Nat.le_of_lt_succ k.2)

/-- Initial resource vector of `sgStateTraj` is `SG.X0`. -/
@[simp] theorem sgStateTraj_zero (SG : SmartGridData N K S m) (I : IProf K m) :
    SG.sgStateTraj I 0 = SG.X0 := by rfl

/-- One-step smart-grid resource dynamics `X_{k+1} = \tilde{A}_k X_k + ∑_i \tilde{B}_k^i I_k^i`. -/
@[simp] theorem sgStateTraj_succ (SG : SmartGridData N K S m) (I : IProf K m) (k : Fin K) :
    SG.sgStateTraj I k.succ =
      matVec (SG.Atilde k) (SG.sgStateTraj I k.castSucc) +
        ∑ i : Fin N, matVec (SG.Btilde k i) (I k i) := by rfl

/-- Previous-step resource vector `X_{k-1}` along the smart-grid trajectory, equal to `X_{-1}`
at `k = 0` and `X_j` at `k = j + 1`. -/
def sgPrevState (SG : SmartGridData N K S m) (I : IProf K m) (k : Fin (K + 1)) : StateVec S :=
  Fin.cases SG.Xneg1 (fun j ↦ SG.sgStateTraj I j.castSucc) k

/-- Previous-step state at `k = 0` is `SG.Xneg1`. -/
@[simp] theorem sgPrevState_zero (SG : SmartGridData N K S m) (I : IProf K m) :
    SG.sgPrevState I 0 = SG.Xneg1 := by rfl

/-- Previous-step state at `k = j + 1` is `X_j`. -/
@[simp] theorem sgPrevState_succ (SG : SmartGridData N K S m) (I : IProf K m) (k : Fin K) :
    SG.sgPrevState I k.succ = SG.sgStateTraj I k.castSucc := by rfl

/-- Admissibility of a smart-grid consumption and battery storage profile `(I, B)` under the
total storage limit `∑_i K_k^i ≤ ∑_j X_k^j - \epsilon_k` and individual battery capacity bounds
`0 ≤ K_k^i ≤ K_{max}^i`. -/
def IsAdmissible (SG : SmartGridData N K S m) (I : IProf K m) (B : KProf K N) : Prop :=
  ∀ k : Fin (K + 1),
    (∑ i : Fin N, B k i ≤ (∑ j : Fin S, SG.sgStateTraj I k j) - SG.eps k) ∧
      ∀ i : Fin N, 0 ≤ B k i ∧ B k i ≤ SG.Kmax i

/-- Characterization of `IsAdmissible`. -/
@[simp] theorem isAdmissible_iff (SG : SmartGridData N K S m) {I : IProf K m} {B : KProf K N} :
    SG.IsAdmissible I B ↔
      ∀ k : Fin (K + 1),
        (∑ i : Fin N, B k i ≤ (∑ j : Fin S, SG.sgStateTraj I k j) - SG.eps k) ∧
          ∀ i : Fin N, 0 ≤ B k i ∧ B k i ≤ SG.Kmax i := by rfl

/-- Player `i`'s total smart-grid cost `J^i(I, B)`, combining terminal salvage cost, unsatisfied
demand, resource imbalance, battery storage cost, and player-specific plus common storage
incentives. -/
noncomputable def playerObj (SG : SmartGridData N K S m) (i : Fin N) (I : IProf K m)
    (B : KProf K N) : ℝ :=
  (1 / 2 : ℝ) * SG.qKCost * ‖SG.sgStateTraj I (Fin.last K)‖ ^ 2 +
    ∑ k : Fin K,
      ((1 / 2 : ℝ) * SG.rCost k i *
          ‖matVec (SG.Pdem k i) (SG.sgStateTraj I k.castSucc) - I k i‖ ^ 2 +
        (1 / 2 : ℝ) * SG.qCost k *
          ‖SG.sgStateTraj I k.castSucc - SG.sgPrevState I k.castSucc‖ ^ 2) +
    ∑ k : Fin (K + 1),
      ((1 / 2 : ℝ) * SG.bCost k i * (B k i) ^ 2 - SG.aInc k i * B k i -
        ∑ j : Fin S, ∑ p : Fin N, SG.sgStateTraj I k j * SG.Ltilde k j p * B k p)

/-- Evaluation formula for `playerObj`. -/
@[simp] theorem playerObj_apply (SG : SmartGridData N K S m) (i : Fin N) (I : IProf K m)
    (B : KProf K N) :
    SG.playerObj i I B =
      (1 / 2 : ℝ) * SG.qKCost * ‖SG.sgStateTraj I (Fin.last K)‖ ^ 2 +
        ∑ k : Fin K,
          ((1 / 2 : ℝ) * SG.rCost k i *
              ‖matVec (SG.Pdem k i) (SG.sgStateTraj I k.castSucc) - I k i‖ ^ 2 +
            (1 / 2 : ℝ) * SG.qCost k *
              ‖SG.sgStateTraj I k.castSucc - SG.sgPrevState I k.castSucc‖ ^ 2) +
        ∑ k : Fin (K + 1),
          ((1 / 2 : ℝ) * SG.bCost k i * (B k i) ^ 2 - SG.aInc k i * B k i -
            ∑ j : Fin S, ∑ p : Fin N, SG.sgStateTraj I k j * SG.Ltilde k j p * B k p) := by rfl

/-! ### 3. Reduction to `NZDG1` (`LQGameData`) -/

/-- State quadratic cost matrix `Q_k` of the reduced smart-grid LQ game, equal to
`[[q_k I_S, -q_k I_S], [-q_k I_S, q_k I_S]]` for `k < K` and `[[q_K I_S, 0], [0, 0]]` at `K`. -/
def sgQMat (SG : SmartGridData N K S m) (k : Fin (K + 1)) :
    Matrix (Fin (S + S)) (Fin (S + S)) ℝ :=
  Fin.lastCases
    (Matrix.of <| Fin.addCases
      (fun r ↦ Fin.addCases (fun c ↦ if r = c then SG.qKCost else 0) (fun _ ↦ 0))
      (fun _ ↦ fun _ ↦ 0))
    (fun k' ↦ Matrix.of <| Fin.addCases
      (fun r ↦ Fin.addCases
        (fun c ↦ if r = c then SG.qCost k' else 0)
        (fun c ↦ if r = c then -SG.qCost k' else 0))
      (fun r ↦ Fin.addCases
        (fun c ↦ if r = c then -SG.qCost k' else 0)
        (fun c ↦ if r = c then SG.qCost k' else 0)))
    k

/-- Definitional equality for `sgQMat`. -/
theorem sgQMat_def (SG : SmartGridData N K S m) (k : Fin (K + 1)) :
    SG.sgQMat k =
      Fin.lastCases
        (Matrix.of <| Fin.addCases
          (fun r ↦ Fin.addCases (fun c ↦ if r = c then SG.qKCost else 0) (fun _ ↦ 0))
          (fun _ ↦ fun _ ↦ 0))
        (fun k' ↦ Matrix.of <| Fin.addCases
          (fun r ↦ Fin.addCases
            (fun c ↦ if r = c then SG.qCost k' else 0)
            (fun c ↦ if r = c then -SG.qCost k' else 0))
          (fun r ↦ Fin.addCases
            (fun c ↦ if r = c then -SG.qCost k' else 0)
            (fun c ↦ if r = c then SG.qCost k' else 0)))
        k := by rfl

/-- State–storage cross-term matrix `L_k = [-\tilde{L}_k; 0]` of the reduced smart-grid LQ game. -/
def sgLMat (SG : SmartGridData N K S m) (k : Fin (K + 1)) :
    Matrix (Fin (S + S)) (JointIdx (fun _ : Fin N ↦ 1)) ℝ :=
  Matrix.of <| Fin.addCases
    (fun r ↦ fun q : JointIdx (fun _ : Fin N ↦ 1) ↦ -SG.Ltilde k r q.1)
    (fun _ ↦ fun _ : JointIdx (fun _ : Fin N ↦ 1) ↦ 0)

/-- Definitional equality for `sgLMat`. -/
theorem sgLMat_def (SG : SmartGridData N K S m) (k : Fin (K + 1)) :
    SG.sgLMat k =
      Matrix.of (Fin.addCases
        (fun r ↦ fun q : JointIdx (fun _ : Fin N ↦ 1) ↦ -SG.Ltilde k r q.1)
        (fun _ ↦ fun _ : JointIdx (fun _ : Fin N ↦ 1) ↦ 0)) := by rfl

private theorem sgQMat_isSymm (SG : SmartGridData N K S m) (k : Fin (K + 1)) :
    (SG.sgQMat k).IsSymm := by
  refine Fin.lastCases ?_ ?_ k
  · ext a b
    simp only [Matrix.transpose_apply, sgQMat, Fin.lastCases_last, Matrix.of_apply]
    refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) a <;>
      refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) b <;>
      simp only [Fin.addCases_left, Fin.addCases_right, eq_comm]
  · intro k'
    ext a b
    simp only [Matrix.transpose_apply, sgQMat, Fin.lastCases_castSucc, Matrix.of_apply]
    refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) a <;>
      refine Fin.addCases (fun c ↦ ?_) (fun c ↦ ?_) b <;>
      simp only [Fin.addCases_left, Fin.addCases_right, eq_comm]

/-- Reduction of the smart-grid game `SG` to standard `NZDG1` (`LQGameData`) form on `ℝ^(S + S)`
with `1 + N` coupled inequality constraints and scalar storage controls `s_i = 1`. -/
def toLQGameData (SG : SmartGridData N K S m) :
    LQGameData N K (S + S) (1 + N) m (fun _ ↦ 1) where
  x0 := stackState SG.X0 SG.Xneg1
  U _ _ := Set.univ
  A k := Matrix.of <| Fin.addCases
    (fun r ↦ Fin.addCases
      (fun c ↦ (SG.Atilde k + ∑ i : Fin N, SG.Btilde k i * SG.Pdem k i) r c)
      (fun _ ↦ 0))
    (fun r ↦ Fin.addCases (fun c ↦ (1 : Matrix (Fin S) (Fin S) ℝ) r c) (fun _ ↦ 0))
  B k := Matrix.of <| Fin.addCases
    (fun r ↦ fun q : JointIdx m ↦ -(SG.Btilde k q.1) r q.2)
    (fun _ ↦ fun _ : JointIdx m ↦ 0)
  M _ := Matrix.of <| Fin.addCases
    (fun _ ↦ Fin.addCases (fun _ ↦ (1 : ℝ)) (fun _ ↦ 0))
    (fun _ ↦ fun _ ↦ 0)
  Nmat _ := Matrix.of <| Fin.addCases
    (fun _ ↦ fun _ : JointIdx (fun _ : Fin N ↦ 1) ↦ (-1 : ℝ))
    (fun i ↦ fun q : JointIdx (fun _ : Fin N ↦ 1) ↦ if q.1 = i then (-1 : ℝ) else 0)
  rVec k := WithLp.toLp 2 (Fin.addCases (fun _ ↦ -SG.eps k) (fun i ↦ SG.Kmax i))
  Q k _ := SG.sgQMat k
  p _ _ := 0
  R k i := Matrix.of fun p q : JointIdx m ↦ if p.1 = i ∧ p = q then SG.rCost k i else 0
  D k i := Matrix.of fun p q : JointIdx (fun _ : Fin N ↦ 1) ↦
    if p.1 = i ∧ q.1 = i then SG.bCost k i else 0
  d k i := WithLp.toLp 2 fun p : JointIdx (fun _ : Fin N ↦ 1) ↦
    if p.1 = i then -SG.aInc k i else 0
  L k _ := SG.sgLMat k
  Q_symm k _ := SG.sgQMat_isSymm k
  R_symm k i := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases hpq : p = q
    · subst hpq; rfl
    · have hqp : q ≠ p := Ne.symm hpq
      simp [hpq, hqp]
  D_symm k i := by
    ext p q
    simp only [Matrix.transpose_apply, Matrix.of_apply, and_comm]

/-- Change-of-variables map `u_k^i = P_k^i X_k - I_k^i` from smart-grid consumption profiles to
`NZDG1` unconstrained control profiles. -/
def toUProfile (SG : SmartGridData N K S m) (I : IProf K m) : UProfile K m :=
  fun k ↦ WithLp.toLp 2 fun p : JointIdx m ↦
    (matVec (SG.Pdem k p.1) (SG.sgStateTraj I k.castSucc) - I k p.1) p.2

/-- Definitional equality for `toUProfile`. -/
theorem toUProfile_def (SG : SmartGridData N K S m) (I : IProf K m) :
    SG.toUProfile I = fun k ↦ WithLp.toLp 2 fun p : JointIdx m ↦
      (matVec (SG.Pdem k p.1) (SG.sgStateTraj I k.castSucc) - I k p.1) p.2 := by rfl

/-- Coordinate evaluation of `toUProfile`. -/
@[simp] theorem toUProfile_apply (SG : SmartGridData N K S m) (I : IProf K m) (k : Fin K)
    (p : JointIdx m) :
    SG.toUProfile I k p =
      (matVec (SG.Pdem k p.1) (SG.sgStateTraj I k.castSucc) - I k p.1) p.2 := by rfl

/-- Player-`i` block of `SG.toUProfile I k` equals `P_k^i X_k - I_k^i`. -/
@[simp] theorem playerVec_toUProfile (SG : SmartGridData N K S m) (I : IProf K m) (k : Fin K)
    (i : Fin N) :
    playerVec (SG.toUProfile I k) i =
      matVec (SG.Pdem k i) (SG.sgStateTraj I k.castSucc) - I k i := by
  ext j; simp

/-- Change-of-variables map `v_k = [K_k^1, ..., K_k^N]ᵀ` from smart-grid storage profiles to
`NZDG1` constrained control profiles. -/
def toVProfile (_ : SmartGridData N K S m) (B : KProf K N) : VProfile K (fun _ : Fin N ↦ 1) :=
  fun k ↦ WithLp.toLp 2 fun p : JointIdx (fun _ : Fin N ↦ 1) ↦ B k p.1

/-- Definitional equality for `toVProfile`. -/
theorem toVProfile_def (SG : SmartGridData N K S m) (B : KProf K N) :
    SG.toVProfile B =
      fun k ↦ WithLp.toLp 2 fun p : JointIdx (fun _ : Fin N ↦ 1) ↦ B k p.1 := by rfl

/-- Coordinate evaluation of `toVProfile`. -/
@[simp] theorem toVProfile_apply (SG : SmartGridData N K S m) (B : KProf K N) (k : Fin (K + 1))
    (p : JointIdx (fun _ : Fin N ↦ 1)) : SG.toVProfile B k p = B k p.1 := by rfl

/-- Exact trajectory equivalence between the smart-grid dynamics and the reduced `NZDG1` state
trajectory: `x_k = [X_k; X_{k-1}]`. -/
theorem sg_stateTraj_equiv (SG : SmartGridData N K S m) (I : IProf K m) (k : Fin (K + 1)) :
    SG.toLQGameData.toNZDG.stateTraj (SG.toUProfile I) k =
      stackState (SG.sgStateTraj I k) (SG.sgPrevState I k) := by
  refine Fin.induction ?_ ?_ k
  · rw [NZDG.stateTraj_zero, sgStateTraj_zero, sgPrevState_zero, LQGameData.toNZDG_x0]; rfl
  · intro k' ih
    rw [NZDG.stateTraj_succ, ih, LQGameData.toNZDG_f]
    ext l
    refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) l
    · simp only [PiLp.add_apply, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
        stackState_castAdd, stackState_natAdd, toLQGameData, Matrix.of_apply, Fin.addCases_left,
        Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero, sgStateTraj_succ]
      have hA : ∑ c : Fin S,
          (SG.Atilde k' + ∑ i : Fin N, SG.Btilde k' i * SG.Pdem k' i) r c *
            SG.sgStateTraj I k'.castSucc c =
          matVec (SG.Atilde k') (SG.sgStateTraj I k'.castSucc) r +
            ∑ i : Fin N, matVec (SG.Btilde k' i)
              (matVec (SG.Pdem k' i) (SG.sgStateTraj I k'.castSucc)) r := by
        simp only [Matrix.add_apply, Matrix.sum_apply, add_mul, Finset.sum_add_distrib,
          Finset.sum_mul]
        congr 1
        · rw [matVec_apply, Matrix.mulVec, dotProduct]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← matVec_mul, matVec_apply, Matrix.mulVec, dotProduct]
      have hB : ∑ q : JointIdx m,
          -(SG.Btilde k' q.1 r q.2) * SG.toUProfile I k' q =
          ∑ i : Fin N, (matVec (SG.Btilde k' i) (I k' i) r -
            matVec (SG.Btilde k' i) (matVec (SG.Pdem k' i) (SG.sgStateTraj I k'.castSucc)) r) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [toUProfile_apply, PiLp.sub_apply, matVec_apply, Matrix.mulVec, dotProduct,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum : (∑ i : Fin N, matVec (SG.Btilde k' i) (I k' i)) r =
          ∑ i : Fin N, matVec (SG.Btilde k' i) (I k' i) r := by
        rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [hA, hB, hsum, Finset.sum_sub_distrib, matVec_apply, Matrix.mulVec, dotProduct]
      ring
    · simp only [PiLp.add_apply, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
        stackState_castAdd, stackState_natAdd, toLQGameData, Matrix.of_apply, Fin.addCases_right,
        Fin.addCases_left, zero_mul, Finset.sum_const_zero, add_zero, sgPrevState_succ,
        Matrix.one_apply]
      simp

/-- Exact admissibility equivalence between the smart-grid storage constraints and `NZDG1`
admissibility. -/
theorem sg_admissible_iff (SG : SmartGridData N K S m) (I : IProf K m) (B : KProf K N) :
    SG.IsAdmissible I B ↔
      SG.toLQGameData.toNZDG.IsAdmissiblePair (SG.toUProfile I) (SG.toVProfile B) := by
  rw [isAdmissible_iff, NZDG.isAdmissiblePair_iff]
  have hU : ∀ k : Fin K, SG.toUProfile I k ∈ SG.toLQGameData.toNZDG.jointU k := fun k ↦ by
    rw [NZDG.mem_jointU_iff, LQGameData.toNZDG_U]
    intro i; exact Set.mem_univ _
  simp only [hU, implies_true, true_and, vecNonneg_iff, sg_stateTraj_equiv, LQGameData.toNZDG_h]
  refine forall_congr' fun k ↦ ?_
  have hM : ∀ l : Fin (1 + N),
      (matVec (SG.toLQGameData.M k) (stackState (SG.sgStateTraj I k) (SG.sgPrevState I k)) +
        matVec (SG.toLQGameData.Nmat k) (SG.toVProfile B k) + SG.toLQGameData.rVec k) l =
      Fin.addCases
        (fun _ ↦ (∑ j : Fin S, SG.sgStateTraj I k j) - (∑ i : Fin N, B k i) - SG.eps k)
        (fun i ↦ SG.Kmax i - B k i) l := fun l ↦ by
    refine Fin.addCases (fun a ↦ ?_) (fun i ↦ ?_) l
    · simp only [PiLp.add_apply, matVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add,
        Fintype.sum_sigma, Fin.sum_univ_one, stackState_castAdd, stackState_natAdd, toLQGameData,
        Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, one_mul, zero_mul, neg_one_mul,
        Finset.sum_const_zero, add_zero, toVProfile_apply, Finset.sum_neg_distrib]
      ring
    · simp only [PiLp.add_apply, matVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma,
        Fin.sum_univ_one, toLQGameData, Matrix.of_apply, Fin.addCases_right, zero_mul,
        Finset.sum_const_zero, zero_add, toVProfile_apply]
      have hsum : (∑ x : Fin N, (if x = i then (-1 : ℝ) else 0) * B k x) = -B k i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hx; simp [hx]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum]
      ring
  simp_rw [hM]
  constructor
  · rintro ⟨htot, hcap⟩
    refine ⟨fun l ↦ Fin.addCases
      (fun _ ↦ by rw [Fin.addCases_left]; linarith)
      (fun i ↦ by rw [Fin.addCases_right]; linarith [(hcap i).2]) l,
      fun p ↦ by simpa using (hcap p.1).1⟩
  · rintro ⟨hh, hv⟩
    refine ⟨?_, fun i ↦ ⟨?_, ?_⟩⟩
    · have h0 := hh (Fin.castAdd N (0 : Fin 1))
      simp only [Fin.addCases_left] at h0
      linarith
    · simpa using hv ⟨i, 0⟩
    · have hi := hh (Fin.natAdd 1 i)
      simp only [Fin.addCases_right] at hi
      linarith

private theorem quadForm_sgQMat_castSucc (SG : SmartGridData N K S m) (k : Fin K)
    (x y : StateVec S) :
    quadForm (SG.sgQMat k.castSucc) (stackState x y) = SG.qCost k * ‖x - y‖ ^ 2 := by
  rw [quadForm_def, PiLp.inner_apply, Fin.sum_univ_add, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, matVec_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_add, stackState_castAdd, stackState_natAdd, sgQMat, Fin.lastCases_castSucc,
    Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, PiLp.sub_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

private theorem quadForm_sgQMat_last (SG : SmartGridData N K S m) (x y : StateVec S) :
    quadForm (SG.sgQMat (Fin.last K)) (stackState x y) = SG.qKCost * ‖x‖ ^ 2 := by
  rw [quadForm_def, PiLp.inner_apply, Fin.sum_univ_add, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, Finset.mul_sum]
  have hbot : ∑ r : Fin S,
      ⟪stackState x y (Fin.natAdd S r),
        matVec (SG.sgQMat (Fin.last K)) (stackState x y) (Fin.natAdd S r)⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, matVec_apply, Matrix.mulVec, dotProduct,
        sgQMat, Fin.lastCases_last, Matrix.of_apply, Fin.addCases_right, zero_mul,
        Finset.sum_const_zero]
  rw [hbot, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, matVec_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_add, stackState_castAdd, stackState_natAdd, sgQMat, Fin.lastCases_last,
    Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
  ring

private theorem quadForm_sgR (SG : SmartGridData N K S m) (k : Fin K) (i : Fin N)
    (u : JointVec m) :
    quadForm (SG.toLQGameData.R k i) u = SG.rCost k i * ‖playerVec u i‖ ^ 2 := by
  rw [quadForm_def, PiLp.inner_apply, Fintype.sum_sigma, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, Finset.mul_sum, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, matVec_apply, Matrix.mulVec, dotProduct,
      toLQGameData, Matrix.of_apply, true_and, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, playerVec_apply]
    ring
  · intro p _ hp
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [matVec_apply, Matrix.mulVec, dotProduct, toLQGameData, hp]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem quadForm_sgD (SG : SmartGridData N K S m) (k : Fin (K + 1)) (i : Fin N)
    (B : KProf K N) :
    quadForm (SG.toLQGameData.D k i) (SG.toVProfile B k) = SG.bCost k i * (B k i) ^ 2 := by
  rw [quadForm_def, PiLp.inner_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · rw [Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial, matVec_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sigma, Fin.sum_univ_one, toLQGameData, Matrix.of_apply, true_and,
      toVProfile_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · intro p _ hp
    rw [Fin.sum_univ_one]
    simp [matVec_apply, Matrix.mulVec, dotProduct, toLQGameData, hp]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem inner_sgd (SG : SmartGridData N K S m) (k : Fin (K + 1)) (i : Fin N)
    (B : KProf K N) :
    ⟪SG.toLQGameData.d k i, SG.toVProfile B k⟫_ℝ = -(SG.aInc k i * B k i) := by
  rw [PiLp.inner_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · rw [Fin.sum_univ_one]; simp [toLQGameData, toVProfile_apply]; ring
  · intro p _ hp; rw [Fin.sum_univ_one]; simp [toLQGameData, hp]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem inner_sgL (SG : SmartGridData N K S m) (k : Fin (K + 1)) (x y : StateVec S)
    (B : KProf K N) :
    ⟪stackState x y, matVec (SG.sgLMat k) (SG.toVProfile B k)⟫_ℝ =
      -∑ j : Fin S, ∑ p : Fin N, x j * SG.Ltilde k j p * B k p := by
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  have hbot : ∑ r : Fin S,
      ⟪stackState x y (Fin.natAdd S r),
        matVec (SG.sgLMat k) (SG.toVProfile B k) (Fin.natAdd S r)⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, matVec_apply, Matrix.mulVec, dotProduct,
        sgLMat, Matrix.of_apply, Fin.addCases_right, zero_mul, Finset.sum_const_zero]
  rw [hbot, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, stackState_castAdd, matVec_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_sigma, Fin.sum_univ_one, sgLMat, Matrix.of_apply, Fin.addCases_left,
    toVProfile_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Exact player-objective equivalence between the smart-grid game and the reduced `NZDG1`
objective functional under the change of variables `(I, B) ↦ (toUProfile I, toVProfile B)`. -/
theorem sg_playerObj_eq (SG : SmartGridData N K S m) (i : Fin N) (I : IProf K m) (B : KProf K N) :
    SG.playerObj i I B =
      SG.toLQGameData.toNZDG.playerObj i (SG.toUProfile I) (SG.toVProfile B) := by
  rw [playerObj_apply, NZDG.playerObj_apply, Fin.sum_univ_castSucc]
  simp only [sg_stateTraj_equiv, LQGameData.toNZDG_g, LQGameData.toNZDG_gK]
  have hp0 : ∀ k : Fin (K + 1), SG.toLQGameData.p k i = 0 := fun _ ↦ rfl
  have hQ0 : ∀ k : Fin (K + 1), SG.toLQGameData.Q k i = SG.sgQMat k := fun _ ↦ rfl
  have hL0 : ∀ k : Fin (K + 1), SG.toLQGameData.L k i = SG.sgLMat k := fun _ ↦ rfl
  simp only [hp0, hQ0, hL0, inner_zero_left, add_zero, quadForm_sgQMat_castSucc,
    quadForm_sgQMat_last, quadForm_sgR, playerVec_toUProfile, quadForm_sgD, inner_sgd, inner_sgL,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, mul_assoc]
  ring

/-! ### 4. Verification of Theorem 4.2 Conditions and Assembled `OCP1` -/

private theorem posDef_diagonal_of_pos {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : ι → ℝ} (hf : ∀ p, 0 < f p) : (Matrix.diagonal f).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext p q; by_cases h : p = q <;> simp [Matrix.conjTranspose_apply, h, Ne.symm],
    fun x hx ↦ ?_⟩
  obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hx
  have hsum : star x ⬝ᵥ Matrix.diagonal f *ᵥ x = ∑ p : ι, f p * (x p) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum]
  exact Finset.sum_pos' (fun p _ ↦ mul_nonneg (le_of_lt (hf p)) (sq_nonneg _))
    ⟨p₀, Finset.mem_univ p₀, mul_pos (hf p₀) (sq_pos_of_ne_zero hp₀)⟩

/-- The reduced smart-grid LQ game `SG.toLQGameData` satisfies all parameter symmetry conditions
of Theorem 4.2 (eq. (30)). -/
theorem sg_satisfiesPotentialCond (SG : SmartGridData N K S m) :
    SG.toLQGameData.SatisfiesPotentialCond := by
  rw [LQGameData.satisfiesPotentialCond_def]
  refine ⟨?_, fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩, ?_⟩
  · intro k i j hij a b
    have hne : (⟨i, a⟩ : JointIdx m) ≠ ⟨j, b⟩ := fun h ↦ hij (congrArg Sigma.fst h)
    simp [toLQGameData, hne, hij]
  · intro k i j hij a b
    simp [toLQGameData, hij, hij.symm]

/-- **Section 5 OLPDG Verification**: by Theorem 4.2, the reduced smart-grid game is an open-loop
potential difference game with potential costs given by `potentialOCPData`. -/
theorem sg_is_olpdg [NeZero N] (SG : SmartGridData N K S m) :
    SG.toLQGameData.toNZDG.IsOLPDGWith
        (SG.toLQGameData.potentialOCPData SG.sg_satisfiesPotentialCond).toPotentialCosts ∧
      SG.toLQGameData.toNZDG.IsOLPDG := by
  have h := theorem_4_2_lq_restrictions SG.toLQGameData SG.sg_satisfiesPotentialCond
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Explicit block-diagonal formula `R_k = diag(r_k^i I_{m_i})` for the assembled `OCP1` control
cost matrix. -/
theorem potentialOCPData_R_eq [NeZero N] (SG : SmartGridData N K S m) (k : Fin K) :
    (SG.toLQGameData.potentialOCPData SG.sg_satisfiesPotentialCond).R k =
      Matrix.diagonal (fun p : JointIdx m ↦ SG.rCost k p.1) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [LQGameData.potentialOCPData_R, toLQGameData, Matrix.of_apply, true_and,
    Matrix.diagonal_apply]

/-- The assembled `OCP1` control cost matrix `R_k` is positive definite for every stage `k`. -/
theorem potentialOCPData_R_posDef [NeZero N] (SG : SmartGridData N K S m) (k : Fin K) :
    ((SG.toLQGameData.potentialOCPData SG.sg_satisfiesPotentialCond).R k).PosDef := by
  rw [SG.potentialOCPData_R_eq k]
  exact posDef_diagonal_of_pos fun p ↦ SG.rCost_pos k p.1

/-- Explicit diagonal formula `D_k = diag(b_k^i)` for the assembled `OCP1` storage cost matrix. -/
theorem potentialOCPData_D_eq [NeZero N] (SG : SmartGridData N K S m) (k : Fin (K + 1)) :
    (SG.toLQGameData.potentialOCPData SG.sg_satisfiesPotentialCond).D k =
      Matrix.diagonal (fun p : JointIdx (fun _ : Fin N ↦ 1) ↦ SG.bCost k p.1) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [LQGameData.potentialOCPData_D, toLQGameData, Matrix.of_apply, true_and,
    Matrix.diagonal_apply]
  have ha : a = 0 := Fin.eq_zero a
  have hb : b = 0 := Fin.eq_zero b
  subst ha hb
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Whenever all battery storage unit costs `b_k^i` are strictly positive, the assembled `OCP1`
storage quadratic cost matrix `D_k` is positive definite. -/
theorem potentialOCPData_D_posDef [NeZero N] (SG : SmartGridData N K S m) (k : Fin (K + 1))
    (hb : ∀ i : Fin N, 0 < SG.bCost k i) :
    ((SG.toLQGameData.potentialOCPData SG.sg_satisfiesPotentialCond).D k).PosDef := by
  rw [SG.potentialOCPData_D_eq k]
  exact posDef_diagonal_of_pos fun p ↦ hb p.1

/-- Explicit formula `d_k = [-a_k^1, ..., -a_k^N]ᵀ` for the assembled `OCP1` storage incentive
vector. -/
theorem potentialOCPData_d_eq [NeZero N] (SG : SmartGridData N K S m) (k : Fin (K + 1)) :
    (SG.toLQGameData.potentialOCPData SG.sg_satisfiesPotentialCond).d k =
      WithLp.toLp 2 (fun p : JointIdx (fun _ : Fin N ↦ 1) ↦ -SG.aInc k p.1) := by
  ext ⟨i, a⟩
  simp [LQGameData.potentialOCPData_d, toLQGameData]

/-- Explicit formula `Q_k = sgQMat k` for the assembled `OCP1` state quadratic cost matrix. -/
theorem potentialOCPData_Q_eq [NeZero N] (SG : SmartGridData N K S m) (k : Fin (K + 1)) :
    (SG.toLQGameData.potentialOCPData SG.sg_satisfiesPotentialCond).Q k = SG.sgQMat k :=
  SG.toLQGameData.potentialOCPData_Q SG.sg_satisfiesPotentialCond k 0

/-- Explicit formula `p_k = 0` for the assembled `OCP1` state linear cost vector. -/
theorem potentialOCPData_p_eq [NeZero N] (SG : SmartGridData N K S m) (k : Fin (K + 1)) :
    (SG.toLQGameData.potentialOCPData SG.sg_satisfiesPotentialCond).p k = 0 :=
  SG.toLQGameData.potentialOCPData_p SG.sg_satisfiesPotentialCond k 0

/-- Explicit formula `L_k = [-\tilde{L}_k; 0]` for the assembled `OCP1` cross-term matrix. -/
theorem potentialOCPData_L_eq [NeZero N] (SG : SmartGridData N K S m) (k : Fin (K + 1)) :
    (SG.toLQGameData.potentialOCPData SG.sg_satisfiesPotentialCond).L k = SG.sgLMat k :=
  SG.toLQGameData.potentialOCPData_L SG.sg_satisfiesPotentialCond k 0

end SmartGridData

end Papers.arxiv_2011_01674
