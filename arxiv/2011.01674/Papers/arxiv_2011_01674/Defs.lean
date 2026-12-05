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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Core Definitions for Open-Loop Potential Difference Games with Inequality Constraints

This module defines the finite-horizon discrete-time non-zero sum difference game (`NZDG`),
standing feasibility/regularity assumptions (Assumption 2.1), open-loop Nash equilibrium
(Definition 2.2), the associated inequality-constrained optimal control problem (`OCP`),
open-loop potential difference games (Definition 3.1), and instantaneous/terminal Lagrangians
and first-order/minimum optimality conditions from Sections 2 and 3 of Prasad and Reddy
(`arXiv:2011.01674`).
-/

public section

open scoped BigOperators InnerProductSpace Gradient ContDiff

namespace Papers.arxiv_2011_01674

/-! ### Vector Space Carriers and Player-Block Operations -/

/-- State vector space `ℝ^n` carried as `EuclideanSpace ℝ (Fin n)`. -/
public abbrev StateVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Joint index type `Σ i : Fin N, Fin (d i)` for stacked player vectors. -/
public abbrev JointIdx {N : ℕ} (d : Fin N → ℕ) := Σ i : Fin N, Fin (d i)

/-- Stacked player vector space `∏ i, ℝ^(d i)` carried as a flat Euclidean space. -/
public abbrev JointVec {N : ℕ} (d : Fin N → ℕ) := EuclideanSpace ℝ (JointIdx d)

/-- Constraint codomain `ℝ^r` carried as `EuclideanSpace ℝ (Fin r)`. -/
public abbrev ConCod (r : ℕ) := EuclideanSpace ℝ (Fin r)

/-- Open-loop `u`-strategy profile `{u_k, k ∈ {0, ..., K - 1}}`. -/
public abbrev UProfile (K : ℕ) {N : ℕ} (m : Fin N → ℕ) := Fin K → JointVec m

/-- Open-loop `v`-strategy profile `{v_k, k ∈ {0, ..., K}}`. -/
public abbrev VProfile (K : ℕ) {N : ℕ} (s : Fin N → ℕ) := Fin (K + 1) → JointVec s

/-- Extract player `i`'s subvector from a stacked joint vector. -/
def playerVec {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) (i : Fin N) :
    EuclideanSpace ℝ (Fin (d i)) :=
  WithLp.toLp 2 (fun j ↦ v ⟨i, j⟩)

/-- Definitional equality for `playerVec`. -/
theorem playerVec_def {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) (i : Fin N) :
    playerVec v i = WithLp.toLp 2 (fun j ↦ v ⟨i, j⟩) := by rfl

/-- Coordinate evaluation of `playerVec`. -/
@[simp] theorem playerVec_apply {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) (i : Fin N)
    (j : Fin (d i)) : playerVec v i j = v ⟨i, j⟩ := by rfl

/-- Replace player `i`'s block in a stacked joint vector by `w`. -/
def updatePlayerVec {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) (i : Fin N)
    (w : EuclideanSpace ℝ (Fin (d i))) : JointVec d :=
  WithLp.toLp 2 (fun p ↦ if h : p.1 = i then w (h ▸ p.2) else v p)

/-- Definitional equality for `updatePlayerVec`. -/
theorem updatePlayerVec_def {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) (i : Fin N)
    (w : EuclideanSpace ℝ (Fin (d i))) :
    updatePlayerVec v i w =
      WithLp.toLp 2 (fun p ↦ if h : p.1 = i then w (h ▸ p.2) else v p) := by rfl

/-- Coordinate evaluation of `updatePlayerVec` at the updated player `i`. -/
@[simp] theorem updatePlayerVec_self {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) (i : Fin N)
    (w : EuclideanSpace ℝ (Fin (d i))) (j : Fin (d i)) :
    updatePlayerVec v i w ⟨i, j⟩ = w j := by
  simp [updatePlayerVec]

/-- Coordinate evaluation of `updatePlayerVec` at any other player `p ≠ i`. -/
@[simp] theorem updatePlayerVec_ne {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) {i p : Fin N}
    (hp : p ≠ i) (w : EuclideanSpace ℝ (Fin (d i))) (j : Fin (d p)) :
    updatePlayerVec v i w ⟨p, j⟩ = v ⟨p, j⟩ := by
  simp [updatePlayerVec, hp]

/-- Extracting player `i` from `updatePlayerVec v i w` returns `w`. -/
@[simp] theorem playerVec_updatePlayerVec_self {N : ℕ} {d : Fin N → ℕ} (v : JointVec d)
    (i : Fin N) (w : EuclideanSpace ℝ (Fin (d i))) :
    playerVec (updatePlayerVec v i w) i = w := by
  ext j; simp

/-- Extracting player `p ≠ i` from `updatePlayerVec v i w` leaves `playerVec v p` unchanged. -/
@[simp] theorem playerVec_updatePlayerVec_ne {N : ℕ} {d : Fin N → ℕ} (v : JointVec d)
    {i p : Fin N} (hp : p ≠ i) (w : EuclideanSpace ℝ (Fin (d i))) :
    playerVec (updatePlayerVec v i w) p = playerVec v p := by
  ext j; simp [hp]

/-- Updating player `i` with its own subvector leaves `v` unchanged. -/
@[simp] theorem updatePlayerVec_playerVec {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) (i : Fin N) :
    updatePlayerVec v i (playerVec v i) = v := by
  ext ⟨p, j⟩
  by_cases h : p = i
  · subst h; simp
  · simp [h]

/-- Consecutive updates at player `i` overwrite the earlier value. -/
@[simp] theorem updatePlayerVec_idem {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) (i : Fin N)
    (w₁ w₂ : EuclideanSpace ℝ (Fin (d i))) :
    updatePlayerVec (updatePlayerVec v i w₁) i w₂ = updatePlayerVec v i w₂ := by
  ext ⟨p, j⟩
  by_cases h : p = i
  · subst h; simp
  · simp [h]

/-- Continuous linear embedding of player `i`'s block into the stacked space `JointVec d`. -/
noncomputable def embedPlayerCLM {N : ℕ} {d : Fin N → ℕ} (i : Fin N) :
    EuclideanSpace ℝ (Fin (d i)) →L[ℝ] JointVec d :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ updatePlayerVec 0 i w
      map_add' := fun w₁ w₂ ↦ by
        ext ⟨p, j⟩
        by_cases h : p = i
        · subst h; simp
        · simp [h]
      map_smul' := fun c w ↦ by
        ext ⟨p, j⟩
        by_cases h : p = i
        · subst h; simp
        · simp [h] }

/-- Evaluation of `embedPlayerCLM`. -/
@[simp] theorem embedPlayerCLM_apply {N : ℕ} {d : Fin N → ℕ} (i : Fin N)
    (w : EuclideanSpace ℝ (Fin (d i))) :
    embedPlayerCLM i w = updatePlayerVec 0 i w := by rfl

/-- `updatePlayerVec v i` is an affine translation of `embedPlayerCLM i`. -/
theorem updatePlayerVec_eq_add_embed {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) (i : Fin N)
    (w : EuclideanSpace ℝ (Fin (d i))) :
    updatePlayerVec v i w = updatePlayerVec v i 0 + embedPlayerCLM i w := by
  ext ⟨p, j⟩
  by_cases h : p = i
  · subst h; simp
  · simp [h]

/-- Inner product of a stacked vector with an embedded player block equals the block inner
product. -/
theorem inner_embedPlayerCLM {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) (i : Fin N)
    (w : EuclideanSpace ℝ (Fin (d i))) :
    ⟪v, embedPlayerCLM i w⟫_ℝ = ⟪playerVec v i, w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro p _ hp
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hp]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Unilateral update of a `u`-strategy profile replacing player `i`'s trajectory by `wi`. -/
def updateUProfile {K N : ℕ} {m : Fin N → ℕ} (u : UProfile K m) (i : Fin N)
    (wi : Fin K → EuclideanSpace ℝ (Fin (m i))) : UProfile K m :=
  fun k ↦ updatePlayerVec (u k) i (wi k)

/-- Definitional equality for `updateUProfile`. -/
theorem updateUProfile_def {K N : ℕ} {m : Fin N → ℕ} (u : UProfile K m) (i : Fin N)
    (wi : Fin K → EuclideanSpace ℝ (Fin (m i))) :
    updateUProfile u i wi = fun k ↦ updatePlayerVec (u k) i (wi k) := by rfl

/-- Stage evaluation of `updateUProfile`. -/
@[simp] theorem updateUProfile_apply {K N : ℕ} {m : Fin N → ℕ} (u : UProfile K m) (i : Fin N)
    (wi : Fin K → EuclideanSpace ℝ (Fin (m i))) (k : Fin K) :
    updateUProfile u i wi k = updatePlayerVec (u k) i (wi k) := by rfl

/-- Updating `u` with player `i`'s existing trajectory leaves `u` unchanged. -/
@[simp] theorem updateUProfile_self {K N : ℕ} {m : Fin N → ℕ} (u : UProfile K m) (i : Fin N) :
    updateUProfile u i (fun k ↦ playerVec (u k) i) = u := by
  funext k; simp

/-- Unilateral update of a `v`-strategy profile replacing player `i`'s trajectory by `zi`. -/
def updateVProfile {K N : ℕ} {s : Fin N → ℕ} (v : VProfile K s) (i : Fin N)
    (zi : Fin (K + 1) → EuclideanSpace ℝ (Fin (s i))) : VProfile K s :=
  fun k ↦ updatePlayerVec (v k) i (zi k)

/-- Definitional equality for `updateVProfile`. -/
theorem updateVProfile_def {K N : ℕ} {s : Fin N → ℕ} (v : VProfile K s) (i : Fin N)
    (zi : Fin (K + 1) → EuclideanSpace ℝ (Fin (s i))) :
    updateVProfile v i zi = fun k ↦ updatePlayerVec (v k) i (zi k) := by rfl

/-- Stage evaluation of `updateVProfile`. -/
@[simp] theorem updateVProfile_apply {K N : ℕ} {s : Fin N → ℕ} (v : VProfile K s) (i : Fin N)
    (zi : Fin (K + 1) → EuclideanSpace ℝ (Fin (s i))) (k : Fin (K + 1)) :
    updateVProfile v i zi k = updatePlayerVec (v k) i (zi k) := by rfl

/-- Updating `v` with player `i`'s existing trajectory leaves `v` unchanged. -/
@[simp] theorem updateVProfile_self {K N : ℕ} {s : Fin N → ℕ} (v : VProfile K s) (i : Fin N) :
    updateVProfile v i (fun k ↦ playerVec (v k) i) = v := by
  funext k; simp

/-- Componentwise nonnegativity `v ≥ 0` on `EuclideanSpace ℝ ι`. -/
def VecNonneg {ι : Type*} (v : EuclideanSpace ℝ ι) : Prop :=
  ∀ j, 0 ≤ v j

/-- Definitional equality for `VecNonneg`. -/
theorem vecNonneg_def {ι : Type*} (v : EuclideanSpace ℝ ι) :
    VecNonneg v = ∀ j, 0 ≤ v j := by rfl

/-- Componentwise characterization of `VecNonneg`. -/
@[simp] theorem vecNonneg_iff {ι : Type*} {v : EuclideanSpace ℝ ι} :
    VecNonneg v ↔ ∀ j, 0 ≤ v j := by rfl

/-- Complementarity condition `0 ≤ a ⊥ b ≥ 0` on `EuclideanSpace ℝ ι`. -/
def VecComp {ι : Type*} (a b : EuclideanSpace ℝ ι) : Prop :=
  VecNonneg a ∧ VecNonneg b ∧ ∀ j, a j * b j = 0

/-- Definitional equality for `VecComp`. -/
theorem vecComp_def {ι : Type*} (a b : EuclideanSpace ℝ ι) :
    VecComp a b = (VecNonneg a ∧ VecNonneg b ∧ ∀ j, a j * b j = 0) := by rfl

/-- Componentwise characterization of `VecComp`. -/
@[simp] theorem vecComp_iff {ι : Type*} {a b : EuclideanSpace ℝ ι} :
    VecComp a b ↔ VecNonneg a ∧ VecNonneg b ∧ ∀ j, a j * b j = 0 := by rfl

/-- Inner-product characterization of complementarity `0 ≤ a ⊥ b ≥ 0`. -/
theorem vecComp_iff_inner_eq_zero {ι : Type*} [Fintype ι] {a b : EuclideanSpace ℝ ι} :
    VecComp a b ↔ VecNonneg a ∧ VecNonneg b ∧ ⟪a, b⟫_ℝ = 0 := by
  constructor
  · rintro ⟨ha, hb, hab⟩
    refine ⟨ha, hb, ?_⟩
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [mul_comm, hab j]
  · rintro ⟨ha, hb, hinner⟩
    refine ⟨ha, hb, fun j ↦ ?_⟩
    rw [PiLp.inner_apply] at hinner
    have hnn : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ ⟪a i, b i⟫_ℝ := fun i _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]
      exact mul_nonneg (hb i) (ha i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hinner j (Finset.mem_univ j)
    simp only [RCLike.inner_apply, conj_trivial] at hj
    linarith [mul_comm (a j) (b j)]

/-- Fréchet derivative of `updatePlayerVec v i` is `embedPlayerCLM i`. -/
theorem hasFDerivAt_updatePlayerVec {N : ℕ} {d : Fin N → ℕ} (v : JointVec d) (i : Fin N)
    (w : EuclideanSpace ℝ (Fin (d i))) :
    HasFDerivAt (fun z ↦ updatePlayerVec v i z) (embedPlayerCLM i) w := by
  have heq : (fun z ↦ updatePlayerVec v i z) =
      fun z ↦ updatePlayerVec v i 0 + embedPlayerCLM i z :=
    funext (updatePlayerVec_eq_add_embed v i)
  rw [heq]
  have hadd := (hasFDerivAt_const (updatePlayerVec v i 0) w).add (embedPlayerCLM i).hasFDerivAt
  rwa [zero_add] at hadd

/-- Chain rule for the player-`i` block gradient of a differentiable function on `JointVec d`. -/
theorem playerVec_gradient_eq_gradient_update {N : ℕ} {d : Fin N → ℕ}
    {φ : JointVec d → ℝ} {v : JointVec d} (hφ : DifferentiableAt ℝ φ v) (i : Fin N) :
    playerVec (gradient φ v) i =
      gradient (fun w ↦ φ (updatePlayerVec v i w)) (playerVec v i) := by
  have hcomp : HasGradientAt (fun w ↦ φ (updatePlayerVec v i w))
      (playerVec (gradient φ v) i) (playerVec v i) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 : HasFDerivAt φ ((InnerProductSpace.toDual ℝ (JointVec d)) (gradient φ v))
        (updatePlayerVec v i (playerVec v i)) := by
      rw [updatePlayerVec_playerVec]
      exact hasGradientAt_iff_hasFDerivAt.1 hφ.hasGradientAt
    have h3 := h1.comp (playerVec v i) (hasFDerivAt_updatePlayerVec v i (playerVec v i))
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d i))))
        (playerVec (gradient φ v) i) =
        ((InnerProductSpace.toDual ℝ (JointVec d)) (gradient φ v)).comp (embedPlayerCLM i) := by
      ext w
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        inner_embedPlayerCLM]
    rw [hdual]
    exact h3
  exact hcomp.gradient.symm

/-! ### Section 2: Non-Zero Sum Difference Game (`NZDG`) -/

/-- A finite-horizon `N`-player non-zero sum difference game (`NZDG`, Section 2, eqs. (1)–(3))
with dynamics `x_{k+1} = f_k(x_k, u_k)`, coupled inequality constraints `h_k(x_k, v_k) ≥ 0`,
`v_k ≥ 0`, admissible `u`-action sets `U_k^i`, and player costs `g_k^i, g_K^i`. -/
structure NZDG (N K n r : ℕ) (m s : Fin N → ℕ) where
  /-- Initial state `x_0 ∈ ℝ^n`. -/
  x0 : StateVec n
  /-- Admissible `u`-action sets `U_k^i ⊂ ℝ^{m_i}` for `k < K` and `i ∈ Fin N`. -/
  U : Fin K → (i : Fin N) → Set (EuclideanSpace ℝ (Fin (m i)))
  /-- State transition dynamics `f_k : ℝ^n × ℝ^m → ℝ^n` for `k < K`. -/
  f : Fin K → StateVec n → JointVec m → StateVec n
  /-- Coupled inequality constraint maps `h_k : ℝ^n × ℝ^s → ℝ^r` for `k ≤ K`. -/
  h : Fin (K + 1) → StateVec n → JointVec s → ConCod r
  /-- Instantaneous stage cost functions `g_k^i : ℝ^n × ℝ^m × ℝ^s → ℝ` for `k < K`. -/
  g : Fin K → Fin N → StateVec n → JointVec m → JointVec s → ℝ
  /-- Terminal cost functions `g_K^i : ℝ^n × ℝ^s → ℝ`. -/
  gK : Fin N → StateVec n → JointVec s → ℝ

namespace NZDG

variable {N K n r : ℕ} {m s : Fin N → ℕ}

/-- Joint admissible `u`-control set `U_k = ∏_i U_k^i` at stage `k < K`. -/
def jointU (G : NZDG N K n r m s) (k : Fin K) : Set (JointVec m) :=
  {u | ∀ i, playerVec u i ∈ G.U k i}

/-- Definitional equality for `jointU`. -/
theorem jointU_def (G : NZDG N K n r m s) (k : Fin K) :
    G.jointU k = {u | ∀ i, playerVec u i ∈ G.U k i} := by rfl

/-- Membership characterization for `jointU`. -/
@[simp] theorem mem_jointU_iff (G : NZDG N K n r m s) {k : Fin K} {u : JointVec m} :
    u ∈ G.jointU k ↔ ∀ i, playerVec u i ∈ G.U k i := by rfl

/-- State trajectory `{x_k, k = 0, ..., K}` generated by dynamics (1) from `G.x0` and `u`. -/
def stateTraj (G : NZDG N K n r m s) (u : UProfile K m) : Fin (K + 1) → StateVec n :=
  fun k ↦ Nat.rec (motive := fun j ↦ j ≤ K → StateVec n)
    (fun _ ↦ G.x0)
    (fun j ih hj ↦ G.f ⟨j, Nat.lt_of_succ_le hj⟩ (ih (Nat.le_of_succ_le hj))
      (u ⟨j, Nat.lt_of_succ_le hj⟩))
    k.1 (Nat.le_of_lt_succ k.2)

/-- Initial state of `stateTraj` equals `G.x0`. -/
@[simp] theorem stateTraj_zero (G : NZDG N K n r m s) (u : UProfile K m) :
    G.stateTraj u 0 = G.x0 := by rfl

/-- One-step state transition identity `x_{k+1} = f_k(x_k, u_k)` (eq. (1)). -/
@[simp] theorem stateTraj_succ (G : NZDG N K n r m s) (u : UProfile K m) (k : Fin K) :
    G.stateTraj u k.succ = G.f k (G.stateTraj u k.castSucc) (u k) := by rfl

/-- Set of reachable admissible states `X_k` at stage `k ∈ Fin (K + 1)`. -/
def reachableStates (G : NZDG N K n r m s) (k : Fin (K + 1)) : Set (StateVec n) :=
  {x | ∃ u : UProfile K m, (∀ j, u j ∈ G.jointU j) ∧ G.stateTraj u k = x}

/-- Membership characterization for `reachableStates`. -/
@[simp] theorem mem_reachableStates_iff (G : NZDG N K n r m s) {k : Fin (K + 1)} {x : StateVec n} :
    x ∈ G.reachableStates k ↔
      ∃ u : UProfile K m, (∀ j, u j ∈ G.jointU j) ∧ G.stateTraj u k = x := by rfl

/-- Player `i`'s feasible `v`-action slice `V_k^i(x_k, v_k^{-i})` (Assumption 2.1(1)). -/
def feasibleVSlice (G : NZDG N K n r m s) (k : Fin (K + 1)) (i : Fin N) (x : StateVec n)
    (v : JointVec s) : Set (EuclideanSpace ℝ (Fin (s i))) :=
  {vi | VecNonneg (G.h k x (updatePlayerVec v i vi)) ∧ VecNonneg (updatePlayerVec v i vi)}

/-- Membership characterization for `feasibleVSlice`. -/
@[simp] theorem mem_feasibleVSlice_iff (G : NZDG N K n r m s) {k : Fin (K + 1)} {i : Fin N}
    {x : StateVec n} {v : JointVec s} {vi : EuclideanSpace ℝ (Fin (s i))} :
    vi ∈ G.feasibleVSlice k i x v ↔
      VecNonneg (G.h k x (updatePlayerVec v i vi)) ∧ VecNonneg (updatePlayerVec v i vi) := by rfl

/-- Admissibility of a strategy pair `(u, v)` under dynamics (1) and constraints (2). -/
def IsAdmissiblePair (G : NZDG N K n r m s) (u : UProfile K m) (v : VProfile K s) : Prop :=
  (∀ k : Fin K, u k ∈ G.jointU k) ∧
    (∀ k : Fin (K + 1), VecNonneg (G.h k (G.stateTraj u k) (v k)) ∧ VecNonneg (v k))

/-- Definitional equality for `IsAdmissiblePair`. -/
theorem isAdmissiblePair_def (G : NZDG N K n r m s) (u : UProfile K m) (v : VProfile K s) :
    G.IsAdmissiblePair u v =
      ((∀ k : Fin K, u k ∈ G.jointU k) ∧
        (∀ k : Fin (K + 1), VecNonneg (G.h k (G.stateTraj u k) (v k)) ∧ VecNonneg (v k))) := by
  rfl

/-- Characterization of `IsAdmissiblePair`. -/
@[simp] theorem isAdmissiblePair_iff (G : NZDG N K n r m s) {u : UProfile K m} {v : VProfile K s} :
    G.IsAdmissiblePair u v ↔
      (∀ k : Fin K, u k ∈ G.jointU k) ∧
        (∀ k : Fin (K + 1), VecNonneg (G.h k (G.stateTraj u k) (v k)) ∧ VecNonneg (v k)) := by
  rfl

/-- Every state along an admissible trajectory belongs to `reachableStates`. -/
theorem stateTraj_mem_reachableStates {G : NZDG N K n r m s} {u : UProfile K m} {v : VProfile K s}
    (hadm : G.IsAdmissiblePair u v) (k : Fin (K + 1)) :
    G.stateTraj u k ∈ G.reachableStates k :=
  ⟨u, hadm.1, rfl⟩

/-- Player `i`'s objective functional `J^i(x_0, u, v)` (eq. (3)). -/
def playerObj (G : NZDG N K n r m s) (i : Fin N) (u : UProfile K m) (v : VProfile K s) : ℝ :=
  G.gK i (G.stateTraj u (Fin.last K)) (v (Fin.last K)) +
    ∑ k : Fin K, G.g k i (G.stateTraj u k.castSucc) (u k) (v k.castSucc)

/-- Definitional equality for `playerObj`. -/
theorem playerObj_def (G : NZDG N K n r m s) (i : Fin N) (u : UProfile K m) (v : VProfile K s) :
    G.playerObj i u v =
      G.gK i (G.stateTraj u (Fin.last K)) (v (Fin.last K)) +
        ∑ k : Fin K, G.g k i (G.stateTraj u k.castSucc) (u k) (v k.castSucc) := by rfl

/-- Evaluation formula for `playerObj`. -/
@[simp] theorem playerObj_apply (G : NZDG N K n r m s) (i : Fin N) (u : UProfile K m)
    (v : VProfile K s) :
    G.playerObj i u v =
      G.gK i (G.stateTraj u (Fin.last K)) (v (Fin.last K)) +
        ∑ k : Fin K, G.g k i (G.stateTraj u k.castSucc) (u k) (v k.castSucc) := by rfl

/-- Open-loop Nash equilibrium of `NZDG` (Definition 2.2, `def:NE`): an admissible profile
`(u*, v*)` such that no player `i` can strictly decrease `J^i` by a unilateral admissible
deviation `(w^i, z^i)`. -/
def IsOpenLoopNashEquilibrium (G : NZDG N K n r m s) (uStar : UProfile K m)
    (vStar : VProfile K s) : Prop :=
  G.IsAdmissiblePair uStar vStar ∧
    ∀ (i : Fin N) (wi : Fin K → EuclideanSpace ℝ (Fin (m i)))
      (zi : Fin (K + 1) → EuclideanSpace ℝ (Fin (s i))),
      G.IsAdmissiblePair (updateUProfile uStar i wi) (updateVProfile vStar i zi) →
      G.playerObj i uStar vStar ≤
        G.playerObj i (updateUProfile uStar i wi) (updateVProfile vStar i zi)

/-- Definitional equality for `IsOpenLoopNashEquilibrium`. -/
theorem isOpenLoopNashEquilibrium_def (G : NZDG N K n r m s) (uStar : UProfile K m)
    (vStar : VProfile K s) :
    G.IsOpenLoopNashEquilibrium uStar vStar =
      (G.IsAdmissiblePair uStar vStar ∧
        ∀ (i : Fin N) (wi : Fin K → EuclideanSpace ℝ (Fin (m i)))
          (zi : Fin (K + 1) → EuclideanSpace ℝ (Fin (s i))),
          G.IsAdmissiblePair (updateUProfile uStar i wi) (updateVProfile vStar i zi) →
          G.playerObj i uStar vStar ≤
            G.playerObj i (updateUProfile uStar i wi) (updateVProfile vStar i zi)) := by rfl

/-- Characterization of `IsOpenLoopNashEquilibrium`. -/
@[simp] theorem isOpenLoopNashEquilibrium_iff (G : NZDG N K n r m s) {uStar : UProfile K m}
    {vStar : VProfile K s} :
    G.IsOpenLoopNashEquilibrium uStar vStar ↔
      G.IsAdmissiblePair uStar vStar ∧
        ∀ (i : Fin N) (wi : Fin K → EuclideanSpace ℝ (Fin (m i)))
          (zi : Fin (K + 1) → EuclideanSpace ℝ (Fin (s i))),
          G.IsAdmissiblePair (updateUProfile uStar i wi) (updateVProfile vStar i zi) →
          G.playerObj i uStar vStar ≤
            G.playerObj i (updateUProfile uStar i wi) (updateVProfile vStar i zi) := by rfl

/-- Standing feasibility, separability, and regularity assumptions (Assumption 2.1,
`asm:feasibility`). Separable instantaneous cost pieces `gu_k^i` and `gv_k^i` are carried
explicitly so Assumption 3.5 can reference their partial derivatives cleanly. -/
structure Assumption21 (G : NZDG N K n r m s) where
  /-- (1a) Reachable state sets `X_k` are convex. -/
  convex_reachableStates : ∀ k : Fin (K + 1), Convex ℝ (G.reachableStates k)
  /-- (1b) Player `i`'s feasible `v`-action slices are nonempty, convex, and bounded whenever
  other players' actions satisfy `v_k^{-i} ≥ 0`. -/
  feasibleV_nonempty : ∀ (k : Fin (K + 1)) (i : Fin N) (x : StateVec n) (v : JointVec s),
    x ∈ G.reachableStates k → (∀ p ≠ i, VecNonneg (playerVec v p)) →
    (G.feasibleVSlice k i x v).Nonempty
  feasibleV_convex : ∀ (k : Fin (K + 1)) (i : Fin N) (x : StateVec n) (v : JointVec s),
    x ∈ G.reachableStates k → Convex ℝ (G.feasibleVSlice k i x v)
  feasibleV_bounded : ∀ (k : Fin (K + 1)) (i : Fin N) (x : StateVec n) (v : JointVec s),
    x ∈ G.reachableStates k → Bornology.IsBounded (G.feasibleVSlice k i x v)
  /-- (2) Full row rank of `∂h_k / ∂v_k^i` (surjectivity of the partial Fréchet derivative). -/
  dh_dv_surjective : ∀ (k : Fin (K + 1)) (i : Fin N) (x : StateVec n) (v : JointVec s),
    Function.Surjective
      (fderiv ℝ (fun vi ↦ G.h k x (updatePlayerVec v i vi)) (playerVec v i))
  /-- (3a) Separable `u`-dependent instantaneous cost piece `gu_k^i(x, u)`. -/
  gu : Fin K → Fin N → StateVec n → JointVec m → ℝ
  /-- (3b) Separable `v`-dependent instantaneous cost piece `gv_k^i(x, v)`. -/
  gv : Fin K → Fin N → StateVec n → JointVec s → ℝ
  /-- (3c) Separability identity `g_k^i(x, u, v) = gu_k^i(x, u) + gv_k^i(x, v)`. -/
  separable : ∀ (k : Fin K) (i : Fin N) (x : StateVec n) (u : JointVec m) (v : JointVec s),
    G.g k i x u v = gu k i x u + gv k i x v
  /-- (4) Twice continuous differentiability (`C^2`) of `f_k`, `h_k`, `gu_k^i`, `gv_k^i`, and
  `g_K^i`. -/
  contDiff_f : ∀ k : Fin K, ContDiff ℝ 2 (fun p : StateVec n × JointVec m ↦ G.f k p.1 p.2)
  contDiff_h : ∀ k : Fin (K + 1), ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ G.h k p.1 p.2)
  contDiff_gu : ∀ (k : Fin K) (i : Fin N),
    ContDiff ℝ 2 (fun p : StateVec n × JointVec m ↦ gu k i p.1 p.2)
  contDiff_gv : ∀ (k : Fin K) (i : Fin N),
    ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ gv k i p.1 p.2)
  contDiff_gK : ∀ i : Fin N,
    ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ G.gK i p.1 p.2)

/-! ### Section 3: Optimal Control Problem (`OCP`), OLPDG, and Lagrangians -/

/-- Potential instantaneous and terminal cost functions `{P_k, k ∈ {0, ..., K}}` for `OCP`
(eq. (5), lines 200–206). -/
structure PotentialCosts (K n : ℕ) {N : ℕ} (m s : Fin N → ℕ) where
  /-- Instantaneous potential cost `P_k : ℝ^n × ℝ^m × ℝ^s → ℝ` for `k < K`. -/
  P : Fin K → StateVec n → JointVec m → JointVec s → ℝ
  /-- Terminal potential cost `P_K : ℝ^n × ℝ^s → ℝ`. -/
  PK : StateVec n → JointVec s → ℝ
  /-- Twice continuous differentiability of `P_k`. -/
  contDiff_P : ∀ k : Fin K,
    ContDiff ℝ 2 (fun p : (StateVec n × JointVec m) × JointVec s ↦ P k p.1.1 p.1.2 p.2)
  /-- Twice continuous differentiability of `P_K`. -/
  contDiff_PK : ContDiff ℝ 2 (fun p : StateVec n × JointVec s ↦ PK p.1 p.2)

/-- Potential objective functional `J(x_0, u, v)` of `OCP` (eq. (5)). -/
def potentialObj (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (u : UProfile K m) (v : VProfile K s) : ℝ :=
  P.PK (G.stateTraj u (Fin.last K)) (v (Fin.last K)) +
    ∑ k : Fin K, P.P k (G.stateTraj u k.castSucc) (u k) (v k.castSucc)

/-- Definitional equality for `potentialObj`. -/
theorem potentialObj_def (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (u : UProfile K m) (v : VProfile K s) :
    G.potentialObj P u v =
      P.PK (G.stateTraj u (Fin.last K)) (v (Fin.last K)) +
        ∑ k : Fin K, P.P k (G.stateTraj u k.castSucc) (u k) (v k.castSucc) := by rfl

/-- Evaluation formula for `potentialObj`. -/
@[simp] theorem potentialObj_apply (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (u : UProfile K m) (v : VProfile K s) :
    G.potentialObj P u v =
      P.PK (G.stateTraj u (Fin.last K)) (v (Fin.last K)) +
        ∑ k : Fin K, P.P k (G.stateTraj u k.castSucc) (u k) (v k.castSucc) := by rfl

/-- Optimality of an admissible pair `(u*, v*)` for `OCP` (eq. (5)). -/
def IsOCPOptimal (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (uStar : UProfile K m) (vStar : VProfile K s) : Prop :=
  G.IsAdmissiblePair uStar vStar ∧
    ∀ u v, G.IsAdmissiblePair u v → G.potentialObj P uStar vStar ≤ G.potentialObj P u v

/-- Definitional equality for `IsOCPOptimal`. -/
theorem isOCPOptimal_def (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (uStar : UProfile K m) (vStar : VProfile K s) :
    G.IsOCPOptimal P uStar vStar =
      (G.IsAdmissiblePair uStar vStar ∧
        ∀ u v, G.IsAdmissiblePair u v → G.potentialObj P uStar vStar ≤ G.potentialObj P u v) := by
  rfl

/-- Characterization of `IsOCPOptimal`. -/
@[simp] theorem isOCPOptimal_iff (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    {uStar : UProfile K m} {vStar : VProfile K s} :
    G.IsOCPOptimal P uStar vStar ↔
      G.IsAdmissiblePair uStar vStar ∧
        ∀ u v, G.IsAdmissiblePair u v →
          G.potentialObj P uStar vStar ≤ G.potentialObj P u v := by rfl

/-- `G` is an open-loop potential difference game with potential cost functions `P`
(Definition 3.1, `def:olpdg`): every optimal solution of `OCP` is an open-loop Nash equilibrium
of `G`. -/
def IsOLPDGWith (G : NZDG N K n r m s) (P : PotentialCosts K n m s) : Prop :=
  ∀ uStar vStar, G.IsOCPOptimal P uStar vStar → G.IsOpenLoopNashEquilibrium uStar vStar

/-- Definitional equality for `IsOLPDGWith`. -/
theorem isOLPDGWith_def (G : NZDG N K n r m s) (P : PotentialCosts K n m s) :
    G.IsOLPDGWith P =
      ∀ uStar vStar, G.IsOCPOptimal P uStar vStar → G.IsOpenLoopNashEquilibrium uStar vStar := by
  rfl

/-- Characterization of `IsOLPDGWith`. -/
@[simp] theorem isOLPDGWith_iff (G : NZDG N K n r m s) (P : PotentialCosts K n m s) :
    G.IsOLPDGWith P ↔
      ∀ uStar vStar, G.IsOCPOptimal P uStar vStar → G.IsOpenLoopNashEquilibrium uStar vStar := by
  rfl

/-- `G` is an open-loop potential difference game (`OLPDG`, Definition 3.1, `def:olpdg`). -/
def IsOLPDG (G : NZDG N K n r m s) : Prop :=
  ∃ P : PotentialCosts K n m s, G.IsOLPDGWith P

/-- Definitional equality for `IsOLPDG`. -/
theorem isOLPDG_def (G : NZDG N K n r m s) :
    G.IsOLPDG = ∃ P : PotentialCosts K n m s, G.IsOLPDGWith P := by rfl

/-- Characterization of `IsOLPDG`. -/
@[simp] theorem isOLPDG_iff (G : NZDG N K n r m s) :
    G.IsOLPDG ↔ ∃ P : PotentialCosts K n m s, G.IsOLPDGWith P := by rfl

/-- Instantaneous Lagrangian `L_k(x_k, u_k, v_k, λ_{k+1}, μ_k)` (eq. (6a)). -/
noncomputable def instLagrangian (G : NZDG N K n r m s) (P : PotentialCosts K n m s) (k : Fin K)
    (x : StateVec n) (u : JointVec m) (v : JointVec s) (lamNext : StateVec n)
    (mu : ConCod r) : ℝ :=
  P.P k x u v + ⟪lamNext, G.f k x u⟫_ℝ - ⟪mu, G.h k.castSucc x v⟫_ℝ

/-- Definitional equality for `instLagrangian`. -/
theorem instLagrangian_def (G : NZDG N K n r m s) (P : PotentialCosts K n m s) (k : Fin K)
    (x : StateVec n) (u : JointVec m) (v : JointVec s) (lamNext : StateVec n) (mu : ConCod r) :
    G.instLagrangian P k x u v lamNext mu =
      P.P k x u v + ⟪lamNext, G.f k x u⟫_ℝ - ⟪mu, G.h k.castSucc x v⟫_ℝ := by rfl

/-- Evaluation formula for `instLagrangian`. -/
@[simp] theorem instLagrangian_apply (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (k : Fin K) (x : StateVec n) (u : JointVec m) (v : JointVec s) (lamNext : StateVec n)
    (mu : ConCod r) :
    G.instLagrangian P k x u v lamNext mu =
      P.P k x u v + ⟪lamNext, G.f k x u⟫_ℝ - ⟪mu, G.h k.castSucc x v⟫_ℝ := by rfl

/-- Terminal Lagrangian `L_K(x_K, v_K, μ_K)` (eq. (6b)). -/
noncomputable def termLagrangian (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (x : StateVec n) (v : JointVec s) (mu : ConCod r) : ℝ :=
  P.PK x v - ⟪mu, G.h (Fin.last K) x v⟫_ℝ

/-- Definitional equality for `termLagrangian`. -/
theorem termLagrangian_def (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (x : StateVec n) (v : JointVec s) (mu : ConCod r) :
    G.termLagrangian P x v mu = P.PK x v - ⟪mu, G.h (Fin.last K) x v⟫_ℝ := by rfl

/-- Evaluation formula for `termLagrangian`. -/
@[simp] theorem termLagrangian_apply (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (x : StateVec n) (v : JointVec s) (mu : ConCod r) :
    G.termLagrangian P x v mu = P.PK x v - ⟪mu, G.h (Fin.last K) x v⟫_ℝ := by rfl

/-- First-order KKT necessary conditions for `OCP` (eqs. (7b)–(7f) with first-order `u`-stationarity
`∇_{u_k} L_k = 0` as in eq. (16a) and eq. (35a)). -/
def SatisfiesOCPKKT (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (uStar : UProfile K m) (vStar : VProfile K s)
    (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r) : Prop :=
  (∀ k : Fin K,
    gradient (fun u ↦ G.instLagrangian P k (G.stateTraj uStar k.castSucc) u
      (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) (uStar k) = 0) ∧
  (∀ k : Fin K,
    lam k.castSucc = gradient (fun x ↦ G.instLagrangian P k x (uStar k)
      (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) (G.stateTraj uStar k.castSucc)) ∧
  (lam (Fin.last K) = gradient (fun x ↦ G.termLagrangian P x (vStar (Fin.last K))
      (mu (Fin.last K))) (G.stateTraj uStar (Fin.last K))) ∧
  (∀ k : Fin (K + 1), VecComp (G.h k (G.stateTraj uStar k) (vStar k)) (mu k)) ∧
  (∀ k : Fin K,
    VecComp (gradient (fun v ↦ G.instLagrangian P k (G.stateTraj uStar k.castSucc) (uStar k)
      v (lam k.succ) (mu k.castSucc)) (vStar k.castSucc)) (vStar k.castSucc)) ∧
  VecComp (gradient (fun v ↦ G.termLagrangian P (G.stateTraj uStar (Fin.last K)) v
    (mu (Fin.last K))) (vStar (Fin.last K))) (vStar (Fin.last K))

/-- Definitional equality for `SatisfiesOCPKKT`. -/
theorem satisfiesOCPKKT_def (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (uStar : UProfile K m) (vStar : VProfile K s)
    (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r) :
    G.SatisfiesOCPKKT P uStar vStar lam mu =
      ((∀ k : Fin K,
        gradient (fun u ↦ G.instLagrangian P k (G.stateTraj uStar k.castSucc) u
          (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) (uStar k) = 0) ∧
      (∀ k : Fin K,
        lam k.castSucc = gradient (fun x ↦ G.instLagrangian P k x (uStar k)
          (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) (G.stateTraj uStar k.castSucc)) ∧
      (lam (Fin.last K) = gradient (fun x ↦ G.termLagrangian P x (vStar (Fin.last K))
          (mu (Fin.last K))) (G.stateTraj uStar (Fin.last K))) ∧
      (∀ k : Fin (K + 1), VecComp (G.h k (G.stateTraj uStar k) (vStar k)) (mu k)) ∧
      (∀ k : Fin K,
        VecComp (gradient (fun v ↦ G.instLagrangian P k (G.stateTraj uStar k.castSucc) (uStar k)
          v (lam k.succ) (mu k.castSucc)) (vStar k.castSucc)) (vStar k.castSucc)) ∧
      VecComp (gradient (fun v ↦ G.termLagrangian P (G.stateTraj uStar (Fin.last K)) v
        (mu (Fin.last K))) (vStar (Fin.last K))) (vStar (Fin.last K))) := by rfl

/-- Literal eq. (7) conditions of Theorem 3.2 (`eq:nessopt`), with global `argmin` in `u_k`
(eq. (7a)), adjoint recursions (7c)–(7d), and complementarity (7e)–(7f). -/
def SatisfiesOCPMinCond (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (uStar : UProfile K m) (vStar : VProfile K s)
    (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r) : Prop :=
  (∀ k : Fin K, ∀ u ∈ G.jointU k,
    G.instLagrangian P k (G.stateTraj uStar k.castSucc) (uStar k) (vStar k.castSucc)
      (lam k.succ) (mu k.castSucc) ≤
    G.instLagrangian P k (G.stateTraj uStar k.castSucc) u (vStar k.castSucc)
      (lam k.succ) (mu k.castSucc)) ∧
  (∀ k : Fin K,
    lam k.castSucc = gradient (fun x ↦ G.instLagrangian P k x (uStar k)
      (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) (G.stateTraj uStar k.castSucc)) ∧
  (lam (Fin.last K) = gradient (fun x ↦ G.termLagrangian P x (vStar (Fin.last K))
      (mu (Fin.last K))) (G.stateTraj uStar (Fin.last K))) ∧
  (∀ k : Fin (K + 1), VecComp (G.h k (G.stateTraj uStar k) (vStar k)) (mu k)) ∧
  (∀ k : Fin K,
    VecComp (gradient (fun v ↦ G.instLagrangian P k (G.stateTraj uStar k.castSucc) (uStar k)
      v (lam k.succ) (mu k.castSucc)) (vStar k.castSucc)) (vStar k.castSucc)) ∧
  VecComp (gradient (fun v ↦ G.termLagrangian P (G.stateTraj uStar (Fin.last K)) v
    (mu (Fin.last K))) (vStar (Fin.last K))) (vStar (Fin.last K))

/-- Definitional equality for `SatisfiesOCPMinCond`. -/
theorem satisfiesOCPMinCond_def (G : NZDG N K n r m s) (P : PotentialCosts K n m s)
    (uStar : UProfile K m) (vStar : VProfile K s)
    (lam : Fin (K + 1) → StateVec n) (mu : Fin (K + 1) → ConCod r) :
    G.SatisfiesOCPMinCond P uStar vStar lam mu =
      ((∀ k : Fin K, ∀ u ∈ G.jointU k,
        G.instLagrangian P k (G.stateTraj uStar k.castSucc) (uStar k) (vStar k.castSucc)
          (lam k.succ) (mu k.castSucc) ≤
        G.instLagrangian P k (G.stateTraj uStar k.castSucc) u (vStar k.castSucc)
          (lam k.succ) (mu k.castSucc)) ∧
      (∀ k : Fin K,
        lam k.castSucc = gradient (fun x ↦ G.instLagrangian P k x (uStar k)
          (vStar k.castSucc) (lam k.succ) (mu k.castSucc)) (G.stateTraj uStar k.castSucc)) ∧
      (lam (Fin.last K) = gradient (fun x ↦ G.termLagrangian P x (vStar (Fin.last K))
          (mu (Fin.last K))) (G.stateTraj uStar (Fin.last K))) ∧
      (∀ k : Fin (K + 1), VecComp (G.h k (G.stateTraj uStar k) (vStar k)) (mu k)) ∧
      (∀ k : Fin K,
        VecComp (gradient (fun v ↦ G.instLagrangian P k (G.stateTraj uStar k.castSucc) (uStar k)
          v (lam k.succ) (mu k.castSucc)) (vStar k.castSucc)) (vStar k.castSucc)) ∧
      VecComp (gradient (fun v ↦ G.termLagrangian P (G.stateTraj uStar (Fin.last K)) v
        (mu (Fin.last K))) (vStar (Fin.last K))) (vStar (Fin.last K))) := by rfl

end NZDG

end Papers.arxiv_2011_01674
