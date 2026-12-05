module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Katewa, Rajasekhar Anguluri, Fabio
   Pasqualetti, "On a Security vs Privacy Trade-off in Interconnected Dynamical Systems",
   arXiv:2006.13416 (v1), https://arxiv.org/abs/2006.13416. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
import PaperLib.Analysis.Matrix.RayleighBound

/-!
# Interconnected Dynamical System and Measurement Models

This module formalizes the discrete-time linear time-invariant (LTI) interconnected subsystem
dynamics, attack injection model, known control-input reduction, time-aggregated local and
shared measurement equations, and Gaussian noise covariance structures from Katewa, Anguluri,
and Pasqualetti on the security–privacy trade-off in interconnected dynamical systems.

## Main Definitions and Results

- `impulseToeplitz`: block-Toeplitz lower-triangular impulse response matrix $F(Z)$, with
  Kronecker factorization `impulseToeplitz_eq_mul_kronecker` and full-row-rank preservation
  `impulseToeplitz_fullRowRank`.
- `obsStack`: stacked observability matrix $O = [(C_1 A_1)^T, \dots, (C_1 A_1^T)^T]^T$.
- `SubsystemDynamics`, `stateAt`, `outputAt`: discrete-time LTI subsystem dynamics under attack,
  closed-form expansion `stateAt_eq_sum`, and batch local output equation `batch_local_output_eq`.
- `stateAtControlled`, `outputAtControlled`: dynamics with known local control input and exact
  output reduction `outputAtControlled_sub_control_eq`.
- `PrivacyMechanism`, `sharedOutputAt`, `localNoiseCov`, `sharedNoiseCov`: positive definiteness
  of effective local and shared noise covariances (`localNoiseCov_posDef`,
  `sharedNoiseCov_posDef`) and multivariate Gaussian law preservation
  (`localNoise_gaussian_law`, `sharedNoise_gaussian_law`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2006_13416

open Matrix
open scoped Kronecker

/-! ### Block-Toeplitz Impulse Matrix and Observability Stack -/

/-- Block-Toeplitz lower-triangular impulse response matrix $F(Z)$ over horizon $T$:
its $(t, i), (s, j)$ entry is $(C A^{t - s} Z)_{i, j}$ for $s \le t$ and $0$ otherwise. -/
@[expose] def impulseToeplitz {n p q : Type*} [Fintype n] [DecidableEq n]
    (T : ℕ) (C : Matrix p n ℝ) (A : Matrix n n ℝ) (Z : Matrix n q ℝ) :
    Matrix (Fin T × p) (Fin T × q) ℝ :=
  Matrix.of fun ti sj ↦
    if sj.1 ≤ ti.1 then (C * A ^ ((ti.1 : ℕ) - (sj.1 : ℕ)) * Z) ti.2 sj.2 else 0

/-- Definitional equation for `impulseToeplitz`. -/
theorem impulseToeplitz_def {n p q : Type*} [Fintype n] [DecidableEq n]
    (T : ℕ) (C : Matrix p n ℝ) (A : Matrix n n ℝ) (Z : Matrix n q ℝ) :
    impulseToeplitz T C A Z = Matrix.of fun ti sj ↦
      if sj.1 ≤ ti.1 then (C * A ^ ((ti.1 : ℕ) - (sj.1 : ℕ)) * Z) ti.2 sj.2 else 0 :=
  rfl

/-- Entrywise evaluation of `impulseToeplitz`. -/
@[simp]
theorem impulseToeplitz_apply {n p q : Type*} [Fintype n] [DecidableEq n]
    (T : ℕ) (C : Matrix p n ℝ) (A : Matrix n n ℝ) (Z : Matrix n q ℝ)
    (t : Fin T) (i : p) (s : Fin T) (j : q) :
    impulseToeplitz T C A Z (t, i) (s, j) =
      if s ≤ t then (C * A ^ ((t : ℕ) - (s : ℕ)) * Z) i j else 0 :=
  rfl

/-- Kronecker factorization $F(Z) = F(I)(I_T \otimes Z)$ of the block-Toeplitz impulse matrix. -/
theorem impulseToeplitz_eq_mul_kronecker {n p q : Type*} [Fintype n] [DecidableEq n]
    (T : ℕ) (C : Matrix p n ℝ) (A : Matrix n n ℝ) (Z : Matrix n q ℝ) :
    impulseToeplitz T C A Z =
      impulseToeplitz T C A (1 : Matrix n n ℝ) * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Z) := by
  ext ⟨t, i⟩ ⟨s, j⟩
  rw [impulseToeplitz_apply,
    Matrix.mul_apply (M := impulseToeplitz T C A (1 : Matrix n n ℝ)), Fintype.sum_prod_type]
  simp only [impulseToeplitz_apply, kroneckerMap_apply]
  rw [Finset.sum_eq_single s]
  · simp only [one_apply_eq, one_mul, Matrix.mul_one]
    split_ifs with hst
    · simp [Matrix.mul_apply]
    · simp
  · intro r _ hrs
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [one_apply_ne hrs]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- If $C$ has full row rank (injective left vector multiplication `C.vecMul`), then $F(I)$ also
has full row rank by block-triangular back-substitution. -/
theorem impulseToeplitz_fullRowRank {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n]
    (T : ℕ) {C : Matrix p n ℝ} (A : Matrix n n ℝ) (hC : Function.Injective C.vecMul) :
    Function.Injective (impulseToeplitz T C A (1 : Matrix n n ℝ)).vecMul := by
  have hker :
      ∀ v : Fin T × p → ℝ, v ᵥ* impulseToeplitz T C A (1 : Matrix n n ℝ) = 0 → v = 0 := by
    intro v hv
    have hback :
        ∀ d : ℕ, ∀ (k : ℕ) (hk : k < T), T - 1 - k = d → ∀ i : p, v (⟨k, hk⟩, i) = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro k hk hd i
        have hrow : ((fun r : p ↦ v (⟨k, hk⟩, r)) ᵥ* C) = (0 ᵥ* C) := by
          ext j
          have hvj := congr_fun hv (⟨k, hk⟩, j)
          simp only [Pi.zero_apply, vecMul, dotProduct, Fintype.sum_prod_type,
            impulseToeplitz_apply] at hvj ⊢
          rw [Finset.sum_eq_single ⟨k, hk⟩] at hvj
          · simpa [le_refl] using hvj
          · intro t _ htk
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            have hne : (t : ℕ) ≠ k := fun h ↦ htk (Fin.ext h)
            by_cases hle : (⟨k, hk⟩ : Fin T) ≤ t
            · have hgt : k < (t : ℕ) := Nat.lt_of_le_of_ne hle (Ne.symm hne)
              have hlt : T - 1 - (t : ℕ) < d := by omega
              rw [ih (T - 1 - (t : ℕ)) hlt (t : ℕ) t.isLt rfl r, zero_mul]
            · simp [hle]
          · intro hk_mem
            exact absurd (Finset.mem_univ _) hk_mem
        exact congr_fun (hC hrow) i
    ext ⟨t, i⟩
    exact hback (T - 1 - (t : ℕ)) (t : ℕ) t.isLt rfl i
  intro v₁ v₂ h12
  dsimp only at h12
  have hsub : (v₁ - v₂) ᵥ* impulseToeplitz T C A (1 : Matrix n n ℝ) = 0 := by
    rw [sub_vecMul, h12, sub_self]
  exact sub_eq_zero.mp (hker (v₁ - v₂) hsub)

/-- Stacked observability matrix $O = [(C A)^T, (C A^2)^T, \dots, (C A^T)^T]^T$. -/
@[expose] def obsStack {n p : Type*} [Fintype n] [DecidableEq n]
    (T : ℕ) (C : Matrix p n ℝ) (A : Matrix n n ℝ) :
    Matrix (Fin T × p) n ℝ :=
  Matrix.of fun ti j ↦ (C * A ^ ((ti.1 : ℕ) + 1)) ti.2 j

/-- Definitional equation for `obsStack`. -/
theorem obsStack_def {n p : Type*} [Fintype n] [DecidableEq n]
    (T : ℕ) (C : Matrix p n ℝ) (A : Matrix n n ℝ) :
    obsStack T C A = Matrix.of fun ti j ↦ (C * A ^ ((ti.1 : ℕ) + 1)) ti.2 j :=
  rfl

/-- Entrywise evaluation of `obsStack`. -/
@[simp]
theorem obsStack_apply {n p : Type*} [Fintype n] [DecidableEq n]
    (T : ℕ) (C : Matrix p n ℝ) (A : Matrix n n ℝ) (t : Fin T) (i : p) (j : n) :
    obsStack T C A (t, i) j = (C * A ^ ((t : ℕ) + 1)) i j :=
  rfl

/-! ### Subsystem Dynamics and Batch Measurement Model -/

/-- Discrete-time LTI subsystem model under additive state attack, holding the system matrices
$(A_1, B_1, C_1, B_1^a)$ and covariance matrices $(\Sigma_{w_1}, \Sigma_{v_1}, \Sigma_{x_1(0)})$
with $\Sigma_{w_1} > 0$, $\Sigma_{v_1} > 0$, and $\Sigma_{x_1(0)} \ge 0$. -/
structure SubsystemDynamics (n₁ nRest p₁ r₁ : Type*)
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] where
  /-- Local state transition matrix $A_1$. -/
  A₁ : Matrix n₁ n₁ ℝ
  /-- Interconnection coupling matrix $B_1$. -/
  B₁ : Matrix n₁ nRest ℝ
  /-- Local measurement matrix $C_1$. -/
  C₁ : Matrix p₁ n₁ ℝ
  /-- Attack input matrix $B_1^a$. -/
  Ba₁ : Matrix n₁ r₁ ℝ
  /-- Process noise covariance matrix $\Sigma_{w_1}$. -/
  covW₁ : Matrix n₁ n₁ ℝ
  /-- Measurement noise covariance matrix $\Sigma_{v_1}$. -/
  covV₁ : Matrix p₁ p₁ ℝ
  /-- Initial state covariance matrix $\Sigma_{x_1(0)}$. -/
  covX0 : Matrix n₁ n₁ ℝ
  hCovW₁ : covW₁.PosDef
  hCovV₁ : covV₁.PosDef
  hCovX0 : covX0.PosSemidef

/-- Recursive state trajectory $x_1(k)$ driven by initial state $x_0$, interconnection signal
$x_{-1}$, attack signal $\tilde{a}_1$, and process noise $w_1$. -/
@[expose] def stateAt {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) : ℕ → n₁ → ℝ
  | 0 => x0
  | k + 1 =>
      sys.A₁ *ᵥ stateAt sys x0 xRest aTil w k + sys.B₁ *ᵥ xRest k +
        sys.Ba₁ *ᵥ aTil k + w k

/-- Base case $x_1(0) = x_0$ of `stateAt`. -/
@[simp]
theorem stateAt_zero {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) :
    stateAt sys x0 xRest aTil w 0 = x0 :=
  rfl

/-- Recursive step of `stateAt`. -/
@[simp]
theorem stateAt_succ {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (k : ℕ) :
    stateAt sys x0 xRest aTil w (k + 1) =
      sys.A₁ *ᵥ stateAt sys x0 xRest aTil w k + sys.B₁ *ᵥ xRest k +
        sys.Ba₁ *ᵥ aTil k + w k :=
  rfl

/-- Local measurement trajectory $y_1(k) = C_1 x_1(k) + v_1(k)$. -/
@[expose] def outputAt {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (v : ℕ → p₁ → ℝ) (k : ℕ) : p₁ → ℝ :=
  sys.C₁ *ᵥ stateAt sys x0 xRest aTil w k + v k

/-- Definitional equation for `outputAt`. -/
theorem outputAt_def {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (v : ℕ → p₁ → ℝ) (k : ℕ) :
    outputAt sys x0 xRest aTil w v k = sys.C₁ *ᵥ stateAt sys x0 xRest aTil w k + v k :=
  rfl

/-- Entrywise evaluation of `outputAt`. -/
@[simp]
theorem outputAt_apply {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (v : ℕ → p₁ → ℝ) (k : ℕ) (i : p₁) :
    outputAt sys x0 xRest aTil w v k i = (sys.C₁ *ᵥ stateAt sys x0 xRest aTil w k) i + v k i :=
  rfl

/-- Closed-form unrolling of `stateAt` at time $k$:
$x_1(k) = A_1^k x_1(0) + \sum_{s=0}^{k-1} A_1^{k-1-s}
(B_1 x_{-1}(s) + B_1^a \tilde{a}_1(s) + w_1(s))$. -/
theorem stateAt_eq_sum {n₁ nRest p₁ r₁ : Type*} [Fintype n₁] [Fintype nRest] [Fintype p₁]
    [Fintype r₁] [DecidableEq n₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (k : ℕ) :
    stateAt sys x0 xRest aTil w k =
      sys.A₁ ^ k *ᵥ x0 +
        ∑ s ∈ Finset.range k,
          sys.A₁ ^ (k - 1 - s) *ᵥ (sys.B₁ *ᵥ xRest s + sys.Ba₁ *ᵥ aTil s + w s) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [stateAt_succ, ih, mulVec_add, mulVec_mulVec, ← pow_succ', mulVec_sum,
      Finset.sum_range_succ]
    have hsum :
        (∑ s ∈ Finset.range k,
          sys.A₁ *ᵥ (sys.A₁ ^ (k - 1 - s) *ᵥ (sys.B₁ *ᵥ xRest s + sys.Ba₁ *ᵥ aTil s + w s))) =
        ∑ s ∈ Finset.range k,
          sys.A₁ ^ (k + 1 - 1 - s) *ᵥ (sys.B₁ *ᵥ xRest s + sys.Ba₁ *ᵥ aTil s + w s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s < k := Finset.mem_range.mp hs
      have hexp : k - 1 - s + 1 = k + 1 - 1 - s := by omega
      rw [mulVec_mulVec, ← pow_succ', hexp]
    rw [hsum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mulVec]
    abel

/-- Stacks a finite sequence of vectors over horizon $T$ into a single vector indexed by
`Fin T × α`. -/
@[expose] def stackVec {T : ℕ} {α : Type*} (f : Fin T → α → ℝ) : Fin T × α → ℝ :=
  fun p ↦ f p.1 p.2

/-- Definitional equation for `stackVec`. -/
theorem stackVec_def {T : ℕ} {α : Type*} (f : Fin T → α → ℝ) :
    stackVec f = fun p ↦ f p.1 p.2 :=
  rfl

/-- Entrywise evaluation of `stackVec`. -/
@[simp]
theorem stackVec_apply {T : ℕ} {α : Type*} (f : Fin T → α → ℝ) (t : Fin T) (i : α) :
    stackVec f (t, i) = f t i :=
  rfl

private theorem impulseToeplitz_mulVec_stackVec {n p q : Type*}
    [Fintype n] [Fintype q] [DecidableEq n]
    (T : ℕ) (C : Matrix p n ℝ) (A : Matrix n n ℝ) (Z : Matrix n q ℝ)
    (u : ℕ → q → ℝ) (t : Fin T) (i : p) :
    (impulseToeplitz T C A Z *ᵥ stackVec fun s : Fin T ↦ u (s : ℕ)) (t, i) =
      ∑ s ∈ Finset.range ((t : ℕ) + 1), ((C * A ^ ((t : ℕ) - s) * Z) *ᵥ u s) i := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, impulseToeplitz_apply, stackVec_apply]
  have hinner : ∀ s : Fin T,
      (∑ j : q, (if s ≤ t then (C * A ^ ((t : ℕ) - (s : ℕ)) * Z) i j else 0) * u (s : ℕ) j) =
      if (s : ℕ) ≤ (t : ℕ) then ((C * A ^ ((t : ℕ) - (s : ℕ)) * Z) *ᵥ u (s : ℕ)) i else 0 := by
    intro s
    by_cases hst : (s : ℕ) ≤ (t : ℕ)
    · have hst' : s ≤ t := hst
      simp [hst', hst, mulVec, dotProduct]
    · have hst' : ¬ s ≤ t := hst
      simp [hst', hst]
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun s ↦ if s ≤ (t : ℕ) then
    ((C * A ^ ((t : ℕ) - s) * Z) *ᵥ u s) i else 0), ← Finset.sum_filter]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Time-aggregated local measurement equation over horizon $T$:
$y_L = O x_1(0) + F_x x + F_{\tilde{a}} \tilde{a} + F_w w + v$. -/
theorem batch_local_output_eq {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [DecidableEq n₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ) (x0 : n₁ → ℝ)
    (xRest : ℕ → nRest → ℝ) (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (v : ℕ → p₁ → ℝ) :
    stackVec (fun t : Fin T ↦ outputAt sys x0 xRest aTil w v ((t : ℕ) + 1)) =
      obsStack T sys.C₁ sys.A₁ *ᵥ x0 +
        impulseToeplitz T sys.C₁ sys.A₁ sys.B₁ *ᵥ stackVec (fun t : Fin T ↦ xRest t) +
        impulseToeplitz T sys.C₁ sys.A₁ sys.Ba₁ *ᵥ stackVec (fun t : Fin T ↦ aTil t) +
        impulseToeplitz T sys.C₁ sys.A₁ 1 *ᵥ stackVec (fun t : Fin T ↦ w t) +
        stackVec (fun t : Fin T ↦ v ((t : ℕ) + 1)) := by
  ext ⟨t, i⟩
  simp only [Pi.add_apply, stackVec_apply, outputAt_apply,
    impulseToeplitz_mulVec_stackVec]
  rw [stateAt_eq_sum, mulVec_add, mulVec_mulVec, mulVec_sum]
  have hobs : (obsStack T sys.C₁ sys.A₁ *ᵥ x0) (t, i) =
      ((sys.C₁ * sys.A₁ ^ ((t : ℕ) + 1)) *ᵥ x0) i := by
    simp [mulVec, dotProduct]
  rw [hobs, Pi.add_apply, Finset.sum_apply]
  congr 1
  simp only [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hst : s ≤ (t : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hexp : (t : ℕ) + 1 - 1 - s = (t : ℕ) - s := by omega
  rw [hexp]
  simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_one, Pi.add_apply]

/-- Equivalence between attack-input response $F_{\tilde{a}} \tilde{a}$ and state-attack response
$F_a a$ with $a_1(k) = B_1^a \tilde{a}_1(k)$. -/
theorem impulseToeplitz_Ba_mul_eq {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [DecidableEq n₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ) (aTil : Fin T → r₁ → ℝ) :
    impulseToeplitz T sys.C₁ sys.A₁ sys.Ba₁ *ᵥ stackVec aTil =
      impulseToeplitz T sys.C₁ sys.A₁ 1 *ᵥ stackVec (fun t : Fin T ↦ sys.Ba₁ *ᵥ aTil t) := by
  rw [impulseToeplitz_eq_mul_kronecker, ← Matrix.mulVec_mulVec]
  congr 1
  ext ⟨t, i⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, stackVec_apply]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hst
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [one_apply_ne hst.symm]
  · intro ht
    exact absurd (Finset.mem_univ t) ht

/-! ### Known Control Input Reduction -/

/-- Controlled state trajectory $x_1^{\mathrm{ctrl}}(k)$ incorporating a known local control
input $B_u u(k)$ alongside interconnection, attack, and process noise. -/
@[expose] def stateAtControlled {n₁ nRest p₁ r₁ m₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [Fintype m₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (Bu : Matrix n₁ m₁ ℝ)
    (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ) (u : ℕ → m₁ → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) : ℕ → n₁ → ℝ
  | 0 => x0
  | k + 1 =>
      sys.A₁ *ᵥ stateAtControlled sys Bu x0 xRest u aTil w k +
        sys.B₁ *ᵥ xRest k + Bu *ᵥ u k + sys.Ba₁ *ᵥ aTil k + w k

/-- Base case of `stateAtControlled`. -/
@[simp]
theorem stateAtControlled_zero {n₁ nRest p₁ r₁ m₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [Fintype m₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (Bu : Matrix n₁ m₁ ℝ)
    (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ) (u : ℕ → m₁ → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) :
    stateAtControlled sys Bu x0 xRest u aTil w 0 = x0 :=
  rfl

/-- Recursive step of `stateAtControlled`. -/
@[simp]
theorem stateAtControlled_succ {n₁ nRest p₁ r₁ m₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [Fintype m₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (Bu : Matrix n₁ m₁ ℝ)
    (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ) (u : ℕ → m₁ → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (k : ℕ) :
    stateAtControlled sys Bu x0 xRest u aTil w (k + 1) =
      sys.A₁ *ᵥ stateAtControlled sys Bu x0 xRest u aTil w k +
        sys.B₁ *ᵥ xRest k + Bu *ᵥ u k + sys.Ba₁ *ᵥ aTil k + w k :=
  rfl

/-- Controlled output trajectory $y_1^{\mathrm{ctrl}}(k) = C_1 x_1^{\mathrm{ctrl}}(k) + v_1(k)$.
-/
@[expose] def outputAtControlled {n₁ nRest p₁ r₁ m₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [Fintype m₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (Bu : Matrix n₁ m₁ ℝ)
    (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ) (u : ℕ → m₁ → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (v : ℕ → p₁ → ℝ) (k : ℕ) : p₁ → ℝ :=
  sys.C₁ *ᵥ stateAtControlled sys Bu x0 xRest u aTil w k + v k

/-- Definitional equation for `outputAtControlled`. -/
theorem outputAtControlled_def {n₁ nRest p₁ r₁ m₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [Fintype m₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (Bu : Matrix n₁ m₁ ℝ)
    (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ) (u : ℕ → m₁ → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (v : ℕ → p₁ → ℝ) (k : ℕ) :
    outputAtControlled sys Bu x0 xRest u aTil w v k =
      sys.C₁ *ᵥ stateAtControlled sys Bu x0 xRest u aTil w k + v k :=
  rfl

/-- Entrywise evaluation of `outputAtControlled`. -/
@[simp]
theorem outputAtControlled_apply {n₁ nRest p₁ r₁ m₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [Fintype m₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (Bu : Matrix n₁ m₁ ℝ)
    (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ) (u : ℕ → m₁ → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (v : ℕ → p₁ → ℝ) (k : ℕ) (i : p₁) :
    outputAtControlled sys Bu x0 xRest u aTil w v k i =
      (sys.C₁ *ᵥ stateAtControlled sys Bu x0 xRest u aTil w k) i + v k i :=
  rfl

private theorem stateAtControlled_eq_stateAt {n₁ nRest p₁ r₁ m₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [Fintype m₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (Bu : Matrix n₁ m₁ ℝ)
    (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ) (u : ℕ → m₁ → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (k : ℕ) :
    stateAtControlled sys Bu x0 xRest u aTil w k =
      stateAt sys x0 xRest aTil (fun s ↦ Bu *ᵥ u s + w s) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stateAtControlled_succ, stateAt_succ, ih]
    abel

/-- Subtracting the known control response $F(B_u) u$ reduces the batch controlled output
identically to the control-free batch measurement model `outputAt`. -/
theorem outputAtControlled_sub_control_eq {n₁ nRest p₁ r₁ m₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [Fintype m₁] [DecidableEq n₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (Bu : Matrix n₁ m₁ ℝ) (T : ℕ)
    (x0 : n₁ → ℝ) (xRest : ℕ → nRest → ℝ) (u : ℕ → m₁ → ℝ)
    (aTil : ℕ → r₁ → ℝ) (w : ℕ → n₁ → ℝ) (v : ℕ → p₁ → ℝ) :
    stackVec (fun t : Fin T ↦ outputAtControlled sys Bu x0 xRest u aTil w v ((t : ℕ) + 1)) -
        impulseToeplitz T sys.C₁ sys.A₁ Bu *ᵥ stackVec (fun t : Fin T ↦ u t) =
      stackVec (fun t : Fin T ↦ outputAt sys x0 xRest aTil w v ((t : ℕ) + 1)) := by
  have hout :
      stackVec (fun t : Fin T ↦ outputAtControlled sys Bu x0 xRest u aTil w v ((t : ℕ) + 1)) =
        stackVec (fun t : Fin T ↦
          outputAt sys x0 xRest aTil (fun s ↦ Bu *ᵥ u s + w s) v ((t : ℕ) + 1)) := by
    ext ⟨t, i⟩
    simp only [stackVec_apply, outputAtControlled_apply, outputAt_apply,
      stateAtControlled_eq_stateAt]
  rw [hout, batch_local_output_eq, batch_local_output_eq]
  have hctrl :
      impulseToeplitz T sys.C₁ sys.A₁ 1 *ᵥ
          stackVec (fun t : Fin T ↦ Bu *ᵥ u t + w t) =
        impulseToeplitz T sys.C₁ sys.A₁ Bu *ᵥ stackVec (fun t : Fin T ↦ u t) +
          impulseToeplitz T sys.C₁ sys.A₁ 1 *ᵥ stackVec (fun t : Fin T ↦ w t) := by
    have hsplit : stackVec (fun t : Fin T ↦ Bu *ᵥ u t + w t) =
        stackVec (fun t : Fin T ↦ Bu *ᵥ u t) + stackVec (fun t : Fin T ↦ w t) := by
      ext ⟨t, i⟩
      simp
    have hkron :
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Bu) *ᵥ stackVec (fun t : Fin T ↦ u t) =
          stackVec (fun t : Fin T ↦ Bu *ᵥ u t) := by
      ext ⟨t, i⟩
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, stackVec_apply]
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [one_apply_ne hst.symm]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    have hBu : impulseToeplitz T sys.C₁ sys.A₁ Bu *ᵥ stackVec (fun t : Fin T ↦ u t) =
        impulseToeplitz T sys.C₁ sys.A₁ 1 *ᵥ stackVec (fun t : Fin T ↦ Bu *ᵥ u t) := by
      rw [impulseToeplitz_eq_mul_kronecker, ← Matrix.mulVec_mulVec, hkron]
    rw [hsplit, mulVec_add, hBu]
  rw [hctrl]
  abel

/-! ### Privacy Mechanism and Effective Noise Covariances -/

/-- Privacy mechanism $\mathcal{M}_i$ limiting shared measurements via a full-row-rank selection
matrix $S_i$ and additive artificial noise covariance $\Sigma_{\tilde{r}_i} \ge 0$. -/
structure PrivacyMechanism (p m : Type*) [Fintype p] [Fintype m] where
  /-- Full-row-rank output selection matrix $S_i$. -/
  S : Matrix m p ℝ
  /-- Artificial privacy noise covariance matrix $\Sigma_{\tilde{r}_i}$. -/
  covRTil : Matrix m m ℝ
  hS : Function.Injective S.vecMul
  hCovRTil : covRTil.PosSemidef

/-- Limited shared measurement $\tilde{y}_i(k) = S_i y_i(k) + \tilde{r}_i(k)$. -/
@[expose] def sharedOutputAt {p m : Type*} [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (y : p → ℝ) (rTil : m → ℝ) : m → ℝ :=
  mech.S *ᵥ y + rTil

/-- Definitional equation for `sharedOutputAt`. -/
theorem sharedOutputAt_def {p m : Type*} [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (y : p → ℝ) (rTil : m → ℝ) :
    sharedOutputAt mech y rTil = mech.S *ᵥ y + rTil :=
  rfl

/-- Entrywise evaluation of `sharedOutputAt`. -/
@[simp]
theorem sharedOutputAt_apply {p m : Type*} [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (y : p → ℝ) (rTil : m → ℝ) (i : m) :
    sharedOutputAt mech y rTil i = (mech.S *ᵥ y) i + rTil i :=
  rfl

/-- State-space form $\tilde{y}_i(k) = S_i C_i x_i(k) + S_i v_i(k) + \tilde{r}_i(k)$ of a
limited shared measurement. -/
theorem sharedOutputAt_eq_state {n p m : Type*} [Fintype n] [Fintype p] [Fintype m]
    (mech : PrivacyMechanism p m) (C : Matrix p n ℝ) (x : n → ℝ) (v : p → ℝ) (rTil : m → ℝ) :
    sharedOutputAt mech (C *ᵥ x + v) rTil =
      (mech.S * C) *ᵥ x + (mech.S *ᵥ v + rTil) := by
  simp only [sharedOutputAt_def, mulVec_add, mulVec_mulVec]
  abel

private theorem posSemidef_one_kronecker {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    {M : Matrix κ κ ℝ} (hM : M.PosSemidef) :
    ((1 : Matrix ι ι ℝ) ⊗ₖ M).PosSemidef := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · change ((1 : Matrix ι ι ℝ) ⊗ₖ M)ᴴ = (1 : Matrix ι ι ℝ) ⊗ₖ M
    rw [conjTranspose_kronecker, conjTranspose_one, hM.isHermitian]
  · intro x
    have hquad :
        star x ⬝ᵥ (((1 : Matrix ι ι ℝ) ⊗ₖ M) *ᵥ x) =
          ∑ t : ι, star (fun i ↦ x (t, i)) ⬝ᵥ (M *ᵥ fun j ↦ x (t, j)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, star_trivial]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [one_apply_ne hst.symm]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    rw [hquad]
    exact Finset.sum_nonneg fun t _ ↦ hM.dotProduct_mulVec_nonneg (fun i ↦ x (t, i))

private theorem posDef_one_kronecker {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    {M : Matrix κ κ ℝ} (hM : M.PosDef) :
    ((1 : Matrix ι ι ℝ) ⊗ₖ M).PosDef := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · change ((1 : Matrix ι ι ℝ) ⊗ₖ M)ᴴ = (1 : Matrix ι ι ℝ) ⊗ₖ M
    rw [conjTranspose_kronecker, conjTranspose_one, hM.isHermitian]
  · intro x hx
    have hquad :
        star x ⬝ᵥ (((1 : Matrix ι ι ℝ) ⊗ₖ M) *ᵥ x) =
          ∑ t : ι, star (fun i ↦ x (t, i)) ⬝ᵥ (M *ᵥ fun j ↦ x (t, j)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, star_trivial]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [one_apply_ne hst.symm]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    rw [hquad]
    obtain ⟨⟨t₀, i₀⟩, hti₀⟩ := Function.ne_iff.mp hx
    have ht₀ : (fun i ↦ x (t₀, i)) ≠ 0 := fun h ↦ hti₀ (congr_fun h i₀)
    exact Finset.sum_pos'
      (fun t _ ↦ hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x (t, i)))
      ⟨t₀, Finset.mem_univ t₀, hM.dotProduct_mulVec_pos ht₀⟩

/-- Effective time-aggregated local noise covariance
$\Sigma_{v_L} = O \Sigma_{x_1(0)} O^T + F_w (I_T \otimes \Sigma_{w_1}) F_w^T +
(I_T \otimes \Sigma_{v_1})$. -/
@[expose] def localNoiseCov {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁]
    [DecidableEq n₁] (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ) :
    Matrix (Fin T × p₁) (Fin T × p₁) ℝ :=
  let O := obsStack T sys.C₁ sys.A₁
  let Fw := impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ)
  O * sys.covX0 * Oᵀ +
    Fw * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.covW₁) * Fwᵀ +
    ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.covV₁)

/-- Definitional equation for `localNoiseCov`. -/
theorem localNoiseCov_def {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [DecidableEq n₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ) :
    localNoiseCov sys T =
      obsStack T sys.C₁ sys.A₁ * sys.covX0 * (obsStack T sys.C₁ sys.A₁)ᵀ +
        impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ) *
            ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.covW₁) *
          (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))ᵀ +
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.covV₁) :=
  rfl

/-- Positive definiteness of the effective local noise covariance $\Sigma_{v_L} > 0$. -/
theorem localNoiseCov_posDef {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [DecidableEq n₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ) :
    (localNoiseCov sys T).PosDef := by
  rw [localNoiseCov_def]
  have h1 : (obsStack T sys.C₁ sys.A₁ * sys.covX0 * (obsStack T sys.C₁ sys.A₁)ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      sys.hCovX0.mul_mul_conjTranspose_same (obsStack T sys.C₁ sys.A₁)
  have h2 :
      (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ) *
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.covW₁) *
        (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))ᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_one_kronecker sys.hCovW₁.posSemidef).mul_mul_conjTranspose_same
        (impulseToeplitz T sys.C₁ sys.A₁ (1 : Matrix n₁ n₁ ℝ))
  have h3 : ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.covV₁).PosDef :=
    posDef_one_kronecker sys.hCovV₁
  exact PosDef.posSemidef_add (h1.add h2) h3

/-! ### Multi-Subsystem Aggregation and Shared Noise Covariance -/

/-- Aggregates a family of vectors across neighboring subsystems $j \in \mathcal{S}_{-1}$ into a
single dependent-pair vector. -/
@[expose] def aggVec {I : Type*} {α : I → Type*} (x : ∀ j : I, α j → ℝ) :
    ((j : I) × α j) → ℝ :=
  fun ji ↦ x ji.1 ji.2

/-- Definitional equation for `aggVec`. -/
theorem aggVec_def {I : Type*} {α : I → Type*} (x : ∀ j : I, α j → ℝ) :
    aggVec x = fun ji ↦ x ji.1 ji.2 :=
  rfl

/-- Entrywise evaluation of `aggVec`. -/
@[simp]
theorem aggVec_apply {I : Type*} {α : I → Type*} (x : ∀ j : I, α j → ℝ) (j : I) (i : α j) :
    aggVec x ⟨j, i⟩ = x j i :=
  rfl

/-- Block-diagonal aggregated selection matrix
$S_{-1} = \mathrm{diag}(S_j)_{j \in \mathcal{S}_{-1}}$. -/
@[expose] def aggSelectionMatrix {I : Type*} [DecidableEq I] {p m : I → Type*}
    [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j)) :
    Matrix ((j : I) × m j) ((j : I) × p j) ℝ :=
  Matrix.blockDiagonal' fun j ↦ (mech j).S

/-- Definitional equation for `aggSelectionMatrix`. -/
theorem aggSelectionMatrix_def {I : Type*} [DecidableEq I] {p m : I → Type*}
    [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j)) :
    aggSelectionMatrix mech = Matrix.blockDiagonal' fun j ↦ (mech j).S :=
  rfl

/-- Block-diagonal aggregated output matrix
$C_{-1} = \mathrm{diag}(C_j)_{j \in \mathcal{S}_{-1}}$. -/
@[expose] def aggOutputMatrix {I : Type*} [DecidableEq I] {n p : I → Type*}
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) :
    Matrix ((j : I) × p j) ((j : I) × n j) ℝ :=
  Matrix.blockDiagonal' C

/-- Definitional equation for `aggOutputMatrix`. -/
theorem aggOutputMatrix_def {I : Type*} [DecidableEq I] {n p : I → Type*}
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) :
    aggOutputMatrix C = Matrix.blockDiagonal' C :=
  rfl

/-- Block-diagonal aggregated measurement noise covariance
$\Sigma_{v_{-1}} = \mathrm{diag}(\Sigma_{v_j})_{j \in \mathcal{S}_{-1}}$. -/
@[expose] def aggMeasNoiseCov {I : Type*} [DecidableEq I] {p : I → Type*}
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) :
    Matrix ((j : I) × p j) ((j : I) × p j) ℝ :=
  Matrix.blockDiagonal' covV

/-- Definitional equation for `aggMeasNoiseCov`. -/
theorem aggMeasNoiseCov_def {I : Type*} [DecidableEq I] {p : I → Type*}
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) :
    aggMeasNoiseCov covV = Matrix.blockDiagonal' covV :=
  rfl

/-- Block-diagonal aggregated privacy noise covariance
$\Sigma_{\tilde{r}_{-1}} = \mathrm{diag}(\Sigma_{\tilde{r}_j})_{j \in \mathcal{S}_{-1}}$. -/
@[expose] def aggPrivNoiseCov {I : Type*} [DecidableEq I] {p m : I → Type*}
    [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j)) :
    Matrix ((j : I) × m j) ((j : I) × m j) ℝ :=
  Matrix.blockDiagonal' fun j ↦ (mech j).covRTil

/-- Definitional equation for `aggPrivNoiseCov`. -/
theorem aggPrivNoiseCov_def {I : Type*} [DecidableEq I] {p m : I → Type*}
    [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j)) :
    aggPrivNoiseCov mech = Matrix.blockDiagonal' fun j ↦ (mech j).covRTil :=
  rfl

private theorem blockDiagonal'_mulVec {I : Type*} [Fintype I] [DecidableEq I] {α β : I → Type*}
    [∀ j, Fintype (β j)] (M : ∀ j : I, Matrix (α j) (β j) ℝ) (x : ∀ j : I, β j → ℝ) :
    Matrix.blockDiagonal' M *ᵥ aggVec x = aggVec fun j ↦ M j *ᵥ x j := by
  ext ⟨j, i⟩
  simp only [mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    blockDiagonal'_apply, aggVec_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    exact Finset.sum_eq_zero fun r _ ↦ by rw [dite_eq_right hkj.symm, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Instantaneous aggregated shared measurement equation
$\tilde{y}_{-1}(k) = S_{-1} C_{-1} x_{-1}(k) + S_{-1} v_{-1}(k) + \tilde{r}_{-1}(k)$. -/
theorem agg_shared_output_eq {I : Type*} [Fintype I] [DecidableEq I] {n p m : I → Type*}
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) (x : ∀ j : I, n j → ℝ)
    (v : ∀ j : I, p j → ℝ) (rTil : ∀ j : I, m j → ℝ) :
    aggVec (fun j ↦ sharedOutputAt (mech j) (C j *ᵥ x j + v j) (rTil j)) =
      (aggSelectionMatrix mech * aggOutputMatrix C) *ᵥ aggVec x +
        (aggSelectionMatrix mech *ᵥ aggVec v + aggVec rTil) := by
  ext ⟨j, i⟩
  rw [aggSelectionMatrix_def, aggOutputMatrix_def, ← blockDiagonal'_mul, blockDiagonal'_mulVec,
    blockDiagonal'_mulVec]
  simp [sharedOutputAt_eq_state]

/-- Time-aggregated shared measurement equation $y_R = H x + v_R$ over horizon $T$, where
$H = I_T \otimes S_{-1} C_{-1}$ and $v_R = (I_T \otimes S_{-1}) v_{-1} + \tilde{r}_{-1}$. -/
theorem batch_shared_output_eq {I : Type*} [Fintype I] [DecidableEq I] {n p m : I → Type*}
    [∀ j, Fintype (n j)] [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (C : ∀ j : I, Matrix (p j) (n j) ℝ) (T : ℕ)
    (x : Fin T → ∀ j : I, n j → ℝ) (v : Fin T → ∀ j : I, p j → ℝ)
    (rTil : Fin T → ∀ j : I, m j → ℝ) :
    stackVec (fun t : Fin T ↦
        aggVec (fun j ↦ sharedOutputAt (mech j) (C j *ᵥ x t j + v t j) (rTil t j))) =
      ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (aggSelectionMatrix mech * aggOutputMatrix C)) *ᵥ
          stackVec (fun t : Fin T ↦ aggVec (x t)) +
        (((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ aggSelectionMatrix mech) *ᵥ
            stackVec (fun t : Fin T ↦ aggVec (v t)) +
          stackVec (fun t : Fin T ↦ aggVec (rTil t))) := by
  ext ⟨t, ji⟩
  have hkron1 :
      (((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ (aggSelectionMatrix mech * aggOutputMatrix C)) *ᵥ
          stackVec (fun s : Fin T ↦ aggVec (x s))) (t, ji) =
        ((aggSelectionMatrix mech * aggOutputMatrix C) *ᵥ aggVec (x t)) ji := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, stackVec_apply]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [one_apply_ne hst.symm]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  have hkron2 :
      (((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ aggSelectionMatrix mech) *ᵥ
          stackVec (fun s : Fin T ↦ aggVec (v s))) (t, ji) =
        (aggSelectionMatrix mech *ᵥ aggVec (v t)) ji := by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, stackVec_apply]
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [one_apply_ne hst.symm]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  simp only [Pi.add_apply]
  rw [hkron1, hkron2]
  simp only [stackVec_apply, agg_shared_output_eq, Pi.add_apply]

/-- Effective time-aggregated shared noise covariance
$\Sigma_{v_R} = I_T \otimes (S_{-1} \Sigma_{v_{-1}} S_{-1}^T + \Sigma_{\tilde{r}_{-1}})$. -/
@[expose] def sharedNoiseCov {I : Type*} [Fintype I] [DecidableEq I] {p m : I → Type*}
    [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    Matrix (Fin T × ((j : I) × m j)) (Fin T × ((j : I) × m j)) ℝ :=
  (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
    (aggSelectionMatrix mech * aggMeasNoiseCov covV * (aggSelectionMatrix mech)ᵀ +
      aggPrivNoiseCov mech)

/-- Definitional equation for `sharedNoiseCov`. -/
theorem sharedNoiseCov_def {I : Type*} [Fintype I] [DecidableEq I] {p m : I → Type*}
    [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    sharedNoiseCov mech covV T =
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
        (aggSelectionMatrix mech * aggMeasNoiseCov covV * (aggSelectionMatrix mech)ᵀ +
          aggPrivNoiseCov mech) :=
  rfl

private theorem posSemidef_blockDiagonal' {I : Type*} [Finite I] [DecidableEq I] {α : I → Type*}
    [∀ j, Finite (α j)] {M : ∀ j : I, Matrix (α j) (α j) ℝ}
    (hM : ∀ j : I, (M j).PosSemidef) :
    (Matrix.blockDiagonal' M).PosSemidef := by
  cases nonempty_fintype I
  have : ∀ j, Fintype (α j) := fun j ↦ Fintype.ofFinite (α j)
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · change (Matrix.blockDiagonal' M)ᴴ = Matrix.blockDiagonal' M
    rw [blockDiagonal'_conjTranspose]
    congr 1
    ext j r c
    exact congr_fun (congr_fun (hM j).isHermitian r) c
  · intro x
    have hquad :
        star x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
          ∑ j : I, star (fun i ↦ x ⟨j, i⟩) ⬝ᵥ (M j *ᵥ fun i ↦ x ⟨j, i⟩) := by
      simp only [dotProduct, mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        blockDiagonal'_apply, star_trivial]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [dite_eq_right hkj.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hquad]
    exact Finset.sum_nonneg fun j _ ↦ (hM j).dotProduct_mulVec_nonneg (fun i ↦ x ⟨j, i⟩)

private theorem posDef_blockDiagonal' {I : Type*} [Finite I] [DecidableEq I] {α : I → Type*}
    [∀ j, Finite (α j)] {M : ∀ j : I, Matrix (α j) (α j) ℝ}
    (hM : ∀ j : I, (M j).PosDef) :
    (Matrix.blockDiagonal' M).PosDef := by
  cases nonempty_fintype I
  have : ∀ j, Fintype (α j) := fun j ↦ Fintype.ofFinite (α j)
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · change (Matrix.blockDiagonal' M)ᴴ = Matrix.blockDiagonal' M
    rw [blockDiagonal'_conjTranspose]
    congr 1
    ext j r c
    exact congr_fun (congr_fun (hM j).isHermitian r) c
  · intro x hx
    have hquad :
        star x ⬝ᵥ (Matrix.blockDiagonal' M *ᵥ x) =
          ∑ j : I, star (fun i ↦ x ⟨j, i⟩) ⬝ᵥ (M j *ᵥ fun i ↦ x ⟨j, i⟩) := by
      simp only [dotProduct, mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        blockDiagonal'_apply, star_trivial]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [dite_eq_right hkj.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hquad]
    obtain ⟨⟨j₀, i₀⟩, hji₀⟩ := Function.ne_iff.mp hx
    have hj₀ : (fun i ↦ x ⟨j₀, i⟩) ≠ 0 := fun h ↦ hji₀ (congr_fun h i₀)
    exact Finset.sum_pos'
      (fun j _ ↦ (hM j).posSemidef.dotProduct_mulVec_nonneg (fun i ↦ x ⟨j, i⟩))
      ⟨j₀, Finset.mem_univ j₀, (hM j₀).dotProduct_mulVec_pos hj₀⟩

/-- Positive definiteness of the effective shared noise covariance $\Sigma_{v_R} > 0$ when each
subsystem's measurement noise covariance $\Sigma_{v_j} > 0$, selection matrix $S_j$ has full row
rank, and artificial privacy noise covariance $\Sigma_{\tilde{r}_j} \ge 0$. -/
theorem sharedNoiseCov_posDef {I : Type*} [Fintype I] [DecidableEq I] {p m : I → Type*}
    [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ) :
    (sharedNoiseCov mech covV T).PosDef := by
  rw [sharedNoiseCov_def, aggSelectionMatrix_def, aggMeasNoiseCov_def, aggPrivNoiseCov_def,
    blockDiagonal'_transpose, ← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_add]
  refine posDef_one_kronecker (posDef_blockDiagonal' fun j ↦ ?_)
  dsimp only [Pi.add_apply]
  have hQuad : ((mech j).S * covV j * ((mech j).S)ᵀ).PosDef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (hCovV j).mul_mul_conjTranspose_same (mech j).hS
  exact hQuad.add_posSemidef (mech j).hCovRTil

/-! ### Multivariate Gaussian Noise Laws -/

private theorem posSemidef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {D : Matrix β β ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · change (Matrix.fromBlocks A 0 0 D)ᴴ = Matrix.fromBlocks A 0 0 D
    rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero,
      hA.isHermitian, hD.isHermitian]
  · intro x
    have hquad :
        star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D *ᵥ x) =
          star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
            star (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
      simp [dotProduct, mulVec, Fintype.sum_sum_type, fromBlocks, Finset.mul_sum]
    rw [hquad]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

/-- Joint covariance matrix of the independent local random vectors $(x_1(0), w, v)$. -/
def localJointNoiseCov {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ) :
    Matrix (n₁ ⊕ ((Fin T × n₁) ⊕ (Fin T × p₁))) (n₁ ⊕ ((Fin T × n₁) ⊕ (Fin T × p₁))) ℝ :=
  Matrix.fromBlocks sys.covX0 0 0
    (Matrix.fromBlocks ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.covW₁) 0 0
      ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ sys.covV₁))

/-- Linear combination matrix $[O \;\; F_w \;\; I]$ mapping $(x_1(0), w, v)$ to
$v_L = O x_1(0) + F_w w + v$. -/
def localNoiseMap {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [DecidableEq n₁] [DecidableEq p₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ) :
    Matrix (Fin T × p₁) (n₁ ⊕ ((Fin T × n₁) ⊕ (Fin T × p₁))) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl j => obsStack T sys.C₁ sys.A₁ r j
    | Sum.inr (Sum.inl tj) => impulseToeplitz T sys.C₁ sys.A₁ 1 r tj
    | Sum.inr (Sum.inr ti) => (1 : Matrix (Fin T × p₁) (Fin T × p₁) ℝ) r ti

/-- Effective local noise $v_L = O x_1(0) + F_w w + v$ is distributed as
$\mathcal{N}(0, \Sigma_{v_L})$. -/
theorem localNoise_gaussian_law {n₁ nRest p₁ r₁ : Type*}
    [Fintype n₁] [Fintype nRest] [Fintype p₁] [Fintype r₁] [DecidableEq n₁] [DecidableEq p₁]
    (sys : SubsystemDynamics n₁ nRest p₁ r₁) (T : ℕ) :
    (ProbabilityTheory.multivariateGaussian 0 (localJointNoiseCov sys T)).map
        (fun z ↦ (localNoiseMap sys T).toEuclideanLin z) =
      ProbabilityTheory.multivariateGaussian 0 (localNoiseCov sys T) := by
  have hcov_psd : (localJointNoiseCov sys T).PosSemidef :=
    posSemidef_fromBlocks_diag sys.hCovX0
      (posSemidef_fromBlocks_diag (posSemidef_one_kronecker sys.hCovW₁.posSemidef)
        (posSemidef_one_kronecker sys.hCovV₁.posSemidef))
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (n₁ ⊕ ((Fin T × n₁) ⊕ (Fin T × p₁)))) hcov_psd
    (localNoiseMap sys T) 0
  simp only [map_zero, add_zero] at hmap
  rw [hmap]
  congr 1
  rw [localNoiseCov_def]
  ext r₁' r₂'
  simp only [localNoiseMap, localJointNoiseCov, Matrix.mul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add, add_assoc]
  congr 1
  congr 1
  rw [Finset.sum_eq_single r₂']
  · rw [Finset.sum_eq_single r₁']
    · simp
    · intro x _ hx; simp [one_apply_ne hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; simp [one_apply_ne hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Joint covariance matrix of the independent shared noise vectors $(v_{-1}, \tilde{r}_{-1})$. -/
def sharedJointNoiseCov {I : Type*} [DecidableEq I] {p m : I → Type*}
    [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    (covV : ∀ j : I, Matrix (p j) (p j) ℝ) (T : ℕ) :
    Matrix ((Fin T × ((j : I) × p j)) ⊕ (Fin T × ((j : I) × m j)))
      ((Fin T × ((j : I) × p j)) ⊕ (Fin T × ((j : I) × m j))) ℝ :=
  Matrix.fromBlocks
    ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ aggMeasNoiseCov covV) 0 0
    ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ aggPrivNoiseCov mech)

/-- Linear combination matrix $[I_T \otimes S_{-1} \;\; I]$ mapping $(v_{-1}, \tilde{r}_{-1})$ to
$v_R = (I_T \otimes S_{-1}) v_{-1} + \tilde{r}_{-1}$. -/
def sharedNoiseMap {I : Type*} [DecidableEq I] {p m : I → Type*}
    [∀ j, Fintype (p j)] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j)) (T : ℕ) :
    Matrix (Fin T × ((j : I) × m j))
      ((Fin T × ((j : I) × p j)) ⊕ (Fin T × ((j : I) × m j))) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl tp => ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ aggSelectionMatrix mech) r tp
    | Sum.inr tm => (1 : Matrix (Fin T × ((j : I) × m j)) (Fin T × ((j : I) × m j)) ℝ) r tm

/-- Effective shared noise $v_R = (I_T \otimes S_{-1}) v_{-1} + \tilde{r}_{-1}$ is distributed as
$\mathcal{N}(0, \Sigma_{v_R})$. -/
theorem sharedNoise_gaussian_law {I : Type*} [Fintype I] [DecidableEq I] {p m : I → Type*}
    [∀ j, Fintype (p j)] [∀ j, Fintype (m j)]
    [∀ j, DecidableEq (p j)] [∀ j, DecidableEq (m j)]
    (mech : ∀ j : I, PrivacyMechanism (p j) (m j))
    {covV : ∀ j : I, Matrix (p j) (p j) ℝ} (hCovV : ∀ j : I, (covV j).PosDef) (T : ℕ) :
    (ProbabilityTheory.multivariateGaussian 0 (sharedJointNoiseCov mech covV T)).map
        (fun z ↦ (sharedNoiseMap mech T).toEuclideanLin z) =
      ProbabilityTheory.multivariateGaussian 0 (sharedNoiseCov mech covV T) := by
  have hcov_psd : (sharedJointNoiseCov mech covV T).PosSemidef :=
    posSemidef_fromBlocks_diag
      (posSemidef_one_kronecker (posSemidef_blockDiagonal' fun j ↦ (hCovV j).posSemidef))
      (posSemidef_one_kronecker (posSemidef_blockDiagonal' fun j ↦ (mech j).hCovRTil))
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ((Fin T × ((j : I) × p j)) ⊕ (Fin T × ((j : I) × m j)))) hcov_psd
    (sharedNoiseMap mech T) 0
  simp only [map_zero, add_zero] at hmap
  rw [hmap]
  congr 1
  have hkron_cov :
      (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ
          (aggSelectionMatrix mech * aggMeasNoiseCov covV * (aggSelectionMatrix mech)ᵀ) =
        ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ aggSelectionMatrix mech) *
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ aggMeasNoiseCov covV) *
          ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ aggSelectionMatrix mech)ᵀ := by
    conv_rhs =>
      rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_kronecker, conjTranspose_one,
        conjTranspose_eq_transpose_of_trivial]
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [sharedNoiseCov_def, kronecker_add, hkron_cov]
  ext r₁' r₂'
  simp only [sharedNoiseMap, sharedJointNoiseCov, Matrix.mul_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_sum_type,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  congr 1
  rw [Finset.sum_eq_single r₂']
  · rw [Finset.sum_eq_single r₁']
    · simp
    · intro x _ hx; simp [one_apply_ne hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; simp [one_apply_ne hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Non-Vacuity Witnesses -/

/-- Concrete two-state, single-neighbor LTI subsystem witness verifying joint satisfiability of
`SubsystemDynamics` and positive definiteness of `localNoiseCov`. -/
noncomputable def exampleSubsystem : SubsystemDynamics (Fin 2) (Fin 1) (Fin 2) (Fin 1) where
  A₁ := !![(1 / 2 : ℝ), 0; 0, (1 / 3 : ℝ)]
  B₁ := !![(1 : ℝ); 0]
  C₁ := 1
  Ba₁ := !![(1 : ℝ); 1]
  covW₁ := 1
  covV₁ := 1
  covX0 := 1
  hCovW₁ := Matrix.PosDef.one
  hCovV₁ := Matrix.PosDef.one
  hCovX0 := Matrix.PosSemidef.one

/-- Concrete privacy mechanism witness selecting the first of two outputs with identity additive
noise covariance, verifying joint satisfiability of `PrivacyMechanism` and
`sharedNoiseCov_posDef`. -/
noncomputable def examplePrivacyMechanism : PrivacyMechanism (Fin 2) (Fin 1) where
  S := !![(1 : ℝ), 0]
  covRTil := 1
  hS := by
    intro v w hvw
    have h0 := congr_fun hvw 0
    simp only [vecMul, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, mul_one] at h0
    ext i
    rw [Subsingleton.elim i 0]
    exact h0
  hCovRTil := Matrix.PosSemidef.one

/-- Joint non-vacuity verification that the concrete subsystem and privacy mechanism yield
strictly positive definite local and shared noise covariances over horizon $T = 2$. -/
theorem example_covariances_posDef :
    (localNoiseCov exampleSubsystem 2).PosDef ∧
      (sharedNoiseCov (fun _ : Fin 1 ↦ examplePrivacyMechanism)
        (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2).PosDef :=
  ⟨localNoiseCov_posDef exampleSubsystem 2,
    sharedNoiseCov_posDef (fun _ : Fin 1 ↦ examplePrivacyMechanism)
      (fun _ : Fin 1 ↦ Matrix.PosDef.one) 2⟩

end Papers.arxiv_2006_13416

end
