module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Carbone, Lamberto Rondoni,
   "Necessary and sufficient conditions for time reversal symmetry in presence of magnetic
   fields", arXiv:2008.05193 (v1), https://arxiv.org/abs/2008.05193, DOI:
   https://doi.org/10.3390/sym12081336. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelPotential
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Time-Reversal Operations on Classical Hamiltonian Phase Space

This module formalizes the general characterization and enumeration of single-particle and
multi-particle generalized time-reversal involutions for classical Hamiltonian systems from
Section 2.2 of Carbone and Rondoni (`arXiv:2008.05193v1`).

## Main declarations

* `Papers.arxiv_2008_05193.SinglePhasePoint`, `Papers.arxiv_2008_05193.PhaseSpace`:
  six-dimensional single-particle phase space $\mathbb{R}^3 \times \mathbb{R}^3$ and
  $N$-particle phase space $(\mathbb{R}^3 \times \mathbb{R}^3)^N$ built on
  `MeasureTheory.Euclid3`.
* `Papers.arxiv_2008_05193.IsTimeReversalSymmetry`:
  involutive time-reversal conjugation $\mathcal{M} S^t = S^{-t} \mathcal{M}$,
  $\mathcal{M}^2 = I$.
* `Papers.arxiv_2008_05193.TimeReversalOp`:
  inductive classification of the four families (`diag`, `swapXY`, `swapYZ`, `swapXZ`) of
  three-dimensional generalized time-reversal coordinate matrices.
* `Papers.arxiv_2008_05193.TimeReversalOp.matrix_sq_eq_one`,
  `Papers.arxiv_2008_05193.TimeReversalOp.matrix_mem_orthogonalGroup`,
  `Papers.arxiv_2008_05193.TimeReversalOp.abs_det_matrix`:
  every generalized time-reversal matrix is an orthogonal involution in $O(3)$ with
  $\lvert\det \mathcal{M}_M\rvert = 1$.
* `Papers.arxiv_2008_05193.isSignedPermInvolution3_iff_exists_timeReversalOp`,
  `Papers.arxiv_2008_05193.card_timeReversalOp`:
  complete classification of $3 \times 3$ signed-permutation involutions and exact count
  $\lvert\mathcal{T}\rvert = 20$ ($8$ diagonal $+$ $12$ swap operations).
* `Papers.arxiv_2008_05193.TimeReversalOp.phaseMap`,
  `Papers.arxiv_2008_05193.multiPhaseMap`,
  `Papers.arxiv_2008_05193.card_multiTimeReversalOp`,
  `Papers.arxiv_2008_05193.particleSwap_not_kinetic_invariant`:
  single-particle and $20^N$ block-diagonal multi-particle phase-space involutions, together
  with non-invariance of inter-particle swaps when $m_j \neq m_{j+1}$.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2008.05193v1`):
* Eq. (2.1): `IsTimeReversalSymmetry`.
* Proposition 2.1, Eqs. (2.10)–(2.11): `TimeReversalOp`, `TimeReversalOp.phaseMap`,
  `TimeReversalOp.phaseMap_involutive`, `symplectic_sign_reversal`, and
  `isSignedPermInvolution3_iff_exists_timeReversalOp`.
* Eqs. (2.13)–(2.16): `TimeReversalOp.diag`, `TimeReversalOp.swapXY`,
  `TimeReversalOp.swapYZ`, `TimeReversalOp.swapXZ`, and `card_timeReversalOp`.
* Eqs. (2.17)–(2.20): `multiPhaseMap`, `card_multiTimeReversalOp`, and
  `particleSwap_not_kinetic_invariant`.
-/

public section

namespace Papers.arxiv_2008_05193

open MeasureTheory Matrix

/-- Six-dimensional single-particle phase space $(\boldsymbol{x}, \boldsymbol{p}) \in
\mathbb{R}^3 \times \mathbb{R}^3$. -/
abbrev SinglePhasePoint : Type := Euclid3 × Euclid3

/-- $6N$-dimensional phase space of $N$ particles in $\mathbb{R}^3$. -/
abbrev PhaseSpace (N : ℕ) : Type := Fin N → SinglePhasePoint

/-- Convert a Boolean sign choice (`true` $\mapsto 1$, `false` $\mapsto -1$) to $\mathbb{R}$. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma signVal_true : signVal true = 1 := by simp [signVal]
@[simp] lemma signVal_false : signVal false = -1 := by simp [signVal]

@[simp] lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by
  cases b <;> norm_num

@[simp] lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num

@[simp] lemma abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num

lemma signVal_ne_zero (b : Bool) : signVal b ≠ 0 := by
  cases b <;> norm_num

lemma signVal_eq_one_or_neg_one (b : Bool) : signVal b = 1 ∨ signVal b = -1 := by
  cases b <;> simp

lemma eq_signVal_of_sq_eq_one {s : ℝ} (hs : s ^ 2 = 1) : ∃ b : Bool, signVal b = s := by
  have h : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
  rcases h with rfl | rfl
  · exact ⟨true, by simp⟩
  · exact ⟨false, by simp⟩

/-- Apply a $3 \times 3$ real matrix to a vector in `Euclid3`. -/
def matMulEuclid3 (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Euclid3) : Euclid3 :=
  WithLp.toLp 2 (M *ᵥ x.ofLp)

@[simp] lemma matMulEuclid3_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Euclid3) (i : Fin 3) :
    matMulEuclid3 M x i = ∑ j : Fin 3, M i j * x j := by
  simp [matMulEuclid3, Matrix.mulVec, dotProduct]

@[simp] lemma matMulEuclid3_one (x : Euclid3) : matMulEuclid3 1 x = x := by
  ext i
  simp [Matrix.one_apply]

@[simp] lemma matMulEuclid3_zero (M : Matrix (Fin 3) (Fin 3) ℝ) : matMulEuclid3 M 0 = 0 := by
  ext i
  simp

@[simp] lemma matMulEuclid3_add (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : Euclid3) :
    matMulEuclid3 M (x + y) = matMulEuclid3 M x + matMulEuclid3 M y := by
  ext i
  simp [mul_add, Finset.sum_add_distrib]

@[simp] lemma matMulEuclid3_sub (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : Euclid3) :
    matMulEuclid3 M (x - y) = matMulEuclid3 M x - matMulEuclid3 M y := by
  ext i
  simp [mul_sub, Finset.sum_sub_distrib]

@[simp] lemma matMulEuclid3_neg (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Euclid3) :
    matMulEuclid3 M (-x) = -matMulEuclid3 M x := by
  ext i
  simp

@[simp] lemma matMulEuclid3_smul (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (x : Euclid3) :
    matMulEuclid3 M (c • x) = c • matMulEuclid3 M x := by
  ext i
  simp [Finset.mul_sum, mul_left_comm]

lemma matMulEuclid3_mul (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ) (x : Euclid3) :
    matMulEuclid3 (M₁ * M₂) x = matMulEuclid3 M₁ (matMulEuclid3 M₂ x) := by
  ext i
  simp [matMulEuclid3, Matrix.mulVec_mulVec]

lemma matMulEuclid3_involutive {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ^ 2 = 1) (x : Euclid3) :
    matMulEuclid3 M (matMulEuclid3 M x) = x := by
  rw [← matMulEuclid3_mul, ← sq, hM, matMulEuclid3_one]

/-- Linear map on `Euclid3` induced by left multiplication by a $3 \times 3$ matrix. -/
def matMulEuclid3Linear (M : Matrix (Fin 3) (Fin 3) ℝ) : Euclid3 →ₗ[ℝ] Euclid3 where
  toFun := matMulEuclid3 M
  map_add' := matMulEuclid3_add M
  map_smul' := matMulEuclid3_smul M

@[simp] lemma matMulEuclid3Linear_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Euclid3) :
    matMulEuclid3Linear M x = matMulEuclid3 M x := by
  simp [matMulEuclid3Linear]

private lemma star_eq_transpose_real (M : Matrix (Fin 3) (Fin 3) ℝ) : star M = Mᵀ := by
  ext i j
  simp

lemma inner_matMulEuclid3_of_orthogonal {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x y : Euclid3) :
    @inner ℝ Euclid3 _ (matMulEuclid3 M x) (matMulEuclid3 M y) = @inner ℝ Euclid3 _ x y := by
  have hTt : Mᵀ * M = 1 := by
    rwa [Matrix.mem_orthogonalGroup_iff, mul_eq_one_comm] at hM
  have hcoord : ∀ a b : Fin 3, ∑ i : Fin 3, M i a * M i b = if a = b then 1 else 0 := by
    intro a b
    have := congr_fun (congr_fun hTt a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matMulEuclid3_apply,
    Fin.sum_univ_three]
  have h00 := hcoord 0 0
  have h01 := hcoord 0 1
  have h02 := hcoord 0 2
  have h10 := hcoord 1 0
  have h11 := hcoord 1 1
  have h12 := hcoord 1 2
  have h20 := hcoord 2 0
  have h21 := hcoord 2 1
  have h22 := hcoord 2 2
  simp only [Fin.sum_univ_three, ↓reduceIte, zero_ne_one, one_ne_zero,
    (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
    (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1)]
    at h00 h01 h02 h10 h11 h12 h20 h21 h22
  linear_combination (x 0 * y 0) * h00 + (x 1 * y 0) * h01 + (x 2 * y 0) * h02 +
      (x 0 * y 1) * h10 + (x 1 * y 1) * h11 + (x 2 * y 1) * h12 +
      (x 0 * y 2) * h20 + (x 1 * y 2) * h21 + (x 2 * y 2) * h22

lemma norm_matMulEuclid3_of_orthogonal {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x : Euclid3) :
    ‖matMulEuclid3 M x‖ = ‖x‖ := by
  have hsq : ‖matMulEuclid3 M x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    exact inner_matMulEuclid3_of_orthogonal hM x x
  nlinarith [norm_nonneg (matMulEuclid3 M x), norm_nonneg x]

/-- A transformation $\mathcal{M} : \Omega \to \Omega$ is a time-reversal symmetry of the flow
$S : \mathbb{R} \to \Omega \to \Omega$ when $\mathcal{M} S^t = S^{-t} \mathcal{M}$ for all
$t \in \mathbb{R}$ and $\mathcal{M}^2 = I$ (Eq. (2.1)). -/
def IsTimeReversalSymmetry {Ω : Type*} (S : ℝ → Ω → Ω) (M : Ω → Ω) : Prop :=
  (∀ t x, M (S t x) = S (-t) (M x)) ∧ (∀ x, M (M x) = x)

lemma isTimeReversalSymmetry_iff {Ω : Type*} (S : ℝ → Ω → Ω) (M : Ω → Ω) :
    IsTimeReversalSymmetry S M ↔ (∀ t x, M (S t x) = S (-t) (M x)) ∧ (∀ x, M (M x) = x) :=
  Iff.rfl

/-- Canonical Hamiltonian phase-space sign-alternation condition: a block-linear map
$(\boldsymbol{x}, \boldsymbol{p}) \mapsto (M_x \boldsymbol{x}, M_p \boldsymbol{p})$ preserves
Hamilton's equations under $t \mapsto -t$ and is an involution iff $M_x^2 = I$ and $M_p = -M_x$
when $M_x \in O(3)$ (Proposition 2.1, Eq. (2.10)). -/
theorem symplectic_sign_reversal {M_x M_p : Matrix (Fin 3) (Fin 3) ℝ}
    (h_orth : M_x ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (h_symp : M_xᵀ * M_p = -1) :
    M_p = -M_x := by
  have h1 : M_x * M_xᵀ = 1 := by
    rwa [Matrix.mem_orthogonalGroup_iff] at h_orth
  have hmul : M_x * (M_xᵀ * M_p) = M_x * (-1) := congrArg (M_x * ·) h_symp
  rw [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one] at hmul
  exact hmul

/-- The four families of three-dimensional generalized time-reversal coordinate matrices
(Eqs. (2.13)–(2.16)):
* `diag s₁ s₂ s₃`: diagonal sign matrix $\mathrm{diag}(s_1, s_2, s_3)$ ($8$ operations);
* `swapXY sP s₃`: $(x, y)$-swap with common swap sign $s_P$ and $z$-sign $s_3$ ($4$ operations);
* `swapYZ s₁ sP`: $(y, z)$-swap with $x$-sign $s_1$ and common swap sign $s_P$ ($4$ operations);
* `swapXZ sP s₂`: $(x, z)$-swap with common swap sign $s_P$ and $y$-sign $s_2$ ($4$ operations). -/
inductive TimeReversalOp : Type where
  | diag (s₁ s₂ s₃ : Bool) : TimeReversalOp
  | swapXY (sP s₃ : Bool) : TimeReversalOp
  | swapYZ (s₁ sP : Bool) : TimeReversalOp
  | swapXZ (sP s₂ : Bool) : TimeReversalOp
  deriving DecidableEq, Repr

/-- Explicit $3 \times 3$ matrix representation $\mathcal{M}_M$ of a generalized time-reversal
operation (Eqs. (2.13)–(2.16)). -/
def TimeReversalOp.matrix : TimeReversalOp → Matrix (Fin 3) (Fin 3) ℝ
  | .diag s₁ s₂ s₃ => Matrix.of fun i j ↦
      if i = j then
        (if i = 0 then signVal s₁ else if i = 1 then signVal s₂ else signVal s₃)
      else 0
  | .swapXY sP s₃ => Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then signVal sP
      else if i = 2 ∧ j = 2 then signVal s₃
      else 0
  | .swapYZ s₁ sP => Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then signVal s₁
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then signVal sP
      else 0
  | .swapXZ sP s₂ => Matrix.of fun i j ↦
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then signVal sP
      else if i = 1 ∧ j = 1 then signVal s₂
      else 0

@[simp] lemma TimeReversalOp.matMul_diag (s₁ s₂ s₃ : Bool) (x : Euclid3) :
    matMulEuclid3 (TimeReversalOp.diag s₁ s₂ s₃).matrix x =
      WithLp.toLp 2 ![signVal s₁ * x 0, signVal s₂ * x 1, signVal s₃ * x 2] := by
  ext i
  fin_cases i <;> simp [TimeReversalOp.matrix]

@[simp] lemma TimeReversalOp.matMul_swapXY (sP s₃ : Bool) (x : Euclid3) :
    matMulEuclid3 (TimeReversalOp.swapXY sP s₃).matrix x =
      WithLp.toLp 2 ![signVal sP * x 1, signVal sP * x 0, signVal s₃ * x 2] := by
  ext i
  fin_cases i <;> simp [TimeReversalOp.matrix]

@[simp] lemma TimeReversalOp.matMul_swapYZ (s₁ sP : Bool) (x : Euclid3) :
    matMulEuclid3 (TimeReversalOp.swapYZ s₁ sP).matrix x =
      WithLp.toLp 2 ![signVal s₁ * x 0, signVal sP * x 2, signVal sP * x 1] := by
  ext i
  fin_cases i <;> simp [TimeReversalOp.matrix]

@[simp] lemma TimeReversalOp.matMul_swapXZ (sP s₂ : Bool) (x : Euclid3) :
    matMulEuclid3 (TimeReversalOp.swapXZ sP s₂).matrix x =
      WithLp.toLp 2 ![signVal sP * x 2, signVal s₂ * x 1, signVal sP * x 0] := by
  ext i
  fin_cases i <;> simp [TimeReversalOp.matrix]

/-- Every generalized time-reversal matrix is symmetric: $\mathcal{M}_M^T = \mathcal{M}_M$. -/
@[simp] theorem TimeReversalOp.transpose_matrix (op : TimeReversalOp) :
    op.matrixᵀ = op.matrix := by
  ext i j
  cases op <;> fin_cases i <;> fin_cases j <;> simp [TimeReversalOp.matrix]

/-- Every generalized time-reversal matrix is an involution: $\mathcal{M}_M^2 = I$. -/
@[simp] theorem TimeReversalOp.matrix_sq_eq_one (op : TimeReversalOp) :
    op.matrix ^ 2 = 1 := by
  rw [sq]
  ext i j
  cases op <;> fin_cases i <;> fin_cases j <;>
    simp [TimeReversalOp.matrix, Matrix.mul_apply]

/-- Every generalized time-reversal matrix belongs to the orthogonal group $O(3)$. -/
theorem TimeReversalOp.matrix_mem_orthogonalGroup (op : TimeReversalOp) :
    op.matrix ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, op.transpose_matrix]
  simpa [sq] using op.matrix_sq_eq_one

/-- Explicit determinant of $\mathcal{M}_M$: $s_1 s_2 s_3$ for diagonal matrices and $-s_i$ for
swap matrices (`template.tex:501`). -/
theorem TimeReversalOp.det_matrix (op : TimeReversalOp) :
    op.matrix.det = match op with
      | .diag s₁ s₂ s₃ => signVal s₁ * signVal s₂ * signVal s₃
      | .swapXY _ s₃ => -signVal s₃
      | .swapYZ s₁ _ => -signVal s₁
      | .swapXZ _ s₂ => -signVal s₂ := by
  cases op with
  | diag s₁ s₂ s₃ =>
      simp [TimeReversalOp.matrix, Matrix.det_fin_three]
  | swapXY sP s₃ =>
      cases sP <;> simp [TimeReversalOp.matrix, Matrix.det_fin_three]
  | swapYZ s₁ sP =>
      cases sP <;> simp [TimeReversalOp.matrix, Matrix.det_fin_three]
  | swapXZ sP s₂ =>
      cases sP <;> simp [TimeReversalOp.matrix, Matrix.det_fin_three]

@[simp] theorem TimeReversalOp.abs_det_matrix (op : TimeReversalOp) :
    |op.matrix.det| = 1 := by
  rw [op.det_matrix]
  cases op <;> simp [abs_mul]

@[simp] theorem TimeReversalOp.det_matrix_sq (op : TimeReversalOp) :
    op.matrix.det ^ 2 = 1 := by
  rw [op.det_matrix]
  cases op <;> simp [mul_pow]

theorem TimeReversalOp.norm_matMul (op : TimeReversalOp) (x : Euclid3) :
    ‖matMulEuclid3 op.matrix x‖ = ‖x‖ :=
  norm_matMulEuclid3_of_orthogonal op.matrix_mem_orthogonalGroup x

/-- A $3 \times 3$ real matrix $M$ is a signed-permutation involution when there exists an
involutive permutation $\sigma \in S_3$ ($\sigma^2 = 1$) and signs $s_0, s_1, s_2 \in \{\pm 1\}$
such that $M_{i, j} = s_i \delta_{j, \sigma(i)}$ and $M^2 = 1$. -/
def IsSignedPermInvolution3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool),
    (∀ i, σ (σ i) = i) ∧
    (∀ i j, M i j = if j = σ i then signVal (s i) else 0) ∧
    M ^ 2 = 1

/-- Complete classification of $3 \times 3$ signed-permutation involutions (Proposition 2.1,
Eqs. (2.13)–(2.16)): a $3 \times 3$ matrix is a signed-permutation involution if and
only if it equals `op.matrix` for one of the four families in `TimeReversalOp`. -/
theorem isSignedPermInvolution3_iff_exists_timeReversalOp (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsSignedPermInvolution3 M ↔ ∃ op : TimeReversalOp, op.matrix = M := by
  constructor
  · rintro ⟨σ, s, hσ2, hM, hM2⟩
    have hdiag_eq : ∀ i, (M ^ 2) i i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i i := fun i ↦ by rw [hM2]
    have h00 := hdiag_eq 0
    have h11 := hdiag_eq 1
    have h22 := hdiag_eq 2
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq, hM] at h00 h11 h22
    have hσ0 := hσ2 0
    have hσ1 := hσ2 1
    have hσ2' := hσ2 2
    generalize hi0 : σ 0 = i0 at hσ0 h00 h11 h22
    generalize hi1 : σ 1 = i1 at hσ1 h00 h11 h22
    generalize hi2 : σ 2 = i2 at hσ2' h00 h11 h22
    fin_cases i0 <;> fin_cases i1 <;> fin_cases i2
    all_goals
      dsimp only at hi0 hi1 hi2 hσ0 hσ1 hσ2' h00 h11 h22
      simp only [hi0, hi1, hi2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        (by decide : (0 : Fin 3) ≠ 1), (by decide : (1 : Fin 3) ≠ 0),
        (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
        (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1),
        ↓reduceIte, mul_zero, add_zero, zero_add] at hσ0 hσ1 hσ2' h00 h11 h22
    · refine ⟨.diag (s 0) (s 1) (s 2), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [TimeReversalOp.matrix, hM, hi0, hi1, hi2]
    · have hs_eq : s 1 = s 2 := by
        cases h_a : s 1 <;> cases h_b : s 2 <;> simp [h_a, h_b] at h11 ⊢ <;> norm_num at h11
      refine ⟨.swapYZ (s 0) (s 1), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [TimeReversalOp.matrix, hM, hi0, hi1, hi2, hs_eq]
    · have hs_eq : s 0 = s 1 := by
        cases h_a : s 0 <;> cases h_b : s 1 <;> simp [h_a, h_b] at h00 ⊢ <;> norm_num at h00
      refine ⟨.swapXY (s 0) (s 2), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [TimeReversalOp.matrix, hM, hi0, hi1, hi2, hs_eq]
    · have hs_eq : s 0 = s 2 := by
        cases h_a : s 0 <;> cases h_b : s 2 <;> simp [h_a, h_b] at h00 ⊢ <;> norm_num at h00
      refine ⟨.swapXZ (s 0) (s 1), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [TimeReversalOp.matrix, hM, hi0, hi1, hi2, hs_eq]
  · rintro ⟨op, rfl⟩
    cases op with
    | diag s₁ s₂ s₃ =>
        refine ⟨1, ![s₁, s₂, s₃], fun _ ↦ rfl, ?_, TimeReversalOp.matrix_sq_eq_one _⟩
        intro i j; fin_cases i <;> fin_cases j <;> simp [TimeReversalOp.matrix]
    | swapXY sP s₃ =>
        refine ⟨Equiv.swap 0 1, ![sP, sP, s₃], fun i ↦ Equiv.swap_apply_self 0 1 i, ?_,
          TimeReversalOp.matrix_sq_eq_one _⟩
        intro i j; fin_cases i <;> fin_cases j <;>
          simp [TimeReversalOp.matrix, Equiv.swap_apply_of_ne_of_ne]
    | swapYZ s₁ sP =>
        refine ⟨Equiv.swap 1 2, ![s₁, sP, sP], fun i ↦ Equiv.swap_apply_self 1 2 i, ?_,
          TimeReversalOp.matrix_sq_eq_one _⟩
        intro i j; fin_cases i <;> fin_cases j <;>
          simp [TimeReversalOp.matrix, Equiv.swap_apply_of_ne_of_ne]
    | swapXZ sP s₂ =>
        refine ⟨Equiv.swap 0 2, ![sP, s₂, sP], fun i ↦ Equiv.swap_apply_self 0 2 i, ?_,
          TimeReversalOp.matrix_sq_eq_one _⟩
        intro i j; fin_cases i <;> fin_cases j <;>
          simp [TimeReversalOp.matrix, Equiv.swap_apply_of_ne_of_ne]

private lemma bool_eq_of_signVal_eq {b₁ b₂ : Bool} (h : signVal b₁ = signVal b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp at h ⊢ <;> norm_num at h

/-- Distinct `TimeReversalOp` constructors represent distinct $3 \times 3$ matrices. -/
theorem TimeReversalOp.matrix_injective : Function.Injective TimeReversalOp.matrix := by
  intro a b hab
  have h00 := congr_fun (congr_fun hab 0) 0
  have h01 := congr_fun (congr_fun hab 0) 1
  have h02 := congr_fun (congr_fun hab 0) 2
  have h11 := congr_fun (congr_fun hab 1) 1
  have h12 := congr_fun (congr_fun hab 1) 2
  have h22 := congr_fun (congr_fun hab 2) 2
  cases a <;> cases b <;>
    simp only [TimeReversalOp.matrix, Matrix.of_apply] at h00 h01 h02 h11 h12 h22 <;>
    norm_num at h00 h01 h02 h11 h12 h22
  · simp [bool_eq_of_signVal_eq h00, bool_eq_of_signVal_eq h11, bool_eq_of_signVal_eq h22]
  · exfalso; exact signVal_ne_zero _ h00
  · exfalso; exact signVal_ne_zero _ h11
  · exfalso; exact signVal_ne_zero _ h00
  · exfalso; exact signVal_ne_zero _ h00.symm
  · simp [bool_eq_of_signVal_eq h01, bool_eq_of_signVal_eq h22]
  · exfalso; exact signVal_ne_zero _ h01
  · exfalso; exact signVal_ne_zero _ h01
  · exfalso; exact signVal_ne_zero _ h11.symm
  · exfalso; exact signVal_ne_zero _ h01.symm
  · simp [bool_eq_of_signVal_eq h00, bool_eq_of_signVal_eq h12]
  · exfalso; exact signVal_ne_zero _ h00
  · exfalso; exact signVal_ne_zero _ h00.symm
  · exfalso; exact signVal_ne_zero _ h01.symm
  · exfalso; exact signVal_ne_zero _ h00.symm
  · simp [bool_eq_of_signVal_eq h02, bool_eq_of_signVal_eq h11]

/-- Equivalence between `TimeReversalOp` and the $8 + 4 + 4 + 4 = 20$ parameter tuples. -/
def timeReversalOpEquivSum :
    TimeReversalOp ≃
      (Bool × Bool × Bool) ⊕ (Bool × Bool) ⊕ (Bool × Bool) ⊕ (Bool × Bool) where
  toFun
    | .diag s₁ s₂ s₃ => Sum.inl (s₁, s₂, s₃)
    | .swapXY sP s₃ => Sum.inr (Sum.inl (sP, s₃))
    | .swapYZ s₁ sP => Sum.inr (Sum.inr (Sum.inl (s₁, sP)))
    | .swapXZ sP s₂ => Sum.inr (Sum.inr (Sum.inr (sP, s₂)))
  invFun
    | Sum.inl (s₁, s₂, s₃) => .diag s₁ s₂ s₃
    | Sum.inr (Sum.inl (sP, s₃)) => .swapXY sP s₃
    | Sum.inr (Sum.inr (Sum.inl (s₁, sP))) => .swapYZ s₁ sP
    | Sum.inr (Sum.inr (Sum.inr (sP, s₂))) => .swapXZ sP s₂
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

instance : Fintype TimeReversalOp := Fintype.ofEquiv _ timeReversalOpEquivSum.symm

/-- There are exactly $20 = 8 + 12$ single-particle generalized time-reversal operations
(`template.tex:229`). -/
theorem card_timeReversalOp : Fintype.card TimeReversalOp = 20 := by
  rw [Fintype.card_congr timeReversalOpEquivSum]
  simp

/-- Action of a generalized time-reversal operation $\mathcal{M}_M$ on six-dimensional
single-particle phase space: $\mathcal{T}(\boldsymbol{x}, \boldsymbol{p}) =
(\mathcal{M}_M \boldsymbol{x}, -\mathcal{M}_M \boldsymbol{p})$ (Eq. (2.11)). -/
def TimeReversalOp.phaseMap (op : TimeReversalOp) (γ : SinglePhasePoint) : SinglePhasePoint :=
  (matMulEuclid3 op.matrix γ.1, -matMulEuclid3 op.matrix γ.2)

@[simp] lemma TimeReversalOp.phaseMap_fst (op : TimeReversalOp) (γ : SinglePhasePoint) :
    (op.phaseMap γ).1 = matMulEuclid3 op.matrix γ.1 := by
  simp [TimeReversalOp.phaseMap]

@[simp] lemma TimeReversalOp.phaseMap_snd (op : TimeReversalOp) (γ : SinglePhasePoint) :
    (op.phaseMap γ).2 = -matMulEuclid3 op.matrix γ.2 := by
  simp [TimeReversalOp.phaseMap]

@[simp] theorem TimeReversalOp.phaseMap_involutive (op : TimeReversalOp) (γ : SinglePhasePoint) :
    op.phaseMap (op.phaseMap γ) = γ := by
  ext <;> simp [TimeReversalOp.phaseMap, matMulEuclid3_involutive op.matrix_sq_eq_one]

/-- Block-diagonal $N$-particle generalized time-reversal transformation acting on each particle's
six-dimensional subspace (Eq. (2.17)). -/
def multiPhaseMap {N : ℕ} (ops : Fin N → TimeReversalOp) (Γ : PhaseSpace N) : PhaseSpace N :=
  fun i ↦ (ops i).phaseMap (Γ i)

@[simp] lemma multiPhaseMap_apply {N : ℕ} (ops : Fin N → TimeReversalOp) (Γ : PhaseSpace N)
    (i : Fin N) : multiPhaseMap ops Γ i = (ops i).phaseMap (Γ i) := by
  simp [multiPhaseMap]

@[simp] theorem multiPhaseMap_involutive {N : ℕ} (ops : Fin N → TimeReversalOp)
    (Γ : PhaseSpace N) : multiPhaseMap ops (multiPhaseMap ops Γ) = Γ := by
  funext i
  exact (ops i).phaseMap_involutive (Γ i)

/-- There are $20^N$ block-diagonal generalized time-reversal transformations on the
$6N$-dimensional phase space of $N$ particles (`template.tex:232`). -/
theorem card_multiTimeReversalOp (N : ℕ) :
    Fintype.card (Fin N → TimeReversalOp) = 20 ^ N := by
  simp [card_timeReversalOp]

/-- Non-invariance of inter-particle coordinate/momentum swaps (Eqs. (2.18)–(2.20)):
exchanging particles $j$ and $k$ with distinct masses $m_j \neq m_k$ and inverting momenta fails
to preserve the kinetic energy
$\sum_i \lVert \boldsymbol{p}_i - q_i \boldsymbol{A}(\boldsymbol{x}_i)\rVert^2 / (2 m_i)$
even when the vector potential vanishes ($\boldsymbol{A} = 0$) and $\boldsymbol{p}_k = 0$. -/
theorem particleSwap_not_kinetic_invariant {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0)
    (hne : m₁ ≠ m₂) {p₁ : Euclid3} (hp₁ : p₁ ≠ 0) :
    ‖p₁‖ ^ 2 / (2 * m₁) + ‖(0 : Euclid3)‖ ^ 2 / (2 * m₂) ≠
      ‖(0 : Euclid3)‖ ^ 2 / (2 * m₁) + ‖-p₁‖ ^ 2 / (2 * m₂) := by
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, norm_neg, zero_add, div_eq_div_iff (mul_ne_zero two_ne_zero hm₁)
    (mul_ne_zero two_ne_zero hm₂)]
  have hnorm : ‖p₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp₁)
  intro h
  apply hne
  have hdiff : ‖p₁‖ ^ 2 * 2 * (m₂ - m₁) = 0 := by linarith
  have hsub : m₂ - m₁ = 0 := by
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exfalso
      exact mul_ne_zero hnorm two_ne_zero h0
    · exact h0
  linarith

end Papers.arxiv_2008_05193
