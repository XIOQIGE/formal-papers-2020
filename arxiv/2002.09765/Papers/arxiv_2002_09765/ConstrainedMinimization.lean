module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Nava-Tudela, "Predictive refinement
   methodology for compressed sensing imaging", arXiv:2002.09765 (v1),
   https://arxiv.org/abs/2002.09765. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Convex Minimization with Linear Equality Constraints

Equality-constrained convex minimization and projected gradient descent with backtracking Armijo
line search (`arXiv:2002.09765v1`), proved under standard Lean axioms: feasible descent, QR
nullspace projection, `projGradDir` optimality and KKT system, and Armijo backtracking.
-/

@[expose] public section

namespace Papers.arxiv_2002_09765

open Filter Topology
open scoped Gradient InnerProductSpace Matrix

private theorem toEuclideanLin_mul {p q r : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (N : Matrix (Fin q) (Fin r) ℝ) :
    (M * N).toEuclideanLin = M.toEuclideanLin ∘ₗ N.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]; exact Matrix.toLin_mul _ _ _ M N
private theorem inner_toEuclideanLin_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : A.conjTranspose = Aᵀ := by ext i j; simp
  rw [← hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
private theorem hasDerivAt_line_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (d : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • d)) ⟪∇ f x, d⟫_ℝ 0 := by
  have h : HasDerivAt (fun s : ℝ ↦ x + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  simpa [Function.comp_def, ← inner_gradient_left] using
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)

/-! ### Equality-Constrained Feasible Set and Feasible Descent Directions -/

/-- The affine feasible set `{x ∈ ℝⁿ | A x = y}` of a linear equality constraint. -/
def linearConstraintSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) := {x | A.toEuclideanLin x = y}

/-- Set-builder unfolding of `linearConstraintSet`. -/
theorem linearConstraintSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : linearConstraintSet A y = {x | A.toEuclideanLin x = y} := rfl

/-- Membership in `linearConstraintSet A y` means `A.toEuclideanLin x = y`. -/
@[simp] theorem mem_linearConstraintSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ linearConstraintSet A y ↔ A.toEuclideanLin x = y := Iff.rfl

/-- The linear equality constraint set `{x | A x = y}` is convex. -/
theorem convex_linearConstraintSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : Convex ℝ (linearConstraintSet A y) :=
  (convex_singleton y).linear_preimage A.toEuclideanLin

/-- A vector `d` is a feasible direction for `S` at `x` if `x + t • d ∈ S` on `(0, t̃]`. -/
def IsFeasibleDir {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (x d : EuclideanSpace ℝ (Fin n)) :
    Prop := ∃ tTilde > (0 : ℝ), ∀ t ∈ Set.Ioc 0 tTilde, x + t • d ∈ S

/-- Definitional characterization of `IsFeasibleDir`. -/
theorem isFeasibleDir_iff {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (x d : EuclideanSpace ℝ (Fin n)) :
    IsFeasibleDir S x d ↔ ∃ tTilde > (0 : ℝ), ∀ t ∈ Set.Ioc 0 tTilde, x + t • d ∈ S := Iff.rfl

/-- A feasible descent direction `d` for `f` on `S` at `x ∈ S` strictly decreases `f` inside `S`. -/
def IsFeasibleDescentDir {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x d : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ S ∧ ∃ tTilde > (0 : ℝ), ∀ t ∈ Set.Ioc 0 tTilde, f (x + t • d) < f x ∧ x + t • d ∈ S

/-- Definitional characterization of `IsFeasibleDescentDir`. -/
theorem isFeasibleDescentDir_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (x d : EuclideanSpace ℝ (Fin n)) :
    IsFeasibleDescentDir f S x d ↔
      x ∈ S ∧ ∃ tTilde > (0 : ℝ), ∀ t ∈ Set.Ioc 0 tTilde, f (x + t • d) < f x ∧ x + t • d ∈ S :=
  Iff.rfl

/-- Every feasible descent direction at `x` is a feasible direction at `x`. -/
theorem IsFeasibleDescentDir.isFeasibleDir {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {x d : EuclideanSpace ℝ (Fin n)}
    (h : IsFeasibleDescentDir f S x d) : IsFeasibleDir S x d :=
  let ⟨_, tTilde, ht, hdesc⟩ := h; ⟨tTilde, ht, fun t ht' ↦ (hdesc t ht').2⟩

/-- A square matrix `P` is a projection matrix if and only if `P * P = P`. -/
def IsProjectionMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop := P * P = P

/-- Characterization of `IsProjectionMatrix` by idempotence `P * P = P`. -/
@[simp] theorem isProjectionMatrix_iff {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    IsProjectionMatrix P ↔ P * P = P := Iff.rfl

/-- At feasible `x`, the line `t ↦ x + t • d` stays in `{x | A x = y}` iff `d ∈ ker(A)`. -/
theorem forall_line_mem_linearConstraintSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {x d : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ linearConstraintSet A y) :
    (∀ t : ℝ, x + t • d ∈ linearConstraintSet A y) ↔ d ∈ LinearMap.ker A.toEuclideanLin := by
  rw [mem_linearConstraintSet_iff] at hx
  refine ⟨fun h ↦ LinearMap.mem_ker.mpr ?_, fun hd t ↦ by simp [hx, LinearMap.mem_ker.mp hd]⟩
  have h1 := h 1; rw [mem_linearConstraintSet_iff, one_smul, map_add, hx] at h1
  exact add_left_cancel (h1.trans (add_zero y).symm)

/-- At feasible `x` of `A x = y`, `d` is a feasible direction iff `d ∈ ker(A)`. -/
theorem isFeasibleDir_linearConstraintSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {x d : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ linearConstraintSet A y) :
    IsFeasibleDir (linearConstraintSet A y) x d ↔ d ∈ LinearMap.ker A.toEuclideanLin := by
  rw [mem_linearConstraintSet_iff] at hx
  refine ⟨fun ⟨t₁, ht, hm⟩ ↦ ?_, fun hd ↦
    ⟨1, zero_lt_one, fun t _ ↦ (forall_line_mem_linearConstraintSet_iff hx).mpr hd t⟩⟩
  have h1 := hm t₁ ⟨ht, le_rfl⟩; rw [mem_linearConstraintSet_iff, map_add, map_smul, hx] at h1
  exact LinearMap.mem_ker.mpr
    ((smul_eq_zero.mp (add_left_cancel (h1.trans (add_zero y).symm))).resolve_left ht.ne')

/-! ### Directional Local Minimizers -/

/-- `xStar ∈ S` is a directional local minimizer of `f` on `S` if `f xStar ≤ f (xStar + t • d)` on
`(0, t̃]` along every unit feasible direction `d`. -/
def IsDirectionalLocalMin {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ S ∧ ∀ d : EuclideanSpace ℝ (Fin n), IsFeasibleDir S xStar d → ‖d‖ = 1 →
    ∃ tTilde > (0 : ℝ), ∀ t ∈ Set.Ioc 0 tTilde, f xStar ≤ f (xStar + t • d)

/-- Definitional characterization of `IsDirectionalLocalMin`. -/
theorem isDirectionalLocalMin_iff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsDirectionalLocalMin f S xStar ↔
      xStar ∈ S ∧ ∀ d : EuclideanSpace ℝ (Fin n), IsFeasibleDir S xStar d → ‖d‖ = 1 →
        ∃ tTilde > (0 : ℝ), ∀ t ∈ Set.Ioc 0 tTilde, f xStar ≤ f (xStar + t • d) := Iff.rfl

/-- Every global minimizer of `f` on `S` is a directional local minimizer of `f` on `S`. -/
theorem isDirectionalLocalMin_of_isMinOn {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : xStar ∈ S) (hmin : IsMinOn f S xStar) : IsDirectionalLocalMin f S xStar :=
  ⟨hx, fun _ ⟨tTilde, ht, hfeas⟩ _ ↦ ⟨tTilde, ht, fun t ht' ↦ isMinOn_iff.mp hmin _ (hfeas t ht')⟩⟩

/-- At a directional local minimizer `xStar`, no feasible descent direction exists. -/
theorem not_isFeasibleDescentDir_of_isDirectionalLocalMin {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {xStar d : EuclideanSpace ℝ (Fin n)} (hloc : IsDirectionalLocalMin f S xStar) :
    ¬IsFeasibleDescentDir f S xStar d := by
  rintro ⟨_, t₁, ht₁, hdesc⟩
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr fun hd0 ↦ by simpa [hd0] using (hdesc t₁ ⟨ht₁, le_rfl⟩).1
  let u : EuclideanSpace ℝ (Fin n) := ‖d‖⁻¹ • d
  have hdiv : ∀ {s : ℝ}, s ∈ Set.Ioc 0 (‖d‖ * t₁) → s * ‖d‖⁻¹ ∈ Set.Ioc 0 t₁ := fun hs ↦
    ⟨mul_pos hs.1 (inv_pos.mpr hn), (mul_inv_le_iff₀ hn).mpr (mul_comm t₁ ‖d‖ ▸ hs.2)⟩
  have hu_feas : IsFeasibleDir S xStar u := ⟨‖d‖ * t₁, mul_pos hn ht₁, fun s hs ↦ by
    simpa [u, smul_smul] using (hdesc _ (hdiv hs)).2⟩
  rcases hloc.2 u hu_feas (by simp [u, norm_smul, inv_mul_cancel₀ hn.ne']) with ⟨t₂, ht₂, hge⟩
  let s₀ : ℝ := min (‖d‖ * t₁) t₂
  have hs₀ : 0 < s₀ := lt_min (mul_pos hn ht₁) ht₂
  have hlt₀ := (hdesc (s₀ * ‖d‖⁻¹) (hdiv ⟨hs₀, min_le_left _ _⟩)).1
  rw [show xStar + (s₀ * ‖d‖⁻¹) • d = xStar + s₀ • u by simp [u, smul_smul]] at hlt₀
  exact not_lt_of_ge (hge s₀ ⟨hs₀, min_le_right _ _⟩) hlt₀

/-! ### QR Decomposition of `Aᵀ`, Nullspace Basis `Z`, and Nullspace Projection -/

/-- `Z ∈ ℝ^{n × k}` is an orthonormal basis matrix of `ker(A)` if `Zᵀ * Z = 1`, `A * Z = 0`, and
`range(Z) = ker(A)`. -/
def IsOrthonormalNullspaceBasis {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  Zᵀ * Z = 1 ∧ A * Z = 0 ∧ LinearMap.range Z.toEuclideanLin = LinearMap.ker A.toEuclideanLin

/-- Definitional characterization of `IsOrthonormalNullspaceBasis`. -/
theorem isOrthonormalNullspaceBasis_iff {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ) :
    IsOrthonormalNullspaceBasis A Z ↔
      Zᵀ * Z = 1 ∧ A * Z = 0 ∧ LinearMap.range Z.toEuclideanLin = LinearMap.ker A.toEuclideanLin :=
  Iff.rfl

/-- Under `IsOrthonormalNullspaceBasis A Z`, `d ∈ ker(A)` iff `d = Z q` for some `q ∈ ℝᵏ`. -/
theorem mem_ker_iff_exists_toEuclideanLin_eq {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : IsOrthonormalNullspaceBasis A Z)
    (d : EuclideanSpace ℝ (Fin n)) :
    d ∈ LinearMap.ker A.toEuclideanLin ↔ ∃ q, Z.toEuclideanLin q = d := by
  rw [← hZ.2.2, LinearMap.mem_range]

/-- Surjectivity of `A.toEuclideanLin` is equivalent to full row rank `finrank (range A) = m`. -/
theorem surjective_toEuclideanLin_iff_finrank_range {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Function.Surjective A.toEuclideanLin ↔
      Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = m := by
  refine ⟨fun hA ↦ by rw [LinearMap.range_eq_top.mpr hA, finrank_top, finrank_euclideanSpace_fin],
    fun hfin ↦ LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [hfin, finrank_euclideanSpace_fin]

/-- For `m ≤ n` and surjective `A`, `Aᵀ = Q * R` with `Q ∈ O(n)`, upper-trapezoidal `R`, and last
`n - m` columns of `Q` forming an orthonormal nullspace basis `Z` of `ker(A)`. -/
theorem exists_qr_transpose_and_orthonormalNullspaceBasis {m n : ℕ} (hmn : m ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Surjective A.toEuclideanLin) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin n) (Fin m) ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (∀ i j, j.1 < i.1 → R i j = 0) ∧ Aᵀ = Q * R ∧
      IsOrthonormalNullspaceBasis A
        (Matrix.of fun (i : Fin n) (j : Fin (n - m)) ↦ Q i ⟨m + j.1, by omega⟩) := by
  let colA : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦
    if hi : i.1 < m then WithLp.toLp 2 (fun r ↦ A ⟨i.1, hi⟩ r) else 0
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by simp
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hfin colA
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦ (b c).ofLp r; let R := Qᵀ * Aᵀ
  have hQtQ : Qᵀ * Q = 1 := by
    ext c₁ c₂; have horth := orthonormal_iff_ite.mp b.orthonormal c₁ c₂
    rw [PiLp.inner_apply] at horth
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, mul_comm] using horth
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := (Matrix.mem_orthogonalGroup_iff' _ _).mpr hQtQ
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hR : ∀ (i : Fin n) (j : Fin m), j.1 < i.1 → R i j = 0 := fun i j hij ↦ by
    let j' : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hmn⟩
    have htri := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hfin colA
      (show j' < i from hij)
    have hcol : colA j' = WithLp.toLp 2 (fun r ↦ A j r) := by simp [colA, j', j.2]
    rw [hcol, PiLp.inner_apply] at htri; simpa [R, Q, Matrix.mul_apply, mul_comm] using htri
  let Z : Matrix (Fin n) (Fin (n - m)) ℝ := Matrix.of fun i j ↦ Q i ⟨m + j.1, by omega⟩
  refine ⟨Q, R, hQ, hR, by simp [R, ← Matrix.mul_assoc, hQQt], ?_⟩
  have hZtZ : Zᵀ * Z = 1 := by
    ext j₁ j₂; have hs : (Zᵀ * Z) j₁ j₂ = (Qᵀ * Q) ⟨m + j₁.1, by omega⟩ ⟨m + j₂.1, by omega⟩ := by
      simp [Z, Matrix.mul_apply]
    rw [hs, hQtQ, Matrix.one_apply, Matrix.one_apply]; simp [Fin.ext_iff]
  have hAZ : A * Z = 0 := by
    ext k j; have hentry : (A * Z) k j = R ⟨m + j.1, by omega⟩ k := by
      simp [Z, R, Matrix.mul_apply, mul_comm]
    rw [hentry, hR ⟨m + j.1, by omega⟩ k (Nat.lt_of_lt_of_le k.2 (Nat.le_add_right m j.1)),
      Matrix.zero_apply]
  refine ⟨hZtZ, hAZ, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨q, rfl⟩; rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← toEuclideanLin_mul, hAZ,
      map_zero, LinearMap.zero_apply]
  · have hinjZ : Function.Injective Z.toEuclideanLin := fun q₁ q₂ hq ↦ by
      have hc := congr_arg Zᵀ.toEuclideanLin hq
      rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← toEuclideanLin_mul, hZtZ,
        Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply,
        LinearMap.id_apply] at hc
    have hrn := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
    rw [(surjective_toEuclideanLin_iff_finrank_range A).mp hA, finrank_euclideanSpace_fin] at hrn
    rw [LinearMap.finrank_range_of_inj hinjZ, finrank_euclideanSpace_fin]; omega

/-- The orthogonal projection matrix `Π_Z = Z * Zᵀ` formed from a nullspace basis matrix `Z`. -/
def nullspaceProjMatrix {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Z * Zᵀ

/-- Matrix formula `nullspaceProjMatrix Z = Z * Zᵀ`. -/
theorem nullspaceProjMatrix_def {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) :
    nullspaceProjMatrix Z = Z * Zᵀ := rfl

/-- The matrix `nullspaceProjMatrix Z = Z * Zᵀ` is symmetric. -/
theorem isSymm_nullspaceProjMatrix {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) :
    (nullspaceProjMatrix Z).IsSymm := by simp [Matrix.IsSymm, nullspaceProjMatrix]

/-- Under `IsOrthonormalNullspaceBasis A Z`, `nullspaceProjMatrix Z` is an idempotent projection. -/
theorem isProjectionMatrix_nullspaceProjMatrix {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : IsOrthonormalNullspaceBasis A Z) :
    IsProjectionMatrix (nullspaceProjMatrix Z) := by
  rw [isProjectionMatrix_iff, nullspaceProjMatrix_def, Matrix.mul_assoc, ← Matrix.mul_assoc Zᵀ,
    hZ.1, Matrix.one_mul]

/-- Column-expansion formula `(Z * Zᵀ) d = ∑ j, ⟪d, z_j⟫ • z_j` along columns `z_j = Z e_j`. -/
theorem nullspaceProjMatrix_toEuclideanLin_eq_sum {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    (nullspaceProjMatrix Z).toEuclideanLin d =
      ∑ j : Fin k, ⟪d, Z.toEuclideanLin (EuclideanSpace.single j 1)⟫_ℝ •
        Z.toEuclideanLin (EuclideanSpace.single j 1) := by
  rw [nullspaceProjMatrix_def, toEuclideanLin_mul, LinearMap.comp_apply]
  set q := Zᵀ.toEuclideanLin d
  conv_lhs => rw [show q = ∑ j : Fin k, q.ofLp j • EuclideanSpace.single j (1 : ℝ) by
    ext j; simp [Pi.single_apply], map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, show q.ofLp j = ⟪q, EuclideanSpace.single j (1 : ℝ)⟫_ℝ by
    simp [EuclideanSpace.inner_single_right], real_inner_comm, ← inner_toEuclideanLin_left Z,
    real_inner_comm]

/-- Under `IsOrthonormalNullspaceBasis A Z`, `(nullspaceProjMatrix Z).toEuclideanLin` equals
`Submodule.starProjection` onto `ker(A)`. -/
theorem nullspaceProjMatrix_toEuclideanLin_eq_starProjection {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin k) ℝ}
    (hZ : IsOrthonormalNullspaceBasis A Z) :
    (nullspaceProjMatrix Z).toEuclideanLin =
      ((LinearMap.ker A.toEuclideanLin).starProjection :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  ext u : 1; symm; rw [ContinuousLinearMap.coe_coe]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [← hZ.2.2, nullspaceProjMatrix_def, toEuclideanLin_mul]; exact LinearMap.mem_range_self _ _
  · rcases (mem_ker_iff_exists_toEuclideanLin_eq hZ w).mp hw with ⟨q, rfl⟩
    rw [real_inner_comm, inner_toEuclideanLin_left, map_sub, ← LinearMap.comp_apply,
      nullspaceProjMatrix_def, ← toEuclideanLin_mul, ← Matrix.mul_assoc, hZ.1, Matrix.one_mul,
      sub_self, inner_zero_right]

/-! ### Projected Gradient Descent Direction, Optimality, and Convex Stationarity -/

/-- The projected gradient descent direction `Δx_pg = -(Z * Zᵀ) ∇f(x)`. -/
noncomputable def projGradDir {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -(nullspaceProjMatrix Z).toEuclideanLin (∇ f x)

/-- Applied formula for `projGradDir`. -/
@[simp] theorem projGradDir_apply {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    projGradDir Z f x = -(nullspaceProjMatrix Z).toEuclideanLin (∇ f x) := rfl

/-- Factored matrix-vector evaluation `projGradDir Z f x = -Z (Zᵀ ∇f(x))` avoiding `Z * Zᵀ`. -/
theorem projGradDir_eq_neg_mul_transpose_apply {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    projGradDir Z f x = -Z.toEuclideanLin (Zᵀ.toEuclideanLin (∇ f x)) := by
  rw [projGradDir_apply, nullspaceProjMatrix_def, toEuclideanLin_mul, LinearMap.comp_apply]

/-- Under `IsOrthonormalNullspaceBasis A Z`, `projGradDir Z f x` projects `-∇f(x)` onto `ker(A)`. -/
theorem projGradDir_eq_starProjection {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : IsOrthonormalNullspaceBasis A Z)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    projGradDir Z f x = (LinearMap.ker A.toEuclideanLin).starProjection (-∇ f x) := by
  rw [projGradDir_apply, nullspaceProjMatrix_toEuclideanLin_eq_starProjection hZ,
    ContinuousLinearMap.coe_coe, map_neg]

/-- Under `IsOrthonormalNullspaceBasis A Z`, `projGradDir Z f x` lies in `ker(A)`. -/
theorem projGradDir_mem_ker {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : IsOrthonormalNullspaceBasis A Z)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    projGradDir Z f x ∈ LinearMap.ker A.toEuclideanLin := by
  rw [projGradDir_eq_starProjection hZ]; exact Submodule.starProjection_apply_mem _ _

/-- `projGradDir Z f x` uniquely minimizes `‖-∇f(x) - d‖` over all `d ∈ ker(A)`. -/
theorem norm_neg_gradient_sub_projGradDir_le_and_eq_iff {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin k) ℝ}
    (hZ : IsOrthonormalNullspaceBasis A Z) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ LinearMap.ker A.toEuclideanLin) :
    ‖-∇ f x - projGradDir Z f x‖ ≤ ‖-∇ f x - d‖ ∧
      (‖-∇ f x - d‖ = ‖-∇ f x - projGradDir Z f x‖ ↔ d = projGradDir Z f x) := by
  set p := projGradDir Z f x
  have horth : ⟪-∇ f x - p, p - d⟫_ℝ = 0 := by
    simpa only [p, ← projGradDir_eq_starProjection hZ f x] using
      Submodule.starProjection_inner_eq_zero (-∇ f x) _
        (Submodule.sub_mem _ (projGradDir_mem_ker hZ f x) hd)
  have hpyth : ‖-∇ f x - d‖ ^ 2 = ‖-∇ f x - p‖ ^ 2 + ‖p - d‖ ^ 2 := by
    rw [show -∇ f x - d = (-∇ f x - p) + (p - d) by abel,
      @norm_add_sq_real _ _ _ (-∇ f x - p) (p - d), horth]; ring
  refine ⟨by nlinarith [sq_nonneg ‖p - d‖, norm_nonneg (-∇ f x - p), norm_nonneg (-∇ f x - d)],
    ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩⟩
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [heq] at hpyth; linarith)))).symm

/-- Directional derivative identity `⟪∇f(x), projGradDir Z f x⟫ = -‖projGradDir Z f x‖ ^ 2`. -/
theorem inner_gradient_projGradDir {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : IsOrthonormalNullspaceBasis A Z)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪∇ f x, projGradDir Z f x⟫_ℝ = -‖projGradDir Z f x‖ ^ 2 := by
  have horth := Submodule.starProjection_inner_eq_zero (∇ f x) _
    (Submodule.starProjection_apply_mem (LinearMap.ker A.toEuclideanLin) (∇ f x))
  rw [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at horth
  rw [projGradDir_eq_starProjection hZ, map_neg, inner_neg_right, norm_neg, horth]

private theorem exists_Ioc_armijo_of_inner_gradient_neg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (hd : ⟪∇ f x, d⟫_ℝ < 0) {α : ℝ} (hα : α < 1) :
    ∃ tTilde > (0 : ℝ), ∀ t ∈ Set.Ioc 0 tTilde, f (x + t • d) < f x + α * t * ⟪∇ f x, d⟫_ℝ := by
  have hev := (hasDerivAt_line_zero hf d).tendsto_slope_zero_right.eventually
    (Iio_mem_nhds (by nlinarith : ⟪∇ f x, d⟫_ℝ < α * ⟪∇ f x, d⟫_ℝ))
  rcases mem_nhdsGT_iff_exists_Ioc_subset.mp hev with ⟨tTilde, ht, hsub⟩
  refine ⟨tTilde, ht, fun t ht' ↦ ?_⟩
  have hmem : t⁻¹ * (f (x + t • d) - f x) < α * ⟪∇ f x, d⟫_ℝ := by
    simpa only [Set.mem_ofPred_eq, zero_add, zero_smul, add_zero, smul_eq_mul] using hsub ht'
  have hm := mul_lt_mul_of_pos_left hmem ht'.1
  rw [← mul_assoc, mul_inv_cancel₀ ht'.1.ne', one_mul] at hm; linarith

/-- When `projGradDir Z f x ≠ 0` at differentiable feasible `x`, `projGradDir Z f x` is a feasible
descent direction with negative directional derivative. -/
theorem isFeasibleDescentDir_projGradDir {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hZ : IsOrthonormalNullspaceBasis A Z) (hx : x ∈ linearConstraintSet A y)
    (hf : DifferentiableAt ℝ f x) (hnez : projGradDir Z f x ≠ 0) :
    ⟪∇ f x, projGradDir Z f x⟫_ℝ < 0 ∧
      IsFeasibleDescentDir f (linearConstraintSet A y) x (projGradDir Z f x) := by
  have hi : ⟪∇ f x, projGradDir Z f x⟫_ℝ < 0 := by
    rw [inner_gradient_projGradDir hZ]; linarith [sq_pos_of_pos (norm_pos_iff.mpr hnez)]
  rcases exists_Ioc_armijo_of_inner_gradient_neg hf hi (α := 0) zero_lt_one with ⟨t₁, ht, hlt⟩
  exact ⟨hi, hx, t₁, ht, fun t ht' ↦ ⟨by linarith [hlt t ht'],
    (forall_line_mem_linearConstraintSet_iff hx).mpr (projGradDir_mem_ker hZ f x) t⟩⟩

/-- For `f` convex on `linearConstraintSet A y` and differentiable at feasible `xStar`, directional
local optimality, `projGradDir Z f xStar = 0`, and global optimality are equivalent. -/
theorem convex_stationarity_linearConstraintSet {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hZ : IsOrthonormalNullspaceBasis A Z) (hconv : ConvexOn ℝ (linearConstraintSet A y) f)
    (hf : DifferentiableAt ℝ f xStar) (hx : xStar ∈ linearConstraintSet A y) :
    (IsDirectionalLocalMin f (linearConstraintSet A y) xStar ↔ projGradDir Z f xStar = 0) ∧
      (projGradDir Z f xStar = 0 ↔ IsMinOn f (linearConstraintSet A y) xStar) := by
  have hz_min : projGradDir Z f xStar = 0 → IsMinOn f (linearConstraintSet A y) xStar :=
    fun hz ↦ isMinOn_iff.mpr fun x hxm ↦ by
      let d := x - xStar; let g : ℝ → ℝ := fun t ↦ f (xStar + t • d)
      have hd : d ∈ LinearMap.ker A.toEuclideanLin := by
        rw [LinearMap.mem_ker, map_sub, hxm, hx, sub_self]
      have hi0 : ⟪∇ f xStar, d⟫_ℝ = 0 := by
        have h := projGradDir_eq_starProjection hZ f xStar
        rw [hz, map_neg, eq_comm, neg_eq_zero] at h
        simpa [h] using Submodule.starProjection_inner_eq_zero (∇ f xStar) d hd
      have hline := (forall_line_mem_linearConstraintSet_iff hx).mpr hd
      have hgc : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ by
        have hlin : xStar + (a * s + b * t) • d = a • (xStar + s • d) + b • (xStar + t • d) := by
          conv_lhs => rw [← one_smul ℝ xStar, ← hab]
          simp [add_smul, smul_add, mul_smul]; abel
        simpa [g, smul_eq_mul, hlin] using hconv.2 (hline s) (hline t) ha hb hab⟩
      have hsl := hgc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
        (by simpa [g, hi0] using hasDerivAt_line_zero hf d)
      simp [slope, g, d] at hsl; linarith
  have hloc_z : IsDirectionalLocalMin f (linearConstraintSet A y) xStar →
      projGradDir Z f xStar = 0 := fun hloc ↦ by
    by_contra hnez; exact not_isFeasibleDescentDir_of_isDirectionalLocalMin hloc
      (isFeasibleDescentDir_projGradDir hZ hx hf hnez).2
  exact ⟨⟨hloc_z, fun hz ↦ isDirectionalLocalMin_of_isMinOn hx (hz_min hz)⟩,
    ⟨hz_min, fun hmin ↦ hloc_z (isDirectionalLocalMin_of_isMinOn hx hmin)⟩⟩

/-- Global-convexity specialization of `convex_stationarity_linearConstraintSet` on `ℝⁿ`. -/
theorem convex_univ_stationarity_linearConstraintSet {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hZ : IsOrthonormalNullspaceBasis A Z) (hconv : ConvexOn ℝ Set.univ f)
    (hf : Differentiable ℝ f) (hx : xStar ∈ linearConstraintSet A y) :
    (IsDirectionalLocalMin f (linearConstraintSet A y) xStar ↔ projGradDir Z f xStar = 0) ∧
      (projGradDir Z f xStar = 0 ↔ IsMinOn f (linearConstraintSet A y) xStar) :=
  convex_stationarity_linearConstraintSet hZ
    (hconv.subset (Set.subset_univ _) (convex_linearConstraintSet A y)) (hf xStar) hx

/-! ### KKT Saddle-Point Block System -/

private theorem toEuclideanLin_transpose_mem_ker_orthogonal {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    Aᵀ.toEuclideanLin w ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu
  rw [← inner_toEuclideanLin_left, LinearMap.mem_ker.mp hu, inner_zero_left]

/-- Any solution `(v, w)` to `v + Aᵀ w = -∇f(x)` and `A v = 0` satisfies `v = projGradDir Z f x`. -/
theorem kkt_fst_eq_projGradDir {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} (hZ : IsOrthonormalNullspaceBasis A Z)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x v : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) (h1 : v + Aᵀ.toEuclideanLin w = -∇ f x)
    (h2 : A.toEuclideanLin v = 0) : v = projGradDir Z f x := by
  rw [projGradDir_eq_starProjection hZ]
  exact (Submodule.eq_starProjection_of_mem_orthogonal' (LinearMap.mem_ker.mpr h2)
    (toEuclideanLin_transpose_mem_ker_orthogonal A w) h1.symm).symm

/-- For full-row-rank `A`, the KKT block system `v + Aᵀ w = -∇f(x)` and `A v = 0` has a unique
solution `(v, w)`, whose primal component is `v = projGradDir Z f x`. -/
theorem existsUnique_kkt_projGrad {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} (hA : Function.Surjective A.toEuclideanLin)
    (hZ : IsOrthonormalNullspaceBasis A Z) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∃! vw : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
      vw.1 + Aᵀ.toEuclideanLin vw.2 = -∇ f x ∧ A.toEuclideanLin vw.1 = 0) ∧
      ∀ vw : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m),
        vw.1 + Aᵀ.toEuclideanLin vw.2 = -∇ f x ∧ A.toEuclideanLin vw.1 = 0 →
          vw.1 = projGradDir Z f x := by
  have hinj_At : Function.Injective Aᵀ.toEuclideanLin := fun w₁ w₂ hw ↦ by
    rcases hA (w₁ - w₂) with ⟨u, hu⟩
    have h0 : ⟪A.toEuclideanLin u, w₁ - w₂⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_left, map_sub, hw, sub_self, inner_zero_right]
    rw [hu, inner_self_eq_zero] at h0; exact sub_eq_zero.mp h0
  have hrange : LinearMap.range Aᵀ.toEuclideanLin = (LinearMap.ker A.toEuclideanLin)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq (fun _ ⟨w, hw⟩ ↦
      hw ▸ toEuclideanLin_transpose_mem_ker_orthogonal A w) ?_
    have h1 := (LinearMap.ker A.toEuclideanLin).finrank_add_finrank_orthogonal
    have h2 := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
    simp only [finrank_euclideanSpace_fin, (surjective_toEuclideanLin_iff_finrank_range A).mp hA,
      LinearMap.finrank_range_of_inj hinj_At] at h1 h2 ⊢; omega
  have hmem : -∇ f x - projGradDir Z f x ∈ LinearMap.range Aᵀ.toEuclideanLin := by
    rw [hrange, projGradDir_eq_starProjection hZ]
    exact Submodule.sub_starProjection_mem_orthogonal _
  rcases LinearMap.mem_range.mp hmem with ⟨w₀, hw₀⟩
  refine ⟨⟨(projGradDir Z f x, w₀), ⟨by rw [hw₀]; abel, projGradDir_mem_ker hZ f x⟩, ?_⟩,
    fun vw hvw ↦ kkt_fst_eq_projGradDir hZ f x vw.1 vw.2 hvw.1 hvw.2⟩
  rintro ⟨v, w⟩ ⟨h1, h2⟩; have hv := kkt_fst_eq_projGradDir hZ f x v w h1 h2; subst hv
  exact Prod.ext rfl (hinj_At ((eq_sub_of_add_eq' h1).trans hw₀.symm))

/-! ### Backtracking Armijo Line Search and Projected Gradient Step -/

/-- For differentiable `f` at `x`, `⟪∇f(x), d⟫ < 0`, `α ∈ (0, 1 / 2)`, and `β ∈ (0, 1)`, some
`t = β ^ k > 0` satisfies `f (x + t • d) < f x + α * t * ⟪∇f(x), d⟫`. -/
theorem exists_armijo_backtracking_exponent {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hd : ⟪∇ f x, d⟫_ℝ < 0)
    {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ k : ℕ, 0 < β ^ k ∧ f (x + (β ^ k) • d) < f x + α * (β ^ k) * ⟪∇ f x, d⟫_ℝ := by
  rcases exists_Ioc_armijo_of_inner_gradient_neg hf hd (by linarith [hα.2] : α < 1) with
    ⟨t₁, ht, ha⟩
  rcases ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2).eventually (Iio_mem_nhds ht)).exists
    with ⟨k, hk⟩
  exact ⟨k, pow_pos hβ.1 k, ha (β ^ k) ⟨pow_pos hβ.1 k, hk.le⟩⟩

/-- Backtracking Armijo step size initializing `t = 1` and multiplying by `β` until Armijo holds. -/
noncomputable def backtrackingStepSize {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) (α β : ℝ) : ℝ := by
  classical exact
    if h : ∃ k : ℕ, f (x + (β ^ k) • d) < f x + α * (β ^ k) * ⟪∇ f x, d⟫_ℝ then β ^ Nat.find h
    else 1

/-- Definitional unfolding of `backtrackingStepSize`. -/
theorem backtrackingStepSize_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) (α β : ℝ) :
    backtrackingStepSize f x d α β = by
      classical exact
        if h : ∃ k : ℕ, f (x + (β ^ k) • d) < f x + α * (β ^ k) * ⟪∇ f x, d⟫_ℝ then β ^ Nat.find h
        else 1 := rfl

/-- Positivity, strict Armijo decrease, and while-loop minimality of `backtrackingStepSize`. -/
theorem backtrackingStepSize_spec {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hd : ⟪∇ f x, d⟫_ℝ < 0)
    {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let t := backtrackingStepSize f x d α β
    0 < t ∧ f (x + t • d) < f x + α * t * ⟪∇ f x, d⟫_ℝ ∧ f (x + t • d) < f x ∧
      ∃ k : ℕ, t = β ^ k ∧ ∀ j < k, f x + α * (β ^ j) * ⟪∇ f x, d⟫_ℝ ≤ f (x + (β ^ j) • d) := by
  classical rcases exists_armijo_backtracking_exponent hf hd hα hβ with ⟨k₀, _, hk₀⟩
  dsimp only [backtrackingStepSize]; split_ifs with h
  · have ht : 0 < β ^ Nat.find h := pow_pos hβ.1 _
    have hneg := mul_neg_of_pos_of_neg (mul_pos hα.1 ht) hd
    exact ⟨ht, Nat.find_spec h, by linarith [Nat.find_spec h],
      ⟨Nat.find h, rfl, fun j hj ↦ not_lt.mp (Nat.find_min h hj)⟩⟩
  · exact absurd ⟨k₀, hk₀⟩ h

/-- At non-stationary feasible `x`, one projected gradient backtracking step stays feasible and
strictly decreases `f`. -/
theorem projGrad_backtracking_step_mem_and_lt {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Z : Matrix (Fin n) (Fin k) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hZ : IsOrthonormalNullspaceBasis A Z) (hx : x ∈ linearConstraintSet A y)
    (hf : DifferentiableAt ℝ f x) (hnez : projGradDir Z f x ≠ 0) {α β : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let d := projGradDir Z f x; let t := backtrackingStepSize f x d α β
    x + t • d ∈ linearConstraintSet A y ∧ f (x + t • d) < f x :=
  ⟨(forall_line_mem_linearConstraintSet_iff hx).mpr (projGradDir_mem_ker hZ f x) _,
    (backtrackingStepSize_spec hf (isFeasibleDescentDir_projGradDir hZ hx hf hnez).1 hα hβ).2.2.1⟩

/-! ### Counterexample to Un-Negated Projected Gradient Direction -/

/-- On `ℝ²` subject to `x₁ + x₂ = 1` with `f(x) = (1 / 2) ‖x‖²` at feasible `x₀ = (1, 0)`, any
orthonormal nullspace basis `Z` gives `dPos = (Z * Zᵀ) ∇f(x₀)` with `⟪∇f(x₀), dPos⟫ = 1 / 2 > 0`,
strict ascent and Armijo failure for all `t > 0`, while `projGradDir` is feasible descent. -/
theorem unnegated_nullspaceProj_ascent_counterexample :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    Function.Surjective A.toEuclideanLin ∧ ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      x₀ ∈ linearConstraintSet A y ∧
      (∃ Z : Matrix (Fin 2) (Fin 1) ℝ, IsOrthonormalNullspaceBasis A Z) ∧
      ∀ {k : ℕ} (Z : Matrix (Fin 2) (Fin k) ℝ), IsOrthonormalNullspaceBasis A Z →
        let dPos := (nullspaceProjMatrix Z).toEuclideanLin (∇ f x₀)
        ⟪∇ f x₀, dPos⟫_ℝ = 1 / 2 ∧ (∀ t > (0 : ℝ), f x₀ < f (x₀ + t • dPos)) ∧
          (∀ α ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ t > (0 : ℝ),
            f x₀ + α * t * ⟪∇ f x₀, dPos⟫_ℝ < f (x₀ + t • dPos)) ∧
          IsFeasibleDescentDir f (linearConstraintSet A y) x₀ (projGradDir Z f x₀) := by
  intro A y f x₀
  have hA : ∀ v : EuclideanSpace ℝ (Fin 2), (A.toEuclideanLin v).ofLp 0 = v.ofLp 0 + v.ofLp 1 :=
    fun v ↦ by simp [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hn2 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp
  have hsurj : Function.Surjective A.toEuclideanLin := fun w ↦
    ⟨WithLp.toLp 2 ![w.ofLp 0, 0], by ext i; fin_cases i; exact (hA _).trans (by simp)⟩
  have hf_eq : f = fun x ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 + 0 := by ext x; dsimp [f]; ring
  have hf_diff : Differentiable ℝ f := fun x ↦ by
    rw [hf_eq]; exact (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 x).differentiableAt
  have hf_conv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    have hnn : 0 ≤ (1 / 2 : ℝ) * (a * b) *
      ((u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2) := by positivity
    suffices h : 0 ≤ a • f u + b • f v - f (a • u + b • v) by linarith
    convert hnn using 1; simp only [f, hn2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show b = 1 - a by linarith]; ring⟩
  have hx₀ : x₀ ∈ linearConstraintSet A y := by
    rw [mem_linearConstraintSet_iff]; ext i; fin_cases i; exact (hA x₀).trans (by simp [x₀, y])
  rcases exists_qr_transpose_and_orthonormalNullspaceBasis (by decide : 1 ≤ 2) A hsurj with
    ⟨_, _, _, _, _, hZ₀⟩
  refine ⟨hsurj, hf_conv, hf_diff, hx₀, ⟨_, hZ₀⟩, ?_⟩; intro k Z hZ dPos
  have hgrad : ∇ f x₀ = x₀ := by rw [hf_eq, TauCeti.gradient_mul_norm_sq_add 1 0 x₀, one_smul]
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -(1 / 2)]
  have hp_ker : p ∈ LinearMap.ker A.toEuclideanLin := by
    rw [LinearMap.mem_ker]; ext i; fin_cases i; exact (hA p).trans (by simp [p])
  have hdPos : dPos = p := by
    rw [show dPos = (nullspaceProjMatrix Z).toEuclideanLin x₀ by dsimp [dPos]; rw [hgrad],
      nullspaceProjMatrix_toEuclideanLin_eq_starProjection hZ, ContinuousLinearMap.coe_coe]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_ker fun w hw ↦ ?_
    have hw0 := congr_arg (fun u ↦ u.ofLp 0) (LinearMap.mem_ker.mp hw)
    simp only [hA, PiLp.zero_apply] at hw0; rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, x₀, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]; linarith
  have hip : ⟪x₀, p⟫_ℝ = 1 / 2 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [x₀, p]
  have hf_step : ∀ t : ℝ, f (x₀ + t • p) = 1 / 2 + t / 2 + t ^ 2 / 4 := fun t ↦ by
    simp [f, hn2, x₀, p]; ring
  have hf_x₀ : f x₀ = 1 / 2 := by simpa using hf_step 0
  refine ⟨by rw [hdPos, hgrad]; exact hip,
    fun t ht ↦ by rw [hdPos, hf_x₀, hf_step t]; nlinarith [sq_nonneg t], fun α hα t ht ↦ ?_, ?_⟩
  · rw [hdPos, hgrad, hf_x₀, hf_step t, hip]
    nlinarith [mul_lt_mul_of_pos_right hα.2 ht, sq_nonneg t]
  · refine (isFeasibleDescentDir_projGradDir hZ hx₀ (hf_diff x₀) fun hp0 ↦ ?_).2
    dsimp [dPos] at hdPos; rw [projGradDir_apply, hdPos, neg_eq_zero] at hp0
    have h0 := congr_arg (fun u ↦ u.ofLp 0) hp0; simp [p] at h0

end Papers.arxiv_2002_09765
