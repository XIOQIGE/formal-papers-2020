module

public import Papers.arxiv_2012_15121.GammaOneReduction
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Complete Liouville Integrability of the `\Gamma(1)` Adler Map

This module formalizes Definition 4.0.1 (`CompleteIntegrability`) and the Liouville
integrability theorem of Section 4 of P. Adamopoulou,
S. Konstantinou-Rizos, and G. Papamikos, "Integrable extensions of Adler's map via Grassmann
algebras" (`arXiv:2012.15121v1`).

## Main declarations

- `Papers.arxiv_2012_15121.IsLiouvilleIntegrableOn`: Definition 4.0.1 of complete Liouville
  integrability for `(2N + M)`-dimensional discrete maps.
- `Papers.arxiv_2012_15121.gammaOnePoissonMatrix`,
  `Papers.arxiv_2012_15121.gammaOnePoissonMatrix_rank`,
  `Papers.arxiv_2012_15121.gammaOneJacobian_preserves_poisson`: the rank-`4` Poisson structure
  `\{\chi_1, \chi_2\} = \{\psi_1, \psi_2\} = 1` preserved by `S_{a,b}`.
- `Papers.arxiv_2012_15121.gammaOneGradI2_I3_involution`: involution `\{I_2, I_3\} = 0`.
- `Papers.arxiv_2012_15121.gammaOneCasimirC1`, `Papers.arxiv_2012_15121.gammaOneCasimirC2`,
  `Papers.arxiv_2012_15121.gammaOneCasimirC2_orbit_average`,
  `Papers.arxiv_2012_15121.gammaOneCasimir_poisson_zero`: the two Casimir functions and the
  orbit-averaging construction of `C_2`.
- `Papers.arxiv_2012_15121.gammaOneAdlerMap_liouville_integrable`: complete Liouville
  integrability (`N = 2`, `M = 2`) of `S_{a,b}` on `gammaOneIntegrableDomain F a b`.

## Source correspondence

- `main.tex` (`arXiv:2012.15121v1`, Section 4):
  - Definition `CompleteIntegrability`: `IsLiouvilleIntegrableOn`.
  - Rank-4 Poisson structure, Casimirs `C_1, C_2`, orbit averaging, and Liouville integrability:
    `gammaOnePoissonMatrix`, `gammaOneCasimirC2_orbit_average`,
    `gammaOneAdlerMap_liouville_integrable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_15121

open scoped Matrix

/-! ### Definition 4.0.1 and complete Liouville integrability of the `\Gamma(1)` map -/

section LiouvilleIntegrability

/-- Coordinate partial derivative `\partial f / \partial z_j` at `z \in F^d`. -/
noncomputable def coordPartialDeriv {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    (j : Fin d) (f : (Fin d → F) → F) (z : Fin d → F) : F :=
  fderiv F f z (Pi.single j 1)

theorem coordPartialDeriv_def {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    (j : Fin d) (f : (Fin d → F) → F) (z : Fin d → F) :
    coordPartialDeriv j f z = fderiv F f z (Pi.single j 1) := by
  rw [coordPartialDeriv]

/-- Gradient vector `\nabla f(z) = (\partial f / \partial z_0, \dots,`
`\partial f / \partial z_{d-1})` at `z \in F^d`. -/
noncomputable def coordGradient {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    (f : (Fin d → F) → F) (z : Fin d → F) : Fin d → F :=
  fun j ↦ coordPartialDeriv j f z

@[simp]
theorem coordGradient_apply {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    (f : (Fin d → F) → F) (z : Fin d → F) (j : Fin d) :
    coordGradient f z j = coordPartialDeriv j f z := by
  rw [coordGradient]

/-- Jacobian matrix `J_Y(z)_{ij} = \partial Y_i / \partial z_j` of a map `Y : F^d \to F^d`. -/
noncomputable def coordJacobian {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    (Y : (Fin d → F) → (Fin d → F)) (z : Fin d → F) : Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j ↦ coordPartialDeriv j (fun w ↦ Y w i) z

@[simp]
theorem coordJacobian_apply {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    (Y : (Fin d → F) → (Fin d → F)) (z : Fin d → F) (i j : Fin d) :
    coordJacobian Y z i j = coordPartialDeriv j (fun w ↦ Y w i) z := by
  rw [coordJacobian, Matrix.of_apply]

/-- Poisson bracket `\{f, g\}(z) = \sum_{i, j} P_{ij}(z) \frac{\partial f}{\partial z_i}
\frac{\partial g}{\partial z_j}` induced by a skew-symmetric bivector matrix `P(z)`. -/
noncomputable def poissonBracket {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    (P : (Fin d → F) → Matrix (Fin d) (Fin d) F) (f g : (Fin d → F) → F) (z : Fin d → F) : F :=
  ∑ i : Fin d, ∑ j : Fin d, P z i j * coordPartialDeriv i f z * coordPartialDeriv j g z

theorem poissonBracket_def {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    (P : (Fin d → F) → Matrix (Fin d) (Fin d) F) (f g : (Fin d → F) → F) (z : Fin d → F) :
    poissonBracket P f g z =
      ∑ i : Fin d, ∑ j : Fin d, P z i j * coordPartialDeriv i f z * coordPartialDeriv j g z := by
  rw [poissonBracket]

/-- Definition 4.0.1 (`CompleteIntegrability`) of `arXiv:2012.15121v1`: a `(2N + M)`-dimensional
map `Y` on a nonempty open invariant domain `U \subseteq F^{2N + M}` is completely integrable in
the Liouville sense if:
1. There is a skew-symmetric Poisson structure `P` of rank `2N` on `U` (satisfying the Jacobi
   identity) preserved by `Y` (`J_Y(z) P(z) J_Y(z)^T = P(Y(z))`);
2. `Y` admits `N` differentiable invariants `I_0, \dots, I_{N-1}` on `U` whose gradients are
   linearly independent everywhere on `U` and which are in pairwise involution
   `\{I_k, I_l\} = 0`;
3. `Y` admits `M` differentiable Casimir invariants `C_0, \dots, C_{M-1}` on `U` satisfying
   `(\nabla C_r)^T P = 0` (so `\{C_r, f\} = 0` for every differentiable function `f`). -/
structure IsLiouvilleIntegrableOn {F : Type*} [NontriviallyNormedField F] (N M : ℕ)
    (Y : (Fin (2 * N + M) → F) → (Fin (2 * N + M) → F))
    (U : Set (Fin (2 * N + M) → F)) : Type _ where
  isOpen_domain : IsOpen U
  nonempty_domain : U.Nonempty
  mapsTo_domain : Set.MapsTo Y U U
  differentiable_map : DifferentiableOn F Y U
  /-- Skew-symmetric Poisson bivector matrix `P(z)` of constant rank `2N`. -/
  poissonMatrix : (Fin (2 * N + M) → F) → Matrix (Fin (2 * N + M)) (Fin (2 * N + M)) F
  poisson_skew : ∀ z ∈ U, (poissonMatrix z)ᵀ = -(poissonMatrix z)
  poisson_jacobi : ∀ z ∈ U, ∀ i j k : Fin (2 * N + M),
    ∑ l : Fin (2 * N + M),
      (poissonMatrix z i l * coordPartialDeriv l (fun w ↦ poissonMatrix w j k) z +
       poissonMatrix z j l * coordPartialDeriv l (fun w ↦ poissonMatrix w k i) z +
       poissonMatrix z k l * coordPartialDeriv l (fun w ↦ poissonMatrix w i j) z) = 0
  poisson_rank : ∀ z ∈ U, (poissonMatrix z).rank = 2 * N
  poisson_invariant : ∀ z ∈ U,
    coordJacobian Y z * poissonMatrix z * (coordJacobian Y z)ᵀ = poissonMatrix (Y z)
  /-- Family of `N` functionally independent commuting invariants `I_0, \dots, I_{N-1}`. -/
  invariants : Fin N → (Fin (2 * N + M) → F) → F
  invariants_diff : ∀ k, DifferentiableOn F (invariants k) U
  invariants_inv : ∀ k, ∀ z ∈ U, invariants k (Y z) = invariants k z
  invariants_indep : ∀ z ∈ U, LinearIndependent F (fun k ↦ coordGradient (invariants k) z)
  invariants_involution : ∀ k l, ∀ z ∈ U,
    poissonBracket poissonMatrix (invariants k) (invariants l) z = 0
  /-- Family of `M` Casimir invariants `C_0, \dots, C_{M-1}` annihilating `P(z)`. -/
  casimirs : Fin M → (Fin (2 * N + M) → F) → F
  casimirs_diff : ∀ r, DifferentiableOn F (casimirs r) U
  casimirs_inv : ∀ r, ∀ z ∈ U, casimirs r (Y z) = casimirs r z
  casimirs_null : ∀ r, ∀ z ∈ U, Matrix.vecMul (coordGradient (casimirs r) z) (poissonMatrix z) = 0

/-- Any function `C` with `(\nabla C(z))^T P(z) = 0` has vanishing Poisson bracket `\{C, f\}(z) = 0`
with every function `f`. -/
theorem casimir_poissonBracket_eq_zero {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    {P : (Fin d → F) → Matrix (Fin d) (Fin d) F} {C : (Fin d → F) → F} {z : Fin d → F}
    (hC : Matrix.vecMul (coordGradient C z) (P z) = 0) (f : (Fin d → F) → F) :
    poissonBracket P C f z = 0 := by
  rw [poissonBracket_def, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj := congrFun hC j
  simp only [Matrix.vecMul, dotProduct, coordGradient_apply, Pi.zero_apply] at hj
  have hsum : (∑ i : Fin d, P z i j * coordPartialDeriv i C z * coordPartialDeriv j f z) =
      (∑ i : Fin d, coordPartialDeriv i C z * P z i j) * coordPartialDeriv j f z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, hj, zero_mul]

/-- The `6 \times 6` Poisson matrix `P` with fundamental brackets
`\{\chi_1, \chi_2\} = \{\psi_1, \psi_2\} = 1` and all other brackets zero. -/
def gammaOnePoissonMatrix (F : Type*) [CommRing F] : Matrix (Fin 6) (Fin 6) F :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 2 => 1
    | 2, 1 => -1
    | 4, 5 => 1
    | 5, 4 => -1
    | _, _ => 0

@[simp]
theorem gammaOnePoissonMatrix_apply {F : Type*} [CommRing F] (i j : Fin 6) :
    gammaOnePoissonMatrix F i j =
      match i.1, j.1 with
      | 1, 2 => 1
      | 2, 1 => -1
      | 4, 5 => 1
      | 5, 4 => -1
      | _, _ => 0 := by
  rw [gammaOnePoissonMatrix]
  rfl

/-- Sparse double-sum evaluation against `gammaOnePoissonMatrix F`. -/
theorem sum_gammaOnePoissonMatrix_mul {F : Type*} [CommRing F] (g : Fin 6 → Fin 6 → F) :
    ∑ i : Fin 6, ∑ j : Fin 6, gammaOnePoissonMatrix F i j * g i j =
      g 1 2 - g 2 1 + g 4 5 - g 5 4 := by
  simp only [Fin.sum_univ_six, gammaOnePoissonMatrix_apply]
  norm_num
  ring

/-- Left row-vector multiplication by `gammaOnePoissonMatrix F`. -/
theorem vecMul_gammaOnePoissonMatrix {F : Type*} [CommRing F] (v : Fin 6 → F) :
    Matrix.vecMul v (gammaOnePoissonMatrix F) =
      fun j ↦ match j.1 with
        | 1 => -v 2
        | 2 => v 1
        | 4 => -v 5
        | 5 => v 4
        | _ => 0 := by
  ext j
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six, gammaOnePoissonMatrix_apply]

theorem gammaOnePoissonMatrix_skew (F : Type*) [CommRing F] :
    (gammaOnePoissonMatrix F)ᵀ = -(gammaOnePoissonMatrix F) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Poisson matrix `P` has rank `4 = 2N` (`N = 2`). -/
theorem gammaOnePoissonMatrix_rank (F : Type*) [Field F] :
    (gammaOnePoissonMatrix F).rank = 4 := by
  let idx : Fin 4 → Fin 6 := fun r ↦
    match r.1 with
    | 0 => 1
    | 1 => 2
    | 2 => 4
    | _ => 5
  let rows : Fin 4 → (Fin 6 → F) := fun r ↦ (gammaOnePoissonMatrix F).row (idx r)
  have hsub_indep : LinearIndependent F rows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h2 := congrFun hc 2
    have h1 := congrFun hc 1
    have h5 := congrFun hc 5
    have h4 := congrFun hc 4
    simp only [Fin.sum_univ_four, rows, idx, Finset.sum_apply, Pi.smul_apply,
      Matrix.row_apply, gammaOnePoissonMatrix_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 h4 h5
    norm_num at h1 h2 h4 h5
    intro r
    fin_cases r
    · exact h2
    · exact neg_eq_zero.mp (by simpa using h1)
    · exact h5
    · exact neg_eq_zero.mp (by simpa using h4)
  have hle4 : (gammaOnePoissonMatrix F).rank ≤ 4 := by
    have hspan : Submodule.span F (Set.range (gammaOnePoissonMatrix F).row) ≤
        Submodule.span F (Set.range rows) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · have h0 : (gammaOnePoissonMatrix F).row 0 = 0 := by
          ext j; fin_cases j <;> simp
        change (gammaOnePoissonMatrix F).row 0 ∈ _
        rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · have h3 : (gammaOnePoissonMatrix F).row 3 = 0 := by
          ext j; fin_cases j <;> simp
        change (gammaOnePoissonMatrix F).row 3 ∈ _
        rw [h3]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
    rw [Matrix.rank_eq_finrank_span_row]
    calc Module.finrank F (Submodule.span F (Set.range (gammaOnePoissonMatrix F).row))
        ≤ Module.finrank F (Submodule.span F (Set.range rows)) :=
          Submodule.finrank_mono hspan
      _ = Module.finrank F (LinearMap.range (Fintype.linearCombination F rows)) := by
          rw [Fintype.range_linearCombination]
      _ ≤ Module.finrank F (Fin 4 → F) := LinearMap.finrank_range_le _
      _ = 4 := by simp
  have hge4 : 4 ≤ (gammaOnePoissonMatrix F).rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    have hspan : Submodule.span F (Set.range rows) ≤
        Submodule.span F (Set.range (gammaOnePoissonMatrix F).row) :=
      Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact ⟨idx r, rfl⟩)
    calc 4 = Fintype.card (Fin 4) := (Fintype.card_fin 4).symm
      _ = Module.finrank F (Submodule.span F (Set.range rows)) :=
          (finrank_span_eq_card hsub_indep).symm
      _ ≤ Module.finrank F (Submodule.span F (Set.range (gammaOnePoissonMatrix F).row)) :=
          Submodule.finrank_mono hspan
  exact le_antisymm hle4 hge4

/-- Explicit `6 \times 6` Jacobian matrix `J_Y(z)` of `gammaOneAdlerMap a b` at `z`. -/
def gammaOneJacobianMatrix {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) :
    Matrix (Fin 6) (Fin 6) F :=
  let α := (a - b) / (z 0 + z 3)
  let β := (a - b) / (z 0 + z 3) ^ 2
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => -β
    | 0, 3 => 1 - β
    | 1, 0 => β * z 1
    | 1, 1 => -α
    | 1, 3 => β * z 1
    | 1, 4 => 1
    | 2, 5 => 1
    | 3, 0 => 1 + β
    | 3, 3 => β
    | 4, 1 => 1
    | 5, 0 => -β * z 5
    | 5, 2 => 1
    | 5, 3 => -β * z 5
    | 5, 5 => α
    | _, _ => 0

@[simp]
theorem gammaOneJacobianMatrix_apply {F : Type*} [Field F] (a b : F) (z : Fin 6 → F)
    (i j : Fin 6) :
    gammaOneJacobianMatrix a b z i j =
      let α := (a - b) / (z 0 + z 3)
      let β := (a - b) / (z 0 + z 3) ^ 2
      match i.1, j.1 with
      | 0, 0 => -β
      | 0, 3 => 1 - β
      | 1, 0 => β * z 1
      | 1, 1 => -α
      | 1, 3 => β * z 1
      | 1, 4 => 1
      | 2, 5 => 1
      | 3, 0 => 1 + β
      | 3, 3 => β
      | 4, 1 => 1
      | 5, 0 => -β * z 5
      | 5, 2 => 1
      | 5, 3 => -β * z 5
      | 5, 5 => α
      | _, _ => 0 := by
  rw [gammaOneJacobianMatrix]
  rfl

private theorem gammaOneJacobian_preserves_poisson_row0 {F : Type*} [Field F] (a b : F)
    (z : Fin 6 → F) (j : Fin 6) :
    (gammaOneJacobianMatrix a b z * gammaOnePoissonMatrix F * (gammaOneJacobianMatrix a b z)ᵀ) 0 j =
      gammaOnePoissonMatrix F 0 j := by
  fin_cases j <;>
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_six,
      gammaOneJacobianMatrix_apply, gammaOnePoissonMatrix_apply] <;>
    norm_num

private theorem gammaOneJacobian_preserves_poisson_row1 {F : Type*} [Field F] (a b : F)
    (z : Fin 6 → F) (j : Fin 6) :
    (gammaOneJacobianMatrix a b z * gammaOnePoissonMatrix F * (gammaOneJacobianMatrix a b z)ᵀ) 1 j =
      gammaOnePoissonMatrix F 1 j := by
  fin_cases j <;>
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_six,
      gammaOneJacobianMatrix_apply, gammaOnePoissonMatrix_apply] <;>
    norm_num

private theorem gammaOneJacobian_preserves_poisson_row2 {F : Type*} [Field F] (a b : F)
    (z : Fin 6 → F) (j : Fin 6) :
    (gammaOneJacobianMatrix a b z * gammaOnePoissonMatrix F * (gammaOneJacobianMatrix a b z)ᵀ) 2 j =
      gammaOnePoissonMatrix F 2 j := by
  fin_cases j <;>
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_six,
      gammaOneJacobianMatrix_apply, gammaOnePoissonMatrix_apply] <;>
    norm_num

private theorem gammaOneJacobian_preserves_poisson_row3 {F : Type*} [Field F] (a b : F)
    (z : Fin 6 → F) (j : Fin 6) :
    (gammaOneJacobianMatrix a b z * gammaOnePoissonMatrix F * (gammaOneJacobianMatrix a b z)ᵀ) 3 j =
      gammaOnePoissonMatrix F 3 j := by
  fin_cases j <;>
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_six,
      gammaOneJacobianMatrix_apply, gammaOnePoissonMatrix_apply] <;>
    norm_num

private theorem gammaOneJacobian_preserves_poisson_row4 {F : Type*} [Field F] (a b : F)
    (z : Fin 6 → F) (j : Fin 6) :
    (gammaOneJacobianMatrix a b z * gammaOnePoissonMatrix F * (gammaOneJacobianMatrix a b z)ᵀ) 4 j =
      gammaOnePoissonMatrix F 4 j := by
  fin_cases j <;>
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_six,
      gammaOneJacobianMatrix_apply, gammaOnePoissonMatrix_apply] <;>
    norm_num

private theorem gammaOneJacobian_preserves_poisson_row5 {F : Type*} [Field F] (a b : F)
    (z : Fin 6 → F) (j : Fin 6) :
    (gammaOneJacobianMatrix a b z * gammaOnePoissonMatrix F * (gammaOneJacobianMatrix a b z)ᵀ) 5 j =
      gammaOnePoissonMatrix F 5 j := by
  fin_cases j <;>
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_six,
      gammaOneJacobianMatrix_apply, gammaOnePoissonMatrix_apply] <;>
    norm_num

/-- `gammaOneAdlerMap a b` preserves the Poisson matrix `J_Y(z) P J_Y(z)^T = P` for all `z`. -/
theorem gammaOneJacobian_preserves_poisson {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) :
    gammaOneJacobianMatrix a b z * gammaOnePoissonMatrix F * (gammaOneJacobianMatrix a b z)ᵀ =
      gammaOnePoissonMatrix F := by
  ext i j
  fin_cases i
  · exact gammaOneJacobian_preserves_poisson_row0 a b z j
  · exact gammaOneJacobian_preserves_poisson_row1 a b z j
  · exact gammaOneJacobian_preserves_poisson_row2 a b z j
  · exact gammaOneJacobian_preserves_poisson_row3 a b z j
  · exact gammaOneJacobian_preserves_poisson_row4 a b z j
  · exact gammaOneJacobian_preserves_poisson_row5 a b z j

/-- Explicit gradient `\nabla I_2(z) = (0, \chi_2, \chi_1, 0, \psi_2, \psi_1)`. -/
def gammaOneGradI2 {F : Type*} [CommRing F] (z : Fin 6 → F) : Fin 6 → F :=
  fun j ↦ match j.1 with
    | 1 => z 2
    | 2 => z 1
    | 4 => z 5
    | 5 => z 4
    | _ => 0

theorem gammaOneGradI2_def {F : Type*} [CommRing F] (z : Fin 6 → F) :
    gammaOneGradI2 z = ![0, z 2, z 1, 0, z 5, z 4] := by
  ext j
  fin_cases j <;> rfl

/-- Explicit gradient `\nabla I_3(z)`. -/
def gammaOneGradI3 {F : Type*} [CommRing F] (a b : F) (z : Fin 6 → F) : Fin 6 → F :=
  fun j ↦ match j.1 with
    | 0 => z 1 * z 5 + z 4 * z 2
    | 1 => b * z 2 + (z 0 + z 3) * z 5
    | 2 => b * z 1 + (z 0 + z 3) * z 4
    | 3 => z 1 * z 5 + z 4 * z 2
    | 4 => a * z 5 + (z 0 + z 3) * z 2
    | _ => a * z 4 + (z 0 + z 3) * z 1

theorem gammaOneGradI3_def {F : Type*} [CommRing F] (a b : F) (z : Fin 6 → F) :
    gammaOneGradI3 a b z =
      ![z 1 * z 5 + z 4 * z 2,
        b * z 2 + (z 0 + z 3) * z 5,
        b * z 1 + (z 0 + z 3) * z 4,
        z 1 * z 5 + z 4 * z 2,
        a * z 5 + (z 0 + z 3) * z 2,
        a * z 4 + (z 0 + z 3) * z 1] := by
  ext j
  fin_cases j <;> rfl

/-- `I_2` and `I_3` are in involution (`\{I_2, I_3\} = 0`) everywhere. -/
theorem gammaOneGradI2_I3_involution {F : Type*} [CommRing F] (a b : F) (z : Fin 6 → F) :
    ∑ i : Fin 6, ∑ j : Fin 6,
      gammaOnePoissonMatrix F i j * gammaOneGradI2 z i * gammaOneGradI3 a b z j = 0 := by
  simp_rw [mul_assoc]
  rw [sum_gammaOnePoissonMatrix_mul]
  simp only [gammaOneGradI2, gammaOneGradI3]
  norm_num
  ring

/-- The open dense invariant domain `U_{a,b} \subseteq F^6` where `x + y \neq 0` and
`\nabla I_2(z), \nabla I_3(z)` are linearly independent. -/
def gammaOneIntegrableDomain (F : Type*) [Field F] (a b : F) : Set (Fin 6 → F) :=
  {z | z 0 + z 3 ≠ 0 ∧ LinearIndependent F ![gammaOneGradI2 z, gammaOneGradI3 a b z]}

@[simp]
theorem mem_gammaOneIntegrableDomain_iff {F : Type*} [Field F] {a b : F} {z : Fin 6 → F} :
    z ∈ gammaOneIntegrableDomain F a b ↔
      z 0 + z 3 ≠ 0 ∧ LinearIndependent F ![gammaOneGradI2 z, gammaOneGradI3 a b z] := by
  rw [gammaOneIntegrableDomain, Set.mem_ofPred_eq]

/-- `U_{a,b}` is nonempty for all parameters `a, b \in F`, witnessed by `(1, 1, 1, 0, 0, 0)`. -/
theorem gammaOneIntegrableDomain_nonempty (F : Type*) [Field F] (a b : F) :
    (gammaOneIntegrableDomain F a b).Nonempty := by
  refine ⟨![1, 1, 1, 0, 0, 0], ?_, ?_⟩
  · simp
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h4 := congrFun hc 4
    have h1 := congrFun hc 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Finset.sum_apply, Pi.smul_apply, gammaOneGradI2, gammaOneGradI3, Pi.zero_apply,
      smul_eq_mul, mul_one] at h1 h4
    norm_num at h1 h4
    have h0 : c 0 = 0 := by linear_combination h1 - b * h4
    intro k
    fin_cases k
    · exact h0
    · exact h4

/-- Linear independence of two vectors in `F^6` is equivalent to nonvanishing of a `2 \times 2`
minor. -/
theorem linearIndependent_two_fin6_iff {F : Type*} [Field F] (v w : Fin 6 → F) :
    LinearIndependent F ![v, w] ↔ ∃ i j : Fin 6, v i * w j - v j * w i ≠ 0 := by
  constructor
  · intro hli
    by_contra hzero
    push Not at hzero
    rw [Fintype.linearIndependent_iff] at hli
    by_cases hw : w = 0
    · have h01 := hli ![0, 1] (by simp [Fin.sum_univ_two, hw]) 1
      simp at h01
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
      have hlin : ∑ k : Fin 2, (![w j, -v j] k) • (![v, w] k) = 0 := by
        ext i
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        have hminor := sub_eq_zero.mp (hzero i j)
        linear_combination hminor
      have h0 := hli ![w j, -v j] hlin 0
      simp only [Matrix.cons_val_zero] at h0
      exact hj h0
  · rintro ⟨i, j, hminor⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hi := congrFun hc i
    have hj := congrFun hc j
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi hj
    intro k
    fin_cases k
    · have h0 : (v i * w j - v j * w i) * c 0 = 0 := by
        linear_combination w j * hi - w i * hj
      exact (mul_eq_zero.mp h0).resolve_left hminor
    · have h1 : (v i * w j - v j * w i) * c 1 = 0 := by
        linear_combination -v j * hi + v i * hj
      exact (mul_eq_zero.mp h1).resolve_left hminor

/-- `U_{a,b}` is open in `F^6`. -/
theorem isOpen_gammaOneIntegrableDomain {F : Type*} [NontriviallyNormedField F] (a b : F) :
    IsOpen (gammaOneIntegrableDomain F a b) := by
  have heq : gammaOneIntegrableDomain F a b =
      {z : Fin 6 → F | z 0 + z 3 ≠ 0} ∩
        ⋃ (i : Fin 6) (j : Fin 6),
          {z : Fin 6 → F | gammaOneGradI2 z i * gammaOneGradI3 a b z j -
            gammaOneGradI2 z j * gammaOneGradI3 a b z i ≠ 0} := by
    ext z
    simp [linearIndependent_two_fin6_iff]
  rw [heq]
  refine IsOpen.inter ?_ (isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦ ?_)
  · exact isOpen_ne_fun ((continuous_apply 0).add (continuous_apply 3)) continuous_const
  · have hcont : Continuous (fun z : Fin 6 → F ↦
        gammaOneGradI2 z i * gammaOneGradI3 a b z j -
          gammaOneGradI2 z j * gammaOneGradI3 a b z i) := by
      have hg2 : ∀ k : Fin 6, Continuous (fun z : Fin 6 → F ↦ gammaOneGradI2 z k) := by
        intro k
        fin_cases k
        · exact continuous_const
        · exact continuous_apply 2
        · exact continuous_apply 1
        · exact continuous_const
        · exact continuous_apply 5
        · exact continuous_apply 4
      have hg3 : ∀ k : Fin 6, Continuous (fun z : Fin 6 → F ↦ gammaOneGradI3 a b z k) := by
        intro k
        fin_cases k
        · exact ((continuous_apply 1).mul (continuous_apply 5)).add
            ((continuous_apply 4).mul (continuous_apply 2))
        · exact (continuous_const.mul (continuous_apply 2)).add
            (((continuous_apply 0).add (continuous_apply 3)).mul (continuous_apply 5))
        · exact (continuous_const.mul (continuous_apply 1)).add
            (((continuous_apply 0).add (continuous_apply 3)).mul (continuous_apply 4))
        · exact ((continuous_apply 1).mul (continuous_apply 5)).add
            ((continuous_apply 4).mul (continuous_apply 2))
        · exact (continuous_const.mul (continuous_apply 5)).add
            (((continuous_apply 0).add (continuous_apply 3)).mul (continuous_apply 2))
        · exact (continuous_const.mul (continuous_apply 4)).add
            (((continuous_apply 0).add (continuous_apply 3)).mul (continuous_apply 1))
      exact ((hg2 i).mul (hg3 j)).sub ((hg2 j).mul (hg3 i))
    exact isOpen_ne_fun hcont continuous_const

/-- Chain-rule identity `\nabla I_2(z) = \nabla I_2(S_{a,b}(z)) \cdot J_Y(z)`. -/
theorem gammaOneGradI2_chain {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) :
    Matrix.vecMul (gammaOneGradI2 (gammaOneAdlerMap a b z)) (gammaOneJacobianMatrix a b z) =
      gammaOneGradI2 z := by
  ext j
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six, gammaOneGradI2,
      gammaOneAdlerMap_one, gammaOneAdlerMap_two, gammaOneAdlerMap_four, gammaOneAdlerMap_five,
      gammaOneJacobianMatrix_apply] <;>
    ring

/-- Chain-rule identity `\nabla I_3(z) = \nabla I_3(S_{a,b}(z)) \cdot J_Y(z)` for
`z 0 + z 3 \neq 0`. -/
theorem gammaOneGradI3_chain {F : Type*} [Field F] (a b : F) {z : Fin 6 → F}
    (hz : z 0 + z 3 ≠ 0) :
    Matrix.vecMul (gammaOneGradI3 a b (gammaOneAdlerMap a b z)) (gammaOneJacobianMatrix a b z) =
      gammaOneGradI3 a b z := by
  have hz' : z 3 + z 0 ≠ 0 := by rwa [add_comm]
  have hz2 : z 0 * z 3 * 2 + z 0 ^ 2 + z 3 ^ 2 ≠ 0 := by
    have hsq : z 0 * z 3 * 2 + z 0 ^ 2 + z 3 ^ 2 = (z 0 + z 3) ^ 2 := by ring
    rw [hsq]
    exact pow_ne_zero 2 hz
  ext j
  fin_cases j <;>
    (simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_six, gammaOneGradI3,
      gammaOneAdlerMap_zero, gammaOneAdlerMap_one, gammaOneAdlerMap_two,
      gammaOneAdlerMap_three, gammaOneAdlerMap_four, gammaOneAdlerMap_five,
      gammaOneJacobianMatrix_apply]
     norm_num
     field_simp [hz, hz', hz2]
     ring)

/-- `U_{a,b}` is forward-invariant under `gammaOneAdlerMap a b`. -/
theorem gammaOneIntegrableDomain_mapsTo {F : Type*} [Field F] (a b : F) :
    Set.MapsTo (gammaOneAdlerMap (F := F) a b) (gammaOneIntegrableDomain F a b)
      (gammaOneIntegrableDomain F a b) := by
  rintro z ⟨hz0, hli⟩
  refine ⟨mem_gammaOneAdlerDomain_iff.mp
      (gammaOneAdlerMap_mem_domain a b (mem_gammaOneAdlerDomain_iff.mpr hz0)), ?_⟩
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  have hmul : Matrix.vecMul (∑ k : Fin 2, c k • ![gammaOneGradI2 (gammaOneAdlerMap a b z),
      gammaOneGradI3 a b (gammaOneAdlerMap a b z)] k) (gammaOneJacobianMatrix a b z) = 0 := by
    rw [hc, Matrix.zero_vecMul]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_vecMul,
    Matrix.smul_vecMul, gammaOneGradI2_chain, gammaOneGradI3_chain a b hz0] at hmul
  exact hli c (by simpa [Fin.sum_univ_two] using hmul)

/-- First Casimir function `C_1(z) = I_1(z) = x + y`. -/
def gammaOneCasimirC1 {F : Type*} [CommRing F] (z : Fin 6 → F) : F :=
  z 0 + z 3

@[simp]
theorem gammaOneCasimirC1_apply {F : Type*} [CommRing F] (z : Fin 6 → F) :
    gammaOneCasimirC1 z = z 0 + z 3 := by
  rw [gammaOneCasimirC1]

/-- Second Casimir function `C_2(z) = a x + b y + x y (x + y)`. -/
def gammaOneCasimirC2 {F : Type*} [CommRing F] (a b : F) (z : Fin 6 → F) : F :=
  a * z 0 + b * z 3 + z 0 * z 3 * (z 0 + z 3)

@[simp]
theorem gammaOneCasimirC2_apply {F : Type*} [CommRing F] (a b : F) (z : Fin 6 → F) :
    gammaOneCasimirC2 a b z = a * z 0 + b * z 3 + z 0 * z 3 * (z 0 + z 3) := by
  rw [gammaOneCasimirC2]

/-- The seed polynomial `g(x, y) = (a + b) y^2 + 2(b - a) x y - (a + b) x^2` averaged over an
orbit of the involutive Adler map to construct `C_2`. -/
def gammaOneOrbitSeed {F : Type*} [CommRing F] (a b : F) (z : Fin 6 → F) : F :=
  (a + b) * z 3 ^ 2 + 2 * (b - a) * z 0 * z 3 - (a + b) * z 0 ^ 2

@[simp]
theorem gammaOneOrbitSeed_apply {F : Type*} [CommRing F] (a b : F) (z : Fin 6 → F) :
    gammaOneOrbitSeed a b z =
      (a + b) * z 3 ^ 2 + 2 * (b - a) * z 0 * z 3 - (a + b) * z 0 ^ 2 := by
  rw [gammaOneOrbitSeed]

/-- Orbit-averaging identity from `arXiv:2012.15121v1` (Section 4): averaging `gammaOneOrbitSeed`
over the 2-point orbit `\{z, S_{a,b}(z)\}` relates the orbit sum to `C_2(z)` and `C_1(z)`. -/
theorem gammaOneCasimirC2_orbit_average {F : Type*} [Field F] (a b : F) {z : Fin 6 → F}
    (hz : z 0 + z 3 ≠ 0) :
    gammaOneOrbitSeed a b z + gammaOneOrbitSeed a b (gammaOneAdlerMap a b z) =
      -4 * (a - b) * gammaOneCasimirC2 a b z / gammaOneCasimirC1 z +
        2 * (a - b) ^ 3 / gammaOneCasimirC1 z ^ 2 := by
  simp only [gammaOneOrbitSeed_apply, gammaOneCasimirC1_apply, gammaOneCasimirC2_apply,
    gammaOneAdlerMap_zero, gammaOneAdlerMap_three]
  field_simp [hz]
  ring

/-- Explicit recovery of the Casimir `C_2(z)` from `C_1(z)` and the 2-point orbit average of
`gammaOneOrbitSeed` when `a \neq b` in characteristic zero. -/
theorem gammaOneCasimirC2_eq_of_orbit_average {F : Type*} [Field F] [CharZero F] {a b : F}
    (hab : a ≠ b) {z : Fin 6 → F} (hz : z 0 + z 3 ≠ 0) :
    gammaOneCasimirC2 a b z =
      ((a - b) ^ 2 / (2 * gammaOneCasimirC1 z)) -
        (gammaOneCasimirC1 z / (4 * (a - b))) *
          (gammaOneOrbitSeed a b z + gammaOneOrbitSeed a b (gammaOneAdlerMap a b z)) := by
  have hab0 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h4 : (4 : F) ≠ 0 := by norm_num
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  rw [gammaOneCasimirC2_orbit_average a b hz]
  simp only [gammaOneCasimirC1_apply]
  field_simp [hz, hab0, h4, h2]
  ring

/-- `C_1(z) = x + y` is invariant under `gammaOneAdlerMap a b`. -/
theorem gammaOneCasimirC1_invariant {F : Type*} [Field F] (a b : F) (z : Fin 6 → F) :
    gammaOneCasimirC1 (gammaOneAdlerMap a b z) = gammaOneCasimirC1 z := by
  simp only [gammaOneCasimirC1_apply, gammaOneAdlerMap_zero, gammaOneAdlerMap_three]
  ring

/-- `C_2(z) = a x + b y + x y (x + y)` is invariant under `gammaOneAdlerMap a b` wherever
`z 0 + z 3 \neq 0`. -/
theorem gammaOneCasimirC2_invariant {F : Type*} [Field F] (a b : F) {z : Fin 6 → F}
    (hz : z 0 + z 3 ≠ 0) :
    gammaOneCasimirC2 a b (gammaOneAdlerMap a b z) = gammaOneCasimirC2 a b z := by
  simp only [gammaOneCasimirC2_apply, gammaOneAdlerMap_zero, gammaOneAdlerMap_three]
  field_simp [hz]
  ring

theorem gammaOneCasimirC1_grad_null {F : Type*} [CommRing F] (_z : Fin 6 → F) :
    Matrix.vecMul ![1, 0, 0, 1, 0, 0] (gammaOnePoissonMatrix F) = 0 := by
  rw [vecMul_gammaOnePoissonMatrix]
  ext j
  fin_cases j <;> simp

theorem gammaOneCasimirC2_grad_null {F : Type*} [CommRing F] (a b : F) (z : Fin 6 → F) :
    Matrix.vecMul
        ![a + 2 * z 0 * z 3 + z 3 ^ 2, 0, 0, b + z 0 ^ 2 + 2 * z 0 * z 3, 0, 0]
        (gammaOnePoissonMatrix F) = 0 := by
  rw [vecMul_gammaOnePoissonMatrix]
  ext j
  fin_cases j <;> simp

/-! ### Fréchet derivatives of `gammaOneAdlerMap`, `I_2`, `I_3`, `C_1`, `C_2` -/

/-- Coordinate projection `z \mapsto z_i` as a continuous `F`-linear map
`(Fin d \to F) \toL[F] F`. -/
noncomputable def coordProj {F : Type*} [NontriviallyNormedField F] {d : ℕ} (i : Fin d) :
    (Fin d → F) →L[F] F :=
  ContinuousLinearMap.proj (R := F) (φ := fun _ : Fin d ↦ F) i

/-- Continuous `F`-linear functional `v \mapsto \sum_j c_j v_j` on `Fin d \to F`. -/
noncomputable def coordLinearForm {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    (c : Fin d → F) : (Fin d → F) →L[F] F :=
  ∑ j : Fin d, c j • coordProj j

@[simp]
theorem coordLinearForm_apply {F : Type*} [NontriviallyNormedField F] {d : ℕ} (c v : Fin d → F) :
    coordLinearForm c v = ∑ j : Fin d, c j * v j := by
  simp [coordLinearForm, coordProj, smul_eq_mul]

private theorem coordLinearForm_apply_single {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    (c : Fin d → F) (j : Fin d) :
    coordLinearForm c (Pi.single j 1) = c j := by
  rw [coordLinearForm_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem hasFDerivAt_coordProj {F : Type*} [NontriviallyNormedField F] {d : ℕ}
    (i : Fin d) (z : Fin d → F) :
    HasFDerivAt (fun w : Fin d → F ↦ w i) (coordProj i) z :=
  (coordProj (F := F) i).hasFDerivAt

private theorem hasFDerivAt_inv_sum03 {F : Type*} [NontriviallyNormedField F]
    {z : Fin 6 → F} (hz : z 0 + z 3 ≠ 0) :
    HasFDerivAt (fun w : Fin 6 → F ↦ (w 0 + w 3)⁻¹)
      (-((z 0 + z 3) ^ 2)⁻¹ • (coordProj (F := F) (0 : Fin 6) + coordProj (F := F) (3 : Fin 6)))
      z := by
  have hsum : HasFDerivAt (fun w : Fin 6 → F ↦ w 0 + w 3)
      (coordProj (F := F) (0 : Fin 6) + coordProj (F := F) (3 : Fin 6)) z :=
    (hasFDerivAt_coordProj (0 : Fin 6) z).add (hasFDerivAt_coordProj (3 : Fin 6) z)
  have hinv := (hasFDerivAt_inv hz).comp z hsum
  have hlin : (ContinuousLinearMap.toSpanSingleton F (-((z 0 + z 3) ^ 2)⁻¹)).comp
      (coordProj (F := F) (0 : Fin 6) + coordProj (F := F) (3 : Fin 6)) =
      -((z 0 + z 3) ^ 2)⁻¹ • (coordProj (F := F) (0 : Fin 6) + coordProj (F := F) (3 : Fin 6)) := by
    ext v
    simp [smul_eq_mul, mul_comm]
  rwa [hlin] at hinv

private theorem coordLinearForm_gammaOneJacobianMatrix_row {F : Type*} [NontriviallyNormedField F]
    (a b : F) (z : Fin 6 → F) (i : Fin 6) :
    coordLinearForm (gammaOneJacobianMatrix a b z i) =
      let hα := -((a - b) / (z 0 + z 3) ^ 2) •
        (coordProj (F := F) (0 : Fin 6) + coordProj (F := F) (3 : Fin 6))
      match i.1 with
      | 0 => coordProj (F := F) (3 : Fin 6) + hα
      | 1 => coordProj (F := F) (4 : Fin 6) -
          (((a - b) / (z 0 + z 3)) • coordProj (F := F) (1 : Fin 6) + z 1 • hα)
      | 2 => coordProj (F := F) (5 : Fin 6)
      | 3 => coordProj (F := F) (0 : Fin 6) - hα
      | 4 => coordProj (F := F) (1 : Fin 6)
      | _ => coordProj (F := F) (2 : Fin 6) +
          (((a - b) / (z 0 + z 3)) • coordProj (F := F) (5 : Fin 6) + z 5 • hα) := by
  ext v
  fin_cases i <;>
    simp [coordLinearForm_apply, coordProj, Fin.sum_univ_six,
      gammaOneJacobianMatrix_apply, smul_eq_mul] <;>
    ring

/-- Fréchet derivative of `gammaOneAdlerMap a b` at any `z` with `z 0 + z 3 \neq 0`. -/
theorem hasFDerivAt_gammaOneAdlerMap {F : Type*} [NontriviallyNormedField F] (a b : F)
    {z : Fin 6 → F} (hz : z 0 + z 3 ≠ 0) :
    HasFDerivAt (gammaOneAdlerMap a b)
      (ContinuousLinearMap.pi fun i ↦ coordLinearForm (gammaOneJacobianMatrix a b z i)) z := by
  rw [hasFDerivAt_pi]
  have hα : HasFDerivAt (fun w : Fin 6 → F ↦ (a - b) / (w 0 + w 3))
      (-((a - b) / (z 0 + z 3) ^ 2) •
        (coordProj (F := F) (0 : Fin 6) + coordProj (F := F) (3 : Fin 6))) z := by
    have hmul := (hasFDerivAt_inv_sum03 hz).const_mul (a - b)
    have hfn : (fun w : Fin 6 → F ↦ (a - b) * (w 0 + w 3)⁻¹) =
        (fun w : Fin 6 → F ↦ (a - b) / (w 0 + w 3)) := by
      ext w; rw [div_eq_mul_inv]
    have hlin : (a - b) • (-((z 0 + z 3) ^ 2)⁻¹ •
          (coordProj (F := F) (0 : Fin 6) + coordProj (F := F) (3 : Fin 6))) =
        -((a - b) / (z 0 + z 3) ^ 2) •
          (coordProj (F := F) (0 : Fin 6) + coordProj (F := F) (3 : Fin 6)) := by
      ext v; simp [smul_eq_mul, div_eq_mul_inv]; ring
    rw [hfn, hlin] at hmul
    exact hmul
  intro i
  rw [coordLinearForm_gammaOneJacobianMatrix_row]
  fin_cases i
  · have hfn : (fun x ↦ gammaOneAdlerMap a b x ⟨0, by decide⟩) =
        (fun x ↦ x 3 + (a - b) / (x 0 + x 3)) :=
      funext fun x ↦ gammaOneAdlerMap_zero a b x
    rw [hfn]; exact (hasFDerivAt_coordProj 3 z).add hα
  · have hfn : (fun x ↦ gammaOneAdlerMap a b x ⟨1, by decide⟩) =
        (fun x ↦ x 4 - ((a - b) / (x 0 + x 3)) * x 1) :=
      funext fun x ↦ gammaOneAdlerMap_one a b x
    rw [hfn]; exact (hasFDerivAt_coordProj 4 z).sub (hα.mul (hasFDerivAt_coordProj 1 z))
  · have hfn : (fun x ↦ gammaOneAdlerMap a b x ⟨2, by decide⟩) = (fun x ↦ x 5) :=
      funext fun x ↦ gammaOneAdlerMap_two a b x
    rw [hfn]; exact hasFDerivAt_coordProj 5 z
  · have hfn : (fun x ↦ gammaOneAdlerMap a b x ⟨3, by decide⟩) =
        (fun x ↦ x 0 - (a - b) / (x 0 + x 3)) :=
      funext fun x ↦ gammaOneAdlerMap_three a b x
    rw [hfn]; exact (hasFDerivAt_coordProj 0 z).sub hα
  · have hfn : (fun x ↦ gammaOneAdlerMap a b x ⟨4, by decide⟩) = (fun x ↦ x 1) :=
      funext fun x ↦ gammaOneAdlerMap_four a b x
    rw [hfn]; exact hasFDerivAt_coordProj 1 z
  · have hfn : (fun x ↦ gammaOneAdlerMap a b x ⟨5, by decide⟩) =
        (fun x ↦ x 2 + ((a - b) / (x 0 + x 3)) * x 5) :=
      funext fun x ↦ gammaOneAdlerMap_five a b x
    rw [hfn]; exact (hasFDerivAt_coordProj 2 z).add (hα.mul (hasFDerivAt_coordProj 5 z))

theorem coordJacobian_gammaOneAdlerMap {F : Type*} [NontriviallyNormedField F] (a b : F)
    {z : Fin 6 → F} (hz : z 0 + z 3 ≠ 0) :
    coordJacobian (gammaOneAdlerMap a b) z = gammaOneJacobianMatrix a b z := by
  ext i j
  have hf := (hasFDerivAt_pi.mp (hasFDerivAt_gammaOneAdlerMap a b hz) i).fderiv
  rw [coordJacobian_apply, coordPartialDeriv_def, hf, coordLinearForm_apply_single]

theorem hasFDerivAt_gammaOneI2 {F : Type*} [NontriviallyNormedField F] (z : Fin 6 → F) :
    HasFDerivAt gammaOneI2 (coordLinearForm (gammaOneGradI2 z)) z := by
  have h12 := (hasFDerivAt_coordProj 1 z).mul (hasFDerivAt_coordProj 2 z)
  have h45 := (hasFDerivAt_coordProj 4 z).mul (hasFDerivAt_coordProj 5 z)
  have hform : coordLinearForm (gammaOneGradI2 z) =
      z 1 • coordProj 2 + z 2 • coordProj 1 + (z 4 • coordProj 5 + z 5 • coordProj 4) := by
    ext v
    simp [coordLinearForm_apply, coordProj, Fin.sum_univ_six, gammaOneGradI2]
    ring
  rw [hform]
  convert h12.add h45 using 1
  ext w
  simp [gammaOneI2_apply]

theorem coordGradient_gammaOneI2 {F : Type*} [NontriviallyNormedField F] (z : Fin 6 → F) :
    coordGradient gammaOneI2 z = gammaOneGradI2 z := by
  ext j
  rw [coordGradient_apply, coordPartialDeriv_def, (hasFDerivAt_gammaOneI2 z).fderiv,
    coordLinearForm_apply_single]

theorem hasFDerivAt_gammaOneI3 {F : Type*} [NontriviallyNormedField F] (a b : F) (z : Fin 6 → F) :
    HasFDerivAt (gammaOneI3 a b) (coordLinearForm (gammaOneGradI3 a b z)) z := by
  have h1 := ((hasFDerivAt_coordProj 1 z).mul (hasFDerivAt_coordProj 2 z)).const_mul b
  have h2 := ((hasFDerivAt_coordProj 4 z).mul (hasFDerivAt_coordProj 5 z)).const_mul a
  have h3 := ((hasFDerivAt_coordProj 0 z).add (hasFDerivAt_coordProj 3 z)).mul
    (((hasFDerivAt_coordProj 1 z).mul (hasFDerivAt_coordProj 5 z)).add
      ((hasFDerivAt_coordProj 4 z).mul (hasFDerivAt_coordProj 2 z)))
  have hform : coordLinearForm (gammaOneGradI3 a b z) =
      b • (z 1 • coordProj 2 + z 2 • coordProj 1) +
        a • (z 4 • coordProj 5 + z 5 • coordProj 4) +
        ((z 0 + z 3) •
            (z 1 • coordProj 5 + z 5 • coordProj 1 + (z 4 • coordProj 2 + z 2 • coordProj 4)) +
          (z 1 * z 5 + z 4 * z 2) • (coordProj 0 + coordProj 3)) := by
    ext v
    simp [coordLinearForm_apply, coordProj, Fin.sum_univ_six, gammaOneGradI3]
    ring
  rw [hform]
  convert (h1.add h2).add h3 using 1
  ext w
  simp [gammaOneI3_apply]

theorem coordGradient_gammaOneI3 {F : Type*} [NontriviallyNormedField F] (a b : F) (z : Fin 6 → F) :
    coordGradient (gammaOneI3 a b) z = gammaOneGradI3 a b z := by
  ext j
  rw [coordGradient_apply, coordPartialDeriv_def, (hasFDerivAt_gammaOneI3 a b z).fderiv,
    coordLinearForm_apply_single]

theorem hasFDerivAt_gammaOneCasimirC1 {F : Type*} [NontriviallyNormedField F] (z : Fin 6 → F) :
    HasFDerivAt gammaOneCasimirC1 (coordProj (0 : Fin 6) + coordProj (3 : Fin 6)) z :=
  (hasFDerivAt_coordProj (0 : Fin 6) z).add (hasFDerivAt_coordProj (3 : Fin 6) z)

theorem coordGradient_gammaOneCasimirC1 {F : Type*} [NontriviallyNormedField F] (z : Fin 6 → F) :
    coordGradient gammaOneCasimirC1 z = ![1, 0, 0, 1, 0, 0] := by
  have hf := (hasFDerivAt_gammaOneCasimirC1 (F := F) z).fderiv
  ext j
  fin_cases j <;>
    simp [coordPartialDeriv_def, hf, coordProj]

theorem hasFDerivAt_gammaOneCasimirC2 {F : Type*} [NontriviallyNormedField F] (a b : F)
    (z : Fin 6 → F) :
    HasFDerivAt (gammaOneCasimirC2 a b)
      (coordLinearForm
        ![a + 2 * z 0 * z 3 + z 3 ^ 2, 0, 0, b + z 0 ^ 2 + 2 * z 0 * z 3, 0, 0]) z := by
  have h1 := (hasFDerivAt_coordProj 0 z).const_mul a
  have h2 := (hasFDerivAt_coordProj 3 z).const_mul b
  have h3 := ((hasFDerivAt_coordProj 0 z).mul (hasFDerivAt_coordProj 3 z)).mul
    ((hasFDerivAt_coordProj 0 z).add (hasFDerivAt_coordProj 3 z))
  suffices h : coordLinearForm
      ![a + 2 * z 0 * z 3 + z 3 ^ 2, 0, 0, b + z 0 ^ 2 + 2 * z 0 * z 3, 0, 0] =
      a • coordProj 0 + b • coordProj 3 +
        ((z 0 * z 3) • (coordProj 0 + coordProj 3) +
          (z 0 + z 3) • (z 0 • coordProj 3 + z 3 • coordProj 0)) by
    rw [h]
    exact (h1.add h2).add h3
  ext v
  simp [coordLinearForm_apply, coordProj, Fin.sum_univ_six]
  ring

theorem coordGradient_gammaOneCasimirC2 {F : Type*} [NontriviallyNormedField F] (a b : F)
    (z : Fin 6 → F) :
    coordGradient (gammaOneCasimirC2 a b) z =
      ![a + 2 * z 0 * z 3 + z 3 ^ 2, 0, 0, b + z 0 ^ 2 + 2 * z 0 * z 3, 0, 0] := by
  ext j
  rw [coordGradient_apply, coordPartialDeriv_def, (hasFDerivAt_gammaOneCasimirC2 a b z).fderiv,
    coordLinearForm_apply_single]

/-- For any function `f : F^6 \to F`, the Casimir brackets `\{C_1, f\}` and `\{C_2, f\}` vanish
identically. -/
theorem gammaOneCasimir_poisson_zero {F : Type*} [NontriviallyNormedField F] (a b : F)
    (f : (Fin 6 → F) → F) (z : Fin 6 → F) :
    poissonBracket (fun _ ↦ gammaOnePoissonMatrix F) gammaOneCasimirC1 f z = 0 ∧
      poissonBracket (fun _ ↦ gammaOnePoissonMatrix F) (gammaOneCasimirC2 a b) f z = 0 :=
  ⟨casimir_poissonBracket_eq_zero
      (by rw [coordGradient_gammaOneCasimirC1]; exact gammaOneCasimirC1_grad_null z) f,
   casimir_poissonBracket_eq_zero
      (by rw [coordGradient_gammaOneCasimirC2]; exact gammaOneCasimirC2_grad_null a b z) f⟩

/-- All Casimir--invariant brackets `\{C_r, I_k\} = 0` vanish identically. -/
theorem gammaOneCasimir_invariant_involution {F : Type*} [NontriviallyNormedField F] (a b : F)
    (r k : Fin 2) (z : Fin 6 → F) :
    poissonBracket (fun _ ↦ gammaOnePoissonMatrix F)
      (![gammaOneCasimirC1, gammaOneCasimirC2 a b] r) (![gammaOneI2, gammaOneI3 a b] k) z = 0 := by
  fin_cases r
  · exact (gammaOneCasimir_poisson_zero a b (![gammaOneI2, gammaOneI3 a b] k) z).1
  · exact (gammaOneCasimir_poisson_zero a b (![gammaOneI2, gammaOneI3 a b] k) z).2

/-- Main integrability witness (Section 4 of `arXiv:2012.15121v1`): the 6-dimensional
commutative map `S_{a,b}` over `\Gamma(1)` is completely integrable in the Liouville sense
(`N = 2` invariants `I_2, I_3` in involution and `M = 2` Casimir invariants `C_1, C_2`). -/
noncomputable def gammaOneAdlerMap_liouville_integrable (F : Type*) [NontriviallyNormedField F]
    (a b : F) :
    IsLiouvilleIntegrableOn 2 2 (gammaOneAdlerMap (F := F) a b)
      (gammaOneIntegrableDomain F a b) where
  isOpen_domain := isOpen_gammaOneIntegrableDomain a b
  nonempty_domain := gammaOneIntegrableDomain_nonempty F a b
  mapsTo_domain := gammaOneIntegrableDomain_mapsTo a b
  differentiable_map z hz :=
    (hasFDerivAt_gammaOneAdlerMap a b hz.1).differentiableAt.differentiableWithinAt
  poissonMatrix _ := gammaOnePoissonMatrix F
  poisson_skew _ _ := gammaOnePoissonMatrix_skew F
  poisson_jacobi z _ i j k := by
    simp [coordPartialDeriv_def]
  poisson_rank _ _ := gammaOnePoissonMatrix_rank F
  poisson_invariant z hz := by
    rw [coordJacobian_gammaOneAdlerMap a b hz.1]
    exact gammaOneJacobian_preserves_poisson a b z
  invariants := ![gammaOneI2, gammaOneI3 a b]
  invariants_diff k := by
    fin_cases k
    · exact fun z _ ↦ (hasFDerivAt_gammaOneI2 z).differentiableAt.differentiableWithinAt
    · exact fun z _ ↦ (hasFDerivAt_gammaOneI3 a b z).differentiableAt.differentiableWithinAt
  invariants_inv k := by
    fin_cases k
    · intro z _
      change gammaOneI2 (gammaOneAdlerMap a b z) = gammaOneI2 z
      simp only [gammaOneI2_apply, gammaOneAdlerMap_one, gammaOneAdlerMap_two,
        gammaOneAdlerMap_four, gammaOneAdlerMap_five]
      ring
    · intro z hz
      have hz0 : z 0 + z 3 ≠ 0 := hz.1
      change gammaOneI3 a b (gammaOneAdlerMap a b z) = gammaOneI3 a b z
      simp only [gammaOneI3_apply, gammaOneAdlerMap_zero, gammaOneAdlerMap_one,
        gammaOneAdlerMap_two, gammaOneAdlerMap_three, gammaOneAdlerMap_four, gammaOneAdlerMap_five]
      field_simp [hz0]
      ring
  invariants_indep z hz := by
    have hrew : (fun k : Fin 2 ↦ coordGradient (![gammaOneI2, gammaOneI3 a b] k) z) =
        ![gammaOneGradI2 z, gammaOneGradI3 a b z] := by
      ext k j
      fin_cases k
      · exact congrFun (coordGradient_gammaOneI2 z) j
      · exact congrFun (coordGradient_gammaOneI3 a b z) j
    rw [hrew]
    exact hz.2
  invariants_involution k l z _ := by
    simp only [poissonBracket_def, ← coordGradient_apply]
    have h0 : (![gammaOneI2, gammaOneI3 a b] : Fin 2 → (Fin 6 → F) → F) 0 = gammaOneI2 := rfl
    have h1 : (![gammaOneI2, gammaOneI3 a b] : Fin 2 → (Fin 6 → F) → F) 1 = gammaOneI3 a b := rfl
    fin_cases k <;> fin_cases l <;>
      dsimp only [Fin.zero_eta, Fin.mk_one] <;>
      simp only [h0, h1]
    · simp_rw [mul_assoc]
      rw [coordGradient_gammaOneI2,
        sum_gammaOnePoissonMatrix_mul (fun i j ↦ gammaOneGradI2 z i * gammaOneGradI2 z j)]
      simp only [gammaOneGradI2]
      norm_num
      ring
    · rw [coordGradient_gammaOneI2, coordGradient_gammaOneI3]
      exact gammaOneGradI2_I3_involution a b z
    · simp_rw [mul_assoc]
      rw [coordGradient_gammaOneI2, coordGradient_gammaOneI3,
        sum_gammaOnePoissonMatrix_mul (fun i j ↦ gammaOneGradI3 a b z i * gammaOneGradI2 z j)]
      simp only [gammaOneGradI2, gammaOneGradI3]
      norm_num
      ring
    · simp_rw [mul_assoc]
      rw [coordGradient_gammaOneI3,
        sum_gammaOnePoissonMatrix_mul (fun i j ↦ gammaOneGradI3 a b z i * gammaOneGradI3 a b z j)]
      simp only [gammaOneGradI3]
      norm_num
      ring
  casimirs := ![gammaOneCasimirC1, gammaOneCasimirC2 a b]
  casimirs_diff r := by
    fin_cases r
    · exact fun z _ ↦ (hasFDerivAt_gammaOneCasimirC1 z).differentiableAt.differentiableWithinAt
    · exact fun z _ ↦ (hasFDerivAt_gammaOneCasimirC2 a b z).differentiableAt.differentiableWithinAt
  casimirs_inv r := by
    fin_cases r
    · intro z _
      exact gammaOneCasimirC1_invariant a b z
    · intro z hz
      exact gammaOneCasimirC2_invariant a b hz.1
  casimirs_null r z _ := by
    fin_cases r
    · change coordGradient gammaOneCasimirC1 z ᵥ* gammaOnePoissonMatrix F = 0
      rw [coordGradient_gammaOneCasimirC1]
      exact gammaOneCasimirC1_grad_null z
    · change coordGradient (gammaOneCasimirC2 a b) z ᵥ* gammaOnePoissonMatrix F = 0
      rw [coordGradient_gammaOneCasimirC2]
      exact gammaOneCasimirC2_grad_null a b z

end LiouvilleIntegrability

end Papers.arxiv_2012_15121
