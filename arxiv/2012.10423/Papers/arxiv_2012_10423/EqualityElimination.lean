module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad and Gionata Cimini,
   "Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems",
   arXiv:2012.10423 (v1), https://arxiv.org/abs/2012.10423v1. Original paper copyright (c) 2020
   Alberto Bemporad and Gionata Cimini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR
public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Variable Elimination for Equality-Constrained Least-Squares Problems

This module formalizes the algebraic and spectral foundations of equality-constraint variable
elimination for parametric constrained least-squares (pCLS) problems from Sections 2 and 2.1 of
Alberto Bemporad and Gionata Cimini, *"Reduction of the Number of Variables in Parametric
Constrained Least-Squares Problems"*, arXiv:2012.10423v1:

1. **Constrained least-squares formulation (`pclsCost`, `IsPCLSFeasible`, `IsPCLSOpt`,
   `IsReducedCLSOpt`)**:
   the half-squared Euclidean residual objective $\frac{1}{2}\|A z - b\|_2^2$, linear equality and
   componentwise inequality feasibility $C z = e,\ G z \le g$, and constrained optimality before
   and after equality elimination.
2. **QR equality elimination (`sBar`, `zBar`, `zOfS`)**:
   orthogonal-triangular decomposition $C^\top = [Q_1\ Q_2]\begin{bmatrix}R_1 \\ 0\end{bmatrix}$
   under $\mathrm{rank}(C) = n_e \le \ell$, null-space kernel characterization $C z = e \iff
   \exists s,\ z = Q_2 s + \bar z$, and exact equivalence between the equality-constrained CLS
   problem and the equality-free reduced CLS problem in $s \in \mathbb{R}^{\ell - n_e}$.
3. **Minimum-norm characterization and spectral conditioning (`genCond`)**:
   identity $\bar z = C^\top (C C^\top)^{-1} e = C^+ e$, unique minimum-Euclidean-norm optimality of
   $\bar z$ over $\{z \mid C z = e\}$, basis-invariance characterization
   $Y(C Y)^{-1} = C^\top (C C^\top)^{-1}$, exact conditioning identities
   $\kappa(C Q_1) = \kappa(R_1) = \kappa(C)$ with $\|C\| = \|R_1\|$ and $\|C^+\| = \|R_1^{-1}\|$,
   orthonormal-basis invariance $\kappa(C Y) = \kappa(C)$ together with a non-orthogonal
   counterexample, $\kappa(M^\top M) = \kappa(M)^2$, and full-column-rank subspace conditioning
   $\kappa(M Q_2) \le \kappa(M)$ applied to both $A Q_2$ and $G Q_2$.

## Main declarations

- `pclsCost`, `IsPCLSFeasible`, `IsPCLSOpt`, `IsReducedCLSOpt`: CLS objective, feasibility
  predicate, and full/reduced optimality predicates.
- `exists_qr_eq_elim`, `sBar`, `zBar`, `zOfS`, `mulVec_eq_iff_exists_zOfS`,
  `isPCLSFeasible_zOfS_iff`, `pclsCost_zOfS`, `isPCLSOpt_zOfS_iff`: QR variable elimination
  and reduced CLS equivalence.
- `zBar_eq_transpose_mul_inv`, `zBar_eq_weightedMinNormSol`, `zBar_eq_pinv_mulVec`,
  `existsUnique_min_norm_zBar`, `genCond`, `mul_inv_eq_transpose_mul_inv_iff`,
  `genCond_mul_qOne_eq`, `genCond_mul_isUnitaryCols_le`,
  `genCond_mul_eq_of_isUnitaryCols_range_eq`,
  `exists_counterexample_nonorthogonal_basis_genCond_lt`, `genCond_transpose_mul_self`:
  minimum-norm property, orthogonal-basis invariance, and spectral conditioning bounds.

## Source correspondence

- `arXiv:2012.10423v1`, Section 2 (`\label{sec:problemFormulation}`):
  - `\label{eq:pCLS}`, `\label{eq:pCLS-cost}`, `\label{eq:pCLS-eq}`, `\label{eq:pCLS-ineq}`:
    `pclsCost`, `IsPCLSFeasible`, `IsPCLSOpt`.
- `arXiv:2012.10423v1`, Section 2.1 (`\label{sec:var_elim}`):
  - `\label{eq:QR-fact-C}`, `\label{eq:s_bar}`, `\label{eq:z_of_s}`, `\label{eq:z_of_s-a}`,
    `\label{eq:z_of_b}`, `\label{eq:pCLS-r}`, `\label{eq:pCLS-cost-r}`, `\label{eq:pCLS-ineq-r}`:
    `exists_qr_eq_elim`, `sBar`, `zBar`, `zOfS`, `mulVec_zBar`,
    `mulVec_eq_iff_exists_zOfS`, `isPCLSFeasible_zOfS_iff`, `pclsCost_zOfS`,
    `IsReducedCLSOpt`, `isPCLSOpt_zOfS_iff`.
  - `\label{prop:qrprop}`, `\label{eq:min-norm}`:
    `zBar_eq_transpose_mul_inv`, `zBar_eq_weightedMinNormSol`, `zBar_eq_pinv_mulVec`,
    `isLeast_norm_sq_zBar`, `existsUnique_min_norm_zBar`.
  - Conditioning discussion (Section 2.1, L281 and items `i)`–`iii)`):
    `genCond`, `genCond_eq_l2CondNumber`, `mul_inv_eq_transpose_mul_inv_iff`,
    `l2_opNorm_eq_of_qr`, `l2_opNorm_pinv_eq_of_qr`, `genCond_mul_qOne_eq`,
    `genCond_mul_isUnitaryCols_le`, `genCond_cost_and_ineq_le`,
    `genCond_mul_eq_of_isUnitaryCols_range_eq`,
    `exists_counterexample_nonorthogonal_basis_genCond_lt`, `genCond_transpose_mul_self`.

## Formalization Notes

1. **Range-space typo (`\Ima(C)` vs `\Ima(C')`) and non-orthogonal basis conditioning claim
   (Section 2.1, L281)**: the text describes `Y` as a basis for `\Ima(C)` (living in `\rr^{n_e}`)
   rather than `\Ima(C') = (\ker C)^\perp \subseteq \rr^\ell`, and states that satisfying
   Proposition `prop:qrprop` makes `\kappa(CY)` independent of the basis `Y`. While
   `\kappa(CY) = \kappa(C)` holds for every orthonormal basis `Y` of `\Ima(C')`, non-orthogonal
   choices satisfying `Y (CY)^{-1} = C' (C C')^{-1}` such as `Y = C' (C C')^{-1}` satisfy
   `\kappa(CY) = 1 < \kappa(C)` whenever `\kappa(C) > 1`
   (`exists_counterexample_nonorthogonal_basis_genCond_lt`).
-/

@[expose] public section

namespace Papers.arxiv_2012_10423

open Matrix

/-! ### 1. Parametric Constrained Least-Squares Problem (`eq:pCLS`) -/

section PCLSDefs

variable {n_c n_e n_i ell : ℕ}

/-- Half-squared Euclidean least-squares cost $\frac{1}{2}\|A z - b\|_2^2$ for
$A \in \mathbb{R}^{n_c \times \ell}$, $b \in \mathbb{R}^{n_c}$, and $z \in \mathbb{R}^\ell$. -/
noncomputable def pclsCost (A : Matrix (Fin n_c) (Fin ell) ℝ) (b : Fin n_c → ℝ)
    (z : Fin ell → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ z - b)‖ ^ 2

/-- Definitional formula for `pclsCost`. -/
theorem pclsCost_def (A : Matrix (Fin n_c) (Fin ell) ℝ) (b : Fin n_c → ℝ) (z : Fin ell → ℝ) :
    pclsCost A b z = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (A *ᵥ z - b)‖ ^ 2 := rfl

@[simp, grind =]
theorem pclsCost_zero_vec (A : Matrix (Fin n_c) (Fin ell) ℝ) (b : Fin n_c → ℝ) :
    pclsCost A b 0 = (1 / 2 : ℝ) * ‖WithLp.toLp 2 b‖ ^ 2 := by
  simp [pclsCost_def]

/-- `pclsCost` is everywhere nonnegative. -/
theorem pclsCost_nonneg (A : Matrix (Fin n_c) (Fin ell) ℝ) (b : Fin n_c → ℝ) (z : Fin ell → ℝ) :
    0 ≤ pclsCost A b z := by
  rw [pclsCost_def]
  positivity

/-- Feasibility predicate $C z = e \land G z \le g$ for a constrained least-squares problem with
equality matrix $C \in \mathbb{R}^{n_e \times \ell}$ and inequality matrix
$G \in \mathbb{R}^{n_i \times \ell}$. -/
def IsPCLSFeasible (C : Matrix (Fin n_e) (Fin ell) ℝ) (e : Fin n_e → ℝ)
    (G : Matrix (Fin n_i) (Fin ell) ℝ) (g : Fin n_i → ℝ) (z : Fin ell → ℝ) : Prop :=
  C *ᵥ z = e ∧ ∀ i : Fin n_i, (G *ᵥ z) i ≤ g i

/-- Definitional unfolding of `IsPCLSFeasible`. -/
theorem isPCLSFeasible_def (C : Matrix (Fin n_e) (Fin ell) ℝ) (e : Fin n_e → ℝ)
    (G : Matrix (Fin n_i) (Fin ell) ℝ) (g : Fin n_i → ℝ) (z : Fin ell → ℝ) :
    IsPCLSFeasible C e G g z ↔ C *ᵥ z = e ∧ ∀ i : Fin n_i, (G *ᵥ z) i ≤ g i := Iff.rfl

@[simp, grind =]
theorem isPCLSFeasible_iff {C : Matrix (Fin n_e) (Fin ell) ℝ} {e : Fin n_e → ℝ}
    {G : Matrix (Fin n_i) (Fin ell) ℝ} {g : Fin n_i → ℝ} {z : Fin ell → ℝ} :
    IsPCLSFeasible C e G g z ↔ C *ᵥ z = e ∧ ∀ i : Fin n_i, (G *ᵥ z) i ≤ g i := Iff.rfl

/-- Optimality predicate for the constrained least-squares problem: $z$ is feasible and achieves a
cost `pclsCost A b z` no larger than any feasible candidate $z'$. -/
def IsPCLSOpt (A : Matrix (Fin n_c) (Fin ell) ℝ) (b : Fin n_c → ℝ)
    (C : Matrix (Fin n_e) (Fin ell) ℝ) (e : Fin n_e → ℝ)
    (G : Matrix (Fin n_i) (Fin ell) ℝ) (g : Fin n_i → ℝ) (z : Fin ell → ℝ) : Prop :=
  IsPCLSFeasible C e G g z ∧ ∀ z' : Fin ell → ℝ, IsPCLSFeasible C e G g z' →
    pclsCost A b z ≤ pclsCost A b z'

/-- Definitional unfolding of `IsPCLSOpt`. -/
theorem isPCLSOpt_def (A : Matrix (Fin n_c) (Fin ell) ℝ) (b : Fin n_c → ℝ)
    (C : Matrix (Fin n_e) (Fin ell) ℝ) (e : Fin n_e → ℝ)
    (G : Matrix (Fin n_i) (Fin ell) ℝ) (g : Fin n_i → ℝ) (z : Fin ell → ℝ) :
    IsPCLSOpt A b C e G g z ↔
      IsPCLSFeasible C e G g z ∧ ∀ z' : Fin ell → ℝ, IsPCLSFeasible C e G g z' →
        pclsCost A b z ≤ pclsCost A b z' := Iff.rfl

@[simp, grind =]
theorem isPCLSOpt_iff {A : Matrix (Fin n_c) (Fin ell) ℝ} {b : Fin n_c → ℝ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} {e : Fin n_e → ℝ}
    {G : Matrix (Fin n_i) (Fin ell) ℝ} {g : Fin n_i → ℝ} {z : Fin ell → ℝ} :
    IsPCLSOpt A b C e G g z ↔
      (C *ᵥ z = e ∧ ∀ i : Fin n_i, (G *ᵥ z) i ≤ g i) ∧
        ∀ z' : Fin ell → ℝ, (C *ᵥ z' = e ∧ ∀ i : Fin n_i, (G *ᵥ z') i ≤ g i) →
          pclsCost A b z ≤ pclsCost A b z' := by
  simp only [isPCLSOpt_def, isPCLSFeasible_iff]

/-- Optimality predicate for an equality-free inequality-constrained least-squares problem
$\min_s \frac{1}{2}\|A_r s - b_r\|_2^2$ subject to $G_r s \le g_r$. -/
def IsReducedCLSOpt {n_r : ℕ} (A_r : Matrix (Fin n_c) (Fin n_r) ℝ) (b_r : Fin n_c → ℝ)
    (G_r : Matrix (Fin n_i) (Fin n_r) ℝ) (g_r : Fin n_i → ℝ) (s : Fin n_r → ℝ) : Prop :=
  (∀ i : Fin n_i, (G_r *ᵥ s) i ≤ g_r i) ∧
    ∀ s' : Fin n_r → ℝ, (∀ i : Fin n_i, (G_r *ᵥ s') i ≤ g_r i) →
      pclsCost A_r b_r s ≤ pclsCost A_r b_r s'

/-- Definitional unfolding of `IsReducedCLSOpt`. -/
theorem isReducedCLSOpt_def {n_r : ℕ} (A_r : Matrix (Fin n_c) (Fin n_r) ℝ) (b_r : Fin n_c → ℝ)
    (G_r : Matrix (Fin n_i) (Fin n_r) ℝ) (g_r : Fin n_i → ℝ) (s : Fin n_r → ℝ) :
    IsReducedCLSOpt A_r b_r G_r g_r s ↔
      (∀ i : Fin n_i, (G_r *ᵥ s) i ≤ g_r i) ∧
        ∀ s' : Fin n_r → ℝ, (∀ i : Fin n_i, (G_r *ᵥ s') i ≤ g_r i) →
          pclsCost A_r b_r s ≤ pclsCost A_r b_r s' := Iff.rfl

@[simp, grind =]
theorem isReducedCLSOpt_iff {n_r : ℕ} {A_r : Matrix (Fin n_c) (Fin n_r) ℝ} {b_r : Fin n_c → ℝ}
    {G_r : Matrix (Fin n_i) (Fin n_r) ℝ} {g_r : Fin n_i → ℝ} {s : Fin n_r → ℝ} :
    IsReducedCLSOpt A_r b_r G_r g_r s ↔
      (∀ i : Fin n_i, (G_r *ᵥ s) i ≤ g_r i) ∧
        ∀ s' : Fin n_r → ℝ, (∀ i : Fin n_i, (G_r *ᵥ s') i ≤ g_r i) →
          pclsCost A_r b_r s ≤ pclsCost A_r b_r s' := Iff.rfl

end PCLSDefs

/-! ### 2. QR Equality Elimination (`eq:QR-fact-C`..`eq:pCLS-r`) -/

section QRElimination

/-- **QR factorization for full-row-rank equality elimination (`eq:QR-fact-C`)**: when
$n_e \le \ell$ and $\mathrm{rank}(C) = n_e$, $C^\top$ admits an orthogonal matrix
$Q \in \mathrm{O}(\ell)$ with leading block $Q_1 \in \mathbb{R}^{\ell \times n_e}$ and null-space
block $Q_2 \in \mathbb{R}^{\ell \times (\ell - n_e)}$, together with an upper-triangular
$R_1 \in \mathbb{R}^{n_e \times n_e}$ of strictly positive diagonal (hence invertible), satisfying
$C^\top = Q_1 R_1$, $Q_1^\top Q_1 = I$, $Q_2^\top Q_2 = I$, $Q_1^\top Q_2 = 0$,
$Q_1 Q_1^\top + Q_2 Q_2^\top = I$, $C Q_2 = 0$, and $C Q_1 = R_1^\top$. -/
theorem exists_qr_eq_elim {n_e ell : ℕ} (hne : n_e ≤ ell)
    {C : Matrix (Fin n_e) (Fin ell) ℝ} (hrank : C.rank = n_e) :
    ∃ Q ∈ unitaryGroup (Fin ell) ℝ, ∃ R₁ : Matrix (Fin n_e) (Fin n_e) ℝ,
      let Q₁ : Matrix (Fin ell) (Fin n_e) ℝ := Q.submatrix id (Fin.castLE hne)
      let Q₂ : Matrix (Fin ell) (Fin (ell - n_e)) ℝ :=
        Q.submatrix id (fun t : Fin (ell - n_e) ↦ ⟨n_e + t.1, by omega⟩)
      R₁.IsUpperTriangular ∧
      (∀ j : Fin n_e, 0 < R₁ j j) ∧
      IsUnit R₁ ∧ IsUnit R₁ᵀ ∧
      Cᵀ = Q₁ * R₁ ∧
      Q₁.IsUnitaryCols ∧ Q₂.IsUnitaryCols ∧
      Q₁ᵀ * Q₂ = 0 ∧
      Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1 ∧
      C * Q₂ = 0 ∧ C * Q₁ = R₁ᵀ := by
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hCT⟩ := exists_qr_factorization Cᵀ
  let Q₁ : Matrix (Fin ell) (Fin n_e) ℝ := Q.submatrix id (Fin.castLE hne)
  let Q₂ : Matrix (Fin ell) (Fin (ell - n_e)) ℝ :=
    Q.submatrix id (fun t : Fin (ell - n_e) ↦ ⟨n_e + t.1, by omega⟩)
  let R₁ : Matrix (Fin n_e) (Fin n_e) ℝ := R.submatrix (Fin.castLE hne) id
  have hQ₁ : Q₁.IsUnitaryCols := isUnitaryCols_submatrix_castLE_of_mem_unitaryGroup hQ hne
  have hQ₂ : Q₂.IsUnitaryCols := isUnitaryCols_submatrix_tail_of_mem_unitaryGroup hQ hne
  have hQ₂₁ : Q₂ᵀ * Q₁ = 0 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      conjTranspose_submatrix_tail_mul_castLE_of_mem_unitaryGroup hQ hne
  have hQ₁₂ : Q₁ᵀ * Q₂ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using
      congrArg transpose hQ₂₁
  have hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      submatrix_castLE_mul_conjTranspose_add_tail_of_mem_unitaryGroup hQ hne
  have hR₁_tri : R₁.IsUpperTriangular := fun i j hji ↦
    (isUpperTrapezoidal_iff.mp hR_trap) (Fin.castLE hne i) j hji
  have hR₁_nonneg : ∀ j : Fin n_e, 0 ≤ R₁ j j := fun j ↦ by
    have h0 := hR_diag (Fin.castLE hne j) j rfl
    exact (RCLike.le_iff_re_im.mp h0).1
  have hCT_eq : Cᵀ = Q₁ * R₁ := by
    rw [hCT]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hsub : Finset.univ.image (Fin.castLE hne) ⊆ (Finset.univ : Finset (Fin ell)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hne hab]; rfl
    · intro k _ hk
      have hkn : n_e ≤ (k : ℕ) := by
        by_contra hlt
        exact hk (Finset.mem_image.mpr ⟨⟨k, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩)
      rw [(isUpperTrapezoidal_iff.mp hR_trap) k j (lt_of_lt_of_le j.isLt hkn), mul_zero]
  have hCT_rank : Cᵀ.rank = n_e := (rank_transpose C).trans hrank
  have hR₁_rank : R₁.rank = n_e := by
    have hle1 : Cᵀ.rank ≤ R₁.rank := hCT_eq ▸ rank_mul_le_right Q₁ R₁
    have hle2 : R₁.rank ≤ n_e := by simpa using R₁.rank_le_card_width
    omega
  have hR₁_unit : IsUnit R₁ :=
    mulVec_surjective_iff_isUnit.mp
      (mulVec_surjective_iff_rank_eq_card.mpr (hR₁_rank.trans (Fintype.card_fin n_e).symm))
  have hR₁_det : IsUnit R₁.det := (isUnit_iff_isUnit_det R₁).mp hR₁_unit
  have hR₁T_unit : IsUnit R₁ᵀ :=
    (isUnit_iff_isUnit_det R₁ᵀ).mpr (by rwa [det_transpose])
  have hR₁_pos : ∀ j : Fin n_e, 0 < R₁ j j := fun j ↦ by
    have hdet_ne : R₁.det ≠ 0 := hR₁_det.ne_zero
    rw [det_of_isUpperTriangular hR₁_tri] at hdet_ne
    exact lt_of_le_of_ne (hR₁_nonneg j)
      ((Finset.prod_ne_zero_iff.mp hdet_ne) j (Finset.mem_univ j)).symm
  have hC_eq : C = R₁ᵀ * Q₁ᵀ := by
    simpa only [transpose_transpose, transpose_mul] using congrArg transpose hCT_eq
  have hCQ₂ : C * Q₂ = 0 := by
    rw [hC_eq, Matrix.mul_assoc, hQ₁₂, Matrix.mul_zero]
  have hCQ₁ : C * Q₁ = R₁ᵀ := by
    have hQ₁T : Q₁ᵀ * Q₁ = 1 := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ₁
    rw [hC_eq, Matrix.mul_assoc, hQ₁T, Matrix.mul_one]
  exact ⟨Q, hQ, R₁, hR₁_tri, hR₁_pos, hR₁_unit, hR₁T_unit, hCT_eq, hQ₁, hQ₂, hQ₁₂, hproj,
    hCQ₂, hCQ₁⟩

/-- Fixed range-space coordinate vector $\bar s = (R_1^\top)^{-1} e$ (`eq:s_bar`). -/
noncomputable def sBar {n_e : ℕ} (R₁ : Matrix (Fin n_e) (Fin n_e) ℝ) (e : Fin n_e → ℝ) :
    Fin n_e → ℝ :=
  (R₁ᵀ)⁻¹ *ᵥ e

/-- Definitional formula for `sBar`. -/
theorem sBar_def {n_e : ℕ} (R₁ : Matrix (Fin n_e) (Fin n_e) ℝ) (e : Fin n_e → ℝ) :
    sBar R₁ e = (R₁ᵀ)⁻¹ *ᵥ e := rfl

@[simp, grind =]
theorem sBar_zero {n_e : ℕ} (R₁ : Matrix (Fin n_e) (Fin n_e) ℝ) :
    sBar R₁ 0 = 0 := by
  simp [sBar_def]

/-- Particular equality-feasible vector $\bar z = Q_1 \bar s = Q_1 (R_1^\top)^{-1} e$
(`eq:z_of_b`). -/
noncomputable def zBar {ell n_e : ℕ} (Q₁ : Matrix (Fin ell) (Fin n_e) ℝ)
    (R₁ : Matrix (Fin n_e) (Fin n_e) ℝ) (e : Fin n_e → ℝ) : Fin ell → ℝ :=
  Q₁ *ᵥ sBar R₁ e

/-- Definitional formula for `zBar`. -/
theorem zBar_def {ell n_e : ℕ} (Q₁ : Matrix (Fin ell) (Fin n_e) ℝ)
    (R₁ : Matrix (Fin n_e) (Fin n_e) ℝ) (e : Fin n_e → ℝ) :
    zBar Q₁ R₁ e = Q₁ *ᵥ sBar R₁ e := rfl

@[simp, grind =]
theorem zBar_zero {ell n_e : ℕ} (Q₁ : Matrix (Fin ell) (Fin n_e) ℝ)
    (R₁ : Matrix (Fin n_e) (Fin n_e) ℝ) :
    zBar Q₁ R₁ 0 = 0 := by
  simp [zBar_def]

/-- Affine null-space parameterization $z(s) = Q_2 s + \bar z$ (`eq:z_of_s`). -/
noncomputable def zOfS {ell n_e n_r : ℕ} (Q₁ : Matrix (Fin ell) (Fin n_e) ℝ)
    (Q₂ : Matrix (Fin ell) (Fin n_r) ℝ) (R₁ : Matrix (Fin n_e) (Fin n_e) ℝ)
    (e : Fin n_e → ℝ) (s : Fin n_r → ℝ) : Fin ell → ℝ :=
  Q₂ *ᵥ s + zBar Q₁ R₁ e

/-- Definitional formula for `zOfS`. -/
theorem zOfS_def {ell n_e n_r : ℕ} (Q₁ : Matrix (Fin ell) (Fin n_e) ℝ)
    (Q₂ : Matrix (Fin ell) (Fin n_r) ℝ) (R₁ : Matrix (Fin n_e) (Fin n_e) ℝ)
    (e : Fin n_e → ℝ) (s : Fin n_r → ℝ) :
    zOfS Q₁ Q₂ R₁ e s = Q₂ *ᵥ s + zBar Q₁ R₁ e := rfl

@[simp, grind =]
theorem zOfS_zero_s {ell n_e n_r : ℕ} (Q₁ : Matrix (Fin ell) (Fin n_e) ℝ)
    (Q₂ : Matrix (Fin ell) (Fin n_r) ℝ) (R₁ : Matrix (Fin n_e) (Fin n_e) ℝ)
    (e : Fin n_e → ℝ) :
    zOfS Q₁ Q₂ R₁ e 0 = zBar Q₁ R₁ e := by
  simp [zOfS_def]

section QRParamEquiv

variable {n_c n_e n_i ell n_r : ℕ}
  {C : Matrix (Fin n_e) (Fin ell) ℝ}
  {Q₁ : Matrix (Fin ell) (Fin n_e) ℝ}
  {Q₂ : Matrix (Fin ell) (Fin n_r) ℝ}
  {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}

/-- From $C^\top = Q_1 R_1$ and $Q_1^\top Q_2 = 0$ one obtains $C Q_2 = 0$. -/
theorem mul_qTwo_eq_zero (hQ₁₂ : Q₁ᵀ * Q₂ = 0) (hCT : Cᵀ = Q₁ * R₁) : C * Q₂ = 0 := by
  have hC : C = R₁ᵀ * Q₁ᵀ := by
    simpa only [transpose_transpose, transpose_mul] using congrArg transpose hCT
  rw [hC, Matrix.mul_assoc, hQ₁₂, Matrix.mul_zero]

/-- From $C^\top = Q_1 R_1$ and $Q_1^\top Q_1 = I$ one obtains $C Q_1 = R_1^\top$. -/
theorem mul_qOne_eq_transpose (hQ₁ : Q₁ᵀ * Q₁ = 1) (hCT : Cᵀ = Q₁ * R₁) : C * Q₁ = R₁ᵀ := by
  have hC : C = R₁ᵀ * Q₁ᵀ := by
    simpa only [transpose_transpose, transpose_mul] using congrArg transpose hCT
  rw [hC, Matrix.mul_assoc, hQ₁, Matrix.mul_one]

/-- The particular solution $\bar z = Q_1 (R_1^\top)^{-1} e$ satisfies $C \bar z = e$. -/
theorem mulVec_zBar (hQ₁ : Q₁ᵀ * Q₁ = 1) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁)
    (e : Fin n_e → ℝ) :
    C *ᵥ zBar Q₁ R₁ e = e := by
  have hR₁T_det : IsUnit R₁ᵀ.det := by
    rw [det_transpose]; exact (isUnit_iff_isUnit_det R₁).mp hR₁
  rw [zBar_def, sBar_def, mulVec_mulVec, mul_qOne_eq_transpose hQ₁ hCT,
    mulVec_mulVec, mul_nonsing_inv R₁ᵀ hR₁T_det, one_mulVec]

/-- Every affine combination $z(s) = Q_2 s + \bar z$ satisfies $C z(s) = e$. -/
theorem mulVec_zOfS (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0) (hR₁ : IsUnit R₁)
    (hCT : Cᵀ = Q₁ * R₁) (e : Fin n_e → ℝ) (s : Fin n_r → ℝ) :
    C *ᵥ zOfS Q₁ Q₂ R₁ e s = e := by
  rw [zOfS_def, mulVec_add, mulVec_mulVec, mul_qTwo_eq_zero hQ₁₂ hCT, zero_mulVec, zero_add,
    mulVec_zBar hQ₁ hR₁ hCT e]

/-- Coordinate recovery for `zOfS`: $Q_2^\top z(s) = s$ and $Q_1^\top z(s) = \bar s$. -/
theorem transpose_mulVec_zOfS (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1)
    (hQ₁₂ : Q₁ᵀ * Q₂ = 0) (e : Fin n_e → ℝ) (s : Fin n_r → ℝ) :
    Q₂ᵀ *ᵥ zOfS Q₁ Q₂ R₁ e s = s ∧ Q₁ᵀ *ᵥ zOfS Q₁ Q₂ R₁ e s = sBar R₁ e := by
  have hQ₂₁ : Q₂ᵀ * Q₁ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using
      congrArg transpose hQ₁₂
  refine ⟨?_, ?_⟩
  · rw [zOfS_def, zBar_def, mulVec_add, mulVec_mulVec, hQ₂, one_mulVec, mulVec_mulVec, hQ₂₁,
      zero_mulVec, add_zero]
  · rw [zOfS_def, zBar_def, mulVec_add, mulVec_mulVec, hQ₁₂, zero_mulVec, zero_add,
      mulVec_mulVec, hQ₁, one_mulVec]

/-- If $C z = e$, then $Q_1^\top z = \bar s$ and $z = z(Q_2^\top z)$. -/
theorem eq_zOfS_of_mulVec_eq (hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1) (hR₁ : IsUnit R₁)
    (hCT : Cᵀ = Q₁ * R₁) {e : Fin n_e → ℝ} {z : Fin ell → ℝ} (hz : C *ᵥ z = e) :
    Q₁ᵀ *ᵥ z = sBar R₁ e ∧ z = zOfS Q₁ Q₂ R₁ e (Q₂ᵀ *ᵥ z) := by
  have hC : C = R₁ᵀ * Q₁ᵀ := by
    simpa only [transpose_transpose, transpose_mul] using congrArg transpose hCT
  have hR₁T_det : IsUnit R₁ᵀ.det := by
    rw [det_transpose]; exact (isUnit_iff_isUnit_det R₁).mp hR₁
  have hsBar : Q₁ᵀ *ᵥ z = sBar R₁ e := by
    have h1 : R₁ᵀ *ᵥ (Q₁ᵀ *ᵥ z) = e := by rwa [mulVec_mulVec, ← hC]
    calc Q₁ᵀ *ᵥ z
        = ((R₁ᵀ)⁻¹ * R₁ᵀ) *ᵥ (Q₁ᵀ *ᵥ z) := by rw [nonsing_inv_mul R₁ᵀ hR₁T_det, one_mulVec]
      _ = (R₁ᵀ)⁻¹ *ᵥ (R₁ᵀ *ᵥ (Q₁ᵀ *ᵥ z)) := (mulVec_mulVec _ _ _).symm
      _ = sBar R₁ e := by rw [h1, sBar_def]
  refine ⟨hsBar, ?_⟩
  calc z
      = (Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ) *ᵥ z := by rw [hproj, one_mulVec]
    _ = Q₁ *ᵥ (Q₁ᵀ *ᵥ z) + Q₂ *ᵥ (Q₂ᵀ *ᵥ z) := by rw [add_mulVec, mulVec_mulVec, mulVec_mulVec]
    _ = zOfS Q₁ Q₂ R₁ e (Q₂ᵀ *ᵥ z) := by rw [hsBar, add_comm, zOfS_def, zBar_def]

/-- **Exact characterization of the equality constraint set (`eq:s_bar`, `eq:z_of_s`)**:
$C z = e$ holds if and only if $z = Q_2 s + \bar z$ for a (unique) vector $s \in \mathbb{R}^{n_r}$.
-/
theorem mulVec_eq_iff_exists_zOfS (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0)
    (hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁)
    (e : Fin n_e → ℝ) (z : Fin ell → ℝ) :
    C *ᵥ z = e ↔ ∃ s : Fin n_r → ℝ, z = zOfS Q₁ Q₂ R₁ e s := by
  refine ⟨fun hz ↦ ⟨Q₂ᵀ *ᵥ z, (eq_zOfS_of_mulVec_eq hproj hR₁ hCT hz).2⟩, ?_⟩
  rintro ⟨s, rfl⟩
  exact mulVec_zOfS hQ₁ hQ₁₂ hR₁ hCT e s

/-- Unique-existence form of the null-space parameterization: $C z = e \iff \exists! s,\ z = z(s)$.
-/
theorem mulVec_eq_iff_existsUnique_zOfS (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₂ : Q₂ᵀ * Q₂ = 1)
    (hQ₁₂ : Q₁ᵀ * Q₂ = 0) (hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1) (hR₁ : IsUnit R₁)
    (hCT : Cᵀ = Q₁ * R₁) (e : Fin n_e → ℝ) (z : Fin ell → ℝ) :
    C *ᵥ z = e ↔ ∃! s : Fin n_r → ℝ, z = zOfS Q₁ Q₂ R₁ e s := by
  refine ⟨fun hz ↦ ⟨Q₂ᵀ *ᵥ z, (eq_zOfS_of_mulVec_eq hproj hR₁ hCT hz).2, fun s hs ↦ ?_⟩, ?_⟩
  · have h := congrArg (Q₂ᵀ *ᵥ ·) hs
    rw [(transpose_mulVec_zOfS hQ₁ hQ₂ hQ₁₂ e s).1] at h
    exact h.symm
  · rintro ⟨s, rfl, -⟩
    exact mulVec_zOfS hQ₁ hQ₁₂ hR₁ hCT e s

/-- **Feasibility equivalence between `eq:pCLS` and `eq:pCLS-r`**: $z(s)$ is feasible for the
equality-constrained CLS problem if and only if $s$ satisfies $(G Q_2) s \le g - G \bar z$. -/
theorem isPCLSFeasible_zOfS_iff (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0) (hR₁ : IsUnit R₁)
    (hCT : Cᵀ = Q₁ * R₁) (e : Fin n_e → ℝ) (G : Matrix (Fin n_i) (Fin ell) ℝ)
    (g : Fin n_i → ℝ) (s : Fin n_r → ℝ) :
    IsPCLSFeasible C e G g (zOfS Q₁ Q₂ R₁ e s) ↔
      ∀ i : Fin n_i, ((G * Q₂) *ᵥ s) i ≤ (g - G *ᵥ zBar Q₁ R₁ e) i := by
  rw [isPCLSFeasible_iff]
  refine ⟨fun ⟨_, hineq⟩ i ↦ ?_, fun hineq ↦ ⟨mulVec_zOfS hQ₁ hQ₁₂ hR₁ hCT e s, fun i ↦ ?_⟩⟩
  · have hi := hineq i
    rw [zOfS_def, mulVec_add, mulVec_mulVec, Pi.add_apply] at hi
    rw [Pi.sub_apply]; linarith
  · have hi := hineq i
    rw [Pi.sub_apply] at hi
    rw [zOfS_def, mulVec_add, mulVec_mulVec, Pi.add_apply]; linarith

/-- **Objective identity between `eq:pCLS` and `eq:pCLS-r`**: substituting $z = Q_2 s + \bar z$
transforms $\frac{1}{2}\|A z - b\|_2^2$ identically into
$\frac{1}{2}\|(A Q_2) s - (b - A \bar z)\|_2^2$. -/
theorem pclsCost_zOfS (A : Matrix (Fin n_c) (Fin ell) ℝ) (b : Fin n_c → ℝ)
    (e : Fin n_e → ℝ) (s : Fin n_r → ℝ) :
    pclsCost A b (zOfS Q₁ Q₂ R₁ e s) =
      pclsCost (A * Q₂) (b - A *ᵥ zBar Q₁ R₁ e) s := by
  rw [pclsCost_def, pclsCost_def, zOfS_def, mulVec_add, mulVec_mulVec]
  have hvec : (A * Q₂) *ᵥ s + A *ᵥ zBar Q₁ R₁ e - b = (A * Q₂) *ᵥ s - (b - A *ᵥ zBar Q₁ R₁ e) := by
    abel
  rw [hvec]

/-- **Optimality equivalence between `eq:pCLS` and `eq:pCLS-r`**: $z(s)$ is an optimal solution of
the equality-constrained CLS problem if and only if $s$ is an optimal solution of the reduced
inequality-constrained CLS problem. -/
theorem isPCLSOpt_zOfS_iff (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0)
    (hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁)
    (A : Matrix (Fin n_c) (Fin ell) ℝ) (b : Fin n_c → ℝ)
    (e : Fin n_e → ℝ) (G : Matrix (Fin n_i) (Fin ell) ℝ) (g : Fin n_i → ℝ)
    (s : Fin n_r → ℝ) :
    IsPCLSOpt A b C e G g (zOfS Q₁ Q₂ R₁ e s) ↔
      IsReducedCLSOpt (A * Q₂) (b - A *ᵥ zBar Q₁ R₁ e) (G * Q₂) (g - G *ᵥ zBar Q₁ R₁ e) s := by
  rw [isPCLSOpt_def, isReducedCLSOpt_def, isPCLSFeasible_zOfS_iff hQ₁ hQ₁₂ hR₁ hCT]
  refine and_congr_right fun _ ↦ ⟨fun hopt s' hs' ↦ ?_, fun hopt z' hz' ↦ ?_⟩
  · rw [← pclsCost_zOfS (Q₁ := Q₁), ← pclsCost_zOfS (Q₁ := Q₁)]
    exact hopt _ ((isPCLSFeasible_zOfS_iff hQ₁ hQ₁₂ hR₁ hCT e G g s').mpr hs')
  · obtain ⟨s', rfl⟩ := (mulVec_eq_iff_exists_zOfS hQ₁ hQ₁₂ hproj hR₁ hCT e z').mp hz'.1
    rw [pclsCost_zOfS, pclsCost_zOfS]
    exact hopt s' ((isPCLSFeasible_zOfS_iff hQ₁ hQ₁₂ hR₁ hCT e G g s').mp hz')

end QRParamEquiv

end QRElimination

/-! ### 3. Minimum-Norm Property (`prop:qrprop`) and Spectral Conditioning Bounds -/

section MinNormAndConditioning

/-- **Closed-form Gram identity (`prop:qrprop`)**: whenever $C^\top = Q_1 R_1$ with
$Q_1^\top Q_1 = I$ and invertible $R_1$, $C C^\top$ is invertible and
$\bar z = C^\top (C C^\top)^{-1} e$. -/
theorem zBar_eq_transpose_mul_inv {ell n_e : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} {Q₁ : Matrix (Fin ell) (Fin n_e) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁) (e : Fin n_e → ℝ) :
    IsUnit (C * Cᵀ) ∧ zBar Q₁ R₁ e = Cᵀ *ᵥ ((C * Cᵀ)⁻¹ *ᵥ e) := by
  have hQ₁_mul : Q₁ᵀ * Q₁ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ₁
  have hC : C = R₁ᵀ * Q₁ᵀ := by
    simpa only [transpose_transpose, transpose_mul] using congrArg transpose hCT
  have hCC : C * Cᵀ = R₁ᵀ * R₁ := by
    calc C * Cᵀ = (R₁ᵀ * Q₁ᵀ) * (Q₁ * R₁) := by rw [← hC, hCT]
      _ = R₁ᵀ * (Q₁ᵀ * Q₁) * R₁ := by simp only [Matrix.mul_assoc]
      _ = R₁ᵀ * R₁ := by rw [hQ₁_mul, Matrix.mul_one]
  have hR₁_det : IsUnit R₁.det := (isUnit_iff_isUnit_det R₁).mp hR₁
  have hR₁T_det : IsUnit R₁ᵀ.det := by rwa [det_transpose]
  have hR₁T_unit : IsUnit R₁ᵀ := (isUnit_iff_isUnit_det R₁ᵀ).mpr hR₁T_det
  have hCC_unit : IsUnit (C * Cᵀ) := by rw [hCC]; exact hR₁T_unit.mul hR₁
  have hinv : (R₁ᵀ * R₁)⁻¹ = R₁⁻¹ * (R₁ᵀ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (R₁ᵀ * R₁) * (R₁⁻¹ * (R₁ᵀ)⁻¹)
        = R₁ᵀ * (R₁ * R₁⁻¹) * (R₁ᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv R₁ hR₁_det, Matrix.mul_one, mul_nonsing_inv R₁ᵀ hR₁T_det]
  refine ⟨hCC_unit, ?_⟩
  rw [hCC, hinv, hCT, mulVec_mulVec]
  calc zBar Q₁ R₁ e
      = (Q₁ * (R₁ * R₁⁻¹) * (R₁ᵀ)⁻¹) *ᵥ e := by
          rw [mul_nonsing_inv R₁ hR₁_det, Matrix.mul_one, ← mulVec_mulVec, ← sBar_def, ← zBar_def]
    _ = (Q₁ * R₁ * (R₁⁻¹ * (R₁ᵀ)⁻¹)) *ᵥ e := by simp only [Matrix.mul_assoc]

/-- Identification of $\bar z$ with `Matrix.weightedMinNormSol 1 C e`. -/
theorem zBar_eq_weightedMinNormSol {ell n_e : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} {Q₁ : Matrix (Fin ell) (Fin n_e) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁) (e : Fin n_e → ℝ) :
    zBar Q₁ R₁ e = weightedMinNormSol 1 C e := by
  rw [(zBar_eq_transpose_mul_inv hQ₁ hR₁ hCT e).2, weightedMinNormSol_def, Matrix.one_mul,
    Matrix.mul_one, mulVec_mulVec]

/-- Identification of $\bar z$ with the Moore–Penrose minimum-norm solution `C.pinv *ᵥ e`. -/
theorem zBar_eq_pinv_mulVec {ell n_e : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} {Q₁ : Matrix (Fin ell) (Fin n_e) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁) (e : Fin n_e → ℝ) :
    zBar Q₁ R₁ e = C.pinv *ᵥ e := by
  obtain ⟨hCC, hz⟩ := zBar_eq_transpose_mul_inv hQ₁ hR₁ hCT e
  have hvec : Function.Injective C.vecMul :=
    (isUnit_self_mul_conjTranspose_iff_vecMul_injective C).mp
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hCC)
  have hpinv : C.pinv = Cᵀ * (C * Cᵀ)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hvec
  rw [hz, hpinv, mulVec_mulVec]

/-- **Proposition `prop:qrprop` (`IsLeast` form)**: $\bar z$ achieves the minimum squared Euclidean
norm $\|z\|_2^2$ over the equality-feasible affine subspace $\{z \mid C z = e\}$. -/
theorem isLeast_norm_sq_zBar {ell n_e : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} {Q₁ : Matrix (Fin ell) (Fin n_e) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁) (e : Fin n_e → ℝ) :
    IsLeast ((fun z : Fin ell → ℝ ↦ ‖WithLp.toLp 2 z‖ ^ 2) '' {z | C *ᵥ z = e})
      (‖WithLp.toLp 2 (zBar Q₁ R₁ e)‖ ^ 2) := by
  have hQ₁_mul : Q₁ᵀ * Q₁ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ₁
  obtain ⟨hCC, -⟩ := zBar_eq_transpose_mul_inv hQ₁ hR₁ hCT e
  have hCC1 : IsUnit (C * (1 : Matrix (Fin ell) (Fin ell) ℝ) * Cᵀ) := by simpa using hCC
  have hpStar : weightedMinNormSolPinv 1 C e = zBar Q₁ R₁ e := by
    rw [weightedMinNormSolPinv_eq_weightedMinNormSol hCC1 e,
      zBar_eq_weightedMinNormSol hQ₁ hR₁ hCT e]
  have he : ∃ x : Fin ell → ℝ, C *ᵥ x = e := ⟨zBar Q₁ R₁ e, mulVec_zBar hQ₁_mul hR₁ hCT e⟩
  have hleast := isLeast_weightedNormSq_weightedMinNormSolPinv PosDef.one C he
  dsimp only at hleast
  rw [hpStar] at hleast
  have hnorm_eq (z : Fin ell → ℝ) : ‖WithLp.toLp 2 z‖ ^ 2 = z ⬝ᵥ ((1 : Matrix _ _ ℝ)⁻¹ *ᵥ z) := by
    rw [EuclideanSpace.norm_sq_eq, inv_one, one_mulVec]
    simp [dotProduct, sq]
  simpa only [hnorm_eq] using hleast

/-- **Proposition `prop:qrprop` (existence and uniqueness, `eq:min-norm`)**: $\bar z$ is the unique
minimizer of $\|z\|_2^2$ subject to $C z = e$. -/
theorem existsUnique_min_norm_zBar {ell n_e : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} {Q₁ : Matrix (Fin ell) (Fin n_e) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁) (e : Fin n_e → ℝ) :
    ∃! z : Fin ell → ℝ,
      C *ᵥ z = e ∧
        ∀ w : Fin ell → ℝ, C *ᵥ w = e → ‖WithLp.toLp 2 z‖ ^ 2 ≤ ‖WithLp.toLp 2 w‖ ^ 2 := by
  have hQ₁_mul : Q₁ᵀ * Q₁ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ₁
  obtain ⟨hCC, -⟩ := zBar_eq_transpose_mul_inv hQ₁ hR₁ hCT e
  have hCC1 : IsUnit (C * (1 : Matrix (Fin ell) (Fin ell) ℝ) * Cᵀ) := by simpa using hCC
  have hpStar : weightedMinNormSolPinv 1 C e = zBar Q₁ R₁ e := by
    rw [weightedMinNormSolPinv_eq_weightedMinNormSol hCC1 e,
      zBar_eq_weightedMinNormSol hQ₁ hR₁ hCT e]
  have hfeas : C *ᵥ zBar Q₁ R₁ e = e := mulVec_zBar hQ₁_mul hR₁ hCT e
  have hleast := isLeast_norm_sq_zBar hQ₁ hR₁ hCT e
  have hnorm_eq (z : Fin ell → ℝ) : ‖WithLp.toLp 2 z‖ ^ 2 = z ⬝ᵥ ((1 : Matrix _ _ ℝ)⁻¹ *ᵥ z) := by
    rw [EuclideanSpace.norm_sq_eq, inv_one, one_mulVec]
    simp [dotProduct, sq]
  refine ⟨zBar Q₁ R₁ e, ⟨hfeas, fun w hw ↦ hleast.2 ⟨w, hw, rfl⟩⟩, fun z ⟨hz, hmin⟩ ↦ ?_⟩
  have heq : ‖WithLp.toLp 2 z‖ ^ 2 = ‖WithLp.toLp 2 (zBar Q₁ R₁ e)‖ ^ 2 :=
    le_antisymm (hmin _ hfeas) (hleast.2 ⟨z, hz, rfl⟩)
  rw [hnorm_eq, hnorm_eq, ← hpStar] at heq
  exact ((eq_weightedMinNormSolPinv_iff_weightedNormSq_eq PosDef.one ⟨_, hfeas⟩ hz).mp heq).trans
    hpStar

/-- Generalized spectral condition number $\kappa(A) = \|A\|_2 \|A^+\|_2$ of a rectangular real
matrix `A : Matrix m n ℝ` (`Matrix.Norms.L2Operator`). -/
noncomputable def genCond {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖A‖ * ‖A.pinv‖

/-- Definitional formula for `genCond`. -/
theorem genCond_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) :
    genCond A = (open scoped Matrix.Norms.L2Operator in ‖A‖ * ‖A.pinv‖) := rfl

@[simp, grind =]
theorem genCond_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    genCond (0 : Matrix m n ℝ) = 0 := by
  open scoped Matrix.Norms.L2Operator in simp [genCond_def]

/-- `genCond A` is unconditionally nonnegative. -/
theorem genCond_nonneg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : 0 ≤ genCond A := by
  open scoped Matrix.Norms.L2Operator in
  rw [genCond_def]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a nonsingular square matrix `A`, `genCond A` coincides with `A.l2CondNumber`. -/
theorem genCond_eq_l2CondNumber {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) :
    genCond A = A.l2CondNumber := by
  open scoped Matrix.Norms.L2Operator in
  rw [genCond_def, IsUnit.pinv_eq_inv hA, A.l2CondNumber_def]

/-- **Basis-selection characterization (Section 2.1, item `i)`)**: for any right-inverse basis
matrix $Y$ with $C Y$ invertible, $(Y (C Y)^{-1}) e = \bar z(e)$ holds for all $e$ if and only if
$Y (C Y)^{-1} = C^\top (C C^\top)^{-1}$. -/
theorem mul_inv_eq_transpose_mul_inv_iff {ell n_e : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} {Q₁ Y : Matrix (Fin ell) (Fin n_e) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁) :
    (∀ e : Fin n_e → ℝ, (Y * (C * Y)⁻¹) *ᵥ e = zBar Q₁ R₁ e) ↔
      Y * (C * Y)⁻¹ = Cᵀ * (C * Cᵀ)⁻¹ := by
  refine ⟨fun hall ↦ ?_, fun hmat e ↦ ?_⟩
  · ext i j
    have hj := congrFun (hall (Pi.single j 1)) i
    rw [(zBar_eq_transpose_mul_inv hQ₁ hR₁ hCT (Pi.single j 1)).2, mulVec_mulVec] at hj
    simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply] using hj
  · rw [hmat, ← mulVec_mulVec, ← (zBar_eq_transpose_mul_inv hQ₁ hR₁ hCT e).2]

open scoped Matrix.Norms.L2Operator in
/-- When $C^\top = Q_1 R_1$ with $Q_1^\top Q_1 = I$, the spectral norm satisfies $\|C\| = \|R_1\|$.
-/
theorem l2_opNorm_eq_of_qr {ell n_e : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} {Q₁ : Matrix (Fin ell) (Fin n_e) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hCT : Cᵀ = Q₁ * R₁) :
    ‖C‖ = ‖R₁‖ := by
  calc ‖C‖ = ‖Cᵀ‖ := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using (l2_opNorm_conjTranspose C).symm
    _ = ‖Q₁ * R₁‖ := by rw [hCT]
    _ = ‖R₁‖ := hQ₁.l2_opNorm_mul R₁

open scoped Matrix.Norms.L2Operator in
/-- When $C^\top = Q_1 R_1$ with $Q_1^\top Q_1 = I$ and invertible $R_1$, the Moore–Penrose inverse
equals $Q_1 (R_1^\top)^{-1}$ and satisfies $\|C^+\| = \|R_1^{-1}\|$. -/
theorem l2_opNorm_pinv_eq_of_qr {ell n_e : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} {Q₁ : Matrix (Fin ell) (Fin n_e) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁) :
    C.pinv = Q₁ * (R₁ᵀ)⁻¹ ∧ ‖C.pinv‖ = ‖R₁⁻¹‖ := by
  have hpinv : C.pinv = Q₁ * (R₁ᵀ)⁻¹ := by
    ext i j
    have hj := congrFun (zBar_eq_pinv_mulVec hQ₁ hR₁ hCT (Pi.single j 1)) i
    rw [zBar_def, sBar_def, mulVec_mulVec] at hj
    simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply] using hj.symm
  refine ⟨hpinv, ?_⟩
  have hinvT : (R₁ᵀ)⁻¹ = (R₁⁻¹)ᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (conjTranspose_nonsing_inv R₁).symm
  calc ‖C.pinv‖ = ‖Q₁ * (R₁ᵀ)⁻¹‖ := by rw [hpinv]
    _ = ‖(R₁ᵀ)⁻¹‖ := hQ₁.l2_opNorm_mul _
    _ = ‖(R₁⁻¹)ᵀ‖ := by rw [hinvT]
    _ = ‖R₁⁻¹‖ := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose R₁⁻¹

/-- **Exact conditioning identity for QR elimination (Section 2.1, item `i)`)**: for
$C^\top = Q_1 R_1$ with $Q_1^\top Q_1 = I$ and invertible $R_1$,
$\kappa(C Q_1) = (C Q_1).\text{l2CondNumber} = R_1.\text{l2CondNumber} = \kappa(R_1) = \kappa(C)$.
-/
theorem genCond_mul_qOne_eq {ell n_e : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} {Q₁ : Matrix (Fin ell) (Fin n_e) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁) :
    genCond (C * Q₁) = (C * Q₁).l2CondNumber ∧
      (C * Q₁).l2CondNumber = R₁.l2CondNumber ∧
      R₁.l2CondNumber = genCond R₁ ∧
      genCond R₁ = genCond C := by
  open scoped Matrix.Norms.L2Operator in
  have hQ₁_mul : Q₁ᵀ * Q₁ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ₁
  have hCQ₁ : C * Q₁ = R₁ᵀ := mul_qOne_eq_transpose hQ₁_mul hCT
  have hR₁T_unit : IsUnit R₁ᵀ :=
    (isUnit_iff_isUnit_det R₁ᵀ).mpr (by rw [det_transpose]; exact (isUnit_iff_isUnit_det R₁).mp hR₁)
  have hCQ₁_unit : IsUnit (C * Q₁) := hCQ₁ ▸ hR₁T_unit
  have hinvT : (R₁ᵀ)⁻¹ = (R₁⁻¹)ᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (conjTranspose_nonsing_inv R₁).symm
  have hnormR₁T : ‖R₁ᵀ‖ = ‖R₁‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose R₁
  have hnormR₁Tinv : ‖(R₁ᵀ)⁻¹‖ = ‖R₁⁻¹‖ := by
    rw [hinvT]
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose R₁⁻¹
  refine ⟨genCond_eq_l2CondNumber hCQ₁_unit, ?_, (genCond_eq_l2CondNumber hR₁).symm, ?_⟩
  · rw [hCQ₁, R₁ᵀ.l2CondNumber_def, R₁.l2CondNumber_def, hnormR₁T, hnormR₁Tinv]
  · rw [genCond_eq_l2CondNumber hR₁, R₁.l2CondNumber_def, genCond_def,
      l2_opNorm_eq_of_qr hQ₁ hCT, (l2_opNorm_pinv_eq_of_qr hQ₁ hR₁ hCT).2]

private lemma l2_opNorm_pinv_eq_inv_minSingularValue {m ell : ℕ} [NeZero ell]
    {M : Matrix (Fin m) (Fin ell) ℝ} (hinj : Function.Injective M.toEuclideanLin) :
    (open scoped Matrix.Norms.L2Operator in ‖M.pinv‖) = M.minSingularValue⁻¹ := by
  open scoped Matrix.Norms.L2Operator InnerProductSpace in
  have hσ_pos : 0 < M.minSingularValue :=
    (M.minSingularValue_pos_iff).mpr ⟨⟨⟨0, NeZero.pos ell⟩⟩, hinj⟩
  have hMP := isMoorePenroseInverse_pinv M
  have hlinMP : M.toEuclideanLin.IsMoorePenroseInverse M.pinv.toEuclideanLin :=
    isMoorePenroseInverse_toEuclideanLin_of_penrose hMP.1 hMP.2.1 hMP.2.2.1 hMP.2.2.2
  have hleft : M.pinv.toEuclideanLin ∘ₗ M.toEuclideanLin = LinearMap.id :=
    hlinMP.comp_eq_id_of_injective hinj
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ_pos.le) fun y ↦ ?_
    change ‖M.pinv.toEuclideanLin y‖ ≤ M.minSingularValue⁻¹ * ‖y‖
    let y₁ : EuclideanSpace ℝ (Fin m) := (M * M.pinv).toEuclideanLin y
    let y₂ : EuclideanSpace ℝ (Fin m) := y - y₁
    have hy₁ : y₁ = M.toEuclideanLin (M.pinv.toEuclideanLin y) := by
      simp [y₁, toEuclideanLin, toLpLin_mul_same]
    have horth : ⟪y₁, y₂⟫_ℝ = 0 := by
      have hsymm : (M * M.pinv).IsHermitian := hMP.2.2.1
      have hidem : (M * M.pinv) * (M * M.pinv) = M * M.pinv := by
        rw [← Matrix.mul_assoc, hMP.1]
      dsimp only [y₁, y₂]
      rw [inner_sub_right, ← LinearMap.adjoint_inner_left,
        ← toEuclideanLin_conjTranspose_eq_adjoint, hsymm.eq,
        toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hidem]
      exact sub_self _
    have hnorm_y₁ : ‖y₁‖ ≤ ‖y‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hpyth : ‖y‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
        have hy_split : y = y₁ + y₂ := by simp [y₂]
        conv_lhs => rw [hy_split]
        rw [norm_add_sq_real, horth, mul_zero, add_zero]
      linarith [sq_nonneg ‖y₂‖]
    have hcoerc := M.minSingularValue_mul_norm_le (M.pinv.toEuclideanLin y)
    rw [← hy₁] at hcoerc
    have hstep : M.minSingularValue * ‖M.pinv.toEuclideanLin y‖ ≤ ‖y‖ := hcoerc.trans hnorm_y₁
    rwa [inv_mul_eq_div, le_div_iff₀' hσ_pos]
  · have hk_lt : ell - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin ell)) := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
      exact Nat.sub_lt (NeZero.pos ell) Nat.one_pos
    let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin ell))) := ⟨ell - 1, hk_lt⟩
    let v : EuclideanSpace ℝ (Fin ell) := M.toEuclideanLin.rightSingularBasis k
    let u : EuclideanSpace ℝ (Fin m) := M.toEuclideanLin.leftSingularVector k
    have hv_norm : ‖v‖ = 1 := M.toEuclideanLin.rightSingularBasis.orthonormal.1 k
    have hMv : M.toEuclideanLin v = M.minSingularValue • u := by
      simpa [v, u, k, minSingularValue_def] using M.toEuclideanLin.apply_rightSingularBasis k
    have hu_norm : ‖u‖ = 1 := by
      have hσ_ne : M.toEuclideanLin.singularValues k ≠ 0 := by
        simpa [k, minSingularValue_def] using hσ_pos.ne'
      exact M.toEuclideanLin.orthonormal_leftSingularVector.1 ⟨k, hσ_ne⟩
    have hpinv_u : M.pinv.toEuclideanLin u = M.minSingularValue⁻¹ • v := by
      have h := congrArg M.pinv.toEuclideanLin hMv
      rw [← LinearMap.comp_apply, hleft, LinearMap.id_apply, map_smul] at h
      calc M.pinv.toEuclideanLin u
          = M.minSingularValue⁻¹ • (M.minSingularValue • M.pinv.toEuclideanLin u) := by
              rw [inv_smul_smul₀ hσ_pos.ne']
        _ = M.minSingularValue⁻¹ • v := by rw [← h]
    have hle := M.pinv.l2_opNorm_mulVec u
    have heq_lin : (EuclideanSpace.equiv (Fin ell) ℝ).symm (M.pinv *ᵥ u.ofLp) =
        M.pinv.toEuclideanLin u := rfl
    rw [heq_lin, hpinv_u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hσ_pos),
      hv_norm, mul_one, hu_norm, mul_one] at hle
    exact hle

/-- **Subspace conditioning bound (Section 2.1, items `ii)` & `iii)`)**: for any matrix
$M \in \mathbb{R}^{m \times \ell}$ of full column rank $\mathrm{rank}(M) = \ell$ and any
orthonormal-column matrix $Q_2 \in \mathbb{R}^{\ell \times n}$ ($Q_2^\top Q_2 = I$),
$\kappa(M Q_2) \le \kappa(M)$. -/
theorem genCond_mul_isUnitaryCols_le {m ell n : ℕ}
    {M : Matrix (Fin m) (Fin ell) ℝ} (hM : M.rank = ell)
    {Q₂ : Matrix (Fin ell) (Fin n) ℝ} (hQ₂ : Q₂.IsUnitaryCols) :
    genCond (M * Q₂) ≤ genCond M := by
  open scoped Matrix.Norms.L2Operator in
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hzero : M * Q₂ = 0 := by ext i j; exact Fin.elim0 j
    rw [hzero, genCond_zero]
    exact genCond_nonneg M
  · have hcard_le : n ≤ ell := by simpa using hQ₂.card_le
    have hell_pos : 0 < ell := lt_of_lt_of_le hn_pos hcard_le
    let _ : NeZero n := ⟨hn_pos.ne'⟩
    let _ : NeZero ell := ⟨hell_pos.ne'⟩
    have hM_inj_vec : Function.Injective M.mulVec :=
      (rank_eq_card_iff_mulVec_injective M).mp (hM.trans (Fintype.card_fin ell).symm)
    have hM_inj : Function.Injective M.toEuclideanLin := fun x y hxy ↦
      WithLp.ofLp_injective 2 (hM_inj_vec (congrArg WithLp.ofLp hxy))
    have hQ₂_inj : Function.Injective Q₂.toEuclideanLin := fun x y hxy ↦
      WithLp.ofLp_injective 2 (hQ₂.mulVec_injective (congrArg WithLp.ofLp hxy))
    have hMQ₂_inj : Function.Injective (M * Q₂).toEuclideanLin := fun x y hxy ↦ by
      have hcomp : ∀ v, (M * Q₂).toEuclideanLin v = M.toEuclideanLin (Q₂.toEuclideanLin v) :=
        fun v ↦ WithLp.ofLp_injective 2 (by simp [mulVec_mulVec])
      rw [hcomp, hcomp] at hxy
      exact hQ₂_inj (hM_inj hxy)
    have hnorm_le : ‖M * Q₂‖ ≤ ‖M‖ := by
      rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
      have hcomp : (M * Q₂).toEuclideanLin x = M.toEuclideanLin (Q₂.toEuclideanLin x) :=
        WithLp.ofLp_injective 2 (by simp [mulVec_mulVec])
      change ‖(M * Q₂).toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖
      rw [hcomp]
      have h1 := M.l2_opNorm_mulVec (Q₂.toEuclideanLin x)
      have heq : (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ (Q₂.toEuclideanLin x).ofLp) =
          M.toEuclideanLin (Q₂.toEuclideanLin x) := rfl
      rw [heq, hQ₂.norm_toEuclideanLin] at h1
      exact h1
    have hσM_pos : 0 < M.minSingularValue :=
      (M.minSingularValue_pos_iff).mpr ⟨⟨⟨0, hell_pos⟩⟩, hM_inj⟩
    have hσMQ₂_pos : 0 < (M * Q₂).minSingularValue :=
      ((M * Q₂).minSingularValue_pos_iff).mpr ⟨⟨⟨0, hn_pos⟩⟩, hMQ₂_inj⟩
    have hσ_le : M.minSingularValue ≤ (M * Q₂).minSingularValue := by
      have hk_lt : n - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [finrank_euclideanSpace, Fintype.card_fin]
        exact Nat.sub_lt hn_pos Nat.one_pos
      let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨n - 1, hk_lt⟩
      let v : EuclideanSpace ℝ (Fin n) := (M * Q₂).toEuclideanLin.rightSingularBasis k
      have hv_norm : ‖v‖ = 1 := (M * Q₂).toEuclideanLin.rightSingularBasis.orthonormal.1 k
      have hMQv_norm : ‖(M * Q₂).toEuclideanLin v‖ = (M * Q₂).minSingularValue := by
        have h := congrArg norm ((M * Q₂).toEuclideanLin.apply_rightSingularBasis k)
        have hσ_ne : (M * Q₂).toEuclideanLin.singularValues k ≠ 0 := by
          simpa [k, minSingularValue_def] using hσMQ₂_pos.ne'
        have hu : ‖(M * Q₂).toEuclideanLin.leftSingularVector k‖ = 1 :=
          (M * Q₂).toEuclideanLin.orthonormal_leftSingularVector.1 ⟨k, hσ_ne⟩
        have hsmul : ‖((M * Q₂).toEuclideanLin.singularValues k : ℝ) •
            (M * Q₂).toEuclideanLin.leftSingularVector k‖ = (M * Q₂).minSingularValue := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ((M * Q₂).toEuclideanLin.singularValues_nonneg k), hu, mul_one]
          simp [k, minSingularValue_def]
        exact h.trans hsmul
      have hcomp : (M * Q₂).toEuclideanLin v = M.toEuclideanLin (Q₂.toEuclideanLin v) :=
        WithLp.ofLp_injective 2 (by simp [mulVec_mulVec])
      have hcoerc := M.minSingularValue_mul_norm_le (Q₂.toEuclideanLin v)
      rw [← hcomp, hMQv_norm, hQ₂.norm_toEuclideanLin, hv_norm, mul_one] at hcoerc
      exact hcoerc
    have hpinv_le : ‖(M * Q₂).pinv‖ ≤ ‖M.pinv‖ := by
      rw [l2_opNorm_pinv_eq_inv_minSingularValue hMQ₂_inj,
        l2_opNorm_pinv_eq_inv_minSingularValue hM_inj]
      exact inv_anti₀ hσM_pos hσ_le
    rw [genCond_def, genCond_def]
    exact mul_le_mul hnorm_le hpinv_le (norm_nonneg _) (norm_nonneg _)

/-- Simultaneous conditioning bounds `ii)` $\kappa(A Q_2) \le \kappa(A)$ and `iii)`
$\kappa(G Q_2) \le \kappa(G)$ for the reduced CLS problem `eq:pCLS-r` when $A$ and $G$ have full
column rank $\ell$. -/
theorem genCond_cost_and_ineq_le {n_c n_i ell n_r : ℕ}
    {A : Matrix (Fin n_c) (Fin ell) ℝ} (hA : A.rank = ell)
    {G : Matrix (Fin n_i) (Fin ell) ℝ} (hG : G.rank = ell)
    {Q₂ : Matrix (Fin ell) (Fin n_r) ℝ} (hQ₂ : Q₂.IsUnitaryCols) :
    genCond (A * Q₂) ≤ genCond A ∧ genCond (G * Q₂) ≤ genCond G :=
  ⟨genCond_mul_isUnitaryCols_le hA hQ₂, genCond_mul_isUnitaryCols_le hG hQ₂⟩

/-- **Orthonormal basis invariance (Section 2.1, L281)**: if $C \in \mathbb{R}^{n_e \times \ell}$
has full row rank $n_e$ and $Y \in \mathbb{R}^{\ell \times n_e}$ has orthonormal columns
spanning $\mathrm{Im}(C^\top) = (\ker C)^\perp$, then $\kappa(C Y) = \kappa(C)$. -/
theorem genCond_mul_eq_of_isUnitaryCols_range_eq {n_e ell : ℕ}
    {C : Matrix (Fin n_e) (Fin ell) ℝ} (hrank : C.rank = n_e)
    {Y : Matrix (Fin ell) (Fin n_e) ℝ} (hY : Y.IsUnitaryCols)
    (hrange : LinearMap.range Y.mulVecLin = LinearMap.range Cᵀ.mulVecLin) :
    genCond (C * Y) = genCond C := by
  open scoped Matrix.Norms.L2Operator in
  have hne : n_e ≤ ell := hrank ▸ by simpa using C.rank_le_card_width
  obtain ⟨Q, _, R₁, -, -, hR₁, hR₁T, hCT, hQ₁, -, -, -, -, hCQ₁⟩ := exists_qr_eq_elim hne hrank
  let Q₁ : Matrix (Fin ell) (Fin n_e) ℝ := Q.submatrix id (Fin.castLE hne)
  have hQ₁_mul : Q₁ᵀ * Q₁ = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ₁
  have hY_mul : Yᵀ * Y = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hY
  have hR₁_det : IsUnit R₁.det := (isUnit_iff_isUnit_det R₁).mp hR₁
  have hrangeQ₁ : LinearMap.range Y.mulVecLin = LinearMap.range Q₁.mulVecLin := by
    rw [hrange]; ext x; simp only [LinearMap.mem_range, coe_mulVecLin]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨R₁ *ᵥ v, by rw [← hv, hCT, mulVec_mulVec]⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    exact ⟨R₁⁻¹ *ᵥ w, by
      rw [← hw, hCT, mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv R₁ hR₁_det, Matrix.mul_one]⟩
  let U : Matrix (Fin n_e) (Fin n_e) ℝ := Q₁ᵀ * Y
  have hQU : Q₁ * U = Y := by
    ext i j
    obtain ⟨c, hc⟩ :=
      LinearMap.mem_range.mp (hrangeQ₁ ▸ LinearMap.mem_range_self Y.mulVecLin (Pi.single j 1))
    have hc1 : Q₁ *ᵥ c = Y *ᵥ Pi.single j 1 := hc
    have hc' : Q₁ᵀ *ᵥ (Y *ᵥ Pi.single j 1) = c := by
      rw [← hc1, mulVec_mulVec, hQ₁_mul, one_mulVec]
    have hmul : (Q₁ * U) *ᵥ Pi.single j 1 = Y *ᵥ Pi.single j 1 := by
      dsimp only [U]
      rw [← mulVec_mulVec, ← mulVec_mulVec, hc', hc1]
    change (Q₁ * U).col j i = Y.col j i
    rw [← mulVec_single_one, ← mulVec_single_one]
    exact congrFun hmul i
  have hU_cols : U.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
    calc Uᵀ * U = Uᵀ * (Q₁ᵀ * Q₁) * U := by rw [hQ₁_mul, Matrix.mul_one]
      _ = (Q₁ * U)ᵀ * (Q₁ * U) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hQU, hY_mul]
  have hU_mul : Uᵀ * U = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hU_cols
  have hU_unit : IsUnit U := mulVec_injective_iff_isUnit.mp hU_cols.mulVec_injective
  have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hU_mul
  have hUT_cols : Uᵀ.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial, transpose_transpose, ← hU_inv]
    exact mul_nonsing_inv U ((isUnit_iff_isUnit_det U).mp hU_unit)
  have hCY : C * Y = R₁ᵀ * U := by rw [← hQU, ← Matrix.mul_assoc, hCQ₁]
  have hnorm_CY : ‖C * Y‖ = ‖R₁‖ := by
    calc ‖C * Y‖ = ‖(C * Y)ᴴ‖ := (l2_opNorm_conjTranspose _).symm
      _ = ‖(C * Y)ᵀ‖ := by rw [conjTranspose_eq_transpose_of_trivial]
      _ = ‖Uᵀ * R₁‖ := by rw [hCY, transpose_mul, transpose_transpose]
      _ = ‖R₁‖ := hUT_cols.l2_opNorm_mul R₁
  have hCY_inv : (C * Y)⁻¹ = Uᵀ * (R₁ᵀ)⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [hCY, Matrix.mul_assoc, ← Matrix.mul_assoc U, ← hU_inv,
      mul_nonsing_inv U ((isUnit_iff_isUnit_det U).mp hU_unit), Matrix.one_mul,
      mul_nonsing_inv R₁ᵀ ((isUnit_iff_isUnit_det R₁ᵀ).mp hR₁T)]
  have hnorm_pinv : ‖(C * Y).pinv‖ = ‖R₁⁻¹‖ := by
    have hinvT : (R₁ᵀ)⁻¹ = (R₁⁻¹)ᵀ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (conjTranspose_nonsing_inv R₁).symm
    rw [IsUnit.pinv_eq_inv (hCY ▸ hR₁T.mul hU_unit), hCY_inv, hUT_cols.l2_opNorm_mul, hinvT]
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose R₁⁻¹
  rw [genCond_def, hnorm_CY, hnorm_pinv, ← R₁.l2CondNumber_def, ← genCond_eq_l2CondNumber hR₁,
    (genCond_mul_qOne_eq hQ₁ hR₁ hCT).2.2.2]

/-- **Counterexample to non-orthogonal basis independence (Section 2.1, L281)**: choosing
$Y = C^\top (C C^\top)^{-1}$ for $C = \begin{bmatrix} 2 & 0 & 0 \\ 0 & 1 & 0 \end{bmatrix}$
satisfies $\mathrm{Im}(Y) = \mathrm{Im}(C^\top)$ and $Y (C Y)^{-1} = C^\top (C C^\top)^{-1}$, yet
$\kappa(C Y) = 1 < 2 = \kappa(C)$. -/
theorem exists_counterexample_nonorthogonal_basis_genCond_lt :
    ∃ (C : Matrix (Fin 2) (Fin 3) ℝ) (Y : Matrix (Fin 3) (Fin 2) ℝ),
      C.rank = 2 ∧ IsUnit (C * Y) ∧
      LinearMap.range Y.mulVecLin = LinearMap.range Cᵀ.mulVecLin ∧
      Y * (C * Y)⁻¹ = Cᵀ * (C * Cᵀ)⁻¹ ∧
      genCond (C * Y) = 1 ∧ genCond C = 2 ∧ genCond (C * Y) < genCond C := by
  open scoped Matrix.Norms.L2Operator in
  let C : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![(2 : ℝ), 0, 0], ![0, 1, 0]]
  let Y : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 1], ![0, 0]]
  have hCY : C * Y = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, Y, Matrix.mul_apply, Fin.sum_univ_three]
  have hCC : C * Cᵀ = Matrix.diagonal ![(4 : ℝ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hCC_inv : (C * Cᵀ)⁻¹ = Matrix.diagonal ![(1 / 4 : ℝ), 1] := Matrix.inv_eq_right_inv <| by
    rw [hCC, diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hY_eq : Y = Cᵀ * (C * Cᵀ)⁻¹ := by
    rw [hCC_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [C, Y, Matrix.mul_apply]; norm_num
  have hCC_inv_unit : IsUnit (C * Cᵀ)⁻¹ := by
    rw [hCC_inv, isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; norm_num
  have hrank : C.rank = 2 := by
    have hsurj : Function.Surjective C.mulVec := fun y ↦ ⟨![y 0 / 2, y 1, 0], by
      ext i; fin_cases i <;> simp [C, mulVec, dotProduct, Fin.sum_univ_three]; ring⟩
    rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hrange : LinearMap.range Y.mulVecLin = LinearMap.range Cᵀ.mulVecLin := by
    have hCC_det : IsUnit (C * Cᵀ).det := by
      rw [hCC, det_diagonal, Fin.prod_univ_two]; norm_num
    ext x; simp only [LinearMap.mem_range, coe_mulVecLin]
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨(C * Cᵀ)⁻¹ *ᵥ v, by rw [← hv, hY_eq, mulVec_mulVec]⟩, fun ⟨w, hw⟩ ↦ ?_⟩
    exact ⟨(C * Cᵀ) *ᵥ w, by rw [← hw, hY_eq, mulVec_mulVec, Matrix.mul_assoc,
      nonsing_inv_mul (C * Cᵀ) hCC_det, Matrix.mul_one]⟩
  have hcondCY : genCond (C * Y) = 1 := by
    have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
      rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num) (by simp)
    rw [hCY, genCond_def, isUnit_one.pinv_eq_inv, inv_one, hnorm1, mul_one]
  let Q₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]
  let R₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(2 : ℝ), 1]
  have hQ₁ : Q₁.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hR₁ : IsUnit R₁ := by
    rw [isUnit_iff_isUnit_det, det_diagonal, Fin.prod_univ_two]; norm_num
  have hCT : Cᵀ = Q₁ * R₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Q₁, R₁, Matrix.mul_apply]
  have hR₁_inv : R₁⁻¹ = Matrix.diagonal ![(1 / 2 : ℝ), 1] := Matrix.inv_eq_right_inv <| by
    rw [show R₁ = Matrix.diagonal ![(2 : ℝ), 1] from rfl, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hnormR₁ : ‖R₁‖ = 2 := by
    rw [show R₁ = Matrix.diagonal ![(2 : ℝ), 1] from rfl, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm ![(2 : ℝ), 1] 0)
  have hnormR₁_inv : ‖R₁⁻¹‖ = 1 := by
    rw [hR₁_inv, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm ![(1 / 2 : ℝ), 1] 1)
  have hcondC : genCond C = 2 := by
    rw [← (genCond_mul_qOne_eq hQ₁ hR₁ hCT).2.2.2, genCond_eq_l2CondNumber hR₁, l2CondNumber_def,
      hnormR₁, hnormR₁_inv, mul_one]
  exact ⟨C, Y, hrank, hCY ▸ isUnit_one, hrange,
    by rw [hCY, inv_one, Matrix.mul_one, hY_eq], hcondCY, hcondC, by linarith⟩

/-- For any $M \in \mathbb{R}^{m \times \ell}$ of full column rank $\mathrm{rank}(M) = \ell$,
$\kappa(M^\top M) = \kappa(M)^2$ (Section 5, L842). -/
theorem genCond_transpose_mul_self {m ell : ℕ}
    {M : Matrix (Fin m) (Fin ell) ℝ} (hM : M.rank = ell) :
    genCond (Mᵀ * M) = (genCond M) ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  have hM_inj : Function.Injective M.mulVec :=
    (rank_eq_card_iff_mulVec_injective M).mp (hM.trans (Fintype.card_fin ell).symm)
  have hMTM_unit : IsUnit (Mᵀ * M) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isUnit_conjTranspose_mul_self_iff_mulVec_injective M).mpr hM_inj
  have hpinv : M.pinv = (Mᵀ * M)⁻¹ * Mᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_mulVec_injective hM_inj
  have hMTM_det : IsUnit (Mᵀ * M).det := (isUnit_iff_isUnit_det _).mp hMTM_unit
  have hpinvM : M.pinv * M = 1 := by
    rw [hpinv, Matrix.mul_assoc, nonsing_inv_mul _ hMTM_det]
  have hMTM_inv : (Mᵀ * M)⁻¹ = M.pinv * M.pinvᵀ := Matrix.inv_eq_right_inv <| by
    have hsymm : (M * M.pinv)ᵀ = M * M.pinv := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_mul_pinv M).eq
    calc (Mᵀ * M) * (M.pinv * M.pinvᵀ)
        = Mᵀ * (M * M.pinv) * M.pinvᵀ := by simp only [Matrix.mul_assoc]
      _ = Mᵀ * (M * M.pinv)ᵀ * M.pinvᵀ := by rw [hsymm]
      _ = (M * M.pinv * M)ᵀ * M.pinvᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = (M.pinv * M)ᵀ := by rw [mul_pinv_mul_self, transpose_mul]
      _ = 1 := by rw [hpinvM, transpose_one]
  have hnorm_MTM : ‖Mᵀ * M‖ = ‖M‖ ^ 2 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, sq] using l2_opNorm_conjTranspose_mul_self M
  have hnorm_inv : ‖(Mᵀ * M).pinv‖ = ‖M.pinv‖ ^ 2 := by
    rw [IsUnit.pinv_eq_inv hMTM_unit, hMTM_inv]
    calc ‖M.pinv * M.pinvᵀ‖
        = ‖(M.pinvᵀ)ᴴ * M.pinvᵀ‖ := by
            simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
      _ = ‖M.pinvᵀ‖ ^ 2 := by simpa only [sq] using l2_opNorm_conjTranspose_mul_self M.pinvᵀ
      _ = ‖M.pinv‖ ^ 2 := by
            simpa only [conjTranspose_eq_transpose_of_trivial] using
              congrArg (· ^ 2) (l2_opNorm_conjTranspose M.pinv)
  rw [genCond_def, genCond_def, hnorm_MTM, hnorm_inv, mul_pow]

end MinNormAndConditioning

end Papers.arxiv_2012_10423
