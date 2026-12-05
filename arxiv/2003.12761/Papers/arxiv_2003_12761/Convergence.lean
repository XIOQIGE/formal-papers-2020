module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Stephen Coombes, Pedro
   M. Lima, "Numerical investigation of a neural field model including dendritic processing",
   arXiv:2003.12761, https://arxiv.org/abs/2003.12761. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12761.Boundedness
public import Papers.arxiv_2003_12761.TravellingWaves
public import Papers.arxiv_2003_12761.TruncationError

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Local Convergence Analysis of the IMEX Scheme

Formalization of Section 2.5, Lemma 2.3 (Eqs. (2.12)–(2.14) and Eqs. (2.15)–(2.17)) of Avitabile,
Coombes, and Lima (`arXiv:2003.12761v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), including the induced matrix `ℓ_∞` norm (`‖·‖`) counterexample, repaired
`gridMaxNorm` convergence estimates in all three regimes (`ζ < γ`, `ζ = γ`, `ζ > γ`), and a
non-trivial oscillatory joint non-vacuity witness.

## Main declarations

* `Papers.arxiv_2003_12761.constGridMatrix`, `Papers.arxiv_2003_12761.norm_constGridMatrix_eq`,
  `Papers.arxiv_2003_12761.gridMaxNorm_constGridMatrix_eq`,
  `Papers.arxiv_2003_12761.imexMatrix_inv_mul_constGridMatrix`,
  `Papers.arxiv_2003_12761.paper_norm_convergence_counterexample`: matrix-norm counterexample
  showing `‖V^n - V_*^n‖ = n_x * |c|` diverges as `n_x → ∞` (`h_x → 0`).
* `Papers.arxiv_2003_12761.exactGridMatrix`, `Papers.arxiv_2003_12761.meshSize`,
  `Papers.arxiv_2003_12761.imexLipschitzRate`,
  `Papers.arxiv_2003_12761.IsRegularIMEXSolution`,
  `Papers.arxiv_2003_12761.imex_exact_truncation`,
  `Papers.arxiv_2003_12761.gridMaxNorm_quadOp_sub_le`,
  `Papers.arxiv_2003_12761.gridMaxNorm_imex_error_step`,
  `Papers.arxiv_2003_12761.imex_convergence_lt`,
  `Papers.arxiv_2003_12761.imex_convergence_eq`,
  `Papers.arxiv_2003_12761.imex_convergence_gt`: repaired `gridMaxNorm` Lemma 2.3
  (Eqs. (2.12)–(2.14)).

## Source correspondence

From `manuscript.tex` (`arXiv:2003.12761v1`), Section 2.5:

* Lines 501–502 and 608–635 (Lemma 2.3, Eqs. (2.12)–(2.14)):
  `paper_norm_convergence_counterexample`, `imex_convergence_lt`,
  `imex_convergence_eq`, `imex_convergence_gt`.
* Lines 637–645 (Eq. (2.15)): `imex_exact_truncation`.
* Lines 648–736 (Eqs. (2.16)–(2.17)):
  `gridMaxNorm_quadOp_sub_le`, `gridMaxNorm_imex_error_step`,
  `imex_convergence_lt`, `imex_convergence_eq`, `imex_convergence_gt`.

## Formalization notes

* In Section 2.5, lines 501–502 and Lemma 2.3 (lines 608–635), the paper states convergence bounds
  `|V^n - V_*^n|_∞ ≤ ... (C_τ τ + C_h h^2)` using the induced matrix `ℓ_∞` norm
  `‖M‖ = max_i ∑_j |M i j|` with `n_x`-independent constants `C_τ, C_h`. An error matrix with
  uniform entries `c ≠ 0` has `‖V^n - V_*^n‖ = n_x * |c|`, diverging as `n_x → ∞`
  (`paper_norm_convergence_counterexample`), whereas `gridMaxNorm (V^n - V_*^n) = |c|` is
  `n_x`-independent and Lemma 2.3 holds in all three regimes.
* `IsRegularIMEXSolution` additionally requires third-derivative Neumann boundary compatibility
  `∂_ξ³ V_*(x, ±L_ξ, t) = 0` (necessary for `O(h_ξ^2)` boundary truncation error of `diffXiXi`;
  see `diffXiXi_boundary_order_one_counterexample`), bounded forcing time derivative `∂_t G` on
  `[-L_x, L_x] × [-L_ξ, L_ξ] × [0, T]`, `2 L_x`-periodicity of `W` in `y`, and uniform `C^2`
  bounds on `W`, `S`, and `V_*`.
-/

@[expose] public section

namespace Papers.arxiv_2003_12761

open Filter MeasureTheory Set
open scoped BigOperators Interval Matrix Matrix.Norms.Operator Topology

/-! ### 1. Literal Induced `ℓ_∞` Matrix Norm Erratum Counterexample -/

section MatrixNormErratum

/-- Constant `n_ξ × n_x` grid matrix with every entry equal to `c`. -/
def constGridMatrix (n_ξ n_x : ℕ) (c : ℝ) : Matrix (Fin n_ξ) (Fin n_x) ℝ :=
  Matrix.of fun _ _ ↦ c

/-- Definitional unfolding of `constGridMatrix`. -/
theorem constGridMatrix_def (n_ξ n_x : ℕ) (c : ℝ) :
    constGridMatrix n_ξ n_x c = Matrix.of fun _ _ ↦ c := rfl

/-- Pointwise evaluation of `constGridMatrix`. -/
@[simp, grind =]
theorem constGridMatrix_apply (n_ξ n_x : ℕ) (c : ℝ) (i : Fin n_ξ) (j : Fin n_x) :
    constGridMatrix n_ξ n_x c i j = c := rfl

/-- The induced `ℓ_∞` matrix norm of `constGridMatrix n_ξ n_x c` is `n_x * |c|` for `0 < n_ξ`. -/
theorem norm_constGridMatrix_eq {n_ξ : ℕ} (hnξ : 0 < n_ξ) (n_x : ℕ) (c : ℝ) :
    ‖constGridMatrix n_ξ n_x c‖ = (n_x : ℝ) * |c| :=
  le_antisymm ((norm_le_iff_rowSum_le (mul_nonneg (Nat.cast_nonneg n_x) (abs_nonneg c))).mpr
    fun _ ↦ by simp [constGridMatrix_apply, Finset.sum_const, nsmul_eq_mul])
    (by simpa [constGridMatrix_apply, Finset.sum_const, nsmul_eq_mul] using
      rowSum_le_norm (constGridMatrix n_ξ n_x c) ⟨0, hnξ⟩)

/-- The entrywise `gridMaxNorm` of `constGridMatrix n_ξ n_x c` is `|c|` for `0 < n_ξ, n_x`. -/
theorem gridMaxNorm_constGridMatrix_eq {n_ξ n_x : ℕ} (hnξ : 0 < n_ξ) (hnx : 0 < n_x) (c : ℝ) :
    gridMaxNorm (constGridMatrix n_ξ n_x c) = |c| :=
  le_antisymm ((gridMaxNorm_le_iff (abs_nonneg c)).mpr fun _ _ ↦ le_rfl)
    (abs_entry_le_gridMaxNorm (constGridMatrix n_ξ n_x c) ⟨0, hnξ⟩ ⟨0, hnx⟩)

/-- Action of `(imexMatrix γ ν τ L_ξ n_ξ)⁻¹` on `constGridMatrix n_ξ n_x c`. -/
theorem imexMatrix_inv_mul_constGridMatrix {γ ν τ L_ξ : ℝ} {n_ξ : ℕ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 ≤ τ) (hnξ : 2 ≤ n_ξ) (n_x : ℕ) (c : ℝ) :
    (imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * constGridMatrix n_ξ n_x c =
      constGridMatrix n_ξ n_x ((1 + γ * τ)⁻¹ * c) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_imexMatrix (L_ξ := L_ξ) hγ hν hτ hnξ)
  have hmul : imexMatrix γ ν τ L_ξ n_ξ * constGridMatrix n_ξ n_x ((1 + γ * τ)⁻¹ * c) =
      constGridMatrix n_ξ n_x c := by
    ext i j
    have hrow : (imexMatrix γ ν τ L_ξ n_ξ *ᵥ (1 : Fin n_ξ → ℝ)) i = 1 + γ * τ := by
      simpa using congr_fun (imexMatrix_mulVec_one γ ν τ L_ξ n_ξ) i
    simp only [Matrix.mul_apply, constGridMatrix_apply, Matrix.mulVec, dotProduct,
      Pi.one_apply, mul_one] at hrow ⊢
    rw [← Finset.sum_mul, hrow]; have hpos : (0 : ℝ) < 1 + γ * τ := by positivity
    field_simp [hpos.ne']
  calc (imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * constGridMatrix n_ξ n_x c
      = ((imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * imexMatrix γ ν τ L_ξ n_ξ) *
          constGridMatrix n_ξ n_x ((1 + γ * τ)⁻¹ * c) := by rw [← hmul, Matrix.mul_assoc]
    _ = constGridMatrix n_ξ n_x ((1 + γ * τ)⁻¹ * c) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Counterexample refuting any `n_x`-independent bound in the induced `ℓ_∞` matrix norm `‖·‖`:
`‖E₁‖ = n_x * (τ / (1 + γ τ)) * |c| > B` for large `n_x`, while `gridMaxNorm E₁` is constant. -/
theorem paper_norm_convergence_counterexample (B : ℝ) {γ ν τ L_ξ c : ℝ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hτ : 0 < τ) (hc : c ≠ 0) {n_ξ : ℕ} (hnξ : 2 ≤ n_ξ) :
    ∃ n_x : ℕ, 1 ≤ n_x ∧
      let E₁ : Matrix (Fin n_ξ) (Fin n_x) ℝ :=
        (imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * ((-τ) • constGridMatrix n_ξ n_x c)
      B < ‖E₁‖ ∧ gridMaxNorm E₁ = (τ / (1 + γ * τ)) * |c| := by
  have hden_pos : 0 < 1 + γ * τ := by positivity
  set α : ℝ := (τ / (1 + γ * τ)) * |c|
  have hα_pos : 0 < α := by dsimp [α]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (B / α)
  refine ⟨max m 1, le_max_right m 1, ?_⟩
  dsimp only; set n_x : ℕ := max m 1
  have hE₁ : (imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * ((-τ) • constGridMatrix n_ξ n_x c) =
      constGridMatrix n_ξ n_x (-(τ / (1 + γ * τ)) * c) := by
    rw [show (-τ) • constGridMatrix n_ξ n_x c = constGridMatrix n_ξ n_x ((-τ) * c) by
      ext i j; simp, imexMatrix_inv_mul_constGridMatrix hγ hν hτ.le hnξ n_x ((-τ) * c)]
    congr 1; ring
  have habs : |-(τ / (1 + γ * τ)) * c| = α := by
    rw [abs_mul, abs_neg, abs_of_pos (div_pos hτ hden_pos)]
  rw [hE₁, norm_constGridMatrix_eq (by omega) n_x,
    gridMaxNorm_constGridMatrix_eq (by omega) (by omega), habs]
  exact ⟨(div_lt_iff₀ hα_pos).mp (lt_of_lt_of_le hm (Nat.cast_le.mpr (le_max_left m 1))), rfl⟩

end MatrixNormErratum

/-! ### 2. Strong Solution Regularity Predicate and Repaired `gridMaxNorm` Lemma 2.3 -/

section Convergence

/-- Exact strong solution matrix `V_*^n` with entries `(V_*^n)_{ij} = V_*(x_j, ξ_i, t_n)`. -/
noncomputable def exactGridMatrix (L_x L_ξ T : ℝ) (n_ξ n_x n_t : ℕ)
    (V_star : ℝ → ℝ → ℝ → ℝ) (n : ℕ) : Matrix (Fin n_ξ) (Fin n_x) ℝ :=
  Matrix.of fun i j ↦ V_star (gridX L_x n_x j) (gridXi L_ξ n_ξ i) (gridT T n_t n)

/-- Definitional unfolding of `exactGridMatrix`. -/
theorem exactGridMatrix_def (L_x L_ξ T : ℝ) (n_ξ n_x n_t : ℕ)
    (V_star : ℝ → ℝ → ℝ → ℝ) (n : ℕ) :
    exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n =
      Matrix.of fun i j ↦ V_star (gridX L_x n_x j) (gridXi L_ξ n_ξ i) (gridT T n_t n) := rfl

/-- Pointwise evaluation of `exactGridMatrix`. -/
@[simp, grind =]
theorem exactGridMatrix_apply (L_x L_ξ T : ℝ) (n_ξ n_x n_t : ℕ)
    (V_star : ℝ → ℝ → ℝ → ℝ) (n : ℕ) (i : Fin n_ξ) (j : Fin n_x) :
    exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n i j =
      V_star (gridX L_x n_x j) (gridXi L_ξ n_ξ i) (gridT T n_t n) := rfl

/-- Maximum spatial mesh size `h = max (h_ξ, h_x)`. -/
noncomputable def meshSize (L_x L_ξ : ℝ) (n_ξ n_x : ℕ) : ℝ :=
  max (stepXi L_ξ n_ξ) (stepX L_x n_x)

/-- Paper Lipschitz parameter `ζ = n_x (4 L_x L_ξ) C_W M_{S'}` (Lemma 2.3). -/
noncomputable def imexLipschitzRate (L_x L_ξ C_W M_S1 : ℝ) (n_x : ℕ) : ℝ :=
  (n_x : ℝ) * ((4 * L_x * L_ξ) * C_W * M_S1)

/-- Definitional unfolding of `imexLipschitzRate`. -/
@[simp]
theorem imexLipschitzRate_def (L_x L_ξ C_W M_S1 : ℝ) (n_x : ℕ) :
    imexLipschitzRate L_x L_ξ C_W M_S1 n_x = (n_x : ℝ) * ((4 * L_x * L_ξ) * C_W * M_S1) := rfl

/-- Regularity and boundedness hypotheses on `(W, S, G, V_*)` for the local convergence
estimates of Lemma 2.3. -/
def IsRegularIMEXSolution (γ ν L_x L_ξ T : ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (G : ℝ → ℝ → ℝ → ℝ) (V₀ : ℝ → ℝ → ℝ) (V_star : ℝ → ℝ → ℝ → ℝ) : Prop :=
  IsNeuralFieldSolution γ ν L_x L_ξ T W S G V₀ V_star ∧
  IsBoundedNeuralFieldData L_x L_ξ W S G ∧
  (∀ x ξ y η : ℝ, W x ξ (y + 2 * L_x) η = W x ξ y η) ∧
  (∃ M_Wy1 M_Wy2 M_Weta1 M_Weta2 : ℝ,
    0 ≤ M_Wy1 ∧ 0 ≤ M_Wy2 ∧ 0 ≤ M_Weta1 ∧ 0 ≤ M_Weta2 ∧
    (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
      ContDiff ℝ 2 (fun y ↦ W x ξ y η) ∧
      (∀ y : ℝ, |iteratedDeriv 1 (fun z ↦ W x ξ z η) y| ≤ M_Wy1 ∧
        |iteratedDeriv 2 (fun z ↦ W x ξ z η) y| ≤ M_Wy2)) ∧
    (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ y ∈ Set.Icc (-L_x) L_x,
      (∀ k ≤ 1, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
        DifferentiableAt ℝ (iteratedDeriv k (fun z ↦ W x ξ y z)) η) ∧
      ContinuousOn (iteratedDeriv 2 (fun z ↦ W x ξ y z)) (Set.Icc (-L_ξ) L_ξ) ∧
      ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
        |iteratedDeriv 1 (fun z ↦ W x ξ y z) η| ≤ M_Weta1 ∧
        |iteratedDeriv 2 (fun z ↦ W x ξ y z) η| ≤ M_Weta2) ∧
    (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      (∀ y : ℝ, ContinuousOn (fun η ↦ W x ξ y η) (Set.Icc (-L_ξ) L_ξ)) ∧
      (∀ y : ℝ,
        ContinuousOn (fun η ↦ iteratedDeriv 1 (fun z ↦ W x ξ z η) y) (Set.Icc (-L_ξ) L_ξ)) ∧
      (∀ y : ℝ,
        ContinuousOn (fun η ↦ iteratedDeriv 2 (fun z ↦ W x ξ z η) y) (Set.Icc (-L_ξ) L_ξ)))) ∧
  (∃ M_S1 M_S2 : ℝ, 0 < M_S1 ∧ 0 ≤ M_S2 ∧ ContDiff ℝ 2 S ∧
    ∀ u : ℝ, |iteratedDeriv 1 S u| ≤ M_S1 ∧ |iteratedDeriv 2 S u| ≤ M_S2) ∧
  (∃ M_Gt : ℝ, 0 ≤ M_Gt ∧
    ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (fun s ↦ G x ξ s) t ∧
      |iteratedDeriv 1 (fun s ↦ G x ξ s) t| ≤ M_Gt) ∧
  (∃ M_Vt M_Vtt M_Vx M_Vxx M_Vxi M_Vxixi M_Vxixixixi : ℝ,
    0 ≤ M_Vt ∧ 0 < M_Vtt ∧ 0 ≤ M_Vx ∧ 0 ≤ M_Vxx ∧ 0 ≤ M_Vxi ∧ 0 ≤ M_Vxixi ∧ 0 < M_Vxixixixi ∧
    (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ContDiffOn ℝ 2 (fun s ↦ V_star x ξ s) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (fun s ↦ V_star x ξ s) t) ∧
      ∀ t ∈ Set.Icc 0 T,
        |iteratedDeriv 1 (fun s ↦ V_star x ξ s) t| ≤ M_Vt ∧
        |iteratedDeriv 2 (fun s ↦ V_star x ξ s) t| ≤ M_Vtt) ∧
    (∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t ∈ Set.Icc 0 T,
      ContDiff ℝ 2 (fun x ↦ V_star x ξ t) ∧
      ∀ x : ℝ, |iteratedDeriv 1 (fun z ↦ V_star z ξ t) x| ≤ M_Vx ∧
        |iteratedDeriv 2 (fun z ↦ V_star z ξ t) x| ≤ M_Vxx) ∧
    (∀ t ∈ Set.Icc 0 T,
      (∀ x : ℝ,
        ContinuousOn (fun η ↦ iteratedDeriv 1 (fun z ↦ V_star z η t) x) (Set.Icc (-L_ξ) L_ξ)) ∧
      (∀ x : ℝ,
        ContinuousOn (fun η ↦ iteratedDeriv 2 (fun z ↦ V_star z η t) x) (Set.Icc (-L_ξ) L_ξ))) ∧
    (∀ x ∈ Set.Icc (-L_x) L_x, ∀ t ∈ Set.Icc 0 T,
      ContDiffOn ℝ 4 (fun η ↦ V_star x η t) (Set.Icc (-L_ξ) L_ξ) ∧
      (∀ k ≤ 2, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
        DifferentiableAt ℝ (iteratedDeriv k (fun η ↦ V_star x η t)) ξ) ∧
      (∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
        |iteratedDeriv 1 (fun η ↦ V_star x η t) ξ| ≤ M_Vxi ∧
        |iteratedDeriv 2 (fun η ↦ V_star x η t) ξ| ≤ M_Vxixi ∧
        |iteratedDeriv 4 (fun η ↦ V_star x η t) ξ| ≤ M_Vxixixixi) ∧
      iteratedDeriv 3 (fun η ↦ V_star x η t) (-L_ξ) = 0 ∧
      iteratedDeriv 3 (fun η ↦ V_star x η t) L_ξ = 0))

/-- Definitional unfolding of `IsRegularIMEXSolution`. -/
theorem isRegularIMEXSolution_def (γ ν L_x L_ξ T : ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ) (S : ℝ → ℝ)
    (G : ℝ → ℝ → ℝ → ℝ) (V₀ : ℝ → ℝ → ℝ) (V_star : ℝ → ℝ → ℝ → ℝ) :
    IsRegularIMEXSolution γ ν L_x L_ξ T W S G V₀ V_star ↔
      IsNeuralFieldSolution γ ν L_x L_ξ T W S G V₀ V_star ∧
      IsBoundedNeuralFieldData L_x L_ξ W S G ∧
      (∀ x ξ y η : ℝ, W x ξ (y + 2 * L_x) η = W x ξ y η) ∧
      (∃ M_Wy1 M_Wy2 M_Weta1 M_Weta2 : ℝ,
        0 ≤ M_Wy1 ∧ 0 ≤ M_Wy2 ∧ 0 ≤ M_Weta1 ∧ 0 ≤ M_Weta2 ∧
        (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
          ContDiff ℝ 2 (fun y ↦ W x ξ y η) ∧
          (∀ y : ℝ, |iteratedDeriv 1 (fun z ↦ W x ξ z η) y| ≤ M_Wy1 ∧
            |iteratedDeriv 2 (fun z ↦ W x ξ z η) y| ≤ M_Wy2)) ∧
        (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ y ∈ Set.Icc (-L_x) L_x,
          (∀ k ≤ 1, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
            DifferentiableAt ℝ (iteratedDeriv k (fun z ↦ W x ξ y z)) η) ∧
          ContinuousOn (iteratedDeriv 2 (fun z ↦ W x ξ y z)) (Set.Icc (-L_ξ) L_ξ) ∧
          ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
            |iteratedDeriv 1 (fun z ↦ W x ξ y z) η| ≤ M_Weta1 ∧
            |iteratedDeriv 2 (fun z ↦ W x ξ y z) η| ≤ M_Weta2) ∧
        (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
          (∀ y : ℝ, ContinuousOn (fun η ↦ W x ξ y η) (Set.Icc (-L_ξ) L_ξ)) ∧
          (∀ y : ℝ,
            ContinuousOn (fun η ↦ iteratedDeriv 1 (fun z ↦ W x ξ z η) y) (Set.Icc (-L_ξ) L_ξ)) ∧
          (∀ y : ℝ,
            ContinuousOn (fun η ↦ iteratedDeriv 2 (fun z ↦ W x ξ z η) y) (Set.Icc (-L_ξ) L_ξ)))) ∧
      (∃ M_S1 M_S2 : ℝ, 0 < M_S1 ∧ 0 ≤ M_S2 ∧ ContDiff ℝ 2 S ∧
        ∀ u : ℝ, |iteratedDeriv 1 S u| ≤ M_S1 ∧ |iteratedDeriv 2 S u| ≤ M_S2) ∧
      (∃ M_Gt : ℝ, 0 ≤ M_Gt ∧
        ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t ∈ Set.Icc 0 T,
          DifferentiableAt ℝ (fun s ↦ G x ξ s) t ∧
          |iteratedDeriv 1 (fun s ↦ G x ξ s) t| ≤ M_Gt) ∧
      (∃ M_Vt M_Vtt M_Vx M_Vxx M_Vxi M_Vxixi M_Vxixixixi : ℝ,
        0 ≤ M_Vt ∧ 0 < M_Vtt ∧ 0 ≤ M_Vx ∧ 0 ≤ M_Vxx ∧ 0 ≤ M_Vxi ∧ 0 ≤ M_Vxixi ∧ 0 < M_Vxixixixi ∧
        (∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
          ContDiffOn ℝ 2 (fun s ↦ V_star x ξ s) (Set.Icc 0 T) ∧
          (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (fun s ↦ V_star x ξ s) t) ∧
          ∀ t ∈ Set.Icc 0 T,
            |iteratedDeriv 1 (fun s ↦ V_star x ξ s) t| ≤ M_Vt ∧
            |iteratedDeriv 2 (fun s ↦ V_star x ξ s) t| ≤ M_Vtt) ∧
        (∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t ∈ Set.Icc 0 T,
          ContDiff ℝ 2 (fun x ↦ V_star x ξ t) ∧
          ∀ x : ℝ, |iteratedDeriv 1 (fun z ↦ V_star z ξ t) x| ≤ M_Vx ∧
            |iteratedDeriv 2 (fun z ↦ V_star z ξ t) x| ≤ M_Vxx) ∧
        (∀ t ∈ Set.Icc 0 T,
          (∀ x : ℝ,
            ContinuousOn (fun η ↦ iteratedDeriv 1 (fun z ↦ V_star z η t) x) (Set.Icc (-L_ξ) L_ξ)) ∧
          (∀ x : ℝ,
            ContinuousOn (fun η ↦ iteratedDeriv 2 (fun z ↦ V_star z η t) x) (Set.Icc (-L_ξ) L_ξ))) ∧
        (∀ x ∈ Set.Icc (-L_x) L_x, ∀ t ∈ Set.Icc 0 T,
          ContDiffOn ℝ 4 (fun η ↦ V_star x η t) (Set.Icc (-L_ξ) L_ξ) ∧
          (∀ k ≤ 2, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
            DifferentiableAt ℝ (iteratedDeriv k (fun η ↦ V_star x η t)) ξ) ∧
          (∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
            |iteratedDeriv 1 (fun η ↦ V_star x η t) ξ| ≤ M_Vxi ∧
            |iteratedDeriv 2 (fun η ↦ V_star x η t) ξ| ≤ M_Vxixi ∧
            |iteratedDeriv 4 (fun η ↦ V_star x η t) ξ| ≤ M_Vxixixixi) ∧
          iteratedDeriv 3 (fun η ↦ V_star x η t) (-L_ξ) = 0 ∧
          iteratedDeriv 3 (fun η ↦ V_star x η t) L_ξ = 0)) :=
  Iff.rfl

private lemma periodic_int_shift {f : ℝ → ℝ} {L : ℝ} (hper : ∀ y : ℝ, f (y + 2 * L) = f y)
    (y : ℝ) (k : ℤ) : f (y + (k : ℝ) * (2 * L)) = f y := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show y + ((n + 1 : ℤ) : ℝ) * (2 * L) = (y + ((n : ℤ) : ℝ) * (2 * L)) + 2 * L by
      push_cast; ring, hper, ih]
  | pred n ih =>
    have h1 := hper (y + ((-n - 1 : ℤ) : ℝ) * (2 * L))
    rw [show (y + ((-n - 1 : ℤ) : ℝ) * (2 * L)) + 2 * L = y + ((-n : ℤ) : ℝ) * (2 * L) by
      push_cast; ring] at h1; linarith

private lemma abs_le_of_periodic_Icc {f : ℝ → ℝ} {L C : ℝ} (hL : 0 < L)
    (hper : ∀ y : ℝ, f (y + 2 * L) = f y) (hC : ∀ y ∈ Set.Icc (-L) L, |f y| ≤ C) (y : ℝ) :
    |f y| ≤ C := by
  have h2L : 0 < 2 * L := by positivity
  set k : ℤ := ⌊(y + L) / (2 * L)⌋
  have hk_le : (k : ℝ) * (2 * L) ≤ y + L := (le_div_iff₀ h2L).mp (Int.floor_le _)
  have hk_lt : y + L < ((k : ℝ) + 1) * (2 * L) := (div_lt_iff₀ h2L).mp (Int.lt_floor_add_one _)
  rw [← periodic_int_shift hper y (-k)]
  exact hC _ ⟨by rw [Int.cast_neg]; linarith, by rw [Int.cast_neg]; linarith⟩

private lemma gridT_mem_Icc {T : ℝ} {n_t n : ℕ} (hT : 0 < T) (hnt : n ≤ n_t) :
    gridT T n_t n ∈ Set.Icc 0 T := by
  rcases Nat.eq_zero_or_pos n_t with rfl | hnt_pos
  · obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnt; simp [gridT_def, stepT_def, hT.le]
  · rw [gridT_def, stepT_def, Set.mem_Icc]; refine ⟨by positivity, ?_⟩
    have hn_le : (n : ℝ) ≤ (n_t : ℝ) := Nat.cast_le.mpr hnt
    have hnt_ne : (n_t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnt_pos.ne'
    calc (n : ℝ) * (T / (n_t : ℝ)) ≤ (n_t : ℝ) * (T / (n_t : ℝ)) :=
          mul_le_mul_of_nonneg_right hn_le (by positivity)
      _ = T := by field_simp [hnt_ne]

private lemma contDiff2_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt f (iteratedDeriv 1 f x) x ∧
      HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f x) x ∧
      Continuous (iteratedDeriv 2 f) := by
  have hf' : ContDiff ℝ ((1 : ℕ) + 1) f := hf
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf').2.2
  have hd1 : HasDerivAt f (iteratedDeriv 1 f x) x := by
    rw [iteratedDeriv_one]; exact (hf.differentiable (by norm_num) x).hasDerivAt
  have hd2 : HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_one, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hf1.differentiable (by norm_num) x).hasDerivAt
  exact ⟨hd1, hd2, hf.continuous_iteratedDeriv 2 le_rfl⟩

private lemma abs_sub_le_of_iteratedDeriv1_bound {f : ℝ → ℝ} {M : ℝ}
    (hd : ∀ u : ℝ, DifferentiableAt ℝ f u) (hb : ∀ u : ℝ, |iteratedDeriv 1 f u| ≤ M)
    (u v : ℝ) : |f u - f v| ≤ M * |u - v| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := iteratedDeriv 1 f)
    (fun z _ ↦ by rw [iteratedDeriv_one]; exact (hd z).hasDerivAt.hasDerivWithinAt)
    (fun z _ ↦ by simpa [Real.norm_eq_abs] using hb z)
    convex_univ (mem_univ v) (mem_univ u)

private lemma abs_nonlocalOp_sub_quadOp_bound {γ ν L_x L_ξ T C_W C_S : ℝ}
    {M_Wy1 M_Wy2 M_Weta1 M_Weta2 M_S1 M_S2 M_Vx M_Vxx M_Vxi M_Vxixi : ℝ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {V₀ : ℝ → ℝ → ℝ} {V_star : ℝ → ℝ → ℝ → ℝ}
    (hSol : IsNeuralFieldSolution γ ν L_x L_ξ T W S G V₀ V_star)
    (hCW : 0 < C_W) (hCS : 0 < C_S)
    (hW_bound : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS_bound : ∀ v : ℝ, |S v| ≤ C_S)
    (hW_per : ∀ x ξ y η : ℝ, W x ξ (y + 2 * L_x) η = W x ξ y η)
    (hMWy1 : 0 ≤ M_Wy1) (hMWy2 : 0 ≤ M_Wy2) (hMWeta1 : 0 ≤ M_Weta1) (hMWeta2 : 0 ≤ M_Weta2)
    (hWy : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
      ContDiff ℝ 2 (fun y ↦ W x ξ y η) ∧
      (∀ y : ℝ, |iteratedDeriv 1 (fun z ↦ W x ξ z η) y| ≤ M_Wy1 ∧
        |iteratedDeriv 2 (fun z ↦ W x ξ z η) y| ≤ M_Wy2))
    (hWeta : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ y ∈ Set.Icc (-L_x) L_x,
      (∀ k ≤ 1, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
        DifferentiableAt ℝ (iteratedDeriv k (fun z ↦ W x ξ y z)) η) ∧
      ContinuousOn (iteratedDeriv 2 (fun z ↦ W x ξ y z)) (Set.Icc (-L_ξ) L_ξ) ∧
      ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
        |iteratedDeriv 1 (fun z ↦ W x ξ y z) η| ≤ M_Weta1 ∧
        |iteratedDeriv 2 (fun z ↦ W x ξ y z) η| ≤ M_Weta2)
    (hWcont : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      (∀ y : ℝ, ContinuousOn (fun η ↦ W x ξ y η) (Set.Icc (-L_ξ) L_ξ)) ∧
      (∀ y : ℝ,
        ContinuousOn (fun η ↦ iteratedDeriv 1 (fun z ↦ W x ξ z η) y) (Set.Icc (-L_ξ) L_ξ)) ∧
      (∀ y : ℝ,
        ContinuousOn (fun η ↦ iteratedDeriv 2 (fun z ↦ W x ξ z η) y) (Set.Icc (-L_ξ) L_ξ)))
    (hMS1 : 0 < M_S1) (hMS2 : 0 ≤ M_S2) (hS_cd : ContDiff ℝ 2 S)
    (hS_deriv : ∀ u : ℝ, |iteratedDeriv 1 S u| ≤ M_S1 ∧ |iteratedDeriv 2 S u| ≤ M_S2)
    (hMVx : 0 ≤ M_Vx) (hMVxx : 0 ≤ M_Vxx) (hMVxi : 0 ≤ M_Vxi) (hMVxixi : 0 ≤ M_Vxixi)
    (hVx : ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t ∈ Set.Icc 0 T,
      ContDiff ℝ 2 (fun x ↦ V_star x ξ t) ∧
      ∀ x : ℝ, |iteratedDeriv 1 (fun z ↦ V_star z ξ t) x| ≤ M_Vx ∧
        |iteratedDeriv 2 (fun z ↦ V_star z ξ t) x| ≤ M_Vxx)
    (hVcont : ∀ t ∈ Set.Icc 0 T,
      (∀ x : ℝ,
        ContinuousOn (fun η ↦ iteratedDeriv 1 (fun z ↦ V_star z η t) x) (Set.Icc (-L_ξ) L_ξ)) ∧
      (∀ x : ℝ,
        ContinuousOn (fun η ↦ iteratedDeriv 2 (fun z ↦ V_star z η t) x) (Set.Icc (-L_ξ) L_ξ)))
    (hVxi : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ t ∈ Set.Icc 0 T,
      ContDiffOn ℝ 4 (fun η ↦ V_star x η t) (Set.Icc (-L_ξ) L_ξ) ∧
      (∀ k ≤ 2, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
        DifferentiableAt ℝ (iteratedDeriv k (fun η ↦ V_star x η t)) ξ) ∧
      (∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
        |iteratedDeriv 1 (fun η ↦ V_star x η t) ξ| ≤ M_Vxi ∧
        |iteratedDeriv 2 (fun η ↦ V_star x η t) ξ| ≤ M_Vxixi))
    {n_ξ n_x n_t : ℕ} (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hT : 0 < T)
    (hnx : 0 < n_x) (hnξ : 2 ≤ n_ξ) {n : ℕ} (hnt : n ≤ n_t) (i : Fin n_ξ) (j : Fin n_x) :
    |nonlocalOp W S L_x L_ξ V_star (gridX L_x n_x j) (gridXi L_ξ n_ξ i) (gridT T n_t n) -
        quadOp W S L_x L_ξ n_ξ n_x (exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n) i j| ≤
      (4 * L_x * L_ξ * (M_Wy2 * C_S + 2 * (M_Wy1 * (M_S1 * M_Vx)) +
        C_W * (M_S2 * M_Vx ^ 2 + M_S1 * M_Vxx)) / 3) * stepX L_x n_x ^ 2 +
      (4 * L_x * L_ξ * (M_Weta2 * C_S + 2 * (M_Weta1 * (M_S1 * M_Vxi)) +
        C_W * (M_S2 * M_Vxi ^ 2 + M_S1 * M_Vxixi)) / 3) * stepXi L_ξ n_ξ ^ 2 := by
  have ht_mem := gridT_mem_Icc hT hnt
  set x : ℝ := gridX L_x n_x j; set ξ : ℝ := gridXi L_ξ n_ξ i; set t : ℝ := gridT T n_t n
  have hx := gridX_mem_Icc hLx j; have hξ := gridXi_mem_Icc hLξ hnξ i
  set M_Fyy := M_Wy2 * C_S + 2 * (M_Wy1 * (M_S1 * M_Vx)) +
    C_W * (M_S2 * M_Vx ^ 2 + M_S1 * M_Vxx)
  set M_Fetaeta := M_Weta2 * C_S + 2 * (M_Weta1 * (M_S1 * M_Vxi)) +
    C_W * (M_S2 * M_Vxi ^ 2 + M_S1 * M_Vxixi)
  have hM_Fyy_nn : 0 ≤ M_Fyy := by dsimp [M_Fyy]; positivity
  have hM_Fetaeta_nn : 0 ≤ M_Fetaeta := by dsimp [M_Fetaeta]; positivity
  let F : ℝ → ℝ → ℝ := fun y η ↦ W x ξ y η * S (V_star y η t)
  let Fy1 : ℝ → ℝ → ℝ := fun y η ↦
    iteratedDeriv 1 (fun z ↦ W x ξ z η) y * S (V_star y η t) +
      W x ξ y η * (iteratedDeriv 1 S (V_star y η t) * iteratedDeriv 1 (fun z ↦ V_star z η t) y)
  let Fy2 : ℝ → ℝ → ℝ := fun y η ↦
    iteratedDeriv 2 (fun z ↦ W x ξ z η) y * S (V_star y η t) +
      2 * (iteratedDeriv 1 (fun z ↦ W x ξ z η) y *
        (iteratedDeriv 1 S (V_star y η t) * iteratedDeriv 1 (fun z ↦ V_star z η t) y)) +
      W x ξ y η * (iteratedDeriv 2 S (V_star y η t) * iteratedDeriv 1 (fun z ↦ V_star z η t) y ^ 2 +
        iteratedDeriv 1 S (V_star y η t) * iteratedDeriv 2 (fun z ↦ V_star z η t) y)
  let Feta1 : ℝ → ℝ → ℝ := fun y η ↦
    iteratedDeriv 1 (fun z ↦ W x ξ y z) η * S (V_star y η t) +
      W x ξ y η * (iteratedDeriv 1 S (V_star y η t) * iteratedDeriv 1 (fun ζ ↦ V_star y ζ t) η)
  let Feta2 : ℝ → ℝ → ℝ := fun y η ↦
    iteratedDeriv 2 (fun z ↦ W x ξ y z) η * S (V_star y η t) +
      2 * (iteratedDeriv 1 (fun z ↦ W x ξ y z) η *
        (iteratedDeriv 1 S (V_star y η t) * iteratedDeriv 1 (fun ζ ↦ V_star y ζ t) η)) +
      W x ξ y η * (iteratedDeriv 2 S (V_star y η t) * iteratedDeriv 1 (fun ζ ↦ V_star y ζ t) η ^ 2 +
        iteratedDeriv 1 S (V_star y η t) * iteratedDeriv 2 (fun ζ ↦ V_star y ζ t) η)
  have hS_pack := contDiff2_hasDerivAt hS_cd
  have hS_cont : Continuous S := (hS_cd.continuous)
  have hS1_cont : Continuous (iteratedDeriv 1 S) :=
    continuous_iff_continuousAt.mpr fun u ↦ (hS_pack u).2.1.continuousAt
  have hS2_cont : Continuous (iteratedDeriv 2 S) := (hS_pack 0).2.2
  have hW_all : ∀ y : ℝ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W :=
    fun y η hη ↦ abs_le_of_periodic_Icc hLx (fun z ↦ hW_per x ξ z η)
      (fun z hz ↦ hW_bound x hx ξ hξ z hz η hη) y
  have hdy_all : ∀ y : ℝ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
      HasDerivAt (fun z ↦ F z η) (Fy1 y η) y ∧ HasDerivAt (fun z ↦ Fy1 z η) (Fy2 y η) y ∧
        |Fy2 y η| ≤ M_Fyy := fun y η hη ↦
    hasDerivAt_mul_comp_second (s := y)
      (w := fun z ↦ W x ξ z η)
      (w1 := iteratedDeriv 1 (fun z ↦ W x ξ z η))
      (w2 := iteratedDeriv 2 (fun z ↦ W x ξ z η))
      (v := fun z ↦ V_star z η t)
      (v1 := iteratedDeriv 1 (fun z ↦ V_star z η t))
      (v2 := iteratedDeriv 2 (fun z ↦ V_star z η t))
      hCW.le hMWy1 hMS1.le hMS2
      (contDiff2_hasDerivAt (hWy x hx ξ hξ η hη).1 y).1
      (contDiff2_hasDerivAt (hWy x hx ξ hξ η hη).1 y).2.1
      (hS_pack _).1 (hS_pack _).2.1
      (contDiff2_hasDerivAt (hVx η hη t ht_mem).1 y).1
      (contDiff2_hasDerivAt (hVx η hη t ht_mem).1 y).2.1
      (hW_all y η hη) ((hWy x hx ξ hξ η hη).2 y).1 ((hWy x hx ξ hξ η hη).2 y).2
      (hS_bound _) (hS_deriv _).1 (hS_deriv _).2
      ((hVx η hη t ht_mem).2 y).1 ((hVx η hη t ht_mem).2 y).2
  have hdeta_all : ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
      HasDerivAt (fun z ↦ F y z) (Feta1 y η) η ∧ HasDerivAt (fun z ↦ Feta1 y z) (Feta2 y η) η ∧
        |Feta2 y η| ≤ M_Fetaeta := fun y hy η hη ↦
    hasDerivAt_mul_comp_second (s := η)
      (w := fun z ↦ W x ξ y z)
      (w1 := iteratedDeriv 1 (fun z ↦ W x ξ y z))
      (w2 := iteratedDeriv 2 (fun z ↦ W x ξ y z))
      (v := fun z ↦ V_star y z t)
      (v1 := iteratedDeriv 1 (fun ζ ↦ V_star y ζ t))
      (v2 := iteratedDeriv 2 (fun ζ ↦ V_star y ζ t))
      hCW.le hMWeta1 hMS1.le hMS2
      (by simpa [iteratedDeriv_one] using
        ((hWeta x hx ξ hξ y hy).1 0 (by omega) η hη).hasDerivAt)
      (by have hd := ((hWeta x hx ξ hξ y hy).1 1 (by omega) η hη).hasDerivAt
          rwa [← iteratedDeriv_succ] at hd)
      (hS_pack _).1 (hS_pack _).2.1
      (by simpa [iteratedDeriv_one] using
        ((hVxi y hy t ht_mem).2.1 0 (by omega) η hη).hasDerivAt)
      (by have hd := ((hVxi y hy t ht_mem).2.1 1 (by omega) η hη).hasDerivAt
          rwa [← iteratedDeriv_succ] at hd)
      (hW_bound x hx ξ hξ y hy η hη)
      ((hWeta x hx ξ hξ y hy).2.2 η hη).1 ((hWeta x hx ξ hξ y hy).2.2 η hη).2
      (hS_bound _) (hS_deriv _).1 (hS_deriv _).2
      ((hVxi y hy t ht_mem).2.2 η hη).1 ((hVxi y hy t ht_mem).2.2 η hη).2
  have hV_eta_cont : ∀ y : ℝ,
      ContinuousOn (fun η ↦ V_star y η t) (Set.Icc (-L_ξ) L_ξ) := fun y ↦ by
    have h2L : 0 < 2 * L_x := by positivity
    set k : ℤ := ⌊(y + L_x) / (2 * L_x)⌋
    have hk_le : (k : ℝ) * (2 * L_x) ≤ y + L_x := (le_div_iff₀ h2L).mp (Int.floor_le _)
    have hk_lt : y + L_x < ((k : ℝ) + 1) * (2 * L_x) :=
      (div_lt_iff₀ h2L).mp (Int.lt_floor_add_one _)
    set y₀ : ℝ := y + ((-k : ℤ) : ℝ) * (2 * L_x)
    have hy₀ : y₀ ∈ Set.Icc (-L_x) L_x :=
      ⟨by dsimp [y₀]; rw [Int.cast_neg]; linarith, by dsimp [y₀]; rw [Int.cast_neg]; linarith⟩
    have heq : (fun η ↦ V_star y η t) = (fun η ↦ V_star y₀ η t) := by
      ext η
      exact (periodic_int_shift (f := fun z ↦ V_star z η t) (L := L_x)
        (fun z ↦ hSol.1 z η t) y (-k)).symm
    rw [heq]
    exact fun η hη ↦
      (((hVxi y₀ hy₀ t ht_mem).2.1 0 (by omega) η hη).continuousAt).continuousWithinAt
  have hV1_eta_cont : ∀ y ∈ Set.Icc (-L_x) L_x,
      ContinuousOn (iteratedDeriv 1 (fun ζ ↦ V_star y ζ t)) (Set.Icc (-L_ξ) L_ξ) := fun y hy η hη ↦
    (((hVxi y hy t ht_mem).2.1 1 (by omega) η hη).continuousAt).continuousWithinAt
  have hV2_eta_cont : ∀ y ∈ Set.Icc (-L_x) L_x,
      ContinuousOn (iteratedDeriv 2 (fun ζ ↦ V_star y ζ t)) (Set.Icc (-L_ξ) L_ξ) := fun y hy η hη ↦
    (((hVxi y hy t ht_mem).2.1 2 (by omega) η hη).continuousAt).continuousWithinAt
  refine abs_double_integral_sub_trapezoidal_le
    (M_y1 := M_Wy1 * C_S + C_W * (M_S1 * M_Vx))
    hLx hLξ hnx hnξ hM_Fyy_nn hM_Fetaeta_nn
    (fun η _ ↦ by
      show W x ξ (-L_x + 2 * L_x) η * S (V_star (-L_x + 2 * L_x) η t) =
        W x ξ (-L_x) η * S (V_star (-L_x) η t)
      rw [hW_per x ξ (-L_x) η, hSol.1 (-L_x) η t])
    (fun y ↦ ((hWcont x hx ξ hξ).1 y).mul (hS_cont.comp_continuousOn (hV_eta_cont y)))
    (fun y ↦ (((hWcont x hx ξ hξ).2.1 y).mul
        (hS_cont.comp_continuousOn (hV_eta_cont y))).add
      (((hWcont x hx ξ hξ).1 y).mul ((hS1_cont.comp_continuousOn (hV_eta_cont y)).mul
        ((hVcont t ht_mem).1 y))))
    (fun y _ ↦ (((((hWcont x hx ξ hξ).2.2 y).mul
        (hS_cont.comp_continuousOn (hV_eta_cont y))).add
      (continuousOn_const.mul (((hWcont x hx ξ hξ).2.1 y).mul
        ((hS1_cont.comp_continuousOn (hV_eta_cont y)).mul
          ((hVcont t ht_mem).1 y)))))).add
      (((hWcont x hx ξ hξ).1 y).mul
        (((hS2_cont.comp_continuousOn (hV_eta_cont y)).mul
            (((hVcont t ht_mem).1 y).pow 2)).add
          ((hS1_cont.comp_continuousOn (hV_eta_cont y)).mul
            ((hVcont t ht_mem).2 y)))))
    (fun η hη ↦ by
      have hV_y : ContinuousOn (fun y ↦ V_star y η t) (Set.Icc (-L_x) L_x) :=
        fun y _ ↦ ((contDiff2_hasDerivAt (hVx η hη t ht_mem).1 y).1.continuousAt).continuousWithinAt
      have hVx1_y : ContinuousOn (iteratedDeriv 1 (fun z ↦ V_star z η t)) (Set.Icc (-L_x) L_x) :=
        fun y _ ↦
          ((contDiff2_hasDerivAt (hVx η hη t ht_mem).1 y).2.1.continuousAt).continuousWithinAt
      have hVx2_y : ContinuousOn (iteratedDeriv 2 (fun z ↦ V_star z η t)) (Set.Icc (-L_x) L_x) :=
        (contDiff2_hasDerivAt (hVx η hη t ht_mem).1 0).2.2.continuousOn
      have hWy1_y : ContinuousOn (iteratedDeriv 1 (fun z ↦ W x ξ z η)) (Set.Icc (-L_x) L_x) :=
        fun y _ ↦
          ((contDiff2_hasDerivAt (hWy x hx ξ hξ η hη).1 y).2.1.continuousAt).continuousWithinAt
      have hWy2_y : ContinuousOn (iteratedDeriv 2 (fun z ↦ W x ξ z η)) (Set.Icc (-L_x) L_x) :=
        (contDiff2_hasDerivAt (hWy x hx ξ hξ η hη).1 0).2.2.continuousOn
      have hW0_y : ContinuousOn (fun y ↦ W x ξ y η) (Set.Icc (-L_x) L_x) :=
        fun y _ ↦
          ((contDiff2_hasDerivAt (hWy x hx ξ hξ η hη).1 y).1.continuousAt).continuousWithinAt
      exact (((hWy2_y.mul (hS_cont.comp_continuousOn hV_y)).add
        (continuousOn_const.mul (hWy1_y.mul ((hS1_cont.comp_continuousOn hV_y).mul hVx1_y)))).add
        (hW0_y.mul (((hS2_cont.comp_continuousOn hV_y).mul (hVx1_y.pow 2)).add
          ((hS1_cont.comp_continuousOn hV_y).mul hVx2_y)))))
    (fun y hy ↦ by
      have hWeta1 : ContinuousOn (iteratedDeriv 1 (fun z ↦ W x ξ y z)) (Set.Icc (-L_ξ) L_ξ) :=
        fun η hη ↦
          (((hWeta x hx ξ hξ y hy).1 1 (by omega) η hη).continuousAt).continuousWithinAt
      have hWeta2 : ContinuousOn (iteratedDeriv 2 (fun z ↦ W x ξ y z)) (Set.Icc (-L_ξ) L_ξ) :=
        (hWeta x hx ξ hξ y hy).2.1
      have hW0_eta : ContinuousOn (fun η ↦ W x ξ y η) (Set.Icc (-L_ξ) L_ξ) :=
        fun η hη ↦
          (((hWeta x hx ξ hξ y hy).1 0 (by omega) η hη).continuousAt).continuousWithinAt
      have hS0 := hS_cont.comp_continuousOn (hV_eta_cont y)
      have hS1c := hS1_cont.comp_continuousOn (hV_eta_cont y)
      exact (((hWeta2.mul hS0).add
        (continuousOn_const.mul (hWeta1.mul (hS1c.mul (hV1_eta_cont y hy))))).add
        (hW0_eta.mul (((hS2_cont.comp_continuousOn (hV_eta_cont y)).mul
          ((hV1_eta_cont y hy).pow 2)).add (hS1c.mul (hV2_eta_cont y hy))))))
    (fun y η hη ↦ ⟨(hdy_all y η hη).1, (hdy_all y η hη).2.1⟩)
    (fun y hy η hη ↦ ⟨(hdeta_all y hy η hη).1, (hdeta_all y hy η hη).2.1⟩)
    (fun y η hη ↦ by
      refine ⟨(abs_add_le _ _).trans (add_le_add ?_ ?_), (hdy_all y η hη).2.2⟩
      · dsimp only [Pi.mul_apply, Function.comp_apply]; rw [abs_mul]
        exact mul_le_mul ((hWy x hx ξ hξ η hη).2 y).1 (hS_bound _) (abs_nonneg _) hMWy1
      · dsimp only [Pi.mul_apply, Function.comp_apply]; rw [abs_mul]
        exact mul_le_mul (hW_all y η hη)
          ((abs_mul _ _).trans_le (mul_le_mul (hS_deriv _).1
            ((hVx η hη t ht_mem).2 y).1 (abs_nonneg _) hMS1.le))
          (abs_nonneg _) hCW.le)
    (fun y hy η hη ↦ (hdeta_all y hy η hη).2.2)

private lemma abs_nonlocalOp_time_diff_bound {L_x L_ξ T C_W C_S M_S1 M_Vt : ℝ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {V_star : ℝ → ℝ → ℝ → ℝ}
    (hCW : 0 < C_W)
    (hW_bound : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS_bound : ∀ v : ℝ, |S v| ≤ C_S)
    (hWy_diff : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
      ContDiff ℝ 2 (fun y ↦ W x ξ y η))
    (hW_eta_cont : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ContinuousOn (fun η ↦ W x ξ y η) (Set.Icc (-L_ξ) L_ξ))
    (hMS1 : 0 < M_S1) (hS_cd : ContDiff ℝ 2 S) (hS1 : ∀ u : ℝ, |iteratedDeriv 1 S u| ≤ M_S1)
    (hVt : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      (∀ t ∈ Set.Icc 0 T, DifferentiableAt ℝ (fun s ↦ V_star x ξ s) t) ∧
      ∀ t ∈ Set.Icc 0 T, |iteratedDeriv 1 (fun s ↦ V_star x ξ s) t| ≤ M_Vt)
    (hVx_diff : ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ, ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (fun x ↦ V_star x ξ t))
    (hV_eta_cont : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ t ∈ Set.Icc 0 T,
      ContinuousOn (fun η ↦ V_star x η t) (Set.Icc (-L_ξ) L_ξ))
    {x ξ tn tp : ℝ} (hLx : 0 < L_x) (hLξ : 0 < L_ξ)
    (hx : x ∈ Set.Icc (-L_x) L_x) (hξ : ξ ∈ Set.Icc (-L_ξ) L_ξ)
    (htn : tn ∈ Set.Icc 0 T) (htp : tp ∈ Set.Icc 0 T) :
    |nonlocalOp W S L_x L_ξ V_star x ξ tn - nonlocalOp W S L_x L_ξ V_star x ξ tp| ≤
      (4 * L_x * L_ξ) * C_W * M_S1 * M_Vt * |tn - tp| := by
  have hV_lip : ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ,
      |V_star y η tn - V_star y η tp| ≤ M_Vt * |tn - tp| := fun y hy η hη ↦ by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ V_star y η s) (f' := iteratedDeriv 1 (fun u ↦ V_star y η u))
      (s := Set.Icc 0 T) (fun s hs ↦ by
        rw [iteratedDeriv_one]; exact ((hVt y hy η hη).1 s hs).hasDerivAt.hasDerivWithinAt)
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using (hVt y hy η hη).2 s hs)
      (convex_Icc 0 T) htp htn
  have hS_cont : Continuous S := hS_cd.continuous
  have hint_inner : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (-L_x) L_x,
      IntervalIntegrable (fun η ↦ W x ξ y η * S (V_star y η s)) volume (-L_ξ) L_ξ := fun s hs y hy ↦
    ((hW_eta_cont x hx ξ hξ y hy).mul
      (hS_cont.comp_continuousOn (hV_eta_cont y hy s hs))).intervalIntegrable_of_Icc (by linarith)
  have hinner : ∀ y ∈ Set.Icc (-L_x) L_x,
      |(∫ η in (-L_ξ)..L_ξ, W x ξ y η * S (V_star y η tn)) -
        ∫ η in (-L_ξ)..L_ξ, W x ξ y η * S (V_star y η tp)| ≤
        (2 * L_ξ) * (C_W * M_S1 * M_Vt * |tn - tp|) := fun y hy ↦ by
    rw [← intervalIntegral.integral_sub (hint_inner tn htn y hy) (hint_inner tp htp y hy)]
    calc |∫ η in (-L_ξ)..L_ξ, (W x ξ y η * S (V_star y η tn) - W x ξ y η * S (V_star y η tp))|
        ≤ ∫ η in (-L_ξ)..L_ξ, |W x ξ y η * S (V_star y η tn) - W x ξ y η * S (V_star y η tp)| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ _η in (-L_ξ)..L_ξ, (C_W * M_S1 * M_Vt * |tn - tp|) :=
          intervalIntegral.integral_mono_on (by linarith)
            ((hint_inner tn htn y hy).sub (hint_inner tp htp y hy)).abs intervalIntegrable_const
            fun η hη ↦ by
              rw [← mul_sub, abs_mul]
              have hS_lip := abs_sub_le_of_iteratedDeriv1_bound
                (hS_cd.differentiable (by norm_num)) hS1 (V_star y η tn) (V_star y η tp)
              exact (mul_le_mul (hW_bound x hx ξ hξ y hy η hη)
                (hS_lip.trans (mul_le_mul_of_nonneg_left (hV_lip y hy η hη) hMS1.le))
                (abs_nonneg _) hCW.le).trans_eq (by ring)
      _ = (2 * L_ξ) * (C_W * M_S1 * M_Vt * |tn - tp|) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hint_outer : ∀ s ∈ Set.Icc 0 T,
      IntervalIntegrable (fun y ↦ ∫ η in (-L_ξ)..L_ξ, W x ξ y η * S (V_star y η s))
        volume (-L_x) L_x := fun s hs ↦
    (continuousOn_integral_Icc hLξ
      (fun y hy ↦ (hW_eta_cont x hx ξ hξ y hy).mul
        (hS_cont.comp_continuousOn (hV_eta_cont y hy s hs)))
      (fun η hη ↦
        (show ContinuousOn (fun y ↦ W x ξ y η) (Set.Icc (-L_x) L_x) from fun y _ ↦ by
          have hWy1 := (contDiff2_hasDerivAt (hWy_diff x hx ξ hξ η hη) y).1
          exact hWy1.continuousAt.continuousWithinAt).mul
          (hS_cont.comp_continuousOn fun y _ ↦ by
            have hVx1 := (contDiff2_hasDerivAt (hVx_diff η hη s hs) y).1
            exact hVx1.continuousAt.continuousWithinAt))
      (fun y hy η hη ↦ by
        simp only [Pi.mul_apply, Function.comp_apply]; rw [abs_mul]
        exact mul_le_mul (hW_bound x hx ξ hξ y hy η hη) (hS_bound _)
          (abs_nonneg _) hCW.le)).intervalIntegrable_of_Icc (by linarith)
  simp only [nonlocalOp_def]
  rw [← intervalIntegral.integral_sub (hint_outer tn htn) (hint_outer tp htp)]
  calc |∫ y in (-L_x)..L_x, ((∫ η in (-L_ξ)..L_ξ, W x ξ y η * S (V_star y η tn)) -
          ∫ η in (-L_ξ)..L_ξ, W x ξ y η * S (V_star y η tp))|
      ≤ ∫ y in (-L_x)..L_x, |(∫ η in (-L_ξ)..L_ξ, W x ξ y η * S (V_star y η tn)) -
          ∫ η in (-L_ξ)..L_ξ, W x ξ y η * S (V_star y η tp)| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ ∫ _y in (-L_x)..L_x, ((2 * L_ξ) * (C_W * M_S1 * M_Vt * |tn - tp|)) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((hint_outer tn htn).sub (hint_outer tp htp)).abs intervalIntegrable_const hinner
    _ = (4 * L_x * L_ξ) * C_W * M_S1 * M_Vt * |tn - tp| := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Mesh-independent truncation error constants and exact step identity (Eq. (2.15))
extracted from `IsRegularIMEXSolution`. -/
theorem imex_exact_truncation {γ ν L_x L_ξ T : ℝ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {V₀ : ℝ → ℝ → ℝ} {V_star : ℝ → ℝ → ℝ → ℝ}
    (hreg : IsRegularIMEXSolution γ ν L_x L_ξ T W S G V₀ V_star)
    (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hT : 0 < T) :
    ∃ C_tau C_h : ℝ, 0 < C_tau ∧ 0 ≤ C_h ∧
      ∀ {n_ξ n_x n_t : ℕ}, 0 < n_x → 2 ≤ n_ξ →
        ∀ {n : ℕ}, 1 ≤ n → n ≤ n_t →
          ∃ R : Matrix (Fin n_ξ) (Fin n_x) ℝ,
            imexMatrix γ ν (stepT T n_t) L_ξ n_ξ * exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n =
              exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star (n - 1) +
                stepT T n_t •
                  (quadOp W S L_x L_ξ n_ξ n_x
                      (exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star (n - 1)) +
                    gridInput L_x L_ξ (stepT T n_t) n_ξ n_x G (n - 1) + R) ∧
            gridMaxNorm R ≤ C_tau * stepT T n_t + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2 := by
  obtain ⟨hSol, ⟨C_W, C_S, _, hCW, hCS, _, hW_bound, hS_bound, _⟩, hW_per,
    ⟨M_Wy1, M_Wy2, M_Weta1, M_Weta2, hMWy1, hMWy2, hMWeta1, hMWeta2, hWy, hWeta, hWcont⟩,
    ⟨M_S1, M_S2, hMS1, hMS2, hS_cd, hS_deriv⟩,
    ⟨M_Gt, hMGt, hGt⟩,
    ⟨M_Vt, M_Vtt, M_Vx, M_Vxx, M_Vxi, M_Vxixi, M_Vxixixixi,
      hMVt, hMVtt, hMVx, hMVxx, hMVxi, hMVxixi, hMVxixixixi, hVt, hVx, hVcont, hVxi⟩⟩ := hreg
  set M_Fyy := M_Wy2 * C_S + 2 * (M_Wy1 * (M_S1 * M_Vx)) +
    C_W * (M_S2 * M_Vx ^ 2 + M_S1 * M_Vxx)
  set M_Fetaeta := M_Weta2 * C_S + 2 * (M_Weta1 * (M_S1 * M_Vxi)) +
    C_W * (M_S2 * M_Vxi ^ 2 + M_S1 * M_Vxixi)
  set C_Qx := 4 * L_x * L_ξ * M_Fyy / 3
  set C_Qxi := 4 * L_x * L_ξ * M_Fetaeta / 3
  set C_tau := M_Vtt / 2 + (4 * L_x * L_ξ) * C_W * M_S1 * M_Vt + M_Gt
  set C_h := |ν| * (M_Vxixixixi / 12) + C_Qx + C_Qxi
  have hCtau_pos : 0 < C_tau := by
    have := half_pos hMVtt; dsimp [C_tau]; positivity
  have hCh_nn : 0 ≤ C_h := by
    dsimp [C_h, C_Qx, C_Qxi, M_Fyy, M_Fetaeta]; positivity
  refine ⟨C_tau, C_h, hCtau_pos, hCh_nn, fun {n_ξ n_x n_t} hnx hnξ {n} hn1 hnt ↦ ?_⟩
  have hnt_pos : 0 < n_t := Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hn1) hnt
  set τ : ℝ := stepT T n_t; have hτ_pos : 0 < τ := stepT_pos hT hnt_pos; have hτ_ne := hτ_pos.ne'
  set Vn := exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n
  set Vp := exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star (n - 1)
  set Qp := quadOp W S L_x L_ξ n_ξ n_x Vp; set Gp := gridInput L_x L_ξ τ n_ξ n_x G (n - 1)
  let R : Matrix (Fin n_ξ) (Fin n_x) ℝ := τ⁻¹ • (imexMatrix γ ν τ L_ξ n_ξ * Vn - Vp) - (Qp + Gp)
  refine ⟨R, by ext i j; simp only [R, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul]; field_simp [hτ_ne]; ring, ?_⟩
  refine (gridMaxNorm_le_iff (add_nonneg (mul_nonneg hCtau_pos.le hτ_pos.le)
    (mul_nonneg hCh_nn (sq_nonneg _)))).mpr fun i j ↦ ?_
  have htn_mem := gridT_mem_Icc hT hnt; have htp_mem := gridT_mem_Icc hT (by omega : n - 1 ≤ n_t)
  have htn_mem_Ioc : gridT T n_t n ∈ Set.Ioc 0 T :=
    ⟨by rw [gridT_def]; exact mul_pos (Nat.cast_pos.mpr hn1) hτ_pos, htn_mem.2⟩
  have htp_eq : gridT T n_t (n - 1) = gridT T n_t n - τ := by
    rw [gridT_def, gridT_def, Nat.cast_sub hn1, Nat.cast_one]; dsimp [τ]; ring
  set x : ℝ := gridX L_x n_x j; set ξ : ℝ := gridXi L_ξ n_ξ i
  set tn : ℝ := gridT T n_t n; set tp : ℝ := gridT T n_t (n - 1)
  have hx := gridX_mem_Icc hLx j; have hξ := gridXi_mem_Icc hLξ hnξ i
  have hR_split : R i j =
      ((V_star x ξ tn - V_star x ξ (tn - τ)) / τ - deriv (fun s ↦ V_star x ξ s) tn) +
      ν * (deriv (deriv (fun η ↦ V_star x η tn)) ξ -
        (diffXiXi L_ξ n_ξ *ᵥ fun k ↦ V_star x (gridXi L_ξ n_ξ k) tn) i) +
      (nonlocalOp W S L_x L_ξ V_star x ξ tn - nonlocalOp W S L_x L_ξ V_star x ξ tp) +
      (nonlocalOp W S L_x L_ξ V_star x ξ tp - Qp i j) + (G x ξ tn - G x ξ tp) := by
    have hD_eq : (diffXiXi L_ξ n_ξ * Vn) i j =
        (diffXiXi L_ξ n_ξ *ᵥ fun k ↦ V_star x (gridXi L_ξ n_ξ k) tn) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Vn, x, tn]
    have hA_entry : (imexMatrix γ ν τ L_ξ n_ξ * Vn) i j =
        (1 + γ * τ) * V_star x ξ tn - τ * ν * (diffXiXi L_ξ n_ξ * Vn) i j := by
      rw [imexMatrix_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
      simp [Vn, x, ξ, tn]
    simp only [R, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA_entry,
      hD_eq, show Vp i j = V_star x ξ (tn - τ) by simp [Vp, x, ξ, ← htp_eq, tp],
      show Gp i j = G x ξ tp by simp [Gp, gridInput_apply, gridT_def, x, ξ, tp, τ] ]
    rw [(hSol.2.2.2 x ξ tn htn_mem_Ioc).2.2.2]; field_simp [hτ_ne]; ring
  have hsub_t : Set.Icc (tn - τ) tn ⊆ Set.Icc 0 T :=
    fun s hs ↦ ⟨by linarith [htp_eq, htp_mem.1, hs.1], hs.2.trans htn_mem.2⟩
  have hb_time : |(V_star x ξ tn - V_star x ξ (tn - τ)) / τ -
      deriv (fun s ↦ V_star x ξ s) tn| ≤ (M_Vtt / 2) * τ :=
    abs_backwardDiff_sub_deriv_le hτ_pos
      ((hVt x hx ξ hξ).1.mono hsub_t)
      (fun s hs ↦ (hVt x hx ξ hξ).2.1 s (hsub_t hs))
      (fun s hs ↦ ((hVt x hx ξ hξ).2.2 s (hsub_t (Set.Ioo_subset_Icc_self hs))).2)
  have hb_fd : |ν * (deriv (deriv (fun η ↦ V_star x η tn)) ξ -
      (diffXiXi L_ξ n_ξ *ᵥ fun k ↦ V_star x (gridXi L_ξ n_ξ k) tn) i)| ≤
      |ν| * (M_Vxixixixi / 12) * stepXi L_ξ n_ξ ^ 2 := by
    rw [abs_mul, abs_sub_comm]
    have hfd := abs_diffXiXi_sub_secondDeriv_le hLξ hnξ (hVxi x hx tn htn_mem).1
      (hVxi x hx tn htn_mem).2.1 (fun η hη ↦ ((hVxi x hx tn htn_mem).2.2.1 η hη).2.2)
      (hSol.2.1 x tn htn_mem).2.2.1 (hSol.2.1 x tn htn_mem).2.2.2
      (hVxi x hx tn htn_mem).2.2.2.1 (hVxi x hx tn htn_mem).2.2.2.2 i
    have h2 : iteratedDeriv 2 (fun η ↦ V_star x η tn) (gridXi L_ξ n_ξ i) =
        deriv (deriv (fun η ↦ V_star x η tn)) ξ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [← h2]; exact (mul_le_mul_of_nonneg_left hfd (abs_nonneg ν)).trans_eq (by ring)
  have hb_Klag : |nonlocalOp W S L_x L_ξ V_star x ξ tn - nonlocalOp W S L_x L_ξ V_star x ξ tp| ≤
      (4 * L_x * L_ξ) * C_W * M_S1 * M_Vt * τ := by
    simpa [htp_eq, abs_of_pos hτ_pos] using
      abs_nonlocalOp_time_diff_bound hCW hW_bound hS_bound
        (fun x' hx' ξ' hξ' η' hη' ↦ (hWy x' hx' ξ' hξ' η' hη').1)
        (fun x' hx' ξ' hξ' y' _ ↦ (hWcont x' hx' ξ' hξ').1 y')
        hMS1 hS_cd (fun u ↦ (hS_deriv u).1)
        (fun x' hx' ξ' hξ' ↦ ⟨(hVt x' hx' ξ' hξ').2.1, fun s hs ↦ ((hVt x' hx' ξ' hξ').2.2 s hs).1⟩)
        (fun ξ' hξ' s hs ↦ (hVx ξ' hξ' s hs).1)
        (fun y' hy' s hs η' hη' ↦
          (((hVxi y' hy' s hs).2.1 0 (by omega) η' hη').continuousAt).continuousWithinAt)
        hLx hLξ hx hξ htn_mem htp_mem
  have hb_quad := abs_nonlocalOp_sub_quadOp_bound hSol hCW hCS hW_bound hS_bound hW_per
    hMWy1 hMWy2 hMWeta1 hMWeta2 hWy hWeta hWcont hMS1 hMS2 hS_cd hS_deriv
    hMVx hMVxx hMVxi hMVxixi hVx hVcont
    (fun x' hx' s hs ↦ ⟨(hVxi x' hx' s hs).1, (hVxi x' hx' s hs).2.1,
      fun η' hη' ↦ ⟨((hVxi x' hx' s hs).2.2.1 η' hη').1,
        ((hVxi x' hx' s hs).2.2.1 η' hη').2.1⟩⟩)
    hLx hLξ hT hnx hnξ (by omega : n - 1 ≤ n_t) i j
  have hb_Glag : |G x ξ tn - G x ξ tp| ≤ M_Gt * τ := by
    simpa [Real.norm_eq_abs, htp_eq, abs_of_pos hτ_pos] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s ↦ G x ξ s) (f' := iteratedDeriv 1 (fun s ↦ G x ξ s)) (s := Set.Icc 0 T)
        (fun s hs ↦ by
          rw [iteratedDeriv_one]; exact (hGt x hx ξ hξ s hs).1.hasDerivAt.hasDerivWithinAt)
        (fun s hs ↦ by simpa [Real.norm_eq_abs] using (hGt x hx ξ hξ s hs).2)
        (convex_Icc 0 T) htp_mem htn_mem
  have hhx_le : stepX L_x n_x ^ 2 ≤ meshSize L_x L_ξ n_ξ n_x ^ 2 :=
    pow_le_pow_left₀ (stepX_pos hLx hnx).le (le_max_right _ _) 2
  have hhξ_le : stepXi L_ξ n_ξ ^ 2 ≤ meshSize L_x L_ξ n_ξ n_x ^ 2 :=
    pow_le_pow_left₀ (stepXi_pos hLξ hnξ).le (le_max_left _ _) 2
  have hQx : 0 ≤ C_Qx := by dsimp [C_Qx, M_Fyy]; positivity
  have hQxi : 0 ≤ C_Qxi := by dsimp [C_Qxi, M_Fetaeta]; positivity
  have htri : |R i j| ≤
      |(V_star x ξ tn - V_star x ξ (tn - τ)) / τ - deriv (fun s ↦ V_star x ξ s) tn| +
        |ν * (deriv (deriv (fun η ↦ V_star x η tn)) ξ -
          (diffXiXi L_ξ n_ξ *ᵥ fun k ↦ V_star x (gridXi L_ξ n_ξ k) tn) i)| +
        |nonlocalOp W S L_x L_ξ V_star x ξ tn - nonlocalOp W S L_x L_ξ V_star x ξ tp| +
        |nonlocalOp W S L_x L_ξ V_star x ξ tp - Qp i j| + |G x ξ tn - G x ξ tp| := by
    rw [hR_split]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)
  calc |R i j|
      ≤ (M_Vtt / 2) * τ + |ν| * (M_Vxixixixi / 12) * stepXi L_ξ n_ξ ^ 2 +
          (4 * L_x * L_ξ) * C_W * M_S1 * M_Vt * τ +
          (C_Qx * stepX L_x n_x ^ 2 + C_Qxi * stepXi L_ξ n_ξ ^ 2) + M_Gt * τ := by
        dsimp only [C_Qx, C_Qxi, x, ξ, tp, Qp, Vp] at *
        linarith [htri, hb_time, hb_fd, hb_Klag, hb_quad, hb_Glag]
    _ ≤ (M_Vtt / 2) * τ + |ν| * (M_Vxixixixi / 12) * meshSize L_x L_ξ n_ξ n_x ^ 2 +
          (4 * L_x * L_ξ) * C_W * M_S1 * M_Vt * τ +
          (C_Qx * meshSize L_x L_ξ n_ξ n_x ^ 2 + C_Qxi * meshSize L_x L_ξ n_ξ n_x ^ 2) +
          M_Gt * τ := by gcongr
    _ = C_tau * τ + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2 := by dsimp [C_tau, C_h]; ring

/-- Lipschitz bound on `quadOp` in `gridMaxNorm` for `1 ≤ n_x`. -/
theorem gridMaxNorm_quadOp_sub_le {L_x L_ξ C_W M_S1 : ℝ} {n_ξ n_x : ℕ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ}
    (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hnx : 1 ≤ n_x) (hnξ : 2 ≤ n_ξ)
    (hCW : 0 < C_W) (hMS1 : 0 < M_S1)
    (hW_bound : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS_cd : ContDiff ℝ 2 S) (hS1 : ∀ u : ℝ, |iteratedDeriv 1 S u| ≤ M_S1)
    (U W_mat : Matrix (Fin n_ξ) (Fin n_x) ℝ) :
    gridMaxNorm (quadOp W S L_x L_ξ n_ξ n_x U - quadOp W S L_x L_ξ n_ξ n_x W_mat) ≤
      ((4 * L_x * L_ξ) * C_W * M_S1) * gridMaxNorm (U - W_mat) ∧
    ((4 * L_x * L_ξ) * C_W * M_S1) * gridMaxNorm (U - W_mat) ≤
      imexLipschitzRate L_x L_ξ C_W M_S1 n_x * gridMaxNorm (U - W_mat) := by
  have h0_nn : 0 ≤ ((4 * L_x * L_ξ) * C_W * M_S1) * gridMaxNorm (U - W_mat) :=
    mul_nonneg (by positivity) (gridMaxNorm_nonneg _)
  refine ⟨(gridMaxNorm_le_iff h0_nn).mpr fun i j ↦ ?_, ?_⟩
  · simp only [Matrix.sub_apply, quadOp_apply, ← Finset.sum_sub_distrib]
    calc |∑ j' : Fin n_x, ∑ i' : Fin n_ξ,
            (W (gridX L_x n_x j) (gridXi L_ξ n_ξ i) (gridX L_x n_x j') (gridXi L_ξ n_ξ i') *
                S (U i' j') * weightX L_x n_x j' * weightXi L_ξ n_ξ i' -
              W (gridX L_x n_x j) (gridXi L_ξ n_ξ i) (gridX L_x n_x j') (gridXi L_ξ n_ξ i') *
                S (W_mat i' j') * weightX L_x n_x j' * weightXi L_ξ n_ξ i')|
        ≤ ∑ j' : Fin n_x, ∑ i' : Fin n_ξ,
            (C_W * M_S1 * gridMaxNorm (U - W_mat)) *
              (weightX L_x n_x j' * weightXi L_ξ n_ξ i') := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ ↦ ?_))
          have hW := hW_bound _ (gridX_mem_Icc hLx j) _ (gridXi_mem_Icc hLξ hnξ i)
            _ (gridX_mem_Icc hLx j') _ (gridXi_mem_Icc hLξ hnξ i')
          have hw := mul_nonneg (weightX_pos hLx (by omega) j').le (weightXi_pos hLξ hnξ i').le
          have hfact : W (gridX L_x n_x j) (gridXi L_ξ n_ξ i)
                (gridX L_x n_x j') (gridXi L_ξ n_ξ i') * S (U i' j') *
                weightX L_x n_x j' * weightXi L_ξ n_ξ i' -
              W (gridX L_x n_x j) (gridXi L_ξ n_ξ i)
                (gridX L_x n_x j') (gridXi L_ξ n_ξ i') * S (W_mat i' j') *
                weightX L_x n_x j' * weightXi L_ξ n_ξ i' =
              W (gridX L_x n_x j) (gridXi L_ξ n_ξ i)
                (gridX L_x n_x j') (gridXi L_ξ n_ξ i') * (S (U i' j') - S (W_mat i' j')) *
                (weightX L_x n_x j' * weightXi L_ξ n_ξ i') := by ring
          rw [hfact, abs_mul, abs_mul, abs_of_nonneg hw]
          have hS_lip := abs_sub_le_of_iteratedDeriv1_bound
            (hS_cd.differentiable (by norm_num)) hS1 (U i' j') (W_mat i' j')
          have hS' : |S (U i' j') - S (W_mat i' j')| ≤ M_S1 * gridMaxNorm (U - W_mat) :=
            hS_lip.trans (mul_le_mul_of_nonneg_left
              (by simpa [Matrix.sub_apply] using abs_entry_le_gridMaxNorm (U - W_mat) i' j')
              hMS1.le)
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul hW hS' (abs_nonneg _) hCW.le).trans_eq (by ring)) hw
      _ = ((4 * L_x * L_ξ) * C_W * M_S1) * gridMaxNorm (U - W_mat) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [sum_weightX_eq L_x (n_x := n_x) (by omega), sum_weightXi_eq L_ξ (n_ξ := n_ξ) hnξ]
          ring
  · dsimp [imexLipschitzRate]; have hnx1 : (1 : ℝ) ≤ (n_x : ℝ) := Nat.one_le_cast.mpr hnx
    nlinarith [h0_nn]

/-- One-step `gridMaxNorm` error recurrence for the IMEX scheme (`1 ≤ n ≤ n_t`). -/
theorem gridMaxNorm_imex_error_step {γ ν L_x L_ξ T C_W M_S1 C_tau C_h : ℝ} {n_ξ n_x n_t : ℕ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {V_star : ℝ → ℝ → ℝ → ℝ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hT : 0 < T)
    (hnx : 1 ≤ n_x) (hnξ : 2 ≤ n_ξ) (hCW : 0 < C_W) (hMS1 : 0 < M_S1)
    (hW_bound : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS_cd : ContDiff ℝ 2 S) (hS1 : ∀ u : ℝ, |iteratedDeriv 1 S u| ≤ M_S1)
    {V₀_mat : Matrix (Fin n_ξ) (Fin n_x) ℝ} {V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ}
    (hV : IsIMEXSequence γ ν (stepT T n_t) L_x L_ξ n_ξ n_x W S
      (gridInput L_x L_ξ (stepT T n_t) n_ξ n_x G) V₀_mat V)
    {n : ℕ} (hn1 : 1 ≤ n) (hnt : n ≤ n_t)
    (hR : ∃ R : Matrix (Fin n_ξ) (Fin n_x) ℝ,
      imexMatrix γ ν (stepT T n_t) L_ξ n_ξ * exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n =
        exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star (n - 1) +
          stepT T n_t •
            (quadOp W S L_x L_ξ n_ξ n_x (exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star (n - 1)) +
              gridInput L_x L_ξ (stepT T n_t) n_ξ n_x G (n - 1) + R) ∧
      gridMaxNorm R ≤ C_tau * stepT T n_t + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2) :
    gridMaxNorm (V n - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n) ≤
      ((1 + imexLipschitzRate L_x L_ξ C_W M_S1 n_x * stepT T n_t) / (1 + γ * stepT T n_t)) *
        gridMaxNorm (V (n - 1) - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star (n - 1)) +
      (stepT T n_t / (1 + γ * stepT T n_t)) *
        (C_tau * stepT T n_t + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2) := by
  have hnt_pos : 0 < n_t := Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hn1) hnt
  set τ : ℝ := stepT T n_t; have hτ_pos : 0 < τ := stepT_pos hT hnt_pos
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_imexMatrix (L_ξ := L_ξ) hγ hν hτ_pos.le hnξ)
  rw [isIMEXSequence_iff] at hV
  obtain ⟨R, hR_eq, hR_norm⟩ := hR
  set Vn := exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n
  set Vp := exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star (n - 1)
  have hVn_step : imexMatrix γ ν τ L_ξ n_ξ * V n =
      V (n - 1) + τ • quadOp W S L_x L_ξ n_ξ n_x (V (n - 1)) +
        τ • gridInput L_x L_ξ τ n_ξ n_x G (n - 1) := by
    have h1 := hV.2 (n - 1); rwa [show n - 1 + 1 = n by omega] at h1
  have herr_eq : V n - Vn = (imexMatrix γ ν τ L_ξ n_ξ)⁻¹ *
      ((V (n - 1) - Vp) +
        τ • (quadOp W S L_x L_ξ n_ξ n_x (V (n - 1)) - quadOp W S L_x L_ξ n_ξ n_x Vp) - τ • R) := by
    have hsub_A : imexMatrix γ ν τ L_ξ n_ξ * (V n - Vn) =
        (V (n - 1) - Vp) +
          τ • (quadOp W S L_x L_ξ n_ξ n_x (V (n - 1)) - quadOp W S L_x L_ξ n_ξ n_x Vp) - τ • R := by
      rw [Matrix.mul_sub, hVn_step, hR_eq, smul_add, smul_add, smul_sub]; abel
    calc V n - Vn = ((imexMatrix γ ν τ L_ξ n_ξ)⁻¹ * imexMatrix γ ν τ L_ξ n_ξ) * (V n - Vn) := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hsub_A]
  rw [herr_eq]
  have hlip := gridMaxNorm_quadOp_sub_le hLx hLξ hnx hnξ hCW hMS1 hW_bound hS_cd hS1 (V (n - 1)) Vp
  have hinner : gridMaxNorm ((V (n - 1) - Vp) +
      τ • (quadOp W S L_x L_ξ n_ξ n_x (V (n - 1)) - quadOp W S L_x L_ξ n_ξ n_x Vp) - τ • R) ≤
      (1 + imexLipschitzRate L_x L_ξ C_W M_S1 n_x * τ) * gridMaxNorm (V (n - 1) - Vp) +
        τ * (C_tau * τ + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2) := by
    calc gridMaxNorm ((V (n - 1) - Vp) +
            τ • (quadOp W S L_x L_ξ n_ξ n_x (V (n - 1)) - quadOp W S L_x L_ξ n_ξ n_x Vp) - τ • R)
        ≤ gridMaxNorm (V (n - 1) - Vp) +
            τ * gridMaxNorm (quadOp W S L_x L_ξ n_ξ n_x (V (n - 1)) -
              quadOp W S L_x L_ξ n_ξ n_x Vp) + τ * gridMaxNorm R := by
          refine ((gridMaxNorm_sub_le _ _).trans
            (add_le_add (gridMaxNorm_add_le _ _) le_rfl)).trans_eq ?_
          simp [gridMaxNorm_smul, abs_of_pos hτ_pos]
      _ ≤ gridMaxNorm (V (n - 1) - Vp) +
            τ * (imexLipschitzRate L_x L_ξ C_W M_S1 n_x * gridMaxNorm (V (n - 1) - Vp)) +
            τ * (C_tau * τ + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2) := by
          have := hlip.1.trans hlip.2; gcongr
      _ = (1 + imexLipschitzRate L_x L_ξ C_W M_S1 n_x * τ) * gridMaxNorm (V (n - 1) - Vp) +
            τ * (C_tau * τ + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2) := by ring
  refine (gridMaxNorm_inv_imexMatrix_mul_le (L_ξ := L_ξ) hγ hν hτ_pos.le hnξ _).trans
    ((mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq ?_)
  ring

private lemma geom_recurrence_bound {E : ℕ → ℝ} {r q : ℝ} (hr : 0 ≤ r)
    (h0 : E 0 = 0) (hstep : ∀ k : ℕ, E (k + 1) ≤ r * E k + q) (n : ℕ) :
    E n ≤ q * ∑ j ∈ Finset.range n, r ^ j := by
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    calc E (k + 1) ≤ r * E k + q := hstep k
      _ ≤ r * (q * ∑ j ∈ Finset.range k, r ^ j) + q :=
          add_le_add (mul_le_mul_of_nonneg_left ih hr) le_rfl
      _ = q * ∑ j ∈ Finset.range (k + 1), r ^ j := by
          rw [Finset.sum_range_succ', mul_add, pow_zero, mul_one, Finset.mul_sum]
          have hsum : r * ∑ x ∈ Finset.range k, q * r ^ x =
              q * ∑ x ∈ Finset.range k, r ^ (x + 1) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [pow_succ]; ring
          linarith

private lemma gridMaxNorm_imex_error_sum_le {γ ν L_x L_ξ T C_W M_S1 C_tau C_h : ℝ}
    {n_ξ n_x n_t : ℕ} {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {V_star : ℝ → ℝ → ℝ → ℝ}
    (hγ : 0 ≤ γ) (hν : 0 ≤ ν) (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hT : 0 < T)
    (hnx : 1 ≤ n_x) (hnξ : 2 ≤ n_ξ) (hCW : 0 < C_W) (hMS1 : 0 < M_S1)
    (hCtau : 0 ≤ C_tau) (hCh : 0 ≤ C_h)
    (hW_bound : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS_cd : ContDiff ℝ 2 S) (hS1 : ∀ u : ℝ, |iteratedDeriv 1 S u| ≤ M_S1)
    {V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ}
    (hV : IsIMEXSequence γ ν (stepT T n_t) L_x L_ξ n_ξ n_x W S
      (gridInput L_x L_ξ (stepT T n_t) n_ξ n_x G)
      (exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star 0) V)
    (hR_all : ∀ {m : ℕ}, 1 ≤ m → m ≤ n_t →
      ∃ R : Matrix (Fin n_ξ) (Fin n_x) ℝ,
        imexMatrix γ ν (stepT T n_t) L_ξ n_ξ * exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star m =
          exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star (m - 1) +
            stepT T n_t •
              (quadOp W S L_x L_ξ n_ξ n_x (exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star (m - 1)) +
                gridInput L_x L_ξ (stepT T n_t) n_ξ n_x G (m - 1) + R) ∧
        gridMaxNorm R ≤ C_tau * stepT T n_t + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2)
    {n : ℕ} (hnt : n ≤ n_t) :
    gridMaxNorm (V n - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n) ≤
      ((stepT T n_t / (1 + γ * stepT T n_t)) *
        (C_tau * stepT T n_t + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2)) *
      ∑ j ∈ Finset.range n,
        ((1 + imexLipschitzRate L_x L_ξ C_W M_S1 n_x * stepT T n_t) /
          (1 + γ * stepT T n_t)) ^ j := by
  have hτ_nn : 0 ≤ stepT T n_t := div_nonneg hT.le (Nat.cast_nonneg n_t)
  have hzeta_nn : 0 ≤ imexLipschitzRate L_x L_ξ C_W M_S1 n_x := by
    dsimp [imexLipschitzRate]; positivity
  let E : ℕ → ℝ := fun k ↦
    if k ≤ n_t then gridMaxNorm (V k - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star k) else 0
  have hV0 : V 0 = exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star 0 := by
    have hV' := hV; rw [isIMEXSequence_iff] at hV'; exact hV'.1
  have hrec := geom_recurrence_bound (E := E)
    (r := (1 + imexLipschitzRate L_x L_ξ C_W M_S1 n_x * stepT T n_t) / (1 + γ * stepT T n_t))
    (q := (stepT T n_t / (1 + γ * stepT T n_t)) *
      (C_tau * stepT T n_t + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2))
    (by positivity) (by simp [E, hV0]) (fun k ↦ by
      dsimp [E]; have := gridMaxNorm_nonneg (V k - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star k)
      split_ifs with hk1 hk2
      · exact gridMaxNorm_imex_error_step hγ hν hLx hLξ hT hnx hnξ hCW hMS1
          hW_bound hS_cd hS1 hV (by omega) hk1 (hR_all (by omega) hk1)
      · omega
      · positivity
      · positivity) n
  have hEn : E n = gridMaxNorm (V n - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n) := by
    simp [E, hnt]
  rwa [← hEn]

private lemma imex_convergence_regime_aux {γ ν L_x L_ξ T C_tau C_h : ℝ} {n_ξ n_x n_t : ℕ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {V_star : ℝ → ℝ → ℝ → ℝ}
    (hγ : 0 < γ) (hT : 0 < T) (hCtau : 0 ≤ C_tau) (hCh : 0 ≤ C_h)
    {V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ}
    (hV : IsIMEXSequence γ ν (stepT T n_t) L_x L_ξ n_ξ n_x W S
      (gridInput L_x L_ξ (stepT T n_t) n_ξ n_x G)
      (exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star 0) V)
    {n : ℕ} (hnt : n ≤ n_t) :
    (n = 0 ∧ gridMaxNorm (V 0 - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star 0) = 0 ∧
      0 ≤ C_tau * stepT T n_t + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2) ∨
    (0 < n ∧ 0 < n_t ∧ 0 < stepT T n_t ∧ 0 < 1 + γ * stepT T n_t ∧
      0 ≤ C_tau * stepT T n_t + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2 ∧
      (n_t : ℝ) * stepT T n_t = T) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · left; have hV' := hV; rw [isIMEXSequence_iff] at hV'
    have hτ_nn : 0 ≤ stepT T n_t := div_nonneg hT.le (Nat.cast_nonneg n_t)
    exact ⟨rfl, by rw [sub_eq_zero.mpr hV'.1, gridMaxNorm_zero], by positivity⟩
  · right; have hnt_pos : 0 < n_t := lt_of_lt_of_le hn_pos hnt
    have hτ_pos := stepT_pos hT hnt_pos
    have hnt_tau : (n_t : ℝ) * stepT T n_t = T := by
      dsimp [stepT_def]; field_simp [(Nat.cast_ne_zero.mpr hnt_pos.ne' : (n_t : ℝ) ≠ 0)]
    exact ⟨hn_pos, hnt_pos, hτ_pos, by positivity, by positivity, hnt_tau⟩

private lemma isRegularIMEXSolution_contDiff_S {γ ν L_x L_ξ T : ℝ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {V₀ : ℝ → ℝ → ℝ} {V_star : ℝ → ℝ → ℝ → ℝ}
    (hreg : IsRegularIMEXSolution γ ν L_x L_ξ T W S G V₀ V_star) : ContDiff ℝ 2 S := by
  obtain ⟨_, _, _, _, ⟨_, _, _, _, hcd, _⟩, _⟩ := hreg; exact hcd

/-- Repaired Lemma 2.3, Regime 1 (Eq. (2.12), `ζ < γ`):
`gridMaxNorm (V n - V_* n) ≤ (1 / (γ - ζ)) * (C_τ * τ + C_h * h^2)`. -/
theorem imex_convergence_lt {γ ν L_x L_ξ T C_W M_S1 : ℝ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {V₀ : ℝ → ℝ → ℝ} {V_star : ℝ → ℝ → ℝ → ℝ}
    (hreg : IsRegularIMEXSolution γ ν L_x L_ξ T W S G V₀ V_star)
    (hγ : 0 < γ) (hν : 0 ≤ ν) (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hT : 0 < T)
    (hCW : 0 < C_W) (hMS1 : 0 < M_S1)
    (hW_bound : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS1 : ∀ u : ℝ, |iteratedDeriv 1 S u| ≤ M_S1) :
    ∃ C_tau C_h : ℝ, 0 < C_tau ∧ 0 ≤ C_h ∧
      ∀ {n_ξ n_x n_t : ℕ}, 1 ≤ n_x → 2 ≤ n_ξ →
        imexLipschitzRate L_x L_ξ C_W M_S1 n_x < γ →
        ∀ {V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ},
          IsIMEXSequence γ ν (stepT T n_t) L_x L_ξ n_ξ n_x W S
            (gridInput L_x L_ξ (stepT T n_t) n_ξ n_x G)
            (exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star 0) V →
          ∀ {n : ℕ}, n ≤ n_t →
            gridMaxNorm (V n - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n) ≤
              (1 / (γ - imexLipschitzRate L_x L_ξ C_W M_S1 n_x)) *
                (C_tau * stepT T n_t + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2) := by
  obtain ⟨C_tau, C_h, hCtau, hCh, htrunc⟩ := imex_exact_truncation hreg hLx hLξ hT
  refine ⟨C_tau, C_h, hCtau, hCh, fun {n_ξ n_x n_t} hnx hnξ hzeta {V} hV {n} hnt ↦ ?_⟩
  set zeta := imexLipschitzRate L_x L_ξ C_W M_S1 n_x
  have hzeta_nn : 0 ≤ zeta := by dsimp [zeta, imexLipschitzRate]; positivity
  have hsub_pos : 0 < γ - zeta := sub_pos.mpr hzeta
  rcases imex_convergence_regime_aux hγ hT hCtau.le hCh hV hnt with
    ⟨rfl, h0, hω⟩ | ⟨_, _, hτ_pos, hden, hω, _⟩
  · rw [h0]; positivity
  · set τ := stepT T n_t; set ω := C_tau * τ + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2
    set r := (1 + zeta * τ) / (1 + γ * τ)
    have hr_nn : 0 ≤ r := div_nonneg (by positivity) hden.le
    have hr_lt_one : r < 1 := by dsimp [r]; rw [div_lt_one hden]; nlinarith
    have hsum_le : ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := by
      rw [geom_sum_eq hr_lt_one.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
      exact div_le_div_of_nonneg_right
        (sub_le_self 1 (pow_nonneg hr_nn n)) (sub_pos.mpr hr_lt_one).le
    calc gridMaxNorm (V n - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n)
        ≤ ((τ / (1 + γ * τ)) * ω) * ∑ j ∈ Finset.range n, r ^ j :=
          gridMaxNorm_imex_error_sum_le hγ.le hν hLx hLξ hT hnx hnξ hCW hMS1
            hCtau.le hCh hW_bound (isRegularIMEXSolution_contDiff_S hreg) hS1 hV
            (htrunc (by omega) hnξ) hnt
      _ ≤ ((τ / (1 + γ * τ)) * ω) * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 / (γ - zeta)) * ω := by
          dsimp [r]; field_simp [hden.ne']
          rw [show 1 + τ * γ - (1 + τ * zeta) = τ * (γ - zeta) by ring]
          field_simp [hτ_pos.ne', hsub_pos.ne']

/-- Repaired Lemma 2.3, Regime 2 (Eq. (2.13), `ζ = γ`):
`gridMaxNorm (V n - V_* n) ≤ (T / (1 + γ * τ)) * (C_τ * τ + C_h * h^2)`. -/
theorem imex_convergence_eq {γ ν L_x L_ξ T C_W M_S1 : ℝ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {V₀ : ℝ → ℝ → ℝ} {V_star : ℝ → ℝ → ℝ → ℝ}
    (hreg : IsRegularIMEXSolution γ ν L_x L_ξ T W S G V₀ V_star)
    (hγ : 0 < γ) (hν : 0 ≤ ν) (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hT : 0 < T)
    (hCW : 0 < C_W) (hMS1 : 0 < M_S1)
    (hW_bound : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS1 : ∀ u : ℝ, |iteratedDeriv 1 S u| ≤ M_S1) :
    ∃ C_tau C_h : ℝ, 0 < C_tau ∧ 0 ≤ C_h ∧
      ∀ {n_ξ n_x n_t : ℕ}, 1 ≤ n_x → 2 ≤ n_ξ →
        imexLipschitzRate L_x L_ξ C_W M_S1 n_x = γ →
        ∀ {V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ},
          IsIMEXSequence γ ν (stepT T n_t) L_x L_ξ n_ξ n_x W S
            (gridInput L_x L_ξ (stepT T n_t) n_ξ n_x G)
            (exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star 0) V →
          ∀ {n : ℕ}, n ≤ n_t →
            gridMaxNorm (V n - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n) ≤
              (T / (1 + γ * stepT T n_t)) *
                (C_tau * stepT T n_t + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2) := by
  obtain ⟨C_tau, C_h, hCtau, hCh, htrunc⟩ := imex_exact_truncation hreg hLx hLξ hT
  refine ⟨C_tau, C_h, hCtau, hCh, fun {n_ξ n_x n_t} hnx hnξ hzeta {V} hV {n} hnt ↦ ?_⟩
  set zeta := imexLipschitzRate L_x L_ξ C_W M_S1 n_x
  rcases imex_convergence_regime_aux hγ hT hCtau.le hCh hV hnt with
    ⟨rfl, h0, hω⟩ | ⟨_, _, hτ_pos, hden, hω, hnt_tau⟩
  · rw [h0]; have : 0 ≤ stepT T n_t := div_nonneg hT.le (Nat.cast_nonneg n_t); positivity
  · set τ := stepT T n_t; set ω := C_tau * τ + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2
    have hr1 : (1 + zeta * τ) / (1 + γ * τ) = 1 := by rw [hzeta]; field_simp [hden.ne']
    calc gridMaxNorm (V n - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n)
        ≤ ((τ / (1 + γ * τ)) * ω) *
            ∑ j ∈ Finset.range n, ((1 + zeta * τ) / (1 + γ * τ)) ^ j :=
          gridMaxNorm_imex_error_sum_le hγ.le hν hLx hLξ hT hnx hnξ hCW hMS1
            hCtau.le hCh hW_bound (isRegularIMEXSolution_contDiff_S hreg) hS1 hV
            (htrunc (by omega) hnξ) hnt
      _ = ((n : ℝ) * τ / (1 + γ * τ)) * ω := by simp [hr1]; ring
      _ ≤ ((n_t : ℝ) * τ / (1 + γ * τ)) * ω := by
          have hn_le : (n : ℝ) ≤ (n_t : ℝ) := Nat.cast_le.mpr hnt; gcongr
      _ = (T / (1 + γ * τ)) * ω := by rw [hnt_tau]

/-- Repaired Lemma 2.3, Regime 3 (Eq. (2.14), `ζ > γ`):
`gridMaxNorm (V n - V_* n) ≤
  ((C_τ * τ + C_h * h^2) / (ζ - γ)) * exp ((ζ - γ) * T / (1 + γ * τ))`. -/
theorem imex_convergence_gt {γ ν L_x L_ξ T C_W M_S1 : ℝ}
    {W : ℝ → ℝ → ℝ → ℝ → ℝ} {S : ℝ → ℝ} {G : ℝ → ℝ → ℝ → ℝ}
    {V₀ : ℝ → ℝ → ℝ} {V_star : ℝ → ℝ → ℝ → ℝ}
    (hreg : IsRegularIMEXSolution γ ν L_x L_ξ T W S G V₀ V_star)
    (hγ : 0 < γ) (hν : 0 ≤ ν) (hLx : 0 < L_x) (hLξ : 0 < L_ξ) (hT : 0 < T)
    (hCW : 0 < C_W) (hMS1 : 0 < M_S1)
    (hW_bound : ∀ x ∈ Set.Icc (-L_x) L_x, ∀ ξ ∈ Set.Icc (-L_ξ) L_ξ,
      ∀ y ∈ Set.Icc (-L_x) L_x, ∀ η ∈ Set.Icc (-L_ξ) L_ξ, |W x ξ y η| ≤ C_W)
    (hS1 : ∀ u : ℝ, |iteratedDeriv 1 S u| ≤ M_S1) :
    ∃ C_tau C_h : ℝ, 0 < C_tau ∧ 0 ≤ C_h ∧
      ∀ {n_ξ n_x n_t : ℕ}, 1 ≤ n_x → 2 ≤ n_ξ →
        γ < imexLipschitzRate L_x L_ξ C_W M_S1 n_x →
        ∀ {V : ℕ → Matrix (Fin n_ξ) (Fin n_x) ℝ},
          IsIMEXSequence γ ν (stepT T n_t) L_x L_ξ n_ξ n_x W S
            (gridInput L_x L_ξ (stepT T n_t) n_ξ n_x G)
            (exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star 0) V →
          ∀ {n : ℕ}, n ≤ n_t →
            gridMaxNorm (V n - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n) ≤
              ((C_tau * stepT T n_t + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2) /
                  (imexLipschitzRate L_x L_ξ C_W M_S1 n_x - γ)) *
                Real.exp ((imexLipschitzRate L_x L_ξ C_W M_S1 n_x - γ) * T /
                  (1 + γ * stepT T n_t)) := by
  obtain ⟨C_tau, C_h, hCtau, hCh, htrunc⟩ := imex_exact_truncation hreg hLx hLξ hT
  refine ⟨C_tau, C_h, hCtau, hCh, fun {n_ξ n_x n_t} hnx hnξ hzeta {V} hV {n} hnt ↦ ?_⟩
  set zeta := imexLipschitzRate L_x L_ξ C_W M_S1 n_x
  have hzeta_nn : 0 ≤ zeta := by dsimp [zeta, imexLipschitzRate]; positivity
  have hsub_pos : 0 < zeta - γ := sub_pos.mpr hzeta
  rcases imex_convergence_regime_aux hγ hT hCtau.le hCh hV hnt with
    ⟨rfl, h0, hω⟩ | ⟨_, _, hτ_pos, hden, hω, hnt_tau⟩
  · rw [h0]; positivity
  · set τ := stepT T n_t; set ω := C_tau * τ + C_h * meshSize L_x L_ξ n_ξ n_x ^ 2
    set r := (1 + zeta * τ) / (1 + γ * τ)
    have hr_nn : 0 ≤ r := div_nonneg (by positivity) hden.le
    have hr_gt_one : 1 < r := by dsimp [r]; rw [one_lt_div hden]; nlinarith
    have hrn_exp : r ^ n ≤ Real.exp ((zeta - γ) * T / (1 + γ * τ)) := by
      have hr_exp : r ≤ Real.exp ((zeta - γ) * τ / (1 + γ * τ)) := by
        rw [show r = (zeta - γ) * τ / (1 + γ * τ) + 1 by
          dsimp [r]; field_simp [hden.ne']; ring]
        exact Real.add_one_le_exp _
      calc r ^ n ≤ (Real.exp ((zeta - γ) * τ / (1 + γ * τ))) ^ n :=
            pow_le_pow_left₀ hr_nn hr_exp n
        _ = Real.exp ((n : ℝ) * ((zeta - γ) * τ / (1 + γ * τ))) :=
            (Real.exp_nat_mul _ n).symm
        _ ≤ Real.exp ((zeta - γ) * T / (1 + γ * τ)) := by
            rw [Real.exp_le_exp]; have hn_le : (n : ℝ) ≤ (n_t : ℝ) := Nat.cast_le.mpr hnt
            calc (n : ℝ) * ((zeta - γ) * τ / (1 + γ * τ))
                = (zeta - γ) * ((n : ℝ) * τ) / (1 + γ * τ) := by ring
              _ ≤ (zeta - γ) * ((n_t : ℝ) * τ) / (1 + γ * τ) := by gcongr
              _ = (zeta - γ) * T / (1 + γ * τ) := by rw [hnt_tau]
    have hsum_le : ∑ j ∈ Finset.range n, r ^ j ≤
        Real.exp ((zeta - γ) * T / (1 + γ * τ)) / (r - 1) := by
      rw [geom_sum_eq hr_gt_one.ne']
      exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hr_gt_one).le
    calc gridMaxNorm (V n - exactGridMatrix L_x L_ξ T n_ξ n_x n_t V_star n)
        ≤ ((τ / (1 + γ * τ)) * ω) * ∑ j ∈ Finset.range n, r ^ j :=
          gridMaxNorm_imex_error_sum_le hγ.le hν hLx hLξ hT hnx hnξ hCW hMS1
            hCtau.le hCh hW_bound (isRegularIMEXSolution_contDiff_S hreg) hS1 hV
            (htrunc (by omega) hnξ) hnt
      _ ≤ ((τ / (1 + γ * τ)) * ω) *
            (Real.exp ((zeta - γ) * T / (1 + γ * τ)) / (r - 1)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (ω / (zeta - γ)) * Real.exp ((zeta - γ) * T / (1 + γ * τ)) := by
          dsimp [r]; field_simp [hden.ne']
          rw [show 1 + τ * zeta - (1 + τ * γ) = τ * (zeta - γ) by ring]
          field_simp [hτ_pos.ne', hsub_pos.ne']

end Convergence

end Papers.arxiv_2003_12761
