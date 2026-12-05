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

public import Papers.lipics_stacs_2020_50.RandomLifts
public import Papers.lipics_stacs_2020_50.SpectralTransfer
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complex Spectral Radius and Nonbacktracking Linkages

Section F.1–F.2 foundational definitions and structural lemmas from Sidhanth Mohanty, Ryan
O'Donnell, and Pedro Paredes, *The SDP Value for Random Two-Eigenvalue CSPs* (LIPIcs STACS 2020,
50:1–50:17, DOI: `10.4230/LIPIcs.STACS.2020.50`):

## Main definitions

- `matrixSpectralRadius`: spectral radius `ρ(M) = sup ({0} ∪ {‖μ‖ : μ ∈ Spec_ℂ(M)})` of a finite
  real matrix.
- `Linkage`: `(2k × 2ℓ)`-nonbacktracking `A`-linkages in the complete bipartite constraint graph
  `K_n` (Definitions 65 & 66), together with `weight`, `edgeSet`, `vertSet`, `graph`
  (Definition 72), `inLift`, `isValid` (Definition 74), `isExternallyTangleFree` (Definition 67),
  `isInternallyTangleFree` (Definition 73), and `isSingletonFree` (Definition 71).

## Main results

- `trace_mul_transpose_pow_nonneg`, `norm_pow_le_trace_pow_mul_transpose_pow`, and
  `matrixSpectralRadius_pow_le_trace`: complex trace inequality `ρ(B)^{2kℓ} ≤ tr((B^ℓ (B^ℓ)ᵀ)^k)`.
- `matrixSpectralRadius_absBaseNomadicMatrix`: `ρ(|B₁|) = α_gr` for `±1`-weighted two-eigenvalue
  atoms.
- `Linkage.isValid_of_inLift`, `Linkage.isInternallyTangleFree_of_external`,
  `Linkage.graph_connected`, `Linkage.card_edgeSet_le`, and `Linkage.card_vertSet_le`.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators Matrix
open Matrix SimpleGraph

/-! ### Complex spectral radius and trace bound -/

/-- Spectral radius `ρ(M) := sup ({0} ∪ {‖μ‖ | ∃ v ≠ 0, M_ℂ v = μ v})` of a finite real matrix. -/
noncomputable def matrixSpectralRadius {α : Type*} [Fintype α] (M : Matrix α α ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ (μ : ℂ) (v : α → ℂ),
    v ≠ 0 ∧ M.map Complex.ofReal *ᵥ v = μ • v ∧ r = ‖μ‖})

private theorem complex_eigenvalue_norm_le_sum_abs {α : Type*} [Fintype α]
    (M : Matrix α α ℝ) {μ : ℂ} {v : α → ℂ} (hv : v ≠ 0)
    (heig : M.map Complex.ofReal *ᵥ v = μ • v) :
    ‖μ‖ ≤ ∑ i : α, ∑ j : α, |M i j| := by
  have hne : (Finset.univ : Finset α).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv
    ext i
    exact absurd (Finset.mem_univ i) (hempty ▸ Finset.notMem_empty i)
  obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image (Finset.univ : Finset α) (fun i ↦ ‖v i‖) hne
  have hvi₀_pos : 0 < ‖v i₀‖ := by
    by_contra hle
    push Not at hle
    apply hv
    ext i
    have hle_i : ‖v i‖ ≤ 0 := (hi₀max i (Finset.mem_univ i)).trans hle
    exact norm_eq_zero.mp (le_antisymm hle_i (norm_nonneg _))
  have hrow : (M.map Complex.ofReal *ᵥ v) i₀ = μ * v i₀ := by
    have := congr_fun heig i₀
    simpa [Pi.smul_apply, smul_eq_mul] using this
  have hmul : ‖μ‖ * ‖v i₀‖ ≤ (∑ j : α, |M i₀ j|) * ‖v i₀‖ := by
    calc ‖μ‖ * ‖v i₀‖ = ‖μ * v i₀‖ := (norm_mul _ _).symm
      _ = ‖∑ j : α, (M i₀ j : ℂ) * v j‖ := by
          rw [← hrow, Matrix.mulVec, dotProduct]; rfl
      _ ≤ ∑ j : α, ‖(M i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : α, |M i₀ j| * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ j : α, |M i₀ j| * ‖v i₀‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j : α, |M i₀ j|) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
  have hrow_le : ‖μ‖ ≤ ∑ j : α, |M i₀ j| := le_of_mul_le_mul_right hmul hvi₀_pos
  exact hrow_le.trans (Finset.single_le_sum
    (f := fun i : α ↦ ∑ j : α, |M i j|)
    (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i₀))

private theorem bddAbove_matrixSpectralRadius_set {α : Type*} [Fintype α] (M : Matrix α α ℝ) :
    BddAbove ({0} ∪ {r : ℝ | ∃ (μ : ℂ) (v : α → ℂ),
      v ≠ 0 ∧ M.map Complex.ofReal *ᵥ v = μ • v ∧ r = ‖μ‖}) := by
  refine ⟨∑ i : α, ∑ j : α, |M i j|, ?_⟩
  rintro r (rfl | ⟨μ, v, hv, heig, rfl⟩)
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  · exact complex_eigenvalue_norm_le_sum_abs M hv heig

/-- The spectral radius `matrixSpectralRadius M` is always nonnegative. -/
theorem matrixSpectralRadius_nonneg {α : Type*} [Fintype α] (M : Matrix α α ℝ) :
    0 ≤ matrixSpectralRadius M := by
  unfold matrixSpectralRadius
  exact le_csSup (bddAbove_matrixSpectralRadius_set M) (Or.inl rfl)

/-- Every complex eigenvalue `μ` of `M` satisfies `‖μ‖ ≤ matrixSpectralRadius M`. -/
theorem norm_le_matrixSpectralRadius_of_eigenvector {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} {μ : ℂ} {v : α → ℂ} (hv : v ≠ 0)
    (heig : M.map Complex.ofReal *ᵥ v = μ • v) :
    ‖μ‖ ≤ matrixSpectralRadius M := by
  unfold matrixSpectralRadius
  exact le_csSup (bddAbove_matrixSpectralRadius_set M) (Or.inr ⟨μ, v, hv, heig, rfl⟩)

/-- Upper-bound characterization of `matrixSpectralRadius M`. -/
theorem matrixSpectralRadius_le_of_forall {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (μ : ℂ) (v : α → ℂ), v ≠ 0 → M.map Complex.ofReal *ᵥ v = μ • v → ‖μ‖ ≤ B) :
    matrixSpectralRadius M ≤ B := by
  unfold matrixSpectralRadius
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨μ, v, hv, heig, rfl⟩)
  · exact hB
  · exact h μ v hv heig

/-- Helper: `tr((M * Mᵀ)^k) = tr((Mᵀ * M)^k)` and `0 ≤ tr((M * Mᵀ)^k)` for any real matrix `M`. -/
private theorem trace_mul_transpose_pow_eq_and_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (k : ℕ) :
    let P : Matrix α α ℝ := Mᵀ * M
    have hP : P.IsHermitian := by
      change (Mᵀ * M)ᴴ = Mᵀ * M
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    Matrix.trace ((M * Mᵀ) ^ k) = ∑ i : α, (hP.eigenvalues i) ^ k ∧
      (∀ i : α, 0 ≤ hP.eigenvalues i) := by
  intro P hP
  have htr_eq : Matrix.trace ((M * Mᵀ) ^ k) = Matrix.trace (P ^ k) := by
    cases k with
    | zero => simp
    | succ m =>
        have hshift : ∀ j : ℕ, (M * Mᵀ) ^ (j + 1) = M * P ^ j * Mᵀ := by
          intro j
          induction j with
          | zero => simp [P]
          | succ j ih =>
              calc (M * Mᵀ) ^ (j + 2) = (M * Mᵀ) ^ (j + 1) * (M * Mᵀ) := pow_succ _ _
                _ = (M * P ^ j * Mᵀ) * (M * Mᵀ) := by rw [ih]
                _ = M * (P ^ j * (Mᵀ * M)) * Mᵀ := by simp only [Matrix.mul_assoc]
                _ = M * P ^ (j + 1) * Mᵀ := by rw [← pow_succ]
        rw [hshift m, Matrix.trace_mul_comm, ← Matrix.mul_assoc, pow_succ']
  have hP_eigs_nn : ∀ i : α, 0 ≤ hP.eigenvalues i := by
    intro i
    let u : α → ℝ := fun j ↦ (hP.eigenvectorBasis i).ofLp j
    have hu_eig : P *ᵥ u = hP.eigenvalues i • u := hP.mulVec_eigenvectorBasis i
    have hdot_u : dotProduct u u = 1 := by
      have h1 := hP.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have h2 : ∑ j : α, (u j) ^ 2 = 1 := by
        have hsq := congr_arg (fun x : ℝ ↦ x ^ 2) h1
        simp only [one_pow] at hsq
        rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)] at hsq
        simpa [u, Real.norm_eq_abs, sq_abs] using hsq
      simpa [dotProduct, sq] using h2
    have hquad : dotProduct u (P *ᵥ u) = ∑ j : α, (M *ᵥ u) j ^ 2 := by
      have h1 : dotProduct u (Mᵀ *ᵥ (M *ᵥ u)) = dotProduct (M *ᵥ u) (M *ᵥ u) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [show P *ᵥ u = Mᵀ *ᵥ (M *ᵥ u) from (Matrix.mulVec_mulVec _ _ _).symm, h1]
      simp [dotProduct, sq]
    have hlhs : dotProduct u (P *ᵥ u) = hP.eigenvalues i := by
      rw [hu_eig, dotProduct_smul, smul_eq_mul, hdot_u, mul_one]
    rw [← hlhs, hquad]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have htr_P : Matrix.trace (P ^ k) = ∑ i : α, (hP.eigenvalues i) ^ k := by
    have hspec := hP.spectral_theorem
    let U : Matrix α α ℝ := (hP.eigenvectorUnitary : Matrix α α ℝ)
    have hUU : U * Uᵀ = 1 := by
      have h1 := Unitary.coe_mul_star_self hP.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    have hU'U : Uᵀ * U = 1 := by
      have h1 := Unitary.coe_star_mul_self hP.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    have hP_eq : P = U * Matrix.diagonal hP.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    have hdiag_pow : ∀ m : ℕ,
        P ^ m = U * Matrix.diagonal (fun i ↦ (hP.eigenvalues i) ^ m) * Uᵀ := by
      intro m
      induction m with
      | zero => simp [hUU]
      | succ m ih =>
          calc P ^ (m + 1) = P ^ m * P := pow_succ _ _
            _ = (U * Matrix.diagonal (fun i ↦ (hP.eigenvalues i) ^ m) * Uᵀ) *
                (U * Matrix.diagonal hP.eigenvalues * Uᵀ) := by rw [ih]; congr 1
            _ = U * (Matrix.diagonal (fun i ↦ (hP.eigenvalues i) ^ m) *
                ((Uᵀ * U) * Matrix.diagonal hP.eigenvalues)) * Uᵀ := by simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun i ↦ (hP.eigenvalues i) ^ (m + 1)) * Uᵀ := by
                rw [hU'U, Matrix.one_mul, Matrix.diagonal_mul_diagonal]; rfl
    rw [hdiag_pow k, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul,
      Matrix.trace_diagonal]
  exact ⟨htr_eq.trans htr_P, hP_eigs_nn⟩

/-- Trace of `(M * Mᵀ)^k` is always nonnegative for any finite real matrix `M`. -/
theorem trace_mul_transpose_pow_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (k : ℕ) :
    0 ≤ Matrix.trace ((M * Mᵀ) ^ k) := by
  obtain ⟨htr, hnn⟩ := trace_mul_transpose_pow_eq_and_nonneg M k
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦ pow_nonneg (hnn i) k

/-- **Complex trace inequality (Lemma 70 core)**: For any real matrix `B`, any `k, ℓ : ℕ`, and any
complex eigenvalue `μ ∈ ℂ` of `B` (`B_ℂ v = μ v`, `v ≠ 0`),
`‖μ‖ ^ (2 * k * ℓ) ≤ tr((B^ℓ * (B^ℓ)ᵀ)^k)`. -/
theorem norm_pow_le_trace_pow_mul_transpose_pow {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (k ℓ : ℕ) {μ : ℂ} {v : α → ℂ} (hv : v ≠ 0)
    (hBeig : B.map Complex.ofReal *ᵥ v = μ • v) :
    ‖μ‖ ^ (2 * k * ℓ) ≤ Matrix.trace ((B ^ ℓ * (B ^ ℓ)ᵀ) ^ k) := by
  have hmap_one : (1 : Matrix α α ℝ).map Complex.ofReal = 1 := by
    ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  have hmap_mul : ∀ X Y : Matrix α α ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun X Y ↦ by
    ext i j; simp [Matrix.mul_apply]
  have hBpow : ∀ m : ℕ, (B ^ m).map Complex.ofReal *ᵥ v = (μ ^ m) • v := by
    intro m
    induction m with
    | zero =>
        rw [pow_zero, hmap_one, pow_zero, Matrix.one_mulVec, one_smul]
    | succ m ih =>
        rw [pow_succ', hmap_mul, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBeig,
          smul_smul, ← pow_succ]
  let M : Matrix α α ℝ := B ^ ℓ
  let P : Matrix α α ℝ := Mᵀ * M
  have hP : P.IsHermitian := by
    change (Mᵀ * M)ᴴ = Mᵀ * M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  obtain ⟨htr, hnn⟩ := trace_mul_transpose_pow_eq_and_nonneg M k
  have hstar_re : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have hnorm_v : 0 < ∑ i : α, ‖v i‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : ∑ i : α, ‖v i‖ ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    apply hv
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖v j‖)).mp h0 i
      (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hex_eig : ∃ i : α, ‖μ‖ ^ (2 * ℓ) ≤ hP.eigenvalues i := by
    by_contra hall
    push Not at hall
    let U : Matrix α α ℝ := (hP.eigenvectorUnitary : Matrix α α ℝ)
    have hUU : U * Uᵀ = 1 := by
      have h1 := Unitary.coe_mul_star_self hP.eigenvectorUnitary
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    have hP_eq : P = U * Matrix.diagonal hP.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hP.spectral_theorem
    let UC : Matrix α α ℂ := U.map Complex.ofReal
    let w : α → ℂ := (Uᵀ).map Complex.ofReal *ᵥ v
    have hdot_sym : ∀ (X : Matrix α α ℝ) (x : α → ℂ),
        star x ⬝ᵥ (Xᵀ * X).map Complex.ofReal *ᵥ x =
          star (X.map Complex.ofReal *ᵥ x) ⬝ᵥ (X.map Complex.ofReal *ᵥ x) := by
      intro X x
      have hX' : (Xᵀ).map Complex.ofReal = (X.map Complex.ofReal)ᴴ := by
        ext i j; simp [Matrix.conjTranspose_apply]
      rw [hmap_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hX']
      congr 1
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
    have hw_norm : ∑ i : α, ‖w i‖ ^ 2 = ∑ i : α, ‖v i‖ ^ 2 := by
      have h1 : star w ⬝ᵥ w = star v ⬝ᵥ v := by
        have h2 := hdot_sym Uᵀ v
        rw [Matrix.transpose_transpose, hUU, hmap_one, Matrix.one_mulVec] at h2
        exact h2.symm
      have hre := congr_arg Complex.re h1
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, hstar_re] at hre
      exact hre
    have hray_v : (star v ⬝ᵥ P.map Complex.ofReal *ᵥ v).re =
        ‖μ‖ ^ (2 * ℓ) * ∑ i : α, ‖v i‖ ^ 2 := by
      rw [hdot_sym M v, hBpow ℓ]
      simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum, hstar_re,
        norm_mul, norm_pow, mul_pow]
      rw [← Finset.mul_sum, ← pow_mul, mul_comm ℓ 2]
    have hray_w : (star v ⬝ᵥ P.map Complex.ofReal *ᵥ v).re =
        ∑ i : α, hP.eigenvalues i * ‖w i‖ ^ 2 := by
      have h1 : P.map Complex.ofReal =
          UC * Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) * (Uᵀ).map Complex.ofReal := by
        conv_lhs => rw [hP_eq]
        rw [hmap_mul, hmap_mul]
        congr 2
        ext i j; simp only [Matrix.map_apply, Matrix.diagonal_apply]; split_ifs <;> simp
      have h2 : star v ⬝ᵥ P.map Complex.ofReal *ᵥ v =
          star w ⬝ᵥ Matrix.diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) *ᵥ w := by
        rw [h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        congr 1
        ext j
        simp [w, UC, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [h2]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : star (w i) * ((hP.eigenvalues i : ℂ) * w i) =
          (hP.eigenvalues i : ℂ) * (star (w i) * w i) := by ring
      rw [this, Complex.re_ofReal_mul, hstar_re]
    have hstrict : ∑ i : α, hP.eigenvalues i * ‖w i‖ ^ 2 <
        ‖μ‖ ^ (2 * ℓ) * ∑ i : α, ‖w i‖ ^ 2 := by
      rw [Finset.mul_sum]
      have hne_w : ∃ i : α, 0 < ‖w i‖ ^ 2 := by
        by_contra h0
        push Not at h0
        have hsum0 : ∑ i : α, ‖w i‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ le_antisymm (h0 i) (sq_nonneg _)
        linarith [hw_norm, hnorm_v]
      obtain ⟨i₀, hi₀⟩ := hne_w
      refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hall i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right (hall i₀) hi₀⟩
    rw [hw_norm] at hstrict
    linarith [hray_w, hray_v]
  obtain ⟨i₀, hi₀⟩ := hex_eig
  rw [htr]
  calc ‖μ‖ ^ (2 * k * ℓ) = (‖μ‖ ^ (2 * ℓ)) ^ k := by rw [← pow_mul]; congr 1; ring
    _ ≤ (hP.eigenvalues i₀) ^ k := pow_le_pow_left₀ (by positivity) hi₀ k
    _ ≤ ∑ i : α, (hP.eigenvalues i) ^ k :=
        Finset.single_le_sum (fun i _ ↦ pow_nonneg (hnn i) k) (Finset.mem_univ i₀)

/-- Spectral-radius trace bound: `ρ(B)^{2kℓ} ≤ tr((B^ℓ (B^ℓ)ᵀ)^k)` for `1 ≤ k`, `1 ≤ ℓ`. -/
theorem matrixSpectralRadius_pow_le_trace {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    (matrixSpectralRadius B) ^ (2 * k * ℓ) ≤ Matrix.trace ((B ^ ℓ * (B ^ ℓ)ᵀ) ^ k) := by
  have htr_nn : 0 ≤ Matrix.trace ((B ^ ℓ * (B ^ ℓ)ᵀ) ^ k) :=
    trace_mul_transpose_pow_nonneg (B ^ ℓ) k
  have hk0 : 0 < k := by omega
  have hℓ0 : 0 < ℓ := by omega
  have hpos : (0 : ℝ) < ((2 * k * ℓ : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < 2 * k * ℓ)
  have hle_root : matrixSpectralRadius B ≤
      (Matrix.trace ((B ^ ℓ * (B ^ ℓ)ᵀ) ^ k)) ^ (((2 * k * ℓ : ℕ) : ℝ)⁻¹) := by
    refine matrixSpectralRadius_le_of_forall (Real.rpow_nonneg htr_nn _) fun μ v hv hBeig ↦ ?_
    have hpow := norm_pow_le_trace_pow_mul_transpose_pow B k ℓ hv hBeig
    calc ‖μ‖ = (‖μ‖ ^ ((2 * k * ℓ : ℕ) : ℝ)) ^ (((2 * k * ℓ : ℕ) : ℝ)⁻¹) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpos.ne', Real.rpow_one]
      _ = (‖μ‖ ^ (2 * k * ℓ)) ^ (((2 * k * ℓ : ℕ) : ℝ)⁻¹) := by rw [Real.rpow_natCast]
      _ ≤ (Matrix.trace ((B ^ ℓ * (B ^ ℓ)ᵀ) ^ k)) ^ (((2 * k * ℓ : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) hpow (inv_nonneg.mpr hpos.le)
  calc (matrixSpectralRadius B) ^ (2 * k * ℓ)
      ≤ ((Matrix.trace ((B ^ ℓ * (B ^ ℓ)ᵀ) ^ k)) ^ (((2 * k * ℓ : ℕ) : ℝ)⁻¹)) ^ (2 * k * ℓ) :=
        pow_le_pow_left₀ (matrixSpectralRadius_nonneg B) hle_root _
    _ = ((Matrix.trace ((B ^ ℓ * (B ^ ℓ)ᵀ) ^ k)) ^ (((2 * k * ℓ : ℕ) : ℝ)⁻¹)) ^
          ((2 * k * ℓ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ = Matrix.trace ((B ^ ℓ * (B ^ ℓ)ᵀ) ^ k) := by
        rw [← Real.rpow_mul htr_nn, inv_mul_cancel₀ hpos.ne', Real.rpow_one]

/-- For `±1`-weighted two-eigenvalue atoms `A` with at least one base dart,
`ρ(|B₁|) = α_gr = (c - 1)(-λ₁ λ₂)`. -/
theorem matrixSpectralRadius_absBaseNomadicMatrix {r c : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {lam₁ lam₂ : ℝ}
    (hA : ∀ j, IsTwoEigenvalueAtom (A j) lam₁ lam₂)
    (hpm : ∀ j, IsPmOneMatrix (A j)) (hc : 1 ≤ c)
    (hne : Nonempty (InstanceDart (n := 1) A)) :
    matrixSpectralRadius (absBaseNomadicMatrix A) = alphaGr lam₁ lam₂ c := by
  have hα_nn : 0 ≤ alphaGr lam₁ lam₂ c := by
    rw [alphaGr_eq]
    have hprod : 0 ≤ -(lam₁ * lam₂) := by
      obtain ⟨d⟩ := hne
      have hsq := (hA d.grp).sum_sq_eq d.src
      rw [← hsq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc1 : (0 : ℝ) ≤ (c : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      linarith
    exact mul_nonneg hc1 hprod
  apply le_antisymm
  · refine matrixSpectralRadius_le_of_forall hα_nn fun μ v hv hBeig ↦ ?_
    have huniv : (Finset.univ : Finset (InstanceDart (n := 1) A)).Nonempty :=
      Finset.univ_nonempty_iff.mpr hne
    obtain ⟨d₀, _, hd₀max⟩ := Finset.exists_max_image Finset.univ (fun d ↦ ‖v d‖) huniv
    have hvd₀_pos : 0 < ‖v d₀‖ := by
      by_contra hle; push Not at hle; apply hv; ext d
      exact norm_eq_zero.mp (le_antisymm ((hd₀max d (Finset.mem_univ _)).trans hle) (norm_nonneg _))
    have hrow : ((absBaseNomadicMatrix A).map Complex.ofReal *ᵥ v) d₀ = μ * v d₀ := by
      simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hBeig d₀
    have hmul : ‖μ‖ * ‖v d₀‖ ≤ alphaGr lam₁ lam₂ c * ‖v d₀‖ := by
      calc ‖μ‖ * ‖v d₀‖ = ‖μ * v d₀‖ := (norm_mul _ _).symm
        _ = ‖∑ d₂, (absBaseNomadicMatrix A d₀ d₂ : ℂ) * v d₂‖ := by
            rw [← hrow, Matrix.mulVec, dotProduct]; rfl
        _ ≤ ∑ d₂, ‖(absBaseNomadicMatrix A d₀ d₂ : ℂ) * v d₂‖ := norm_sum_le _ _
        _ = ∑ d₂, absBaseNomadicMatrix A d₀ d₂ * ‖v d₂‖ := by
            refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
            have hnn : 0 ≤ absBaseNomadicMatrix A d₀ d₂ := by
              rw [absBaseNomadicMatrix_apply]; split_ifs <;> norm_num
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
        _ ≤ ∑ d₂, absBaseNomadicMatrix A d₀ d₂ * ‖v d₀‖ := by
            refine Finset.sum_le_sum fun d₂ _ ↦ mul_le_mul_of_nonneg_left
              (hd₀max d₂ (Finset.mem_univ _)) ?_
            rw [absBaseNomadicMatrix_apply]; split_ifs <;> norm_num
        _ = (∑ d₂, absBaseNomadicMatrix A d₀ d₂) * ‖v d₀‖ := (Finset.sum_mul _ _ _).symm
        _ = alphaGr lam₁ lam₂ c * ‖v d₀‖ := by rw [absBaseNomadicMatrix_rowSum hA hpm d₀]
    exact le_of_mul_le_mul_right hmul hvd₀_pos
  · have hones_ne : (fun _ : InstanceDart (n := 1) A ↦ (1 : ℂ)) ≠ 0 := by
      intro h; obtain ⟨d⟩ := hne
      have := congr_fun h d; simp at this
    have heig : (absBaseNomadicMatrix A).map Complex.ofReal *ᵥ
        (fun _ : InstanceDart (n := 1) A ↦ (1 : ℂ)) =
        (alphaGr lam₁ lam₂ c : ℂ) • (fun _ ↦ (1 : ℂ)) := by
      ext d
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_one, Pi.smul_apply, smul_eq_mul]
      rw [← Complex.ofReal_sum, absBaseNomadicMatrix_rowSum hA hpm d]
    have hle := norm_le_matrixSpectralRadius_of_eigenvector hones_ne heig
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα_nn] using hle

/-! ### `(2k × 2ℓ)`-nonbacktracking `A`-linkages (Definitions 65–67, 71–74) -/

/-- A `(2k × 2ℓ)`-nonbacktracking `A`-linkage in the complete lifted constraint graph `K_n`
(Definitions 65 & 66). Segment `s : Fin (2 * k)` traverses variable vertices `varVert s 0, ...,
varVert s (ℓ + 1)` and constraint vertices `conVert s 0, ..., conVert s ℓ`, with spur wraparound
`(varVert (s + 1) 0, conVert (s + 1) 0, varVert (s + 1) 1) = (varVert s (ℓ + 1), conVert s ℓ,
varVert s ℓ)`. -/
@[ext]
structure Linkage {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (n k ℓ : ℕ) where
  /-- Variable vertices visited along each of the `2k` segments. -/
  varVert : Fin (2 * k) → Fin (ℓ + 2) → Fin r × Fin n
  /-- Constraint vertices visited along each of the `2k` segments. -/
  conVert : Fin (2 * k) → Fin (ℓ + 1) → Fin c × Fin n
  /-- Every variable-constraint-variable step uses a nonzero edge of the corresponding atom. -/
  atom_adj : ∀ (s : Fin (2 * k)) (t : Fin (ℓ + 1)),
    A (conVert s t).1 (varVert s t.castSucc).1 (varVert s t.succ).1 ≠ 0
  /-- Nonbacktracking between consecutive constraint steps within each segment. -/
  nb_var : ∀ (s : Fin (2 * k)) (t : Fin ℓ),
    (conVert s t.castSucc).1 ≠ (conVert s t.succ).1
  /-- Spur wraparound on the first variable vertex of segment `s + 1 mod 2k`. -/
  spur_var0 : ∀ (s : Fin (2 * k)) (hk : 0 < 2 * k),
    varVert ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk⟩ 0 = varVert s ⟨ℓ + 1, by omega⟩
  /-- Spur wraparound on the first constraint vertex of segment `s + 1 mod 2k`. -/
  spur_con : ∀ (s : Fin (2 * k)) (hk : 0 < 2 * k),
    conVert ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk⟩ 0 = conVert s ⟨ℓ, by omega⟩
  /-- Spur wraparound on the second variable vertex of segment `s + 1 mod 2k`. -/
  spur_var1 : ∀ (s : Fin (2 * k)) (hk : 0 < 2 * k),
    varVert ⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk⟩ ⟨1, by omega⟩ = varVert s ⟨ℓ, by omega⟩

noncomputable instance {r c : ℕ} (A : Fin c → Matrix (Fin r) (Fin r) ℝ) (n k ℓ : ℕ) :
    Fintype (Linkage A n k ℓ) := by
  classical
  refine Fintype.ofInjective (fun C : Linkage A n k ℓ ↦ (C.varVert, C.conVert)) ?_
  intro C₁ C₂ h
  have h1 : C₁.varVert = C₂.varVert := congr_arg Prod.fst h
  have h2 : C₁.conVert = C₂.conVert := congr_arg Prod.snd h
  exact Linkage.ext h1 h2

/-- Weight `wt(C)` of a linkage `C` under signing `ξ`: product of the signed atom weights over all
non-spur steps `1 ≤ t ≤ ℓ - 1` (Definition 65 / 66). -/
def Linkage.weight {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (ξ : SignAssignment r c n) : ℝ :=
  ∏ s : Fin (2 * k), ∏ t : Fin (ℓ - 1),
    signedAtomWeight A ξ (C.conVert s ⟨t.1 + 1, by omega⟩).1 (C.conVert s ⟨t.1 + 1, by omega⟩).2
      (C.varVert s ⟨t.1 + 1, by omega⟩).1 (C.varVert s ⟨t.1 + 2, by omega⟩).1

/-- Formula for `Linkage.weight`. -/
theorem Linkage.weight_eq {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (ξ : SignAssignment r c n) :
    C.weight ξ =
      ∏ s : Fin (2 * k), ∏ t : Fin (ℓ - 1),
        signedAtomWeight A ξ (C.conVert s ⟨t.1 + 1, by omega⟩).1 (C.conVert s ⟨t.1 + 1, by omega⟩).2
          (C.varVert s ⟨t.1 + 1, by omega⟩).1 (C.varVert s ⟨t.1 + 2, by omega⟩).1 := by
  unfold Linkage.weight; rfl

/-- For `±1`-weighted atoms, every linkage has `|wt(C)| = 1` (in particular `wt(C) ≤ 1`). -/
theorem Linkage.weight_sq_eq_one {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hpm : ∀ j, IsPmOneMatrix (A j)) (C : Linkage A n k ℓ) (ξ : SignAssignment r c n) :
    (C.weight ξ) ^ 2 = 1 := by
  unfold Linkage.weight
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun s _ ↦ ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun t _ ↦ ?_
  rw [signedAtomWeight_eq]
  let t1 : Fin (ℓ + 1) := ⟨t.1 + 1, by omega⟩
  have hnz : A (C.conVert s t1).1 (C.varVert s ⟨t.1 + 1, by omega⟩).1
      (C.varVert s ⟨t.1 + 2, by omega⟩).1 ≠ 0 := C.atom_adj s t1
  have hAsq : (A (C.conVert s t1).1 (C.varVert s ⟨t.1 + 1, by omega⟩).1
      (C.varVert s ⟨t.1 + 2, by omega⟩).1) ^ 2 = 1 := by
    rcases (isPmOneMatrix_iff.mp (hpm _)) (C.varVert s ⟨t.1 + 1, by omega⟩).1
        (C.varVert s ⟨t.1 + 2, by omega⟩).1 with h0 | h1 | hm1
    · exact absurd h0 hnz
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have h1 : (((ξ (C.conVert s t1) (C.varVert s ⟨t.1 + 1, by omega⟩).1 : ℤ) : ℝ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (ξ (C.conVert s t1) (C.varVert s ⟨t.1 + 1, by omega⟩).1) with
      h | h <;> simp [h]
  have h2 : (((ξ (C.conVert s t1) (C.varVert s ⟨t.1 + 2, by omega⟩).1 : ℤ) : ℝ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (ξ (C.conVert s t1) (C.varVert s ⟨t.1 + 2, by omega⟩).1) with
      h | h <;> simp [h]
  rw [mul_pow, mul_pow, h1, h2, hAsq]
  norm_num

/-- Undirected bipartite edge set `E(C)` traversed by a linkage `C` (Definition 72). -/
def Linkage.edgeSet {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) : Finset (BipartiteEdge r c n) :=
  (Finset.univ.biUnion fun s : Fin (2 * k) ↦
    Finset.univ.biUnion fun t : Fin (ℓ + 1) ↦
      {(C.varVert s t.castSucc, C.conVert s t), (C.varVert s t.succ, C.conVert s t)})

/-- Membership characterization for `Linkage.edgeSet`. -/
theorem Linkage.mem_edgeSet_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (e : BipartiteEdge r c n) :
    e ∈ C.edgeSet ↔ ∃ (s : Fin (2 * k)) (t : Fin (ℓ + 1)),
      e = (C.varVert s t.castSucc, C.conVert s t) ∨ e = (C.varVert s t.succ, C.conVert s t) := by
  unfold Linkage.edgeSet
  simp [Finset.mem_biUnion]

/-- Vertex set `V(C)` visited by a linkage `C` (Definition 72). -/
def Linkage.vertSet {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) : Finset (ConstraintVertex r c n) :=
  (Finset.univ.biUnion fun s : Fin (2 * k) ↦
    Finset.univ.biUnion fun t : Fin (ℓ + 1) ↦
      {Sum.inl (C.varVert s t.castSucc), Sum.inr (C.conVert s t), Sum.inl (C.varVert s t.succ)})

/-- Membership characterization for `Linkage.vertSet`. -/
theorem Linkage.mem_vertSet_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (v : ConstraintVertex r c n) :
    v ∈ C.vertSet ↔ ∃ (s : Fin (2 * k)) (t : Fin (ℓ + 1)),
      v = Sum.inl (C.varVert s t.castSucc) ∨
      v = Sum.inr (C.conVert s t) ∨
      v = Sum.inl (C.varVert s t.succ) := by
  unfold Linkage.vertSet
  simp [Finset.mem_biUnion]

/-- Undirected bipartite graph `G(C)` induced by `E(C)` on `V(C)` (Definition 72). -/
def Linkage.graph {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) : SimpleGraph C.vertSet where
  Adj u v := match u.1, v.1 with
    | Sum.inl ia, Sum.inr jb => (ia, jb) ∈ C.edgeSet
    | Sum.inr jb, Sum.inl ia => (ia, jb) ∈ C.edgeSet
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases hu : u.1 <;> cases hv : v.1 <;> simp_all⟩
  loopless := ⟨fun u h ↦ by cases hu : u.1 <;> simp_all⟩

/-- Adjacency characterization for `Linkage.graph`. -/
theorem Linkage.graph_adj_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (u v : C.vertSet) :
    C.graph.Adj u v ↔
      (∃ ia jb, u.1 = Sum.inl ia ∧ v.1 = Sum.inr jb ∧ (ia, jb) ∈ C.edgeSet) ∨
      (∃ jb ia, u.1 = Sum.inr jb ∧ v.1 = Sum.inl ia ∧ (ia, jb) ∈ C.edgeSet) := by
  unfold Linkage.graph
  dsimp only
  cases hu : u.1 <;> cases hv : v.1 <;> simp_all

/-- A linkage `C` appears in the lifted constraint graph `H` iff `E(C) ⊆ E(H)`. -/
def Linkage.inLift {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (H : ConstraintLift r c n) : Prop :=
  H.containsEdgeSet C.edgeSet

/-- Equivalent formulation of `Linkage.inLift` as `H.containsEdgeSet C.edgeSet`. -/
theorem Linkage.inLift_iff_containsEdgeSet {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (H : ConstraintLift r c n) :
    C.inLift H ↔ H.containsEdgeSet C.edgeSet :=
  Iff.rfl

/-- Segmentwise characterization of `Linkage.inLift`. -/
theorem Linkage.inLift_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (H : ConstraintLift r c n) :
    C.inLift H ↔
      ∀ (s : Fin (2 * k)) (t : Fin (ℓ + 1)),
        H (C.varVert s t.castSucc).1 (C.conVert s t).1 (C.varVert s t.castSucc).2 =
          (C.conVert s t).2 ∧
        H (C.varVert s t.succ).1 (C.conVert s t).1 (C.varVert s t.succ).2 =
          (C.conVert s t).2 := by
  rw [Linkage.inLift_iff_containsEdgeSet, ConstraintLift.containsEdgeSet_iff]
  constructor
  · intro h s t
    exact ⟨h _ ((C.mem_edgeSet_iff _).mpr ⟨s, t, Or.inl rfl⟩),
      h _ ((C.mem_edgeSet_iff _).mpr ⟨s, t, Or.inr rfl⟩)⟩
  · intro h e he
    obtain ⟨s, t, rfl | rfl⟩ := (C.mem_edgeSet_iff e).mp he
    · exact (h s t).1
    · exact (h s t).2

/-- A linkage `C` is *valid* iff `E(C)` is a valid partial-matching edge set (Definition 74). -/
def Linkage.isValid {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) : Prop :=
  IsValidBipartiteEdgeSet C.edgeSet

/-- Characterization of `Linkage.isValid`. -/
theorem Linkage.isValid_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) :
    C.isValid ↔ IsValidBipartiteEdgeSet C.edgeSet :=
  Iff.rfl

/-- Any linkage appearing in an `n`-lift `H` is automatically valid. -/
theorem Linkage.isValid_of_inLift {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    {C : Linkage A n k ℓ} {H : ConstraintLift r c n} (hin : C.inLift H) :
    C.isValid := by
  unfold Linkage.isValid
  rw [isValidBipartiteEdgeSet_iff]
  intro e₁ he₁ e₂ he₂
  have h1 := hin e₁ he₁
  have h2 := hin e₂ he₂
  constructor
  · rintro ⟨h11, h12⟩
    rw [← h1, ← h2, congr_arg Prod.fst h11, congr_arg Prod.snd h11, h12]
  · rintro ⟨h21, h11⟩
    rw [h11, congr_arg Prod.fst h21, congr_arg Prod.snd h21] at h1
    exact (H e₂.1.1 e₂.2.1).injective (h1.trans h2.symm)

/-- A linkage `C` is *externally `ℓ`-tangle-free* within `H` iff every vertex of `V(C)` is
`ℓ`-tangle-free in `H.bipartiteGraph` (Definition 67). -/
def Linkage.isExternallyTangleFree {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (H : ConstraintLift r c n) : Prop :=
  ∀ v ∈ C.vertSet, IsVertexTangleFree H.bipartiteGraph ℓ v

/-- Characterization of `Linkage.isExternallyTangleFree`. -/
theorem Linkage.isExternallyTangleFree_iff {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) (H : ConstraintLift r c n) :
    C.isExternallyTangleFree H ↔ ∀ v ∈ C.vertSet, IsVertexTangleFree H.bipartiteGraph ℓ v :=
  Iff.rfl

/-- A linkage `C` is *internally `ℓ`-tangle-free* iff `G(C)` is `ℓ`-tangle-free (Definition 73). -/
def Linkage.isInternallyTangleFree {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) : Prop :=
  IsTangleFree C.graph ℓ

/-- Characterization of `Linkage.isInternallyTangleFree`. -/
theorem Linkage.isInternallyTangleFree_iff {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} (C : Linkage A n k ℓ) :
    C.isInternallyTangleFree ↔ IsTangleFree C.graph ℓ :=
  Iff.rfl

/-- If `C` appears in `H` and is externally `ℓ`-tangle-free in `H`, then `C` is internally
`ℓ`-tangle-free. -/
theorem Linkage.isInternallyTangleFree_of_external {r c n k ℓ : ℕ}
    {A : Fin c → Matrix (Fin r) (Fin r) ℝ} {C : Linkage A n k ℓ} {H : ConstraintLift r c n}
    (hin : C.inLift H) (hext : C.isExternallyTangleFree H) :
    C.isInternallyTangleFree := by
  rw [Linkage.isInternallyTangleFree, isTangleFree_iff]
  intro v
  rw [isVertexTangleFree_iff]
  dsimp only
  intro u₁ u₂ p₁ p₂ hp₁ hp₂ e
  have hv_ext := (isVertexTangleFree_iff H.bipartiteGraph ℓ v.1).mp (hext v.1 v.2)
  dsimp only at hv_ext
  let hom : C.graph →g H.bipartiteGraph :=
    ⟨Subtype.val, fun {a b} hab ↦ by
      rcases (C.graph_adj_iff a b).mp hab with
        ⟨ia, jb, ha, hb, heE⟩ | ⟨jb, ia, ha, hb, heE⟩
      · rw [ha, hb]; exact hin _ heE
      · rw [ha, hb]; exact hin _ heE⟩
  let ballC : Set C.vertSet := {u | C.graph.Reachable v u ∧ C.graph.dist v u ≤ 4 * ℓ}
  let ballH : Set (ConstraintVertex r c n) :=
    {u | H.bipartiteGraph.Reachable v.1 u ∧ H.bipartiteGraph.dist v.1 u ≤ 4 * ℓ}
  have hmemH : ∀ x : ballC, x.1.1 ∈ ballH := fun x ↦ by
    obtain ⟨w, hw⟩ := x.2.1.exists_walk_length_eq_dist
    refine ⟨⟨w.map hom⟩, ?_⟩
    calc H.bipartiteGraph.dist v.1 x.1.1 ≤ (w.map hom).length :=
          H.bipartiteGraph.dist_le (w.map hom)
      _ = w.length := SimpleGraph.Walk.length_map hom w
      _ = C.graph.dist v x.1 := hw
      _ ≤ 4 * ℓ := x.2.2
  let emb : C.graph.induce ballC →g H.bipartiteGraph.induce ballH :=
    ⟨fun x ↦ ⟨x.1.1, hmemH x⟩, fun h ↦ hom.map_rel h⟩
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Subtype.ext (Subtype.ext (congr_arg (fun z : ballH ↦ z.1) h))
  have hiff := hv_ext (emb u₁) (emb u₂) (p₁.map emb) (p₂.map emb) (hp₁.map hemb_inj)
    (hp₂.map hemb_inj) (Sym2.map Subtype.val e)
  have hmap_edges : ∀ {u : ballC} (p : (C.graph.induce ballC).Walk u u),
      (p.map emb).edges.map (Sym2.map Subtype.val) =
        (p.edges.map (Sym2.map Subtype.val)).map (Sym2.map Subtype.val) := by
    intro u p
    rw [SimpleGraph.Walk.edges_map, List.map_map, List.map_map]
    refine List.map_congr_left fun x _ ↦ ?_
    induction x using Sym2.ind with | _ a b => rfl
  rw [hmap_edges p₁, hmap_edges p₂] at hiff
  have hinj_s : Function.Injective (Sym2.map (Subtype.val : C.vertSet → ConstraintVertex r c n)) :=
    Sym2.map.injective Subtype.val_injective
  rw [List.mem_map_of_injective hinj_s, List.mem_map_of_injective hinj_s] at hiff
  exact hiff

/-- A linkage `C` is *singleton-free* if no constraint vertex is passed through at exact
multiplicity `1` (Definition 71). -/
def Linkage.isSingletonFree {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) : Prop :=
  ∀ f : Fin c × Fin n,
    (Finset.univ.filter fun p : Fin (2 * k) × Fin (ℓ + 1) ↦ C.conVert p.1 p.2 = f).card ≠ 1

/-- Characterization of `Linkage.isSingletonFree`. -/
theorem Linkage.isSingletonFree_iff {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) :
    C.isSingletonFree ↔ ∀ f : Fin c × Fin n,
      (Finset.univ.filter fun p : Fin (2 * k) × Fin (ℓ + 1) ↦ C.conVert p.1 p.2 = f).card ≠ 1 :=
  Iff.rfl

/-- `G(C)` is always connected for `k ≥ 1`. -/
theorem Linkage.graph_connected {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hk : 1 ≤ k) (C : Linkage A n k ℓ) :
    C.graph.Connected := by
  have hk2 : 0 < 2 * k := by omega
  let varV (s : Fin (2 * k)) (t : Fin (ℓ + 2)) : C.vertSet :=
    ⟨Sum.inl (C.varVert s t), by
      by_cases ht : t.1 < ℓ + 1
      · exact (C.mem_vertSet_iff _).mpr ⟨s, ⟨t.1, ht⟩, Or.inl rfl⟩
      · have hteq : t = (⟨ℓ, Nat.lt_succ_self ℓ⟩ : Fin (ℓ + 1)).succ := Fin.ext (by simp; omega)
        exact (C.mem_vertSet_iff _).mpr
          ⟨s, ⟨ℓ, Nat.lt_succ_self ℓ⟩, Or.inr (Or.inr (by rw [hteq]))⟩⟩
  let conV (s : Fin (2 * k)) (t : Fin (ℓ + 1)) : C.vertSet :=
    ⟨Sum.inr (C.conVert s t), (C.mem_vertSet_iff _).mpr ⟨s, t, Or.inr (Or.inl rfl)⟩⟩
  let v0 : C.vertSet := varV ⟨0, hk2⟩ 0
  have hstep_var : ∀ (s : Fin (2 * k)) (t : Fin (ℓ + 1)),
      C.graph.Reachable (varV s t.castSucc) (conV s t) ∧
      C.graph.Reachable (conV s t) (varV s t.succ) := by
    intro s t
    refine ⟨SimpleGraph.Adj.reachable ?_, SimpleGraph.Adj.reachable ?_⟩
    · rw [C.graph_adj_iff]
      exact Or.inl ⟨_, _, rfl, rfl, (C.mem_edgeSet_iff _).mpr ⟨s, t, Or.inl rfl⟩⟩
    · rw [C.graph_adj_iff]
      exact Or.inr ⟨_, _, rfl, rfl, (C.mem_edgeSet_iff _).mpr ⟨s, t, Or.inr rfl⟩⟩
  have hseg : ∀ (s : Fin (2 * k)) (t : ℕ) (ht : t ≤ ℓ + 1),
      C.graph.Reachable (varV s 0) (varV s ⟨t, by omega⟩) := by
    intro s t ht
    induction t with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ t ih =>
        have h1 := ih (by omega)
        have h2 := hstep_var s ⟨t, by omega⟩
        have hstep := h2.1.trans h2.2
        exact h1.trans hstep
  have hreach_start : ∀ (m : ℕ) (hm : m < 2 * k),
      C.graph.Reachable v0 (varV ⟨m, hm⟩ 0) := by
    intro m hm
    induction m with
    | zero => exact SimpleGraph.Reachable.refl v0
    | succ m ih =>
        have h1 := ih (by omega)
        have h2 := hseg ⟨m, by omega⟩ (ℓ + 1) le_rfl
        have hspur : varV ⟨m, by omega⟩ ⟨ℓ + 1, by omega⟩ = varV ⟨m + 1, hm⟩ 0 := by
          apply Subtype.ext
          have hs := C.spur_var0 ⟨m, by omega⟩ hk2
          have hmod : (m + 1) % (2 * k) = m + 1 := Nat.mod_eq_of_lt hm
          simpa [varV, hmod] using hs.symm
        exact (h1.trans h2).trans (hspur ▸ SimpleGraph.Reachable.refl _)
  have hreach_all : ∀ u : C.vertSet, C.graph.Reachable v0 u := by
    intro u
    obtain ⟨s, t, hu | hu | hu⟩ := (C.mem_vertSet_iff u.1).mp u.2
    · have h1 := (hreach_start s.1 s.isLt).trans (hseg s t.1 (by omega))
      have heq : varV s ⟨t.1, by omega⟩ = u := Subtype.ext hu.symm
      exact heq ▸ h1
    · have h1 := (hreach_start s.1 s.isLt).trans (hseg s t.1 (by omega))
      have h2 := (hstep_var s t).1
      have heq : conV s t = u := Subtype.ext hu.symm
      exact heq ▸ (h1.trans h2)
    · have h1 := (hreach_start s.1 s.isLt).trans (hseg s (t.1 + 1) (by omega))
      have heq : varV s ⟨t.1 + 1, by omega⟩ = u := Subtype.ext hu.symm
      exact heq ▸ h1
  have : Nonempty C.vertSet := ⟨v0⟩
  exact ⟨fun u v ↦ (hreach_all u).symm.trans (hreach_all v)⟩

/-- Every linkage `C : Linkage A n k ℓ` has `|E(C)| ≤ 4 * k * (ℓ + 1)`. -/
theorem Linkage.card_edgeSet_le {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) :
    C.edgeSet.card ≤ 4 * k * (ℓ + 1) := by
  unfold Linkage.edgeSet
  calc (Finset.univ.biUnion fun s : Fin (2 * k) ↦
        Finset.univ.biUnion fun t : Fin (ℓ + 1) ↦
          ({(C.varVert s t.castSucc, C.conVert s t), (C.varVert s t.succ, C.conVert s t)} :
            Finset (BipartiteEdge r c n))).card
      ≤ ∑ s : Fin (2 * k),
          (Finset.univ.biUnion fun t : Fin (ℓ + 1) ↦
            ({(C.varVert s t.castSucc, C.conVert s t), (C.varVert s t.succ, C.conVert s t)} :
              Finset (BipartiteEdge r c n))).card := Finset.card_biUnion_le
    _ ≤ ∑ _s : Fin (2 * k), ∑ _t : Fin (ℓ + 1), 2 := by
        refine Finset.sum_le_sum fun s _ ↦ Finset.card_biUnion_le.trans ?_
        exact Finset.sum_le_sum fun t _ ↦ Finset.card_le_two
    _ = 4 * k * (ℓ + 1) := by simp; ring

/-- Every linkage `C : Linkage A n k ℓ` has `|V(C)| ≤ 4 * k * (ℓ + 1)`. -/
theorem Linkage.card_vertSet_le {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (C : Linkage A n k ℓ) :
    C.vertSet.card ≤ 4 * k * (ℓ + 1) := by
  by_cases hk : k = 0
  · subst hk
    have hemp : C.vertSet = ∅ := by
      ext v; simp [Linkage.vertSet]
    simp [hemp]
  · have hk2 : 0 < 2 * k := by omega
    have hsub : C.vertSet ⊆
        (Finset.univ.image fun p : Fin (2 * k) × Fin (ℓ + 1) ↦
          (Sum.inl (C.varVert p.1 p.2.castSucc) : ConstraintVertex r c n)) ∪
        (Finset.univ.image fun p : Fin (2 * k) × Fin (ℓ + 1) ↦
          (Sum.inr (C.conVert p.1 p.2) : ConstraintVertex r c n)) := by
      intro v hv
      obtain ⟨s, t, rfl | rfl | rfl⟩ := (C.mem_vertSet_iff v).mp hv
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(s, t), Finset.mem_univ _, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(s, t), Finset.mem_univ _, rfl⟩)
      · by_cases ht : t.1 + 1 < ℓ + 1
        · exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(s, ⟨t.1 + 1, ht⟩), Finset.mem_univ _, rfl⟩)
        · have hteq : t.succ = ⟨ℓ + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hteq, ← C.spur_var0 s hk2]
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(⟨(s.1 + 1) % (2 * k), Nat.mod_lt _ hk2⟩, 0),
              Finset.mem_univ _, rfl⟩)
    calc C.vertSet.card
        ≤ ((Finset.univ.image fun p : Fin (2 * k) × Fin (ℓ + 1) ↦
              (Sum.inl (C.varVert p.1 p.2.castSucc) : ConstraintVertex r c n)) ∪
            (Finset.univ.image fun p : Fin (2 * k) × Fin (ℓ + 1) ↦
              (Sum.inr (C.conVert p.1 p.2) : ConstraintVertex r c n))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ.image fun p : Fin (2 * k) × Fin (ℓ + 1) ↦
            (Sum.inl (C.varVert p.1 p.2.castSucc) : ConstraintVertex r c n)).card +
          (Finset.univ.image fun p : Fin (2 * k) × Fin (ℓ + 1) ↦
            (Sum.inr (C.conVert p.1 p.2) : ConstraintVertex r c n)).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin (2 * k) × Fin (ℓ + 1))).card +
          (Finset.univ : Finset (Fin (2 * k) × Fin (ℓ + 1))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 4 * k * (ℓ + 1) := by simp; ring

end Papers.lipics_stacs_2020_50
