module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adiel Statman, Liat Rozenberg, Dan Feldman,
   "Faster Projective Clustering Approximation of Big Data", arXiv:2011.13476,
   https://arxiv.org/abs/2011.13476. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Batson–Spielman–Srivastava Trace-Potential Spectral Sparsifier (`arXiv:2011.13476`)

This module proves the Batson–Spielman–Srivastava (2012) trace-potential barrier spectral
sparsification theorem unconditionally under standard Lean axioms, in the general positive
semidefinite form (supporting singular Gram matrices `M = Bᵀ * B` with `tr(M) ≤ τ`) required
for Cohen–Elder–Musco–Musco–Persu (2015) Lemma 11 (`Lemma \ref{cnw2}` in `arXiv:2011.13476`).

## Main definitions

- `Papers.arxiv_2011_13476.weightedGram`: the row-weighted Gram matrix `Bᵀ * diagonal s * B`.

## Main results

- `Papers.arxiv_2011_13476.bss_spectral_sparsifier`: for any `B : Matrix (Fin n) m ℝ` with
  `tr(Bᵀ * B) ≤ τ` (`τ > 0`) and `η ∈ (0, 1/2]`, there exist nonnegative row weights `s` supported
  on at most `⌈8 τ / η²⌉` rows such that
  `Bᵀ * B - η • 1 ⪯ Bᵀ * diagonal s * B ⪯ (1 + η) • (Bᵀ * B) + η • 1`.
-/

public section

namespace Papers.arxiv_2011_13476

open scoped Matrix MatrixOrder

/-- Row-weighted Gram matrix `Bᵀ * diagonal s * B = ∑ i, s i • (B i) (B i)ᵀ`. -/
def weightedGram {n : ℕ} {m : Type*}
    (B : Matrix (Fin n) m ℝ) (s : Fin n → ℝ) : Matrix m m ℝ :=
  Bᵀ * Matrix.diagonal s * B

/-! ### Elementary Gram, trace, and square-root conjugation helpers -/

theorem weightedGram_eq_transpose_mul_diagonal_mul {n : ℕ} {m : Type*}
    (B : Matrix (Fin n) m ℝ) (s : Fin n → ℝ) :
    weightedGram B s = Bᵀ * Matrix.diagonal s * B := by
  rfl

theorem weightedGram_apply {n : ℕ} {m : Type*}
    (B : Matrix (Fin n) m ℝ) (s : Fin n → ℝ) (a b : m) :
    weightedGram B s a b = ∑ i : Fin n, s i * (B i a * B i b) := by
  unfold weightedGram
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem weightedGram_zero {n : ℕ} {m : Type*}
    (B : Matrix (Fin n) m ℝ) : weightedGram B 0 = 0 := by
  ext a b
  simp [weightedGram_apply]

theorem weightedGram_smul {n : ℕ} {m : Type*}
    (B : Matrix (Fin n) m ℝ) (c : ℝ) (s : Fin n → ℝ) :
    weightedGram B (fun i ↦ c * s i) = c • weightedGram B s := by
  ext a b
  simp only [weightedGram_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem weightedGram_update_add {n : ℕ} {m : Type*}
    (B : Matrix (Fin n) m ℝ) (s : Fin n → ℝ) (i₀ : Fin n) (c : ℝ) :
    weightedGram B (Function.update s i₀ (s i₀ + c)) =
      weightedGram B s + c • Matrix.vecMulVec (B i₀) (B i₀) := by
  ext a b
  simp only [weightedGram_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply]
  have hterm : ∀ i : Fin n,
      Function.update s i₀ (s i₀ + c) i * (B i a * B i b) =
        s i * (B i a * B i b) + if i = i₀ then c * (B i₀ a * B i₀ b) else 0 := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [add_mul]
    · simp [hi]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem sum_row_quad_eq_trace {n : ℕ} {m : Type*} [Fintype m]
    (B : Matrix (Fin n) m ℝ) (Q : Matrix m m ℝ) :
    ∑ i : Fin n, B i ⬝ᵥ (Q *ᵥ B i) = (Q * (Bᵀ * B)).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  trans ∑ i : Fin n, ∑ a : m, ∑ b : m, Q a b * (B i a * B i b)
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem trace_vecMulVec_mul {m : Type*} [Fintype m]
    (u w : m → ℝ) (M : Matrix m m ℝ) :
    (Matrix.vecMulVec u w * M).trace = w ⬝ᵥ (M *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

private theorem posSemidef_vecMulVec_self {m : Type*} [Finite m] (v : m → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext a b
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have h : star x ⬝ᵥ (Matrix.vecMulVec v v *ᵥ x) = (v ⬝ᵥ x) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h]
    positivity

private theorem posSemidef_smul_one {m : Type*} [DecidableEq m]
    {c : ℝ} (hc : 0 ≤ c) : (c • (1 : Matrix m m ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul hc

private theorem posDef_smul_one {m : Type*} [DecidableEq m]
    {c : ℝ} (hc : 0 < c) : (c • (1 : Matrix m m ℝ)).PosDef :=
  Matrix.PosDef.one.smul hc

private theorem inv_smul_one {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} (hc : c ≠ 0) : (c • (1 : Matrix m m ℝ))⁻¹ = c⁻¹ • (1 : Matrix m m ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private theorem posDef_sub_smul_vecMulVec {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) (v : m → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h1 : c * (v ⬝ᵥ (A⁻¹ *ᵥ v)) < 1) :
    (A - c • Matrix.vecMulVec v v).PosDef := by
  have hAinv : A⁻¹.PosDef := hA.inv
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hinv_inv : (A⁻¹)⁻¹ = A := Matrix.nonsing_inv_nonsing_inv A hAdet
  rw [← hinv_inv, hAinv.posDef_inv_sub_smul_iff]
  let R : Matrix m m ℝ := CFC.sqrt A⁻¹
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)).1
  have hR_tr : Rᵀ = R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_herm.eq
  have hR_sq : R * R = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hAinv.posSemidef.nonneg
  let w : m → ℝ := R *ᵥ v
  have hsand : R * Matrix.vecMulVec v v * R = Matrix.vecMulVec w w := by
    ext a b
    simp only [w, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]
    calc ∑ k : m, (∑ l : m, R a l * (v l * v k)) * R k b
        = ∑ k : m, ∑ l : m, (R a l * v l) * (R b k * v k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hRb : R k b = R b k := by
            have := congrFun (congrFun hR_tr b) k
            simpa [Matrix.transpose_apply] using this
          rw [hRb]; ring
      _ = ∑ l : m, ∑ k : m, (R a l * v l) * (R b k * v k) := Finset.sum_comm
      _ = (∑ l : m, R a l * v l) * (∑ k : m, R b k * v k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
  have hw_sq : w ⬝ᵥ w = v ⬝ᵥ (A⁻¹ *ᵥ v) := by
    calc w ⬝ᵥ w = (R *ᵥ v) ⬝ᵥ (R *ᵥ v) := rfl
      _ = (v ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ v)) := (Matrix.dotProduct_mulVec v Rᵀ (R *ᵥ v)).symm
      _ = v ⬝ᵥ (A⁻¹ *ᵥ v) := by rw [hR_tr, Matrix.mulVec_mulVec, hR_sq]
  rw [show CFC.sqrt A⁻¹ * Matrix.vecMulVec v v * CFC.sqrt A⁻¹ = Matrix.vecMulVec w w from hsand]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub ((posSemidef_vecMulVec_self w).smul hc).1, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x ⬝ᵥ x := by
    have hne : ∃ a, x a ≠ 0 := Function.ne_iff.mp hx
    obtain ⟨a, ha⟩ := hne
    have hpos_a : 0 < x a * x a := mul_self_pos.mpr ha
    exact lt_of_lt_of_le hpos_a
      (Finset.single_le_sum (fun b _ ↦ mul_self_nonneg (x b)) (Finset.mem_univ a))
  have hcs : (w ⬝ᵥ x) ^ 2 ≤ (w ⬝ᵥ w) * (x ⬝ᵥ x) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w x
    simpa [dotProduct, sq] using h
  have hquad : star x ⬝ᵥ ((1 - c • Matrix.vecMulVec w w) *ᵥ x) =
      x ⬝ᵥ x - c * (w ⬝ᵥ x) ^ 2 := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    congr 1
    have hv : x ⬝ᵥ (Matrix.vecMulVec w w *ᵥ x) = (w ⬝ᵥ x) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hv]
  rw [hquad]
  have hmul : c * (w ⬝ᵥ x) ^ 2 ≤ c * ((w ⬝ᵥ w) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hcs hc
  rw [hw_sq] at hmul
  nlinarith

/-- Spectral trace calculation for `A' = A + δ • M` (`δ > 0`) when `A ≻ 0` and `M ⪰ 0`, `M ≠ 0`. -/
private theorem upper_shift_spectral {m : Type*} [Fintype m] [DecidableEq m]
    {A M : Matrix m m ℝ} (hA : A.PosDef) (hM : M.PosSemidef) (hMne : M ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    let A' := A + δ • M
    A'.PosDef ∧
      (A'⁻¹ * M).trace ≤ (A⁻¹ * M).trace ∧
      0 < (A⁻¹ * M).trace - (A'⁻¹ * M).trace ∧
      (A'⁻¹ * M * A'⁻¹ * M).trace ≤ ((A⁻¹ * M).trace - (A'⁻¹ * M).trace) / δ := by
  intro A'
  have hA' : A'.PosDef := hA.add_posSemidef (hM.smul hδ.le)
  have hAinv : A⁻¹.PosDef := hA.inv
  let R : Matrix m m ℝ := CFC.sqrt A
  let Rinv : Matrix m m ℝ := CFC.sqrt A⁻¹
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1
  have hRinv_herm : Rinv.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A⁻¹)).1
  have hRinv_eq : Rinv = R⁻¹ := hA.posSemidef.inv_sqrt.symm
  have hR_unit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr hA.isUnit_det_sqrt
  have hRRinv : R * Rinv = 1 := by rw [hRinv_eq]; exact Matrix.mul_nonsing_inv R hA.isUnit_det_sqrt
  have hRinvR : Rinv * R = 1 := by rw [hRinv_eq]; exact Matrix.nonsing_inv_mul R hA.isUnit_det_sqrt
  have hR_sq : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hRinv_sq : Rinv * Rinv = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hAinv.posSemidef.nonneg
  let S : Matrix m m ℝ := Rinv * M * Rinv
  have hS : S.PosSemidef := by
    have h := hM.conjTranspose_mul_mul_same Rinv
    rwa [hRinv_herm.eq] at h
  have hS_ne : S ≠ 0 := by
    intro hS0
    apply hMne
    have h1 : R * S * R = M := by
      simp only [S, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R Rinv, hRRinv, Matrix.one_mul, hRinvR, Matrix.mul_one]
    rw [← h1, hS0, Matrix.mul_zero, Matrix.zero_mul]
  let U : Matrix m m ℝ := hS.1.eigenvectorUnitary
  let lam : m → ℝ := hS.1.eigenvalues
  have hlam_nn : ∀ j, 0 ≤ lam j := hS.eigenvalues_nonneg
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS.1.eigenvectorUnitary.2
  have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hS.1.eigenvectorUnitary.2
  have hS_spec : S = U * Matrix.diagonal lam * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hS.1.spectral_theorem
  have hA'_fac : A' = R * (1 + δ • S) * R := by
    simp only [A', S, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, hR_sq]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Rinv, hRRinv, Matrix.one_mul, hRinvR, Matrix.mul_one]
  let d1 : m → ℝ := fun j ↦ 1 + δ * lam j
  have hd1_pos : ∀ j, 0 < d1 j := fun j ↦ by
    have := hlam_nn j; positivity
  have h1S : 1 + δ • S = U * Matrix.diagonal d1 * Uᴴ := by
    rw [hS_spec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    calc (1 : Matrix m m ℝ) + U * Matrix.diagonal (δ • lam) * Uᴴ
        = U * (1 : Matrix m m ℝ) * Uᴴ + U * Matrix.diagonal (δ • lam) * Uᴴ := by
          rw [Matrix.mul_one, hU_mul]
      _ = U * ((1 : Matrix m m ℝ) + Matrix.diagonal (δ • lam)) * Uᴴ := by
          rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal d1 * Uᴴ := by
          congr 2
          ext a b
          by_cases hab : a = b
          · subst hab; simp [d1]
          · simp [hab]
  let inv1S : Matrix m m ℝ := U * Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * Uᴴ
  have h1S_inv : (1 + δ • S)⁻¹ = inv1S := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h1S]
    calc (U * Matrix.diagonal d1 * Uᴴ) * (U * Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * Uᴴ)
        = U * Matrix.diagonal d1 * (Uᴴ * U) * Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d1 * Matrix.diagonal (fun j ↦ (d1 j)⁻¹)) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext a b
          by_cases hab : a = b
          · subst hab; simp [(hd1_pos a).ne']
          · simp [hab]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have hA'_inv : A'⁻¹ = Rinv * inv1S * Rinv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hA'_fac, ← h1S_inv]
    have hunit1S : IsUnit (1 + δ • S).det := by
      have : (1 + δ • S) * inv1S = 1 := by
        rw [← h1S_inv]
        have hdet : (1 + δ • S).det ≠ 0 := by
          rw [h1S, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
          have hUdet : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hU_mul, Matrix.det_one]
          have hprod : ∏ j : m, d1 j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hd1_pos j).ne'
          intro h0
          have : (U.det * Uᴴ.det) * ∏ j : m, d1 j = 0 := by linarith
          rw [hUdet, one_mul] at this
          exact hprod this
        exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
      exact Matrix.isUnit_det_of_right_inverse this
    calc (R * (1 + δ • S) * R) * (Rinv * (1 + δ • S)⁻¹ * Rinv)
        = R * (1 + δ • S) * (R * Rinv) * (1 + δ • S)⁻¹ * Rinv := by simp only [Matrix.mul_assoc]
      _ = R * ((1 + δ • S) * (1 + δ • S)⁻¹) * Rinv := by
          rw [hRRinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R * Rinv := by rw [Matrix.mul_nonsing_inv _ hunit1S, Matrix.mul_one]
      _ = 1 := hRRinv
  have hM_fac : M = R * S * R := by
    simp only [S, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Rinv, hRRinv, Matrix.one_mul, hRinvR, Matrix.mul_one]
  have htr_A : (A⁻¹ * M).trace = ∑ j : m, lam j := by
    have h1 : (A⁻¹ * M).trace = S.trace := by
      rw [Matrix.trace_mul_comm]
      simpa [S, Rinv] using (hAinv.posSemidef.trace_sqrt_mul_mul_sqrt M).symm
    rw [h1, hS.1.trace_eq_sum_eigenvalues]
    simp [lam]
  have hprod_diag : inv1S * S = U * Matrix.diagonal (fun j ↦ lam j / d1 j) * Uᴴ := by
    rw [hS_spec]
    calc (U * Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * Uᴴ) * (U * Matrix.diagonal lam * Uᴴ)
        = U * Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * (Uᴴ * U) * Matrix.diagonal lam * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * Matrix.diagonal lam) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j ↦ lam j / d1 j) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext j; ring
  have hA'M : A'⁻¹ * M = Rinv * (inv1S * S) * R := by
    rw [hA'_inv, hM_fac]
    calc (Rinv * inv1S * Rinv) * (R * S * R)
        = Rinv * inv1S * (Rinv * R) * S * R := by simp only [Matrix.mul_assoc]
      _ = Rinv * (inv1S * S) * R := by rw [hRinvR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_U_diag : ∀ f : m → ℝ, (U * Matrix.diagonal f * Uᴴ).trace = ∑ j : m, f j := fun f ↦ by
    rw [Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
  have htr_A' : (A'⁻¹ * M).trace = ∑ j : m, lam j / d1 j := by
    rw [hA'M, Matrix.trace_mul_cycle, hRRinv, Matrix.one_mul, hprod_diag, htr_U_diag]
  have htr_A'2 : (A'⁻¹ * M * A'⁻¹ * M).trace = ∑ j : m, (lam j / d1 j) ^ 2 := by
    have hsq : A'⁻¹ * M * A'⁻¹ * M = (A'⁻¹ * M) * (A'⁻¹ * M) := by simp only [Matrix.mul_assoc]
    rw [hsq, hA'M]
    have h1 : (Rinv * (inv1S * S) * R) * (Rinv * (inv1S * S) * R) =
        Rinv * ((inv1S * S) * (inv1S * S)) * R := by
      calc (Rinv * (inv1S * S) * R) * (Rinv * (inv1S * S) * R)
          = Rinv * (inv1S * S) * (R * Rinv) * (inv1S * S) * R := by simp only [Matrix.mul_assoc]
        _ = Rinv * ((inv1S * S) * (inv1S * S)) * R := by
            rw [hRRinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hRRinv, Matrix.one_mul, hprod_diag]
    have h2 : (U * Matrix.diagonal (fun j ↦ lam j / d1 j) * Uᴴ) *
        (U * Matrix.diagonal (fun j ↦ lam j / d1 j) * Uᴴ) =
        U * Matrix.diagonal (fun j ↦ (lam j / d1 j) ^ 2) * Uᴴ := by
      calc (U * Matrix.diagonal (fun j ↦ lam j / d1 j) * Uᴴ) *
            (U * Matrix.diagonal (fun j ↦ lam j / d1 j) * Uᴴ)
          = U * Matrix.diagonal (fun j ↦ lam j / d1 j) * (Uᴴ * U) *
              Matrix.diagonal (fun j ↦ lam j / d1 j) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun j ↦ lam j / d1 j) *
              Matrix.diagonal (fun j ↦ lam j / d1 j)) * Uᴴ := by
            rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun j ↦ (lam j / d1 j) ^ 2) * Uᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j; ring
    rw [h2, htr_U_diag]
  have hdiff_eq : (A⁻¹ * M).trace - (A'⁻¹ * M).trace =
      δ * ∑ j : m, lam j ^ 2 / d1 j := by
    rw [htr_A, htr_A', ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdj : 1 + δ * lam j ≠ 0 := (hd1_pos j).ne'
    dsimp only [d1]
    rw [mul_div_assoc', sub_eq_iff_eq_add, ← add_div, eq_div_iff hdj]
    ring
  have htr_le : (A'⁻¹ * M).trace ≤ (A⁻¹ * M).trace := by
    have hnn : 0 ≤ δ * ∑ j : m, lam j ^ 2 / d1 j :=
      mul_nonneg hδ.le (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hd1_pos j).le)
    linarith
  have hdiff_pos : 0 < (A⁻¹ * M).trace - (A'⁻¹ * M).trace := by
    rw [hdiff_eq]
    refine mul_pos hδ ?_
    have hne_lam : ∃ j, lam j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hS_ne (hS.1.eigenvalues_eq_zero_iff.mp (funext hall))
    obtain ⟨j₀, hj₀⟩ := hne_lam
    have hpos0 : 0 < lam j₀ ^ 2 / d1 j₀ := div_pos (sq_pos_of_ne_zero hj₀) (hd1_pos j₀)
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum
      (fun j _ ↦ div_nonneg (sq_nonneg _) (hd1_pos j).le) (Finset.mem_univ j₀))
  have hsq_le : (A'⁻¹ * M * A'⁻¹ * M).trace ≤ ((A⁻¹ * M).trace - (A'⁻¹ * M).trace) / δ := by
    rw [htr_A'2, hdiff_eq, mul_div_cancel_left₀ _ hδ.ne']
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hd1_ge : 1 ≤ d1 j := by
      dsimp only [d1]; linarith [mul_nonneg hδ.le (hlam_nn j)]
    have hd1_p : 0 < d1 j := hd1_pos j
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hd1_p) hd1_p]
    have hd1_sq : d1 j ≤ d1 j ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hd1_sq (sq_nonneg _)
  exact ⟨hA', htr_le, hdiff_pos, hsq_le⟩

/-- Spectral trace calculation for `B' = B - δ • M` (`0 < δ < 1`) when `B ≻ 0`, `M ⪰ 0`,
`M ≠ 0`, and `tr(B⁻¹ * M) ≤ 1`. -/
private theorem lower_shift_spectral {m : Type*} [Fintype m] [DecidableEq m]
    {B M : Matrix m m ℝ} (hB : B.PosDef) (hM : M.PosSemidef) (hMne : M ≠ 0)
    (htrB : (B⁻¹ * M).trace ≤ 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let B' := B - δ • M
    B'.PosDef ∧
      (B'⁻¹ * M).trace ≤ 1 / (1 - δ) ∧
      0 < (B'⁻¹ * M).trace - (B⁻¹ * M).trace ∧
      ((B'⁻¹ * M).trace - (B⁻¹ * M).trace) / δ ≤ (B'⁻¹ * M * B'⁻¹ * M).trace := by
  intro B'
  have hBinv : B⁻¹.PosDef := hB.inv
  let R : Matrix m m ℝ := CFC.sqrt B
  let Rinv : Matrix m m ℝ := CFC.sqrt B⁻¹
  have hR_herm : R.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).1
  have hRinv_herm : Rinv.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B⁻¹)).1
  have hRinv_eq : Rinv = R⁻¹ := hB.posSemidef.inv_sqrt.symm
  have hRRinv : R * Rinv = 1 := by rw [hRinv_eq]; exact Matrix.mul_nonsing_inv R hB.isUnit_det_sqrt
  have hRinvR : Rinv * R = 1 := by rw [hRinv_eq]; exact Matrix.nonsing_inv_mul R hB.isUnit_det_sqrt
  have hR_sq : R * R = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  let S : Matrix m m ℝ := Rinv * M * Rinv
  have hS : S.PosSemidef := by
    have h := hM.conjTranspose_mul_mul_same Rinv
    rwa [hRinv_herm.eq] at h
  have hS_ne : S ≠ 0 := by
    intro hS0
    apply hMne
    have h1 : R * S * R = M := by
      simp only [S, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc R Rinv, hRRinv, Matrix.one_mul, hRinvR, Matrix.mul_one]
    rw [← h1, hS0, Matrix.mul_zero, Matrix.zero_mul]
  let U : Matrix m m ℝ := hS.1.eigenvectorUnitary
  let mu : m → ℝ := hS.1.eigenvalues
  have hmu_nn : ∀ j, 0 ≤ mu j := hS.eigenvalues_nonneg
  have hU_mul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS.1.eigenvectorUnitary.2
  have hU_mul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hS.1.eigenvectorUnitary.2
  have hS_spec : S = U * Matrix.diagonal mu * Uᴴ := by
    simpa [U, mu, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hS.1.spectral_theorem
  have htr_B : (B⁻¹ * M).trace = ∑ j : m, mu j := by
    have h1 : (B⁻¹ * M).trace = S.trace := by
      rw [Matrix.trace_mul_comm]
      simpa [S, Rinv] using (hBinv.posSemidef.trace_sqrt_mul_mul_sqrt M).symm
    rw [h1, hS.1.trace_eq_sum_eigenvalues]
    simp [mu]
  have hmu_le1 : ∀ j, mu j ≤ 1 := fun j ↦ by
    have hsingle : mu j ≤ ∑ k : m, mu k :=
      Finset.single_le_sum (fun k _ ↦ hmu_nn k) (Finset.mem_univ j)
    linarith
  let d1 : m → ℝ := fun j ↦ 1 - δ * mu j
  have hd1_ge : ∀ j, 1 - δ ≤ d1 j := fun j ↦ by
    dsimp only [d1]; nlinarith [hmu_le1 j]
  have hd1_pos : ∀ j, 0 < d1 j := fun j ↦ by linarith [hd1_ge j]
  have hd1_le1 : ∀ j, d1 j ≤ 1 := fun j ↦ by
    dsimp only [d1]; linarith [mul_nonneg hδ0.le (hmu_nn j)]
  have h1S : 1 - δ • S = U * Matrix.diagonal d1 * Uᴴ := by
    rw [hS_spec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    calc (1 : Matrix m m ℝ) - U * Matrix.diagonal (δ • mu) * Uᴴ
        = U * (1 : Matrix m m ℝ) * Uᴴ - U * Matrix.diagonal (δ • mu) * Uᴴ := by
          rw [Matrix.mul_one, hU_mul]
      _ = U * ((1 : Matrix m m ℝ) - Matrix.diagonal (δ • mu)) * Uᴴ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = U * Matrix.diagonal d1 * Uᴴ := by
          congr 2
          ext a b
          by_cases hab : a = b
          · subst hab; simp [d1]
          · simp [hab]
  have h1S_pd : (1 - δ • S).PosDef := by
    rw [h1S]
    have hdiag : (Matrix.diagonal d1).PosDef := Matrix.PosDef.diagonal hd1_pos
    have hUunit : IsUnit (Uᴴ : Matrix m m ℝ) := isUnit_iff_exists.mpr ⟨U, hU_mul', hU_mul⟩
    have hstar : star (Uᴴ : Matrix m m ℝ) = U := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    rw [← hstar]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hUunit).mpr hdiag
  have hB'_fac : B' = R * (1 - δ • S) * R := by
    simp only [B', S, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.smul_mul, hR_sq]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Rinv, hRRinv, Matrix.one_mul, hRinvR, Matrix.mul_one]
  have hB' : B'.PosDef := by
    have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
    have hinv_inv : (B⁻¹)⁻¹ = B := Matrix.nonsing_inv_nonsing_inv B hBdet
    change (B - δ • M).PosDef
    rw [← hinv_inv, hBinv.posDef_inv_sub_smul_iff]
    exact h1S_pd
  let inv1S : Matrix m m ℝ := U * Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * Uᴴ
  have h1S_inv : (1 - δ • S)⁻¹ = inv1S := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h1S]
    calc (U * Matrix.diagonal d1 * Uᴴ) * (U * Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * Uᴴ)
        = U * Matrix.diagonal d1 * (Uᴴ * U) * Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d1 * Matrix.diagonal (fun j ↦ (d1 j)⁻¹)) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext a b
          by_cases hab : a = b
          · subst hab; simp [(hd1_pos a).ne']
          · simp [hab]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have hB'_inv : B'⁻¹ = Rinv * inv1S * Rinv := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hB'_fac, ← h1S_inv]
    have h1S_det : IsUnit (1 - δ • S).det := (Matrix.isUnit_iff_isUnit_det _).mp h1S_pd.isUnit
    calc (R * (1 - δ • S) * R) * (Rinv * (1 - δ • S)⁻¹ * Rinv)
        = R * (1 - δ • S) * (R * Rinv) * (1 - δ • S)⁻¹ * Rinv := by simp only [Matrix.mul_assoc]
      _ = R * ((1 - δ • S) * (1 - δ • S)⁻¹) * Rinv := by
          rw [hRRinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R * Rinv := by rw [Matrix.mul_nonsing_inv _ h1S_det, Matrix.mul_one]
      _ = 1 := hRRinv
  have hM_fac : M = R * S * R := by
    simp only [S, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R Rinv, hRRinv, Matrix.one_mul, hRinvR, Matrix.mul_one]
  have hprod_diag : inv1S * S = U * Matrix.diagonal (fun j ↦ mu j / d1 j) * Uᴴ := by
    rw [hS_spec]
    calc (U * Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * Uᴴ) * (U * Matrix.diagonal mu * Uᴴ)
        = U * Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * (Uᴴ * U) * Matrix.diagonal mu * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun j ↦ (d1 j)⁻¹) * Matrix.diagonal mu) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j ↦ mu j / d1 j) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext j; ring
  have hB'M : B'⁻¹ * M = Rinv * (inv1S * S) * R := by
    rw [hB'_inv, hM_fac]
    calc (Rinv * inv1S * Rinv) * (R * S * R)
        = Rinv * inv1S * (Rinv * R) * S * R := by simp only [Matrix.mul_assoc]
      _ = Rinv * (inv1S * S) * R := by rw [hRinvR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_U_diag : ∀ f : m → ℝ, (U * Matrix.diagonal f * Uᴴ).trace = ∑ j : m, f j := fun f ↦ by
    rw [Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
  have htr_B' : (B'⁻¹ * M).trace = ∑ j : m, mu j / d1 j := by
    rw [hB'M, Matrix.trace_mul_cycle, hRRinv, Matrix.one_mul, hprod_diag, htr_U_diag]
  have htr_B'2 : (B'⁻¹ * M * B'⁻¹ * M).trace = ∑ j : m, (mu j / d1 j) ^ 2 := by
    have hsq : B'⁻¹ * M * B'⁻¹ * M = (B'⁻¹ * M) * (B'⁻¹ * M) := by simp only [Matrix.mul_assoc]
    rw [hsq, hB'M]
    have h1 : (Rinv * (inv1S * S) * R) * (Rinv * (inv1S * S) * R) =
        Rinv * ((inv1S * S) * (inv1S * S)) * R := by
      calc (Rinv * (inv1S * S) * R) * (Rinv * (inv1S * S) * R)
          = Rinv * (inv1S * S) * (R * Rinv) * (inv1S * S) * R := by simp only [Matrix.mul_assoc]
        _ = Rinv * ((inv1S * S) * (inv1S * S)) * R := by
            rw [hRRinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hRRinv, Matrix.one_mul, hprod_diag]
    have h2 : (U * Matrix.diagonal (fun j ↦ mu j / d1 j) * Uᴴ) *
        (U * Matrix.diagonal (fun j ↦ mu j / d1 j) * Uᴴ) =
        U * Matrix.diagonal (fun j ↦ (mu j / d1 j) ^ 2) * Uᴴ := by
      calc (U * Matrix.diagonal (fun j ↦ mu j / d1 j) * Uᴴ) *
            (U * Matrix.diagonal (fun j ↦ mu j / d1 j) * Uᴴ)
          = U * Matrix.diagonal (fun j ↦ mu j / d1 j) * (Uᴴ * U) *
              Matrix.diagonal (fun j ↦ mu j / d1 j) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun j ↦ mu j / d1 j) *
              Matrix.diagonal (fun j ↦ mu j / d1 j)) * Uᴴ := by
            rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun j ↦ (mu j / d1 j) ^ 2) * Uᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j; ring
    rw [h2, htr_U_diag]
  have hdiff_eq : (B'⁻¹ * M).trace - (B⁻¹ * M).trace =
      δ * ∑ j : m, mu j ^ 2 / d1 j := by
    rw [htr_B', htr_B, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdj : 1 - δ * mu j ≠ 0 := (hd1_pos j).ne'
    dsimp only [d1]
    have h1 : mu j / (1 - δ * mu j) - mu j =
        (mu j - mu j * (1 - δ * mu j)) / (1 - δ * mu j) := by
      rw [sub_div, mul_div_cancel_right₀ _ hdj]
    rw [h1, mul_div_assoc']
    congr 1
    ring
  have htr_B'_le : (B'⁻¹ * M).trace ≤ 1 / (1 - δ) := by
    rw [htr_B']
    have h1d : 0 < 1 - δ := by linarith
    calc ∑ j : m, mu j / d1 j
        ≤ ∑ j : m, mu j / (1 - δ) := Finset.sum_le_sum fun j _ ↦
          div_le_div_of_nonneg_left (hmu_nn j) h1d (hd1_ge j)
      _ = (∑ j : m, mu j) / (1 - δ) := (Finset.sum_div _ _ _).symm
      _ ≤ 1 / (1 - δ) := div_le_div_of_nonneg_right (by linarith) h1d.le
  have hdiff_pos : 0 < (B'⁻¹ * M).trace - (B⁻¹ * M).trace := by
    rw [hdiff_eq]
    refine mul_pos hδ0 ?_
    have hne_mu : ∃ j, mu j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hS_ne (hS.1.eigenvalues_eq_zero_iff.mp (funext hall))
    obtain ⟨j₀, hj₀⟩ := hne_mu
    have hpos0 : 0 < mu j₀ ^ 2 / d1 j₀ := div_pos (sq_pos_of_ne_zero hj₀) (hd1_pos j₀)
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum
      (fun j _ ↦ div_nonneg (sq_nonneg _) (hd1_pos j).le) (Finset.mem_univ j₀))
  have hsq_ge : ((B'⁻¹ * M).trace - (B⁻¹ * M).trace) / δ ≤ (B'⁻¹ * M * B'⁻¹ * M).trace := by
    rw [htr_B'2, hdiff_eq, mul_div_cancel_left₀ _ hδ0.ne']
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hd1_p : 0 < d1 j := hd1_pos j
    rw [div_pow, div_le_div_iff₀ hd1_p (sq_pos_of_pos hd1_p)]
    have hd1_sq : d1 j ^ 2 ≤ d1 j := by nlinarith [hd1_le1 j]
    exact mul_le_mul_of_nonneg_left hd1_sq (sq_nonneg _)
  exact ⟨hB', htr_B'_le, hdiff_pos, hsq_ge⟩

/-- One barrier-update step of the Batson–Spielman–Srivastava sparsifier. -/
private theorem bss_step {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix (Fin n) m ℝ) (hMne : Bᵀ * B ≠ 0)
    {δl δu : ℝ} (hδl0 : 0 < δl) (hδl1 : δl < 1) (hδu0 : 0 < δu)
    (hgap : 1 / δu + 1 < 1 / δl - 1 / (1 - δl))
    {A Bmat : Matrix m m ℝ} (hA : A.PosDef) (hBmat : Bmat.PosDef)
    (htrA : (A⁻¹ * (Bᵀ * B)).trace ≤ 1) (htrB : (Bmat⁻¹ * (Bᵀ * B)).trace ≤ 1) :
    ∃ (i₀ : Fin n) (c : ℝ), 0 < c ∧
      (A + δu • (Bᵀ * B) - c • Matrix.vecMulVec (B i₀) (B i₀)).PosDef ∧
      (Bmat - δl • (Bᵀ * B) + c • Matrix.vecMulVec (B i₀) (B i₀)).PosDef ∧
      ((A + δu • (Bᵀ * B) - c • Matrix.vecMulVec (B i₀) (B i₀))⁻¹ * (Bᵀ * B)).trace ≤ 1 ∧
      ((Bmat - δl • (Bᵀ * B) + c • Matrix.vecMulVec (B i₀) (B i₀))⁻¹ * (Bᵀ * B)).trace ≤ 1 := by
  let M : Matrix m m ℝ := Bᵀ * B
  have hM : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self B
  obtain ⟨hA', htrA'_le, hΔu_pos, hsqA'⟩ := upper_shift_spectral hA hM hMne hδu0
  obtain ⟨hB', htrB'_le, hΔl_pos, hsqB'⟩ := lower_shift_spectral hBmat hM hMne htrB hδl0 hδl1
  let A' : Matrix m m ℝ := A + δu • M
  let B' : Matrix m m ℝ := Bmat - δl • M
  let Δu : ℝ := (A⁻¹ * M).trace - (A'⁻¹ * M).trace
  let Δl : ℝ := (B'⁻¹ * M).trace - (Bmat⁻¹ * M).trace
  let α : Fin n → ℝ := fun i ↦ B i ⬝ᵥ (A'⁻¹ *ᵥ B i)
  let β : Fin n → ℝ := fun i ↦ B i ⬝ᵥ ((A'⁻¹ * M * A'⁻¹) *ᵥ B i)
  let γ : Fin n → ℝ := fun i ↦ B i ⬝ᵥ (B'⁻¹ *ᵥ B i)
  let ζ : Fin n → ℝ := fun i ↦ B i ⬝ᵥ ((B'⁻¹ * M * B'⁻¹) *ᵥ B i)
  let U : Fin n → ℝ := fun i ↦ β i / Δu + α i
  let L : Fin n → ℝ := fun i ↦ ζ i / Δl - γ i
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ by
    simpa [α, star_trivial] using hA'.inv.posSemidef.dotProduct_mulVec_nonneg (B i)
  have hβ_nn : ∀ i, 0 ≤ β i := fun i ↦ by
    have hQ : (A'⁻¹ * M * A'⁻¹).PosSemidef := by
      have h := hM.conjTranspose_mul_mul_same A'⁻¹
      rwa [hA'.inv.1.eq] at h
    simpa [β, star_trivial] using hQ.dotProduct_mulVec_nonneg (B i)
  have hγ_nn : ∀ i, 0 ≤ γ i := fun i ↦ by
    simpa [γ, star_trivial] using hB'.inv.posSemidef.dotProduct_mulVec_nonneg (B i)
  have hU_nn : ∀ i, 0 ≤ U i := fun i ↦
    add_nonneg (div_nonneg (hβ_nn i) hΔu_pos.le) (hα_nn i)
  have hsum_α : ∑ i, α i = (A'⁻¹ * M).trace := sum_row_quad_eq_trace B A'⁻¹
  have hsum_β : ∑ i, β i = (A'⁻¹ * M * A'⁻¹ * M).trace := sum_row_quad_eq_trace B (A'⁻¹ * M * A'⁻¹)
  have hsum_γ : ∑ i, γ i = (B'⁻¹ * M).trace := sum_row_quad_eq_trace B B'⁻¹
  have hsum_ζ : ∑ i, ζ i = (B'⁻¹ * M * B'⁻¹ * M).trace := sum_row_quad_eq_trace B (B'⁻¹ * M * B'⁻¹)
  have hΔu_ne : Δu ≠ 0 := hΔu_pos.ne'
  have hΔl_ne : Δl ≠ 0 := hΔl_pos.ne'
  have hsum_U : ∑ i, U i ≤ 1 / δu + 1 := by
    calc ∑ i, U i = (∑ i, β i) / Δu + ∑ i, α i := by
          rw [Finset.sum_add_distrib, Finset.sum_div]
      _ = (A'⁻¹ * M * A'⁻¹ * M).trace / Δu + (A'⁻¹ * M).trace := by rw [hsum_β, hsum_α]
      _ ≤ (Δu / δu) / Δu + 1 := by
          gcongr
          exact htrA'_le.trans htrA
      _ = 1 / δu + 1 := by field_simp [hΔu_ne, hδu0.ne']
  have hsum_L : 1 / δl - 1 / (1 - δl) ≤ ∑ i, L i := by
    calc 1 / δl - 1 / (1 - δl) = (Δl / δl) / Δl - 1 / (1 - δl) := by
          field_simp [hΔl_ne, hδl0.ne']
      _ ≤ (B'⁻¹ * M * B'⁻¹ * M).trace / Δl - (B'⁻¹ * M).trace := by gcongr
      _ = (∑ i, ζ i) / Δl - ∑ i, γ i := by rw [hsum_ζ, hsum_γ]
      _ = ∑ i, L i := by rw [Finset.sum_sub_distrib, Finset.sum_div]
  have hsum_lt : ∑ i : Fin n, U i < ∑ i : Fin n, L i :=
    lt_of_le_of_lt hsum_U (lt_of_lt_of_le hgap hsum_L)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hL_pos : 0 < L i₀ := lt_of_le_of_lt (hU_nn i₀) hi₀
  let c : ℝ := 1 / L i₀
  have hc_pos : 0 < c := div_pos one_pos hL_pos
  have hc_α_lt : c * α i₀ < 1 := by
    have hα_lt_L : α i₀ < L i₀ := by
      have : 0 ≤ β i₀ / Δu := div_nonneg (hβ_nn i₀) hΔu_pos.le
      dsimp only [U] at hi₀
      linarith
    have : c * α i₀ = α i₀ / L i₀ := by dsimp only [c]; ring
    rw [this, div_lt_one hL_pos]
    exact hα_lt_L
  have hA_next_pd : (A' - c • Matrix.vecMulVec (B i₀) (B i₀)).PosDef :=
    posDef_sub_smul_vecMulVec hA' (B i₀) hc_pos.le hc_α_lt
  have hB_next_pd : (B' + c • Matrix.vecMulVec (B i₀) (B i₀)).PosDef :=
    hB'.add_posSemidef ((posSemidef_vecMulVec_self (B i₀)).smul hc_pos.le)
  have hA_next_inv : (A' - c • Matrix.vecMulVec (B i₀) (B i₀))⁻¹ =
      A'⁻¹ + (c / (1 - c * α i₀)) •
        Matrix.vecMulVec (A'⁻¹ *ᵥ B i₀) (B i₀ ᵥ* A'⁻¹) := by
    have hsub : A' - c • Matrix.vecMulVec (B i₀) (B i₀) =
        A' + (-c) • Matrix.vecMulVec (B i₀) (B i₀) := by rw [neg_smul, sub_eq_add_neg]
    rw [hsub, Matrix.sherman_morrison_inv_add_smul_vecMulVec hA'.isUnit (-c)
      (by dsimp only [α] at hc_α_lt; linarith)]
    have hcoeff : -((-c) / (1 + -c * (B i₀ ⬝ᵥ (A'⁻¹ *ᵥ B i₀)))) = c / (1 - c * α i₀) := by
      dsimp only [α]; ring
    rw [sub_eq_add_neg, ← neg_smul, hcoeff]
  have hB_next_inv : (B' + c • Matrix.vecMulVec (B i₀) (B i₀))⁻¹ =
      B'⁻¹ - (c / (1 + c * γ i₀)) •
        Matrix.vecMulVec (B'⁻¹ *ᵥ B i₀) (B i₀ ᵥ* B'⁻¹) := by
    refine Matrix.sherman_morrison_inv_add_smul_vecMulVec hB'.isUnit c ?_
    have : 0 ≤ c * γ i₀ := mul_nonneg hc_pos.le (hγ_nn i₀)
    dsimp only [γ] at this; linarith
  have htr_A_next : ((A' - c • Matrix.vecMulVec (B i₀) (B i₀))⁻¹ * M).trace ≤ 1 := by
    rw [hA_next_inv, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, trace_vecMulVec_mul]
    have hquad_β : (B i₀ ᵥ* A'⁻¹) ⬝ᵥ (M *ᵥ (A'⁻¹ *ᵥ B i₀)) = β i₀ := by
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hquad_β]
    have hdenom : 0 < 1 - c * α i₀ := by linarith
    have hbound : (c / (1 - c * α i₀)) * β i₀ ≤ Δu := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]
      have hU_le : β i₀ / Δu + α i₀ ≤ 1 / c := by
        have : 1 / c = L i₀ := by dsimp only [c]; field_simp [hL_pos.ne']
        rw [this]
        exact hi₀.le
      have h1 : β i₀ / Δu ≤ 1 / c - α i₀ := by linarith
      have h2 : β i₀ ≤ Δu * (1 / c - α i₀) := by
        have := (div_le_iff₀ hΔu_pos).mp h1
        linarith
      have h3 : c * β i₀ ≤ c * (Δu * (1 / c - α i₀)) := mul_le_mul_of_nonneg_left h2 hc_pos.le
      have h4 : c * (Δu * (1 / c - α i₀)) = Δu * (1 - c * α i₀) := by field_simp [hc_pos.ne']
      linarith
    have : (A'⁻¹ * M).trace + Δu = (A⁻¹ * M).trace := by dsimp only [Δu]; ring
    linarith
  have htr_B_next : ((B' + c • Matrix.vecMulVec (B i₀) (B i₀))⁻¹ * M).trace ≤ 1 := by
    rw [hB_next_inv, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, trace_vecMulVec_mul]
    have hquad_ζ : (B i₀ ᵥ* B'⁻¹) ⬝ᵥ (M *ᵥ (B'⁻¹ *ᵥ B i₀)) = ζ i₀ := by
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hquad_ζ]
    have hdenom : 0 < 1 + c * γ i₀ := by linarith [mul_nonneg hc_pos.le (hγ_nn i₀)]
    have hbound : Δl ≤ (c / (1 + c * γ i₀)) * ζ i₀ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
      have hL_eq : 1 / c = ζ i₀ / Δl - γ i₀ := by
        dsimp only [c, L]; field_simp [hL_pos.ne']
      have h1 : 1 / c + γ i₀ = ζ i₀ / Δl := by linarith
      have h2 : Δl * (1 / c + γ i₀) = ζ i₀ := by
        have := (eq_div_iff hΔl_ne).mp h1
        linarith
      have h3 : c * (Δl * (1 / c + γ i₀)) = Δl * (1 + c * γ i₀) := by field_simp [hc_pos.ne']
      rw [← h2]
      linarith
    have : (B'⁻¹ * M).trace - Δl = (Bmat⁻¹ * M).trace := by dsimp only [Δl]; ring
    linarith
  exact ⟨i₀, c, hc_pos, hA_next_pd, hB_next_pd, htr_A_next, htr_B_next⟩

/-- **Batson–Spielman–Srivastava (2012) trace-potential spectral sparsifier** for an arbitrary
(possibly singular) Gram matrix `M = Bᵀ * B` with `tr(M) ≤ τ`: for any `τ > 0` and `η ∈ (0, 1/2]`,
there exist nonnegative row weights `s : Fin n → ℝ` supported on at most `⌈8 τ / η²⌉` rows such
that `M - η • 1 ⪯ Bᵀ diag(s) B ⪯ (1 + η) • M + η • 1` in the Loewner order. -/
theorem bss_spectral_sparsifier {n : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix (Fin n) m ℝ) {τ η : ℝ} (hτ : 0 < τ) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (htr : (Bᵀ * B).trace ≤ τ) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧
      (Finset.univ.filter fun i ↦ s i ≠ 0).card ≤ Nat.ceil (8 * τ / η ^ 2) ∧
      (weightedGram B s - (Bᵀ * B - η • (1 : Matrix m m ℝ))).PosSemidef ∧
      (((1 + η) • (Bᵀ * B) + η • (1 : Matrix m m ℝ)) - weightedGram B s).PosSemidef := by
  let M : Matrix m m ℝ := Bᵀ * B
  by_cases hM0 : M = 0
  · refine ⟨0, fun _ ↦ le_refl 0, by simp, ?_, ?_⟩
    · rw [weightedGram_zero, show Bᵀ * B = 0 from hM0]
      simpa using posSemidef_smul_one (m := m) hη0.le
    · rw [weightedGram_zero, show Bᵀ * B = 0 from hM0]
      simpa using posSemidef_smul_one (m := m) hη0.le
  · let δl : ℝ := η / 8
    let δu : ℝ := (η / 8) * (1 + η)
    have hδl0 : 0 < δl := by dsimp only [δl]; linarith
    have hδl1 : δl < 1 := by dsimp only [δl]; linarith
    have hδu0 : 0 < δu := by dsimp only [δu]; positivity
    have hgap : 1 / δu + 1 < 1 / δl - 1 / (1 - δl) := by
      have h1 : 1 / δl - 1 / δu = 8 / (1 + η) := by
        dsimp only [δl, δu]
        have h1η : (1 + η) ≠ 0 := by linarith
        field_simp [hη0.ne', h1η]
        ring
      have h2 : 16 / 3 ≤ 8 / (1 + η) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        linarith
      have h3 : 1 / (1 - δl) ≤ 16 / 15 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        dsimp only [δl]; linarith
      linarith
    have hind : ∀ t : ℕ, ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i) ∧
        (Finset.univ.filter fun i ↦ s i ≠ 0).card ≤ t ∧
        (τ • (1 : Matrix m m ℝ) + ((t : ℝ) * δu) • M - weightedGram B s).PosDef ∧
        (weightedGram B s - (((t : ℝ) * δl) • M - τ • (1 : Matrix m m ℝ))).PosDef ∧
        ((τ • (1 : Matrix m m ℝ) + ((t : ℝ) * δu) • M - weightedGram B s)⁻¹ * M).trace ≤ 1 ∧
        ((weightedGram B s - (((t : ℝ) * δl) • M - τ • (1 : Matrix m m ℝ)))⁻¹ * M).trace ≤ 1 := by
      intro t
      induction t with
      | zero =>
        refine ⟨0, fun _ ↦ le_refl 0, by simp, ?_, ?_, ?_, ?_⟩
        · simpa [weightedGram_zero] using posDef_smul_one (m := m) hτ
        · simpa [weightedGram_zero] using posDef_smul_one (m := m) hτ
        · simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero, weightedGram_zero, sub_zero,
            inv_smul_one hτ.ne', Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
          rw [inv_mul_le_iff₀ hτ, mul_one]
          exact htr
        · simp only [Nat.cast_zero, zero_mul, zero_smul, zero_sub, weightedGram_zero,
            sub_neg_eq_add, zero_add, inv_smul_one hτ.ne', Matrix.smul_mul, Matrix.one_mul,
            Matrix.trace_smul, smul_eq_mul]
          rw [inv_mul_le_iff₀ hτ, mul_one]
          exact htr
      | succ t ih =>
        obtain ⟨s, hs_nn, hs_card, hA, hBmat, htrA, htrB⟩ := ih
        obtain ⟨i₀, c, hc_pos, hA', hB', htrA', htrB'⟩ :=
          bss_step B hM0 hδl0 hδl1 hδu0 hgap hA hBmat htrA htrB
        let s' : Fin n → ℝ := Function.update s i₀ (s i₀ + c)
        have hs'_nn : ∀ i, 0 ≤ s' i := fun i ↦ by
          dsimp only [s']
          by_cases hi : i = i₀
          · subst hi; simp; linarith [hs_nn i]
          · simp [Function.update_of_ne hi, hs_nn i]
        have hs'_card : (Finset.univ.filter fun i ↦ s' i ≠ 0).card ≤ t + 1 := by
          have hsub : (Finset.univ.filter fun i ↦ s' i ≠ 0) ⊆
              insert i₀ (Finset.univ.filter fun i ↦ s i ≠ 0) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
            by_cases h : i = i₀
            · exact Or.inl h
            · right; simpa [s', Function.update_of_ne h] using hi
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
        have hA_eq : τ • (1 : Matrix m m ℝ) + (((t + 1 : ℕ) : ℝ) * δu) • M - weightedGram B s' =
            (τ • (1 : Matrix m m ℝ) + ((t : ℝ) * δu) • M - weightedGram B s) +
              δu • M - c • Matrix.vecMulVec (B i₀) (B i₀) := by
          rw [weightedGram_update_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul]
          abel
        have hB_eq : weightedGram B s' - ((((t + 1 : ℕ) : ℝ) * δl) • M - τ • (1 : Matrix m m ℝ)) =
            (weightedGram B s - (((t : ℝ) * δl) • M - τ • (1 : Matrix m m ℝ))) -
              δl • M + c • Matrix.vecMulVec (B i₀) (B i₀) := by
          rw [weightedGram_update_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_smul]
          abel
        exact ⟨s', hs'_nn, hs'_card, hA_eq ▸ hA', hB_eq ▸ hB', hA_eq ▸ htrA', hB_eq ▸ htrB'⟩
    let T : ℕ := Nat.ceil (8 * τ / η ^ 2)
    have hT_ge : 8 * τ / η ^ 2 ≤ (T : ℝ) := Nat.le_ceil _
    have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_ge
    have hTδl_pos : 0 < (T : ℝ) * δl := mul_pos hT_pos hδl0
    have hτ_le_η : τ / ((T : ℝ) * δl) ≤ η := by
      rw [div_le_iff₀ hTδl_pos]
      have h1 : 8 * τ / η ≤ (T : ℝ) * η := by
        have := mul_le_mul_of_nonneg_right hT_ge hη0.le
        have heq : (8 * τ / η ^ 2) * η = 8 * τ / η := by field_simp [hη0.ne']
        linarith
      have h2 : τ ≤ (T : ℝ) * (η / 8) * η := by
        have := mul_le_mul_of_nonneg_right h1 hη0.le
        have heq : (8 * τ / η) * η = 8 * τ := by field_simp [hη0.ne']
        linarith
      dsimp only [δl]
      linarith
    obtain ⟨s, hs_nn, hs_card, hAT, hBT, _, _⟩ := hind T
    let s_fin : Fin n → ℝ := fun i ↦ ((T : ℝ) * δl)⁻¹ * s i
    have hs_fin_nn : ∀ i, 0 ≤ s_fin i := fun i ↦ mul_nonneg (inv_nonneg.mpr hTδl_pos.le) (hs_nn i)
    have hs_fin_card : (Finset.univ.filter fun i ↦ s_fin i ≠ 0).card ≤ T := by
      have hsub : (Finset.univ.filter fun i ↦ s_fin i ≠ 0) ⊆
          Finset.univ.filter fun i ↦ s i ≠ 0 := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, s_fin] at hi ⊢
        exact right_ne_zero_of_mul hi
      exact (Finset.card_le_card hsub).trans hs_card
    have hZ_fin : weightedGram B s_fin = ((T : ℝ) * δl)⁻¹ • weightedGram B s :=
      weightedGram_smul B _ s
    have hratio : ((T : ℝ) * δl)⁻¹ * ((T : ℝ) * δu) = 1 + η := by
      dsimp only [δl, δu]
      field_simp [hT_pos.ne', hη0.ne']
    have hlower : (weightedGram B s_fin - (M - η • (1 : Matrix m m ℝ))).PosSemidef := by
      have hscaled : (((T : ℝ) * δl)⁻¹ •
          (weightedGram B s - (((T : ℝ) * δl) • M - τ • (1 : Matrix m m ℝ)))).PosSemidef :=
        hBT.posSemidef.smul (inv_nonneg.mpr hTδl_pos.le)
      have hpad : ((η - τ / ((T : ℝ) * δl)) • (1 : Matrix m m ℝ)).PosSemidef :=
        posSemidef_smul_one (by linarith)
      have hsum := hscaled.add hpad
      have heq : (((T : ℝ) * δl)⁻¹ •
          (weightedGram B s - (((T : ℝ) * δl) • M - τ • (1 : Matrix m m ℝ)))) +
          (η - τ / ((T : ℝ) * δl)) • (1 : Matrix m m ℝ) =
          weightedGram B s_fin - (M - η • (1 : Matrix m m ℝ)) := by
        rw [hZ_fin, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hTδl_pos.ne', one_smul,
          smul_smul, div_eq_inv_mul, sub_smul]
        abel
      rwa [heq] at hsum
    have hupper : (((1 + η) • M + η • (1 : Matrix m m ℝ)) - weightedGram B s_fin).PosSemidef := by
      have hscaled : (((T : ℝ) * δl)⁻¹ •
          (τ • (1 : Matrix m m ℝ) + ((T : ℝ) * δu) • M - weightedGram B s)).PosSemidef :=
        hAT.posSemidef.smul (inv_nonneg.mpr hTδl_pos.le)
      have hpad : ((η - τ / ((T : ℝ) * δl)) • (1 : Matrix m m ℝ)).PosSemidef :=
        posSemidef_smul_one (by linarith)
      have hsum := hscaled.add hpad
      have heq : (((T : ℝ) * δl)⁻¹ •
          (τ • (1 : Matrix m m ℝ) + ((T : ℝ) * δu) • M - weightedGram B s)) +
          (η - τ / ((T : ℝ) * δl)) • (1 : Matrix m m ℝ) =
          ((1 + η) • M + η • (1 : Matrix m m ℝ)) - weightedGram B s_fin := by
        rw [hZ_fin, smul_sub, smul_add, smul_smul, smul_smul, hratio, div_eq_inv_mul, sub_smul]
        abel
      rwa [heq] at hsum
    exact ⟨s_fin, hs_fin_nn, hs_fin_card, hlower, hupper⟩

end Papers.arxiv_2011_13476
