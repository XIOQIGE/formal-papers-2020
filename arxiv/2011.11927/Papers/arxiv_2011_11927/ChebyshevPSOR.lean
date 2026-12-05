module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Satoshi Takabe,
   "Acceleration of Cooperative Least Mean Square via Chebyshev Periodical Successive
   Over-Relaxation", arXiv:2011.11927 (v1), https://arxiv.org/abs/2011.11927. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ChebyshevSmoother
public import Papers.arxiv_2011_11927.CooperativeLMS
public import Papers.arxiv_2011_11927.LinearAlgebraHelpers

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Chebyshev Periodical Successive Over-Relaxation for Cooperative LMS

This module formalizes the general linear periodical successive over-relaxation (PSOR)
iteration, its characteristic residual polynomial $\beta$, the shifted Chebyshev PSOR relaxation
factors and minimax bound, and the Chebyshev-accelerated cooperative Least Mean Square (LMS)
algorithm together with its weighted-norm and Euclidean convergence bounds in Lean with standard
axioms.

## Main declarations

* **General linear PSOR iteration**: `sorIter`, `sorIter_eq_one_sub_mulVec`,
  `psorPeriodMatrix`, `psorBetaPoly`, `psorPeriodMatrix_eq_aeval`,
  `psorPeriodMatrix_mulVec_of_eigenvector`, `sorIter_period_eq_psorPeriodMatrix`.
* **Chebyshev PSOR factors and minimax bound**: `chebyshevPsorFactor`,
  `chebyshevPsorFactor_eq_chebyshevWeight_rev`, `chebyshevPsorFactor_mem_Ioo`,
  `chebyshevPsorFactor_pos`, `psorBetaPoly_chebyshev_eq_chebyshevResidualPoly`,
  `abs_eval_psorBetaPoly_chebyshev_le`.
* **Chebyshev cooperative LMS and convergence bounds**: `chebCoopLmsIter`,
  `coopLmsErrorMatrix`, `chebCoopLmsIter_sub_fixedPoint`, `chebCoopLms_period_error`,
  `symmErrorMatrix`, `symmErrorMatrix_eq_one_sub`, `isHermitian_symmErrorMatrix`,
  `invSqrtMatrix_mul_psorPeriodMatrix_mul_sqrtMatrix`, `chebCoopLms_weighted_error_le`,
  `chebCoopLms_euclidean_error_le`.
-/

@[expose] public section

namespace Papers.arxiv_2011_11927

open Finset Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. General Linear PSOR Iteration and Characteristic Polynomial -/

section GeneralPSOR

/-- Linear successive over-relaxation (SOR) iteration
$x^{(k+1)} = x^{(k)} + \omega_k (A x^{(k)} - x^{(k)})$ starting from $x^{(0)} = x_0$. -/
def sorIter {n : Type*} [Fintype n] (A : Matrix n n ℝ) (ω : ℕ → ℝ) (x₀ : n → ℝ) :
    ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => sorIter A ω x₀ k + ω k • (A *ᵥ sorIter A ω x₀ k - sorIter A ω x₀ k)

/-- Definitional evaluation of `sorIter` at step `0`. -/
@[simp, grind =]
theorem sorIter_zero {n : Type*} [Fintype n] (A : Matrix n n ℝ) (ω : ℕ → ℝ) (x₀ : n → ℝ) :
    sorIter A ω x₀ 0 = x₀ := rfl

/-- Definitional evaluation of `sorIter` at step `k + 1`. -/
@[simp, grind =]
theorem sorIter_succ {n : Type*} [Fintype n] (A : Matrix n n ℝ) (ω : ℕ → ℝ) (x₀ : n → ℝ)
    (k : ℕ) :
    sorIter A ω x₀ (k + 1) =
      sorIter A ω x₀ k + ω k • (A *ᵥ sorIter A ω x₀ k - sorIter A ω x₀ k) := rfl

/-- Linear update form $x^{(k+1)} = (I - \omega_k (I - A)) x^{(k)}$ of `sorIter`. -/
theorem sorIter_eq_one_sub_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (ω : ℕ → ℝ) (x₀ : n → ℝ) (k : ℕ) :
    sorIter A ω x₀ (k + 1) = (1 - ω k • (1 - A)) *ᵥ sorIter A ω x₀ k := by
  ext i
  simp only [sorIter_succ, sub_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Pairwise commutativity of the linear SOR error factors $I - \omega_s B$ and $I - \omega_t B$.
-/
theorem commute_one_sub_smul {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (ω : ℕ → ℝ) (s t : ℕ) :
    Commute (1 - ω s • B) (1 - ω t • B) := by
  have h : ∀ k, 1 - ω k • B =
      Polynomial.aeval B (1 - Polynomial.C (ω k) * Polynomial.X) := fun k ↦ by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [h s, h t, Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

/-- Period matrix $U(\{\omega_k\}_{k=0}^{T-1}) = \prod_{k=0}^{T-1} (I - \omega_k B)$ of one PSOR
cycle of length `T`. -/
def psorPeriodMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (ω : ℕ → ℝ) (T : ℕ) : Matrix n n ℝ :=
  (Finset.range T).noncommProd (fun k ↦ 1 - ω k • B)
    (fun s _ t _ _ ↦ commute_one_sub_smul B ω s t)

/-- Characteristic polynomial $\beta(\lambda; \{\omega_k\}_{k=0}^{T-1}) =
\prod_{k=0}^{T-1} (1 - \omega_k \lambda)$ associated with one PSOR cycle of length `T`. -/
noncomputable def psorBetaPoly (ω : ℕ → ℝ) (T : ℕ) : Polynomial ℝ :=
  ∏ k ∈ Finset.range T, (1 - Polynomial.C (ω k) * Polynomial.X)

/-- Evaluation of `psorBetaPoly` at `0` equals `1`. -/
@[simp, grind =]
theorem psorBetaPoly_zero (ω : ℕ → ℝ) : psorBetaPoly ω 0 = 1 := by
  simp [psorBetaPoly]

/-- Inductive step for `psorBetaPoly` over `T + 1` factors. -/
theorem psorBetaPoly_succ (ω : ℕ → ℝ) (T : ℕ) :
    psorBetaPoly ω (T + 1) =
      (1 - Polynomial.C (ω T) * Polynomial.X) * psorBetaPoly ω T := by
  rw [psorBetaPoly, Finset.prod_range_succ, mul_comm]
  rfl

/-- Matrix polynomial identity $U(\{\omega_k\}_{k=0}^{T-1}) = \beta(B; \{\omega_k\}_{k=0}^{T-1})$.
-/
theorem psorPeriodMatrix_eq_aeval {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (ω : ℕ → ℝ) (T : ℕ) :
    psorPeriodMatrix B ω T = Polynomial.aeval B (psorBetaPoly ω T) := by
  rw [psorPeriodMatrix, psorBetaPoly]
  have hcomm : Set.Pairwise (↑(Finset.range T) : Set ℕ) fun s t ↦
      Commute (1 - Polynomial.C (ω s) * Polynomial.X) (1 - Polynomial.C (ω t) * Polynomial.X) :=
    fun _ _ _ _ _ ↦ Commute.all _ _
  have hprod : (∏ k ∈ Finset.range T, (1 - Polynomial.C (ω k) * Polynomial.X)) =
      (Finset.range T).noncommProd (fun k ↦ 1 - Polynomial.C (ω k) * Polynomial.X) hcomm :=
    (Finset.noncommProd_eq_prod _ _).symm
  rw [hprod, Finset.map_noncommProd (Finset.range T) _ hcomm (Polynomial.aeval B)]
  refine Finset.noncommProd_congr rfl (fun k _ ↦ ?_) _
  simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `psorPeriodMatrix` at `T = 0` equals `1`. -/
@[simp, grind =]
theorem psorPeriodMatrix_zero {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (ω : ℕ → ℝ) :
    psorPeriodMatrix B ω 0 = 1 := by
  simp [psorPeriodMatrix_eq_aeval]

/-- Inductive step for `psorPeriodMatrix` over `T + 1` factors. -/
theorem psorPeriodMatrix_succ {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (ω : ℕ → ℝ) (T : ℕ) :
    psorPeriodMatrix B ω (T + 1) = (1 - ω T • B) * psorPeriodMatrix B ω T := by
  rw [psorPeriodMatrix_eq_aeval, psorBetaPoly_succ, map_mul, psorPeriodMatrix_eq_aeval]
  simp [Algebra.algebraMap_eq_smul_one]

private lemma pow_mulVec_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} {v : n → ℝ} {lam : ℝ}
    (heig : B *ᵥ v = lam • v) (k : ℕ) :
    (B ^ k) *ᵥ v = lam ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mulVec_mulVec, heig, mulVec_smul, ih, smul_smul, mul_comm, ← pow_succ]

private lemma aeval_mulVec_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} {v : n → ℝ} {lam : ℝ}
    (heig : B *ᵥ v = lam • v) (p : Polynomial ℝ) :
    (Polynomial.aeval B p) *ᵥ v = p.eval lam • v := by
  refine Polynomial.induction_on' p (fun p q ihp ihq ↦ ?_) (fun k a ↦ ?_)
  · rw [map_add, Polynomial.eval_add, add_mulVec, ihp, ihq, add_smul]
  · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mulVec, pow_mulVec_of_eigenvector heig k, smul_smul, Polynomial.eval_monomial]

/-- Action of `psorPeriodMatrix B ω T` on an eigenvector `v` of `B` with eigenvalue `lam`. -/
theorem psorPeriodMatrix_mulVec_of_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℝ} {v : n → ℝ} {lam : ℝ}
    (heig : B *ᵥ v = lam • v) (ω : ℕ → ℝ) (T : ℕ) :
    psorPeriodMatrix B ω T *ᵥ v = (psorBetaPoly ω T).eval lam • v := by
  rw [psorPeriodMatrix_eq_aeval, aeval_mulVec_of_eigenvector heig]

private lemma sorIter_add_eq_psorPeriodMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (ω : ℕ → ℝ) (x₀ : n → ℝ) (m j : ℕ) :
    sorIter A ω x₀ (m + j) =
      psorPeriodMatrix (1 - A) (fun k ↦ ω (m + k)) j *ᵥ sorIter A ω x₀ m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, sorIter_eq_one_sub_mulVec, ih, mulVec_mulVec, psorPeriodMatrix_succ]

private lemma periodic_shift_mul {ω : ℕ → ℝ} {T : ℕ} (hper : ∀ k, ω (k + T) = ω k)
    (ℓ k : ℕ) : ω (ℓ * T + k) = ω k := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hidx : (ℓ + 1) * T + k = (ℓ * T + k) + T := by ring
    rw [hidx, hper, ih]

/-- Period-`T` update relation $x^{((\ell + 1) T)} = U(\{\omega_k\}_{k=0}^{T-1}) x^{(\ell T)}$
for `sorIter` with `T`-periodic relaxation factors. -/
theorem sorIter_period_eq_psorPeriodMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {ω : ℕ → ℝ} {T : ℕ}
    (hper : ∀ k, ω (k + T) = ω k) (x₀ : n → ℝ) (ℓ : ℕ) :
    sorIter A ω x₀ ((ℓ + 1) * T) =
      psorPeriodMatrix (1 - A) ω T *ᵥ sorIter A ω x₀ (ℓ * T) := by
  have hsucc : (ℓ + 1) * T = ℓ * T + T := Nat.succ_mul ℓ T
  rw [hsucc, sorIter_add_eq_psorPeriodMatrix]
  congr 1
  simp only [psorPeriodMatrix]
  refine Finset.noncommProd_congr rfl (fun k _ ↦ ?_) _
  rw [periodic_shift_mul hper ℓ k]

end GeneralPSOR

/-! ### 2. Chebyshev PSOR Factors and Minimax Property -/

section ChebyshevFactors

/-- The `k`-th Chebyshev PSOR relaxation factor $\omega_k^{\mathrm{ch}}$ on $[a, b]$ for period
`T`:
$\omega_k^{\mathrm{ch}} = \left[\frac{b + a}{2} + \frac{b - a}{2}
\cos\left(\frac{2k + 1}{2T}\pi\right)\right]^{-1}$. -/
noncomputable def chebyshevPsorFactor (T : ℕ) (a b : ℝ) (k : ℕ) : ℝ :=
  ((b + a) / 2 + ((b - a) / 2) * Real.cos ((2 * (k : ℝ) + 1) / (2 * (T : ℝ)) * Real.pi))⁻¹

/-- Definitional expansion of `chebyshevPsorFactor`. -/
theorem chebyshevPsorFactor_def (T : ℕ) (a b : ℝ) (k : ℕ) :
    chebyshevPsorFactor T a b k =
      ((b + a) / 2 +
        ((b - a) / 2) * Real.cos ((2 * (k : ℝ) + 1) / (2 * (T : ℝ)) * Real.pi))⁻¹ := rfl

/-- Identification of `chebyshevPsorFactor T a b k` ($k < T$) with the reversed shifted Chebyshev
weight `Polynomial.chebyshevWeight T a b (T - 1 - k)`. -/
theorem chebyshevPsorFactor_eq_chebyshevWeight_rev {T k : ℕ} (hT : 1 ≤ T) (hk : k < T)
    (a b : ℝ) :
    chebyshevPsorFactor T a b k = Polynomial.chebyshevWeight T a b (T - 1 - k) := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((T - 1 - k : ℕ) : ℝ) = (T : ℝ) - 1 - (k : ℝ) := by
    have hle : 1 + k ≤ T := by omega
    rw [Nat.sub_sub, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    ring
  have hang : (2 * ((T - 1 - k : ℕ) : ℝ) + 1) * Real.pi / (2 * (T : ℝ)) =
      Real.pi - (2 * (k : ℝ) + 1) / (2 * (T : ℝ)) * Real.pi := by
    rw [hcast]
    field_simp [hT_ne]
    ring
  rw [chebyshevPsorFactor_def, Polynomial.chebyshevWeight_def, Polynomial.chebyshevRoot_def,
    hang, Real.cos_pi_sub]
  ring_nf

/-- For $1 \le T$, $k < T$, and $0 < a < b$, the Chebyshev PSOR factor $\omega_k^{\mathrm{ch}}$
lies strictly in $(1/b, 1/a)$. -/
theorem chebyshevPsorFactor_mem_Ioo {T k : ℕ} (hT : 1 ≤ T) (hk : k < T)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    chebyshevPsorFactor T a b k ∈ Set.Ioo (1 / b) (1 / a) := by
  rw [chebyshevPsorFactor_eq_chebyshevWeight_rev hT hk a b, Polynomial.chebyshevWeight_def]
  have hroot := Polynomial.chebyshevRoot_mem_Ioo (by omega : T - 1 - k < T) hab
  have hpos : 0 < Polynomial.chebyshevRoot T a b (T - 1 - k) := lt_trans ha hroot.1
  rw [Set.mem_Ioo, one_div, one_div]
  exact ⟨inv_strictAnti₀ hpos hroot.2, inv_strictAnti₀ ha hroot.1⟩

/-- Positivity of the Chebyshev PSOR factor $\omega_k^{\mathrm{ch}}$ for $1 \le T$, $k < T$, and
$0 < a < b$. -/
theorem chebyshevPsorFactor_pos {T k : ℕ} (hT : 1 ≤ T) (hk : k < T)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < chebyshevPsorFactor T a b k :=
  lt_trans (one_div_pos.mpr (lt_trans ha hab)) (chebyshevPsorFactor_mem_Ioo hT hk ha hab).1

/-- Exact identity between `psorBetaPoly (chebyshevPsorFactor T a b) T` and
`Polynomial.chebyshevResidualPoly T a b` for $1 \le T$ and $0 < a < b$. -/
theorem psorBetaPoly_chebyshev_eq_chebyshevResidualPoly {T : ℕ} (hT : 1 ≤ T)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    psorBetaPoly (chebyshevPsorFactor T a b) T = Polynomial.chebyshevResidualPoly T a b := by
  rw [psorBetaPoly, Polynomial.chebyshevResidualPoly_eq_prod hT ha hab]
  have hcongr :
      (∏ k ∈ Finset.range T, (1 - Polynomial.C (chebyshevPsorFactor T a b k) * Polynomial.X)) =
        ∏ k ∈ Finset.range T,
          (1 - Polynomial.C (Polynomial.chebyshevWeight T a b (T - 1 - k)) * Polynomial.X) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [chebyshevPsorFactor_eq_chebyshevWeight_rev hT (Finset.mem_range.mp hk) a b]
  rw [hcongr]
  exact Finset.prod_range_reflect
    (fun t ↦ 1 - Polynomial.C (Polynomial.chebyshevWeight T a b t) * Polynomial.X) T

/-- Uniform minimax bound $|\beta(\lambda; \{\omega_k^{\mathrm{ch}}\}_{k=0}^{T-1})| \le
T_T((b + a)/(b - a))^{-1}$ for $\lambda \in [a, b]$ ($1 \le T$, $0 < a < b$). -/
theorem abs_eval_psorBetaPoly_chebyshev_le {T : ℕ} (hT : 1 ≤ T)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {lam : ℝ} (hlam : lam ∈ Set.Icc a b) :
    |(psorBetaPoly (chebyshevPsorFactor T a b) T).eval lam| ≤
      ((Polynomial.Chebyshev.T ℝ T).eval ((b + a) / (b - a)))⁻¹ := by
  rw [psorBetaPoly_chebyshev_eq_chebyshevResidualPoly hT ha hab]
  exact Polynomial.abs_eval_chebyshevResidualPoly_le hT ha hab hlam

end ChebyshevFactors

/-! ### 3. Chebyshev Cooperative LMS Algorithm and Convergence Analysis -/

section ChebyshevCoopLMS

/-- Agent-level Chebyshev cooperative LMS iteration starting from zero initial state. -/
noncomputable def chebCoopLmsIter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m N : ℕ} (H : V → Matrix (Fin m) (Fin N) ℝ)
    (y : V → Fin m → ℝ) (η μ : ℝ) (T : ℕ) (a b : ℝ) : ℕ → V → Fin N → ℝ
  | 0, _, _ => 0
  | t + 1, k, r =>
    let u : V → Fin N → ℝ := fun j ↦
      chebCoopLmsIter G H y η μ T a b t j +
        μ • ((H j)ᵀ *ᵥ (y j - H j *ᵥ chebCoopLmsIter G H y η μ T a b t j))
    let v : ℝ := u k r + η * ∑ j ∈ G.neighborFinset k, (u j r - u k r)
    let ω : ℝ := chebyshevPsorFactor T a b (t % T)
    (1 - ω) * chebCoopLmsIter G H y η μ T a b t k r + ω * v

/-- Evaluation of `chebCoopLmsIter` at step `0`. -/
@[simp]
theorem chebCoopLmsIter_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m N : ℕ} (H : V → Matrix (Fin m) (Fin N) ℝ)
    (y : V → Fin m → ℝ) (η μ : ℝ) (T : ℕ) (a b : ℝ) (k : V) (r : Fin N) :
    chebCoopLmsIter G H y η μ T a b 0 k r = 0 := rfl

/-- Global error matrix $B = I - Q$ for cooperative LMS. -/
def coopLmsErrorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (η μ : ℝ) :
    Matrix (V × Fin N) (V × Fin N) ℝ :=
  1 - coopLmsMatrix G H η μ

/-- Definitional unfolding of `coopLmsErrorMatrix`. -/
lemma coopLmsErrorMatrix_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (η μ : ℝ) :
    coopLmsErrorMatrix G H η μ = 1 - coopLmsMatrix G H η μ :=
  rfl

private lemma chebCoopLmsIter_global_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) (y : V → Fin m → ℝ)
    (η μ : ℝ) (T : ℕ) (a b : ℝ) (t : ℕ) :
    let χ : V × Fin N → ℝ := fun p ↦ chebCoopLmsIter G H y η μ T a b t p.1 p.2
    let v : V × Fin N → ℝ :=
      coopLmsMatrix G H η μ *ᵥ χ + consensusMatrix G N η *ᵥ coopLmsOffset H y μ
    (fun p : V × Fin N ↦ chebCoopLmsIter G H y η μ T a b (t + 1) p.1 p.2) =
      χ + chebyshevPsorFactor T a b (t % T) • (v - χ) := by
  intro χ v
  let u : V → Fin N → ℝ := fun j ↦
    (fun s ↦ χ (j, s)) + μ • ((H j)ᵀ *ᵥ (y j - H j *ᵥ (fun s ↦ χ (j, s))))
  have hu_global : (fun p : V × Fin N ↦ u p.1 p.2) =
      coopLmsBlockDiag H μ *ᵥ χ + coopLmsOffset H y μ :=
    gradStepGlobal_eq H y μ χ
  have hv_global : (fun p : V × Fin N ↦
      u p.1 p.2 + η * ∑ j ∈ G.neighborFinset p.1, (u j p.2 - u p.1 p.2)) = v := by
    rw [consensusStepLocal_eq_consensusMatrix G η (fun p : V × Fin N ↦ u p.1 p.2), hu_global,
      mulVec_add, mulVec_mulVec, ← coopLmsMatrix_def]
  ext ⟨k, r⟩
  have hv_kr : u k r + η * ∑ j ∈ G.neighborFinset k, (u j r - u k r) = v (k, r) :=
    congrFun hv_global (k, r)
  change (1 - chebyshevPsorFactor T a b (t % T)) * χ (k, r) +
      chebyshevPsorFactor T a b (t % T) *
        (u k r + η * ∑ j ∈ G.neighborFinset k, (u j r - u k r)) =
    χ (k, r) + chebyshevPsorFactor T a b (t % T) * (v (k, r) - χ (k, r))
  rw [hv_kr]
  ring

/-- Single-step error recurrence for `chebCoopLmsIter` relative to a fixed point `χStar`. -/
theorem chebCoopLmsIter_sub_fixedPoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {y : V → Fin m → ℝ}
    {η μ : ℝ} {χStar : V × Fin N → ℝ}
    (hStar : IsCoopLmsFixedPoint G H y η μ χStar)
    (T : ℕ) (a b : ℝ) (t : ℕ) :
    (fun p : V × Fin N ↦ chebCoopLmsIter G H y η μ T a b (t + 1) p.1 p.2 - χStar p) =
      (1 - chebyshevPsorFactor T a b (t % T) • coopLmsErrorMatrix G H η μ) *ᵥ
        (fun p : V × Fin N ↦ chebCoopLmsIter G H y η μ T a b t p.1 p.2 - χStar p) := by
  let χ : V × Fin N → ℝ := fun p ↦ chebCoopLmsIter G H y η μ T a b t p.1 p.2
  let e : V × Fin N → ℝ := fun p ↦ χ p - χStar p
  let v : V × Fin N → ℝ :=
    coopLmsMatrix G H η μ *ᵥ χ + consensusMatrix G N η *ᵥ coopLmsOffset H y μ
  have hv_sub : v - χStar = coopLmsMatrix G H η μ *ᵥ e := by
    dsimp only [v, e]
    conv_lhs => rhs; rw [hStar]
    rw [add_sub_add_right_eq_sub, ← mulVec_sub]
    rfl
  have hnext := chebCoopLmsIter_global_succ G H y η μ T a b t
  ext p
  have hp : chebCoopLmsIter G H y η μ T a b (t + 1) p.1 p.2 =
      χ p + chebyshevPsorFactor T a b (t % T) * (v p - χ p) := congrFun hnext p
  have hvp : v p - χStar p = (coopLmsMatrix G H η μ *ᵥ e) p := congrFun hv_sub p
  simp only [coopLmsErrorMatrix, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  change chebCoopLmsIter G H y η μ T a b (t + 1) p.1 p.2 - χStar p =
    e p - chebyshevPsorFactor T a b (t % T) * (e p - (coopLmsMatrix G H η μ *ᵥ e) p)
  rw [hp, ← hvp]
  dsimp only [e]
  ring

private lemma chebCoopLmsIter_sub_fixedPoint_eq_sorIter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {y : V → Fin m → ℝ}
    {η μ : ℝ} {χStar : V × Fin N → ℝ}
    (hStar : IsCoopLmsFixedPoint G H y η μ χStar)
    (T : ℕ) (a b : ℝ) (t : ℕ) :
    (fun p : V × Fin N ↦ chebCoopLmsIter G H y η μ T a b t p.1 p.2 - χStar p) =
      sorIter (coopLmsMatrix G H η μ) (fun k ↦ chebyshevPsorFactor T a b (k % T)) (-χStar) t := by
  induction t with
  | zero =>
    ext ⟨k, r⟩
    simp
  | succ t ih =>
    rw [chebCoopLmsIter_sub_fixedPoint G hStar T a b t, ih, sorIter_eq_one_sub_mulVec,
      coopLmsErrorMatrix]

/-- Period-`T` error update and power representation for Chebyshev cooperative LMS. -/
theorem chebCoopLms_period_error {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {y : V → Fin m → ℝ}
    {η μ : ℝ} {χStar : V × Fin N → ℝ}
    (hStar : IsCoopLmsFixedPoint G H y η μ χStar)
    {T : ℕ} (hT : 1 ≤ T) (a b : ℝ) (ℓ : ℕ) :
    let e : ℕ → V × Fin N → ℝ :=
      fun t p ↦ chebCoopLmsIter G H y η μ T a b t p.1 p.2 - χStar p
    e ((ℓ + 1) * T) =
        psorPeriodMatrix (coopLmsErrorMatrix G H η μ) (chebyshevPsorFactor T a b) T *ᵥ
          e (ℓ * T) ∧
      e (ℓ * T) =
        (psorPeriodMatrix (coopLmsErrorMatrix G H η μ) (chebyshevPsorFactor T a b) T ^ ℓ) *ᵥ
          (-χStar) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT) with ⟨T', rfl⟩
  intro e
  let ω : ℕ → ℝ := fun k ↦ chebyshevPsorFactor (T' + 1) a b (k % (T' + 1))
  have hper : ∀ k, ω (k + (T' + 1)) = ω k := fun k ↦ by simp only [ω, Nat.add_mod_right]
  have hU : psorPeriodMatrix (coopLmsErrorMatrix G H η μ) ω (T' + 1) =
      psorPeriodMatrix (coopLmsErrorMatrix G H η μ) (chebyshevPsorFactor (T' + 1) a b)
        (T' + 1) := by
    simp only [psorPeriodMatrix]
    refine Finset.noncommProd_congr rfl (fun k hk ↦ ?_) _
    simp only [ω, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
  have hstep : ∀ m : ℕ,
      e ((m + 1) * (T' + 1)) =
        psorPeriodMatrix (coopLmsErrorMatrix G H η μ) (chebyshevPsorFactor (T' + 1) a b)
          (T' + 1) *ᵥ e (m * (T' + 1)) := by
    intro m
    dsimp only [e]
    rw [chebCoopLmsIter_sub_fixedPoint_eq_sorIter G hStar (T' + 1) a b ((m + 1) * (T' + 1)),
      chebCoopLmsIter_sub_fixedPoint_eq_sorIter G hStar (T' + 1) a b (m * (T' + 1)),
      sorIter_period_eq_psorPeriodMatrix (coopLmsMatrix G H η μ) hper (-χStar) m,
      ← coopLmsErrorMatrix, hU]
  refine ⟨hstep ℓ, ?_⟩
  induction ℓ with
  | zero =>
    ext p
    simp [e]
  | succ ℓ ih =>
    rw [hstep ℓ, ih, mulVec_mulVec, ← pow_succ']

/-- Symmetrized cooperative LMS error matrix
$M^{-1/2} B M^{1/2} = I - M^{1/2} D M^{1/2}$. -/
noncomputable def symmErrorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η : ℝ} (μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef) :
    Matrix (V × Fin N) (V × Fin N) ℝ :=
  invSqrtMatrix hM * coopLmsErrorMatrix G H η μ * sqrtMatrix hM.posSemidef

/-- Symmetric congruence form `1 - M^{1/2} * D * M^{1/2}` of `symmErrorMatrix`. -/
theorem symmErrorMatrix_eq_one_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η : ℝ} (μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef) :
    symmErrorMatrix G H μ hM =
      1 - sqrtMatrix hM.posSemidef * coopLmsBlockDiag H μ * sqrtMatrix hM.posSemidef := by
  rw [symmErrorMatrix, coopLmsErrorMatrix_def, coopLmsMatrix_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, invSqrtMatrix_mul_sqrtMatrix hM]
  congr 1
  have hMsq : consensusMatrix G N η = sqrtMatrix hM.posSemidef * sqrtMatrix hM.posSemidef :=
    (sqrtMatrix_mul_sqrtMatrix hM.posSemidef).symm
  conv_lhs => arg 1; arg 2; arg 1; rw [hMsq]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, invSqrtMatrix_mul_sqrtMatrix hM, Matrix.one_mul,
    Matrix.mul_assoc]

/-- Hermiticity (symmetry) of `symmErrorMatrix`. -/
theorem isHermitian_symmErrorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η : ℝ} (μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef) :
    (symmErrorMatrix G H μ hM).IsHermitian := by
  rw [symmErrorMatrix_eq_one_sub]
  refine Matrix.isHermitian_one.sub ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isHermitian_sqrtMatrix hM.posSemidef).eq, (isHermitian_coopLmsBlockDiag H μ).eq,
    Matrix.mul_assoc]

private lemma conj_pow_of_inv {n : Type*} [Fintype n] [DecidableEq n]
    (L R B : Matrix n n ℝ) (hLR : L * R = 1) (hRL : R * L = 1) (k : ℕ) :
    L * B ^ k * R = (L * B * R) ^ k := by
  induction k with
  | zero => simp [hLR]
  | succ k ih =>
    calc L * B ^ (k + 1) * R
          = L * (B ^ k * 1 * B) * R := by rw [pow_succ, Matrix.mul_one]
      _ = L * (B ^ k * (R * L) * B) * R := by rw [hRL]
      _ = (L * B ^ k * R) * (L * B * R) := by simp only [Matrix.mul_assoc]
      _ = (L * B * R) ^ (k + 1) := by rw [ih, pow_succ]

private lemma conj_aeval_of_inv {n : Type*} [Fintype n] [DecidableEq n]
    (L R B : Matrix n n ℝ) (hLR : L * R = 1) (hRL : R * L = 1) (p : Polynomial ℝ) :
    L * Polynomial.aeval B p * R = Polynomial.aeval (L * B * R) p := by
  refine Polynomial.induction_on' p (fun p q ihp ihq ↦ ?_) (fun k a ↦ ?_)
  · rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, ihp, ihq]
  · rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, Matrix.mul_smul, Matrix.smul_mul,
      conj_pow_of_inv L R B hLR hRL k]

/-- Conjugation identity relating `psorPeriodMatrix` of `coopLmsErrorMatrix` to `Polynomial.aeval`
of `symmErrorMatrix`. -/
theorem invSqrtMatrix_mul_psorPeriodMatrix_mul_sqrtMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η : ℝ} (μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef) (ω : ℕ → ℝ) (T : ℕ) :
    invSqrtMatrix hM * psorPeriodMatrix (coopLmsErrorMatrix G H η μ) ω T *
        sqrtMatrix hM.posSemidef =
      Polynomial.aeval (symmErrorMatrix G H μ hM) (psorBetaPoly ω T) := by
  rw [psorPeriodMatrix_eq_aeval, symmErrorMatrix]
  exact conj_aeval_of_inv (invSqrtMatrix hM) (sqrtMatrix hM.posSemidef)
    (coopLmsErrorMatrix G H η μ) (invSqrtMatrix_mul_sqrtMatrix hM)
    (sqrtMatrix_mul_invSqrtMatrix hM) (psorBetaPoly ω T)

private lemma coopLmsErrorMatrix_mul_sqrtMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η : ℝ} (μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef) :
    coopLmsErrorMatrix G H η μ * sqrtMatrix hM.posSemidef =
      sqrtMatrix hM.posSemidef * symmErrorMatrix G H μ hM := by
  calc coopLmsErrorMatrix G H η μ * sqrtMatrix hM.posSemidef
        = (sqrtMatrix hM.posSemidef * invSqrtMatrix hM) *
            coopLmsErrorMatrix G H η μ * sqrtMatrix hM.posSemidef := by
          rw [sqrtMatrix_mul_invSqrtMatrix hM, Matrix.one_mul]
    _ = sqrtMatrix hM.posSemidef * symmErrorMatrix G H μ hM := by
          simp only [symmErrorMatrix, Matrix.mul_assoc]

/-- Every eigenvalue of `symmErrorMatrix G H μ hM` is a real eigenvalue of
`coopLmsErrorMatrix G H η μ`. -/
theorem exists_eigenvector_coopLmsErrorMatrix_of_symmErrorMatrix
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η : ℝ} (μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef) (i : V × Fin N) :
    ∃ v : V × Fin N → ℝ, v ≠ 0 ∧
      coopLmsErrorMatrix G H η μ *ᵥ v =
        ((isHermitian_symmErrorMatrix G H μ hM).eigenvalues i) • v := by
  set hSymm := isHermitian_symmErrorMatrix G H μ hM
  let w : V × Fin N → ℝ := ⇑(hSymm.eigenvectorBasis i)
  have hw0 : w ≠ 0 :=
    fun h ↦ hSymm.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h)
  refine ⟨sqrtMatrix hM.posSemidef *ᵥ w, ?_, ?_⟩
  · intro hzero
    apply hw0
    calc w = (invSqrtMatrix hM * sqrtMatrix hM.posSemidef) *ᵥ w := by
            rw [invSqrtMatrix_mul_sqrtMatrix hM, one_mulVec]
      _ = invSqrtMatrix hM *ᵥ (sqrtMatrix hM.posSemidef *ᵥ w) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hzero, mulVec_zero]
  · rw [mulVec_mulVec, coopLmsErrorMatrix_mul_sqrtMatrix G H μ hM, ← mulVec_mulVec,
      hSymm.mulVec_eigenvectorBasis i, mulVec_smul]

/-- Every real eigenvalue of `coopLmsErrorMatrix G H η μ` belongs to the spectrum of
`symmErrorMatrix G H μ hM`. -/
theorem mem_range_eigenvalues_symmErrorMatrix_of_eigenvector
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η : ℝ} (μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef)
    {v : V × Fin N → ℝ} {lam : ℝ} (hv : v ≠ 0)
    (heig : coopLmsErrorMatrix G H η μ *ᵥ v = lam • v) :
    lam ∈ Set.range (isHermitian_symmErrorMatrix G H μ hM).eigenvalues := by
  set hSymm := isHermitian_symmErrorMatrix G H μ hM
  rw [← hSymm.spectrum_real_eq_range_eigenvalues, spectrum.mem_iff]
  intro hunit
  let w : V × Fin N → ℝ := invSqrtMatrix hM *ᵥ v
  have hw0 : w ≠ 0 := fun hzero ↦ hv <| by
    calc v = (sqrtMatrix hM.posSemidef * invSqrtMatrix hM) *ᵥ v := by
            rw [sqrtMatrix_mul_invSqrtMatrix hM, one_mulVec]
      _ = sqrtMatrix hM.posSemidef *ᵥ w := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hzero, mulVec_zero]
  have hwe : symmErrorMatrix G H μ hM *ᵥ w = lam • w := by
    calc symmErrorMatrix G H μ hM *ᵥ w
          = (invSqrtMatrix hM * coopLmsErrorMatrix G H η μ *
              (sqrtMatrix hM.posSemidef * invSqrtMatrix hM)) *ᵥ v := by
            simp only [symmErrorMatrix, w, mulVec_mulVec, Matrix.mul_assoc]
      _ = invSqrtMatrix hM *ᵥ (coopLmsErrorMatrix G H η μ *ᵥ v) := by
            rw [sqrtMatrix_mul_invSqrtMatrix hM, Matrix.mul_one, mulVec_mulVec]
      _ = lam • w := by rw [heig, mulVec_smul]
  apply hw0
  apply Matrix.mulVec_injective_of_isUnit hunit
  rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
    Matrix.one_mulVec, hwe, sub_self, Matrix.mulVec_zero]

/-- Equivalence between eigenvalue containment in `[a, b]` for `symmErrorMatrix G H μ hM` and for
real eigenvalues of `coopLmsErrorMatrix G H η μ`. -/
theorem eigenvalues_symmErrorMatrix_mem_Icc_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η : ℝ} (μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef) (a b : ℝ) :
    (∀ i, (isHermitian_symmErrorMatrix G H μ hM).eigenvalues i ∈ Set.Icc a b) ↔
      (∀ lam : ℝ, (∃ v : V × Fin N → ℝ, v ≠ 0 ∧ coopLmsErrorMatrix G H η μ *ᵥ v = lam • v) →
        lam ∈ Set.Icc a b) := by
  refine ⟨fun h lam ⟨v, hv, heig⟩ ↦ ?_, fun h i ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := mem_range_eigenvalues_symmErrorMatrix_of_eigenvector G H μ hM hv heig
    exact h i
  · exact h _ (exists_eigenvector_coopLmsErrorMatrix_of_symmErrorMatrix G H μ hM i)

/-- Characteristic polynomial equality `(coopLmsErrorMatrix G H η μ).charpoly =
(symmErrorMatrix G H μ hM).charpoly`. -/
theorem charpoly_coopLmsErrorMatrix_eq_symmErrorMatrix
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η : ℝ} (μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef) :
    (coopLmsErrorMatrix G H η μ).charpoly = (symmErrorMatrix G H μ hM).charpoly := by
  have hdet : (sqrtMatrix hM.posSemidef).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_sqrtMatrix hM)).ne_zero
  exact Matrix.charpoly_eq_of_mul_eq_mul hdet (coopLmsErrorMatrix_mul_sqrtMatrix G H μ hM)

private lemma symmConj_eigenvector_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {w : n → ℝ} {lam : ℝ} (heig : (1 - A) *ᵥ w = lam • w) :
    A *ᵥ w = (1 - lam) • w := by
  ext p
  have hp := congrFun heig p
  simp only [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp ⊢
  linarith

/-- When both `consensusMatrix G N η` and `coopLmsBlockDiag H μ` are positive definite, every
eigenvalue of `symmErrorMatrix G H μ hM` is strictly less than `1`. -/
theorem eigenvalues_symmErrorMatrix_lt_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η : ℝ} (μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef)
    (hD : (coopLmsBlockDiag H μ).PosDef) (i : V × Fin N) :
    (isHermitian_symmErrorMatrix G H μ hM).eigenvalues i < 1 := by
  set hSymm := isHermitian_symmErrorMatrix G H μ hM
  let w : V × Fin N → ℝ := ⇑(hSymm.eigenvectorBasis i)
  have hw0 : w ≠ 0 :=
    fun h ↦ hSymm.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 h)
  let SDS : Matrix (V × Fin N) (V × Fin N) ℝ :=
    sqrtMatrix hM.posSemidef * coopLmsBlockDiag H μ * sqrtMatrix hM.posSemidef
  have hquad : 0 < w ⬝ᵥ (SDS *ᵥ w) := by
    simpa using (posDef_symmConj_posDef hM hD).dotProduct_mulVec_pos hw0
  have hww : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (w x))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hw0))
  have heig : (1 - SDS) *ᵥ w = (hSymm.eigenvalues i) • w := by
    rw [← symmErrorMatrix_eq_one_sub]
    exact hSymm.mulVec_eigenvectorBasis i
  rw [symmConj_eigenvector_sub heig, dotProduct_smul, smul_eq_mul] at hquad
  linarith [pos_of_mul_pos_left hquad hww.le]

/-- When `consensusMatrix G N η` and `coopLmsBlockDiag H μ` are positive definite with
`‖consensusMatrix G N η‖ ≤ 1` and `‖coopLmsBlockDiag H μ‖ < 1`, every eigenvalue of
`symmErrorMatrix G H μ hM` lies strictly in `(0, 1)`. -/
theorem eigenvalues_symmErrorMatrix_mem_Ioo_zero_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    (H : V → Matrix (Fin m) (Fin N) ℝ) {η : ℝ} (μ : ℝ)
    (hM : (consensusMatrix G N η).PosDef)
    (hD : (coopLmsBlockDiag H μ).PosDef)
    (hMnorm : ‖consensusMatrix G N η‖ ≤ 1)
    (hDnorm : ‖coopLmsBlockDiag H μ‖ < 1) (i : V × Fin N) :
    (isHermitian_symmErrorMatrix G H μ hM).eigenvalues i ∈ Set.Ioo 0 1 := by
  refine ⟨?_, eigenvalues_symmErrorMatrix_lt_one G H μ hM hD i⟩
  set hSymm := isHermitian_symmErrorMatrix G H μ hM
  let wLp : EuclideanSpace ℝ (V × Fin N) := hSymm.eigenvectorBasis i
  let w : V × Fin N → ℝ := ⇑wLp
  have hwLp_norm : ‖wLp‖ = 1 := hSymm.eigenvectorBasis.orthonormal.norm_eq_one i
  let S : Matrix (V × Fin N) (V × Fin N) ℝ := sqrtMatrix hM.posSemidef
  let SDS : Matrix (V × Fin N) (V × Fin N) ℝ := S * coopLmsBlockDiag H μ * S
  have hS_sq : ‖S‖ * ‖S‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, (isHermitian_sqrtMatrix hM.posSemidef).eq,
      sqrtMatrix_mul_sqrtMatrix]
    exact hMnorm
  have hSDS_norm : ‖SDS‖ < 1 := by
    calc ‖SDS‖ ≤ ‖S * coopLmsBlockDiag H μ‖ * ‖S‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖S‖ * ‖coopLmsBlockDiag H μ‖) * ‖S‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = (‖S‖ * ‖S‖) * ‖coopLmsBlockDiag H μ‖ := by ring
      _ ≤ 1 * ‖coopLmsBlockDiag H μ‖ := mul_le_mul_of_nonneg_right hS_sq (norm_nonneg _)
      _ = ‖coopLmsBlockDiag H μ‖ := one_mul _
      _ < 1 := hDnorm
  have heig : (1 - SDS) *ᵥ w = (hSymm.eigenvalues i) • w := by
    rw [← symmErrorMatrix_eq_one_sub]
    exact hSymm.mulVec_eigenvectorBasis i
  have hnorm_eq : ‖WithLp.toLp 2 (SDS *ᵥ w)‖ = |1 - hSymm.eigenvalues i| := by
    have hw_eq : WithLp.toLp 2 w = wLp := rfl
    rw [symmConj_eigenvector_sub heig, WithLp.toLp_smul, hw_eq, norm_smul, hwLp_norm, mul_one,
      Real.norm_eq_abs]
  have hnorm_le : ‖WithLp.toLp 2 (SDS *ᵥ w)‖ ≤ ‖SDS‖ := by
    simpa [hwLp_norm] using Matrix.l2_opNorm_mulVec SDS wLp
  linarith [(abs_lt.mp (lt_of_le_of_lt (hnorm_eq ▸ hnorm_le) hSDS_norm)).2]

private lemma diagonal_pow {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) (k : ℕ) :
    (Matrix.diagonal d) ^ k = Matrix.diagonal (fun i ↦ d i ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
    simp only [pow_succ]

private lemma aeval_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i ↦ p.eval (d i)) := by
  refine Polynomial.induction_on' p (fun p q ihp ihq ↦ ?_) (fun k a ↦ ?_)
  · rw [map_add, ihp, ihq, Matrix.diagonal_add]
    congr 1; ext i; simp
  · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      diagonal_pow, ← Matrix.diagonal_smul]
    congr 1; ext i; simp [Polynomial.eval_monomial]

private lemma l2_opNorm_aeval_isHermitian_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (p : Polynomial ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, |p.eval (hA.eigenvalues i)| ≤ C) :
    ‖Polynomial.aeval A p‖ ≤ C := by
  by_cases hne : Nonempty n
  · set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hUstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
    have haeval : Polynomial.aeval A p =
        U * Matrix.diagonal (fun i ↦ p.eval (hA.eigenvalues i)) * star U := by
      conv_lhs => rw [hspec]
      rw [← conj_aeval_of_inv U (star U) (Matrix.diagonal hA.eigenvalues) hUU hUstarU p,
        aeval_diagonal]
    have hU : ‖U‖ = 1 := by
      have hsq : ‖U‖ * ‖U‖ = 1 := by
        rw [← Matrix.l2_opNorm_conjTranspose_mul_self,
          show Uᴴ * U = 1 from hUstarU, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        simp
      nlinarith [norm_nonneg U]
    have hUstar : ‖star U‖ = 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose, hU]
    have hdiag : ‖Matrix.diagonal (fun i ↦ p.eval (hA.eigenvalues i))‖ ≤ C := by
      rw [Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg hC).mpr hbound
    rw [haeval]
    calc ‖U * Matrix.diagonal (fun i ↦ p.eval (hA.eigenvalues i)) * star U‖
          ≤ ‖U * Matrix.diagonal (fun i ↦ p.eval (hA.eigenvalues i))‖ * ‖star U‖ :=
            Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖Matrix.diagonal (fun i ↦ p.eval (hA.eigenvalues i))‖) * ‖star U‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * C) * 1 := by
            rw [hU, hUstar]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiag zero_le_one) zero_le_one
      _ = C := by ring
  · have : IsEmpty n := not_nonempty_iff.mp hne
    have h0 : Polynomial.aeval A p = 0 := Subsingleton.elim _ _
    simpa [h0] using hC

/-- Weighted $M^{-1/2}$-norm Chebyshev contraction theorem for Chebyshev cooperative LMS over each
period `T` and across `ℓ` periods. -/
theorem chebCoopLms_weighted_error_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {y : V → Fin m → ℝ}
    {η μ : ℝ} {χStar : V × Fin N → ℝ}
    (hStar : IsCoopLmsFixedPoint G H y η μ χStar)
    (hM : (consensusMatrix G N η).PosDef)
    {T : ℕ} (hT : 1 ≤ T) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hSpec : ∀ i, (isHermitian_symmErrorMatrix G H μ hM).eigenvalues i ∈ Set.Icc a b)
    (ℓ : ℕ) :
    let e : ℕ → V × Fin N → ℝ :=
      fun t p ↦ chebCoopLmsIter G H y η μ T a b t p.1 p.2 - χStar p
    let weightedErr : ℕ → EuclideanSpace ℝ (V × Fin N) :=
      fun t ↦ WithLp.toLp 2 (invSqrtMatrix hM *ᵥ e t)
    ‖weightedErr ((ℓ + 1) * T)‖ ≤
        ((Polynomial.Chebyshev.T ℝ T).eval ((b + a) / (b - a)))⁻¹ *
          ‖weightedErr (ℓ * T)‖ ∧
      ‖weightedErr (ℓ * T)‖ ≤
        (((Polynomial.Chebyshev.T ℝ T).eval ((b + a) / (b - a)))⁻¹) ^ ℓ *
          ‖weightedErr 0‖ := by
  intro e weightedErr
  let ρ : ℝ := ((Polynomial.Chebyshev.T ℝ T).eval ((b + a) / (b - a)))⁻¹
  have hρ_nonneg : 0 ≤ ρ :=
    (inv_pos.mpr (lt_trans zero_lt_one (Polynomial.one_lt_chebyshev_T_eval_ratio hT ha hab))).le
  set P := psorPeriodMatrix (coopLmsErrorMatrix G H η μ) (chebyshevPsorFactor T a b) T
  set Psymm :=
    Polynomial.aeval (symmErrorMatrix G H μ hM) (psorBetaPoly (chebyshevPsorFactor T a b) T)
  have hPsymm_norm : ‖Psymm‖ ≤ ρ :=
    l2_opNorm_aeval_isHermitian_le (isHermitian_symmErrorMatrix G H μ hM)
      (psorBetaPoly (chebyshevPsorFactor T a b) T) hρ_nonneg
      fun i ↦ abs_eval_psorBetaPoly_chebyshev_le hT ha hab (hSpec i)
  have hconj : invSqrtMatrix hM * P = Psymm * invSqrtMatrix hM := by
    dsimp only [Psymm]
    rw [← invSqrtMatrix_mul_psorPeriodMatrix_mul_sqrtMatrix G H μ hM
      (chebyshevPsorFactor T a b) T, Matrix.mul_assoc, sqrtMatrix_mul_invSqrtMatrix hM,
      Matrix.mul_one]
  have hstep : ∀ m : ℕ, ‖weightedErr ((m + 1) * T)‖ ≤ ρ * ‖weightedErr (m * T)‖ := by
    intro m
    have hm : e ((m + 1) * T) = P *ᵥ e (m * T) :=
      (chebCoopLms_period_error G hStar hT a b m).1
    have hvec : invSqrtMatrix hM *ᵥ e ((m + 1) * T) =
        Psymm *ᵥ (invSqrtMatrix hM *ᵥ e (m * T)) := by
      rw [hm, mulVec_mulVec, hconj, ← mulVec_mulVec]
    have hnorm : ‖weightedErr ((m + 1) * T)‖ ≤ ‖Psymm‖ * ‖weightedErr (m * T)‖ := by
      change ‖WithLp.toLp 2 (invSqrtMatrix hM *ᵥ e ((m + 1) * T))‖ ≤
        ‖Psymm‖ * ‖weightedErr (m * T)‖
      rw [hvec]
      exact Matrix.l2_opNorm_mulVec Psymm (weightedErr (m * T))
    exact hnorm.trans (mul_le_mul_of_nonneg_right hPsymm_norm (norm_nonneg _))
  refine ⟨hstep ℓ, ?_⟩
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    calc ‖weightedErr ((ℓ + 1) * T)‖
          ≤ ρ * ‖weightedErr (ℓ * T)‖ := hstep ℓ
      _ ≤ ρ * (ρ ^ ℓ * ‖weightedErr 0‖) := mul_le_mul_of_nonneg_left ih hρ_nonneg
      _ = ρ ^ (ℓ + 1) * ‖weightedErr 0‖ := by rw [pow_succ', mul_assoc]

/-- Weighted $M^{-1/2}$-norm Chebyshev contraction theorem stated in terms of real eigenvalues of
`coopLmsErrorMatrix G H η μ`. -/
theorem chebCoopLms_weighted_error_le_of_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {y : V → Fin m → ℝ}
    {η μ : ℝ} {χStar : V × Fin N → ℝ}
    (hStar : IsCoopLmsFixedPoint G H y η μ χStar)
    (hM : (consensusMatrix G N η).PosDef)
    {T : ℕ} (hT : 1 ≤ T) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hSpec : ∀ lam : ℝ,
      (∃ v : V × Fin N → ℝ, v ≠ 0 ∧ coopLmsErrorMatrix G H η μ *ᵥ v = lam • v) →
      lam ∈ Set.Icc a b)
    (ℓ : ℕ) :
    let e : ℕ → V × Fin N → ℝ :=
      fun t p ↦ chebCoopLmsIter G H y η μ T a b t p.1 p.2 - χStar p
    let weightedErr : ℕ → EuclideanSpace ℝ (V × Fin N) :=
      fun t ↦ WithLp.toLp 2 (invSqrtMatrix hM *ᵥ e t)
    ‖weightedErr ((ℓ + 1) * T)‖ ≤
        ((Polynomial.Chebyshev.T ℝ T).eval ((b + a) / (b - a)))⁻¹ *
          ‖weightedErr (ℓ * T)‖ ∧
      ‖weightedErr (ℓ * T)‖ ≤
        (((Polynomial.Chebyshev.T ℝ T).eval ((b + a) / (b - a)))⁻¹) ^ ℓ *
          ‖weightedErr 0‖ :=
  chebCoopLms_weighted_error_le G hStar hM hT ha hab
    ((eigenvalues_symmErrorMatrix_mem_Icc_iff G H μ hM a b).mpr hSpec) ℓ

/-- Euclidean-norm Chebyshev contraction theorem for Chebyshev cooperative LMS with explicit
condition-number constant `C = ‖M^{1/2}‖ * ‖M^{-1/2}‖`. -/
theorem chebCoopLms_euclidean_error_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {y : V → Fin m → ℝ}
    {η μ : ℝ} {χStar : V × Fin N → ℝ}
    (hStar : IsCoopLmsFixedPoint G H y η μ χStar)
    (hM : (consensusMatrix G N η).PosDef)
    {T : ℕ} (hT : 1 ≤ T) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hSpec : ∀ i, (isHermitian_symmErrorMatrix G H μ hM).eigenvalues i ∈ Set.Icc a b)
    (ℓ : ℕ) :
    let e : ℕ → V × Fin N → ℝ :=
      fun t p ↦ chebCoopLmsIter G H y η μ T a b t p.1 p.2 - χStar p
    let C : ℝ := ‖sqrtMatrix hM.posSemidef‖ * ‖invSqrtMatrix hM‖
    ‖WithLp.toLp 2 (e (ℓ * T))‖ ≤
      C * (((Polynomial.Chebyshev.T ℝ T).eval ((b + a) / (b - a)))⁻¹) ^ ℓ *
        ‖WithLp.toLp 2 (e 0)‖ := by
  intro e C
  let ρ : ℝ := ((Polynomial.Chebyshev.T ℝ T).eval ((b + a) / (b - a)))⁻¹
  have hρ_nonneg : 0 ≤ ρ :=
    (inv_pos.mpr (lt_trans zero_lt_one (Polynomial.one_lt_chebyshev_T_eval_ratio hT ha hab))).le
  have hw := (chebCoopLms_weighted_error_le G hStar hM hT ha hab hSpec ℓ).2
  have he_eq : e (ℓ * T) = sqrtMatrix hM.posSemidef *ᵥ (invSqrtMatrix hM *ᵥ e (ℓ * T)) := by
    rw [mulVec_mulVec, sqrtMatrix_mul_invSqrtMatrix hM, one_mulVec]
  have hleft : ‖WithLp.toLp 2 (e (ℓ * T))‖ ≤
      ‖sqrtMatrix hM.posSemidef‖ * ‖WithLp.toLp 2 (invSqrtMatrix hM *ᵥ e (ℓ * T))‖ := by
    rw [congrArg (WithLp.toLp 2) he_eq]
    exact Matrix.l2_opNorm_mulVec (sqrtMatrix hM.posSemidef)
      (WithLp.toLp 2 (invSqrtMatrix hM *ᵥ e (ℓ * T)))
  have hright : ‖WithLp.toLp 2 (invSqrtMatrix hM *ᵥ e 0)‖ ≤
      ‖invSqrtMatrix hM‖ * ‖WithLp.toLp 2 (e 0)‖ :=
    Matrix.l2_opNorm_mulVec (invSqrtMatrix hM) (WithLp.toLp 2 (e 0))
  calc ‖WithLp.toLp 2 (e (ℓ * T))‖
        ≤ ‖sqrtMatrix hM.posSemidef‖ * ‖WithLp.toLp 2 (invSqrtMatrix hM *ᵥ e (ℓ * T))‖ := hleft
    _ ≤ ‖sqrtMatrix hM.posSemidef‖ * (ρ ^ ℓ * ‖WithLp.toLp 2 (invSqrtMatrix hM *ᵥ e 0)‖) :=
          mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ ≤ ‖sqrtMatrix hM.posSemidef‖ * (ρ ^ ℓ * (‖invSqrtMatrix hM‖ * ‖WithLp.toLp 2 (e 0)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hright (pow_nonneg hρ_nonneg ℓ))
            (norm_nonneg _)
    _ = C * ρ ^ ℓ * ‖WithLp.toLp 2 (e 0)‖ := by dsimp only [C]; ring

/-- Euclidean-norm Chebyshev contraction theorem stated in terms of real eigenvalues of
`coopLmsErrorMatrix G H η μ`. -/
theorem chebCoopLms_euclidean_error_le_of_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m N : ℕ}
    {H : V → Matrix (Fin m) (Fin N) ℝ} {y : V → Fin m → ℝ}
    {η μ : ℝ} {χStar : V × Fin N → ℝ}
    (hStar : IsCoopLmsFixedPoint G H y η μ χStar)
    (hM : (consensusMatrix G N η).PosDef)
    {T : ℕ} (hT : 1 ≤ T) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hSpec : ∀ lam : ℝ,
      (∃ v : V × Fin N → ℝ, v ≠ 0 ∧ coopLmsErrorMatrix G H η μ *ᵥ v = lam • v) →
      lam ∈ Set.Icc a b)
    (ℓ : ℕ) :
    let e : ℕ → V × Fin N → ℝ :=
      fun t p ↦ chebCoopLmsIter G H y η μ T a b t p.1 p.2 - χStar p
    let C : ℝ := ‖sqrtMatrix hM.posSemidef‖ * ‖invSqrtMatrix hM‖
    ‖WithLp.toLp 2 (e (ℓ * T))‖ ≤
      C * (((Polynomial.Chebyshev.T ℝ T).eval ((b + a) / (b - a)))⁻¹) ^ ℓ *
        ‖WithLp.toLp 2 (e 0)‖ :=
  chebCoopLms_euclidean_error_le G hStar hM hT ha hab
    ((eigenvalues_symmErrorMatrix_mem_Icc_iff G H μ hM a b).mpr hSpec) ℓ

end ChebyshevCoopLMS

end Papers.arxiv_2011_11927
