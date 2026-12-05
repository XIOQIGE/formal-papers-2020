module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Srinivasan, Naoya Takeishi, "An MCMC
   Method for Uncertainty Set Generation via Operator-Theoretic Metrics", arXiv:2006.03795 (v1),
   https://arxiv.org/abs/2006.03795, DOI: https://doi.org/10.1109/CDC42340.2020.9304222.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Determinant.Compound

/-!
# Discounted Finite-Horizon Koopman Kernels and Principal-Minor Expansions

This file formalizes the finite-horizon Koopman operator kernels and their principal-minor
expansion from Srinivasan and Takeishi (*An MCMC Method for Uncertainty Set Generation via
Operator-Theoretic Metrics*, `arXiv:2006.03795v1`, Section IV.A and Section IV.F Formulation 1).

For finite-dimensional `d × d` real Koopman operator approximations `K₁` and `K₂`, horizon `T`,
discount rate `lambda`, and exterior degree `m`, the discounted finite-horizon Koopman Gram matrix
sums `Real.exp (-lambda * t) • ((K₁ ^ t)ᵀ * (K₂ ^ t))` over `t ∈ Finset.range T`, and the
discounted Koopman kernel is the trace of its order-`m` compound matrix:
`koopmanKernel m T lambda K₁ K₂ = (Matrix.compound m (koopmanGram T lambda K₁ K₂)).trace`.

## Main declarations

* `Papers.arxiv_2006_03795.koopmanGram`, `koopmanGram_def`: the discounted finite-horizon
  Koopman Gram matrix.
* `Papers.arxiv_2006_03795.koopmanKernel`, `koopmanKernel_def`,
  `undiscountedKoopmanKernel`, `undiscountedKoopmanKernel_def`: the discounted and undiscounted
  finite-horizon Koopman kernels.
* `Papers.arxiv_2006_03795.koopmanKernel_eq_sum_principalMinor`,
  `undiscountedKoopmanKernel_eq_sum_principalMinor`: exact equivalence with Formulation 1 expressing
  the kernel as the sum of all `m × m` principal minors of the discounted Gram matrix.
* `Papers.arxiv_2006_03795.obsBlockMatrix`, `obsBlockMatrix_def`, `obsBlockMatrix_apply`,
  `koopmanGram_eq_transpose_mul`, `koopmanKernel_eq_compound_inner`: stacked discounted
  observability block matrix factorization of the Gram matrix and compound-matrix inner product.
* `Papers.arxiv_2006_03795.koopmanGram_transpose`, `koopmanKernel_symm`,
  `koopmanGram_self_posSemidef`, `compound_koopmanGram_self_posSemidef`,
  `koopmanKernel_self_nonneg`, `koopmanKernel_sq_le`, `choose_le_koopmanKernel_self`,
  `one_le_koopmanKernel_self`: symmetry, positive semi-definiteness, Cauchy–Schwarz inequality
  guaranteeing a well-defined cosine-similarity pseudo-metric in `[0, 1]`, and strict positivity
  bounds `(d.choose m : ℝ) ≤ koopmanKernel m T lambda K K` for `1 ≤ T`.
* `Papers.arxiv_2006_03795.koopmanKernel_zero`, `koopmanKernel_one`,
  `koopmanKernel_one_eq_sum_trace`, `koopmanKernel_self_deg`, `koopmanKernel_horizon_one`,
  `koopmanKernel_one_horizon_two_zero`: exact evaluations at degrees `m = 0, 1, d` and horizons
  `T = 1, 2`.

## Source correspondence

* `root.tex`, Section IV.A (Eq. (5), Eq. (6)) and Section IV.F Formulation 1 (Eq. (10)):
  - Eq. (5) -> `undiscountedKoopmanKernel`, `undiscountedKoopmanKernel_eq_trace_compound`
  - Eq. (6) -> `koopmanGram`, `koopmanKernel`
  - Eq. (10) -> `koopmanKernel_eq_sum_principalMinor`,
    `undiscountedKoopmanKernel_eq_sum_principalMinor`
  - Positive-definiteness / Cauchy–Schwarz kernel structure and degree specializations ->
    `obsBlockMatrix`, `koopmanGram_eq_transpose_mul`, `koopmanKernel_eq_compound_inner`,
    `koopmanKernel_symm`, `koopmanGram_self_posSemidef`, `compound_koopmanGram_self_posSemidef`,
    `koopmanKernel_self_nonneg`, `koopmanKernel_sq_le`, `choose_le_koopmanKernel_self`,
    `one_le_koopmanKernel_self`, `koopmanKernel_zero`, `koopmanKernel_one`,
    `koopmanKernel_self_deg`, `koopmanKernel_horizon_one`, `koopmanKernel_one_horizon_two_zero`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2006_03795

/-! ### Discounted Koopman Gram matrix and Koopman kernels -/

/-- The discounted finite-horizon Koopman Gram matrix of two `d × d` real Koopman operator
approximations `K₁` and `K₂` over horizon `T` with discount rate `lambda`:
`∑ t ∈ Finset.range T, Real.exp (-lambda * t) • ((K₁ ^ t)ᵀ * (K₂ ^ t))`. -/
noncomputable def koopmanGram {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ t ∈ Finset.range T, Real.exp (-lambda * (t : ℝ)) • ((K₁ ^ t)ᵀ * (K₂ ^ t))

/-- Definitional equation for `koopmanGram`. -/
theorem koopmanGram_def {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanGram T lambda K₁ K₂ =
      ∑ t ∈ Finset.range T, Real.exp (-lambda * (t : ℝ)) • ((K₁ ^ t)ᵀ * (K₂ ^ t)) :=
  rfl

/-- The order-`m` discounted finite-horizon Koopman kernel of `K₁` and `K₂` over horizon `T` with
discount rate `lambda`, defined as the trace of the order-`m` compound matrix of
`koopmanGram T lambda K₁ K₂`. -/
noncomputable def koopmanKernel (m : ℕ) {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (Matrix.compound m (koopmanGram T lambda K₁ K₂)).trace

/-- Definitional equation for `koopmanKernel`. -/
theorem koopmanKernel_def (m : ℕ) {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel m T lambda K₁ K₂ = (Matrix.compound m (koopmanGram T lambda K₁ K₂)).trace :=
  rfl

/-- The order-`m` undiscounted finite-horizon Koopman kernel (`lambda = 0`) of `K₁` and `K₂` over
horizon `T`. -/
noncomputable def undiscountedKoopmanKernel (m : ℕ) {d : ℕ} (T : ℕ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  koopmanKernel m T 0 K₁ K₂

/-- Definitional equation for `undiscountedKoopmanKernel`. -/
theorem undiscountedKoopmanKernel_def (m : ℕ) {d : ℕ} (T : ℕ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    undiscountedKoopmanKernel m T K₁ K₂ = koopmanKernel m T 0 K₁ K₂ :=
  rfl

/-- Unfolded compound-trace formula for the undiscounted finite-horizon Koopman kernel. -/
theorem undiscountedKoopmanKernel_eq_trace_compound (m : ℕ) {d : ℕ} (T : ℕ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    undiscountedKoopmanKernel m T K₁ K₂ =
      (Matrix.compound m (∑ t ∈ Finset.range T, (K₁ ^ t)ᵀ * (K₂ ^ t))).trace := by
  simp [undiscountedKoopmanKernel_def, koopmanKernel_def, koopmanGram_def]

/-! ### Principal-minor expansion (Formulation 1) -/

/-- **Equivalence with Formulation 1.** For any `m, d, T : ℕ`, `lambda : ℝ`, and `K₁, K₂`, the
discounted finite-horizon Koopman kernel equals the sum of all size-`m` principal minors of the
discounted Koopman Gram matrix. -/
theorem koopmanKernel_eq_sum_principalMinor (m : ℕ) {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel m T lambda K₁ K₂ =
      ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard m,
        (koopmanGram T lambda K₁ K₂).principalMinor I :=
  Matrix.trace_compound_eq_sum_principalMinor m (koopmanGram T lambda K₁ K₂)

/-- Principal-minor expansion of the undiscounted finite-horizon Koopman kernel. -/
theorem undiscountedKoopmanKernel_eq_sum_principalMinor (m : ℕ) {d : ℕ} (T : ℕ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    undiscountedKoopmanKernel m T K₁ K₂ =
      ∑ I ∈ (Finset.univ : Finset (Fin d)).powersetCard m,
        (∑ t ∈ Finset.range T, (K₁ ^ t)ᵀ * (K₂ ^ t)).principalMinor I := by
  rw [undiscountedKoopmanKernel_def, koopmanKernel_eq_sum_principalMinor]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  congr 1
  simp [koopmanGram_def]

/-! ### Discounted observability block matrix and compound inner-product structure -/

/-- The discounted finite-horizon observability block matrix of `K : Matrix (Fin d) (Fin d) ℝ`
over horizon `T` with discount rate `lambda`, stacking the row blocks
`Real.exp (-lambda * t / 2) • K ^ t` for `t = 0, ..., T - 1` via `finProdFinEquiv`. -/
noncomputable def obsBlockMatrix {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin (T * d)) (Fin d) ℝ :=
  Matrix.of fun r j ↦
    let p := finProdFinEquiv.symm r
    Real.exp (-lambda * (p.1 : ℝ) / 2) * (K ^ (p.1 : ℕ)) p.2 j

/-- Definitional equation for `obsBlockMatrix`. -/
theorem obsBlockMatrix_def {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) :
    obsBlockMatrix T lambda K = Matrix.of fun r j ↦
      let p := finProdFinEquiv.symm r
      Real.exp (-lambda * (p.1 : ℝ) / 2) * (K ^ (p.1 : ℕ)) p.2 j :=
  rfl

/-- Block-entry evaluation of `obsBlockMatrix` at row `finProdFinEquiv (t, i)` and column `j`. -/
@[simp, grind =]
theorem obsBlockMatrix_apply {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) (t : Fin T) (i j : Fin d) :
    obsBlockMatrix T lambda K (finProdFinEquiv (t, i)) j =
      Real.exp (-lambda * (t : ℝ) / 2) * (K ^ (t : ℕ)) i j := by
  rw [obsBlockMatrix_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- **Observability Gram factorization.** The discounted Koopman Gram matrix factors as the
product `(obsBlockMatrix T lambda K₁)ᵀ * obsBlockMatrix T lambda K₂`. -/
theorem koopmanGram_eq_transpose_mul {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanGram T lambda K₁ K₂ = (obsBlockMatrix T lambda K₁)ᵀ * obsBlockMatrix T lambda K₂ := by
  ext i j
  rw [koopmanGram_def, Matrix.sum_apply, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range
      (fun t : ℕ ↦ (Real.exp (-lambda * (t : ℝ)) • ((K₁ ^ t)ᵀ * (K₂ ^ t))) i j) T]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.transpose_apply, obsBlockMatrix_apply]
  have hexp : Real.exp (-lambda * (t : ℝ) / 2) * Real.exp (-lambda * (t : ℝ) / 2) =
      Real.exp (-lambda * (t : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    Real.exp (-lambda * (t : ℝ)) * ((K₁ ^ (t : ℕ)) k i * (K₂ ^ (t : ℕ)) k j)
      = (Real.exp (-lambda * (t : ℝ) / 2) * Real.exp (-lambda * (t : ℝ) / 2)) *
          ((K₁ ^ (t : ℕ)) k i * (K₂ ^ (t : ℕ)) k j) := by rw [hexp]
    _ = Real.exp (-lambda * (t : ℝ) / 2) * (K₁ ^ (t : ℕ)) k i *
          (Real.exp (-lambda * (t : ℝ) / 2) * (K₂ ^ (t : ℕ)) k j) := by ring

/-- **Compound Frobenius inner-product factorization.** By Binet–Cauchy functoriality, the
order-`m` discounted Koopman kernel equals the trace inner product of the order-`m` compound
matrices of `obsBlockMatrix T lambda K₁` and `obsBlockMatrix T lambda K₂`. -/
theorem koopmanKernel_eq_compound_inner (m : ℕ) {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel m T lambda K₁ K₂ =
      ((Matrix.compound m (obsBlockMatrix T lambda K₁))ᵀ *
        Matrix.compound m (obsBlockMatrix T lambda K₂)).trace := by
  rw [koopmanKernel_def, koopmanGram_eq_transpose_mul, Matrix.compound_mul,
    Matrix.compound_transpose]

/-- Entrywise Frobenius inner-product formula for `koopmanKernel` in terms of `m × m` minors of
`obsBlockMatrix`. -/
theorem koopmanKernel_eq_sum_compound_mul (m : ℕ) {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel m T lambda K₁ K₂ =
      ∑ r : Fin ((T * d).choose m), ∑ c : Fin (d.choose m),
        Matrix.compound m (obsBlockMatrix T lambda K₁) r c *
          Matrix.compound m (obsBlockMatrix T lambda K₂) r c := by
  rw [koopmanKernel_eq_compound_inner, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Self-kernel formula as a sum of squares of `m × m` minors of `obsBlockMatrix`. -/
theorem koopmanKernel_self_eq_sum_sq (m : ℕ) {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel m T lambda K K =
      ∑ r : Fin ((T * d).choose m), ∑ c : Fin (d.choose m),
        Matrix.compound m (obsBlockMatrix T lambda K) r c ^ 2 := by
  rw [koopmanKernel_eq_sum_compound_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-! ### Symmetry, positive semi-definiteness, Cauchy–Schwarz, and strict lower bounds -/

private lemma posSemidef_transpose_mul_self {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (Bᵀ * B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [star_trivial, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- Transposing the discounted Koopman Gram matrix swaps `K₁` and `K₂`. -/
theorem koopmanGram_transpose {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    (koopmanGram T lambda K₁ K₂)ᵀ = koopmanGram T lambda K₂ K₁ := by
  rw [koopmanGram_eq_transpose_mul, koopmanGram_eq_transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Symmetry of the discounted finite-horizon Koopman kernel in its two operator arguments. -/
theorem koopmanKernel_symm (m : ℕ) {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel m T lambda K₁ K₂ = koopmanKernel m T lambda K₂ K₁ := by
  rw [koopmanKernel_def, ← Matrix.trace_transpose, ← Matrix.compound_transpose,
    koopmanGram_transpose, ← koopmanKernel_def]

/-- The self-Gram matrix `koopmanGram T lambda K K` is positive semi-definite. -/
theorem koopmanGram_self_posSemidef {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) :
    (koopmanGram T lambda K K).PosSemidef := by
  rw [koopmanGram_eq_transpose_mul]
  exact posSemidef_transpose_mul_self (obsBlockMatrix T lambda K)

/-- The order-`m` compound matrix of the self-Gram matrix `koopmanGram T lambda K K` is positive
semi-definite. -/
theorem compound_koopmanGram_self_posSemidef (m : ℕ) {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.compound m (koopmanGram T lambda K K)).PosSemidef := by
  rw [koopmanGram_eq_transpose_mul, Matrix.compound_mul, Matrix.compound_transpose]
  exact posSemidef_transpose_mul_self (Matrix.compound m (obsBlockMatrix T lambda K))

/-- Non-negativity of the self-kernel `koopmanKernel m T lambda K K`. -/
theorem koopmanKernel_self_nonneg (m : ℕ) {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ koopmanKernel m T lambda K K :=
  (compound_koopmanGram_self_posSemidef m T lambda K).trace_nonneg

/-- **Cauchy–Schwarz inequality for the discounted Koopman kernel.** For all `m, d, T : ℕ`,
`lambda : ℝ`, and `K₁, K₂`, `koopmanKernel m T lambda K₁ K₂ ^ 2 ≤
koopmanKernel m T lambda K₁ K₁ * koopmanKernel m T lambda K₂ K₂`, ensuring that the
cosine-similarity ratio lies in `[0, 1]` whenever both self-kernels are positive. -/
theorem koopmanKernel_sq_le (m : ℕ) {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel m T lambda K₁ K₂ ^ 2 ≤
      koopmanKernel m T lambda K₁ K₁ * koopmanKernel m T lambda K₂ K₂ := by
  rw [koopmanKernel_eq_sum_compound_mul, koopmanKernel_self_eq_sum_sq,
    koopmanKernel_self_eq_sum_sq]
  have h1 :
      (∑ r : Fin ((T * d).choose m), ∑ c : Fin (d.choose m),
        Matrix.compound m (obsBlockMatrix T lambda K₁) r c *
          Matrix.compound m (obsBlockMatrix T lambda K₂) r c) =
      ∑ p : Fin ((T * d).choose m) × Fin (d.choose m),
        Matrix.compound m (obsBlockMatrix T lambda K₁) p.1 p.2 *
          Matrix.compound m (obsBlockMatrix T lambda K₂) p.1 p.2 :=
    (Fintype.sum_prod_type fun p : Fin ((T * d).choose m) × Fin (d.choose m) ↦
      Matrix.compound m (obsBlockMatrix T lambda K₁) p.1 p.2 *
        Matrix.compound m (obsBlockMatrix T lambda K₂) p.1 p.2).symm
  have h2 :
      (∑ r : Fin ((T * d).choose m), ∑ c : Fin (d.choose m),
        Matrix.compound m (obsBlockMatrix T lambda K₁) r c ^ 2) =
      ∑ p : Fin ((T * d).choose m) × Fin (d.choose m),
        Matrix.compound m (obsBlockMatrix T lambda K₁) p.1 p.2 ^ 2 :=
    (Fintype.sum_prod_type fun p : Fin ((T * d).choose m) × Fin (d.choose m) ↦
      Matrix.compound m (obsBlockMatrix T lambda K₁) p.1 p.2 ^ 2).symm
  have h3 :
      (∑ r : Fin ((T * d).choose m), ∑ c : Fin (d.choose m),
        Matrix.compound m (obsBlockMatrix T lambda K₂) r c ^ 2) =
      ∑ p : Fin ((T * d).choose m) × Fin (d.choose m),
        Matrix.compound m (obsBlockMatrix T lambda K₂) p.1 p.2 ^ 2 :=
    (Fintype.sum_prod_type fun p : Fin ((T * d).choose m) × Fin (d.choose m) ↦
      Matrix.compound m (obsBlockMatrix T lambda K₂) p.1 p.2 ^ 2).symm
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin ((T * d).choose m) × Fin (d.choose m) ↦
      Matrix.compound m (obsBlockMatrix T lambda K₁) p.1 p.2)
    (fun p : Fin ((T * d).choose m) × Fin (d.choose m) ↦
      Matrix.compound m (obsBlockMatrix T lambda K₂) p.1 p.2)

private lemma compound_submatrix_row_orderEmb {R : Type*} [CommRing R] {m d N : ℕ}
    (f : Fin d ↪o Fin N) (A : Matrix (Fin N) (Fin d) R)
    (c c' : Fin (d.choose m)) :
    Matrix.compound m A
      (Set.powersetCard.finChooseEquiv N m
        (Set.powersetCard.map m f.toEmbedding ((Set.powersetCard.finChooseEquiv d m).symm c)))
      c' =
      Matrix.compound m (A.submatrix f id) c c' := by
  rw [Matrix.compound_apply, Matrix.compound_apply, Equiv.symm_apply_apply]
  let s : Set.powersetCard (Fin d) m := (Set.powersetCard.finChooseEquiv d m).symm c
  let α : Fin m ↪o Fin d := Set.powersetCard.ofFinEmbEquiv.symm s
  have hα : Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.map m f.toEmbedding s) =
      α.trans f := by
    apply Set.powersetCard.ofFinEmbEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [Set.powersetCard.val_map, Set.powersetCard.ofFinEmbEquiv_apply,
      Set.powersetCard.val_ofFinEmb]
    have hs_val : s.1 = Finset.univ.map α.toEmbedding := by
      have hs_eq : Set.powersetCard.ofFinEmbEquiv α = s := Equiv.apply_symm_apply _ s
      simpa [Set.powersetCard.ofFinEmbEquiv_apply, Set.powersetCard.val_ofFinEmb] using
        congrArg Subtype.val hs_eq.symm
    rw [hs_val, Finset.map_map]
    rfl
  change (A.submatrix (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.map m f.toEmbedding s))
    _).det = ((A.submatrix f id).submatrix α _).det
  rw [hα, Matrix.submatrix_submatrix]
  rfl

/-- **Combinatorial lower bound on the self-kernel.** For every positive horizon `1 ≤ T`,
every exterior degree `m`, every discount rate `lambda : ℝ`, and every `d × d` matrix `K`, the
`t = 0` identity block in `obsBlockMatrix` contributes `d.choose m` unit diagonal minors, so
`(d.choose m : ℝ) ≤ koopmanKernel m T lambda K K`. -/
theorem choose_le_koopmanKernel_self {m d T : ℕ} (hT : 1 ≤ T) (lambda : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) :
    (d.choose m : ℝ) ≤ koopmanKernel m T lambda K K := by
  let t₀ : Fin T := ⟨0, hT⟩
  let f : Fin d ↪o Fin (T * d) :=
    { toFun := fun i ↦ finProdFinEquiv (t₀, i)
      inj' := fun i j h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2
      map_rel_iff' := Iff.rfl }
  let rowEmb : Fin (d.choose m) → Fin ((T * d).choose m) := fun c ↦
    Set.powersetCard.finChooseEquiv (T * d) m
      (Set.powersetCard.map m f.toEmbedding ((Set.powersetCard.finChooseEquiv d m).symm c))
  have hsub_one : (obsBlockMatrix T lambda K).submatrix f id =
      (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    rw [Matrix.submatrix_apply, id_eq]
    change obsBlockMatrix T lambda K (finProdFinEquiv (t₀, i)) j = _
    rw [obsBlockMatrix_apply]
    simp [t₀, Matrix.one_apply]
  have hminor_one (c : Fin (d.choose m)) :
      Matrix.compound m (obsBlockMatrix T lambda K) (rowEmb c) c = 1 := by
    rw [compound_submatrix_row_orderEmb f, hsub_one, Matrix.compound_one, Matrix.one_apply_eq]
  rw [koopmanKernel_self_eq_sum_sq, Finset.sum_comm]
  have hterm (c : Fin (d.choose m)) :
      (1 : ℝ) ≤ ∑ r : Fin ((T * d).choose m),
        Matrix.compound m (obsBlockMatrix T lambda K) r c ^ 2 := by
    calc
      (1 : ℝ) = Matrix.compound m (obsBlockMatrix T lambda K) (rowEmb c) c ^ 2 := by
        rw [hminor_one c, one_pow]
      _ ≤ ∑ r : Fin ((T * d).choose m),
            Matrix.compound m (obsBlockMatrix T lambda K) r c ^ 2 :=
        Finset.single_le_sum
          (f := fun r : Fin ((T * d).choose m) ↦
            Matrix.compound m (obsBlockMatrix T lambda K) r c ^ 2)
          (fun r _ ↦ sq_nonneg _) (Finset.mem_univ (rowEmb c))
  calc
    (d.choose m : ℝ) = ∑ _c : Fin (d.choose m), (1 : ℝ) := by simp
    _ ≤ ∑ c : Fin (d.choose m), ∑ r : Fin ((T * d).choose m),
          Matrix.compound m (obsBlockMatrix T lambda K) r c ^ 2 :=
      Finset.sum_le_sum fun c _ ↦ hterm c

/-- **Strict positivity lower bound on the self-kernel.** Whenever `1 ≤ T` and `m ≤ d`, the
self-kernel satisfies `1 ≤ koopmanKernel m T lambda K K` (in particular,
`0 < koopmanKernel m T lambda K K` so the cosine-similarity denominator never vanishes). -/
theorem one_le_koopmanKernel_self {m d T : ℕ} (hT : 1 ≤ T) (hmd : m ≤ d) (lambda : ℝ)
    (K : Matrix (Fin d) (Fin d) ℝ) :
    1 ≤ koopmanKernel m T lambda K K := by
  have hpos : (1 : ℝ) ≤ (d.choose m : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos hmd)
  exact hpos.trans (choose_le_koopmanKernel_self hT lambda K)

/-! ### Exact degree and horizon evaluations -/

/-- In exterior degree `m = 0`, the discounted Koopman kernel is identically `1`. -/
@[simp]
theorem koopmanKernel_zero {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel 0 T lambda K₁ K₂ = 1 := by
  rw [koopmanKernel_def, Matrix.compound_zero, Matrix.trace_one, Fintype.card_fin,
    Nat.choose_zero_right, Nat.cast_one]

/-- In exterior degree `m = 1`, the discounted Koopman kernel equals the trace of the discounted
Koopman Gram matrix. -/
theorem koopmanKernel_one {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel 1 T lambda K₁ K₂ = (koopmanGram T lambda K₁ K₂).trace := by
  rw [koopmanKernel_eq_sum_principalMinor, Matrix.trace]
  symm
  refine Finset.sum_bij (fun (i : Fin d) _ ↦ ({i} : Finset (Fin d)))
    (fun i _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton i⟩)
    (fun i _ j _ hij ↦ Finset.singleton_injective hij)
    (fun I hI ↦ ?_)
    (fun i _ ↦ ?_)
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hI).2
    exact ⟨i, Finset.mem_univ i, rfl⟩
  · rw [Matrix.principalMinor_def, Matrix.det_unique]
    rfl

/-- Expanded trace formula in exterior degree `m = 1`. -/
theorem koopmanKernel_one_eq_sum_trace {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel 1 T lambda K₁ K₂ =
      ∑ t ∈ Finset.range T, Real.exp (-lambda * (t : ℝ)) * ((K₁ ^ t)ᵀ * (K₂ ^ t)).trace := by
  rw [koopmanKernel_one, koopmanGram_def, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul]

/-- In the top exterior degree `m = d`, the discounted Koopman kernel equals the determinant of
the discounted Koopman Gram matrix. -/
theorem koopmanKernel_self_deg {d : ℕ} (T : ℕ) (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel d T lambda K₁ K₂ = (koopmanGram T lambda K₁ K₂).det := by
  rw [koopmanKernel_def, Matrix.compound_self, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.choose_self, Nat.cast_one, smul_eq_mul, mul_one]

/-- Over horizon `T = 1` (the single `t = 0` term), the discounted Koopman kernel equals
`d.choose m`. -/
theorem koopmanKernel_horizon_one (m : ℕ) {d : ℕ} (lambda : ℝ)
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel m 1 lambda K₁ K₂ = (d.choose m : ℝ) := by
  have hgram : koopmanGram 1 lambda K₁ K₂ = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp [koopmanGram_def]
  rw [koopmanKernel_def, hgram, Matrix.compound_one, Matrix.trace_one, Fintype.card_fin]

/-- For `m = 1`, `T = 2`, and `lambda = 0`, the Koopman kernel reduces to `d + (K₁ᵀ * K₂).trace`,
relating the degree-`1` two-step Koopman kernel directly to the baseline Frobenius inner product
`(K₁ᵀ * K₂).trace`. -/
theorem koopmanKernel_one_horizon_two_zero {d : ℕ}
    (K₁ K₂ : Matrix (Fin d) (Fin d) ℝ) :
    koopmanKernel 1 2 0 K₁ K₂ = (d : ℝ) + (K₁ᵀ * K₂).trace := by
  rw [koopmanKernel_one_eq_sum_trace, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Matrix.trace_one]

/-! ### Concrete `2 × 2` witness -/

/-- Concrete `2 × 2` evaluation witness: for `m = 2`, `T = 2`, `lambda = 0`, and diagonal operators
`K₁ = diagonal ![a₁, b₁]` and `K₂ = diagonal ![a₂, b₂]`, the Koopman kernel evaluates to
`(1 + a₁ * a₂) * (1 + b₁ * b₂)`. -/
theorem koopmanKernel_two_diagonal_witness (a₁ b₁ a₂ b₂ : ℝ) :
    koopmanKernel 2 2 0 (Matrix.diagonal ![a₁, b₁]) (Matrix.diagonal ![a₂, b₂]) =
      (1 + a₁ * a₂) * (1 + b₁ * b₂) := by
  have hsum : koopmanGram 2 0 (Matrix.diagonal ![a₁, b₁]) (Matrix.diagonal ![a₂, b₂]) =
      Matrix.diagonal ![1 + a₁ * a₂, 1 + b₁ * b₂] := by
    ext i j
    rw [koopmanGram_def, Finset.sum_range_succ, Finset.sum_range_one]
    fin_cases i <;> fin_cases j <;> simp
  rw [koopmanKernel_self_deg, hsum, Matrix.det_diagonal, Fin.prod_univ_two]
  simp

end Papers.arxiv_2006_03795
