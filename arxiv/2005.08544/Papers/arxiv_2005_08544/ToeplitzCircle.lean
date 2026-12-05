module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2005_08544.CircleSpectralTriple
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Spectral Truncations of the Circle: Toeplitz Operator Systems

This module formalizes the setup and Proposition 8 of Section 3.1 of Walter D. van Suijlekom,
*Gromov--Hausdorff convergence of state spaces for spectral truncations* (`arXiv:2005.08544v1`):

- **Truncated Hilbert space and Toeplitz operator system**: `ToeplitzH`, isometric embedding
  `toeplitzEmbed`, orthogonal projection `toeplitzProj`, operator system `toeplitzOpSys`
  (`Toep_n = P_n C(S¹) P_n = P_n C^∞(S¹) P_n`), truncated Dirac operator `toeplitzDirac`,
  spectral triple `toeplitzSpectralTriple`, and weak-`*` compatibility
  `toeplitzSpectralTriple_agreesWithWeakStar`.
- **Compression `R_n`, circle action `α_x`, vector `|ψ⟩`, symbol map `S_n`, and Proposition 8**:
  `toeplitzCompress`, `toeplitzCircleAction`, `toeplitzPsi`, `toeplitzSymbol`, the normalized
  Hilbert–Schmidt adjoint identity `toeplitz_adjoint_HS`, and the Fejér convolution identity
  `toeplitzSymbol_compress_eq_fejer`.

The `C¹`-contractivity estimates (Lemmas 9–12), Gromov–Hausdorff convergence (Proposition 13), and
the source erratum witness (`OpSystGHconvV6.tex:311`) are formalized in
`Papers.arxiv_2005_08544.ToeplitzCircleConvergence`.

## Source correspondence

- `OpSystGHconvV6.tex`, Section 3.1 (`L335-394`, `arXiv:2005.08544`):
  - Equation (3) (`L340-355`): `ToeplitzH`, `toeplitzEmbed`, `toeplitzProj`, `toeplitzOpSys`,
    `toeplitzOpSys_eq_range_compress`, `toeplitzOpSys_eq_range_compress_smooth`, `toeplitzDirac`,
    `toeplitzSpectralTriple`, `toeplitzSpectralTriple_agreesWithWeakStar`.
  - Section 3.1.1 (`L356-394`, Proposition 8 ): `toeplitzCompress`,
    `toeplitzCircleAction`, `toeplitzPsi`, `toeplitzSymbol`, `toeplitz_adjoint_HS`,
    `toeplitzSymbol_compress_eq_fejer`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Matrix
open scoped Matrix.Norms.L2Operator NNReal Papers.arxiv_2005_08544

namespace Papers.arxiv_2005_08544

noncomputable section

private abbrev circleHaar : Measure CircleSpace := AddCircle.haarAddCircle (T := 2 * Real.pi)

/-! ### 1. Truncated Hilbert Space, Embedding, Projection, and Matrix Entries -/

section TruncatedSpace

/-- The `n`-dimensional truncated Hilbert space `P_n L²(S¹) ≅ ℂⁿ`. -/
abbrev ToeplitzH (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- Matrix entry `T_{jk} = ⟨e_j, T e_k⟩` of an operator `T : B(ToeplitzH n)` in the standard
orthonormal basis. -/
def toeplitzEntry {n : ℕ} (T : ToeplitzH n →L[ℂ] ToeplitzH n) (j k : Fin n) : ℂ :=
  ⟪EuclideanSpace.single j (1 : ℂ), T (EuclideanSpace.single k (1 : ℂ))⟫_ℂ

/-- Matrix representation of `T : B(ToeplitzH n)` in the standard orthonormal basis. -/
def toeplitzMatrix {n : ℕ} (T : ToeplitzH n →L[ℂ] ToeplitzH n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ toeplitzEntry T j k

@[simp] theorem toeplitzMatrix_apply {n : ℕ} (T : ToeplitzH n →L[ℂ] ToeplitzH n) (j k : Fin n) :
    toeplitzMatrix T j k = toeplitzEntry T j k := by rfl

private lemma inner_single_left {n : ℕ} (j : Fin n) (v : ToeplitzH n) :
    ⟪EuclideanSpace.single j (1 : ℂ), v⟫_ℂ = v.ofLp j := by
  simp [EuclideanSpace.inner_single_left]

private lemma toeplitzEntry_eq_ofLp {n : ℕ} (T : ToeplitzH n →L[ℂ] ToeplitzH n) (j k : Fin n) :
    toeplitzEntry T j k = (T (EuclideanSpace.single k (1 : ℂ))).ofLp j :=
  inner_single_left j _

private lemma toeplitzH_eq_sum_single {n : ℕ} (v : ToeplitzH n) :
    v = ∑ k : Fin n, v.ofLp k • EuclideanSpace.single k (1 : ℂ) := by
  ext j
  simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]

private lemma toeplitzMatrix_toEuclideanLin {n : ℕ} (T : ToeplitzH n →L[ℂ] ToeplitzH n)
    (v : ToeplitzH n) : (toeplitzMatrix T).toEuclideanLin v = T v := by
  ext j
  conv_rhs => rw [toeplitzH_eq_sum_single v, map_sum]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, toeplitzMatrix_apply,
    toeplitzEntry_eq_ofLp, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The `ℓ²`-operator norm of the matrix representation `toeplitzMatrix T` equals `‖T‖`. -/
theorem norm_toeplitzMatrix {n : ℕ} (T : ToeplitzH n →L[ℂ] ToeplitzH n) :
    ‖toeplitzMatrix T‖ = ‖T‖ := by
  rw [Matrix.l2_opNorm_def]
  congr 1
  ext v j
  exact congrArg (fun w : ToeplitzH n ↦ w.ofLp j) (toeplitzMatrix_toEuclideanLin T v)

@[simp] theorem toeplitzEntry_zero {n : ℕ} (j k : Fin n) :
    toeplitzEntry (0 : ToeplitzH n →L[ℂ] ToeplitzH n) j k = 0 := by
  simp [toeplitzEntry]

@[simp] theorem toeplitzEntry_add {n : ℕ} (A B : ToeplitzH n →L[ℂ] ToeplitzH n) (j k : Fin n) :
    toeplitzEntry (A + B) j k = toeplitzEntry A j k + toeplitzEntry B j k := by
  simp [toeplitzEntry]

@[simp] theorem toeplitzEntry_sub {n : ℕ} (A B : ToeplitzH n →L[ℂ] ToeplitzH n) (j k : Fin n) :
    toeplitzEntry (A - B) j k = toeplitzEntry A j k - toeplitzEntry B j k := by
  simp [toeplitzEntry]

@[simp] theorem toeplitzEntry_smul {n : ℕ} (c : ℂ) (A : ToeplitzH n →L[ℂ] ToeplitzH n)
    (j k : Fin n) : toeplitzEntry (c • A) j k = c * toeplitzEntry A j k := by
  simp [toeplitzEntry]

theorem toeplitzEntry_one {n : ℕ} (j k : Fin n) :
    toeplitzEntry (1 : ToeplitzH n →L[ℂ] ToeplitzH n) j k = if j = k then 1 else 0 := by
  rw [toeplitzEntry, one_apply_eq_self, inner_single_left]
  simp

theorem toeplitzEntry_adjoint {n : ℕ} (A : ToeplitzH n →L[ℂ] ToeplitzH n) (j k : Fin n) :
    toeplitzEntry A.adjoint j k = conj (toeplitzEntry A k j) := by
  rw [toeplitzEntry, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
  rfl

theorem toeplitzEntry_comp {n : ℕ} (A B : ToeplitzH n →L[ℂ] ToeplitzH n) (j k : Fin n) :
    toeplitzEntry (A.comp B) j k = ∑ l : Fin n, toeplitzEntry A j l * toeplitzEntry B l k := by
  rw [toeplitzEntry_eq_ofLp, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [toeplitzH_eq_sum_single (B (EuclideanSpace.single k (1 : ℂ))), map_sum]
  simp only [map_smul, toeplitzEntry_eq_ofLp, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Two operators on `ToeplitzH n` with identical matrix entries are equal. -/
theorem ext_of_toeplitzEntry {n : ℕ} {A B : ToeplitzH n →L[ℂ] ToeplitzH n}
    (h : ∀ j k : Fin n, toeplitzEntry A j k = toeplitzEntry B j k) : A = B := by
  ext v j
  rw [← toeplitzMatrix_toEuclideanLin A v, ← toeplitzMatrix_toEuclideanLin B v]
  have hm : toeplitzMatrix A = toeplitzMatrix B := Matrix.ext h
  rw [hm]

private lemma trace_eq_sum_toeplitzEntry {n : ℕ} (A : ToeplitzH n →L[ℂ] ToeplitzH n) :
    LinearMap.trace ℂ (ToeplitzH n) A.toLinearMap = ∑ k : Fin n, toeplitzEntry A k k := by
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℂ b A.toLinearMap, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, toeplitzEntry_eq_ofLp]

/-- Isometric embedding `ToeplitzH n →ₗᵢ[ℂ] CircleH` sending the `k`-th basis vector to the
`(k + 1)`-th Fourier mode `e_{k+1} = fourierBasis (k + 1)`. -/
def toeplitzEmbed (n : ℕ) : ToeplitzH n →ₗᵢ[ℂ] CircleH :=
  { toLinearMap :=
      { toFun := fun v ↦
          ∑ k : Fin n, v.ofLp k • fourierBasis (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ)
        map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by simp [Finset.smul_sum, mul_smul] }
    norm_map' := fun v ↦ by
      have hinj : Function.Injective (fun k : Fin n ↦ ((k.1 + 1 : ℕ) : ℤ)) := fun a b hab ↦ by
        dsimp only at hab
        have hnat : a.1 + 1 = b.1 + 1 := by exact_mod_cast hab
        exact Fin.ext (by omega)
      have hortho : Orthonormal ℂ (fun k : Fin n ↦
          fourierBasis (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ)) :=
        (fourierBasis (T := 2 * Real.pi)).orthonormal.comp _ hinj
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖∑ k : Fin n, v.ofLp k • fourierBasis (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ)‖ ^ 2 =
        ‖v‖ ^ 2
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, EuclideanSpace.norm_sq_eq]
      simp only [inner_sum, inner_smul_left, inner_smul_right, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · have hnorm1 : ⟪fourierBasis (T := 2 * Real.pi) ((j.1 + 1 : ℕ) : ℤ),
            fourierBasis (T := 2 * Real.pi) ((j.1 + 1 : ℕ) : ℤ)⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hortho.1 j]
          simp
        rw [hnorm1, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex,
          Complex.ofReal_re]
      · intro k _ hkj
        rw [hortho.2 hkj.symm, mul_zero, mul_zero, map_zero]
      · intro hj; exact False.elim (hj (Finset.mem_univ j)) }

@[simp] theorem toeplitzEmbed_apply (n : ℕ) (v : ToeplitzH n) :
    toeplitzEmbed n v =
      ∑ k : Fin n, v.ofLp k • fourierBasis (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ) := by rfl

theorem toeplitzEmbed_single (n : ℕ) (k : Fin n) :
    toeplitzEmbed n (EuclideanSpace.single k (1 : ℂ)) =
      fourierBasis (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ) := by
  rw [toeplitzEmbed_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

theorem toeplitzEmbed_adjoint_comp_self (n : ℕ) :
    (toeplitzEmbed n).toContinuousLinearMap.adjoint.comp (toeplitzEmbed n).toContinuousLinearMap =
      1 := by
  ext v j
  rw [ContinuousLinearMap.comp_apply, one_apply_eq_self, ← inner_single_left,
    ContinuousLinearMap.adjoint_inner_right, ← inner_single_left]
  change ⟪toeplitzEmbed n (EuclideanSpace.single j (1 : ℂ)), toeplitzEmbed n v⟫_ℂ = _
  rw [(toeplitzEmbed n).inner_map_map]

theorem toeplitzEmbed_adjoint_apply_ofLp (n : ℕ) (ψ : CircleH) (k : Fin n) :
    ((toeplitzEmbed n).toContinuousLinearMap.adjoint ψ).ofLp k =
      (fourierBasis (T := 2 * Real.pi)).repr ψ ((k.1 + 1 : ℕ) : ℤ) := by
  rw [← inner_single_left, ContinuousLinearMap.adjoint_inner_right]
  change ⟪toeplitzEmbed n (EuclideanSpace.single k (1 : ℂ)), ψ⟫_ℂ = _
  rw [toeplitzEmbed_single, HilbertBasis.repr_apply_apply]

/-- Orthogonal spectral projection `P_n : L²(S¹) → L²(S¹)` onto `span_ℂ {e_1, ..., e_n}`. -/
def toeplitzProj (n : ℕ) : CircleH →L[ℂ] CircleH :=
  (toeplitzEmbed n).toContinuousLinearMap.comp (toeplitzEmbed n).toContinuousLinearMap.adjoint

theorem toeplitzProj_def (n : ℕ) :
    toeplitzProj n =
      (toeplitzEmbed n).toContinuousLinearMap.comp
        (toeplitzEmbed n).toContinuousLinearMap.adjoint := by rfl

theorem toeplitzProj_comp_self (n : ℕ) :
    (toeplitzProj n).comp (toeplitzProj n) = toeplitzProj n := by
  ext ψ
  rw [toeplitzProj_def]
  have h := congrArg (fun f : ToeplitzH n →L[ℂ] ToeplitzH n ↦
    f ((toeplitzEmbed n).toContinuousLinearMap.adjoint ψ)) (toeplitzEmbed_adjoint_comp_self n)
  simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h ⊢
  rw [h]

theorem isSelfAdjoint_toeplitzProj (n : ℕ) : IsSelfAdjoint (toeplitzProj n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪(toeplitzEmbed n).toContinuousLinearMap
      ((toeplitzEmbed n).toContinuousLinearMap.adjoint u), v⟫_ℂ =
    ⟪u, (toeplitzEmbed n).toContinuousLinearMap
      ((toeplitzEmbed n).toContinuousLinearMap.adjoint v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

theorem norm_toeplitzEmbed_le_one (n : ℕ) :
    ‖(toeplitzEmbed n).toContinuousLinearMap‖ ≤ 1 :=
  (toeplitzEmbed n).norm_toContinuousLinearMap_le

theorem norm_toeplitzEmbed_adjoint_le_one (n : ℕ) :
    ‖(toeplitzEmbed n).toContinuousLinearMap.adjoint‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact norm_toeplitzEmbed_le_one n

private lemma inner_fourierBasis_circleOpMul (f : C(CircleSpace, ℂ)) (m l : ℤ) :
    ⟪fourierBasis (T := 2 * Real.pi) m,
        circleOpMul f (fourierBasis (T := 2 * Real.pi) l)⟫_ℂ =
      fourierCoeff f (m - l) := by
  rw [MeasureTheory.L2.inner_def]
  have h1 : fourierBasis (T := 2 * Real.pi) m =ᵐ[circleHaar]
      fun x : CircleSpace ↦ fourier (T := 2 * Real.pi) m x := by
    rw [coe_fourierBasis]
    exact coeFn_fourierLp (T := 2 * Real.pi) 2 m
  have h2 : fourierBasis (T := 2 * Real.pi) l =ᵐ[circleHaar]
      fun x : CircleSpace ↦ fourier (T := 2 * Real.pi) l x := by
    rw [coe_fourierBasis]
    exact coeFn_fourierLp (T := 2 * Real.pi) 2 l
  have hae : (fun x : CircleSpace ↦ ⟪(fourierBasis (T := 2 * Real.pi) m) x,
        (circleOpMul f (fourierBasis (T := 2 * Real.pi) l)) x⟫_ℂ) =ᵐ[circleHaar]
      fun x : CircleSpace ↦ fourier (T := 2 * Real.pi) (-(m - l)) x * f x := by
    filter_upwards [h1, h2, circleOpMul_apply_ae f (fourierBasis (T := 2 * Real.pi) l)]
      with x hx1 hx2 hmul
    rw [hmul, hx1, hx2, RCLike.inner_apply]
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hconj : conj (fourier (T := 2 * Real.pi) m (t : CircleSpace)) =
        fourier (T := 2 * Real.pi) (-m) (t : CircleSpace) := by
      rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      push_cast; ring
    have hprod : fourier (T := 2 * Real.pi) l (t : CircleSpace) *
        fourier (T := 2 * Real.pi) (-m) (t : CircleSpace) =
        fourier (T := 2 * Real.pi) (-(m - l)) (t : CircleSpace) := by
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [hconj, mul_assoc, hprod, mul_comm]
  rw [integral_congr_ae hae]
  rfl

/-- Compression of an operator `A : B(L²(S¹))` to `ToeplitzH n`: `A ↦ embed† ∘ A ∘ embed`. -/
def toeplitzRawCompress (n : ℕ) (A : CircleH →L[ℂ] CircleH) :
    ToeplitzH n →L[ℂ] ToeplitzH n :=
  ((toeplitzEmbed n).toContinuousLinearMap.adjoint.comp A).comp
    (toeplitzEmbed n).toContinuousLinearMap

theorem toeplitzRawCompress_def (n : ℕ) (A : CircleH →L[ℂ] CircleH) :
    toeplitzRawCompress n A =
      ((toeplitzEmbed n).toContinuousLinearMap.adjoint.comp A).comp
        (toeplitzEmbed n).toContinuousLinearMap := by rfl

@[simp] theorem toeplitzRawCompress_apply (n : ℕ) (A : CircleH →L[ℂ] CircleH) (v : ToeplitzH n) :
    toeplitzRawCompress n A v =
      (toeplitzEmbed n).toContinuousLinearMap.adjoint (A (toeplitzEmbed n v)) := by rfl

theorem norm_toeplitzRawCompress_le (n : ℕ) (A : CircleH →L[ℂ] CircleH) :
    ‖toeplitzRawCompress n A‖ ≤ ‖A‖ := by
  rw [toeplitzRawCompress_def]
  have he : ‖(toeplitzEmbed n).toContinuousLinearMap‖ ≤ 1 := norm_toeplitzEmbed_le_one n
  have hea : ‖(toeplitzEmbed n).toContinuousLinearMap.adjoint‖ ≤ 1 :=
    norm_toeplitzEmbed_adjoint_le_one n
  calc ‖((toeplitzEmbed n).toContinuousLinearMap.adjoint.comp A).comp
          (toeplitzEmbed n).toContinuousLinearMap‖
      ≤ ‖(toeplitzEmbed n).toContinuousLinearMap.adjoint.comp A‖ *
          ‖(toeplitzEmbed n).toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖(toeplitzEmbed n).toContinuousLinearMap.adjoint‖ * ‖A‖) *
          ‖(toeplitzEmbed n).toContinuousLinearMap‖ := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 * ‖A‖) * 1 := by gcongr
    _ = ‖A‖ := by ring

theorem toeplitzEntry_rawCompress_circleOpMul (n : ℕ) (f : C(CircleSpace, ℂ)) (j k : Fin n) :
    toeplitzEntry (toeplitzRawCompress n (circleOpMul f)) j k =
      fourierCoeff f ((j : ℤ) - (k : ℤ)) := by
  simp only [toeplitzEntry, toeplitzRawCompress_apply, ContinuousLinearMap.adjoint_inner_right]
  change ⟪toeplitzEmbed n (EuclideanSpace.single j (1 : ℂ)),
    circleOpMul f (toeplitzEmbed n (EuclideanSpace.single k (1 : ℂ)))⟫_ℂ = _
  rw [toeplitzEmbed_single, toeplitzEmbed_single, inner_fourierBasis_circleOpMul]
  congr 1
  push_cast
  ring

theorem toeplitzEmbed_comp_rawCompress (n : ℕ) (A : CircleH →L[ℂ] CircleH) :
    ((toeplitzEmbed n).toContinuousLinearMap.comp (toeplitzRawCompress n A)).comp
        (toeplitzEmbed n).toContinuousLinearMap.adjoint =
      ((toeplitzProj n).comp A).comp (toeplitzProj n) := by
  ext ψ
  simp [toeplitzRawCompress_def, toeplitzProj_def, ContinuousLinearMap.comp_apply]

end TruncatedSpace

/-! ### 2. The Toeplitz Operator System and Spectral Triple -/

section ToeplitzSpectralTriple

/-- The `n × n` **Toeplitz operator system** `Toep_n ⊆ B(ToeplitzH n)` consisting of operators
whose matrix entries in `{e_1, ..., e_n}` are constant along diagonals (`T_{jk} = a_{j - k}`). -/
def toeplitzOpSys (n : ℕ) : OperatorSubsystem (ToeplitzH n →L[ℂ] ToeplitzH n) where
  carrier :=
    { carrier := { T | ∃ a : ℤ → ℂ, ∀ j k : Fin n, toeplitzEntry T j k = a ((j : ℤ) - (k : ℤ)) }
      add_mem' := fun {A B} ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨fun m ↦ a m + b m, fun j k ↦ by
        rw [toeplitzEntry_add, ha, hb]⟩
      zero_mem' := ⟨fun _ ↦ 0, fun j k ↦ by simp [toeplitzEntry]⟩
      smul_mem' := fun c {A} ⟨a, ha⟩ ↦ ⟨fun m ↦ c * a m, fun j k ↦ by
        rw [toeplitzEntry_smul, ha]⟩ }
  one_mem' := ⟨fun m ↦ if m = 0 then 1 else 0, fun j k ↦ by
    rw [toeplitzEntry_one]
    have hiff : (j = k) ↔ ((j : ℤ) - (k : ℤ) = 0) := by
      constructor
      · intro h; subst h; simp
      · intro h; exact Fin.ext (by omega)
    by_cases h : j = k
    · simp [h]
    · simp [h, mt hiff.mpr h]⟩
  star_mem' := fun {A} ⟨a, ha⟩ ↦ ⟨fun m ↦ conj (a (-m)), fun j k ↦ by
    change toeplitzEntry A.adjoint j k = conj (a (-((j : ℤ) - (k : ℤ))))
    rw [toeplitzEntry_adjoint, ha]
    have hneg : -((j : ℤ) - (k : ℤ)) = (k : ℤ) - (j : ℤ) := by ring
    rw [hneg]⟩

theorem mem_toeplitzOpSys_iff (n : ℕ) (T : ToeplitzH n →L[ℂ] ToeplitzH n) :
    T ∈ toeplitzOpSys n ↔
      ∃ a : ℤ → ℂ, ∀ j k : Fin n, toeplitzEntry T j k = a ((j : ℤ) - (k : ℤ)) := by
  rfl

/-- Fourier coefficient extraction for trigonometric polynomials supported in `[-(n-1), n-1]`. -/
theorem fourierCoeff_trigPoly {n : ℕ} (a : ℤ → ℂ) {m : ℤ}
    (hm : m ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1)) :
    fourierCoeff
      (⇑(∑ r ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
          a r • fourier (T := 2 * Real.pi) r : C(CircleSpace, ℂ))) m = a m := by
  have hfn :
      (⇑(∑ r ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
          a r • fourier (T := 2 * Real.pi) r : C(CircleSpace, ℂ)) : CircleSpace → ℂ) =
      ∑ r ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1), fun x ↦ a r * fourier (T := 2 * Real.pi) r x := by
    ext x; simp
  have hint : ∀ r ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
      Integrable (fun x : CircleSpace ↦ a r * fourier (T := 2 * Real.pi) r x) circleHaar :=
    fun _ _ ↦ Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  rw [hfn, congr_fun (fourierCoeff.sum _ _ hint) m, Finset.sum_apply]
  simp_rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  rw [Finset.sum_eq_single m (fun r _ hrm ↦ by simp [hrm.symm]) (fun h ↦ absurd hm h)]
  simp

/-- Equality `Toep_n = P_n C^∞(S¹) P_n`: every Toeplitz operator is the compression of a
smooth trigonometric polynomial in `C^∞(S¹)`. -/
theorem toeplitzOpSys_eq_range_compress_smooth (n : ℕ) (T : ToeplitzH n →L[ℂ] ToeplitzH n) :
    T ∈ toeplitzOpSys n ↔
      ∃ f ∈ circleSmoothSubmodule, toeplitzRawCompress n (circleOpMul f) = T := by
  constructor
  · rintro ⟨a, ha⟩
    let f : C(CircleSpace, ℂ) :=
      ∑ r ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1), a r • fourier (T := 2 * Real.pi) r
    have hf : f ∈ circleSmoothSubmodule :=
      circleSmoothSubmodule.sum_mem fun r _ ↦
        circleSmoothSubmodule.smul_mem _ (fourier_mem_circleSmoothSubmodule r)
    refine ⟨f, hf, ext_of_toeplitzEntry fun j k ↦ ?_⟩
    rw [toeplitzEntry_rawCompress_circleOpMul, ha j k]
    have hmem : (j : ℤ) - (k : ℤ) ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1) := by
      rw [Finset.mem_Icc]
      omega
    exact fourierCoeff_trigPoly a hmem
  · rintro ⟨f, _, rfl⟩
    exact ⟨fourierCoeff f, fun j k ↦ toeplitzEntry_rawCompress_circleOpMul n f j k⟩

/-- Equality `Toep_n = P_n C(S¹) P_n`. -/
theorem toeplitzOpSys_eq_range_compress (n : ℕ) (T : ToeplitzH n →L[ℂ] ToeplitzH n) :
    T ∈ toeplitzOpSys n ↔
      ∃ f : C(CircleSpace, ℂ), toeplitzRawCompress n (circleOpMul f) = T := by
  constructor
  · intro hT
    obtain ⟨f, _, hf⟩ := (toeplitzOpSys_eq_range_compress_smooth n T).mp hT
    exact ⟨f, hf⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fourierCoeff f, fun j k ↦ toeplitzEntry_rawCompress_circleOpMul n f j k⟩

/-- The bounded self-adjoint truncated Dirac operator `D_n = P_n D P_n` on `ToeplitzH n`, acting
diagonally with eigenvalue `k + 1` on `e_k`. -/
def toeplitzDiracCLM (n : ℕ) : ToeplitzH n →L[ℂ] ToeplitzH n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun k : Fin n ↦ (((k.1 + 1 : ℕ) : ℂ)) * v.ofLp k
      map_add' := fun u v ↦ by ext k; simp [mul_add]
      map_smul' := fun c v ↦ by ext k; simp [mul_left_comm] }

@[simp] theorem toeplitzDiracCLM_apply_ofLp (n : ℕ) (v : ToeplitzH n) (k : Fin n) :
    (toeplitzDiracCLM n v).ofLp k = (((k.1 + 1 : ℕ) : ℂ)) * v.ofLp k := by rfl

theorem isSelfAdjoint_toeplitzDiracCLM (n : ℕ) : IsSelfAdjoint (toeplitzDiracCLM n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪toeplitzDiracCLM n u, v⟫_ℂ = ⟪u, toeplitzDiracCLM n v⟫_ℂ
  simp only [PiLp.inner_apply, toeplitzDiracCLM_apply_ofLp, RCLike.inner_apply, map_mul,
    map_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem toeplitzEmbed_mem_circleDirac_domain (n : ℕ) (v : ToeplitzH n) :
    toeplitzEmbed n v ∈ circleDirac.domain := by
  rw [toeplitzEmbed_apply]
  exact Submodule.sum_mem _ fun k _ ↦
    circleDirac.domain.smul_mem _ (fourierBasis_mem_circleDirac_domain ((k.1 + 1 : ℕ) : ℤ))

theorem circleDirac_toeplitzEmbed (n : ℕ) (v : ToeplitzH n) :
    circleDirac ⟨toeplitzEmbed n v, toeplitzEmbed_mem_circleDirac_domain n v⟩ =
      toeplitzEmbed n (toeplitzDiracCLM n v) := by
  have hdom : (⟨toeplitzEmbed n v, toeplitzEmbed_mem_circleDirac_domain n v⟩ :
        circleDirac.domain) =
      ∑ k : Fin n, v.ofLp k •
        (⟨fourierBasis (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ),
          fourierBasis_mem_circleDirac_domain ((k.1 + 1 : ℕ) : ℤ)⟩ : circleDirac.domain) :=
    Subtype.ext <| by simp [toeplitzEmbed_apply]
  rw [hdom]
  change circleDirac.toFun _ = _
  rw [map_sum, toeplitzEmbed_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change circleDirac _ = _
  rw [circleDirac.map_smul, circleDirac_fourierBasis, smul_smul, toeplitzDiracCLM_apply_ofLp]
  congr 1
  push_cast
  ring

theorem toeplitzEmbed_adjoint_circleDirac (n : ℕ) (ψ : circleDirac.domain) :
    (toeplitzEmbed n).toContinuousLinearMap.adjoint (circleDirac ψ) =
      toeplitzDiracCLM n ((toeplitzEmbed n).toContinuousLinearMap.adjoint (ψ : CircleH)) := by
  ext k
  rw [toeplitzEmbed_adjoint_apply_ofLp, fourierBasis_repr_circleDirac,
    toeplitzDiracCLM_apply_ofLp, toeplitzEmbed_adjoint_apply_ofLp]
  push_cast
  rfl

/-- Unbounded-operator packaging `D_n = P_n D P_n : ToeplitzH n →ₗ.[ℂ] ToeplitzH n`. -/
def toeplitzDirac (n : ℕ) : ToeplitzH n →ₗ.[ℂ] ToeplitzH n :=
  (toeplitzDiracCLM n : ToeplitzH n →ₗ[ℂ] ToeplitzH n).toPMap ⊤

theorem toeplitzDirac_def (n : ℕ) :
    toeplitzDirac n = (toeplitzDiracCLM n : ToeplitzH n →ₗ[ℂ] ToeplitzH n).toPMap ⊤ := by rfl

/-- The Toeplitz operator system spectral triple `(Toep_n, P_n L²(S¹), P_n D P_n)`. -/
@[expose] def toeplitzSpectralTriple (n : ℕ) : OperatorSystemSpectralTriple (ToeplitzH n) where
  opSys := toeplitzOpSys n
  denseSubspace := ⊤
  dense_denseSubspace := by simp [Dense]
  dirac := toeplitzDirac n
  isSelfAdjoint_dirac := by
    rw [toeplitzDirac_def]
    exact LinearPMap.isSelfAdjoint_toPMap_top (isSelfAdjoint_toeplitzDiracCLM n)
  hasCompactResolvent_dirac := by
    rw [toeplitzDirac_def]
    have hD := LinearPMap.isSelfAdjoint_toPMap_top (isSelfAdjoint_toeplitzDiracCLM n)
    rw [hD.hasCompactResolvent_iff_isCompactOperator_resolvent (z := Complex.I)
      (by simp : RCLike.im Complex.I ≠ 0)]
    exact LinearMap.HasFiniteRange.of_finite_dom.isCompactOperator
  isOperatorLipschitz_mem x := by
    rw [toeplitzDirac_def]
    exact LinearPMap.IsOperatorLipschitz.toPMap_top (toeplitzDiracCLM n)
      ((x : toeplitzOpSys n) : ToeplitzH n →L[ℂ] ToeplitzH n)

theorem toeplitzSpectralTriple_commutatorCLM_eq (n : ℕ)
    (T : toeplitzOpSys n) :
    (toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩ =
      (toeplitzDiracCLM n).comp (T : ToeplitzH n →L[ℂ] ToeplitzH n) -
        (T : ToeplitzH n →L[ℂ] ToeplitzH n).comp (toeplitzDiracCLM n) := by
  ext v k
  let vdom : (toeplitzSpectralTriple n).dirac.domain := ⟨v, Submodule.mem_top⟩
  have h := (toeplitzSpectralTriple n).commutatorCLM_apply_coe ⟨T, trivial⟩ vdom
  exact congrArg (fun w : ToeplitzH n ↦ w.ofLp k) h

theorem toeplitzEntry_commutatorCLM (n : ℕ) (T : toeplitzOpSys n)
    (j k : Fin n) :
    toeplitzEntry ((toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩) j k =
      (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k := by
  rw [toeplitzSpectralTriple_commutatorCLM_eq, toeplitzEntry_sub]
  have h1 : toeplitzEntry ((toeplitzDiracCLM n).comp (T : ToeplitzH n →L[ℂ] ToeplitzH n)) j k =
      (((j.1 + 1 : ℕ) : ℂ)) * toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k := by
    rw [toeplitzEntry_eq_ofLp, ContinuousLinearMap.comp_apply, toeplitzDiracCLM_apply_ofLp,
      ← toeplitzEntry_eq_ofLp]
  have h2 : toeplitzEntry ((T : ToeplitzH n →L[ℂ] ToeplitzH n).comp (toeplitzDiracCLM n)) j k =
      (((k.1 + 1 : ℕ) : ℂ)) * toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k := by
    have hsingle : toeplitzDiracCLM n (EuclideanSpace.single k (1 : ℂ)) =
        (((k.1 + 1 : ℕ) : ℂ)) • EuclideanSpace.single k (1 : ℂ) := by
      ext i
      rw [toeplitzDiracCLM_apply_ofLp, PiLp.smul_apply, smul_eq_mul]
      by_cases hik : i = k
      · subst hik; rfl
      · simp [hik]
    rw [toeplitzEntry_eq_ofLp, ContinuousLinearMap.comp_apply, hsingle, map_smul, PiLp.smul_apply,
      smul_eq_mul, ← toeplitzEntry_eq_ofLp]
  rw [h1, h2]
  push_cast
  ring

theorem lipSeminorm_toeplitzSpectralTriple (n : ℕ) (T : toeplitzOpSys n) :
    (toeplitzSpectralTriple n).lipSeminorm T =
      ‖(toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩‖ :=
  (toeplitzSpectralTriple n).lipSeminorm_of_mem trivial

/-- Weak-`*` compatibility of the Connes metric on `Toep_n` for `n ≥ 1`. -/
theorem toeplitzSpectralTriple_agreesWithWeakStar {n : ℕ} (hn : 0 < n) :
    (toeplitzSpectralTriple n).AgreesWithWeakStar := by
  have : FiniteDimensional ℂ (toeplitzSpectralTriple n).opSys :=
    Module.Finite.of_injective (toeplitzSpectralTriple n).opSys.subtypeCLM.toLinearMap
      Subtype.coe_injective
  refine (toeplitzSpectralTriple n).agreesWithWeakStar_of_finiteDimensional fun x hx ↦ ?_
  let T : toeplitzOpSys n := x.1
  have hx' : (toeplitzSpectralTriple n).commutatorCLM ⟨T, trivial⟩ = 0 := hx
  obtain ⟨a, ha⟩ := (mem_toeplitzOpSys_iff n (T : ToeplitzH n →L[ℂ] ToeplitzH n)).mp T.2
  let c : ℂ := toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) ⟨0, hn⟩ ⟨0, hn⟩
  have ha0 : a 0 = c := by
    have := ha ⟨0, hn⟩ ⟨0, hn⟩
    simpa [c] using this.symm
  refine Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext (ext_of_toeplitzEntry fun j k ↦ ?_)⟩
  change toeplitzEntry (c • (1 : ToeplitzH n →L[ℂ] ToeplitzH n)) j k =
    toeplitzEntry (T : ToeplitzH n →L[ℂ] ToeplitzH n) j k
  rw [toeplitzEntry_smul, toeplitzEntry_one]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, mul_one, ha, sub_self, ha0]
  · simp only [hjk, ↓reduceIte, mul_zero]
    have hent := congrArg (fun A ↦ toeplitzEntry A j k) hx'
    rw [toeplitzEntry_commutatorCLM] at hent
    simp only [toeplitzEntry, zero_apply, inner_zero_right] at hent
    have hdiff : (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr (sub_ne_zero.mpr (fun h ↦ hjk (Fin.ext (by omega))))
    exact (mul_eq_zero.mp hent).resolve_left hdiff |>.symm

end ToeplitzSpectralTriple

/-! ### 3. Maps `R_n`, `α_x`, `|ψ⟩`, `S_n`, and Proposition 8 (`prop:adjoint-HS`) -/

section CompressionAndSymbol

/-- The compression map `R_n : C(S¹) → Toep_n`, `R_n(f) = P_n f P_n`. -/
def toeplitzCompress (n : ℕ) : circleOpSys →ₗ[ℂ] toeplitzOpSys n where
  toFun x :=
    ⟨toeplitzRawCompress n (x : CircleH →L[ℂ] CircleH), by
      have hx : (x : CircleH →L[ℂ] CircleH) = circleOpMul (continuousOfCircleOp x) := by
        conv_lhs => rw [← circleOpOfContinuous_continuousOfCircleOp x, coe_circleOpOfContinuous]
      rw [hx]
      exact (toeplitzOpSys_eq_range_compress n _).mpr ⟨continuousOfCircleOp x, rfl⟩⟩
  map_add' x y := Subtype.ext <| by
    ext v; simp [toeplitzRawCompress_def, ContinuousLinearMap.comp_apply]
  map_smul' c x := Subtype.ext <| by
    ext v; simp [toeplitzRawCompress_def, ContinuousLinearMap.comp_apply]

@[simp] theorem coe_toeplitzCompress (n : ℕ) (x : circleOpSys) :
    ((toeplitzCompress n x : toeplitzOpSys n) : ToeplitzH n →L[ℂ] ToeplitzH n) =
      toeplitzRawCompress n (x : CircleH →L[ℂ] CircleH) := by rfl

theorem toeplitzEntry_compress_circleOpOfContinuous (n : ℕ) (f : C(CircleSpace, ℂ))
    (j k : Fin n) :
    toeplitzEntry (toeplitzCompress n (circleOpOfContinuous f) : ToeplitzH n →L[ℂ] ToeplitzH n)
        j k =
      fourierCoeff f ((j : ℤ) - (k : ℤ)) := by
  rw [coe_toeplitzCompress, coe_circleOpOfContinuous]
  exact toeplitzEntry_rawCompress_circleOpMul n f j k

theorem isUnital_toeplitzCompress (n : ℕ) : OperatorSubsystem.IsUnital (toeplitzCompress n) := by
  rw [OperatorSubsystem.isUnital_iff]
  apply Subtype.ext
  rw [coe_toeplitzCompress, OperatorSubsystem.coe_one, OperatorSubsystem.coe_one]
  ext v j
  have h := congrArg (fun f : ToeplitzH n →L[ℂ] ToeplitzH n ↦ (f v).ofLp j)
    (toeplitzEmbed_adjoint_comp_self n)
  rw [toeplitzRawCompress_apply, one_apply_eq_self]
  exact h

theorem isPositive_toeplitzCompress (n : ℕ) :
    OperatorSubsystem.IsPositive (toeplitzCompress n) := by
  rw [OperatorSubsystem.isPositive_iff]
  intro x hx
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex] at hx ⊢
  intro v
  simp only [coe_toeplitzCompress, toeplitzRawCompress_apply,
    ContinuousLinearMap.adjoint_inner_left]
  exact hx (toeplitzEmbed n v)

/-- Unitary diagonal representation `U_x` of `x ∈ S¹` on `ToeplitzH n`, with diagonal entries
`e^{i(k+1)x}`. -/
def toeplitzUnitary (n : ℕ) (x : CircleSpace) : ToeplitzH n →L[ℂ] ToeplitzH n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun k : Fin n ↦
        fourier (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ) x * v.ofLp k
      map_add' := fun u v ↦ by ext k; simp [mul_add]
      map_smul' := fun c v ↦ by ext k; simp [mul_left_comm] }

@[simp] theorem toeplitzUnitary_apply_ofLp (n : ℕ) (x : CircleSpace) (v : ToeplitzH n)
    (k : Fin n) :
    (toeplitzUnitary n x v).ofLp k =
      fourier (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ) x * v.ofLp k := by rfl

private lemma norm_fourier_eq_one (k : ℤ) (x : CircleSpace) :
    ‖fourier (T := 2 * Real.pi) k x‖ = 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [fourier_coe_apply]
  have harg : (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) / ((2 * Real.pi : ℝ) : ℂ) =
      (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    push_cast; field_simp [hpi]
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_toeplitzUnitary_apply (n : ℕ) (x : CircleSpace) (v : ToeplitzH n) :
    ‖toeplitzUnitary n x v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [toeplitzUnitary_apply_ofLp, norm_mul, norm_fourier_eq_one, one_mul]

private lemma toeplitzUnitary_adjoint_apply_ofLp (n : ℕ) (x : CircleSpace) (v : ToeplitzH n)
    (k : Fin n) :
    ((toeplitzUnitary n x).adjoint v).ofLp k =
      conj (fourier (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ) x) * v.ofLp k := by
  rw [← inner_single_left, ContinuousLinearMap.adjoint_inner_right]
  have hsingle : toeplitzUnitary n x (EuclideanSpace.single k (1 : ℂ)) =
      fourier (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ) x • EuclideanSpace.single k (1 : ℂ) := by
    ext j
    rw [toeplitzUnitary_apply_ofLp, PiLp.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; rfl
    · simp [hjk]
  rw [hsingle, inner_smul_left, inner_single_left]

private lemma toeplitzUnitary_comp_adjoint (n : ℕ) (x : CircleSpace) :
    (toeplitzUnitary n x).comp (toeplitzUnitary n x).adjoint = 1 := by
  ext v k
  rw [ContinuousLinearMap.comp_apply, toeplitzUnitary_apply_ofLp,
    toeplitzUnitary_adjoint_apply_ofLp, one_apply_eq_self, ← mul_assoc,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_fourier_eq_one]
  simp

private lemma norm_toeplitzUnitary_le_one (n : ℕ) (x : CircleSpace) :
    ‖toeplitzUnitary n x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [norm_toeplitzUnitary_apply, one_mul]

/-- The natural circle action `α_x(T) = U_x T U_x^*` on `B(ToeplitzH n)`. -/
def toeplitzCircleAction (n : ℕ) (x : CircleSpace) :
    (ToeplitzH n →L[ℂ] ToeplitzH n) →ₗ[ℂ] (ToeplitzH n →L[ℂ] ToeplitzH n) where
  toFun T := ((toeplitzUnitary n x).comp T).comp (toeplitzUnitary n x).adjoint
  map_add' A B := by ext v; simp [ContinuousLinearMap.comp_apply]
  map_smul' c A := by ext v; simp [ContinuousLinearMap.comp_apply]

theorem toeplitzCircleAction_apply (n : ℕ) (x : CircleSpace)
    (T : ToeplitzH n →L[ℂ] ToeplitzH n) :
    toeplitzCircleAction n x T =
      ((toeplitzUnitary n x).comp T).comp (toeplitzUnitary n x).adjoint := by rfl

theorem toeplitzEntry_circleAction (n : ℕ) (x : CircleSpace)
    (T : ToeplitzH n →L[ℂ] ToeplitzH n) (j k : Fin n) :
    toeplitzEntry (toeplitzCircleAction n x T) j k =
      toeplitzEntry T j k * fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) x := by
  have hsingle : (toeplitzUnitary n x).adjoint (EuclideanSpace.single k (1 : ℂ)) =
      conj (fourier (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ) x) •
        EuclideanSpace.single k (1 : ℂ) := by
    ext i
    rw [toeplitzUnitary_adjoint_apply_ofLp, PiLp.smul_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; rfl
    · simp [hik]
  rw [toeplitzEntry_eq_ofLp, toeplitzCircleAction_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hsingle, map_smul, map_smul, PiLp.smul_apply,
    toeplitzUnitary_apply_ofLp, smul_eq_mul, ← toeplitzEntry_eq_ofLp]
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hprod : conj (fourier (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ) (t : CircleSpace)) *
      fourier (T := 2 * Real.pi) ((j.1 + 1 : ℕ) : ℤ) (t : CircleSpace) =
      fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) (t : CircleSpace) := by
    rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj,
      ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    push_cast; ring
  calc conj (fourier (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ) (t : CircleSpace)) *
        (fourier (T := 2 * Real.pi) ((j.1 + 1 : ℕ) : ℤ) (t : CircleSpace) *
          toeplitzEntry T j k)
      = toeplitzEntry T j k *
          (conj (fourier (T := 2 * Real.pi) ((k.1 + 1 : ℕ) : ℤ) (t : CircleSpace)) *
            fourier (T := 2 * Real.pi) ((j.1 + 1 : ℕ) : ℤ) (t : CircleSpace)) := by ring
    _ = toeplitzEntry T j k * fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) (t : CircleSpace) := by
        rw [hprod]

theorem norm_toeplitzCircleAction_le (n : ℕ) (x : CircleSpace)
    (T : ToeplitzH n →L[ℂ] ToeplitzH n) :
    ‖toeplitzCircleAction n x T‖ ≤ ‖T‖ := by
  rw [toeplitzCircleAction_apply]
  have hu : ‖toeplitzUnitary n x‖ ≤ 1 := norm_toeplitzUnitary_le_one n x
  have hu' : ‖(toeplitzUnitary n x).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]; exact hu
  calc ‖((toeplitzUnitary n x).comp T).comp (toeplitzUnitary n x).adjoint‖
      ≤ ‖(toeplitzUnitary n x).comp T‖ * ‖(toeplitzUnitary n x).adjoint‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖toeplitzUnitary n x‖ * ‖T‖) * ‖(toeplitzUnitary n x).adjoint‖ := by
        gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 * ‖T‖) * 1 := by gcongr
    _ = ‖T‖ := by ring

/-- The normalized vector `|ψ⟩ = n^{-1/2} ∑_{k=1}^n e_k ∈ ToeplitzH n`. -/
def toeplitzPsi (n : ℕ) : ToeplitzH n :=
  WithLp.toLp 2 fun _ : Fin n ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)

@[simp] theorem toeplitzPsi_apply_ofLp (n : ℕ) (k : Fin n) :
    (toeplitzPsi n).ofLp k = (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) := by rfl

theorem norm_toeplitzPsi {n : ℕ} (hn : 0 < n) : ‖toeplitzPsi n‖ = 1 := by
  have hsq : ‖toeplitzPsi n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (k : Fin n) : ‖(toeplitzPsi n).ofLp k‖ ^ 2 = ((n : ℝ))⁻¹ := by
      rw [toeplitzPsi_apply_ofLp, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  nlinarith [norm_nonneg (toeplitzPsi n)]

theorem norm_toeplitzPsi_le_one (n : ℕ) : ‖toeplitzPsi n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : toeplitzPsi 0 = 0 := by ext k; exact Fin.elim0 k
    simp [hz]
  · rw [norm_toeplitzPsi hn]

theorem inner_toeplitzPsi_apply (n : ℕ) (A : ToeplitzH n →L[ℂ] ToeplitzH n) :
    ⟪toeplitzPsi n, A (toeplitzPsi n)⟫_ℂ =
      ((n : ℂ)⁻¹) * ∑ j : Fin n, ∑ k : Fin n, toeplitzEntry A j k := by
  have hpsi : toeplitzPsi n =
      ∑ k : Fin n, (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) • EuclideanSpace.single k (1 : ℂ) := by
    simpa [toeplitzPsi_apply_ofLp] using toeplitzH_eq_sum_single (toeplitzPsi n)
  have hcoeff : (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) =
      ((n : ℂ)⁻¹) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    simp
  conv_lhs => rw [hpsi, map_sum, inner_sum]
  simp only [map_smul, inner_smul_right, sum_inner, inner_smul_left, Complex.conj_ofReal]
  simp_rw [Finset.mul_sum, ← mul_assoc, hcoeff]
  rw [Finset.sum_comm]
  rfl

/-- The rank-one orthogonal projection `|ψ⟩⟨ψ|` on `ToeplitzH n`. -/
def toeplitzPsiProj (n : ℕ) : ToeplitzH n →L[ℂ] ToeplitzH n :=
  (innerSL ℂ (toeplitzPsi n)).smulRight (toeplitzPsi n)

theorem trace_toeplitzPsiProj_comp (n : ℕ) (A : ToeplitzH n →L[ℂ] ToeplitzH n) :
    LinearMap.trace ℂ (ToeplitzH n) ((toeplitzPsiProj n).comp A).toLinearMap =
      ⟪toeplitzPsi n, A (toeplitzPsi n)⟫_ℂ := by
  rw [trace_eq_sum_toeplitzEntry]
  have hterm (k : Fin n) : toeplitzEntry ((toeplitzPsiProj n).comp A) k k =
      ⟪toeplitzPsi n, A (EuclideanSpace.single k (1 : ℂ))⟫_ℂ * (toeplitzPsi n).ofLp k := by
    simp [toeplitzEntry_eq_ofLp, toeplitzPsiProj, mul_comm]
  simp_rw [hterm]
  nth_rw 4 [toeplitzH_eq_sum_single (toeplitzPsi n)]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, inner_smul_right, mul_comm]

/-- The continuous symbol function `S_n(T)(x) = ⟨ψ, α_x(T) ψ⟩ = tr(|ψ⟩⟨ψ| α_x(T))`. -/
def toeplitzSymbolFun (n : ℕ) (T : ToeplitzH n →L[ℂ] ToeplitzH n) : C(CircleSpace, ℂ) where
  toFun x := ⟪toeplitzPsi n, toeplitzCircleAction n x T (toeplitzPsi n)⟫_ℂ
  continuous_toFun := by
    have heq : (fun x : CircleSpace ↦
          ⟪toeplitzPsi n, toeplitzCircleAction n x T (toeplitzPsi n)⟫_ℂ) =
        fun x ↦ ((n : ℂ)⁻¹) * ∑ j : Fin n, ∑ k : Fin n,
          toeplitzEntry T j k * fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) x := by
      ext x
      rw [inner_toeplitzPsi_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      exact toeplitzEntry_circleAction n x T j k
    rw [heq]
    fun_prop

theorem toeplitzSymbolFun_apply (n : ℕ) (T : ToeplitzH n →L[ℂ] ToeplitzH n) (x : CircleSpace) :
    toeplitzSymbolFun n T x = ⟪toeplitzPsi n, toeplitzCircleAction n x T (toeplitzPsi n)⟫_ℂ := by
  rfl

theorem toeplitzSymbolFun_eq_trace (n : ℕ) (T : ToeplitzH n →L[ℂ] ToeplitzH n)
    (x : CircleSpace) :
    toeplitzSymbolFun n T x =
      LinearMap.trace ℂ (ToeplitzH n)
        ((toeplitzPsiProj n).comp (toeplitzCircleAction n x T)).toLinearMap :=
  (trace_toeplitzPsiProj_comp n (toeplitzCircleAction n x T)).symm

theorem toeplitzSymbolFun_eq_double_sum (n : ℕ) (T : ToeplitzH n →L[ℂ] ToeplitzH n)
    (x : CircleSpace) :
    toeplitzSymbolFun n T x =
      ((n : ℂ)⁻¹) * ∑ j : Fin n, ∑ k : Fin n,
        toeplitzEntry T j k * fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) x := by
  rw [toeplitzSymbolFun_apply, inner_toeplitzPsi_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    toeplitzEntry_circleAction n x T j k

/-- The Berezin–Fejér symbol map `S_n : Toep_n → C(S¹)`. -/
def toeplitzSymbol (n : ℕ) : toeplitzOpSys n →ₗ[ℂ] circleOpSys where
  toFun T := circleOpOfContinuous (toeplitzSymbolFun n (T : ToeplitzH n →L[ℂ] ToeplitzH n))
  map_add' A B := by
    rw [← map_add circleOpOfContinuous]
    congr 1
    ext x
    simp [toeplitzSymbolFun_apply, map_add]
  map_smul' c A := by
    rw [RingHom.id_apply, ← LinearMap.map_smul circleOpOfContinuous]
    congr 1
    ext x
    simp [toeplitzSymbolFun_apply, map_smul]

theorem toeplitzSymbol_apply (n : ℕ) (T : toeplitzOpSys n) :
    toeplitzSymbol n T =
      circleOpOfContinuous (toeplitzSymbolFun n (T : ToeplitzH n →L[ℂ] ToeplitzH n)) := by rfl

@[simp] theorem continuousOfCircleOp_toeplitzSymbol (n : ℕ) (T : toeplitzOpSys n) :
    continuousOfCircleOp (toeplitzSymbol n T) =
      toeplitzSymbolFun n (T : ToeplitzH n →L[ℂ] ToeplitzH n) :=
  continuousOfCircleOp_circleOpOfContinuous _

theorem isPositive_toeplitzSymbol (n : ℕ) : OperatorSubsystem.IsPositive (toeplitzSymbol n) := by
  rw [OperatorSubsystem.isPositive_iff]
  intro T hT
  rw [← OperatorSubsystem.nonneg_iff_coe_nonneg, nonneg_iff_continuousOfCircleOp_nonneg]
  intro x
  rw [continuousOfCircleOp_toeplitzSymbol, toeplitzSymbolFun_apply]
  have heq : ⟪toeplitzPsi n, toeplitzCircleAction n x (T : ToeplitzH n →L[ℂ] ToeplitzH n)
        (toeplitzPsi n)⟫_ℂ =
      ⟪(toeplitzUnitary n x).adjoint (toeplitzPsi n),
        (T : ToeplitzH n →L[ℂ] ToeplitzH n) ((toeplitzUnitary n x).adjoint (toeplitzPsi n))⟫_ℂ := by
    rw [toeplitzCircleAction_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
  rw [heq]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).inner_nonneg_right _

theorem isUnital_toeplitzSymbol {n : ℕ} (hn : 0 < n) :
    OperatorSubsystem.IsUnital (toeplitzSymbol n) := by
  rw [OperatorSubsystem.isUnital_iff]
  apply continuousOfCircleOp_injective
  rw [continuousOfCircleOp_toeplitzSymbol, continuousOfCircleOp_one]
  ext x
  rw [toeplitzSymbolFun_apply, ContinuousMap.one_apply]
  have h1 : toeplitzCircleAction n x ((1 : toeplitzOpSys n) : ToeplitzH n →L[ℂ] ToeplitzH n) =
      1 := by
    rw [OperatorSubsystem.coe_one, toeplitzCircleAction_apply]
    ext v k
    have h := congrArg (fun f : ToeplitzH n →L[ℂ] ToeplitzH n ↦ (f v).ofLp k)
      (toeplitzUnitary_comp_adjoint n x)
    simpa [ContinuousLinearMap.comp_apply] using h
  rw [h1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, norm_toeplitzPsi hn]
  simp

private lemma sum_fin_sub_eq_sum_Icc (n : ℕ) (g : ℤ → ℂ) :
    ∑ j : Fin n, ∑ k : Fin n, g ((j : ℤ) - (k : ℤ)) =
      ∑ m ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1), ((n - m.natAbs : ℕ) : ℂ) * g m := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let S := Finset.Icc (-(n : ℤ) + 1) (n - 1)
  have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
      ((p.1 : ℤ) - (p.2 : ℤ)) ∈ S := fun p _ ↦ by
    rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to
    (f := fun p : Fin n × Fin n ↦ g ((p.1 : ℤ) - (p.2 : ℤ))) hmaps]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hconst : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) = m),
        g ((p.1 : ℤ) - (p.2 : ℤ)) =
      ((Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) = m)).card : ℂ) *
        g m := by
    rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
      nsmul_eq_mul]
  rw [hconst]
  congr 1
  apply congrArg (Nat.cast : ℕ → ℂ)
  rw [Finset.mem_Icc] at hm
  by_cases hm0 : 0 ≤ m
  · let d : ℕ := m.natAbs
    have hd : (d : ℤ) = m := Int.natAbs_of_nonneg hm0
    have hcard : (Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) = m)).card =
        (Finset.range (n - d)).card := by
      refine Finset.card_bij (fun p _ ↦ p.2.1) ?_ ?_ ?_
      · intro p hp
        have hpeq := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_range]; omega
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        ext <;> omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨(⟨k + d, by omega⟩, ⟨k, by omega⟩), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by push_cast; omega⟩
    rw [hcard, Finset.card_range]
  · let d : ℕ := m.natAbs
    have hd : (d : ℤ) = -m := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm0)
    have hcard : (Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - (p.2 : ℤ) = m)).card =
        (Finset.range (n - d)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1.1) ?_ ?_ ?_
      · intro p hp
        have hpeq := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_range]; omega
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        ext <;> omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨(⟨j, by omega⟩, ⟨j + d, by omega⟩), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by push_cast; omega⟩
    rw [hcard, Finset.card_range]

theorem toeplitzSymbolFun_eq_fejer_sum {n : ℕ} (hn : 0 < n) {T : ToeplitzH n →L[ℂ] ToeplitzH n}
    {a : ℤ → ℂ} (ha : ∀ j k : Fin n, toeplitzEntry T j k = a ((j : ℤ) - (k : ℤ)))
    (x : CircleSpace) :
    toeplitzSymbolFun n T x =
      ∑ m ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
        ((1 - (m.natAbs : ℝ) / n : ℝ) : ℂ) * a m * fourier (T := 2 * Real.pi) m x := by
  rw [toeplitzSymbolFun_eq_double_sum]
  have hsum : ∑ j : Fin n, ∑ k : Fin n,
        toeplitzEntry T j k * fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) x =
      ∑ m ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
        ((n - m.natAbs : ℕ) : ℂ) * (a m * fourier (T := 2 * Real.pi) m x) := by
    have hcongr : ∑ j : Fin n, ∑ k : Fin n,
          toeplitzEntry T j k * fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) x =
        ∑ j : Fin n, ∑ k : Fin n,
          a ((j : ℤ) - (k : ℤ)) * fourier (T := 2 * Real.pi) ((j : ℤ) - (k : ℤ)) x :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [ha j k]
    rw [hcongr]
    exact sum_fin_sub_eq_sum_Icc n (fun m ↦ a m * fourier (T := 2 * Real.pi) m x)
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  have hle : m.natAbs ≤ n := by zify; cases abs_cases m <;> omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Nat.cast_sub hle]
  push_cast
  field_simp [hnc]

/-- **Proposition 8 (2)**: `S_n(R_n(f)) = F_n * f` equals Fejér
convolution with the explicit Fourier expansion `∑_{k=-n+1}^{n-1} (1 - |k|/n) a_k e^{ikx}`. -/
theorem toeplitzSymbol_compress_eq_fejer {n : ℕ} (hn : 0 < n) (f : C(CircleSpace, ℂ)) :
    continuousOfCircleOp (toeplitzSymbol n (toeplitzCompress n (circleOpOfContinuous f))) =
      circleFejerConv n f := by
  ext x
  rw [continuousOfCircleOp_toeplitzSymbol,
    toeplitzSymbolFun_eq_fejer_sum hn (toeplitzEntry_compress_circleOpOfContinuous n f) x,
    circleFejerConv_eq_sum_fourierCoeff hn f x]

private lemma toLp_fourier_eq_fourierBasis (m : ℤ) :
    ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) circleHaar ℂ (fourier (T := 2 * Real.pi) m) =
      fourierBasis (T := 2 * Real.pi) m := by
  refine Lp.ext ?_
  have h2 : fourierBasis (T := 2 * Real.pi) m =ᵐ[circleHaar]
      fun x : CircleSpace ↦ fourier (T := 2 * Real.pi) m x := by
    rw [coe_fourierBasis]
    exact coeFn_fourierLp (T := 2 * Real.pi) 2 m
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) circleHaar
      (fourier (T := 2 * Real.pi) m), h2] with x hx1 hx2
  exact hx1.trans hx2.symm

private lemma inner_toLp_fourierBasis (f : C(CircleSpace, ℂ)) (m : ℤ) :
    ⟪ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) circleHaar ℂ f,
        fourierBasis (T := 2 * Real.pi) m⟫_ℂ =
      conj (fourierCoeff f m) := by
  rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, fourierBasis_repr]
  congr 1
  change ∫ x, fourier (T := 2 * Real.pi) (-m) x •
      (ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) circleHaar ℂ f) x ∂circleHaar =
    ∫ x, fourier (T := 2 * Real.pi) (-m) x • f x ∂circleHaar
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ) circleHaar f] with x hx
  rw [hx]

/-- **Proposition 8 (1)**: `S_n : Toep_n → C(S¹)` is the formal
Hilbert–Schmidt adjoint of `R_n : C(S¹) → Toep_n`,
`⟨f, S_n(T)⟩_{L²(S¹)} = (1 / n) tr((R_n(f))^* T)`. -/
theorem toeplitz_adjoint_HS {n : ℕ} (hn : 0 < n) (f : C(CircleSpace, ℂ)) (T : toeplitzOpSys n) :
    ⟪ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ f,
        ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ
          (continuousOfCircleOp (toeplitzSymbol n T))⟫_ℂ =
      ((n : ℂ)⁻¹) *
        LinearMap.trace ℂ (ToeplitzH n)
          (((toeplitzCompress n (circleOpOfContinuous f) :
              ToeplitzH n →L[ℂ] ToeplitzH n).adjoint.comp
            (T : ToeplitzH n →L[ℂ] ToeplitzH n)).toLinearMap) := by
  obtain ⟨a, ha⟩ := (mem_toeplitzOpSys_iff n (T : ToeplitzH n →L[ℂ] ToeplitzH n)).mp T.2
  have hsym : continuousOfCircleOp (toeplitzSymbol n T) =
      ∑ m ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
        (((1 - (m.natAbs : ℝ) / n : ℝ) : ℂ) * a m) • fourier (T := 2 * Real.pi) m := by
    ext x
    rw [continuousOfCircleOp_toeplitzSymbol, toeplitzSymbolFun_eq_fejer_sum hn ha x]
    simp [smul_eq_mul, mul_assoc]
  have hlhs :
      ⟪ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) circleHaar ℂ f,
          ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) circleHaar ℂ
            (continuousOfCircleOp (toeplitzSymbol n T))⟫_ℂ =
        ∑ m ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
          ((1 - (m.natAbs : ℝ) / n : ℝ) : ℂ) * conj (fourierCoeff f m) * a m := by
    rw [hsym, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, inner_smul_right, toLp_fourier_eq_fourierBasis, inner_toLp_fourierBasis]
    ring
  have hrhs :
      ((n : ℂ)⁻¹) *
          LinearMap.trace ℂ (ToeplitzH n)
            (((toeplitzCompress n (circleOpOfContinuous f) :
                ToeplitzH n →L[ℂ] ToeplitzH n).adjoint.comp
              (T : ToeplitzH n →L[ℂ] ToeplitzH n)).toLinearMap) =
        ∑ m ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
          ((1 - (m.natAbs : ℝ) / n : ℝ) : ℂ) * conj (fourierCoeff f m) * a m := by
    rw [trace_eq_sum_toeplitzEntry]
    have htr :
        ∑ k : Fin n,
            toeplitzEntry
              ((toeplitzCompress n (circleOpOfContinuous f) :
                  ToeplitzH n →L[ℂ] ToeplitzH n).adjoint.comp
                (T : ToeplitzH n →L[ℂ] ToeplitzH n)) k k =
          ∑ j : Fin n, ∑ k : Fin n,
            conj (fourierCoeff f ((j : ℤ) - (k : ℤ))) * a ((j : ℤ) - (k : ℤ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [toeplitzEntry_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [toeplitzEntry_adjoint, toeplitzEntry_compress_circleOpOfContinuous, ha j k]
    rw [htr, sum_fin_sub_eq_sum_Icc n (fun m ↦ conj (fourierCoeff f m) * a m), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hle : m.natAbs ≤ n := by zify; cases abs_cases m <;> omega
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [Nat.cast_sub hle]
    push_cast
    field_simp [hnc]
  exact hlhs.trans hrhs.symm

end CompressionAndSymbol

end

end Papers.arxiv_2005_08544
