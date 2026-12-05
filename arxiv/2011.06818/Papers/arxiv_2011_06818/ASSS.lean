module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A new iterative
   method for solving a class of two-by-two block complex linear systems", arXiv:2011.06818v2,
   https://arxiv.org/abs/2011.06818. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2011_06818.BlockSplitting

import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Convergence and Optimal Parameter Analysis of the ASSS Method

Formalization of the spectral radius convergence theorem, optimal parameter `α*`, and
positive-semidefinite stiffness extension for the ASSS iterative method from Section 2 of Davod
Khojasteh Salkuyeh, *"A new iterative method for solving a class of two-by-two block complex
linear systems"* (`arXiv:2011.06818v2`, Calcolo 2021), proved under standard Lean axioms (and
re-exporting the block splitting and iteration definitions from `BlockSplitting.lean`):

1. **Similarity factorization and `ℓ²` operator norms**: defines the factors `asssR`, `asssS`,
   the scalar spectral contraction factor `asssSpecFactor`, the spectral supremum `asssZeta`, and
   the product bound `asssGamma`, establishing `(α • 1 + matK) * T_α * (α • 1 + matK)⁻¹ =
   asssR * asssS` (`asssIterMatrix_conj`) and the exact `ℓ²` operator norms
   `‖asssR M ν ω α‖ = asssZeta M α` and `‖asssS K ν ω α‖ = asssZeta (etaParam ν ω • K) α`.
2. **Unconditional spectral convergence**: proves `ρ(T_α) ≤ asssGamma M K ν ω α < 1` and global
   convergence of `asssStep` iterates to `ℬ⁻¹ b` for symmetric positive definite `M, K`
   (`tendsto_asssStep_iterate`), as well as the `ζ(M, α)` upper bound and convergence when `M` is
   symmetric positive definite and `K` is symmetric positive semidefinite
   (`spectralRadius_asssIterMatrix_le_zeta_of_posSemidef`,
   `tendsto_asssStep_iterate_of_posSemidef`).
3. **Optimal parameter `α*`**: defines `asssOptAlpha = √(μ_min · μ_max)` and proves strict
   positivity, the endpoint reduction `asssZeta_eq_max_minEigenvalue_maxEigenvalue`, the exact
   closed form `asssZeta_optAlpha_eq` (`√(μ_min + μ_max) / (√μ_min + √μ_max)`), and global
   optimality `asssZeta_optAlpha_le` over all `α > 0`.

## Main declarations

- `Papers.arxiv_2011_06818.asssR`, `asssS`, `asssSpecFactor`, `asssZeta`, `asssGamma`,
  `asssIterMatrix_conj`, `l2_opNorm_asssR_eq`, `l2_opNorm_asssS_eq`.
- `spectralRadius_asssIterMatrix_le_gamma`, `asssGamma_lt_one`, `tendsto_asssStep_iterate`,
  `spectralRadius_asssIterMatrix_le_zeta`, `asssZeta_smul_posSemidef_le_one`,
  `spectralRadius_asssIterMatrix_le_zeta_of_posSemidef`,
  `tendsto_asssStep_iterate_of_posSemidef`.
- `asssOptAlpha`, `asssOptAlpha_pos`, `asssZeta_eq_max_minEigenvalue_maxEigenvalue`,
  `asssZeta_optAlpha_eq`, `asssZeta_optAlpha_le`.

## Source correspondence

- `ASSS-Rev.tex` (`arXiv:2011.06818v2`), Section 2:
  - Theorem 1, Eqs. (16)–(17): `asssR`, `asssS`, `asssSpecFactor`, `asssZeta`,
    `asssGamma`, `asssIterMatrix_conj`, `l2_opNorm_asssR_eq`, `l2_opNorm_asssS_eq`,
    `spectralRadius_asssIterMatrix_le_gamma`, `asssGamma_lt_one`, `tendsto_asssStep_iterate`.
  - Remark 1 (`ASSS-Rev.tex:486-502`), Eqs. (18)–(19):
    `spectralRadius_asssIterMatrix_le_zeta`, `asssOptAlpha`, `asssOptAlpha_pos`,
    `asssZeta_eq_max_minEigenvalue_maxEigenvalue`, `asssZeta_optAlpha_eq`,
    `asssZeta_optAlpha_le`.
  - Remark 2 (`ASSS-Rev.tex:504-511`): `asssZeta_smul_posSemidef_le_one`,
    `spectralRadius_asssIterMatrix_le_zeta_of_posSemidef`,
    `tendsto_asssStep_iterate_of_posSemidef`.

## Formalization notes

- `ASSS-Rev.tex:472` (intermediate display in the proof of Theorem 1): prints a trailing
  factor `(α I + ℳ)⁻¹` in `(α I + ℳ)⁻² (α² I + ℳ²) (α I + ℳ)⁻¹`; `l2_opNorm_asssR_eq` and
  `l2_opNorm_asssR_sq_eq_spectralRadius_repair` (`Papers/arxiv_2011_06818/Counterexamples.lean`)
  prove the exact identity `‖ℛ_α‖₂² = ρ((α I + ℳ)⁻² (α² I + ℳ²))`, establishing Eq. (16) and
  Theorem 1 as stated (see `README.md`, `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2011_06818

noncomputable section ASSS

open Filter Matrix Topology
open scoped Kronecker Matrix Matrix.Norms.L2Operator ENNReal NNReal

/-! ### Auxiliary Kronecker, unitary, complexification, and `ℓ²` operator-norm lemmas -/

section Helpers

private lemma one_kronecker_inv {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) :
    ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ A)⁻¹ = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← mul_kronecker_mul, Matrix.one_mul, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
    one_kronecker_one]

private lemma one_kronecker_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℝ} (hU : U ∈ unitaryGroup I ℝ) :
    (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ U ∈ unitaryGroup (Fin 4 × I) ℝ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hU
  rw [hU, one_kronecker_one]

private lemma map_ofReal_mem_unitaryGroup {J : Type*} [Fintype J] [DecidableEq J]
    {U : Matrix J J ℝ} (hU : U ∈ unitaryGroup J ℝ) :
    U.map Complex.ofReal ∈ unitaryGroup J ℂ := by
  rw [mem_unitaryGroup_iff] at hU ⊢
  have hstar : star (U.map Complex.ofReal) = (star U).map Complex.ofReal := by
    ext i j; simp [star_apply]
  rw [hstar]
  change RingHom.mapMatrix Complex.ofRealHom U * RingHom.mapMatrix Complex.ofRealHom (star U) = 1
  rw [← map_mul, hU, map_one]

private lemma isUnit_map_ofReal {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℝ} (hA : IsUnit A) : IsUnit (A.map Complex.ofReal) :=
  hA.map (RingHom.mapMatrix Complex.ofRealHom).toMonoidHom

private lemma inv_map_ofReal {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℝ} (hA : IsUnit A) : (A.map Complex.ofReal)⁻¹ = A⁻¹.map Complex.ofReal := by
  refine Matrix.inv_eq_right_inv ?_
  change RingHom.mapMatrix Complex.ofRealHom A * RingHom.mapMatrix Complex.ofRealHom A⁻¹ = 1
  rw [← map_mul, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), map_one]

private lemma l2_opNorm_map_ofReal {J : Type*} [Fintype J] [DecidableEq J] (A : Matrix J J ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  have hmul_map :
      (A.map Complex.ofReal)ᴴ * A.map Complex.ofReal = (Aᴴ * A).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply, conjTranspose_apply]
  let hH := isHermitian_conjTranspose_mul_self A
  let U : unitaryGroup J ℝ := hH.eigenvectorUnitary
  let Uc : unitaryGroup J ℂ :=
    ⟨(U : Matrix J J ℝ).map Complex.ofReal, map_ofReal_mem_unitaryGroup U.2⟩
  have hspecC : (Aᴴ * A).map Complex.ofReal =
      (Uc : Matrix J J ℂ) * diagonal (fun j : J ↦ (hH.eigenvalues j : ℂ)) *
        star (Uc : Matrix J J ℂ) := by
    have hmap := congrArg (RingHom.mapMatrix Complex.ofRealHom) hH.spectral_theorem
    change (Aᴴ * A).map Complex.ofReal =
        RingHom.mapMatrix Complex.ofRealHom
          (Unitary.conjStarAlgAut ℝ (Matrix J J ℝ) hH.eigenvectorUnitary
            (diagonal (RCLike.ofReal ∘ hH.eigenvalues))) at hmap
    rw [hmap, Unitary.conjStarAlgAut_apply]
    simp only [map_mul, RingHom.mapMatrix_apply]
    have hstar :
        ((star (U : Matrix J J ℝ)).map ⇑Complex.ofRealHom) = star (Uc : Matrix J J ℂ) := by
      ext i j; simp [Uc, star_apply]
    have hdiag : (diagonal (RCLike.ofReal ∘ hH.eigenvalues)).map ⇑Complex.ofRealHom =
        diagonal (fun j : J ↦ (hH.eigenvalues j : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hstar, hdiag]; rfl
  have hnormC : ‖(Aᴴ * A).map Complex.ofReal‖ = ‖hH.eigenvalues‖ := by
    rw [hspecC, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    simp [Pi.norm_def]
  have hnormR : ‖Aᴴ * A‖ = ‖hH.eigenvalues‖ := by
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    simp [Pi.norm_def]
  have hsq : ‖A.map Complex.ofReal‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self (A.map Complex.ofReal), hmul_map, hnormC, ← hnormR,
      l2_opNorm_conjTranspose_mul_self, ← sq]
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le)
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.ge)

private lemma spectralRadius_conj_mul_le {J : Type*} [Fintype J] [DecidableEq J]
    {K T R S : Matrix J J ℝ} (hK : IsUnit K) (hconj : K * T * K⁻¹ = R * S) :
    spectralRadius ℂ (T.map Complex.ofReal) ≤ ENNReal.ofReal (‖R‖ * ‖S‖) := by
  let Kc := K.map Complex.ofReal
  let Tc := T.map Complex.ofReal
  let Rc := R.map Complex.ofReal
  let Sc := S.map Complex.ofReal
  have hKc : IsUnit Kc := isUnit_map_ofReal hK
  have hKdet : IsUnit Kc.det := Kc.isUnit_iff_isUnit_det.mp hKc
  have hconjC : Kc * Tc * Kc⁻¹ = Rc * Sc := by
    have hmap := congrArg (RingHom.mapMatrix Complex.ofRealHom) hconj
    simp only [map_mul, RingHom.mapMatrix_apply] at hmap
    change Kc * Tc * K⁻¹.map Complex.ofReal = Rc * Sc at hmap
    rwa [← inv_map_ofReal hK] at hmap
  let e : Matrix J J ℂ ≃ₐ[ℂ] Matrix J J ℂ :=
    { toFun := fun X ↦ Kc * X * Kc⁻¹
      invFun := fun X ↦ Kc⁻¹ * X * Kc
      left_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]
        rw [nonsing_inv_mul Kc hKdet, Matrix.mul_one, ← Matrix.mul_assoc,
          nonsing_inv_mul Kc hKdet, Matrix.one_mul]
      right_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]
        rw [mul_nonsing_inv Kc hKdet, Matrix.mul_one, ← Matrix.mul_assoc,
          mul_nonsing_inv Kc hKdet, Matrix.one_mul]
      map_mul' := fun X Y ↦ by
        rw [show Kc * (X * Y) * Kc⁻¹ = Kc * X * (Kc⁻¹ * Kc) * Y * Kc⁻¹ by
          rw [nonsing_inv_mul Kc hKdet, Matrix.mul_one, Matrix.mul_assoc Kc X Y]]
        simp only [Matrix.mul_assoc]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, mul_nonsing_inv Kc hKdet] }
  have hspec : spectrum ℂ Tc = spectrum ℂ (Rc * Sc) := by
    have hs := AlgEquiv.spectrum_eq e Tc
    rw [show e Tc = Rc * Sc from hconjC] at hs
    exact hs.symm
  have hrho : spectralRadius ℂ Tc = spectralRadius ℂ (Rc * Sc) := by
    simp [spectralRadius_eq_of_unital, hspec]
  rw [hrho]
  refine (spectralRadius_le_nnNorm (Rc * Sc)).trans ?_
  have hnn : ‖Rc * Sc‖₊ ≤ ‖R‖₊ * ‖S‖₊ := by
    refine (nnNorm_mul_le Rc Sc).trans_eq ?_
    ext; simp [Rc, Sc, l2_opNorm_map_ofReal]
  refine (ENNReal.coe_le_coe.mpr hnn).trans_eq ?_
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]

end Helpers

/-! ### Spectral convergence theorem, optimal parameter `α*`, and semidefinite extensions -/

section Convergence

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The matrix factor `ℛ_α = (α I + 𝒢 ℳ)(α I + ℳ)⁻¹`. -/
def asssR (M : Matrix I I ℝ) (ν ω α : ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  (α • 1 + matG ν ω * matM M) * (α • 1 + matM M)⁻¹

/-- Definitional expansion of `asssR`. -/
theorem asssR_def (M : Matrix I I ℝ) (ν ω α : ℝ) :
    asssR M ν ω α = (α • 1 + matG ν ω * matM M) * (α • 1 + matM M)⁻¹ := rfl

/-- The matrix factor `𝒮_α = (α I - 𝒢 𝒦)(α I + 𝒦)⁻¹`. -/
def asssS (K : Matrix I I ℝ) (ν ω α : ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  (α • 1 - matG ν ω * matK K ν ω) * (α • 1 + matK K ν ω)⁻¹

/-- Definitional expansion of `asssS`. -/
theorem asssS_def (K : Matrix I I ℝ) (ν ω α : ℝ) :
    asssS K ν ω α = (α • 1 - matG ν ω * matK K ν ω) * (α • 1 + matK K ν ω)⁻¹ := rfl

/-- Spectral contraction factor `√(α² + μ²) / (α + μ)`. -/
def asssSpecFactor (α μ : ℝ) : ℝ :=
  Real.sqrt (α ^ 2 + μ ^ 2) / (α + μ)

/-- Definitional expansion of `asssSpecFactor`. -/
theorem asssSpecFactor_def (α μ : ℝ) :
    asssSpecFactor α μ = Real.sqrt (α ^ 2 + μ ^ 2) / (α + μ) := rfl

/-- Spectral bound `ζ(M, α) = sup_{μ ∈ σ(M)} √(α² + μ²) / (α + μ)`. -/
def asssZeta (M : Matrix I I ℝ) (α : ℝ) : ℝ :=
  sSup ((asssSpecFactor α) '' spectrum ℝ M)

/-- Definitional expansion of `asssZeta`. -/
theorem asssZeta_def (M : Matrix I I ℝ) (α : ℝ) :
    asssZeta M α = sSup ((asssSpecFactor α) '' spectrum ℝ M) := rfl

/-- Product spectral bound `γ(α) = ζ(M, α) · ζ(η K, α)`. -/
def asssGamma (M K : Matrix I I ℝ) (ν ω α : ℝ) : ℝ :=
  asssZeta M α * asssZeta (etaParam ν ω • K) α

/-- Definitional expansion of `asssGamma`. -/
theorem asssGamma_def (M K : Matrix I I ℝ) (ν ω α : ℝ) :
    asssGamma M K ν ω α = asssZeta M α * asssZeta (etaParam ν ω • K) α := rfl

/-- Similarity factorization `(α I + 𝒦) 𝒯_α (α I + 𝒦)⁻¹ = ℛ_α 𝒮_α`. -/
theorem asssIterMatrix_conj_of_isUnit (M K : Matrix I I ℝ) (ν ω α : ℝ)
    (hK : IsUnit (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matK K ν ω)) :
    (α • 1 + matK K ν ω) * asssIterMatrix M K ν ω α * (α • 1 + matK K ν ω)⁻¹ =
      asssR M ν ω α * asssS K ν ω α := by
  have hdet :=
    (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matK K ν ω).isUnit_iff_isUnit_det.mp hK
  rw [asssIterMatrix_def, asssR_def, asssS_def]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (α • 1 + matK K ν ω) (α • 1 + matK K ν ω)⁻¹,
    mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Similarity factorization `(α I + 𝒦) 𝒯_α (α I + 𝒦)⁻¹ = ℛ_α 𝒮_α` for `0 < α` and SPSD `K`. -/
theorem asssIterMatrix_conj (M : Matrix I I ℝ) {K : Matrix I I ℝ} (hK : K.PosSemidef)
    (ν ω : ℝ) {α : ℝ} (hα : 0 < α) :
    (α • 1 + matK K ν ω) * asssIterMatrix M K ν ω α * (α • 1 + matK K ν ω)⁻¹ =
      asssR M ν ω α * asssS K ν ω α :=
  asssIterMatrix_conj_of_isUnit M K ν ω α (isUnit_alpha_add_matK hK hα ν ω)

theorem asssSpecFactor_nonneg (α μ : ℝ) (hsum : 0 ≤ α + μ) : 0 ≤ asssSpecFactor α μ := by
  rw [asssSpecFactor_def]; exact div_nonneg (Real.sqrt_nonneg _) hsum

theorem asssSpecFactor_pos {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) : 0 < asssSpecFactor α μ := by
  rw [asssSpecFactor_def]
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)

theorem asssSpecFactor_le_one {α μ : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ) :
    asssSpecFactor α μ ≤ 1 := by
  rw [asssSpecFactor_def, div_le_one (by linarith)]
  exact (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)

theorem asssSpecFactor_lt_one {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    asssSpecFactor α μ < 1 := by
  rw [asssSpecFactor_def, div_lt_one (by linarith)]
  exact (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)

theorem asssZeta_eq_sSup_range {M : Matrix I I ℝ} (hM : M.IsSymm) (α : ℝ) :
    asssZeta M α = sSup (Set.range fun i ↦
      asssSpecFactor α ((isHermitian_iff_isSymm.mpr hM).eigenvalues i)) := by
  rw [asssZeta_def, (isHermitian_iff_isSymm.mpr hM).spectrum_real_eq_range_eigenvalues,
    ← Set.range_comp]
  rfl

private lemma isUnit_smul_iff_of_ne_zero {c : ℝ} (hc : c ≠ 0) (X : Matrix I I ℝ) :
    IsUnit (c • X) ↔ IsUnit X := by
  constructor
  · rintro ⟨u, hu⟩
    refine isUnit_iff_exists_inv.mpr ⟨c • (u⁻¹ : (Matrix I I ℝ)ˣ), ?_⟩
    have hmul : (c • X) * (u⁻¹ : (Matrix I I ℝ)ˣ) = 1 := by rw [← hu]; simp
    calc X * (c • (u⁻¹ : (Matrix I I ℝ)ˣ)) = (c • X) * (u⁻¹ : (Matrix I I ℝ)ˣ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 := hmul
  · rintro ⟨u, hu⟩
    refine isUnit_iff_exists_inv.mpr ⟨c⁻¹ • (u⁻¹ : (Matrix I I ℝ)ˣ), ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, ← hu]
    simp

theorem asssZeta_smul (K : Matrix I I ℝ) {c : ℝ} (hc : 0 < c) (α : ℝ) :
    asssZeta (c • K) α = sSup ((fun lam ↦ asssSpecFactor α (c * lam)) '' spectrum ℝ K) := by
  have hspec : spectrum ℝ (c • K) = (fun lam ↦ c * lam) '' spectrum ℝ K := by
    ext x
    simp only [Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    constructor
    · intro hx
      refine ⟨c⁻¹ * x, ?_, by field_simp [hc.ne']⟩
      intro hu
      apply hx
      rw [show x • (1 : Matrix I I ℝ) - c • K = c • ((c⁻¹ * x) • 1 - K) by
        rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hc.ne']]
      exact (isUnit_smul_iff_of_ne_zero hc.ne' _).mpr hu
    · rintro ⟨lam, hlam, rfl⟩ hu
      apply hlam
      rw [show (c * lam) • (1 : Matrix I I ℝ) - c • K = c • (lam • 1 - K) by
        rw [smul_sub, smul_smul]] at hu
      exact (isUnit_smul_iff_of_ne_zero hc.ne' _).mp hu
  rw [asssZeta_def, hspec, Set.image_image]

theorem asssZeta_nonneg {M : Matrix I I ℝ} (hM : M.PosSemidef) {α : ℝ} (hα : 0 < α) :
    0 ≤ asssZeta M α := by
  rcases isEmpty_or_nonempty I with hEmpty | ⟨⟨i⟩⟩
  · rw [asssZeta_eq_sSup_range hM.isHermitian.isSymm]; simp [Set.range_eq_empty]
  · rw [asssZeta_eq_sSup_range hM.isHermitian.isSymm]
    exact (asssSpecFactor_pos hα (hM.eigenvalues_nonneg i)).le.trans
      (le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩)

theorem asssZeta_le_one_of_posSemidef {M : Matrix I I ℝ} (hM : M.PosSemidef) {α : ℝ}
    (hα : 0 < α) : asssZeta M α ≤ 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · rw [asssZeta_eq_sSup_range hM.isHermitian.isSymm]; simp [Set.range_eq_empty]
  · rw [asssZeta_eq_sSup_range hM.isHermitian.isSymm]
    exact csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨i, rfl⟩; exact asssSpecFactor_le_one hα (hM.eigenvalues_nonneg i))

theorem asssZeta_lt_one [Nonempty I] {M : Matrix I I ℝ} (hM : M.PosDef) {α : ℝ}
    (hα : 0 < α) : asssZeta M α < 1 := by
  rw [asssZeta_eq_sSup_range hM.isHermitian.isSymm]
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image
    (fun j ↦ asssSpecFactor α ((isHermitian_iff_isSymm.mpr hM.isHermitian.isSymm).eigenvalues j))
    Finset.univ_nonempty
  have hsup :
      sSup (Set.range fun j ↦
          asssSpecFactor α ((isHermitian_iff_isSymm.mpr hM.isHermitian.isSymm).eigenvalues j)) =
        asssSpecFactor α ((isHermitian_iff_isSymm.mpr hM.isHermitian.isSymm).eigenvalues i) :=
    le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hi j (Finset.mem_univ j)))
      (le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩)
  rw [hsup]
  exact asssSpecFactor_lt_one hα (hM.eigenvalues_pos i)

private lemma l2_opNorm_matBlockQuot {A : Matrix I I ℝ} (hA : A.PosSemidef) {ν α : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (ω s : ℝ) (hs : s = 1 ∨ s = -1) :
    let matA : Matrix (Fin 4 × I) (Fin 4 × I) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ A
    ‖(α • 1 + s • (matG ν ω * matA)) * (α • 1 + matA)⁻¹‖ = asssZeta A α := by
  intro matA
  let Q := (α • 1 + s • (matG ν ω * matA)) * (α • 1 + matA)⁻¹
  have hcomm : matA * matG ν ω = matG ν ω * matA := matM_mul_matG A ν ω
  have hmatA_symm : matAᵀ = matA :=
    transpose_matM A |>.trans (by rw [hA.isHermitian.isSymm.eq]; rfl)
  have halphaA_unit : IsUnit (α • (1 : Matrix I I ℝ) + A) :=
    ((PosDef.one.smul hα).add_posSemidef hA).isUnit
  have halpha_matA_inv :
      (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matA)⁻¹ =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (α • (1 : Matrix I I ℝ) + A)⁻¹ := by
    rw [show α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matA =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (α • (1 : Matrix I I ℝ) + A) by
        rw [kronecker_add, kronecker_smul, one_kronecker_one],
      one_kronecker_inv halphaA_unit]
  have halpha_matA_symm :
      (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matA)ᵀ = α • 1 + matA := by
    rw [transpose_add, transpose_smul, transpose_one, hmatA_symm]
  have hQT : Qᵀ = (α • 1 + matA)⁻¹ * (α • 1 - s • (matG ν ω * matA)) := by
    rw [show Q = (α • 1 + s • (matG ν ω * matA)) * (α • 1 + matA)⁻¹ from rfl,
      transpose_mul, transpose_nonsing_inv, halpha_matA_symm, transpose_add, transpose_smul,
      transpose_one, transpose_smul, transpose_mul, hmatA_symm, transpose_matG,
      Matrix.mul_neg, hcomm, smul_neg, ← sub_eq_add_neg]
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hmid :
      (α • 1 - s • (matG ν ω * matA)) * (α • 1 + s • (matG ν ω * matA)) =
        α ^ 2 • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matA ^ 2 := by
    have hsqGA : (matG ν ω * matA) * (matG ν ω * matA) = -(matA ^ 2) := by
      calc (matG ν ω * matA) * (matG ν ω * matA)
        _ = (matG ν ω * (matA * matG ν ω)) * matA := by simp only [Matrix.mul_assoc]
        _ = (matG ν ω * matG ν ω) * (matA * matA) := by rw [hcomm]; simp only [Matrix.mul_assoc]
        _ = -(matA ^ 2) := by rw [matG_mul_self hν, sq]; simp
    have h1 : (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ)) * (α • 1) = α ^ 2 • 1 := by
      rw [smul_mul_smul_comm, Matrix.mul_one, sq]
    have h2 : (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ)) * (s • (matG ν ω * matA)) =
        (α * s) • (matG ν ω * matA) := by rw [smul_mul_smul_comm, Matrix.one_mul]
    have h3 : (s • (matG ν ω * matA)) * (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ)) =
        (α * s) • (matG ν ω * matA) := by rw [smul_mul_smul_comm, Matrix.mul_one, mul_comm]
    have h4 : (s • (matG ν ω * matA)) * (s • (matG ν ω * matA)) =
        s ^ 2 • ((matG ν ω * matA) * (matG ν ω * matA)) := by rw [smul_mul_smul_comm, sq]
    have hexp :
        (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) - s • (matG ν ω * matA)) *
            (α • 1 + s • (matG ν ω * matA)) =
          α ^ 2 • 1 - s ^ 2 • ((matG ν ω * matA) * (matG ν ω * matA)) := by
      rw [sub_mul, mul_add, mul_add, h1, h2, h3, h4]; abel
    rw [hexp, hs_sq, one_smul, hsqGA, sub_neg_eq_add]
  let B_A : Matrix I I ℝ := (α • 1 + A)⁻¹ * (α ^ 2 • 1 + A ^ 2) * (α • 1 + A)⁻¹
  have hQ_sq : Qᴴ * Q = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ B_A := by
    rw [conjTranspose_eq_transpose_of_trivial, hQT]
    calc (α • 1 + matA)⁻¹ * (α • 1 - s • (matG ν ω * matA)) *
          ((α • 1 + s • (matG ν ω * matA)) * (α • 1 + matA)⁻¹)
      _ = (α • 1 + matA)⁻¹ *
            ((α • 1 - s • (matG ν ω * matA)) * (α • 1 + s • (matG ν ω * matA))) *
            (α • 1 + matA)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (α • 1 + matA)⁻¹ * (α ^ 2 • 1 + matA ^ 2) * (α • 1 + matA)⁻¹ := by rw [hmid]
      _ = ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (α • 1 + A)⁻¹) *
            ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (α ^ 2 • 1 + A ^ 2)) *
            ((1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (α • 1 + A)⁻¹) := by
          rw [halpha_matA_inv]
          congr 2
          rw [show matA ^ 2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (A ^ 2) by
            rw [sq, sq, ← mul_kronecker_mul, Matrix.one_mul],
            kronecker_add, kronecker_smul, one_kronecker_one]
      _ = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ B_A := by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  let hH := hA.isHermitian
  let U : unitaryGroup I ℝ := hH.eigenvectorUnitary
  let d : I → ℝ := hH.eigenvalues
  have hUU : (U : Matrix I I ℝ) * star (U : Matrix I I ℝ) = 1 := Unitary.mul_star_self_of_mem U.2
  have hUstarU : star (U : Matrix I I ℝ) * (U : Matrix I I ℝ) = 1 :=
    Unitary.star_mul_self_of_mem U.2
  have hspec : A = (U : Matrix I I ℝ) * diagonal d * star (U : Matrix I I ℝ) := by
    simpa [U, d, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hconj_diag : ∀ f g : I → ℝ,
      ((U : Matrix I I ℝ) * diagonal f * star (U : Matrix I I ℝ)) *
        ((U : Matrix I I ℝ) * diagonal g * star (U : Matrix I I ℝ)) =
      (U : Matrix I I ℝ) * diagonal (fun i ↦ f i * g i) * star (U : Matrix I I ℝ) := by
    intro f g
    calc ((U : Matrix I I ℝ) * diagonal f * star (U : Matrix I I ℝ)) *
          ((U : Matrix I I ℝ) * diagonal g * star (U : Matrix I I ℝ))
      _ = (U : Matrix I I ℝ) * diagonal f * (star (U : Matrix I I ℝ) * (U : Matrix I I ℝ)) *
            diagonal g * star (U : Matrix I I ℝ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix I I ℝ) * (diagonal f * diagonal g) * star (U : Matrix I I ℝ) := by
          rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U : Matrix I I ℝ) * diagonal (fun i ↦ f i * g i) * star (U : Matrix I I ℝ) := by
          rw [diagonal_mul_diagonal]
  have hsmul_diag : ∀ c : ℝ,
      c • (1 : Matrix I I ℝ) =
        (U : Matrix I I ℝ) * diagonal (fun _ ↦ c) * star (U : Matrix I I ℝ) := fun c ↦ by
    rw [← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  have halphaA_diag : α • (1 : Matrix I I ℝ) + A =
      (U : Matrix I I ℝ) * diagonal (fun i ↦ α + d i) * star (U : Matrix I I ℝ) := by
    rw [hsmul_diag α, hspec, ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_add]
  have halphaA_inv_diag : (α • (1 : Matrix I I ℝ) + A)⁻¹ =
      (U : Matrix I I ℝ) * diagonal (fun i ↦ (α + d i)⁻¹) * star (U : Matrix I I ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [halphaA_diag, hconj_diag]
    have hd1 : diagonal (fun i ↦ (α + d i) * (α + d i)⁻¹) = (1 : Matrix I I ℝ) := by
      rw [← diagonal_one]; congr 1; funext i
      exact mul_inv_cancel₀ (by linarith [hA.eigenvalues_nonneg i])
    rw [hd1, Matrix.mul_one, hUU]
  have hsq_diag : α ^ 2 • (1 : Matrix I I ℝ) + A ^ 2 =
      (U : Matrix I I ℝ) * diagonal (fun i ↦ α ^ 2 + d i ^ 2) * star (U : Matrix I I ℝ) := by
    have hA2 : A ^ 2 =
        (U : Matrix I I ℝ) * diagonal (fun i ↦ d i ^ 2) * star (U : Matrix I I ℝ) := by
      rw [sq, hspec, hconj_diag]; simp_rw [sq]
    rw [hsmul_diag (α ^ 2), hA2, ← Matrix.add_mul, ← Matrix.mul_add, ← diagonal_add]
  let g : I → ℝ := fun i ↦ (α ^ 2 + d i ^ 2) / (α + d i) ^ 2
  have hB_diag : B_A = (U : Matrix I I ℝ) * diagonal g * star (U : Matrix I I ℝ) := by
    rw [show B_A = (α • 1 + A)⁻¹ * (α ^ 2 • 1 + A ^ 2) * (α • 1 + A)⁻¹ from rfl,
      halphaA_inv_diag, hsq_diag, hconj_diag, hconj_diag]
    have hd_eq : (fun i ↦ (α + d i)⁻¹ * (α ^ 2 + d i ^ 2) * (α + d i)⁻¹) = g := by
      funext i; simp [g, div_eq_mul_inv, sq]; ring
    rw [hd_eq]
  let V : unitaryGroup (Fin 4 × I) ℝ :=
    ⟨(1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (U : Matrix I I ℝ), one_kronecker_mem_unitaryGroup U.2⟩
  have hQ_diag : Qᴴ * Q = (V : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) *
      diagonal (fun p : Fin 4 × I ↦ g p.2) * star (V : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) := by
    have hVstar : star (V : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) =
        (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ star (U : Matrix I I ℝ) := by
      rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
        star_eq_conjTranspose]
    have hdiagK : (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ diagonal g =
        diagonal (fun p : Fin 4 × I ↦ g p.2) := by
      rw [← diagonal_one, diagonal_kronecker_diagonal]; congr 1; ext p; simp
    rw [hQ_sq, hB_diag, hVstar, ← hdiagK, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul]
  have hQ_sq_norm : ‖Q‖ ^ 2 = ‖fun p : Fin 4 × I ↦ g p.2‖ := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self Q, hQ_diag, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  have hg_eq : ∀ i : I, g i = (asssSpecFactor α (d i)) ^ 2 := fun i ↦ by
    rw [asssSpecFactor_def, div_pow, Real.sq_sqrt (by positivity)]
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · have hz : asssZeta A α = 0 := by
      rw [asssZeta_eq_sSup_range hA.isHermitian.isSymm]; simp [Set.range_eq_empty]
    have hnorm0 : ‖Q‖ = 0 := by simp [Subsingleton.elim Q 0]
    rw [hnorm0, hz]
  · have hzf : asssZeta A α = sSup (Set.range fun i ↦ asssSpecFactor α (d i)) :=
      asssZeta_eq_sSup_range hA.isHermitian.isSymm α
    obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i ↦ asssSpecFactor α (d i))
      Finset.univ_nonempty
    have hz_eq : asssZeta A α = asssSpecFactor α (d i₀) := by
      rw [hzf]
      exact le_antisymm (csSup_le (Set.range_nonempty _) (by
          rintro _ ⟨j, rfl⟩; exact hi₀ j (Finset.mem_univ j)))
        (le_csSup (Set.finite_range _).bddAbove ⟨i₀, rfl⟩)
    have hz_nonneg : 0 ≤ asssZeta A α := by
      rw [hz_eq]; exact (asssSpecFactor_pos hα (hA.eigenvalues_nonneg i₀)).le
    have hnorm_g : ‖fun p : Fin 4 × I ↦ g p.2‖ = (asssZeta A α) ^ 2 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun p ↦ ?_) ?_
      · rw [hg_eq, Real.norm_of_nonneg (sq_nonneg _), hz_eq]
        exact (sq_le_sq₀ (asssSpecFactor_pos hα (hA.eigenvalues_nonneg p.2)).le
          (asssSpecFactor_pos hα (hA.eigenvalues_nonneg i₀)).le).mpr
          (hi₀ p.2 (Finset.mem_univ p.2))
      · have hle := norm_le_pi_norm (fun p : Fin 4 × I ↦ g p.2) (0, i₀)
        rwa [hg_eq, Real.norm_of_nonneg (sq_nonneg _), ← hz_eq] at hle
    rw [hnorm_g] at hQ_sq_norm
    exact (sq_eq_sq₀ (norm_nonneg _) hz_nonneg).mp hQ_sq_norm

/-- Exact `ℓ²` operator norm of `asssR`: `‖ℛ_α‖ = ζ(M, α)`. -/
theorem l2_opNorm_asssR_eq {M : Matrix I I ℝ} (hM : M.PosSemidef) {ν α : ℝ} (hν : 0 < ν)
    (hα : 0 < α) (ω : ℝ) : ‖asssR M ν ω α‖ = asssZeta M α := by
  simpa [asssR_def, matM_def, one_smul] using l2_opNorm_matBlockQuot hM hν hα ω 1 (Or.inl rfl)

/-- Exact `ℓ²` operator norm of `asssS`: `‖𝒮_α‖ = ζ(η K, α)`. -/
theorem l2_opNorm_asssS_eq {K : Matrix I I ℝ} (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν)
    (hα : 0 < α) (ω : ℝ) : ‖asssS K ν ω α‖ = asssZeta (etaParam ν ω • K) α := by
  have hK' : (etaParam ν ω • K).PosSemidef := hK.smul (etaParam_nonneg ν ω)
  simpa [asssS_def, matK_eq_one_kronecker, neg_one_smul, sub_eq_add_neg] using
    l2_opNorm_matBlockQuot hK' hν hα ω (-1) (Or.inr rfl)

/-- Spectral radius bound `ρ(𝒯_α) ≤ γ(α) = ζ(M, α) · ζ(η K, α)`. -/
theorem spectralRadius_asssIterMatrix_le_gamma {M K : Matrix I I ℝ} (hM : M.PosDef)
    (hK : K.PosDef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) :
    spectralRadius ℂ ((asssIterMatrix M K ν ω α).map Complex.ofReal) ≤
      ENNReal.ofReal (asssGamma M K ν ω α) := by
  have h := spectralRadius_conj_mul_le (isUnit_alpha_add_matK hK.posSemidef hα ν ω)
    (asssIterMatrix_conj M hK.posSemidef ν ω hα)
  rwa [l2_opNorm_asssR_eq hM.posSemidef hν hα ω, l2_opNorm_asssS_eq hK.posSemidef hν hα ω,
    ← asssGamma_def] at h

/-- Strict contraction `γ(α) < 1` for SPD `M, K` and `α, ν > 0`. -/
theorem asssGamma_lt_one [Nonempty I] {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.PosDef)
    {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) : asssGamma M K ν ω α < 1 := by
  rw [asssGamma_def]
  have hZ1 : asssZeta M α < 1 := asssZeta_lt_one hM hα
  have hZ1_nn : 0 ≤ asssZeta M α := asssZeta_nonneg hM.posSemidef hα
  have hK' : (etaParam ν ω • K).PosDef := hK.smul (etaParam_pos hν ω)
  have hZ2 : asssZeta (etaParam ν ω • K) α < 1 := asssZeta_lt_one hK' hα
  have hZ2_nn : 0 ≤ asssZeta (etaParam ν ω • K) α := asssZeta_nonneg hK'.posSemidef hα
  nlinarith

/-- Semidefinite stiffness factor bound: for `0 < α` and positive semidefinite `K`,
`ζ(η K, α) ≤ 1`. -/
theorem asssZeta_smul_posSemidef_le_one {K : Matrix I I ℝ} (hK : K.PosSemidef) {α : ℝ}
    (hα : 0 < α) (ν ω : ℝ) : asssZeta (etaParam ν ω • K) α ≤ 1 :=
  asssZeta_le_one_of_posSemidef (hK.smul (etaParam_nonneg ν ω)) hα

/-- Spectral radius bound `ρ(𝒯_α) ≤ ζ(M, α) < 1` for SPD `M`, SPSD `K`, and `α, ν > 0`. -/
theorem spectralRadius_asssIterMatrix_le_zeta_of_posSemidef [Nonempty I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) :
    spectralRadius ℂ ((asssIterMatrix M K ν ω α).map Complex.ofReal) ≤
        ENNReal.ofReal (asssZeta M α) ∧
      spectralRadius ℂ ((asssIterMatrix M K ν ω α).map Complex.ofReal) < 1 := by
  have h1 := spectralRadius_conj_mul_le (isUnit_alpha_add_matK hK hα ν ω)
    (asssIterMatrix_conj M hK ν ω hα)
  rw [l2_opNorm_asssR_eq hM.posSemidef hν hα ω, l2_opNorm_asssS_eq hK hν hα ω] at h1
  have hbound : spectralRadius ℂ ((asssIterMatrix M K ν ω α).map Complex.ofReal) ≤
      ENNReal.ofReal (asssZeta M α) :=
    h1.trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right (asssZeta_nonneg hM.posSemidef hα)
        (asssZeta_smul_posSemidef_le_one hK hα ν ω)))
  exact ⟨hbound, hbound.trans_lt (ENNReal.ofReal_lt_one.mpr (asssZeta_lt_one hM hα))⟩

/-- Spectral radius bound `ρ(𝒯_α) ≤ ζ(M, α) < 1` for SPD `M, K` and `α, ν > 0`. -/
theorem spectralRadius_asssIterMatrix_le_zeta [Nonempty I] {M K : Matrix I I ℝ} (hM : M.PosDef)
    (hK : K.PosDef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) :
    spectralRadius ℂ ((asssIterMatrix M K ν ω α).map Complex.ofReal) ≤
        ENNReal.ofReal (asssZeta M α) ∧
      spectralRadius ℂ ((asssIterMatrix M K ν ω α).map Complex.ofReal) < 1 :=
  spectralRadius_asssIterMatrix_le_zeta_of_posSemidef hM hK.posSemidef hν hα ω

/-- Global convergence of `asssStep` iterates to `ℬ⁻¹ b` for SPD `M`, SPSD `K`, and `α, ν > 0`. -/
theorem tendsto_asssStep_iterate_of_posSemidef [Nonempty I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ)
    (b x₀ : Fin 4 × I → ℝ) :
    Tendsto (fun k ↦ (asssStep M K ν ω α b)^[k] x₀) atTop (nhds ((matB M K ν ω)⁻¹ *ᵥ b)) := by
  have hrho : spectralRadius ℂ ((asssIterMatrix M K ν ω α).map Complex.ofReal) < 1 :=
    (spectralRadius_asssIterMatrix_le_zeta_of_posSemidef hM hK hν hα ω).2
  have hpow := (forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one
    ((asssIterMatrix M K ν ω α).map Complex.ofReal)).mpr hrho
  have hpowR : ∀ v : Fin 4 × I → ℝ,
      Tendsto (fun k ↦ (asssIterMatrix M K ν ω α ^ k) *ᵥ v) atTop (nhds 0) := fun v ↦ by
    have hv := hpow (Complex.ofReal ∘ v)
    have hre : Tendsto (fun k ↦ fun i ↦
        (((asssIterMatrix M K ν ω α).map Complex.ofReal ^ k) *ᵥ (Complex.ofReal ∘ v)) i |>.re)
        atTop (nhds 0) := by
      rw [tendsto_pi_nhds]
      intro i
      have hvi : Tendsto (fun k ↦
          (((asssIterMatrix M K ν ω α).map Complex.ofReal ^ k) *ᵥ (Complex.ofReal ∘ v)) i)
          atTop (nhds (0 : ℂ)) := by simpa using (tendsto_pi_nhds.mp hv) i
      simpa [Function.comp_def] using (Complex.continuous_re.tendsto (0 : ℂ)).comp hvi
    refine hre.congr fun k ↦ funext fun i ↦ ?_
    have hpow_map : ((asssIterMatrix M K ν ω α).map Complex.ofReal) ^ k =
        (asssIterMatrix M K ν ω α ^ k).map Complex.ofReal := by
      change (RingHom.mapMatrix Complex.ofRealHom (asssIterMatrix M K ν ω α)) ^ k = _
      rw [← map_pow]; rfl
    rw [hpow_map]; simp [mulVec, dotProduct]
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [asssStep_iterate_sub_eq hM hK hν hα ω b x₀]
  exact hpowR (x₀ - (matB M K ν ω)⁻¹ *ᵥ b)

/-- Global convergence of `asssStep` iterates to `ℬ⁻¹ b` for SPD `M, K` and `α, ν > 0`. -/
theorem tendsto_asssStep_iterate [Nonempty I] {M K : Matrix I I ℝ} (hM : M.PosDef)
    (hK : K.PosDef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) (b x₀ : Fin 4 × I → ℝ) :
    Tendsto (fun k ↦ (asssStep M K ν ω α b)^[k] x₀) atTop (nhds ((matB M K ν ω)⁻¹ *ᵥ b)) :=
  tendsto_asssStep_iterate_of_posSemidef hM hK.posSemidef hν hα ω b x₀

section OptimalAlpha

omit [DecidableEq I] in
/-- Optimal ASSS parameter `α* = √(μ_min · μ_max)` minimizing `ζ(M, α)`. -/
def asssOptAlpha (M : Matrix I I ℝ) (hM : M.IsSymm) : ℝ :=
  Real.sqrt (hM.minEigenvalue * hM.maxEigenvalue)

omit [DecidableEq I] in
/-- Definitional expansion of `asssOptAlpha`. -/
theorem asssOptAlpha_def (M : Matrix I I ℝ) (hM : M.IsSymm) :
    asssOptAlpha M hM = Real.sqrt (hM.minEigenvalue * hM.maxEigenvalue) := rfl

omit [DecidableEq I] in
/-- Positivity of the optimal parameter `α*` for SPD `M` on `[Nonempty I]`. -/
theorem asssOptAlpha_pos [Nonempty I] {M : Matrix I I ℝ} (hM : M.PosDef) :
    0 < asssOptAlpha M hM.isHermitian.isSymm := by
  rw [asssOptAlpha_def]
  exact Real.sqrt_pos.mpr (mul_pos hM.isSymm_minEigenvalue_pos hM.maxEigenvalue_pos)

private lemma spectrum_subset_Icc_minMax {M : Matrix I I ℝ} (hM : M.IsSymm) :
    spectrum ℝ M ⊆ Set.Icc hM.minEigenvalue hM.maxEigenvalue := by
  intro μ hμ
  let hH := isHermitian_iff_isSymm.mpr hM
  obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hμ
  exact hM.eigenvalue_mem_Icc_of_mulVec_eq_smul
    (WithLp.ofLp_injective 2 |>.ne (hH.eigenvectorBasis.orthonormal.ne_zero i))
    (hH.mulVec_eigenvectorBasis i)

private lemma minMax_mem_spectrum [Nonempty I] {M : Matrix I I ℝ} (hM : M.IsSymm) :
    hM.minEigenvalue ∈ spectrum ℝ M ∧ hM.maxEigenvalue ∈ spectrum ℝ M := by
  have mem_of_eig : ∀ μ : ℝ, (∃ v : I → ℝ, dotProduct v v = 1 ∧ M *ᵥ v = μ • v) →
      μ ∈ spectrum ℝ M := by
    rintro μ ⟨v, hv1, heig⟩
    have hv : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hunit
    apply hv
    apply mulVec_injective_iff_isUnit.mpr hunit
    rw [sub_mulVec, smul_mulVec, one_mulVec, heig, sub_self, mulVec_zero]
  exact ⟨mem_of_eig _ hM.exists_unit_eigenvector_minEigenvalue,
    mem_of_eig _ hM.exists_unit_eigenvector_maxEigenvalue⟩

private lemma asssSpecFactor_sq_le_iff {α₁ μ₁ α₂ μ₂ : ℝ} (h1 : 0 < α₁ + μ₁) (h2 : 0 < α₂ + μ₂) :
    asssSpecFactor α₁ μ₁ ≤ asssSpecFactor α₂ μ₂ ↔
      (α₁ ^ 2 + μ₁ ^ 2) * (α₂ + μ₂) ^ 2 ≤ (α₂ ^ 2 + μ₂ ^ 2) * (α₁ + μ₁) ^ 2 := by
  rw [asssSpecFactor_def, asssSpecFactor_def,
    ← sq_le_sq₀ (div_nonneg (Real.sqrt_nonneg _) h1.le) (div_nonneg (Real.sqrt_nonneg _) h2.le),
    div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    div_le_div_iff₀ (sq_pos_of_pos h1) (sq_pos_of_pos h2)]

private lemma asssSpecFactor_opt_eval {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (hsq : x ^ 2 = a * b) (hm : x = Real.sqrt a * Real.sqrt b) :
    asssSpecFactor (Real.sqrt (a * b)) a = Real.sqrt (a + b) / (Real.sqrt a + Real.sqrt b) ∧
      asssSpecFactor (Real.sqrt (a * b)) b = Real.sqrt (a + b) / (Real.sqrt a + Real.sqrt b) := by
  have h1 : Real.sqrt (a * b) = x := by
    rw [← hsq, Real.sqrt_sq hx.le]
  rw [h1]
  refine ⟨?_, ?_⟩
  · rw [asssSpecFactor_def, hsq, hm, show a * b + a ^ 2 = a * (a + b) by ring,
      Real.sqrt_mul ha.le (a + b),
      show Real.sqrt a * Real.sqrt b + a = Real.sqrt a * (Real.sqrt a + Real.sqrt b) by
        rw [mul_add, Real.mul_self_sqrt ha.le, add_comm]]
    exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr ha).ne'
  · rw [asssSpecFactor_def, hsq, hm, show a * b + b ^ 2 = b * (a + b) by ring,
      Real.sqrt_mul hb.le (a + b),
      show Real.sqrt a * Real.sqrt b + b = Real.sqrt b * (Real.sqrt a + Real.sqrt b) by
        rw [mul_add, Real.mul_self_sqrt hb.le, mul_comm (Real.sqrt b) (Real.sqrt a)]]
    exact mul_div_mul_left _ _ (Real.sqrt_pos.mpr hb).ne'

/-- For SPD `M` on `[Nonempty I]` and `α > 0`, `ζ(M, α)` attains its maximum at `μ_min` or
`μ_max`. -/
theorem asssZeta_eq_max_minEigenvalue_maxEigenvalue [Nonempty I] {M : Matrix I I ℝ}
    (hM : M.PosDef) {α : ℝ} (hα : 0 < α) :
    asssZeta M α =
      max (asssSpecFactor α hM.isHermitian.isSymm.minEigenvalue)
        (asssSpecFactor α hM.isHermitian.isSymm.maxEigenvalue) := by
  let hS := hM.isHermitian.isSymm
  let a := hS.minEigenvalue
  let b := hS.maxEigenvalue
  have ha_pos : 0 < a := hM.isSymm_minEigenvalue_pos
  have hb_pos : 0 < b := hM.maxEigenvalue_pos
  obtain ⟨ha_mem, hb_mem⟩ := minMax_mem_spectrum hS
  have hbdd : BddAbove (asssSpecFactor α '' spectrum ℝ M) :=
    (M.finite_real_spectrum.image _).bddAbove
  refine le_antisymm (csSup_le (Set.Nonempty.image _ ⟨a, ha_mem⟩) ?_) ?_
  · rintro _ ⟨μ, hμ, rfl⟩
    obtain ⟨hμ_lo, hμ_hi⟩ := spectrum_subset_Icc_minMax hS hμ
    have hμ_pos : 0 < μ := ha_pos.trans_le hμ_lo
    rcases le_or_gt (α ^ 2) (μ * b) with h1 | h2
    · refine le_max_of_le_right ?_
      rw [asssSpecFactor_sq_le_iff (by linarith) (by linarith)]
      have hdiff : (α ^ 2 + b ^ 2) * (α + μ) ^ 2 - (α ^ 2 + μ ^ 2) * (α + b) ^ 2 =
          2 * α * (b - μ) * (μ * b - α ^ 2) := by ring
      nlinarith [mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hμ_hi)) (sub_nonneg.mpr h1)]
    · refine le_max_of_le_left ?_
      rw [asssSpecFactor_sq_le_iff (by linarith) (by linarith)]
      have ham : a * μ ≤ μ * b := by
        simpa [a, b, mul_comm] using mul_le_mul_of_nonneg_right (hμ_lo.trans hμ_hi) hμ_pos.le
      have hdiff : (α ^ 2 + a ^ 2) * (α + μ) ^ 2 - (α ^ 2 + μ ^ 2) * (α + a) ^ 2 =
          2 * α * (μ - a) * (α ^ 2 - a * μ) := by ring
      nlinarith [mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hμ_lo))
        (by linarith : 0 ≤ α ^ 2 - a * μ)]
  · rw [asssZeta_def]
    exact max_le (le_csSup hbdd ⟨a, ha_mem, rfl⟩) (le_csSup hbdd ⟨b, hb_mem, rfl⟩)

/-- Exact closed form for the optimal contraction bound:
`ζ(M, α*) = √(μ_min + μ_max) / (√μ_min + √μ_max)`. -/
theorem asssZeta_optAlpha_eq [Nonempty I] {M : Matrix I I ℝ} (hM : M.PosDef) :
    let hS := hM.isHermitian.isSymm
    asssZeta M (asssOptAlpha M hS) =
      Real.sqrt (hS.minEigenvalue + hS.maxEigenvalue) /
        (Real.sqrt hS.minEigenvalue + Real.sqrt hS.maxEigenvalue) := by
  intro hS
  let a := hS.minEigenvalue
  let b := hS.maxEigenvalue
  let alphaStar := asssOptAlpha M hS
  have ha_pos : 0 < a := hM.isSymm_minEigenvalue_pos
  have hb_pos : 0 < b := hM.maxEigenvalue_pos
  have halpha_pos : 0 < alphaStar := asssOptAlpha_pos hM
  obtain ⟨hfa, hfb⟩ := asssSpecFactor_opt_eval ha_pos hb_pos halpha_pos
    (Real.sq_sqrt (mul_pos ha_pos hb_pos).le) (Real.sqrt_mul ha_pos.le b)
  rw [asssZeta_eq_max_minEigenvalue_maxEigenvalue hM halpha_pos]
  change max (asssSpecFactor (Real.sqrt (a * b)) a) (asssSpecFactor (Real.sqrt (a * b)) b) = _
  rw [hfa, hfb, max_self]

/-- Global optimality of `α* = √(μ_min · μ_max)` over all `α > 0`: `ζ(M, α*) ≤ ζ(M, α)`. -/
theorem asssZeta_optAlpha_le [Nonempty I] {M : Matrix I I ℝ} (hM : M.PosDef) {α : ℝ}
    (hα : 0 < α) :
    asssZeta M (asssOptAlpha M hM.isHermitian.isSymm) ≤ asssZeta M α := by
  let hS := hM.isHermitian.isSymm
  let a := hS.minEigenvalue
  let b := hS.maxEigenvalue
  let alphaStar := asssOptAlpha M hS
  have ha_pos : 0 < a := hM.isSymm_minEigenvalue_pos
  have hb_pos : 0 < b := hM.maxEigenvalue_pos
  have hab : a ≤ b := hS.minEigenvalue_le_maxEigenvalue
  have halpha_pos : 0 < alphaStar := asssOptAlpha_pos hM
  have hsq : alphaStar ^ 2 = a * b := Real.sq_sqrt (mul_pos ha_pos hb_pos).le
  obtain ⟨hfa, hfb⟩ :=
    asssSpecFactor_opt_eval ha_pos hb_pos halpha_pos hsq (Real.sqrt_mul ha_pos.le b)
  have hopt_a : asssZeta M alphaStar = asssSpecFactor alphaStar a :=
    (asssZeta_optAlpha_eq hM).trans hfa.symm
  have hopt_b : asssZeta M alphaStar = asssSpecFactor alphaStar b :=
    (asssZeta_optAlpha_eq hM).trans hfb.symm
  rw [asssZeta_eq_max_minEigenvalue_maxEigenvalue hM hα]
  rcases le_total α alphaStar with hle | hge
  · refine le_max_of_le_right ?_
    rw [hopt_b, asssSpecFactor_sq_le_iff (by linarith) (by linarith)]
    have h1 : α * alphaStar ≤ b ^ 2 := by
      calc α * alphaStar ≤ alphaStar * alphaStar := mul_le_mul_of_nonneg_right hle halpha_pos.le
        _ = alphaStar ^ 2 := (sq _).symm
        _ = a * b := hsq
        _ ≤ b * b := mul_le_mul_of_nonneg_right hab hb_pos.le
        _ = b ^ 2 := (sq _).symm
    have hdiff : (α ^ 2 + b ^ 2) * (alphaStar + b) ^ 2 -
        (alphaStar ^ 2 + b ^ 2) * (α + b) ^ 2 =
        2 * b * (alphaStar - α) * (b ^ 2 - α * alphaStar) := by ring
    nlinarith [mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hle)) (sub_nonneg.mpr h1)]
  · refine le_max_of_le_left ?_
    rw [hopt_a, asssSpecFactor_sq_le_iff (by linarith) (by linarith)]
    have h1 : a ^ 2 ≤ α * alphaStar := by
      calc a ^ 2 = a * a := sq _
        _ ≤ a * b := mul_le_mul_of_nonneg_left hab ha_pos.le
        _ = alphaStar ^ 2 := hsq.symm
        _ = alphaStar * alphaStar := sq _
        _ ≤ α * alphaStar := mul_le_mul_of_nonneg_right hge halpha_pos.le
    have hdiff : (α ^ 2 + a ^ 2) * (alphaStar + a) ^ 2 -
        (alphaStar ^ 2 + a ^ 2) * (α + a) ^ 2 =
        2 * a * (α - alphaStar) * (α * alphaStar - a ^ 2) := by ring
    nlinarith [mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hge)) (sub_nonneg.mpr h1)]

end OptimalAlpha

end Convergence

end ASSS

end Papers.arxiv_2011_06818
