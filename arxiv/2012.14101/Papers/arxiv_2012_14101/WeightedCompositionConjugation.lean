module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Understanding Partial
   PT symmetry as weighted composition conjugation in Reproducing Kernel Hilbert Space :An
   application to non-hermitian Bose-Hubbard type Hamiltonian in Fock space", arXiv:2012.14101,
   https://arxiv.org/abs/2012.14101, DOI: https://doi.org/10.1007/s10773-021-04946-2. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14101.FockDerivativeKernel

import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Weighted Composition Conjugations and Partial $\mathcal{PT}$ Symmetry on Fock Space

This module formalizes weighted composition conjugations and partial/global $\mathcal{PT}$
symmetry operators on the one-variable and multivariate Segal–Bargmann / Fock spaces
$\mathcal{F}^2(\mathbb{C})$ and $\mathcal{F}^2(\mathbb{C}^n)$:

1. **One-variable weighted composition conjugations**: characterizes the exact necessary and
   sufficient parameter conditions `IsWeightedCompConjParam ϑ η υ` for
   `weightedCompConjFun ϑ η υ` to define an involutive anti-unitary operator on
   `Complex.BargmannFockSpace 1` (`isWeightedCompConjParam_iff_isometric_involutive`), constructs
   the bundled conjugate-linear isometric equivalence `weightedCompConjugation`, and specializes to
   1D $\mathcal{PT}$ conjugation `ptConjugation1D`, time-reversal conjugation
   `timeReversalConjugation1D`, and the shifted conjugation witness `(1, I, exp (-1 / 2))`.
2. **Multivariate weighted composition, partial $\mathcal{PT}$, and global $\mathcal{PT}$**:
   defines both function-level operators (`multiWeightedCompConjFun`, `multiUnitConjFun`,
   `partialPTConjFun`, `globalPTConjFun`) with differentiation and involution APIs and bundled
   anti-unitary Fock-space conjugations (`multiWeightedCompConjugation`, `multiUnitConjugation`,
   `partialPTConjugation`, `globalPTConjugation`), establishes their actions on derivative
   reproducing kernels `fockDerivKernel`, and proves the strict separation witness
   `exists_isPartialPTSymmetric_not_isGlobalPTSymmetric` between `IsPartialPTSymmetric` and
   `IsGlobalPTSymmetric`.

## Main declarations

- `Papers.arxiv_2012_14101.IsWeightedCompConjParam`,
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_def`,
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_iff`,
  `Papers.arxiv_2012_14101.weightedCompConjFun`,
  `Papers.arxiv_2012_14101.weightedCompConjFun_def`,
  `Papers.arxiv_2012_14101.weightedCompConjFun_apply`,
  `Papers.arxiv_2012_14101.differentiable_weightedCompConjFun`,
  `Papers.arxiv_2012_14101.weightedCompConjFun_involutive`,
  `Papers.arxiv_2012_14101.weightedCompConjugation`,
  `Papers.arxiv_2012_14101.weightedCompConjugation_apply`,
  `Papers.arxiv_2012_14101.coe_weightedCompConjugation`,
  `Papers.arxiv_2012_14101.weightedCompConjugation_self_apply`,
  `Papers.arxiv_2012_14101.weightedCompConjugation_symm`,
  `Papers.arxiv_2012_14101.norm_weightedCompConjugation`,
  `Papers.arxiv_2012_14101.inner_weightedCompConjugation`,
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_iff_isometric_involutive`
- `Papers.arxiv_2012_14101.isWeightedCompConjParam_of_norm_eq_one`,
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_pt1D`,
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_pt1D_neg_upsilon`,
  `Papers.arxiv_2012_14101.ptConjugation1D`,
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_timeReversal1D`,
  `Papers.arxiv_2012_14101.timeReversalConjugation1D`,
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_one_I_exp`
- `Papers.arxiv_2012_14101.multiWeightedCompConjFun`,
  `Papers.arxiv_2012_14101.differentiable_multiWeightedCompConjFun`,
  `Papers.arxiv_2012_14101.multiWeightedCompConjFun_involutive`,
  `Papers.arxiv_2012_14101.multiWeightedCompConjugation`,
  `Papers.arxiv_2012_14101.coe_multiWeightedCompConjugation`,
  `Papers.arxiv_2012_14101.multiUnitConjFun`,
  `Papers.arxiv_2012_14101.differentiable_multiUnitConjFun`,
  `Papers.arxiv_2012_14101.multiUnitConjFun_involutive`,
  `Papers.arxiv_2012_14101.multiUnitConjugation`,
  `Papers.arxiv_2012_14101.coe_multiUnitConjugation`,
  `Papers.arxiv_2012_14101.multiUnitConjugation_fockDerivKernel`
- `Papers.arxiv_2012_14101.partialPTConjFun`,
  `Papers.arxiv_2012_14101.partialPTConjugation`,
  `Papers.arxiv_2012_14101.coe_partialPTConjugation`,
  `Papers.arxiv_2012_14101.partialPTConjugation_fockDerivKernel`,
  `Papers.arxiv_2012_14101.globalPTConjFun`,
  `Papers.arxiv_2012_14101.globalPTConjugation`,
  `Papers.arxiv_2012_14101.coe_globalPTConjugation`,
  `Papers.arxiv_2012_14101.globalPTConjugation_fockDerivKernel`,
  `Papers.arxiv_2012_14101.IsGlobalPTSymmetric`,
  `Papers.arxiv_2012_14101.IsPartialPTSymmetric`,
  `Papers.arxiv_2012_14101.exists_isPartialPTSymmetric_not_isGlobalPTSymmetric`

## Source correspondence

From Arindam Chakraborty, *Understanding Partial $\mathcal{PT}$ symmetry as Weighted Composition
Conjugation in Reproducing Kernel Hilbert Space: An application to Non-hermitian Bose-Hubbard Type
Hamiltonian in Fock space*, `arXiv:2012.14101v1`
(`hilbert_romp.tex`):

- Section 1, Definition 2 and eq. (2) (lines 33–40):
  `Papers.arxiv_2012_14101.IsWeightedCompConjParam`,
  `Papers.arxiv_2012_14101.weightedCompConjFun`,
  `Papers.arxiv_2012_14101.weightedCompConjugation`,
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_iff_isometric_involutive`,
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_one_I_exp`.
- Section 1, eqs. (3)–(4) (lines 40–47):
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_pt1D`,
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_pt1D_neg_upsilon`,
  `Papers.arxiv_2012_14101.ptConjugation1D`,
  `Papers.arxiv_2012_14101.isWeightedCompConjParam_timeReversal1D`,
  `Papers.arxiv_2012_14101.timeReversalConjugation1D`.
- Section 1, eq. (5) (lines 48–51):
  `Papers.arxiv_2012_14101.multiWeightedCompConjFun`,
  `Papers.arxiv_2012_14101.multiWeightedCompConjugation`,
  `Papers.arxiv_2012_14101.multiUnitConjFun`,
  `Papers.arxiv_2012_14101.multiUnitConjugation`.
- Section 1, eqs. (6)–(8) (lines 52–66):
  `Papers.arxiv_2012_14101.partialPTConjFun`,
  `Papers.arxiv_2012_14101.partialPTConjugation`,
  `Papers.arxiv_2012_14101.globalPTConjFun`,
  `Papers.arxiv_2012_14101.globalPTConjugation`,
  `Papers.arxiv_2012_14101.IsGlobalPTSymmetric`,
  `Papers.arxiv_2012_14101.IsPartialPTSymmetric`,
  `Papers.arxiv_2012_14101.exists_isPartialPTSymmetric_not_isGlobalPTSymmetric`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2012_14101

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal ComplexConjugate Papers.arxiv_2012_14101

private local instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### 1. One-Variable Weighted Composition Conjugations and 1D $\mathcal{PT}$ / $\mathcal{T}$ -/

private lemma conjLinearIsometryEquiv_inner_map_map {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (C : E ≃ₗᵢ⋆[ℂ] E') (x y : E) :
    ⟪C x, C y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [← inner_conj_symm y x, inner_eq_sum_norm_sq_div_four (C x) (C y),
    inner_eq_sum_norm_sq_div_four x y]
  have h1 : ‖C x + C y‖ = ‖x + y‖ := by rw [← map_add, C.norm_map]
  have h2 : ‖C x - C y‖ = ‖x - y‖ := by rw [← map_sub, C.norm_map]
  have h3 : ‖C x - I • C y‖ = ‖x + I • y‖ := by
    have heq : C x - I • C y = C (x + I • y) := by
      rw [map_add, map_smulₛₗ, Complex.conj_I, neg_smul, sub_eq_add_neg]
    rw [heq, C.norm_map]
  have h4 : ‖C x + I • C y‖ = ‖x - I • y‖ := by
    have heq : C x + I • C y = C (x - I • y) := by
      rw [map_sub, map_smulₛₗ, Complex.conj_I, neg_smul, sub_eq_add_neg, neg_neg]
    rw [heq, C.norm_map]
  simp only [RCLike.I_to_complex, h1, h2, h3, h4, map_div₀, map_add, map_sub, map_mul, map_pow,
    RCLike.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
  ring

/-- Admissibility predicate on complex parameters `(ϑ, η, υ)` for weighted composition conjugation
on Fock space: `‖ϑ‖ = 1`, `conj ϑ * η + conj η = 0`, and `‖υ‖ ^ 2 * exp (‖η‖ ^ 2) = 1`. -/
def IsWeightedCompConjParam (ϑ η υ : ℂ) : Prop :=
  ‖ϑ‖ = 1 ∧ conj ϑ * η + conj η = 0 ∧ ‖υ‖ ^ 2 * Real.exp (‖η‖ ^ 2) = 1

/-- Definitional unfolding of `IsWeightedCompConjParam`. -/
theorem isWeightedCompConjParam_def (ϑ η υ : ℂ) :
    IsWeightedCompConjParam ϑ η υ ↔
      ‖ϑ‖ = 1 ∧ conj ϑ * η + conj η = 0 ∧ ‖υ‖ ^ 2 * Real.exp (‖η‖ ^ 2) = 1 := by
  rfl

/-- Characterization of `IsWeightedCompConjParam`. -/
@[simp, grind =] theorem isWeightedCompConjParam_iff (ϑ η υ : ℂ) :
    IsWeightedCompConjParam ϑ η υ ↔
      ‖ϑ‖ = 1 ∧ conj ϑ * η + conj η = 0 ∧ ‖υ‖ ^ 2 * Real.exp (‖η‖ ^ 2) = 1 := by
  rfl

private lemma IsWeightedCompConjParam.mul_conj_eta {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) : ϑ * conj η + η = 0 := by
  have hc := congrArg conj h.2.1
  simpa only [map_add, map_mul, RCLike.conj_conj, map_zero] using hc

private lemma IsWeightedCompConjParam.conj_mul_self {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) : conj ϑ * ϑ = 1 := by
  rw [Complex.conj_mul', h.1, Complex.ofReal_one, one_pow]

private lemma IsWeightedCompConjParam.affine_involutive {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) (ζ : ℂ) :
    conj (ϑ * conj (ϑ * ζ + η) + η) = ζ := by
  simp only [map_add, map_mul, RCLike.conj_conj]
  calc conj ϑ * (ϑ * ζ + η) + conj η
      = (conj ϑ * ϑ) * ζ + (conj ϑ * η + conj η) := by ring
    _ = 1 * ζ + 0 := by rw [h.conj_mul_self, h.2.1]
    _ = ζ := by ring

private lemma IsWeightedCompConjParam.weight_involutive {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) (ζ : ℂ) :
    υ * Complex.exp (η * ζ) * conj (υ * Complex.exp (η * conj (ϑ * ζ + η))) = 1 := by
  rw [map_mul, ← Complex.exp_conj]
  simp only [map_mul, RCLike.conj_conj]
  have hexp_arg : η * ζ + conj η * (ϑ * ζ + η) = ((‖η‖ ^ 2 : ℝ) : ℂ) := by
    calc η * ζ + conj η * (ϑ * ζ + η)
        = (ϑ * conj η + η) * ζ + conj η * η := by ring
      _ = 0 * ζ + (‖η‖ : ℂ) ^ 2 := by rw [h.mul_conj_eta, Complex.conj_mul']
      _ = ((‖η‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  calc υ * Complex.exp (η * ζ) * (conj υ * Complex.exp (conj η * (ϑ * ζ + η)))
      = (υ * conj υ) * (Complex.exp (η * ζ) * Complex.exp (conj η * (ϑ * ζ + η))) := by ring
    _ = (‖υ‖ : ℂ) ^ 2 * Complex.exp ((‖η‖ ^ 2 : ℝ)) := by
        rw [mul_comm υ, Complex.conj_mul', ← Complex.exp_add, hexp_arg]
    _ = ((‖υ‖ ^ 2 * Real.exp (‖η‖ ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_pow]
    _ = 1 := by rw [h.2.2, Complex.ofReal_one]

private lemma IsWeightedCompConjParam.norm_weight_mul_density {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) (ζ : ℂ) :
    ‖υ * Complex.exp (η * ζ)‖ ^ 2 * ((1 / Real.pi) * Real.exp (-‖ζ‖ ^ 2)) =
      (1 / Real.pi) * Real.exp (-‖conj (ϑ * ζ + η)‖ ^ 2) := by
  have hθ : ‖ϑ‖ = 1 := h.1
  have hη_re : (ϑ * ζ * conj η).re = -(η * ζ).re := by
    have hmul : ϑ * ζ * conj η = -η * ζ := by
      calc ϑ * ζ * conj η = (ϑ * conj η) * ζ := by ring
        _ = (-η) * ζ := by rw [eq_neg_of_add_eq_zero_left h.mul_conj_eta]
        _ = -η * ζ := by ring
    rw [hmul, neg_mul, Complex.neg_re]
  have hsq : ‖conj (ϑ * ζ + η)‖ ^ 2 = ‖ζ‖ ^ 2 - 2 * (η * ζ).re + ‖η‖ ^ 2 := by
    rw [RCLike.norm_conj, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      normSq_add, normSq_mul, ← Complex.sq_norm ϑ, hθ, one_pow, one_mul, hη_re]
    ring
  rw [norm_mul, Complex.norm_exp, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
  calc ‖υ‖ ^ 2 * Real.exp (2 * (η * ζ).re) * (1 / Real.pi * Real.exp (-‖ζ‖ ^ 2))
      = (1 / Real.pi) * (‖υ‖ ^ 2 * (Real.exp (2 * (η * ζ).re) * Real.exp (-‖ζ‖ ^ 2))) := by ring
    _ = (1 / Real.pi) * (‖υ‖ ^ 2 * Real.exp (‖η‖ ^ 2) *
          Real.exp (-‖conj (ϑ * ζ + η)‖ ^ 2)) := by
        rw [← Real.exp_add, mul_assoc (‖υ‖ ^ 2), ← Real.exp_add, hsq]
        congr 3; ring
    _ = (1 / Real.pi) * Real.exp (-‖conj (ϑ * ζ + η)‖ ^ 2) := by rw [h.2.2, one_mul]

private def weightedCompLinearIsometryEquiv {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := conj (ϑ * z)
  map_add' x y := by rw [mul_add, map_add]
  map_smul' r x := by
    rw [Complex.real_smul, Complex.real_smul, RingHom.id_apply, mul_left_comm ϑ, map_mul,
      Complex.conj_ofReal]
  invFun w := conj (ϑ * w)
  left_inv z := by simp [← mul_assoc, h.conj_mul_self]
  right_inv w := by simp [← mul_assoc, h.conj_mul_self]
  norm_map' z := by
    change ‖conj (ϑ * z)‖ = ‖z‖
    rw [RCLike.norm_conj, norm_mul, h.1, one_mul]

private def weightedCompAffineMeasurableEquiv {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) : ℂ ≃ᵐ ℂ where
  toFun ζ := conj (ϑ * ζ + η)
  invFun w := conj (ϑ * w + η)
  left_inv := h.affine_involutive
  right_inv := h.affine_involutive
  measurable_toFun :=
    (continuous_conj.comp ((continuous_const.mul continuous_id).add continuous_const)).measurable
  measurable_invFun :=
    (continuous_conj.comp ((continuous_const.mul continuous_id).add continuous_const)).measurable

private lemma weightedCompAffineMeasurableEquiv_apply {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) (ζ : ℂ) :
    weightedCompAffineMeasurableEquiv h ζ = conj (ϑ * ζ + η) := rfl

private lemma measurePreserving_weightedCompAffine_volume {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) :
    MeasurePreserving (weightedCompAffineMeasurableEquiv h) volume volume := by
  have heq : (weightedCompAffineMeasurableEquiv h : ℂ → ℂ) =
      (fun w : ℂ ↦ w + conj η) ∘ (weightedCompLinearIsometryEquiv h) := by
    ext ζ; simp [weightedCompAffineMeasurableEquiv, weightedCompLinearIsometryEquiv, map_add]
  rw [heq]
  exact (measurePreserving_add_right volume (conj η)).comp
    (LinearIsometryEquiv.measurePreserving (weightedCompLinearIsometryEquiv h))

private def weightedCompDensity1D (η υ : ℂ) (ζ : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖υ * Complex.exp (η * ζ)‖ ^ 2)

private lemma measurePreserving_weightedCompAffine_gaussian {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) :
    MeasurePreserving (weightedCompAffineMeasurableEquiv h)
      ((gaussianPlanarMeasure 1).withDensity (weightedCompDensity1D η υ))
      (gaussianPlanarMeasure 1) := by
  let e := weightedCompAffineMeasurableEquiv h
  have hvol := measurePreserving_weightedCompAffine_volume h
  refine ⟨e.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    setLIntegral_gaussianPlanarMeasure 1 _ (e.measurable hs),
    gaussianPlanarMeasure_def, withDensity_apply _ hs,
    ← hvol.setLIntegral_comp_preimage_emb e.measurableEmbedding (gaussianPlanarDensity 1) s]
  refine setLIntegral_congr_fun (e.measurable hs) fun ζ _ ↦ ?_
  dsimp only [weightedCompDensity1D]
  rw [gaussianPlanarDensity_apply, gaussianPlanarDensity_apply,
    ← ENNReal.ofReal_mul (by positivity),
    show (-1 : ℝ) * ‖ζ‖ ^ 2 = -‖ζ‖ ^ 2 by ring,
    show (-1 : ℝ) * ‖e ζ‖ ^ 2 = -‖conj (ϑ * ζ + η)‖ ^ 2 by
      rw [show e ζ = conj (ϑ * ζ + η) from weightedCompAffineMeasurableEquiv_apply h ζ]; ring,
    mul_comm ((1 / Real.pi) * _), h.norm_weight_mul_density ζ]

/-- Function-level weighted composition conjugation
$(\mathcal{C}_{(\vartheta, \eta, \upsilon)} \psi)(\zeta) =
\upsilon e^{\eta \zeta} \overline{\psi(\overline{\vartheta \zeta + \eta})}$ on `ℂ → ℂ`. -/
def weightedCompConjFun (ϑ η υ : ℂ) (ψ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  υ * Complex.exp (η * ζ) * conj (ψ (conj (ϑ * ζ + η)))

/-- Definitional unfolding of `weightedCompConjFun`. -/
theorem weightedCompConjFun_def (ϑ η υ : ℂ) (ψ : ℂ → ℂ) :
    weightedCompConjFun ϑ η υ ψ =
      fun ζ ↦ υ * Complex.exp (η * ζ) * conj (ψ (conj (ϑ * ζ + η))) := by
  rfl

/-- Pointwise evaluation of `weightedCompConjFun`. -/
@[simp, grind =] theorem weightedCompConjFun_apply (ϑ η υ : ℂ) (ψ : ℂ → ℂ) (ζ : ℂ) :
    weightedCompConjFun ϑ η υ ψ ζ =
      υ * Complex.exp (η * ζ) * conj (ψ (conj (ϑ * ζ + η))) := by
  rfl

/-- `weightedCompConjFun ϑ η υ` preserves entire functions on `ℂ`. -/
theorem differentiable_weightedCompConjFun (ϑ η υ : ℂ) {ψ : ℂ → ℂ}
    (hψ : Differentiable ℂ ψ) :
    Differentiable ℂ (weightedCompConjFun ϑ η υ ψ) := by
  have hmirror : Differentiable ℂ (fun w : ℂ ↦ conj (ψ (conj w))) := fun w ↦
    differentiableAt_conj_conj_iff.mpr (hψ (conj w))
  have hcomp : Differentiable ℂ (fun ζ : ℂ ↦ conj (ψ (conj (ϑ * ζ + η)))) :=
    hmirror.comp (by fun_prop)
  change Differentiable ℂ (fun ζ : ℂ ↦ (υ * Complex.exp (η * ζ)) * conj (ψ (conj (ϑ * ζ + η))))
  exact (by fun_prop : Differentiable ℂ fun ζ : ℂ ↦ υ * Complex.exp (η * ζ)).mul hcomp

/-- `weightedCompConjFun ϑ η υ` is an involution whenever `IsWeightedCompConjParam ϑ η υ`. -/
theorem weightedCompConjFun_involutive {ϑ η υ : ℂ} (h : IsWeightedCompConjParam ϑ η υ)
    (ψ : ℂ → ℂ) :
    weightedCompConjFun ϑ η υ (weightedCompConjFun ϑ η υ ψ) = ψ := by
  ext ζ
  rw [weightedCompConjFun_apply, weightedCompConjFun_apply,
    map_mul (starRingEnd ℂ) (υ * Complex.exp _) (conj _), RCLike.conj_conj, ← mul_assoc,
    h.weight_involutive ζ, one_mul, h.affine_involutive ζ]

private lemma measurable_weightedCompDensity1D (η υ : ℂ) :
    Measurable (weightedCompDensity1D η υ) :=
  ENNReal.measurable_ofReal.comp
    (((continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id))).norm).pow 2).measurable

private lemma memLp_and_integral_weightedCompConjFun {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hint_f : Integrable (fun w : ℂ ↦ ‖f w‖ ^ 2) (gaussianPlanarMeasure 1)) :
    MemLp (weightedCompConjFun ϑ η υ f) 2 (gaussianPlanarMeasure 1) ∧
      (∫ ζ : ℂ, ‖weightedCompConjFun ϑ η υ f ζ‖ ^ 2 ∂gaussianPlanarMeasure 1) =
        ∫ w : ℂ, ‖f w‖ ^ 2 ∂gaussianPlanarMeasure 1 := by
  let e : ℂ ≃ᵐ ℂ := weightedCompAffineMeasurableEquiv h
  have hmp : MeasurePreserving e
      ((gaussianPlanarMeasure 1).withDensity (weightedCompDensity1D η υ))
      (gaussianPlanarMeasure 1) :=
    measurePreserving_weightedCompAffine_gaussian h
  have hd_meas : Measurable (weightedCompDensity1D η υ) := measurable_weightedCompDensity1D η υ
  have hd_lt : ∀ᵐ ζ ∂gaussianPlanarMeasure 1, weightedCompDensity1D η υ ζ < ∞ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hpt : ∀ ζ : ℂ, ‖weightedCompConjFun ϑ η υ f ζ‖ ^ 2 =
      (weightedCompDensity1D η υ ζ).toReal • ‖f (e ζ)‖ ^ 2 := fun ζ ↦ by
    dsimp only [weightedCompDensity1D]
    rw [weightedCompConjFun_apply, ENNReal.toReal_ofReal (by positivity),
      show e ζ = conj (ϑ * ζ + η) from weightedCompAffineMeasurableEquiv_apply h ζ,
      smul_eq_mul, norm_mul, RCLike.norm_conj, mul_pow]
  have hint_comp : Integrable (fun ζ : ℂ ↦ ‖f (e ζ)‖ ^ 2)
      ((gaussianPlanarMeasure 1).withDensity (weightedCompDensity1D η υ)) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_f
  have hint_smul : Integrable (fun ζ : ℂ ↦ (weightedCompDensity1D η υ ζ).toReal • ‖f (e ζ)‖ ^ 2)
      (gaussianPlanarMeasure 1) :=
    (integrable_withDensity_iff_integrable_smul' hd_meas hd_lt).mp hint_comp
  have hint : Integrable (fun ζ : ℂ ↦ ‖weightedCompConjFun ϑ η υ f ζ‖ ^ 2)
      (gaussianPlanarMeasure 1) :=
    hint_smul.congr (ae_of_all _ fun ζ ↦ (hpt ζ).symm)
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (differentiable_weightedCompConjFun ϑ η υ hf).continuous.aestronglyMeasurable).mpr
      hint, ?_⟩
  refine (integral_congr_ae (ae_of_all _ hpt)).trans ?_
  rw [← integral_withDensity_eq_integral_toReal_smul hd_meas hd_lt,
    hmp.integral_comp' (f := e) (fun w : ℂ ↦ ‖f w‖ ^ 2)]

private lemma memLp_weightedCompConjFun {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) (ψ : BargmannFockSpace 1) :
    MemLp (weightedCompConjFun ϑ η υ ψ) 2 (gaussianPlanarMeasure 1) :=
  (memLp_and_integral_weightedCompConjFun h ψ.differentiable ψ.integrable_norm_sq).1

/-- Bundled conjugate-linear isometric involution $\mathcal{C}_{(\vartheta, \eta, \upsilon)}$ on
`BargmannFockSpace 1` associated to parameters `(ϑ, η, υ)` satisfying `IsWeightedCompConjParam`. -/
def weightedCompConjugation {ϑ η υ : ℂ} (h : IsWeightedCompConjParam ϑ η υ) :
    BargmannFockSpace 1 ≃ₗᵢ⋆[ℂ] BargmannFockSpace 1 where
  toFun ψ := BargmannFockSpace.ofEntire
    (differentiable_weightedCompConjFun ϑ η υ ψ.differentiable)
    (memLp_weightedCompConjFun h ψ)
  invFun ψ := BargmannFockSpace.ofEntire
    (differentiable_weightedCompConjFun ϑ η υ ψ.differentiable)
    (memLp_weightedCompConjFun h ψ)
  map_add' φ ψ := by
    ext ζ
    simp [weightedCompConjFun_apply, mul_add]
  map_smul' c ψ := by
    ext ζ
    simp only [BargmannFockSpace.ofEntire_apply, weightedCompConjFun_apply, RKHS.coe_smul,
      Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  left_inv ψ := by
    ext ζ
    have hcoe := BargmannFockSpace.coe_ofEntire
      (differentiable_weightedCompConjFun ϑ η υ ψ.differentiable)
      (memLp_weightedCompConjFun h ψ)
    rw [BargmannFockSpace.ofEntire_apply, hcoe,
      congrFun (weightedCompConjFun_involutive h ψ) ζ]
  right_inv ψ := by
    ext ζ
    have hcoe := BargmannFockSpace.coe_ofEntire
      (differentiable_weightedCompConjFun ϑ η υ ψ.differentiable)
      (memLp_weightedCompConjFun h ψ)
    rw [BargmannFockSpace.ofEntire_apply, hcoe,
      congrFun (weightedCompConjFun_involutive h ψ) ζ]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [BargmannFockSpace.norm_sq_eq_integral, ψ.norm_sq_eq_integral]
    refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans
      (memLp_and_integral_weightedCompConjFun h ψ.differentiable ψ.integrable_norm_sq).2
    exact congrArg (fun c : ℂ ↦ ‖c‖ ^ 2)
      (BargmannFockSpace.ofEntire_apply
        (differentiable_weightedCompConjFun ϑ η υ ψ.differentiable)
        (memLp_weightedCompConjFun h ψ) z)

/-- Pointwise evaluation of `weightedCompConjugation`. -/
@[simp, grind =] theorem weightedCompConjugation_apply {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) (ψ : BargmannFockSpace 1) (ζ : ℂ) :
    weightedCompConjugation h ψ ζ =
      υ * Complex.exp (η * ζ) * conj (ψ (conj (ϑ * ζ + η))) :=
  BargmannFockSpace.ofEntire_apply
    (differentiable_weightedCompConjFun ϑ η υ ψ.differentiable)
    (memLp_weightedCompConjFun h ψ) ζ

/-- Function coercion of `weightedCompConjugation` agrees with `weightedCompConjFun`. -/
theorem coe_weightedCompConjugation {ϑ η υ : ℂ} (h : IsWeightedCompConjParam ϑ η υ)
    (ψ : BargmannFockSpace 1) :
    (weightedCompConjugation h ψ : ℂ → ℂ) = weightedCompConjFun ϑ η υ ψ :=
  funext (weightedCompConjugation_apply h ψ)

/-- `weightedCompConjugation` is an involution on `BargmannFockSpace 1`. -/
@[simp] theorem weightedCompConjugation_self_apply {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) (ψ : BargmannFockSpace 1) :
    weightedCompConjugation h (weightedCompConjugation h ψ) = ψ :=
  (weightedCompConjugation h).left_inv ψ

/-- `weightedCompConjugation` is self-inverse as a `LinearIsometryEquiv`. -/
@[simp] theorem weightedCompConjugation_symm {ϑ η υ : ℂ}
    (h : IsWeightedCompConjParam ϑ η υ) :
    (weightedCompConjugation h).symm = weightedCompConjugation h := by
  rfl

/-- `weightedCompConjugation` preserves the `BargmannFockSpace 1` norm. -/
theorem norm_weightedCompConjugation {ϑ η υ : ℂ} (h : IsWeightedCompConjParam ϑ η υ)
    (ψ : BargmannFockSpace 1) :
    ‖weightedCompConjugation h ψ‖ = ‖ψ‖ :=
  (weightedCompConjugation h).norm_map ψ

/-- Anti-unitarity of `weightedCompConjugation`:
`⟪weightedCompConjugation h φ, weightedCompConjugation h ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ`. -/
@[simp] theorem inner_weightedCompConjugation {ϑ η υ : ℂ} (h : IsWeightedCompConjParam ϑ η υ)
    (φ ψ : BargmannFockSpace 1) :
    ⟪weightedCompConjugation h φ, weightedCompConjugation h ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  conjLinearIsometryEquiv_inner_map_map (weightedCompConjugation h) φ ψ

/-- **Necessary and sufficient conditions for weighted composition conjugation on
$\mathcal{F}^2(\mathbb{C})$**: `IsWeightedCompConjParam ϑ η υ` holds if and only if
`weightedCompConjFun ϑ η υ` maps every `ψ : BargmannFockSpace 1` into `BargmannFockSpace 1`
isometrically and involutively. -/
theorem isWeightedCompConjParam_iff_isometric_involutive (ϑ η υ : ℂ) :
    IsWeightedCompConjParam ϑ η υ ↔
      ∀ ψ : BargmannFockSpace 1, ∃ φ : BargmannFockSpace 1,
        (φ : ℂ → ℂ) = weightedCompConjFun ϑ η υ ψ ∧
        ‖φ‖ = ‖ψ‖ ∧
        weightedCompConjFun ϑ η υ φ = ψ := by
  constructor
  · intro h ψ
    refine ⟨weightedCompConjugation h ψ, coe_weightedCompConjugation h ψ,
      norm_weightedCompConjugation h ψ, ?_⟩
    rw [coe_weightedCompConjugation, weightedCompConjFun_involutive h]
  · intro H
    let ψ₀ : BargmannFockSpace 1 := fockMonomial 1 0
    have hψ₀_eval : ∀ ζ : ℂ, ψ₀ ζ = 1 := fun ζ ↦ by simp [ψ₀]
    have hψ₀_norm : ‖ψ₀‖ = 1 := orthonormal_fockMonomial.1 0
    obtain ⟨φ₀, hφ₀_coe, hφ₀_norm, hφ₀_inv⟩ := H ψ₀
    have hφ₀_eval : ∀ ζ : ℂ, φ₀ ζ = υ * Complex.exp (η * ζ) := fun ζ ↦ by
      rw [congrFun hφ₀_coe ζ, weightedCompConjFun_apply, hψ₀_eval, map_one, mul_one]
    have hφ₀_eq_ker : φ₀ = υ • fockKernel 1 (conj η) := by
      ext ζ
      rw [hφ₀_eval, RKHS.coe_smul, Pi.smul_apply, fockKernel_apply, smul_eq_mul,
        RCLike.conj_conj, Complex.ofReal_one, one_mul]
    have hυ : ‖υ‖ ^ 2 * Real.exp (‖η‖ ^ 2) = 1 := by
      have hn : ‖φ₀‖ = ‖υ‖ * Real.exp (1 / 2 * ‖η‖ ^ 2) := by
        rw [hφ₀_eq_ker, norm_smul, norm_fockKernel, RCLike.norm_conj]
      rw [hψ₀_norm] at hφ₀_norm
      have hsq := congrArg (· ^ 2) (hn.symm.trans hφ₀_norm)
      simpa only [mul_pow, one_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
        show 2 * (1 / 2 * ‖η‖ ^ 2) = ‖η‖ ^ 2 by ring] using hsq
    have hη_alt : ϑ * conj η + η = 0 := by
      let c : ℂ := ϑ * conj η + η
      have hc_exp : ∀ ζ : ℂ, Complex.exp (c * ζ) = 1 := fun ζ ↦ by
        have hinvζ := congrFun hφ₀_inv ζ
        rw [hψ₀_eval, weightedCompConjFun_apply, hφ₀_eval, map_mul, ← Complex.exp_conj] at hinvζ
        simp only [map_mul, map_add, RCLike.conj_conj] at hinvζ
        have hrew : υ * Complex.exp (η * ζ) *
            (conj υ * Complex.exp (conj η * (ϑ * ζ + η))) = Complex.exp (c * ζ) := by
          calc υ * Complex.exp (η * ζ) * (conj υ * Complex.exp (conj η * (ϑ * ζ + η)))
              = (υ * conj υ) * Complex.exp ((conj η * η) + c * ζ) := by
                rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; dsimp [c]; ring
            _ = (((‖υ‖ ^ 2 * Real.exp (‖η‖ ^ 2)) : ℝ) : ℂ) * Complex.exp (c * ζ) := by
                rw [mul_comm υ, Complex.conj_mul', Complex.conj_mul', Complex.exp_add,
                  ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
                  ← Complex.ofReal_exp, ← Complex.ofReal_mul]
            _ = Complex.exp (c * ζ) := by rw [hυ, Complex.ofReal_one, one_mul]
        exact hrew.symm.trans hinvζ
      have hcc : Complex.exp ((‖c‖ ^ 2 : ℝ)) = 1 := by
        simpa only [Complex.mul_conj', Complex.ofReal_pow] using hc_exp (conj c)
      have hnorm_exp : Real.exp (‖c‖ ^ 2) = 1 := by
        have hn := congrArg (‖·‖) hcc
        rwa [Complex.norm_exp, Complex.ofReal_re, norm_one] at hn
      have hc_sq : ‖c‖ ^ 2 = 0 := by simpa using congrArg Real.log hnorm_exp
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hc_sq)
    have hη : conj ϑ * η + conj η = 0 := by
      simpa only [map_add, map_mul, RCLike.conj_conj, map_zero] using congrArg conj hη_alt
    let ψ₁ : BargmannFockSpace 1 := fockMonomial 1 1
    have hψ₁_eval : ∀ ζ : ℂ, ψ₁ ζ = ζ := fun ζ ↦ by simp [ψ₁]
    obtain ⟨φ₁, hφ₁_coe, _, hφ₁_inv⟩ := H ψ₁
    have hφ₁_eval : ∀ w : ℂ, φ₁ w = υ * Complex.exp (η * w) * (ϑ * w + η) := fun w ↦ by
      rw [congrFun hφ₁_coe w, weightedCompConjFun_apply, hψ₁_eval, RCLike.conj_conj]
    have hinv1 := congrFun hφ₁_inv 1
    rw [hψ₁_eval, weightedCompConjFun_apply, hφ₁_eval] at hinv1
    simp only [mul_one, map_mul, map_add, ← Complex.exp_conj, RCLike.conj_conj] at hinv1
    have hw1 : υ * Complex.exp η * (conj υ * Complex.exp (conj η * (ϑ + η))) = 1 := by
      calc υ * Complex.exp η * (conj υ * Complex.exp (conj η * (ϑ + η)))
          = (υ * conj υ) * Complex.exp ((ϑ * conj η + η) + conj η * η) := by
            rw [mul_mul_mul_comm, ← Complex.exp_add]; congr 2; ring
        _ = (((‖υ‖ ^ 2 * Real.exp (‖η‖ ^ 2)) : ℝ) : ℂ) := by
            rw [hη_alt, zero_add, mul_comm υ, Complex.conj_mul', Complex.conj_mul',
              ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_exp,
              ← Complex.ofReal_mul]
        _ = 1 := by rw [hυ, Complex.ofReal_one]
    have hlin1 : υ * Complex.exp η *
        (conj υ * Complex.exp (conj η * (ϑ + η)) * (conj ϑ * (ϑ + η) + conj η)) =
        conj ϑ * ϑ := by
      calc υ * Complex.exp η *
              (conj υ * Complex.exp (conj η * (ϑ + η)) * (conj ϑ * (ϑ + η) + conj η))
          = (υ * Complex.exp η * (conj υ * Complex.exp (conj η * (ϑ + η)))) *
              (conj ϑ * ϑ + (conj ϑ * η + conj η)) := by ring
        _ = conj ϑ * ϑ := by rw [hw1, hη, add_zero, one_mul]
    rw [hlin1, Complex.conj_mul', ← Complex.ofReal_pow] at hinv1
    have hϑ_sq : ‖ϑ‖ ^ 2 = 1 := by exact_mod_cast hinv1
    have hϑ : ‖ϑ‖ = 1 := by
      nlinarith [norm_nonneg ϑ]
    exact ⟨hϑ, hη, hυ⟩

/-- Every unit-modulus complex number `ϑ` (`‖ϑ‖ = 1`) yields an admissible conjugation triple
`(ϑ, 0, 1)`. -/
theorem isWeightedCompConjParam_of_norm_eq_one {ϑ : ℂ} (hϑ : ‖ϑ‖ = 1) :
    IsWeightedCompConjParam ϑ 0 1 := by
  simp [IsWeightedCompConjParam, hϑ]

/-- Admissibility of the 1D $\mathcal{PT}$ parameters `(-1, 0, 1)` (corresponding to `ϑ = -1 = -υ`,
so `υ = -(-1) = 1`, and `η = 0`). -/
theorem isWeightedCompConjParam_pt1D : IsWeightedCompConjParam (-1) 0 1 :=
  isWeightedCompConjParam_of_norm_eq_one (by simp)

/-- Admissibility of the sign-flipped 1D $\mathcal{PT}$ parameters `(-1, 0, -1)`. -/
theorem isWeightedCompConjParam_pt1D_neg_upsilon : IsWeightedCompConjParam (-1) 0 (-1) := by
  simp

/-- One-dimensional $\mathcal{PT}$ conjugation
$(\mathcal{PT}\psi)(\zeta) = \overline{\psi(-\overline{\zeta})}$ on `BargmannFockSpace 1`
(`ϑ = -1, η = 0, υ = 1`). -/
def ptConjugation1D : BargmannFockSpace 1 ≃ₗᵢ⋆[ℂ] BargmannFockSpace 1 :=
  weightedCompConjugation isWeightedCompConjParam_pt1D

/-- Definitional equation for `ptConjugation1D`. -/
theorem ptConjugation1D_def :
    ptConjugation1D = weightedCompConjugation isWeightedCompConjParam_pt1D := by
  rfl

/-- Pointwise evaluation of `ptConjugation1D`. -/
@[simp, grind =] theorem ptConjugation1D_apply (ψ : BargmannFockSpace 1) (ζ : ℂ) :
    ptConjugation1D ψ ζ = conj (ψ (conj (-ζ))) := by
  simp [ptConjugation1D_def]

/-- `ptConjugation1D` is an involution on `BargmannFockSpace 1`. -/
@[simp] theorem ptConjugation1D_self_apply (ψ : BargmannFockSpace 1) :
    ptConjugation1D (ptConjugation1D ψ) = ψ :=
  weightedCompConjugation_self_apply _ ψ

/-- `ptConjugation1D` is self-inverse. -/
@[simp] theorem ptConjugation1D_symm : ptConjugation1D.symm = ptConjugation1D := by
  rfl

/-- Anti-unitarity of `ptConjugation1D`. -/
@[simp] theorem inner_ptConjugation1D (φ ψ : BargmannFockSpace 1) :
    ⟪ptConjugation1D φ, ptConjugation1D ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  inner_weightedCompConjugation _ φ ψ

/-- Admissibility of the 1D time-reversal parameters `(1, 0, 1)`. -/
theorem isWeightedCompConjParam_timeReversal1D : IsWeightedCompConjParam 1 0 1 :=
  isWeightedCompConjParam_of_norm_eq_one (by simp)

/-- One-dimensional time-reversal conjugation
$(\mathcal{T}\psi)(\zeta) = \overline{\psi(\overline{\zeta})}$ on `BargmannFockSpace 1`
(`ϑ = 1, η = 0, υ = 1`). -/
def timeReversalConjugation1D : BargmannFockSpace 1 ≃ₗᵢ⋆[ℂ] BargmannFockSpace 1 :=
  weightedCompConjugation isWeightedCompConjParam_timeReversal1D

/-- Definitional equation for `timeReversalConjugation1D`. -/
theorem timeReversalConjugation1D_def :
    timeReversalConjugation1D = weightedCompConjugation isWeightedCompConjParam_timeReversal1D := by
  rfl

/-- Pointwise evaluation of `timeReversalConjugation1D`. -/
@[simp, grind =] theorem timeReversalConjugation1D_apply (ψ : BargmannFockSpace 1) (ζ : ℂ) :
    timeReversalConjugation1D ψ ζ = conj (ψ (conj ζ)) := by
  simp [timeReversalConjugation1D_def]

/-- `timeReversalConjugation1D` is an involution on `BargmannFockSpace 1`. -/
@[simp] theorem timeReversalConjugation1D_self_apply (ψ : BargmannFockSpace 1) :
    timeReversalConjugation1D (timeReversalConjugation1D ψ) = ψ :=
  weightedCompConjugation_self_apply _ ψ

/-- `timeReversalConjugation1D` is self-inverse. -/
@[simp] theorem timeReversalConjugation1D_symm :
    timeReversalConjugation1D.symm = timeReversalConjugation1D := by
  rfl

/-- Anti-unitarity of `timeReversalConjugation1D`. -/
@[simp] theorem inner_timeReversalConjugation1D (φ ψ : BargmannFockSpace 1) :
    ⟪timeReversalConjugation1D φ, timeReversalConjugation1D ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  inner_weightedCompConjugation _ φ ψ

/-- Non-trivial shifted conjugation parameter witness `(1, I, exp (-1 / 2))` with `η = I ≠ 0`. -/
theorem isWeightedCompConjParam_one_I_exp :
    IsWeightedCompConjParam 1 I (Real.exp (-1 / 2)) := by
  refine ⟨by simp, by simp, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), norm_I, one_pow,
    ← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_add]
  norm_num

/-! ### 2. Multivariate Weighted Composition, Partial $\mathcal{PT}$, and Global $\mathcal{PT}$ -/

/-- Function-level multivariate weighted composition conjugation
$(\mathcal{C}_{(\vartheta_j, \eta_j, \upsilon_j)} \psi)(\zeta) =
(\prod_{j=1}^n \upsilon_j e^{\eta_j \zeta_j})
\overline{\psi(\overline{\vartheta_1 \zeta_1 + \eta_1}, \dots,
\overline{\vartheta_n \zeta_n + \eta_n})}$ on `(Fin n → ℂ) → ℂ`. -/
def multiWeightedCompConjFun {n : ℕ} (ϑ η υ : Fin n → ℂ)
    (ψ : (Fin n → ℂ) → ℂ) (ζ : Fin n → ℂ) : ℂ :=
  (∏ j : Fin n, υ j * Complex.exp (η j * ζ j)) * conj (ψ fun j ↦ conj (ϑ j * ζ j + η j))

/-- Definitional unfolding of `multiWeightedCompConjFun`. -/
theorem multiWeightedCompConjFun_def {n : ℕ} (ϑ η υ : Fin n → ℂ) (ψ : (Fin n → ℂ) → ℂ) :
    multiWeightedCompConjFun ϑ η υ ψ =
      fun ζ ↦ (∏ j : Fin n, υ j * Complex.exp (η j * ζ j)) *
        conj (ψ fun j ↦ conj (ϑ j * ζ j + η j)) := by
  rfl

/-- Pointwise evaluation of `multiWeightedCompConjFun`. -/
@[simp, grind =] theorem multiWeightedCompConjFun_apply {n : ℕ} (ϑ η υ : Fin n → ℂ)
    (ψ : (Fin n → ℂ) → ℂ) (ζ : Fin n → ℂ) :
    multiWeightedCompConjFun ϑ η υ ψ ζ =
      (∏ j : Fin n, υ j * Complex.exp (η j * ζ j)) *
        conj (ψ fun j ↦ conj (ϑ j * ζ j + η j)) := by
  rfl

/-- `multiWeightedCompConjFun ϑ η υ` preserves entire functions on `Fin n → ℂ`. -/
theorem differentiable_multiWeightedCompConjFun {n : ℕ} (ϑ η υ : Fin n → ℂ)
    {ψ : (Fin n → ℂ) → ℂ} (hψ : Differentiable ℂ ψ) :
    Differentiable ℂ (multiWeightedCompConjFun ϑ η υ ψ) := by
  have hmirror : Differentiable ℂ (star ∘ ψ ∘ star) := fun w ↦ by
    simpa [star_star] using (hψ (star w)).star_star
  have haff : Differentiable ℂ (fun ζ : Fin n → ℂ ↦ fun j : Fin n ↦ ϑ j * ζ j + η j) :=
    differentiable_pi.mpr fun j ↦ ((differentiable_apply j).const_mul (ϑ j)).add_const (η j)
  have hcomp : Differentiable ℂ (fun ζ : Fin n → ℂ ↦ conj (ψ fun j ↦ conj (ϑ j * ζ j + η j))) :=
    hmirror.comp haff
  exact (by fun_prop :
    Differentiable ℂ fun ζ : Fin n → ℂ ↦ ∏ j : Fin n, υ j * Complex.exp (η j * ζ j)).mul hcomp

/-- `multiWeightedCompConjFun ϑ η υ` is an involution whenever
`∀ j, IsWeightedCompConjParam (ϑ j) (η j) (υ j)`. -/
theorem multiWeightedCompConjFun_involutive {n : ℕ} {ϑ η υ : Fin n → ℂ}
    (h : ∀ j, IsWeightedCompConjParam (ϑ j) (η j) (υ j)) (ψ : (Fin n → ℂ) → ℂ) :
    multiWeightedCompConjFun ϑ η υ (multiWeightedCompConjFun ϑ η υ ψ) = ψ := by
  ext ζ
  rw [multiWeightedCompConjFun_apply, multiWeightedCompConjFun_apply,
    map_mul (starRingEnd ℂ) (∏ j : Fin n, _) (conj _), RCLike.conj_conj, ← mul_assoc, map_prod,
    ← Finset.prod_mul_distrib]
  have hprod : (∏ x : Fin n, υ x * Complex.exp (η x * ζ x) *
      conj (υ x * Complex.exp (η x * conj (ϑ x * ζ x + η x)))) = 1 :=
    Finset.prod_eq_one fun j _ ↦ (h j).weight_involutive (ζ j)
  have harg : (fun j : Fin n ↦ conj (ϑ j * conj (ϑ j * ζ j + η j) + η j)) = ζ :=
    funext fun j ↦ (h j).affine_involutive (ζ j)
  rw [hprod, one_mul, harg]

private lemma lintegral_fin_prod_eq_prod :
    ∀ {n : ℕ} {μ : Fin n → Measure ℂ} [∀ i, SigmaFinite (μ i)]
      {f : Fin n → ℂ → ℝ≥0∞}, (∀ i, Measurable (f i)) →
      (∫⁻ x : Fin n → ℂ, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ z, f i z ∂μ i
  | 0, _, _, _, _ => by simp
  | n + 1, μ, _, f, hf => by
      rw [← ((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb
        (MeasurableEquiv.measurableEmbedding _)]
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
        Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      simp only [Fin.zero_succAbove]
      rw [lintegral_prod_mul (hf 0).aemeasurable
        (by fun_prop : Measurable fun y : Fin n → ℂ ↦ ∏ x : Fin n, f x.succ (y x)).aemeasurable,
        lintegral_fin_prod_eq_prod (fun j ↦ hf j.succ)]

private lemma pi_withDensity_eq_withDensity_prod {n : ℕ} (η υ : Fin n → ℂ)
    (hparam : ∀ j, ∃ ϑj : ℂ, IsWeightedCompConjParam ϑj (η j) (υ j)) :
    Measure.pi (fun j : Fin n ↦
        (gaussianPlanarMeasure 1).withDensity (weightedCompDensity1D (η j) (υ j))) =
      (gaussianPiMeasure 1 n).withDensity
        (fun ζ : Fin n → ℂ ↦ ∏ j : Fin n, weightedCompDensity1D (η j) (υ j) (ζ j)) := by
  let ν : Fin n → Measure ℂ :=
    fun j ↦ (gaussianPlanarMeasure 1).withDensity (weightedCompDensity1D (η j) (υ j))
  have _ : ∀ j : Fin n, IsProbabilityMeasure (ν j) := fun j ↦ by
    obtain ⟨ϑj, hj⟩ := hparam j
    refine ⟨?_⟩
    have hmp := measurePreserving_weightedCompAffine_gaussian hj
    have huniv : (weightedCompAffineMeasurableEquiv hj) ⁻¹' Set.univ = Set.univ := rfl
    dsimp only [ν]
    rw [← huniv, hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet,
      gaussianPlanarMeasure_univ zero_lt_one]
  change Measure.pi ν = _
  refine Measure.pi_eq fun s hs ↦ ?_
  have hind_meas : ∀ j : Fin n,
      Measurable (Set.indicator (s j) (weightedCompDensity1D (η j) (υ j))) :=
    fun j ↦ (measurable_weightedCompDensity1D (η j) (υ j)).indicator (hs j)
  have hprod_eq : ∀ j : Fin n,
      ν j (s j) = ∫⁻ z, Set.indicator (s j) (weightedCompDensity1D (η j) (υ j)) z
        ∂gaussianPlanarMeasure 1 := fun j ↦ by
    simp only [ν, withDensity_apply _ (hs j), lintegral_indicator (hs j)]
  simp_rw [hprod_eq]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), gaussianPiMeasure_def,
    ← lintegral_fin_prod_eq_prod hind_meas, ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  refine lintegral_congr fun ζ ↦ ?_
  by_cases hζ : ζ ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hζ]
    exact Finset.prod_congr rfl fun j _ ↦ (Set.indicator_of_mem (hζ j trivial) _).symm
  · rw [Set.indicator_of_notMem hζ]
    obtain ⟨j, _, hj⟩ : ∃ j ∈ Finset.univ, ζ j ∉ s j := by
      simpa [Set.mem_univ_pi] using hζ
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm

private lemma memLp_and_norm_sq_multiWeightedCompConjFun {n : ℕ} {ϑ η υ : Fin n → ℂ}
    (h : ∀ j, IsWeightedCompConjParam (ϑ j) (η j) (υ j)) (ψ : MultiBargmannFockSpace 1 n) :
    MemLp (multiWeightedCompConjFun ϑ η υ ψ) 2 (gaussianPiMeasure 1 n) ∧
      (∫ ζ : Fin n → ℂ, ‖multiWeightedCompConjFun ϑ η υ ψ ζ‖ ^ 2 ∂gaussianPiMeasure 1 n) =
        ‖ψ‖ ^ 2 := by
  let E : (Fin n → ℂ) ≃ᵐ (Fin n → ℂ) :=
    MeasurableEquiv.piCongrRight fun j ↦ weightedCompAffineMeasurableEquiv (h j)
  let W : (Fin n → ℂ) → ℝ≥0∞ :=
    fun ζ ↦ ∏ j : Fin n, weightedCompDensity1D (η j) (υ j) (ζ j)
  have hW_meas : Measurable W :=
    Finset.measurable_prod _ fun j _ ↦
      (measurable_weightedCompDensity1D (η j) (υ j)).comp (continuous_apply j).measurable
  have hW_lt : ∀ᵐ ζ ∂gaussianPiMeasure 1 n, W ζ < ∞ :=
    ae_of_all _ fun ζ ↦ ENNReal.prod_lt_top fun j _ ↦ ENNReal.ofReal_lt_top
  have hpi_eq : Measure.pi (fun j : Fin n ↦
      (gaussianPlanarMeasure 1).withDensity (weightedCompDensity1D (η j) (υ j))) =
      (gaussianPiMeasure 1 n).withDensity W :=
    pi_withDensity_eq_withDensity_prod η υ (fun j ↦ ⟨ϑ j, h j⟩)
  have hmp : MeasurePreserving E ((gaussianPiMeasure 1 n).withDensity W)
      (gaussianPiMeasure 1 n) := by
    rw [← hpi_eq, gaussianPiMeasure_def]
    exact measurePreserving_pi _ _ fun j ↦ measurePreserving_weightedCompAffine_gaussian (h j)
  have hpt : ∀ ζ : Fin n → ℂ, ‖multiWeightedCompConjFun ϑ η υ ψ ζ‖ ^ 2 =
      (W ζ).toReal • ‖ψ (E ζ)‖ ^ 2 := fun ζ ↦ by
    have hE : E ζ = fun j ↦ conj (ϑ j * ζ j + η j) :=
      funext fun j ↦ weightedCompAffineMeasurableEquiv_apply (h j) (ζ j)
    have hW_real : (W ζ).toReal = ‖∏ j : Fin n, υ j * Complex.exp (η j * ζ j)‖ ^ 2 := by
      dsimp only [W, weightedCompDensity1D]
      rw [ENNReal.toReal_prod, norm_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ ↦ ENNReal.toReal_ofReal (by positivity)
    rw [multiWeightedCompConjFun_apply, norm_mul, RCLike.norm_conj, mul_pow, hW_real, hE,
      smul_eq_mul]
  have hint_comp : Integrable (fun ζ : Fin n → ℂ ↦ ‖ψ (E ζ)‖ ^ 2)
      ((gaussianPiMeasure 1 n).withDensity W) :=
    (hmp.integrable_comp_emb E.measurableEmbedding).mpr ψ.integrable_norm_sq
  have hint : Integrable (fun ζ : Fin n → ℂ ↦ ‖multiWeightedCompConjFun ϑ η υ ψ ζ‖ ^ 2)
      (gaussianPiMeasure 1 n) := by
    simp_rw [hpt]
    exact (integrable_withDensity_iff_integrable_smul' hW_meas hW_lt).mp hint_comp
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (differentiable_multiWeightedCompConjFun ϑ η υ
      ψ.differentiable).continuous.aestronglyMeasurable).mpr hint, ?_⟩
  simp_rw [hpt]
  rw [← integral_withDensity_eq_integral_toReal_smul hW_meas hW_lt,
    hmp.integral_comp' (g := fun w : Fin n → ℂ ↦ ‖ψ w‖ ^ 2), ← ψ.norm_sq_eq_integral]

/-- Multivariate weighted composition conjugation
$\mathcal{C}_{(\vartheta_j, \eta_j, \upsilon_j)}$ on `MultiBargmannFockSpace 1 n`. -/
def multiWeightedCompConjugation {n : ℕ} {ϑ η υ : Fin n → ℂ}
    (h : ∀ j, IsWeightedCompConjParam (ϑ j) (η j) (υ j)) :
    MultiBargmannFockSpace 1 n ≃ₗᵢ⋆[ℂ] MultiBargmannFockSpace 1 n where
  toFun ψ := MultiBargmannFockSpace.ofEntire
    (differentiable_multiWeightedCompConjFun ϑ η υ ψ.differentiable)
    (memLp_and_norm_sq_multiWeightedCompConjFun h ψ).1
  invFun ψ := MultiBargmannFockSpace.ofEntire
    (differentiable_multiWeightedCompConjFun ϑ η υ ψ.differentiable)
    (memLp_and_norm_sq_multiWeightedCompConjFun h ψ).1
  map_add' φ ψ := by
    ext ζ
    rw [MultiBargmannFockSpace.add_apply, MultiBargmannFockSpace.ofEntire_apply,
      MultiBargmannFockSpace.ofEntire_apply, MultiBargmannFockSpace.ofEntire_apply,
      multiWeightedCompConjFun_apply, multiWeightedCompConjFun_apply,
      multiWeightedCompConjFun_apply, MultiBargmannFockSpace.add_apply, map_add, mul_add]
  map_smul' c ψ := by
    ext ζ
    rw [MultiBargmannFockSpace.smul_apply, MultiBargmannFockSpace.ofEntire_apply,
      MultiBargmannFockSpace.ofEntire_apply, multiWeightedCompConjFun_apply,
      multiWeightedCompConjFun_apply, MultiBargmannFockSpace.smul_apply, map_mul]
    ring
  left_inv ψ := by
    ext ζ
    have hcoe := MultiBargmannFockSpace.coe_ofEntire
      (differentiable_multiWeightedCompConjFun ϑ η υ ψ.differentiable)
      (memLp_and_norm_sq_multiWeightedCompConjFun h ψ).1
    rw [MultiBargmannFockSpace.ofEntire_apply, hcoe,
      congrFun (multiWeightedCompConjFun_involutive h ψ) ζ]
  right_inv ψ := by
    ext ζ
    have hcoe := MultiBargmannFockSpace.coe_ofEntire
      (differentiable_multiWeightedCompConjFun ϑ η υ ψ.differentiable)
      (memLp_and_norm_sq_multiWeightedCompConjFun h ψ).1
    rw [MultiBargmannFockSpace.ofEntire_apply, hcoe,
      congrFun (multiWeightedCompConjFun_involutive h ψ) ζ]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [MultiBargmannFockSpace.norm_sq_eq_integral]
    refine (integral_congr_ae (ae_of_all _ fun z ↦ ?_)).trans
      (memLp_and_norm_sq_multiWeightedCompConjFun h ψ).2
    exact congrArg (fun c : ℂ ↦ ‖c‖ ^ 2)
      (MultiBargmannFockSpace.ofEntire_apply
        (differentiable_multiWeightedCompConjFun ϑ η υ ψ.differentiable)
        (memLp_and_norm_sq_multiWeightedCompConjFun h ψ).1 z)

/-- Pointwise evaluation of `multiWeightedCompConjugation`. -/
@[simp, grind =] theorem multiWeightedCompConjugation_apply {n : ℕ} {ϑ η υ : Fin n → ℂ}
    (h : ∀ j, IsWeightedCompConjParam (ϑ j) (η j) (υ j))
    (ψ : MultiBargmannFockSpace 1 n) (ζ : Fin n → ℂ) :
    multiWeightedCompConjugation h ψ ζ =
      (∏ j, υ j * Complex.exp (η j * ζ j)) * conj (ψ fun j ↦ conj (ϑ j * ζ j + η j)) :=
  MultiBargmannFockSpace.ofEntire_apply
    (differentiable_multiWeightedCompConjFun ϑ η υ ψ.differentiable)
    (memLp_and_norm_sq_multiWeightedCompConjFun h ψ).1 ζ

/-- Function coercion of `multiWeightedCompConjugation` agrees with
`multiWeightedCompConjFun`. -/
theorem coe_multiWeightedCompConjugation {n : ℕ} {ϑ η υ : Fin n → ℂ}
    (h : ∀ j, IsWeightedCompConjParam (ϑ j) (η j) (υ j))
    (ψ : MultiBargmannFockSpace 1 n) :
    (multiWeightedCompConjugation h ψ : (Fin n → ℂ) → ℂ) =
      multiWeightedCompConjFun ϑ η υ ψ :=
  funext (multiWeightedCompConjugation_apply h ψ)

/-- `multiWeightedCompConjugation` is an involution on `MultiBargmannFockSpace 1 n`. -/
@[simp] theorem multiWeightedCompConjugation_self_apply {n : ℕ} {ϑ η υ : Fin n → ℂ}
    (h : ∀ j, IsWeightedCompConjParam (ϑ j) (η j) (υ j))
    (ψ : MultiBargmannFockSpace 1 n) :
    multiWeightedCompConjugation h (multiWeightedCompConjugation h ψ) = ψ :=
  (multiWeightedCompConjugation h).left_inv ψ

/-- `multiWeightedCompConjugation` is self-inverse as a `LinearIsometryEquiv`. -/
@[simp] theorem multiWeightedCompConjugation_symm {n : ℕ} {ϑ η υ : Fin n → ℂ}
    (h : ∀ j, IsWeightedCompConjParam (ϑ j) (η j) (υ j)) :
    (multiWeightedCompConjugation h).symm = multiWeightedCompConjugation h := by
  rfl

/-- Anti-unitarity of `multiWeightedCompConjugation`:
`⟪multiWeightedCompConjugation h φ, multiWeightedCompConjugation h ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ`. -/
@[simp] theorem inner_multiWeightedCompConjugation {n : ℕ} {ϑ η υ : Fin n → ℂ}
    (h : ∀ j, IsWeightedCompConjParam (ϑ j) (η j) (υ j))
    (φ ψ : MultiBargmannFockSpace 1 n) :
    ⟪multiWeightedCompConjugation h φ, multiWeightedCompConjugation h ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  conjLinearIsometryEquiv_inner_map_map (multiWeightedCompConjugation h) φ ψ

/-- Function-level multivariate unit-modulus composition conjugation
$(\mathcal{C}_{(\vartheta_j, 0, 1)}\psi)(\zeta) =
\overline{\psi(\overline{\vartheta_1 \zeta_1}, \dots, \overline{\vartheta_n \zeta_n})}$ on
`(Fin n → ℂ) → ℂ`. -/
def multiUnitConjFun {n : ℕ} (ϑ : Fin n → ℂ) (ψ : (Fin n → ℂ) → ℂ) (ζ : Fin n → ℂ) : ℂ :=
  conj (ψ fun j ↦ conj (ϑ j * ζ j))

/-- Definitional unfolding of `multiUnitConjFun`. -/
theorem multiUnitConjFun_def {n : ℕ} (ϑ : Fin n → ℂ) (ψ : (Fin n → ℂ) → ℂ) :
    multiUnitConjFun ϑ ψ = fun ζ ↦ conj (ψ fun j ↦ conj (ϑ j * ζ j)) := by
  rfl

/-- Pointwise evaluation of `multiUnitConjFun`. -/
@[simp, grind =] theorem multiUnitConjFun_apply {n : ℕ} (ϑ : Fin n → ℂ) (ψ : (Fin n → ℂ) → ℂ)
    (ζ : Fin n → ℂ) :
    multiUnitConjFun ϑ ψ ζ = conj (ψ fun j ↦ conj (ϑ j * ζ j)) := by
  rfl

private lemma multiUnitConjFun_eq_multiWeightedCompConjFun {n : ℕ} (ϑ : Fin n → ℂ)
    (ψ : (Fin n → ℂ) → ℂ) :
    multiUnitConjFun ϑ ψ = multiWeightedCompConjFun ϑ 0 (fun _ ↦ 1) ψ := by
  ext ζ; simp [multiUnitConjFun_apply, multiWeightedCompConjFun_apply]

/-- `multiUnitConjFun ϑ` preserves entire functions on `Fin n → ℂ`. -/
theorem differentiable_multiUnitConjFun {n : ℕ} (ϑ : Fin n → ℂ) {ψ : (Fin n → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    Differentiable ℂ (multiUnitConjFun ϑ ψ) := by
  rw [multiUnitConjFun_eq_multiWeightedCompConjFun]
  exact differentiable_multiWeightedCompConjFun _ _ _ hψ

/-- `multiUnitConjFun ϑ` is an involution whenever `∀ j, ‖ϑ j‖ = 1`. -/
theorem multiUnitConjFun_involutive {n : ℕ} {ϑ : Fin n → ℂ} (hϑ : ∀ j, ‖ϑ j‖ = 1)
    (ψ : (Fin n → ℂ) → ℂ) :
    multiUnitConjFun ϑ (multiUnitConjFun ϑ ψ) = ψ := by
  simp_rw [multiUnitConjFun_eq_multiWeightedCompConjFun]
  exact multiWeightedCompConjFun_involutive
    (fun j ↦ isWeightedCompConjParam_of_norm_eq_one (hϑ j)) ψ

/-- Multivariate unit-modulus composition conjugation
$(\mathcal{C}_{(\vartheta_j, 0, 1)}\psi)(\zeta) =
\overline{\psi(\overline{\vartheta_1 \zeta_1}, \dots, \overline{\vartheta_n \zeta_n})}$ on
`MultiBargmannFockSpace 1 n`. -/
def multiUnitConjugation {n : ℕ} {ϑ : Fin n → ℂ} (hϑ : ∀ j, ‖ϑ j‖ = 1) :
    MultiBargmannFockSpace 1 n ≃ₗᵢ⋆[ℂ] MultiBargmannFockSpace 1 n :=
  multiWeightedCompConjugation (η := 0) (υ := fun _ ↦ 1)
    (fun j ↦ isWeightedCompConjParam_of_norm_eq_one (hϑ j))

/-- Definitional equation for `multiUnitConjugation`. -/
theorem multiUnitConjugation_def {n : ℕ} {ϑ : Fin n → ℂ} (hϑ : ∀ j, ‖ϑ j‖ = 1) :
    multiUnitConjugation hϑ =
      multiWeightedCompConjugation (η := 0) (υ := fun _ ↦ 1)
        (fun j ↦ isWeightedCompConjParam_of_norm_eq_one (hϑ j)) := by
  rfl

/-- Pointwise evaluation of `multiUnitConjugation`. -/
@[simp, grind =] theorem multiUnitConjugation_apply {n : ℕ} {ϑ : Fin n → ℂ}
    (hϑ : ∀ j, ‖ϑ j‖ = 1) (ψ : MultiBargmannFockSpace 1 n) (ζ : Fin n → ℂ) :
    multiUnitConjugation hϑ ψ ζ = conj (ψ fun j ↦ conj (ϑ j * ζ j)) := by
  simp [multiUnitConjugation_def]

/-- Function coercion of `multiUnitConjugation` agrees with `multiUnitConjFun`. -/
theorem coe_multiUnitConjugation {n : ℕ} {ϑ : Fin n → ℂ} (hϑ : ∀ j, ‖ϑ j‖ = 1)
    (ψ : MultiBargmannFockSpace 1 n) :
    (multiUnitConjugation hϑ ψ : (Fin n → ℂ) → ℂ) = multiUnitConjFun ϑ ψ :=
  funext (multiUnitConjugation_apply hϑ ψ)

/-- `multiUnitConjugation` is an involution on `MultiBargmannFockSpace 1 n`. -/
@[simp] theorem multiUnitConjugation_self_apply {n : ℕ} {ϑ : Fin n → ℂ}
    (hϑ : ∀ j, ‖ϑ j‖ = 1) (ψ : MultiBargmannFockSpace 1 n) :
    multiUnitConjugation hϑ (multiUnitConjugation hϑ ψ) = ψ :=
  multiWeightedCompConjugation_self_apply _ ψ

/-- `multiUnitConjugation` is self-inverse. -/
@[simp] theorem multiUnitConjugation_symm {n : ℕ} {ϑ : Fin n → ℂ} (hϑ : ∀ j, ‖ϑ j‖ = 1) :
    (multiUnitConjugation hϑ).symm = multiUnitConjugation hϑ := by
  rfl

/-- Anti-unitarity of `multiUnitConjugation`. -/
@[simp] theorem inner_multiUnitConjugation {n : ℕ} {ϑ : Fin n → ℂ} (hϑ : ∀ j, ‖ϑ j‖ = 1)
    (φ ψ : MultiBargmannFockSpace 1 n) :
    ⟪multiUnitConjugation hϑ φ, multiUnitConjugation hϑ ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  inner_multiWeightedCompConjugation _ φ ψ

/-- Action of `multiUnitConjugation` on derivative reproducing kernels
`fockDerivKernel n m ζ`. -/
theorem multiUnitConjugation_fockDerivKernel {n : ℕ} {ϑ : Fin n → ℂ} (hϑ : ∀ j, ‖ϑ j‖ = 1)
    (m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    multiUnitConjugation hϑ (fockDerivKernel n m ζ) =
      (∏ j : Fin n, ϑ j ^ m j) • fockDerivKernel n m (fun j ↦ conj (ϑ j * ζ j)) := by
  ext u
  rw [multiUnitConjugation_apply, fockDerivKernel_apply, MultiBargmannFockSpace.smul_apply,
    fockDerivKernel_apply, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [map_mul, map_pow, ← Complex.exp_conj, RCLike.conj_conj, mul_pow]
  have hexp : Complex.exp ((ϑ j * u j) * ζ j) = Complex.exp (u j * (ϑ j * ζ j)) := by
    congr 1; ring
  rw [hexp]; ring

private lemma norm_update_one_neg_one (n : ℕ) (j k : Fin n) :
    ‖Function.update (1 : Fin n → ℂ) j (-1) k‖ = 1 := by
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [Function.update_of_ne hkj]

/-- Function-level $j$-th partial $\mathcal{PT}$ ($\partial_{\mathcal{PT}}$) conjugation
operator $\mathcal{C}_n^{(j)}$ on `(Fin n → ℂ) → ℂ`. -/
def partialPTConjFun (n : ℕ) (j : Fin n) (ψ : (Fin n → ℂ) → ℂ) (ζ : Fin n → ℂ) : ℂ :=
  multiUnitConjFun (Function.update 1 j (-1)) ψ ζ

/-- Definitional unfolding of `partialPTConjFun`. -/
theorem partialPTConjFun_def (n : ℕ) (j : Fin n) (ψ : (Fin n → ℂ) → ℂ) :
    partialPTConjFun n j ψ = multiUnitConjFun (Function.update 1 j (-1)) ψ := by
  rfl

/-- Pointwise evaluation of `partialPTConjFun`: negates only the $j$-th coordinate before
coordinatewise conjugation. -/
@[simp, grind =] theorem partialPTConjFun_apply (n : ℕ) (j : Fin n)
    (ψ : (Fin n → ℂ) → ℂ) (ζ : Fin n → ℂ) :
    partialPTConjFun n j ψ ζ =
      conj (ψ (Function.update (fun k ↦ conj (ζ k)) j (conj (-ζ j)))) := by
  rw [partialPTConjFun_def, multiUnitConjFun_apply]
  congr 2; ext k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [Function.update_of_ne hkj]

/-- `partialPTConjFun n j` preserves entire functions on `Fin n → ℂ`. -/
theorem differentiable_partialPTConjFun (n : ℕ) (j : Fin n) {ψ : (Fin n → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    Differentiable ℂ (partialPTConjFun n j ψ) := by
  rw [partialPTConjFun_def]
  exact differentiable_multiUnitConjFun _ hψ

/-- `partialPTConjFun n j` is an involution on `(Fin n → ℂ) → ℂ`. -/
theorem partialPTConjFun_involutive (n : ℕ) (j : Fin n) (ψ : (Fin n → ℂ) → ℂ) :
    partialPTConjFun n j (partialPTConjFun n j ψ) = ψ := by
  rw [partialPTConjFun_def]
  exact multiUnitConjFun_involutive (norm_update_one_neg_one n j) ψ

/-- The $j$-th partial $\mathcal{PT}$ ($\partial_{\mathcal{PT}}$) conjugation operator
$\mathcal{C}_n^{(j)}$ on `MultiBargmannFockSpace 1 n`, defined by setting $\vartheta_j = -1$ and
$\vartheta_k = 1$ for $k \neq j$ in `multiUnitConjugation`. -/
def partialPTConjugation (n : ℕ) (j : Fin n) :
    MultiBargmannFockSpace 1 n ≃ₗᵢ⋆[ℂ] MultiBargmannFockSpace 1 n :=
  multiUnitConjugation (ϑ := Function.update 1 j (-1)) (norm_update_one_neg_one n j)

/-- Definitional equation for `partialPTConjugation`. -/
theorem partialPTConjugation_def (n : ℕ) (j : Fin n) :
    partialPTConjugation n j =
      multiUnitConjugation (ϑ := Function.update 1 j (-1))
        (fun k ↦ by by_cases hkj : k = j <;> simp [hkj]) := by
  rfl

/-- Pointwise evaluation of `partialPTConjugation`: negates only the $j$-th coordinate
before coordinatewise conjugation. -/
@[simp, grind =] theorem partialPTConjugation_apply (n : ℕ) (j : Fin n)
    (ψ : MultiBargmannFockSpace 1 n) (ζ : Fin n → ℂ) :
    partialPTConjugation n j ψ ζ =
      conj (ψ (Function.update (fun k ↦ conj (ζ k)) j (conj (-ζ j)))) := by
  rw [partialPTConjugation_def, multiUnitConjugation_apply]
  congr 2; ext k
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [Function.update_of_ne hkj]

/-- Function coercion of `partialPTConjugation` agrees with `partialPTConjFun`. -/
theorem coe_partialPTConjugation (n : ℕ) (j : Fin n) (ψ : MultiBargmannFockSpace 1 n) :
    (partialPTConjugation n j ψ : (Fin n → ℂ) → ℂ) = partialPTConjFun n j ψ :=
  funext fun ζ ↦ by rw [partialPTConjugation_apply, partialPTConjFun_apply]

/-- `partialPTConjugation` is an involution on `MultiBargmannFockSpace 1 n`. -/
@[simp] theorem partialPTConjugation_self_apply (n : ℕ) (j : Fin n)
    (ψ : MultiBargmannFockSpace 1 n) :
    partialPTConjugation n j (partialPTConjugation n j ψ) = ψ :=
  multiUnitConjugation_self_apply _ ψ

/-- `partialPTConjugation` is self-inverse. -/
@[simp] theorem partialPTConjugation_symm (n : ℕ) (j : Fin n) :
    (partialPTConjugation n j).symm = partialPTConjugation n j := by
  rfl

/-- Anti-unitarity of `partialPTConjugation`. -/
@[simp] theorem inner_partialPTConjugation (n : ℕ) (j : Fin n)
    (φ ψ : MultiBargmannFockSpace 1 n) :
    ⟪partialPTConjugation n j φ, partialPTConjugation n j ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  inner_multiUnitConjugation _ φ ψ

/-- Action of `partialPTConjugation` on derivative reproducing kernels. -/
theorem partialPTConjugation_fockDerivKernel (n : ℕ) (j : Fin n) (m : Fin n → ℕ)
    (ζ : Fin n → ℂ) :
    partialPTConjugation n j (fockDerivKernel n m ζ) =
      ((-1 : ℂ) ^ m j) •
        fockDerivKernel n m (Function.update (fun k ↦ conj (ζ k)) j (conj (-ζ j))) := by
  rw [partialPTConjugation_def, multiUnitConjugation_fockDerivKernel]
  have hprod : (∏ k : Fin n, Function.update (1 : Fin n → ℂ) j (-1) k ^ m k) = (-1 : ℂ) ^ m j := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro k _ hkj; simp [Function.update_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have harg : (fun k : Fin n ↦ conj (Function.update (1 : Fin n → ℂ) j (-1) k * ζ k)) =
      Function.update (fun k ↦ conj (ζ k)) j (conj (-ζ j)) := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [Function.update_of_ne hkj]
  rw [hprod, harg]

/-- Function-level global $\mathcal{PT}$ conjugation operator $\mathcal{C}_n$ on
`(Fin n → ℂ) → ℂ`, defined via `multiUnitConjFun` with $\vartheta_k = -1$ for all $k$. -/
def globalPTConjFun (n : ℕ) (ψ : (Fin n → ℂ) → ℂ) (ζ : Fin n → ℂ) : ℂ :=
  multiUnitConjFun (fun _ ↦ -1) ψ ζ

/-- Definitional unfolding of `globalPTConjFun`. -/
theorem globalPTConjFun_def (n : ℕ) (ψ : (Fin n → ℂ) → ℂ) :
    globalPTConjFun n ψ = multiUnitConjFun (fun _ ↦ -1) ψ := by
  rfl

/-- Pointwise evaluation of `globalPTConjFun`. -/
@[simp, grind =] theorem globalPTConjFun_apply (n : ℕ) (ψ : (Fin n → ℂ) → ℂ)
    (ζ : Fin n → ℂ) :
    globalPTConjFun n ψ ζ = conj (ψ fun k ↦ conj (-ζ k)) := by
  simp [globalPTConjFun_def]

/-- `globalPTConjFun n` preserves entire functions on `Fin n → ℂ`. -/
theorem differentiable_globalPTConjFun (n : ℕ) {ψ : (Fin n → ℂ) → ℂ}
    (hψ : Differentiable ℂ ψ) :
    Differentiable ℂ (globalPTConjFun n ψ) := by
  rw [globalPTConjFun_def]
  exact differentiable_multiUnitConjFun _ hψ

/-- `globalPTConjFun n` is an involution on `(Fin n → ℂ) → ℂ`. -/
theorem globalPTConjFun_involutive (n : ℕ) (ψ : (Fin n → ℂ) → ℂ) :
    globalPTConjFun n (globalPTConjFun n ψ) = ψ := by
  rw [globalPTConjFun_def]
  exact multiUnitConjFun_involutive (fun _ ↦ by simp) ψ

/-- Global $\mathcal{PT}$ conjugation operator $\mathcal{C}_n$ on `MultiBargmannFockSpace 1 n`,
defined via `multiUnitConjugation` with $\vartheta_k = -1$ for all $k$. -/
def globalPTConjugation (n : ℕ) :
    MultiBargmannFockSpace 1 n ≃ₗᵢ⋆[ℂ] MultiBargmannFockSpace 1 n :=
  multiUnitConjugation (ϑ := fun _ ↦ -1) (fun _ ↦ by simp)

/-- Definitional equation for `globalPTConjugation`. -/
theorem globalPTConjugation_def (n : ℕ) :
    globalPTConjugation n = multiUnitConjugation (ϑ := fun _ ↦ -1) (fun _ ↦ by simp) := by
  rfl

/-- Pointwise evaluation of `globalPTConjugation`. -/
@[simp, grind =] theorem globalPTConjugation_apply (n : ℕ) (ψ : MultiBargmannFockSpace 1 n)
    (ζ : Fin n → ℂ) :
    globalPTConjugation n ψ ζ = conj (ψ fun k ↦ conj (-ζ k)) := by
  simp [globalPTConjugation_def]

/-- Function coercion of `globalPTConjugation` agrees with `globalPTConjFun`. -/
theorem coe_globalPTConjugation (n : ℕ) (ψ : MultiBargmannFockSpace 1 n) :
    (globalPTConjugation n ψ : (Fin n → ℂ) → ℂ) = globalPTConjFun n ψ :=
  funext fun ζ ↦ by rw [globalPTConjugation_apply, globalPTConjFun_apply]

/-- `globalPTConjugation` is an involution on `MultiBargmannFockSpace 1 n`. -/
@[simp] theorem globalPTConjugation_self_apply (n : ℕ) (ψ : MultiBargmannFockSpace 1 n) :
    globalPTConjugation n (globalPTConjugation n ψ) = ψ :=
  multiUnitConjugation_self_apply _ ψ

/-- `globalPTConjugation` is self-inverse. -/
@[simp] theorem globalPTConjugation_symm (n : ℕ) :
    (globalPTConjugation n).symm = globalPTConjugation n := by
  rfl

/-- Anti-unitarity of `globalPTConjugation`. -/
@[simp] theorem inner_globalPTConjugation (n : ℕ) (φ ψ : MultiBargmannFockSpace 1 n) :
    ⟪globalPTConjugation n φ, globalPTConjugation n ψ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  inner_multiUnitConjugation _ φ ψ

/-- Action of `globalPTConjugation` on derivative reproducing kernels. -/
theorem globalPTConjugation_fockDerivKernel (n : ℕ) (m : Fin n → ℕ) (ζ : Fin n → ℂ) :
    globalPTConjugation n (fockDerivKernel n m ζ) =
      ((-1 : ℂ) ^ (∑ j : Fin n, m j)) • fockDerivKernel n m (fun k ↦ conj (-ζ k)) := by
  rw [globalPTConjugation_def, multiUnitConjugation_fockDerivKernel, Finset.prod_pow_eq_pow_sum]
  simp

/-- Global $\mathcal{PT}$ symmetry predicate $\mathcal{C}_2 \psi = \psi$ on the two-variable Fock
space `MultiBargmannFockSpace 1 2`. -/
def IsGlobalPTSymmetric (ψ : MultiBargmannFockSpace 1 2) : Prop :=
  globalPTConjugation 2 ψ = ψ

/-- Definitional unfolding of `IsGlobalPTSymmetric`. -/
theorem isGlobalPTSymmetric_def (ψ : MultiBargmannFockSpace 1 2) :
    IsGlobalPTSymmetric ψ ↔ globalPTConjugation 2 ψ = ψ := by
  rfl

/-- Characterization of `IsGlobalPTSymmetric`. -/
@[simp, grind =] theorem isGlobalPTSymmetric_iff (ψ : MultiBargmannFockSpace 1 2) :
    IsGlobalPTSymmetric ψ ↔ globalPTConjugation 2 ψ = ψ := by
  rfl

/-- Partial $\mathcal{PT}$ ($\partial_{\mathcal{PT}}$) symmetry predicate
$\forall j \in \{1, 2\},\, \mathcal{C}_2^{(j)} \psi = \psi$ on the two-variable Fock space
`MultiBargmannFockSpace 1 2`. -/
def IsPartialPTSymmetric (ψ : MultiBargmannFockSpace 1 2) : Prop :=
  ∀ j : Fin 2, partialPTConjugation 2 j ψ = ψ

/-- Definitional unfolding of `IsPartialPTSymmetric`. -/
theorem isPartialPTSymmetric_def (ψ : MultiBargmannFockSpace 1 2) :
    IsPartialPTSymmetric ψ ↔ ∀ j : Fin 2, partialPTConjugation 2 j ψ = ψ := by
  rfl

/-- Characterization of `IsPartialPTSymmetric`. -/
@[simp, grind =] theorem isPartialPTSymmetric_iff (ψ : MultiBargmannFockSpace 1 2) :
    IsPartialPTSymmetric ψ ↔ ∀ j : Fin 2, partialPTConjugation 2 j ψ = ψ := by
  rfl

/-- Concrete separation witness in `MultiBargmannFockSpace 1 2`: `ζ ↦ I * ζ 0 * ζ 1` is partially
$\mathcal{PT}$-symmetric (`IsPartialPTSymmetric`) yet not globally $\mathcal{PT}$-symmetric
(`¬ IsGlobalPTSymmetric`). -/
theorem exists_isPartialPTSymmetric_not_isGlobalPTSymmetric :
    ∃ ψ : MultiBargmannFockSpace 1 2, IsPartialPTSymmetric ψ ∧ ¬ IsGlobalPTSymmetric ψ := by
  let ψ : MultiBargmannFockSpace 1 2 := I • multiFockMonomial 1 2 ![1, 1]
  have hψ_eval : ∀ ζ : Fin 2 → ℂ, ψ ζ = I * (ζ 0 * ζ 1) := fun ζ ↦ by
    simp [ψ, Fin.sum_univ_two, Fin.prod_univ_two]
  refine ⟨ψ, fun j ↦ ?_, fun hglob ↦ ?_⟩
  · ext ζ
    fin_cases j <;> simp [hψ_eval]
  · have hev := congrArg (fun φ : MultiBargmannFockSpace 1 2 ↦ φ (fun _ ↦ 1)) hglob
    suffices hI : -I = I from Complex.I_ne_zero (by linear_combination -hI / 2)
    simpa [hψ_eval] using hev

end Papers.arxiv_2012_14101
