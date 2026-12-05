module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Christopher Hofmann,
   Peter Mathé, and Robert Plato, "Nonlinear Tikhonov regularization in Hilbert scales with
   oversmoothing penalty: inspecting balancing principles", arXiv:2012.11216 (v1),
   https://arxiv.org/abs/2012.11216v1 (DOI: 10.1201/9781003050575-4). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2012_11216.HilbertScale
public import Papers.arxiv_2012_11216.IndexFunction

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Proximal Auxiliary Functional, Auxiliary Elements, and Spectral Source Operators

This module formalizes the bounded positive self-adjoint operator $G := B^{-(2a+2)}$, the proximal
auxiliary element $\hat{x}_\alpha$, norm convergence $\hat{x}_\alpha \to x^\dagger$ as
$\alpha \to 0^+$, the auxiliary functional $\widehat{T}_\alpha$ and its Pythagorean unique
minimization identity, the spectral source-condition operator $\psi(G)$, and intended-domain
oversmoothing non-vacuity on $\ell^2(\mathbb{N}, \mathbb{R})$ from Section 1.3 and Sections 2–2.1 of
`arXiv:2012.11216v1`.

## Main declarations

* `Papers.arxiv_2012_11216.IsHilbertScaleGenerator.auxOperatorG`,
  `Papers.arxiv_2012_11216.IsHilbertScaleGenerator.auxResolvent`, and
  `Papers.arxiv_2012_11216.IsHilbertScaleGenerator.auxElement`: $G = B^{-(2a+2)}$,
  $(G + \alpha I)^{-1}$, and $\hat{x}_\alpha = \bar{x} + G(G + \alpha I)^{-1}(x^\dagger - \bar{x})
  = x^\dagger - \alpha(G + \alpha I)^{-1}(x^\dagger - \bar{x})$, with norm convergence to
  $x^\dagger$ as $\alpha \to 0^+$.
* `Papers.arxiv_2012_11216.auxFunctionalValue`,
  `Papers.arxiv_2012_11216.auxFunctionalValue_eq_add_sq`, and
  `Papers.arxiv_2012_11216.existsUnique_isMin_auxFunctionalValue`: the auxiliary functional
  $\widehat{T}_\alpha$, its Pythagorean decomposition, and unique minimization at $\hat{x}_\alpha$.
* `Papers.arxiv_2012_11216.IsHilbertScaleGenerator.spectralIndexOp` and
  `Papers.arxiv_2012_11216.IsHilbertScaleGenerator.spectralIndexOp_powerIndex`: spectral calculus
  operator $\psi(G)$ and compatibility $\psi(G) = B^{-p}$ for $\psi(t) = t^{p/(2a+2)}$.
* `Papers.arxiv_2012_11216.exists_unbounded_hilbertScaleGenerator`: concrete infinite-dimensional
  Hilbert space witness with an unbounded generator $B$ and oversmoothing target
  $x^\dagger \notin \mathcal{D}(B)$.

## Source correspondence

* `hhmp.tex`, Section 1.3 (,
  lines 296–303) and Sections 2–2.1 (, ,
  , lines 358–389, and , line 471):
  `IsHilbertScaleGenerator.auxOperatorG`, `IsHilbertScaleGenerator.auxResolvent`,
  `IsHilbertScaleGenerator.auxElement`, `IsHilbertScaleGenerator.auxElement_eq_sub`,
  `IsHilbertScaleGenerator.tendsto_auxElement_nhdsWithin_zero`,
  `IsHilbertScaleGenerator.eventually_auxElement_mem_of_mem_interior`,
  `auxFunctionalValue`, `auxFunctionalValue_eq_add_sq`, `existsUnique_isMin_auxFunctionalValue`,
  `IsHilbertScaleGenerator.spectralIndexOp`, `IsHilbertScaleGenerator.spectralIndexOp_powerIndex`,
  `exists_unbounded_hilbertScaleGenerator`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2012_11216

/-! ### Proximal auxiliary functional, auxiliary element `x̂_α`, and spectral source operator -/

section AuxiliaryAndSpectral

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The bounded positive self-adjoint operator `G := B^{-(2a + 2)}` underlying the proximal
auxiliary element and general spectral source conditions. -/
noncomputable def IsHilbertScaleGenerator.auxOperatorG {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) : X →L[ℝ] X :=
  hB.invPow (2 * a + 2)

theorem IsHilbertScaleGenerator.auxOperatorG_def {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) :
    hB.auxOperatorG a = hB.invPow (2 * a + 2) :=
  rfl

/-- `G = B^{-(2a + 2)}` is self-adjoint. -/
theorem IsHilbertScaleGenerator.isSelfAdjoint_auxOperatorG {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) : IsSelfAdjoint (hB.auxOperatorG a) :=
  hB.isSelfAdjoint_invPow (2 * a + 2)

/-- `G = B^{-(2a + 2)}` is nonnegative in the Loewner order. -/
theorem IsHilbertScaleGenerator.auxOperatorG_nonneg {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) : 0 ≤ hB.auxOperatorG a :=
  hB.invPow_nonneg (2 * a + 2)

/-- `G = B^{-(2a + 2)}` is injective whenever `a ≥ 0`. -/
theorem IsHilbertScaleGenerator.auxOperatorG_injective {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) {a : ℝ} (ha : 0 ≤ a) :
    Function.Injective (hB.auxOperatorG a) :=
  hB.invPow_injective (by positivity)

/-- The real spectrum of `G = B^{-(2a + 2)}` lies in `[0, ∞)`. -/
theorem IsHilbertScaleGenerator.spectrum_auxOperatorG_subset {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) :
    spectrum ℝ (hB.auxOperatorG a) ⊆ Ici 0 :=
  fun _ ht ↦ spectrum_nonneg_of_nonneg (hB.auxOperatorG_nonneg a) ht

/-- The real spectrum of `G = B^{-(2a + 2)}` lies in `[0, ‖G‖]`. -/
theorem IsHilbertScaleGenerator.spectrum_auxOperatorG_subset_Icc {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) :
    spectrum ℝ (hB.auxOperatorG a) ⊆ Icc 0 ‖hB.auxOperatorG a‖ := by
  intro t ht
  refine ⟨hB.spectrum_auxOperatorG_subset a ht, ?_⟩
  rcases subsingleton_or_nontrivial (X →L[ℝ] X) with hsub | _
  · have hu : IsUnit (algebraMap ℝ (X →L[ℝ] X) t - hB.auxOperatorG a) :=
      Subsingleton.elim (1 : X →L[ℝ] X) (algebraMap ℝ (X →L[ℝ] X) t - hB.auxOperatorG a) ▸
        isUnit_one
    exact False.elim ((spectrum.notMem_iff.mpr hu) ht)
  · exact (Real.le_norm_self t).trans (spectrum.norm_le_norm_of_mem ht)

/-- Fractional powers of `G = B^{-(2a + 2)}` satisfy `G^θ = B^{-(2a + 2)θ}` for `a > 0` and
`θ ≥ 0`. -/
theorem IsHilbertScaleGenerator.cfc_rpow_auxOperatorG {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) {a θ : ℝ} (ha : 0 < a) (hθ : 0 ≤ θ) :
    cfc (fun t : ℝ ↦ t ^ θ) (hB.auxOperatorG a) = hB.invPow ((2 * a + 2) * θ) := by
  have h2a2 : 0 < 2 * a + 2 := by positivity
  rw [auxOperatorG_def, invPow_def, invPow_def,
    ← cfc_comp (fun t : ℝ ↦ t ^ θ) (fun s : ℝ ↦ s ^ (2 * a + 2)) hB.invCLM
      hB.isSelfAdjoint_invCLM (Real.continuous_rpow_const hθ).continuousOn
      (Real.continuous_rpow_const h2a2.le).continuousOn]
  exact cfc_congr fun s hs ↦ (Real.rpow_mul (hB.spectrum_invCLM_subset hs) _ _).symm

/-- The resolvent `(G + α I)⁻¹` defined via continuous functional calculus on
`G = B^{-(2a + 2)}`. -/
noncomputable def IsHilbertScaleGenerator.auxResolvent {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a α : ℝ) : X →L[ℝ] X :=
  cfc (fun t : ℝ ↦ (t + α)⁻¹) (hB.auxOperatorG a)

theorem IsHilbertScaleGenerator.auxResolvent_def {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a α : ℝ) :
    hB.auxResolvent a α = cfc (fun t : ℝ ↦ (t + α)⁻¹) (hB.auxOperatorG a) :=
  rfl

/-- `auxResolvent a α` is self-adjoint. -/
theorem IsHilbertScaleGenerator.isSelfAdjoint_auxResolvent {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a α : ℝ) : IsSelfAdjoint (hB.auxResolvent a α) :=
  IsSelfAdjoint.cfc

/-- For `α > 0`, `auxResolvent a α` is nonnegative in the Loewner order. -/
theorem IsHilbertScaleGenerator.auxResolvent_nonneg {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) {α : ℝ} (hα : 0 < α) :
    0 ≤ hB.auxResolvent a α :=
  cfc_nonneg fun t ht ↦ by
    have ht0 : 0 ≤ t := hB.spectrum_auxOperatorG_subset a ht
    positivity

private lemma continuousOn_inv_add_spectrum_auxOperatorG {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) {α : ℝ} (hα : 0 < α) :
    ContinuousOn (fun t : ℝ ↦ (t + α)⁻¹) (spectrum ℝ (hB.auxOperatorG a)) :=
  (continuous_id'.add continuous_const).continuousOn.inv₀ fun t ht ↦ by
    have ht0 : 0 ≤ t := hB.spectrum_auxOperatorG_subset a ht
    change t + α ≠ 0
    linarith

/-- Right inverse identity `(G + α I) ∘L (G + α I)⁻¹ = I` for `α > 0`. -/
theorem IsHilbertScaleGenerator.comp_auxResolvent {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) {α : ℝ} (hα : 0 < α) :
    (hB.auxOperatorG a + α • (1 : X →L[ℝ] X)) ∘L hB.auxResolvent a α = 1 := by
  have hshift : hB.auxOperatorG a + α • (1 : X →L[ℝ] X) =
      cfc (fun t : ℝ ↦ t + α) (hB.auxOperatorG a) := by
    rw [cfc_add_const α (fun t : ℝ ↦ t) (hB.auxOperatorG a) continuousOn_id
      (hB.isSelfAdjoint_auxOperatorG a),
      cfc_id' ℝ (hB.auxOperatorG a) (hB.isSelfAdjoint_auxOperatorG a),
      Algebra.algebraMap_eq_smul_one]
  rw [← ContinuousLinearMap.mul_def, hshift, auxResolvent_def,
    ← cfc_mul (fun t : ℝ ↦ t + α) (fun t : ℝ ↦ (t + α)⁻¹) (hB.auxOperatorG a)
      (continuous_id'.add continuous_const).continuousOn
      (continuousOn_inv_add_spectrum_auxOperatorG hB a hα)]
  have hcongr : cfc (fun t : ℝ ↦ (t + α) * (t + α)⁻¹) (hB.auxOperatorG a) =
      cfc (fun _ : ℝ ↦ (1 : ℝ)) (hB.auxOperatorG a) :=
    cfc_congr fun t ht ↦ by
      have ht0 : 0 ≤ t := hB.spectrum_auxOperatorG_subset a ht
      exact mul_inv_cancel₀ (by linarith)
  rw [hcongr, cfc_const_one ℝ (hB.auxOperatorG a) (hB.isSelfAdjoint_auxOperatorG a)]

/-- Left inverse identity `(G + α I)⁻¹ ∘L (G + α I) = I` for `α > 0`. -/
theorem IsHilbertScaleGenerator.auxResolvent_comp {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) {α : ℝ} (hα : 0 < α) :
    hB.auxResolvent a α ∘L (hB.auxOperatorG a + α • (1 : X →L[ℝ] X)) = 1 := by
  have hshift : hB.auxOperatorG a + α • (1 : X →L[ℝ] X) =
      cfc (fun t : ℝ ↦ t + α) (hB.auxOperatorG a) := by
    rw [cfc_add_const α (fun t : ℝ ↦ t) (hB.auxOperatorG a) continuousOn_id
      (hB.isSelfAdjoint_auxOperatorG a),
      cfc_id' ℝ (hB.auxOperatorG a) (hB.isSelfAdjoint_auxOperatorG a),
      Algebra.algebraMap_eq_smul_one]
  rw [← ContinuousLinearMap.mul_def, hshift, auxResolvent_def,
    ← cfc_mul (fun t : ℝ ↦ (t + α)⁻¹) (fun t : ℝ ↦ t + α) (hB.auxOperatorG a)
      (continuousOn_inv_add_spectrum_auxOperatorG hB a hα)
      (continuous_id'.add continuous_const).continuousOn]
  have hcongr : cfc (fun t : ℝ ↦ (t + α)⁻¹ * (t + α)) (hB.auxOperatorG a) =
      cfc (fun _ : ℝ ↦ (1 : ℝ)) (hB.auxOperatorG a) :=
    cfc_congr fun t ht ↦ by
      have ht0 : 0 ≤ t := hB.spectrum_auxOperatorG_subset a ht
      exact inv_mul_cancel₀ (by linarith)
  rw [hcongr, cfc_const_one ℝ (hB.auxOperatorG a) (hB.isSelfAdjoint_auxOperatorG a)]

/-- The proximal auxiliary element `x̂_α := x̄ + G (G + α I)⁻¹ (x† - x̄)`. -/
noncomputable def IsHilbertScaleGenerator.auxElement {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a α : ℝ) (xdag xbar : X) : X :=
  xbar + hB.auxOperatorG a (hB.auxResolvent a α (xdag - xbar))

theorem IsHilbertScaleGenerator.auxElement_def {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a α : ℝ) (xdag xbar : X) :
    hB.auxElement a α xdag xbar = xbar + hB.auxOperatorG a (hB.auxResolvent a α (xdag - xbar)) :=
  rfl

/-- Second explicit representation `x̂_α = x† - α • (G + α I)⁻¹ (x† - x̄)` for `α > 0`. -/
theorem IsHilbertScaleGenerator.auxElement_eq_sub {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) {α : ℝ} (hα : 0 < α) (xdag xbar : X) :
    hB.auxElement a α xdag xbar = xdag - α • hB.auxResolvent a α (xdag - xbar) := by
  have hres := ContinuousLinearMap.ext_iff.mp (hB.comp_auxResolvent a hα) (xdag - xbar)
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, one_apply_eq_self] at hres
  rw [auxElement_def, eq_sub_of_add_eq hres]
  abel

/-- For `a > 0`, `x̂_α - x̄` belongs to `B.domain`. -/
theorem IsHilbertScaleGenerator.auxElement_sub_xbar_mem_domain {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) {a : ℝ} (ha : 0 < a) (α : ℝ) (xdag xbar : X) :
    hB.auxElement a α xdag xbar - xbar ∈ B.domain := by
  have hsplit : hB.auxOperatorG a = hB.invCLM ∘L hB.invPow (2 * a + 1) := by
    rw [auxOperatorG_def, show 2 * a + 2 = 1 + (2 * a + 1) by ring,
      hB.invPow_add zero_le_one (by positivity), hB.invPow_one]
  rw [auxElement_def, add_sub_cancel_left, hsplit, ContinuousLinearMap.comp_apply]
  exact hB.invCLM_mem_domain _

/-- Explicit formula `B(x̂_α - x̄) = B^{-(2a + 1)} (G + α I)⁻¹ (x† - x̄)` for `a > 0`. -/
theorem IsHilbertScaleGenerator.apply_auxElement_sub_xbar {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) {a : ℝ} (ha : 0 < a) (α : ℝ) (xdag xbar : X)
    {hxhat : hB.auxElement a α xdag xbar - xbar ∈ B.domain} :
    B ⟨hB.auxElement a α xdag xbar - xbar, hxhat⟩ =
      hB.invPow (2 * a + 1) (hB.auxResolvent a α (xdag - xbar)) := by
  have hsplit : hB.auxOperatorG a = hB.invCLM ∘L hB.invPow (2 * a + 1) := by
    rw [auxOperatorG_def, show 2 * a + 2 = 1 + (2 * a + 1) by ring,
      hB.invPow_add zero_le_one (by positivity), hB.invPow_one]
  set w := hB.invPow (2 * a + 1) (hB.auxResolvent a α (xdag - xbar))
  have hsub_eq : (⟨hB.auxElement a α xdag xbar - xbar, hxhat⟩ : B.domain) =
      ⟨hB.invCLM w, hB.invCLM_mem_domain w⟩ := by
    ext
    simp only [auxElement_def, add_sub_cancel_left, hsplit, ContinuousLinearMap.comp_apply, w]
  rw [hsub_eq, hB.apply_invCLM]

/-- Whenever `xbar ∈ B.domain` and `a > 0`, the auxiliary element `x̂_α` belongs to `B.domain`. -/
theorem IsHilbertScaleGenerator.auxElement_mem_domain {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) {a : ℝ} (ha : 0 < a) (α : ℝ) (xdag : X)
    {xbar : X} (hxbar : xbar ∈ B.domain) :
    hB.auxElement a α xdag xbar ∈ B.domain := by
  simpa only [sub_add_cancel] using
    B.domain.add_mem (hB.auxElement_sub_xbar_mem_domain ha α xdag xbar) hxbar

/-- Whenever `x - xbar ∈ B.domain` and `a > 0`, `x - x̂_α` belongs to `B.domain`. -/
theorem IsHilbertScaleGenerator.sub_auxElement_mem_domain {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) {a : ℝ} (ha : 0 < a) (α : ℝ) (xdag xbar : X)
    {x : X} (hx : x - xbar ∈ B.domain) :
    x - hB.auxElement a α xdag xbar ∈ B.domain := by
  have h := B.domain.sub_mem hx (hB.auxElement_sub_xbar_mem_domain ha α xdag xbar)
  rwa [sub_sub_sub_cancel_right] at h

/-- Operator-norm bound `‖(G + α I)⁻¹‖ ≤ α⁻¹` for `α > 0`. -/
theorem IsHilbertScaleGenerator.opNorm_auxResolvent_le {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) {α : ℝ} (hα : 0 < α) :
    ‖hB.auxResolvent a α‖ ≤ α⁻¹ := by
  rw [auxResolvent_def]
  refine norm_cfc_le (inv_nonneg.mpr hα.le) fun t ht ↦ ?_
  have ht0 : 0 ≤ t := hB.spectrum_auxOperatorG_subset a ht
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ hα (by linarith)

/-- Contraction bound `‖(G + α I)⁻¹ ∘L G‖ ≤ 1` for `α > 0`. -/
theorem IsHilbertScaleGenerator.opNorm_auxResolvent_comp_auxOperatorG_le {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) {α : ℝ} (hα : 0 < α) :
    ‖hB.auxResolvent a α ∘L hB.auxOperatorG a‖ ≤ 1 := by
  have hcomp : hB.auxResolvent a α ∘L hB.auxOperatorG a =
      cfc (fun t : ℝ ↦ (t + α)⁻¹ * t) (hB.auxOperatorG a) := by
    rw [← ContinuousLinearMap.mul_def, auxResolvent_def]
    conv_lhs => rhs; rw [← cfc_id' ℝ (hB.auxOperatorG a) (hB.isSelfAdjoint_auxOperatorG a)]
    rw [← cfc_mul (fun t : ℝ ↦ (t + α)⁻¹) (fun t : ℝ ↦ t) (hB.auxOperatorG a)
      (continuousOn_inv_add_spectrum_auxOperatorG hB a hα) continuousOn_id]
  rw [hcomp]
  refine norm_cfc_le zero_le_one fun t ht ↦ ?_
  have ht0 : 0 ≤ t := hB.spectrum_auxOperatorG_subset a ht
  rw [Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by linarith), mul_one]
  linarith

/-- As `α → 0⁺`, the proximal auxiliary element `x̂_α` converges in norm to `x†` for any
`x†, x̄ ∈ X` and `a ≥ 0`. -/
theorem IsHilbertScaleGenerator.tendsto_auxElement_nhdsWithin_zero {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) {a : ℝ} (ha : 0 ≤ a) (xdag xbar : X) :
    Tendsto (fun α ↦ hB.auxElement a α xdag xbar) (𝓝[>] 0) (𝓝 xdag) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hdense : DenseRange (hB.auxOperatorG a) := hB.denseRange_invPow (by positivity)
  obtain ⟨y, ⟨u, rfl⟩, hy_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense (xdag - xbar)) (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hy_dist
  refine ⟨(ε / 2) / (‖u‖ + 1), by positivity, fun α hα_pos hα_dist ↦ ?_⟩
  have hα : 0 < α := hα_pos
  have hα_lt : α < (ε / 2) / (‖u‖ + 1) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hα] using hα_dist
  rw [dist_eq_norm, hB.auxElement_eq_sub a hα xdag xbar, sub_sub_cancel_left, norm_neg,
    norm_smul, Real.norm_of_nonneg hα.le]
  set r := (xdag - xbar) - hB.auxOperatorG a u
  have hsplit : xdag - xbar = hB.auxOperatorG a u + r := by simp [r]
  have hGu : ‖hB.auxResolvent a α (hB.auxOperatorG a u)‖ ≤ ‖u‖ := by
    simpa only [ContinuousLinearMap.comp_apply, one_mul] using
      ((hB.auxResolvent a α ∘L hB.auxOperatorG a).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hB.opNorm_auxResolvent_comp_auxOperatorG_le a hα)
          (norm_nonneg u))
  have hr : ‖hB.auxResolvent a α r‖ ≤ α⁻¹ * ‖r‖ :=
    ((hB.auxResolvent a α).le_opNorm r).trans
      (mul_le_mul_of_nonneg_right (hB.opNorm_auxResolvent_le a hα) (norm_nonneg r))
  calc
    α * ‖hB.auxResolvent a α (xdag - xbar)‖
        = α * ‖hB.auxResolvent a α (hB.auxOperatorG a u) + hB.auxResolvent a α r‖ := by
          rw [hsplit, map_add]
      _ ≤ α * (‖hB.auxResolvent a α (hB.auxOperatorG a u)‖ + ‖hB.auxResolvent a α r‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hα.le
      _ ≤ α * (‖u‖ + α⁻¹ * ‖r‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hGu hr) hα.le
      _ = α * ‖u‖ + ‖r‖ := by
          rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
      _ < (ε / 2) + (ε / 2) := by
          have hαu : α * ‖u‖ < ε / 2 := by
            have h1 : α * (‖u‖ + 1) < ε / 2 := (lt_div_iff₀ (by positivity)).mp hα_lt
            nlinarith [norm_nonneg u, hα]
          linarith [hy_dist]
      _ = ε := add_halves ε

/-- Whenever `x† ∈ interior DF` and `a ≥ 0`, the auxiliary element `x̂_α` eventually belongs to `DF`
as `α → 0⁺`. -/
theorem IsHilbertScaleGenerator.eventually_auxElement_mem_of_mem_interior {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) {a : ℝ} (ha : 0 ≤ a) {DF : Set X} {xdag : X}
    (hxdag : xdag ∈ interior DF) (xbar : X) :
    ∀ᶠ α in 𝓝[>] 0, hB.auxElement a α xdag xbar ∈ DF :=
  (hB.tendsto_auxElement_nhdsWithin_zero ha xdag xbar).eventually
    (mem_interior_iff_mem_nhds.mp hxdag)

/-- The proximal auxiliary functional `T̂_α(x) := ‖x - x†‖_{-a}² + α * ‖B(x - x̄)‖_X²` evaluated at
any `x : X` with `x - xbar ∈ B.domain`. -/
noncomputable def auxFunctionalValue {B : X →ₗ.[ℝ] X} (hB : IsHilbertScaleGenerator B)
    (a α : ℝ) (xdag xbar x : X) (hx : x - xbar ∈ B.domain) : ℝ :=
  (hB.scaleNorm (-a) (x - xdag)) ^ 2 + α * ‖B ⟨x - xbar, hx⟩‖ ^ 2

theorem auxFunctionalValue_def {B : X →ₗ.[ℝ] X} (hB : IsHilbertScaleGenerator B)
    (a α : ℝ) (xdag xbar x : X) (hx : x - xbar ∈ B.domain) :
    auxFunctionalValue hB a α xdag xbar x hx =
      (hB.scaleNorm (-a) (x - xdag)) ^ 2 + α * ‖B ⟨x - xbar, hx⟩‖ ^ 2 :=
  rfl

/-- Expressing `auxFunctionalValue` in terms of both Hilbert-scale norms `‖·‖_{-a}` and `‖·‖₁`. -/
theorem auxFunctionalValue_eq_scaleNorm {B : X →ₗ.[ℝ] X} (hB : IsHilbertScaleGenerator B)
    (a α : ℝ) (xdag xbar x : X) (hx : x - xbar ∈ B.domain) :
    auxFunctionalValue hB a α xdag xbar x hx =
      (hB.scaleNorm (-a) (x - xdag)) ^ 2 + α * (hB.scaleNorm 1 (x - xbar)) ^ 2 := by
  rw [auxFunctionalValue_def, hB.scaleNorm_one_of_mem hx]

/-- **Pythagorean identity for the auxiliary functional `T̂_α`**: for `a > 0`, `α > 0`, and every
`x : X` with `x - xbar ∈ B.domain`,
`T̂_α(x) = T̂_α(x̂_α) + ‖x - x̂_α‖_{-a}² + α * ‖B(x - x̂_α)‖_X²`. -/
theorem auxFunctionalValue_eq_add_sq {B : X →ₗ.[ℝ] X} (hB : IsHilbertScaleGenerator B)
    {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (xdag xbar x : X) (hx : x - xbar ∈ B.domain) :
    auxFunctionalValue hB a α xdag xbar x hx =
      auxFunctionalValue hB a α xdag xbar (hB.auxElement a α xdag xbar)
          (hB.auxElement_sub_xbar_mem_domain ha α xdag xbar) +
        (hB.scaleNorm (-a) (x - hB.auxElement a α xdag xbar)) ^ 2 +
        α * ‖B ⟨x - hB.auxElement a α xdag xbar,
          hB.sub_auxElement_mem_domain ha α xdag xbar hx⟩‖ ^ 2 := by
  set xhat := hB.auxElement a α xdag xbar
  set hxhat := hB.auxElement_sub_xbar_mem_domain ha α xdag xbar
  set hd := hB.sub_auxElement_mem_domain ha α xdag xbar hx
  set d := x - xhat
  set S := hB.invPow a
  set v := hB.auxResolvent a α (xdag - xbar)
  set wd := B ⟨d, hd⟩
  set what := B ⟨xhat - xbar, hxhat⟩
  have hB_split : B ⟨x - xbar, hx⟩ = what + wd := by
    have hsub : (⟨x - xbar, hx⟩ : B.domain) = ⟨xhat - xbar, hxhat⟩ + ⟨d, hd⟩ := by ext; simp [d]
    rw [hsub, B.map_add]
  have hS_split : S (x - xdag) = S (xhat - xdag) + S d := by
    have hvec : x - xdag = (xhat - xdag) + d := by simp only [d]; abel
    rw [hvec, map_add]
  have hd_eq : d = hB.invCLM wd := (hB.invCLM_apply ⟨d, hd⟩).symm
  have hSd : S d = hB.invPow (a + 1) wd := by
    rw [hd_eq]
    have hcomp : hB.invPow (a + 1) = S ∘L hB.invCLM := by
      simpa only [S, hB.invPow_one] using hB.invPow_add ha.le zero_le_one
    rw [hcomp, ContinuousLinearMap.comp_apply]
  have hxhat_sub : xhat - xdag = -(α • v) := by
    have h := hB.auxElement_eq_sub a hα xdag xbar
    simp only [xhat, v] at h ⊢
    rw [h]; abel
  have hwhat_eq : what = hB.invPow (2 * a + 1) v := hB.apply_auxElement_sub_xbar ha α xdag xbar
  have hcross : ⟪S (xhat - xdag), S d⟫_ℝ + α * ⟪what, wd⟫_ℝ = 0 := by
    rw [hxhat_sub, map_neg, map_smul, hSd, hwhat_eq, inner_neg_left, real_inner_smul_left,
      ← (hB.isPositive_invPow (a + 1)).inner_left_eq_inner_right (S v) wd]
    have hcomp_v : hB.invPow (a + 1) (S v) = hB.invPow (2 * a + 1) v := by
      have hadd : hB.invPow (2 * a + 1) = hB.invPow (a + 1) ∘L S := by
        simpa only [S, show (a + 1) + a = 2 * a + 1 by ring] using
          hB.invPow_add (by positivity : 0 ≤ a + 1) ha.le
      rw [hadd, ContinuousLinearMap.comp_apply]
    rw [hcomp_v]; ring
  simp only [auxFunctionalValue_def, hB.scaleNorm_neg_of_pos ha]
  rw [hS_split, hB_split, norm_add_sq_real, norm_add_sq_real]
  linear_combination 2 * hcross

/-- For `a > 0` and `α > 0`, `x̂_α` minimizes `auxFunctionalValue` over all `x` with
`x - xbar ∈ B.domain`. -/
theorem auxFunctionalValue_auxElement_le {B : X →ₗ.[ℝ] X} (hB : IsHilbertScaleGenerator B)
    {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (xdag xbar x : X) (hx : x - xbar ∈ B.domain) :
    auxFunctionalValue hB a α xdag xbar (hB.auxElement a α xdag xbar)
        (hB.auxElement_sub_xbar_mem_domain ha α xdag xbar) ≤
      auxFunctionalValue hB a α xdag xbar x hx := by
  rw [auxFunctionalValue_eq_add_sq hB ha hα xdag xbar x hx]
  have h1 : 0 ≤ (hB.scaleNorm (-a) (x - hB.auxElement a α xdag xbar)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ α * ‖B ⟨x - hB.auxElement a α xdag xbar,
      hB.sub_auxElement_mem_domain ha α xdag xbar hx⟩‖ ^ 2 := by positivity
  linarith

/-- Uniqueness of the minimizer of `auxFunctionalValue`: if `a > 0`, `α > 0`, and
`T̂_α(x) ≤ T̂_α(x̂_α)`, then `x = x̂_α`. -/
theorem eq_auxElement_of_auxFunctionalValue_le {B : X →ₗ.[ℝ] X} (hB : IsHilbertScaleGenerator B)
    {a α : ℝ} (ha : 0 < a) (hα : 0 < α) {xdag xbar x : X} (hx : x - xbar ∈ B.domain)
    (hle : auxFunctionalValue hB a α xdag xbar x hx ≤
      auxFunctionalValue hB a α xdag xbar (hB.auxElement a α xdag xbar)
        (hB.auxElement_sub_xbar_mem_domain ha α xdag xbar)) :
    x = hB.auxElement a α xdag xbar := by
  rw [auxFunctionalValue_eq_add_sq hB ha hα xdag xbar x hx] at hle
  have hpen_nonneg : 0 ≤ α * ‖B ⟨x - hB.auxElement a α xdag xbar,
      hB.sub_auxElement_mem_domain ha α xdag xbar hx⟩‖ ^ 2 := by positivity
  have hsq_zero : (hB.scaleNorm (-a) (x - hB.auxElement a α xdag xbar)) ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp ((hB.scaleNorm_eq_zero_iff_of_nonpos (neg_nonpos.mpr ha.le) _).mp
    (sq_eq_zero_iff.mp hsq_zero))

/-- `hB.auxElement a α xdag xbar` is the unique global minimizer of `auxFunctionalValue` on
`xbar + B.domain` for all `a > 0` and `α > 0`. -/
theorem existsUnique_isMin_auxFunctionalValue {B : X →ₗ.[ℝ] X} (hB : IsHilbertScaleGenerator B)
    {a α : ℝ} (ha : 0 < a) (hα : 0 < α) (xdag xbar : X) :
    ∃! xhat : X, ∃ hxhat : xhat - xbar ∈ B.domain,
      ∀ x : X, ∀ hx : x - xbar ∈ B.domain,
        auxFunctionalValue hB a α xdag xbar xhat hxhat ≤
          auxFunctionalValue hB a α xdag xbar x hx := by
  refine ⟨hB.auxElement a α xdag xbar,
    ⟨hB.auxElement_sub_xbar_mem_domain ha α xdag xbar,
      fun x hx ↦ auxFunctionalValue_auxElement_le hB ha hα xdag xbar x hx⟩, ?_⟩
  rintro y ⟨hy, hy_min⟩
  exact eq_auxElement_of_auxFunctionalValue_le hB ha hα hy
    (hy_min (hB.auxElement a α xdag xbar) (hB.auxElement_sub_xbar_mem_domain ha α xdag xbar))

/-- Spectral source-condition operator `ψ(G)` on `X`, defined via the continuous functional
calculus on `G = B^{-(2a + 2)}` using the zero extension `extZero ψ`. -/
noncomputable def IsHilbertScaleGenerator.spectralIndexOp {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) (ψ : ℝ → ℝ) : X →L[ℝ] X :=
  cfc (extZero ψ) (hB.auxOperatorG a)

theorem IsHilbertScaleGenerator.spectralIndexOp_def {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) (ψ : ℝ → ℝ) :
    hB.spectralIndexOp a ψ = cfc (extZero ψ) (hB.auxOperatorG a) :=
  rfl

/-- `ψ(G)` is self-adjoint on `X`. -/
theorem IsHilbertScaleGenerator.isSelfAdjoint_spectralIndexOp {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) (ψ : ℝ → ℝ) :
    IsSelfAdjoint (hB.spectralIndexOp a ψ) :=
  IsSelfAdjoint.cfc

/-- For every index function `ψ`, `ψ(G)` is nonnegative in the Loewner order. -/
theorem IsHilbertScaleGenerator.spectralIndexOp_nonneg {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) :
    0 ≤ hB.spectralIndexOp a ψ :=
  cfc_nonneg fun t _ ↦ hψ.extZero_nonneg t

/-- For every index function `ψ`, `ψ(G)` is positive in the Hilbert-space sense. -/
theorem IsHilbertScaleGenerator.isPositive_spectralIndexOp {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) (a : ℝ) {ψ : ℝ → ℝ} (hψ : IsIndexFunction ψ) :
    (hB.spectralIndexOp a ψ).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (hB.spectralIndexOp_nonneg a hψ)

/-- Compatibility of `spectralIndexOp` with power-type (Hölder) source conditions: for `a > 0` and
`p > 0`, `ψ(G) = G^{p / (2a + 2)} = B⁻ᵖ` when `ψ = powerIndex (p / (2a + 2))`. -/
theorem IsHilbertScaleGenerator.spectralIndexOp_powerIndex {B : X →ₗ.[ℝ] X}
    (hB : IsHilbertScaleGenerator B) {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    hB.spectralIndexOp a (powerIndex (p / (2 * a + 2))) = hB.invPow p := by
  have h2a2 : 0 < 2 * a + 2 := by positivity
  set q := p / (2 * a + 2)
  have hq : 0 < q := div_pos hp h2a2
  rw [spectralIndexOp_def, extZero_powerIndex]
  have hcongr : cfc (powerIndex q) (hB.auxOperatorG a) =
      cfc (fun t : ℝ ↦ t ^ q) (hB.auxOperatorG a) := by
    refine cfc_congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le (hB.spectrum_auxOperatorG_subset a ht) with rfl | ht_pos
    · rw [powerIndex_of_nonpos q le_rfl, Real.zero_rpow hq.ne']
    · exact powerIndex_of_pos q ht_pos
  rw [hcongr, hB.cfc_rpow_auxOperatorG ha hq.le, mul_div_cancel₀ p h2a2.ne']

end AuxiliaryAndSpectral

/-! ### Intended-domain non-vacuity on infinite-dimensional `ℓ²(ℕ, ℝ)` -/

/-- Joint intended-domain non-vacuity witness on a complete real Hilbert space (`ℓ²(ℕ, ℝ)`): there
exists an unbounded Hilbert scale generator `B` together with an oversmoothing target `xdag` outside
`B.domain` (`tikhonovEReal ... xdag = ⊤`). -/
theorem exists_unbounded_hilbertScaleGenerator :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (B : H →ₗ.[ℝ] H) (xdag : H),
      IsHilbertScaleGenerator B ∧ IsUnboundedLinearPMap B ∧ xdag ∉ B.domain := by
  have hbound_entry (n : ℕ) (t : ℝ) : ‖((n : ℝ) + 1)⁻¹ * t‖ ≤ ‖t‖ := by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hmem (u : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * u n) 2 :=
    memℓp_gen ((u.2.summable (by norm_num)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      Real.rpow_le_rpow (norm_nonneg _) (hbound_entry n (u n)) (by positivity))
  let KL : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    { toFun := fun u ↦ ⟨fun n ↦ ((n : ℝ) + 1)⁻¹ * u n, hmem u⟩
      map_add' := fun u v ↦ Subtype.ext <| funext fun n ↦ by
        change ((n : ℝ) + 1)⁻¹ * (u n + v n) = ((n : ℝ) + 1)⁻¹ * u n + ((n : ℝ) + 1)⁻¹ * v n
        ring
      map_smul' := fun c u ↦ Subtype.ext <| funext fun n ↦ by
        change ((n : ℝ) + 1)⁻¹ * (c * u n) = c * (((n : ℝ) + 1)⁻¹ * u n)
        ring }
  have hKL_norm (u : lp (fun _ : ℕ ↦ ℝ) 2) : ‖KL u‖ ≤ 1 * ‖u‖ := by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) fun n ↦ hbound_entry n (u n)
  let K : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := KL.mkContinuous 1 hKL_norm
  have hK_apply (u : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) : (K u) n = ((n : ℝ) + 1)⁻¹ * u n := rfl
  have hK_inj : Function.Injective K := fun u v huv ↦ Subtype.ext <| funext fun n ↦ by
    have hn := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z n) huv
    simp only [hK_apply] at hn
    exact mul_left_cancel₀ (inv_ne_zero (by positivity)) hn
  have hK_pos : K.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff]
    refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
    · rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [Real.inner_apply, Real.inner_apply]
      change ((n : ℝ) + 1)⁻¹ * u n * v n = u n * (((n : ℝ) + 1)⁻¹ * v n)
      ring
    · rw [lp.inner_eq_tsum]
      refine tsum_nonneg fun n ↦ ?_
      rw [Real.inner_apply]
      change 0 ≤ ((n : ℝ) + 1)⁻¹ * u n * u n
      have hpos : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      nlinarith [sq_nonneg (u n)]
  have : Nontrivial ↥(lp (fun _ : ℕ ↦ ℝ) 2) := ⟨0, lp.single 2 0 (1 : ℝ), fun h ↦ by
    have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) h
    simp at h0⟩
  let B : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := invLinearPMap K hK_inj
  have hB : IsHilbertScaleGenerator B := isHilbertScaleGenerator_invLinearPMap hK_pos hK_inj
  have hUnb : IsUnboundedLinearPMap B := by
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    let e : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n (1 : ℝ)
    let f : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 n ((n : ℝ) + 1)
    have hKf : K f = e := Subtype.ext <| funext fun k ↦ by
      rw [hK_apply]
      by_cases hkn : k = n
      · subst hkn
        simp [f, e, inv_mul_cancel₀ (by positivity : ((k : ℝ) + 1) ≠ 0)]
      · simp [f, e, lp.single_apply, hkn]
    have he_norm : ‖e‖ = 1 := by
      change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n (1 : ℝ)‖ = 1
      rw [lp.norm_single two_pos, norm_one]
    have hf_norm : ‖f‖ = (n : ℝ) + 1 := by
      change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 n ((n : ℝ) + 1)‖ = (n : ℝ) + 1
      rw [lp.norm_single two_pos, Real.norm_of_nonneg (by positivity)]
    let eDom : B.domain := ⟨e, ⟨f, hKf⟩⟩
    have hB_e : B eDom = f := by
      simpa only [eDom, hKf] using invLinearPMap_apply_apply K hK_inj f
    have hbound := hC eDom
    have hcoe : (eDom : lp (fun _ : ℕ ↦ ℝ) 2) = e := rfl
    rw [hB_e, hf_norm, hcoe, he_norm, mul_one] at hbound
    linarith
  have hdom_ne : B.domain ≠ ⊤ := hB.isUnboundedLinearPMap_iff_domain_ne_top.mp hUnb
  have hex_notMem : ∃ xdag : lp (fun _ : ℕ ↦ ℝ) 2, xdag ∉ B.domain := by
    by_contra! hall
    exact hdom_ne (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨xdag, hxdag⟩ := hex_notMem
  exact ⟨↥(lp (fun _ : ℕ ↦ ℝ) 2), inferInstance, inferInstance, inferInstance,
    B, xdag, hB, hUnb, hxdag⟩

end Papers.arxiv_2012_11216
