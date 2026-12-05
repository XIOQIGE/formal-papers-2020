module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgueni Dinvay, "Travelling waves in the
   Boussinesq type systems", arXiv:2011.09543, https://arxiv.org/abs/2011.09543, DOI:
   https://doi.org/10.1016/j.matpur.2022.04.006. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PointwiseImplicit
public import Papers.arxiv_2011_09543.Preliminaries

/-!
# The Rescaled Solitary-Wave Fixed-Point Map `Φ(v, ε)` and Its Asymptotic Expansion

This module defines the Boussinesq solitary wave equation Eq. (1.3) on `EvenRealBesselSpace s`
(`H_e^s(ℝ)`), introduces the rescaled fixed-point map `Φ(v, ε)` (Eq. (4.1)) and its vertical
Fréchet derivative `∂_v Φ(v, ε)`, and proves the quantitative basepoint asymptotic expansion
matching Eq. (4.2) together with continuity of `ε ↦ Φ(σ, ε)` at `ε = 0`, following Sections 2
and 4 of Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*
(`arXiv:2011.09543v2`, `draft_03.tex`).

## Main declarations

- `Papers.arxiv_2011_09543.SolvesSolitaryEq`,
  `Papers.arxiv_2011_09543.SolvesSolitaryEqGeneral`:
  the Boussinesq solitary wave equation Eq. (1.3) on `H_e^s(ℝ)`.
- `Papers.arxiv_2011_09543.phiMap`, `Papers.arxiv_2011_09543.phiVertDeriv`:
  the rescaled map `Φ(v, ε)` (Eq. (4.1)) and its vertical Fréchet derivative `∂_v Φ(v, ε)`.
- `Papers.arxiv_2011_09543.solvesSolitaryEq_iff_phiMap_zero`,
  `Papers.arxiv_2011_09543.hasFDerivAt_phiMap`:
  exact fixed-point equivalence and vertical Fréchet differentiability of `Φ`.
- `Papers.arxiv_2011_09543.exists_norm_phiMap_sub_kdv_le`,
  `Papers.arxiv_2011_09543.exists_norm_phiMap_soliton_le`,
  `Papers.arxiv_2011_09543.continuousAt_phiMap_soliton`:
  quantitative asymptotic expansion (Eq. (4.2)), residual bound at `σ`, and continuity of
  `ε ↦ Φ(σ, ε)` at `ε = 0`.

## Source correspondence

- Eq. (1.3): `Papers.arxiv_2011_09543.SolvesSolitaryEq`,
  `Papers.arxiv_2011_09543.SolvesSolitaryEqGeneral`
- Eq. (4.1): `Papers.arxiv_2011_09543.phiMap`
- Eq. (4.2): `Papers.arxiv_2011_09543.exists_norm_phiMap_sub_kdv_le`
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory Filter Set Topology Metric
open scoped ENNReal BesselPotentialSpace FourierTransform Real

namespace Papers.arxiv_2011_09543

section BilinearCongr

variable {M F G H : ℝ → ℝ} {ξ₁ ξ₁' β β' sₕ₁ sₕ₂ : ℝ}

private theorem bilinearGH_congr_of_le
    (hA₁ : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ₁)
    (hA₂ : IsAdmissibleSymbolQuadruple M F G H ξ₁' β' sₕ₂)
    (hle : sₕ₁ ≤ sₕ₂) {s : ℝ} (hs : (1 / 2 : ℝ) < s)
    (hs₁ : sₕ₁ / 2 ≤ s) (hs₂ : sₕ₂ / 2 ≤ s) (v w : EvenRealBesselSpace s) :
    bilinearGH hA₁ hs hs₁ v w = bilinearGH hA₂ hs hs₂ v w := by
  have hinc_H : opH hA₂ s w =
      evenRealInclusion (by linarith : s - sₕ₂ ≤ s - sₕ₁) (opH hA₁ s w) := by
    apply Subtype.ext; apply (weightedFourierEquiv (s - sₕ₂)).injective; refine Lp.ext ?_
    filter_upwards [weightedFourierEquiv_opH hA₂ s w,
      weightedFourierEquiv_evenRealInclusion (by linarith : s - sₕ₂ ≤ s - sₕ₁) (opH hA₁ s w),
      weightedFourierEquiv_opH hA₁ s w] with ξ a1 a2 a3
    simp only [weightedFourierEquiv_apply] at a1 a2 a3 ⊢
    rw [a1, a2, a3, ← mul_assoc]; congr 1; rw [← Complex.ofReal_mul]; congr 1
    have hpow : (1 + ξ ^ 2) ^ (-sₕ₂ / 2) =
        (1 + ξ ^ 2) ^ ((s - sₕ₂ - (s - sₕ₁)) / 2) * (1 + ξ ^ 2) ^ (-sₕ₁ / 2) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]; congr 1; ring
    linear_combination H (2 * Real.pi * ξ) * hpow
  have hmul : evenRealMul (by linarith [hA₂.sh_nonneg] : s - sₕ₂ ≤ s) le_rfl
      (by linarith : 0 ≤ s + (s - sₕ₂)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ₂) - (s - sₕ₂))
      v (opH hA₂ s w) =
      evenRealInclusion (by linarith : s - sₕ₂ ≤ s - sₕ₁)
        (evenRealMul (by linarith [hA₁.sh_nonneg] : s - sₕ₁ ≤ s) le_rfl
          (by linarith : 0 ≤ s + (s - sₕ₁))
          (by linarith : (1 / 2 : ℝ) < s + (s - sₕ₁) - (s - sₕ₁)) v (opH hA₁ s w)) := by
    rw [hinc_H, evenRealMul_evenRealInclusion_right, evenRealInclusion_evenRealMul]
  rw [bilinearGH_apply, bilinearGH_apply, hmul]
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  set z := evenRealMul (by linarith [hA₁.sh_nonneg] : s - sₕ₁ ≤ s) le_rfl
    (by linarith : 0 ≤ s + (s - sₕ₁)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ₁) - (s - sₕ₁))
    v (opH hA₁ s w)
  filter_upwards [weightedFourierEquiv_opG hA₁ s z,
    weightedFourierEquiv_opG hA₂ s (evenRealInclusion (by linarith : s - sₕ₂ ≤ s - sₕ₁) z),
    weightedFourierEquiv_evenRealInclusion (by linarith : s - sₕ₂ ≤ s - sₕ₁) z]
    with ξ a1 a2 a3
  simp only [weightedFourierEquiv_apply] at a1 a2 a3 ⊢
  rw [a1, a2, a3, ← mul_assoc]; congr 1; rw [← Complex.ofReal_mul]; congr 1
  have hpow : (1 + ξ ^ 2) ^ (-(-sₕ₂) / 2) * (1 + ξ ^ 2) ^ ((s - sₕ₂ - (s - sₕ₁)) / 2) =
      (1 + ξ ^ 2) ^ (-(-sₕ₁) / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]; congr 1; ring
  linear_combination -(G (2 * Real.pi * ξ) * hpow)

/-- Congruence of `bilinearGH` across any two admissibility witnesses on the same symbols. -/
theorem bilinearGH_congr_quadruple
    (hA₁ : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ₁)
    (hA₂ : IsAdmissibleSymbolQuadruple M F G H ξ₁' β' sₕ₂)
    {s : ℝ} (hs : (1 / 2 : ℝ) < s)
    (hs₁ : sₕ₁ / 2 ≤ s) (hs₂ : sₕ₂ / 2 ≤ s) (v w : EvenRealBesselSpace s) :
    bilinearGH hA₁ hs hs₁ v w = bilinearGH hA₂ hs hs₂ v w := by
  rcases le_total sₕ₁ sₕ₂ with h | h
  · exact bilinearGH_congr_of_le hA₁ hA₂ h hs hs₁ hs₂ v w
  · exact (bilinearGH_congr_of_le hA₂ hA₁ h hs hs₂ hs₁ v w).symm

end BilinearCongr

section SolitaryEquation

variable {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}

/-- The Boussinesq solitary wave equation Eq. (1.3) on `H_e^s(ℝ)` for
`s > 1 / 2` and `s ≥ sₕ / 2`:
`(ω^2 - M(D)^2) v = ω F(D)(v^2) + ω G(D)(v H(D) v) + T(v, v, v)`. -/
def SolvesSolitaryEq (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (ω : ℝ) (v : EvenRealBesselSpace s) : Prop :=
  (ω ^ 2) • v - opM hA s (opM hA s v) =
    ω • opF hA s (evenRealAlgMul hs v v) + ω • bilinearGH hA hs hs_sh v v + T v v v

theorem solvesSolitaryEq_iff (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (ω : ℝ) (v : EvenRealBesselSpace s) :
    SolvesSolitaryEq hA hs hs_sh T ω v ↔
      (ω ^ 2) • v - opM hA s (opM hA s v) =
        ω • opF hA s (evenRealAlgMul hs v v) + ω • bilinearGH hA hs hs_sh v v + T v v v :=
  Iff.rfl

theorem solvesSolitaryEq_iff_sqDiffOp (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (ε : ℝ) (v : EvenRealBesselSpace s) :
    SolvesSolitaryEq hA hs hs_sh T (waveSpeed M ε) v ↔
      sqDiffOp hA s ε v =
        (waveSpeed M ε) • opF hA s (evenRealAlgMul hs v v) +
          (waveSpeed M ε) • bilinearGH hA hs hs_sh v v + T v v v := by
  simp only [solvesSolitaryEq_iff, sqDiffOp_apply]

/-- Canonical solitary wave equation Eq. (1.3) for arbitrary `s ≥ 1` and any
admissible symbol quadruple `hA` (using the canonical reduced smoothing order `< 2`). -/
def SolvesSolitaryEqGeneral (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs1 : 1 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (ω : ℝ) (v : EvenRealBesselSpace s) : Prop :=
  SolvesSolitaryEq hA.exists_smoothingOrder_lt_two.choose_spec.2.2.2 (by linarith)
    (by linarith [hA.exists_smoothingOrder_lt_two.choose_spec.2.1]) T ω v

/-- Whenever `sₕ / 2 ≤ s`, `SolvesSolitaryEqGeneral` coincides with `SolvesSolitaryEq`. -/
theorem solvesSolitaryEqGeneral_iff_solvesSolitaryEq
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs1 : 1 ≤ s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (ω : ℝ) (v : EvenRealBesselSpace s) :
    SolvesSolitaryEqGeneral hA hs1 T ω v ↔
      SolvesSolitaryEq hA (by linarith) hs_sh T ω v := by
  set hA' := hA.exists_smoothingOrder_lt_two.choose_spec.2.2.2
  have hM : opM hA' s v = opM hA s v := by
    apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
    filter_upwards [weightedFourierEquiv_opM hA' s v, weightedFourierEquiv_opM hA s v] with ξ a1 a2
    simp only [weightedFourierEquiv_apply] at a1 a2 ⊢; rw [a1, a2]
  have hM2 : opM hA' s (opM hA' s v) = opM hA s (opM hA s v) := by
    rw [hM]
    apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
    filter_upwards [weightedFourierEquiv_opM hA' s (opM hA s v),
      weightedFourierEquiv_opM hA s (opM hA s v)] with ξ a1 a2
    simp only [weightedFourierEquiv_apply] at a1 a2 ⊢; rw [a1, a2]
  have hF : opF hA' s (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v) =
      opF hA s (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v) := by
    apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
    filter_upwards [weightedFourierEquiv_opF hA' s (evenRealAlgMul (by linarith) v v),
      weightedFourierEquiv_opF hA s (evenRealAlgMul (by linarith) v v)] with ξ a1 a2
    simp only [weightedFourierEquiv_apply] at a1 a2 ⊢; rw [a1, a2]
  simp only [SolvesSolitaryEqGeneral, solvesSolitaryEq_iff]
  rw [hM2, hF, bilinearGH_congr_quadruple hA' hA (by linarith : (1 / 2 : ℝ) < s) _ hs_sh]

/-- `SolvesSolitaryEqGeneral` coincides with `SolvesSolitaryEq` evaluated on the canonical reduced
smoothing witness `hA.exists_smoothingOrder_lt_two`. -/
theorem solvesSolitaryEqGeneral_iff_lt_two
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (ω : ℝ) (v : EvenRealBesselSpace s) :
    SolvesSolitaryEqGeneral hA hs1 T ω v ↔
      SolvesSolitaryEq hA.exists_smoothingOrder_lt_two.choose_spec.2.2.2 (by linarith)
        (by linarith [hA.exists_smoothingOrder_lt_two.choose_spec.2.1]) T ω v :=
  Iff.rfl

end SolitaryEquation

section PhiMapAndDerivative

variable {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}

/-- The rescaled nonlinear fixed-point map `Φ(v, ε)` (Eq. (4.1)) on
`H_e^s(ℝ) × ℝ`, extended continuously at `ε = 0` by `Φ(v, 0) = v - γ J_{\mathrm{phys}}^{-2} v^2`.
-/
def phiMap (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s)
    (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (v : EvenRealBesselSpace s) (ε : ℝ) : EvenRealBesselSpace s :=
  if h : ε ≠ 0 ∧ |ε| ≤ 1 then
    v - invSqDiffScaledOpEps hA s h.1
      ((waveSpeed M ε) • opFEps hA s ε (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v) +
        (waveSpeed M ε) • bilinearGHEps hA (by linarith : (1 / 2 : ℝ) < s) hs_sh h.1 h.2 v v +
        (ε ^ 2) • rescaleTrilinear T h.1 v v v)
  else
    v - (gamma M F G H) • ((physBesselEquiv s 2).symm
      (evenRealInclusion (by linarith : s - 2 ≤ s)
        (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v)))

@[simp]
theorem phiMap_zero (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s)
    (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (v : EvenRealBesselSpace s) :
    phiMap hA hs1 hs_sh T v 0 =
      v - (gamma M F G H) • ((physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s)
          (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v))) := by
  simp [phiMap]

theorem phiMap_of_ne_zero (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs1 : 1 ≤ s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (v : EvenRealBesselSpace s) :
    phiMap hA hs1 hs_sh T v ε =
      v - invSqDiffScaledOpEps hA s hε0
        ((waveSpeed M ε) • opFEps hA s ε (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v) +
          (waveSpeed M ε) • bilinearGHEps hA (by linarith : (1 / 2 : ℝ) < s) hs_sh hε0 hε1 v v +
          (ε ^ 2) • rescaleTrilinear T hε0 v v v) := by
  simp [phiMap, hε0, hε1]

/-- At `ε = 0`, the KdV soliton `σ` is a zero of `Φ(·, 0)`. -/
theorem phiMap_soliton_zero (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs1 : 1 ≤ s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) :
    phiMap hA hs1 hs_sh T (kdvSoliton (gamma M F G H) s) 0 = 0 := by
  rw [phiMap_zero, ← kdvSoliton_eq_mul hA.gamma_ne_zero (by linarith : (1 / 2 : ℝ) < s), sub_self]

/-- Equivalence between `Φ(V, ε) = 0` and `v = ε^2 S_ε V` solving Eq. (1.3)
for `0 < |ε| ≤ 1`. -/
theorem solvesSolitaryEq_iff_phiMap_zero (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ)
    {s : ℝ} (hs1 : 1 ≤ s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (V : EvenRealBesselSpace s) :
    SolvesSolitaryEq hA (by linarith) hs_sh T (waveSpeed M ε)
        ((ε ^ 2) • evenRealDilation s hε0 V) ↔
      phiMap hA hs1 hs_sh T V ε = 0 := by
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  set S := evenRealDilation s hε0
  set R : EvenRealBesselSpace s :=
    (waveSpeed M ε) • opFEps hA s ε (evenRealAlgMul hs12 V V) +
      (waveSpeed M ε) • bilinearGHEps hA hs12 hs_sh hε0 hε1 V V +
      (ε ^ 2) • rescaleTrilinear T hε0 V V V
  have hS_rhs :
      (waveSpeed M ε) • opF hA s (evenRealAlgMul hs12 ((ε ^ 2) • S V) ((ε ^ 2) • S V)) +
        (waveSpeed M ε) • bilinearGH hA hs12 hs_sh ((ε ^ 2) • S V) ((ε ^ 2) • S V) +
        T ((ε ^ 2) • S V) ((ε ^ 2) • S V) ((ε ^ 2) • S V) =
      (ε ^ 4) • S R := by
    have h1 : opF hA s (evenRealAlgMul hs12 ((ε ^ 2) • S V) ((ε ^ 2) • S V)) =
        (ε ^ 4) • S (opFEps hA s ε (evenRealAlgMul hs12 V V)) := by
      dsimp only [S]
      rw [map_smul (evenRealAlgMul hs12), smul_apply,
        map_smul (evenRealAlgMul hs12 (evenRealDilation s hε0 V)),
        ← evenRealAlgMul_evenRealDilation hs12 hε0, map_smul, map_smul,
        evenRealDilation_opFEps, smul_smul, show ε ^ 2 * ε ^ 2 = ε ^ 4 by ring]
    have h2 : bilinearGH hA hs12 hs_sh ((ε ^ 2) • S V) ((ε ^ 2) • S V) =
        (ε ^ 4) • S (bilinearGHEps hA hs12 hs_sh hε0 hε1 V V) := by
      dsimp only [S]
      rw [map_smul (bilinearGH hA hs12 hs_sh), smul_apply,
        map_smul (bilinearGH hA hs12 hs_sh (evenRealDilation s hε0 V)),
        ← evenRealDilation_bilinearGHEps hA hs12 hs_sh hε0 hε1 V V,
        smul_smul, show ε ^ 2 * ε ^ 2 = ε ^ 4 by ring]
    have h3 : T ((ε ^ 2) • S V) ((ε ^ 2) • S V) ((ε ^ 2) • S V) =
        (ε ^ 4) • S ((ε ^ 2) • rescaleTrilinear T hε0 V V V) := by
      dsimp only [S]
      rw [map_smul T, smul_apply, smul_apply,
        map_smul (T (evenRealDilation s hε0 V)), smul_apply,
        map_smul (T (evenRealDilation s hε0 V) (evenRealDilation s hε0 V)),
        ← evenRealDilation_rescaleTrilinear T hε0 V V V, map_smul, smul_smul, smul_smul,
        show ε ^ 2 * ε ^ 2 * ε ^ 2 = ε ^ 4 * ε ^ 2 by ring, ← smul_smul (ε ^ 4) (ε ^ 2)]
    rw [h1, h2, h3]
    simp only [R, map_add, map_smul, smul_add, smul_smul, mul_comm (waveSpeed M ε) (ε ^ 4),
      show ε ^ 4 * ε ^ 2 = ε ^ 6 by ring, add_assoc]
  have hS_lhs : sqDiffOp hA s ε ((ε ^ 2) • S V) = (ε ^ 2) • S (sqDiffOpEps hA s ε V) := by
    rw [map_smul, evenRealDilation_sqDiffOpEps]
  rw [solvesSolitaryEq_iff_sqDiffOp, hS_lhs, hS_rhs, phiMap_of_ne_zero hA hs1 hs_sh T hε0 hε1,
    sub_eq_zero]
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε0
  constructor
  · intro heq
    have h4 : (ε ^ 4) • R = (ε ^ 2) • ((ε ^ 2) • R) := by rw [smul_smul]; ring_nf
    have heq' : S ((ε ^ 2) • sqDiffOpEps hA s ε V) = S ((ε ^ 2) • ((ε ^ 2) • R)) := by
      rw [← h4]; simpa only [map_smul] using heq
    have hsq_eq : sqDiffOpEps hA s ε V = (ε ^ 2) • R :=
      smul_right_injective (EvenRealBesselSpace s) hε2 (S.injective heq')
    have hinv := congrArg (invSqDiffScaledOpEps hA s hε0) hsq_eq
    have hcomp := DFunLike.congr_fun
      (invSqDiffScaledOpEps_comp_sqDiffOpEps hA s hε0) V
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hcomp
    rw [hcomp, map_smul] at hinv
    exact smul_right_injective (EvenRealBesselSpace s) hε2 hinv
  · intro heq
    have hsq := congrArg (sqDiffOpEps hA s ε) heq
    have hcomp := DFunLike.congr_fun
      (sqDiffOpEps_comp_invSqDiffScaledOpEps hA s hε0) R
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hcomp
    rw [hcomp] at hsq
    have h1 := congrArg (fun x ↦ (ε ^ 2) • S x) hsq
    have h4 : (ε ^ 2) • S ((ε ^ 2) • R) = (ε ^ 4) • S R := by
      rw [map_smul, smul_smul]; ring_nf
    rw [h4] at h1; exact h1

/-- Vertical Fréchet derivative `∂_v Φ(v, ε) ∈ H_e^s(ℝ) →L[ℝ] H_e^s(ℝ)`. -/
def phiVertDeriv (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s)
    (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (v : EvenRealBesselSpace s) (ε : ℝ) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  let hs12 : (1 / 2 : ℝ) < s := by linarith
  let Jinv : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
    (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
      (evenRealInclusion (by linarith : s - 2 ≤ s))
  if h : ε ≠ 0 ∧ |ε| ≤ 1 then
    let B := bilinearGHEps hA hs12 hs_sh h.1 h.2
    let Tε := rescaleTrilinear T h.1
    let dAlg := (2 : ℝ) • (evenRealAlgMul hs12 v)
    let dB := B v + B.flip v
    let dT := Tε v v + ((Tε v).comp (ContinuousLinearMap.id ℝ _) + Tε.flip v).flip v
    let dR := (waveSpeed M ε) • (opFEps hA s ε).comp dAlg + (waveSpeed M ε) • dB + (ε ^ 2) • dT
    ContinuousLinearMap.id ℝ (EvenRealBesselSpace s) - (invSqDiffScaledOpEps hA s h.1).comp dR
  else
    ContinuousLinearMap.id ℝ (EvenRealBesselSpace s) -
      (2 * gamma M F G H) • Jinv.comp (evenRealAlgMul hs12 v)

theorem phiVertDeriv_zero (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs1 : 1 ≤ s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (v : EvenRealBesselSpace s) :
    phiVertDeriv hA hs1 hs_sh T v 0 =
      ContinuousLinearMap.id ℝ (EvenRealBesselSpace s) -
        (2 * gamma M F G H) •
          ((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
            (evenRealInclusion (by linarith : s - 2 ≤ s))).comp
          (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v) := by
  simp [phiVertDeriv]

theorem phiVertDeriv_zero_soliton_eq_kdvLinearizedOp
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s)
    (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) :
    phiVertDeriv hA hs1 hs_sh T (kdvSoliton (gamma M F G H) s) 0 = kdvLinearizedOp s := by
  ext1 w
  rw [phiVertDeriv_zero]
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  exact (kdvLinearizedOp_eq_sub_mul hA.gamma_ne_zero (by linarith : (1 / 2 : ℝ) < s) w).symm

theorem phiVertDeriv_of_ne_zero (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs1 : 1 ≤ s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (v w : EvenRealBesselSpace s) :
    phiVertDeriv hA hs1 hs_sh T v ε w =
      w - invSqDiffScaledOpEps hA s hε0
        ((waveSpeed M ε) • opFEps hA s ε
            ((2 : ℝ) • evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v w) +
          (waveSpeed M ε) •
            (bilinearGHEps hA (by linarith : (1 / 2 : ℝ) < s) hs_sh hε0 hε1 v w +
              bilinearGHEps hA (by linarith : (1 / 2 : ℝ) < s) hs_sh hε0 hε1 w v) +
          (ε ^ 2) • (rescaleTrilinear T hε0 v v w + rescaleTrilinear T hε0 v w v +
            rescaleTrilinear T hε0 w v v)) := by
  simp only [phiVertDeriv, dite_eq_left (⟨hε0, hε1⟩ : ε ≠ 0 ∧ |ε| ≤ 1)]
  simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, add_apply,
    smul_apply, ContinuousLinearMap.flip_apply]
  congr 2; congr 1; congr 1
  rw [add_assoc]

/-- Vertical Fréchet differentiability of `Φ(·, ε)` for every `(v, ε) ∈ H_e^s(ℝ) × ℝ`. -/
theorem hasFDerivAt_phiMap (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs1 : 1 ≤ s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    (v : EvenRealBesselSpace s) (ε : ℝ) :
    HasFDerivAt (fun y ↦ phiMap hA hs1 hs_sh T y ε) (phiVertDeriv hA hs1 hs_sh T v ε) v := by
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hAlg : HasFDerivAt (fun y ↦ evenRealAlgMul hs12 y y)
      ((2 : ℝ) • evenRealAlgMul hs12 v) v := by
    have h := ((evenRealAlgMul hs12).hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id v)
    refine h.congr_fderiv ?_
    ext1 w
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, smul_apply, id]
    rw [evenRealAlgMul_comm hs12 w v, two_smul]
  by_cases h : ε ≠ 0 ∧ |ε| ≤ 1
  · have hEq : (fun y ↦ phiMap hA hs1 hs_sh T y ε) =
        fun y ↦ y - invSqDiffScaledOpEps hA s h.1
          ((waveSpeed M ε) • opFEps hA s ε (evenRealAlgMul hs12 y y) +
            (waveSpeed M ε) • bilinearGHEps hA hs12 hs_sh h.1 h.2 y y +
            (ε ^ 2) • rescaleTrilinear T h.1 y y y) :=
      funext fun y ↦ phiMap_of_ne_zero hA hs1 hs_sh T h.1 h.2 y
    rw [hEq]
    set B := bilinearGHEps hA hs12 hs_sh h.1 h.2
    set Tε := rescaleTrilinear T h.1
    have hB : HasFDerivAt (fun y ↦ B y y) (B v + B.flip v) v := by
      have hb := (B.hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id v)
      refine hb.congr_fderiv ?_; ext1 w; simp
    have hT : HasFDerivAt (fun y ↦ Tε y y y)
        (Tε v v + ((Tε v).comp (ContinuousLinearMap.id ℝ _) + Tε.flip v).flip v) v := by
      have ht1 := (Tε.hasFDerivAt (x := v)).clm_apply (hasFDerivAt_id v)
      have ht2 := ht1.clm_apply (hasFDerivAt_id v)
      refine ht2.congr_fderiv ?_; ext1 w; simp
    have h1 := ((opFEps hA s ε).hasFDerivAt.comp v hAlg).const_smul (waveSpeed M ε)
    have h2 := hB.const_smul (waveSpeed M ε)
    have h3 := hT.const_smul (ε ^ 2)
    have hsum := (invSqDiffScaledOpEps hA s h.1).hasFDerivAt.comp v ((h1.add h2).add h3)
    have hsub := (hasFDerivAt_id v).sub hsum
    refine hsub.congr_fderiv ?_
    ext1 w
    simp only [phiVertDeriv, dite_eq_left h, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply]
    have hmul : (2 : ℝ) • evenRealAlgMul hs12 v w =
        evenRealAlgMul hs12 v w + evenRealAlgMul hs12 w v := by
      rw [evenRealAlgMul_comm hs12 w v, two_smul]
    rw [hmul, add_assoc]
  · have hEq : (fun y ↦ phiMap hA hs1 hs_sh T y ε) =
        fun y ↦ y - (gamma M F G H) • ((physBesselEquiv s 2).symm
          (evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs12 y y))) :=
      funext fun y ↦ by simp [phiMap, h]
    rw [hEq]
    set Jinv := (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
      (evenRealInclusion (by linarith : s - 2 ≤ s))
    have hJ : HasFDerivAt (fun y ↦ (gamma M F G H) • Jinv (evenRealAlgMul hs12 y y))
        ((gamma M F G H) • (Jinv.comp ((2 : ℝ) • evenRealAlgMul hs12 v))) v :=
      (Jinv.hasFDerivAt.comp v hAlg).const_smul (gamma M F G H)
    have hsub := (hasFDerivAt_id v).sub hJ
    refine hsub.congr_fderiv ?_
    ext1 w
    simp only [phiVertDeriv, dite_eq_right h, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Jinv, ContinuousLinearEquiv.coe_coe]
    rw [map_smul (evenRealInclusion _), map_smul (physBesselEquiv s 2).symm, smul_smul,
      mul_comm (gamma M F G H) 2]

end PhiMapAndDerivative

section PhiExpansionsAndContinuity

variable {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}

/-- For `β < 1` and `|ε| ≤ 1`, `ε^2 ≤ |ε|^{(3 - 2β)/(2 - β)}`. -/
theorem abs_rpow_sq_le_of_abs_le_one {ε β : ℝ} (hβ : β < 1) (hε : |ε| ≤ 1) :
    ε ^ 2 ≤ |ε| ^ ((3 - 2 * β) / (2 - β)) := by
  have hden : 0 < 2 - β := by linarith
  have hexp_pos : 0 < (3 - 2 * β) / (2 - β) := div_pos (by linarith) hden
  have hexp_le : (3 - 2 * β) / (2 - β) ≤ 2 := by rw [div_le_iff₀ hden]; linarith
  by_cases hε0 : ε = 0
  · subst hε0; simp [Real.zero_rpow hexp_pos.ne']
  · calc ε ^ 2 = |ε| ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      _ ≤ |ε| ^ ((3 - 2 * β) / (2 - β)) :=
          Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hε0) hε hexp_le

private lemma M_zero_ne_zero (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) :
    M 0 ≠ 0 := by
  obtain ⟨m₃, hm₃, hge⟩ := hA.exists_pos_le_waveSpeed_add_M
  have h0 := hge 0 0
  rw [waveSpeed_zero, zero_mul] at h0
  linarith

/-- Uniform quadratic approximation estimate for `invSqDiffScaledOpEps` on `ω_ε F_ε u + ω_ε b`. -/
theorem exists_quad_approx_const
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ K₀ ≥ 0, ∃ K₁ ≥ 0, ∃ K₂ ≥ 0, ∀ ε : ℝ, (hε0 : ε ≠ 0) → |ε| ≤ 1 →
      ∀ u b : EvenRealBesselSpace s,
        ‖invSqDiffScaledOpEps hA s hε0
            ((waveSpeed M ε) • opFEps hA s ε u + (waveSpeed M ε) • b) -
          (gamma M F G H) • ((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
            (evenRealInclusion (by linarith : s - 2 ≤ s))) u‖ ≤
          K₀ * ε ^ 2 * (‖u‖ + ‖b‖) +
          K₁ * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖u‖ +
          K₂ * ‖((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
              (evenRealInclusion (by linarith : s - 2 ≤ s))) b -
            (G 0 * H 0) • ((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
              (evenRealInclusion (by linarith : s - 2 ≤ s))) u‖ := by
  obtain ⟨C_D, hC_D, hD⟩ := exists_norm_invDiffScaledOp_sub_le hA s
  obtain ⟨C_S, hC_S, hS⟩ := exists_norm_invSumOpEps_le hA s
  obtain ⟨C_F, hC_F, hF⟩ := exists_norm_opFEps_le hA s
  obtain ⟨C_Fdiff, hC_Fdiff, hFdiff⟩ := exists_norm_physBessel_inv_two_opFEps_sub_le hA s
  obtain ⟨C_Sdiff, hC_Sdiff, hSdiff⟩ := exists_norm_physBessel_inv_two_invSumOp_sub_le hA s
  set Jinv := (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
    (evenRealInclusion (by linarith : s - 2 ≤ s))
  set W : ℝ := |M 0| + (1 / 2 : ℝ) * |iteratedDeriv 2 M 0|
  set c_M : ℝ := -2 / iteratedDeriv 2 M 0
  set c_sum : ℝ := (2 * M 0)⁻¹
  set K₀ : ℝ := C_D * C_S * W * max C_F 1
  set K₁ : ℝ := |c_M| * C_S * W * C_Fdiff +
    |c_M| * W * |F 0 + G 0 * H 0| * C_Sdiff +
    |c_M| * ((1 / 2 : ℝ) * |iteratedDeriv 2 M 0|) * |c_sum| * |F 0 + G 0 * H 0| * ‖Jinv‖
  set K₂ : ℝ := |c_M| * W * C_S
  refine ⟨K₀, by positivity, K₁, by positivity, K₂, by positivity, fun ε hε0 hε1 u b ↦ ?_⟩
  have hω : |waveSpeed M ε| ≤ W := by
    rw [waveSpeed_def]
    have hε2 : |ε| ^ 2 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg ε) hε1 (n := 2)
    have htri := abs_sub (M 0) ((1 / 2 : ℝ) * iteratedDeriv 2 M 0 * ε ^ 2)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow] at htri
    have hterm : (1 / 2 : ℝ) * |iteratedDeriv 2 M 0| * |ε| ^ 2 ≤
        (1 / 2 : ℝ) * |iteratedDeriv 2 M 0| :=
      mul_le_of_le_one_right (by positivity) hε2
    dsimp only [W]
    linarith only [htri, hterm]
  have hω_sub : |waveSpeed M ε - M 0| ≤ (1 / 2 : ℝ) * |iteratedDeriv 2 M 0| * ε ^ 2 := by
    rw [waveSpeed_sub_M0, abs_neg, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
  set Sε := invSumOpEps hA s ε
  set Dε := invDiffScaledOpEps hA s hε0
  set ω := waveSpeed M ε
  set x := ω • opFEps hA s ε u + ω • b
  set t1 := (Dε - c_M • Jinv) (Sε x)
  set t2 := (c_M * ω) • Sε (Jinv (opFEps hA s ε u) - (F 0) • Jinv u)
  set t3 := (c_M * ω) • Sε (Jinv b - (G 0 * H 0) • Jinv u)
  set t4 := (c_M * ω * (F 0 + G 0 * H 0)) • (Jinv (Sε u) - c_sum • Jinv u)
  set t5 := (c_M * (ω - M 0) * c_sum * (F 0 + G 0 * H 0)) • Jinv u
  have hsplit : invSqDiffScaledOpEps hA s hε0 x - (gamma M F G H) • Jinv u =
      t1 + t2 + t3 + t4 + t5 := by
    have hJ_S : Jinv (Sε x) = ω • Sε (Jinv (opFEps hA s ε u)) + ω • Sε (Jinv b) := by
      have hcomm := invSumOpEps_physBessel_inv_two_comm hA s ε x
      change invSumOpEps hA s ε (Jinv x) =
        (physBesselEquiv s 2).symm (evenRealInclusion _ (invSumOpEps hA s ε x)) at hcomm
      have h1 : Jinv (Sε x) = Sε (Jinv x) := by
        dsimp only [Jinv, Sε]
        exact hcomm.symm
      rw [h1]
      simp only [x, map_add, map_smul]
    have hJ_Su : Jinv (Sε u) = Sε (Jinv u) := by
      dsimp only [Jinv, Sε]
      exact (invSumOpEps_physBessel_inv_two_comm hA s ε u).symm
    have hgamma : c_M * M 0 * c_sum * (F 0 + G 0 * H 0) = gamma M F G H := by
      dsimp only [c_M, c_sum]
      rw [gamma_def]
      field_simp [M_zero_ne_zero hA, hA.iteratedDeriv_two_M_zero_neg.ne]
    rw [invSqDiffScaledOpEps_def, ContinuousLinearMap.comp_apply]
    dsimp only [t1, t2, t3, t4, t5]
    rw [sub_apply, smul_apply, hJ_S, hJ_Su]
    simp only [map_sub, map_smul, smul_add, smul_sub, smul_smul]
    rw [← hgamma]
    have hsc1 : (c_M * ω * (F 0 + G 0 * H 0)) • Sε (Jinv u) =
        (c_M * ω * F 0) • Sε (Jinv u) + (c_M * ω * (G 0 * H 0)) • Sε (Jinv u) := by
      rw [← add_smul]; congr 1; ring
    have hsc2 : (c_M * ω * (F 0 + G 0 * H 0) * c_sum) • Jinv u =
        (c_M * (ω - M 0) * c_sum * (F 0 + G 0 * H 0)) • Jinv u +
          (c_M * M 0 * c_sum * (F 0 + G 0 * H 0)) • Jinv u := by
      rw [← add_smul]; congr 1; ring
    rw [hsc1, hsc2]
    abel
  have ht1 : ‖t1‖ ≤ K₀ * ε ^ 2 * (‖u‖ + ‖b‖) := by
    have h1 := (Dε - c_M • Jinv).le_of_opNorm_le (hD ε hε0) (Sε x)
    have h2 := Sε.le_of_opNorm_le (hS ε) x
    have hx : ‖x‖ ≤ W * max C_F 1 * (‖u‖ + ‖b‖) := by
      have hFu : ‖opFEps hA s ε u‖ ≤ C_F * ‖u‖ := (opFEps hA s ε).le_of_opNorm_le (hF ε) u
      calc ‖x‖ ≤ ‖ω • opFEps hA s ε u‖ + ‖ω • b‖ := norm_add_le _ _
        _ = |ω| * ‖opFEps hA s ε u‖ + |ω| * ‖b‖ := by simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ W * (C_F * ‖u‖) + W * ‖b‖ := by gcongr
        _ ≤ W * (max C_F 1 * ‖u‖) + W * (max C_F 1 * ‖b‖) := by
            gcongr
            · exact le_max_left _ _
            · exact le_mul_of_one_le_left (norm_nonneg b) (le_max_right _ _)
        _ = W * max C_F 1 * (‖u‖ + ‖b‖) := by ring
    calc ‖t1‖ ≤ C_D * ε ^ 2 * ‖Sε x‖ := h1
      _ ≤ C_D * ε ^ 2 * (C_S * ‖x‖) := by gcongr
      _ ≤ C_D * ε ^ 2 * (C_S * (W * max C_F 1 * (‖u‖ + ‖b‖))) := by gcongr
      _ = K₀ * ε ^ 2 * (‖u‖ + ‖b‖) := by dsimp only [K₀]; ring
  have ht2 : ‖t2‖ ≤ (|c_M| * C_S * W * C_Fdiff) * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖u‖ := by
    have hF_J : Jinv (opFEps hA s ε u) - (F 0) • Jinv u =
        (Jinv.comp (opFEps hA s ε - (F 0) • ContinuousLinearMap.id ℝ _)) u := by simp
    have h1 := Sε.le_of_opNorm_le (hS ε) (Jinv (opFEps hA s ε u) - (F 0) • Jinv u)
    have h2 := (Jinv.comp (opFEps hA s ε - (F 0) • ContinuousLinearMap.id ℝ _)).le_of_opNorm_le
      (hFdiff ε hε1) u
    rw [← hF_J] at h2
    calc ‖t2‖ = |c_M * ω| * ‖Sε (Jinv (opFEps hA s ε u) - (F 0) • Jinv u)‖ := by
          dsimp only [t2]; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|c_M| * W) * (C_S * (C_Fdiff * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖u‖)) := by
          rw [abs_mul]; gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 hC_S)
      _ = (|c_M| * C_S * W * C_Fdiff) * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖u‖ := by ring
  have ht3 : ‖t3‖ ≤ K₂ * ‖Jinv b - (G 0 * H 0) • Jinv u‖ := by
    have h1 := Sε.le_of_opNorm_le (hS ε) (Jinv b - (G 0 * H 0) • Jinv u)
    calc ‖t3‖ = |c_M * ω| * ‖Sε (Jinv b - (G 0 * H 0) • Jinv u)‖ := by
          dsimp only [t3]; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|c_M| * W) * (C_S * ‖Jinv b - (G 0 * H 0) • Jinv u‖) := by
          rw [abs_mul]; gcongr
      _ = K₂ * ‖Jinv b - (G 0 * H 0) • Jinv u‖ := by dsimp only [K₂]; ring
  have ht4 : ‖t4‖ ≤ (|c_M| * W * |F 0 + G 0 * H 0| * C_Sdiff) *
      |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖u‖ := by
    have hS_J : Jinv (Sε u) - c_sum • Jinv u =
        (Jinv.comp (Sε - c_sum • ContinuousLinearMap.id ℝ _)) u := by simp
    have h1 := (Jinv.comp (Sε - c_sum • ContinuousLinearMap.id ℝ _)).le_of_opNorm_le
      (hSdiff ε hε1) u
    rw [← hS_J] at h1
    calc ‖t4‖ = |c_M * ω * (F 0 + G 0 * H 0)| * ‖Jinv (Sε u) - c_sum • Jinv u‖ := by
          dsimp only [t4]; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|c_M| * W * |F 0 + G 0 * H 0|) * (C_Sdiff * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖u‖) := by
          rw [abs_mul, abs_mul]; gcongr
      _ = (|c_M| * W * |F 0 + G 0 * H 0| * C_Sdiff) * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖u‖ := by
          ring
  have ht5 : ‖t5‖ ≤
      (|c_M| * ((1 / 2 : ℝ) * |iteratedDeriv 2 M 0|) * |c_sum| * |F 0 + G 0 * H 0| * ‖Jinv‖) *
        |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖u‖ := by
    have hJu := Jinv.le_opNorm u
    have hε_rpow : ε ^ 2 ≤ |ε| ^ ((3 - 2 * β) / (2 - β)) :=
      abs_rpow_sq_le_of_abs_le_one hA.beta_lt_one hε1
    calc ‖t5‖ = |c_M * (ω - M 0) * c_sum * (F 0 + G 0 * H 0)| * ‖Jinv u‖ := by
          dsimp only [t5]; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|c_M| * ((1 / 2 : ℝ) * |iteratedDeriv 2 M 0| * ε ^ 2) * |c_sum| * |F 0 + G 0 * H 0|) *
            (‖Jinv‖ * ‖u‖) := by
          rw [abs_mul, abs_mul, abs_mul]; gcongr
      _ ≤ (|c_M| * ((1 / 2 : ℝ) * |iteratedDeriv 2 M 0| * |ε| ^ ((3 - 2 * β) / (2 - β))) *
            |c_sum| * |F 0 + G 0 * H 0|) * (‖Jinv‖ * ‖u‖) := by gcongr
      _ = (|c_M| * ((1 / 2 : ℝ) * |iteratedDeriv 2 M 0|) * |c_sum| * |F 0 + G 0 * H 0| *
            ‖Jinv‖) * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖u‖ := by ring
  dsimp only [Jinv]
  rw [hsplit]
  calc ‖t1 + t2 + t3 + t4 + t5‖
      ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ + ‖t5‖ := by
        linarith only [norm_add_le (t1 + t2 + t3 + t4) t5, norm_add_le (t1 + t2 + t3) t4,
          norm_add_le (t1 + t2) t3, norm_add_le t1 t2]
    _ ≤ K₀ * ε ^ 2 * (‖u‖ + ‖b‖) + K₁ * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖u‖ +
          K₂ * ‖Jinv b - (G 0 * H 0) • Jinv u‖ := by
        dsimp only [K₁]; linarith only [ht1, ht2, ht3, ht4, ht5]

private lemma norm_trilinear_diff_soliton_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Tε : E →L[ℝ] E →L[ℝ] E →L[ℝ] E) (hTε : ∀ f g h, ‖Tε f g h‖ ≤ ‖Tε‖ * ‖f‖ * ‖g‖ * ‖h‖)
    {C_T ε sₜ R_v : ℝ} (hC_T : 0 ≤ C_T) (hTn : ‖Tε‖ ≤ C_T * |ε| ^ (-sₜ))
    {v σ : E} (hv : ‖v‖ ≤ R_v) :
    ‖Tε v v v - Tε σ σ σ‖ ≤
      C_T * |ε| ^ (-sₜ) * (R_v ^ 2 + R_v * ‖σ‖ + ‖σ‖ ^ 2) * ‖v - σ‖ := by
  have hR : 0 ≤ R_v := (norm_nonneg v).trans hv
  have ha : 0 ≤ C_T * |ε| ^ (-sₜ) := mul_nonneg hC_T (Real.rpow_nonneg (abs_nonneg ε) _)
  have hdiff_T : Tε v v v - Tε σ σ σ = Tε (v - σ) v v + Tε σ (v - σ) v + Tε σ σ (v - σ) := by
    simp only [map_sub, sub_apply]; abel
  have h1 : ‖Tε (v - σ) v v‖ ≤ C_T * |ε| ^ (-sₜ) * ‖v - σ‖ * R_v * R_v := by
    have ha1 := (hTε (v - σ) v v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
          (norm_nonneg _)) (norm_nonneg _))
    have ha2 : C_T * |ε| ^ (-sₜ) * ‖v - σ‖ * ‖v‖ * ‖v‖ ≤
        C_T * |ε| ^ (-sₜ) * ‖v - σ‖ * R_v * R_v :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv (mul_nonneg ha (norm_nonneg _))) hv
        (norm_nonneg _) (mul_nonneg (mul_nonneg ha (norm_nonneg _)) hR)
    exact ha1.trans ha2
  have h2 : ‖Tε σ (v - σ) v‖ ≤ C_T * |ε| ^ (-sₜ) * ‖σ‖ * ‖v - σ‖ * R_v := by
    have ha1 := (hTε σ (v - σ) v).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
          (norm_nonneg _)) (norm_nonneg _))
    have ha2 : C_T * |ε| ^ (-sₜ) * ‖σ‖ * ‖v - σ‖ * ‖v‖ ≤
        C_T * |ε| ^ (-sₜ) * ‖σ‖ * ‖v - σ‖ * R_v :=
      mul_le_mul_of_nonneg_left hv (mul_nonneg (mul_nonneg ha (norm_nonneg _)) (norm_nonneg _))
    exact ha1.trans ha2
  have h3 : ‖Tε σ σ (v - σ)‖ ≤ C_T * |ε| ^ (-sₜ) * ‖σ‖ * ‖σ‖ * ‖v - σ‖ :=
    (hTε σ σ (v - σ)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
          (norm_nonneg _)) (norm_nonneg _))
  rw [hdiff_T]
  have htri : ‖Tε (v - σ) v v + Tε σ (v - σ) v + Tε σ σ (v - σ)‖ ≤
      ‖Tε (v - σ) v v‖ + ‖Tε σ (v - σ) v‖ + ‖Tε σ σ (v - σ)‖ :=
    (norm_add_le (Tε (v - σ) v v + Tε σ (v - σ) v) (Tε σ σ (v - σ))).trans
      (add_le_add (norm_add_le (Tε (v - σ) v v) (Tε σ (v - σ) v)) le_rfl)
  have hsum : C_T * |ε| ^ (-sₜ) * ‖v - σ‖ * R_v * R_v +
        C_T * |ε| ^ (-sₜ) * ‖σ‖ * ‖v - σ‖ * R_v +
        C_T * |ε| ^ (-sₜ) * ‖σ‖ * ‖σ‖ * ‖v - σ‖ =
      C_T * |ε| ^ (-sₜ) * (R_v ^ 2 + R_v * ‖σ‖ + ‖σ‖ ^ 2) * ‖v - σ‖ := by ring
  exact htri.trans ((add_le_add (add_le_add h1 h2) h3).trans_eq hsum)

private lemma norm_inv_smul_trilinear_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {C_inv : ℝ} (ε : ℝ) (hC_inv : 0 ≤ C_inv) (hL : ‖L‖ ≤ C_inv) (x y : E) :
    ‖L ((ε ^ 2) • x)‖ ≤ C_inv * (ε ^ 2 * ‖x - y‖ + ε ^ 2 * ‖y‖) := by
  have hop := L.le_of_opNorm_le hL ((ε ^ 2) • x)
  have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := norm_le_norm_sub_add x y
  have hsm : ‖(ε ^ 2) • x‖ = ε ^ 2 * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_sq]
  have hnorm : ‖(ε ^ 2) • x‖ ≤ ε ^ 2 * ‖x - y‖ + ε ^ 2 * ‖y‖ :=
    hsm ▸ (mul_le_mul_of_nonneg_left htri (sq_nonneg ε)).trans_eq (mul_add _ _ _)
  exact hop.trans (mul_le_mul_of_nonneg_left hnorm hC_inv)

private lemma combine_phiMap_real_bound
    {K₀ K₁ K₂ K_alg C_B C_Bsol C_JB C_inv C_T R_v σ_n diff_n Tσ_n
      ε_sq ε_β ε_sh ε_m ε_st u_n b_n jb_n T_n inv_T_n q_n : ℝ}
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK_alg : 0 ≤ K_alg)
    (hC_B : 0 ≤ C_B) (hC_Bsol : 0 ≤ C_Bsol) (hC_inv : 0 ≤ C_inv)
    (hC_T : 0 ≤ C_T) (hR : 0 ≤ R_v) (hσ : 0 ≤ σ_n) (hdiff : 0 ≤ diff_n) (hTσ : 0 ≤ Tσ_n)
    (hεβ_nn : 0 ≤ ε_β) (hεm_nn : 0 ≤ ε_m) (hεsq_nn : 0 ≤ ε_sq)
    (hε2_rpow : ε_sq ≤ ε_β) (hε_sh : ε_sq * ε_sh ≤ ε_m) (hε_st : ε_sq * ε_st ≤ ε_m)
    (hu : u_n ≤ K_alg * R_v ^ 2) (hb : b_n ≤ C_Bsol * R_v + C_B * ε_sh * R_v * diff_n)
    (hjb : jb_n ≤ C_JB * ε_β * R_v ^ 2)
    (hT_le : T_n ≤ C_T * ε_st * (R_v ^ 2 + R_v * σ_n + σ_n ^ 2) * diff_n)
    (hinv_T : inv_T_n ≤ C_inv * (ε_sq * T_n + ε_sq * Tσ_n))
    (hq : q_n ≤ K₀ * ε_sq * (u_n + b_n) + K₁ * ε_β * u_n + K₂ * jb_n) :
    q_n + inv_T_n ≤
      max (K₀ * (K_alg * R_v ^ 2 + C_Bsol * R_v) + K₁ * (K_alg * R_v ^ 2) + K₂ * (C_JB * R_v ^ 2))
          (max (K₀ * C_B * R_v + C_inv * C_T * (R_v ^ 2 + R_v * σ_n + σ_n ^ 2)) C_inv) *
        (ε_β + ε_m * diff_n + ε_sq * Tσ_n) := by
  set A₁ := K₀ * (K_alg * R_v ^ 2 + C_Bsol * R_v) + K₁ * (K_alg * R_v ^ 2) + K₂ * (C_JB * R_v ^ 2)
  set A₂ := K₀ * C_B * R_v + C_inv * C_T * (R_v ^ 2 + R_v * σ_n + σ_n ^ 2)
  set A₃ := C_inv
  have hK0 : K₀ * ε_sq * (u_n + b_n) ≤
      K₀ * (K_alg * R_v ^ 2 + C_Bsol * R_v) * ε_β + (K₀ * C_B * R_v) * ε_m * diff_n := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hu hb) (mul_nonneg hK₀ hεsq_nn)
    have h2 : K₀ * ε_sq * (K_alg * R_v ^ 2 + (C_Bsol * R_v + C_B * ε_sh * R_v * diff_n)) =
        K₀ * (K_alg * R_v ^ 2 + C_Bsol * R_v) * ε_sq +
        (K₀ * C_B * R_v) * (ε_sq * ε_sh) * diff_n := by ring
    have h0 : 0 ≤ K_alg * R_v ^ 2 + C_Bsol * R_v :=
      add_nonneg (mul_nonneg hK_alg (sq_nonneg R_v)) (mul_nonneg hC_Bsol hR)
    have h3 : K₀ * (K_alg * R_v ^ 2 + C_Bsol * R_v) * ε_sq ≤
        K₀ * (K_alg * R_v ^ 2 + C_Bsol * R_v) * ε_β :=
      mul_le_mul_of_nonneg_left hε2_rpow (mul_nonneg hK₀ h0)
    have h4 : (K₀ * C_B * R_v) * (ε_sq * ε_sh) * diff_n ≤ (K₀ * C_B * R_v) * ε_m * diff_n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hε_sh (mul_nonneg (mul_nonneg hK₀ hC_B) hR)) hdiff
    linarith only [h1, h2, h3, h4]
  have hK1 : K₁ * ε_β * u_n ≤ K₁ * (K_alg * R_v ^ 2) * ε_β :=
    (mul_le_mul_of_nonneg_left hu (mul_nonneg hK₁ hεβ_nn)).trans_eq (by ring)
  have hK2 : K₂ * jb_n ≤ K₂ * (C_JB * R_v ^ 2) * ε_β :=
    (mul_le_mul_of_nonneg_left hjb hK₂).trans_eq (by ring)
  have hT' : inv_T_n ≤ C_inv * C_T * (R_v ^ 2 + R_v * σ_n + σ_n ^ 2) * ε_m * diff_n +
      C_inv * (ε_sq * Tσ_n) := by
    have hcoeff : 0 ≤ C_T * (R_v ^ 2 + R_v * σ_n + σ_n ^ 2) :=
      mul_nonneg hC_T (add_nonneg (add_nonneg (sq_nonneg R_v) (mul_nonneg hR hσ)) (sq_nonneg σ_n))
    have h4 : ε_sq * T_n ≤ C_T * (R_v ^ 2 + R_v * σ_n + σ_n ^ 2) * (ε_sq * ε_st) * diff_n :=
      (mul_le_mul_of_nonneg_left hT_le hεsq_nn).trans_eq (by ring)
    have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_st hcoeff) hdiff
    have h6 : inv_T_n ≤
        C_inv * (C_T * (R_v ^ 2 + R_v * σ_n + σ_n ^ 2) * (ε_sq * ε_st) * diff_n +
          ε_sq * Tσ_n) :=
      hinv_T.trans (mul_le_mul_of_nonneg_left (add_le_add h4 le_rfl) hC_inv)
    have h7 : C_inv * (C_T * (R_v ^ 2 + R_v * σ_n + σ_n ^ 2) * (ε_sq * ε_st) * diff_n +
        ε_sq * Tσ_n) ≤ C_inv * (C_T * (R_v ^ 2 + R_v * σ_n + σ_n ^ 2) * ε_m * diff_n +
        ε_sq * Tσ_n) := mul_le_mul_of_nonneg_left (add_le_add h5 le_rfl) hC_inv
    exact (h6.trans h7).trans_eq (by ring)
  have hM1 := mul_le_mul_of_nonneg_right (le_max_left A₁ (max A₂ A₃)) hεβ_nn
  have hM2 := mul_le_mul_of_nonneg_right
    ((le_max_left A₂ A₃).trans (le_max_right A₁ (max A₂ A₃))) (mul_nonneg hεm_nn hdiff)
  have hM3 := mul_le_mul_of_nonneg_right
    ((le_max_right A₂ A₃).trans (le_max_right A₁ (max A₂ A₃))) (mul_nonneg hεsq_nn hTσ)
  linarith only [hq, hK0, hK1, hK2, hT', hM1, hM2, hM3]

private lemma norm_phiMap_sub_eq {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s) (hs_sh : sₕ / 2 ≤ s)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (v : EvenRealBesselSpace s) :
    ‖phiMap hA hs1 hs_sh T v ε - phiMap hA hs1 hs_sh T v 0‖ ≤
      ‖invSqDiffScaledOpEps hA s hε0
          ((waveSpeed M ε) • opFEps hA s ε
              (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v) +
            (waveSpeed M ε) • bilinearGHEps hA (by linarith : (1 / 2 : ℝ) < s) hs_sh hε0 hε1 v v) -
        (gamma M F G H) • ((physBesselEquiv s 2).symm
          (evenRealInclusion (by linarith : s - 2 ≤ s)
            (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v)))‖ +
      ‖invSqDiffScaledOpEps hA s hε0 ((ε ^ 2) • rescaleTrilinear T hε0 v v v)‖ := by
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  set u := evenRealAlgMul hs12 v v
  set b := bilinearGHEps hA hs12 hs_sh hε0 hε1 v v
  set q := invSqDiffScaledOpEps hA s hε0 ((waveSpeed M ε) • opFEps hA s ε u + (waveSpeed M ε) • b)
  set r := invSqDiffScaledOpEps hA s hε0 ((ε ^ 2) • rescaleTrilinear T hε0 v v v)
  set j := (gamma M F G H) • ((physBesselEquiv s 2).symm
    (evenRealInclusion (by linarith : s - 2 ≤ s) u))
  have h1 : phiMap hA hs1 hs_sh T v ε = v - (q + r) := by
    rw [phiMap_of_ne_zero hA hs1 hs_sh T hε0 hε1]
    change v - invSqDiffScaledOpEps hA s hε0
        (((waveSpeed M ε) • opFEps hA s ε u + (waveSpeed M ε) • b) +
          (ε ^ 2) • rescaleTrilinear T hε0 v v v) = v - (q + r)
    rw [map_add]
  have h2 : phiMap hA hs1 hs_sh T v 0 = v - j := phiMap_zero hA hs1 hs_sh T v
  have heq : phiMap hA hs1 hs_sh T v ε - phiMap hA hs1 hs_sh T v 0 = -(q - j) - r := by
    rw [h1, h2]; abel
  rw [heq]
  exact (norm_sub_le (-(q - j)) r).trans_eq (by rw [norm_neg])

/-- **Sharp quantitative expansion (Eq. (4.2))**:
for `1 ≤ s`, `sₕ ≤ 2`, `0 < |ε| ≤ 1`, and `‖v - σ‖ ≤ 1`,
`‖Φ(v, ε) - Φ(v, 0)‖ ≤ C * (|ε|^{(3-2β)/(2-β)} + |ε|^{2 - max(sₕ, sₜ)} ‖v - σ‖ + ε^2 ‖T_ε(σ,σ,σ)‖)`.
-/
theorem exists_norm_phiMap_sub_kdv_le
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s) (hsₕ2 : sₕ ≤ 2)
    {sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp (gamma M F G H) sₜ T) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε0 : ε ≠ 0) → (hε1 : |ε| ≤ 1) → ∀ v : EvenRealBesselSpace s,
      ‖v - kdvSoliton (gamma M F G H) s‖ ≤ 1 →
      ‖phiMap hA hs1 (by linarith : sₕ / 2 ≤ s) T v ε -
          phiMap hA hs1 (by linarith : sₕ / 2 ≤ s) T v 0‖ ≤
        C * (|ε| ^ ((3 - 2 * β) / (2 - β)) +
          |ε| ^ (2 - max sₕ sₜ) * ‖v - kdvSoliton (gamma M F G H) s‖ +
          ε ^ 2 * ‖rescaleTrilinear T hε0 (kdvSoliton (gamma M F G H) s)
            (kdvSoliton (gamma M F G H) s) (kdvSoliton (gamma M F G H) s)‖) := by
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hs_sh : sₕ / 2 ≤ s := by linarith
  set γ := gamma M F G H
  set σ := kdvSoliton γ s
  obtain ⟨K₀, hK₀, K₁, hK₁, K₂, hK₂, hQ⟩ := exists_quad_approx_const hA s
  obtain ⟨C_B, hC_B, hB⟩ := exists_norm_bilinearGHEps_le hA hs12 hs_sh
  obtain ⟨C_Bsol, hC_Bsol, hBsol⟩ := exists_norm_bilinearGHEps_soliton_le hA hs12 hs_sh γ
  obtain ⟨C_JB, _hC_JB, hJB⟩ := exists_norm_physBessel_inv_two_bilinearGHEps_sub_le hA hs1 hsₕ2
  obtain ⟨C_inv, hC_inv, hinv⟩ := exists_norm_invSqDiffScaledOp_le hA s
  obtain ⟨C_T, hC_T, hTnorm⟩ := hT.exists_opNorm_bound
  set K_alg : ℝ := selbergTesfahunConst s s (-s)
  have hK_alg : 0 ≤ K_alg := selbergTesfahunConst_nonneg _ _ _
  set R_v : ℝ := ‖σ‖ + 1
  set A₁ : ℝ := K₀ * (K_alg * R_v ^ 2 + C_Bsol * R_v) + K₁ * (K_alg * R_v ^ 2) +
    K₂ * (C_JB * R_v ^ 2)
  set A₂ : ℝ := K₀ * C_B * R_v + C_inv * C_T * (R_v ^ 2 + R_v * ‖σ‖ + ‖σ‖ ^ 2)
  have hC_nn : 0 ≤ max A₁ (max A₂ C_inv) := le_max_of_le_right (le_max_of_le_right hC_inv)
  refine ⟨max A₁ (max A₂ C_inv), hC_nn, fun ε hε0 hε1 v hv ↦ ?_⟩
  have hv_norm : ‖v‖ ≤ R_v := by
    have := norm_le_norm_sub_add v σ; dsimp only [R_v]; linarith only [this, hv]
  have hε_pos : 0 < |ε| := abs_pos.mpr hε0
  have hε2_rpow : ε ^ 2 ≤ |ε| ^ ((3 - 2 * β) / (2 - β)) :=
    abs_rpow_sq_le_of_abs_le_one hA.beta_lt_one hε1
  have hε_sh : |ε| ^ (2 - sₕ) ≤ |ε| ^ (2 - max sₕ sₜ) := by
    rw [show 2 - sₕ = (2 : ℝ) + (-sₕ) by ring]
    exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by linarith [le_max_left sₕ sₜ])
  have hε_st : |ε| ^ (2 - sₜ) ≤ |ε| ^ (2 - max sₕ sₜ) :=
    Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by linarith [le_max_right sₕ sₜ])
  have hε2_mul_sh : ε ^ 2 * |ε| ^ (-sₕ) = |ε| ^ (2 - sₕ) := by
    rw [← sq_abs ε, ← Real.rpow_natCast |ε| 2, ← Real.rpow_add hε_pos, Nat.cast_ofNat,
      sub_eq_add_neg]
  have hε2_mul_st : ε ^ 2 * |ε| ^ (-sₜ) = |ε| ^ (2 - sₜ) := by
    rw [← sq_abs ε, ← Real.rpow_natCast |ε| 2, ← Real.rpow_add hε_pos, Nat.cast_ofNat,
      sub_eq_add_neg]
  set u := evenRealAlgMul hs12 v v
  set b := bilinearGHEps hA hs12 hs_sh hε0 hε1 v v
  set Tε := rescaleTrilinear T hε0
  set Jinv := (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
    (evenRealInclusion (by linarith : s - 2 ≤ s))
  have hRv_nn : 0 ≤ R_v := add_nonneg (norm_nonneg σ) zero_le_one
  have hu : ‖u‖ ≤ K_alg * R_v ^ 2 := by
    have h1 := norm_evenRealAlgMul_le hs12 v v
    have h2 : K_alg * ‖v‖ * ‖v‖ ≤ K_alg * R_v * R_v :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv_norm hK_alg) hv_norm (norm_nonneg _)
        (mul_nonneg hK_alg hRv_nn)
    exact h1.trans (h2.trans_eq (by ring))
  have hb : ‖b‖ ≤ C_Bsol * R_v + C_B * |ε| ^ (-sₕ) * R_v * ‖v - σ‖ := by
    have hsplit_b : b = bilinearGHEps hA hs12 hs_sh hε0 hε1 v σ +
        bilinearGHEps hA hs12 hs_sh hε0 hε1 v (v - σ) := by
      dsimp only [b]; rw [← map_add (bilinearGHEps hA hs12 hs_sh hε0 hε1 v), add_sub_cancel]
    have h1 : ‖bilinearGHEps hA hs12 hs_sh hε0 hε1 v σ‖ ≤ C_Bsol * R_v :=
      (hBsol ε hε0 hε1 v).trans (mul_le_mul_of_nonneg_left hv_norm hC_Bsol)
    have h2 : ‖bilinearGHEps hA hs12 hs_sh hε0 hε1 v (v - σ)‖ ≤
        C_B * |ε| ^ (-sₕ) * R_v * ‖v - σ‖ :=
      (hB ε hε0 hε1 v (v - σ)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv_norm (mul_nonneg hC_B (Real.rpow_nonneg (abs_nonneg ε) _)))
        (norm_nonneg _))
    rw [hsplit_b]; exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hJb : ‖Jinv b - (G 0 * H 0) • Jinv u‖ ≤
      C_JB * |ε| ^ ((3 - 2 * β) / (2 - β)) * R_v ^ 2 := by
    have h1 := hJB ε hε0 hε1 v v
    have hc : 0 ≤ C_JB * |ε| ^ ((3 - 2 * β) / (2 - β)) :=
      mul_nonneg _hC_JB (Real.rpow_nonneg (abs_nonneg ε) _)
    have h2 : C_JB * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ * ‖v‖ ≤
        C_JB * |ε| ^ ((3 - 2 * β) / (2 - β)) * R_v * R_v :=
      mul_le_mul (mul_le_mul_of_nonneg_left hv_norm hc) hv_norm (norm_nonneg _)
        (mul_nonneg hc hRv_nn)
    exact h1.trans (h2.trans_eq (by ring))
  have hTdiff := norm_trilinear_diff_soliton_le Tε
    (norm_rescaleTrilinear_le T hε0) hC_T (hTnorm ε hε0 hε1) hv_norm (σ := σ)
  have hinv_T := norm_inv_smul_trilinear_le (invSqDiffScaledOpEps hA s hε0) ε hC_inv
    (hinv ε hε0 hε1) (Tε v v v) (Tε σ σ σ)
  have hnorm_tot := norm_phiMap_sub_eq hA hs1 hs_sh T hε0 hε1 v
  have hQ_bound := hQ ε hε0 hε1 u b
  have hcomb := combine_phiMap_real_bound hK₀ hK₁ hK₂ hK_alg hC_B hC_Bsol hC_inv hC_T
    hRv_nn (norm_nonneg σ) (norm_nonneg (v - σ))
    (norm_nonneg (Tε σ σ σ)) (Real.rpow_nonneg (abs_nonneg ε) _)
    (Real.rpow_nonneg (abs_nonneg ε) _) (sq_nonneg ε) hε2_rpow
    (hε2_mul_sh ▸ hε_sh) (hε2_mul_st ▸ hε_st) hu hb hJb hTdiff hinv_T hQ_bound
  exact hnorm_tot.trans hcomb

/-- Basepoint residual bound at `v = σ`:
`‖Φ(σ, ε)‖ ≤ C * (|ε|^{(3-2β)/(2-β)} + ε^2 ‖T_ε(σ,σ,σ)‖)` for `0 < |ε| ≤ 1`. -/
theorem exists_norm_phiMap_soliton_le
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s) (hsₕ2 : sₕ ≤ 2)
    {sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp (gamma M F G H) sₜ T) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε0 : ε ≠ 0) → (hε1 : |ε| ≤ 1) →
      ‖phiMap hA hs1 (by linarith : sₕ / 2 ≤ s) T (kdvSoliton (gamma M F G H) s) ε‖ ≤
        C * (|ε| ^ ((3 - 2 * β) / (2 - β)) +
          ε ^ 2 * ‖rescaleTrilinear T hε0 (kdvSoliton (gamma M F G H) s)
            (kdvSoliton (gamma M F G H) s) (kdvSoliton (gamma M F G H) s)‖) := by
  obtain ⟨C, hC, h⟩ := exists_norm_phiMap_sub_kdv_le hA hs1 hsₕ2 hT
  refine ⟨C, hC, fun ε hε0 hε1 ↦ ?_⟩
  have h0 := h ε hε0 hε1 (kdvSoliton (gamma M F G H) s) (by simp)
  rw [phiMap_soliton_zero, sub_zero, sub_self, norm_zero, mul_zero, add_zero] at h0
  exact h0

/-- Continuity of the basepoint slice `ε ↦ Φ(σ, ε)` at `ε = 0`. -/
theorem continuousAt_phiMap_soliton
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s) (hsₕ2 : sₕ ≤ 2)
    {sₜ : ℝ}
    {T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s}
    (hT : IsAdmissibleTrilinearOp (gamma M F G H) sₜ T) :
    ContinuousAt (fun ε : ℝ ↦
      phiMap hA hs1 (by linarith : sₕ / 2 ≤ s) T (kdvSoliton (gamma M F G H) s) ε) 0 := by
  set γ := gamma M F G H
  set σ := kdvSoliton γ s
  obtain ⟨C, hC, hbound⟩ := exists_norm_phiMap_soliton_le hA hs1 hsₕ2 hT
  have hβ_pos : 0 < (3 - 2 * β) / (2 - β) := div_pos (by linarith [hA.beta_lt_one])
    (by linarith [hA.beta_lt_one])
  have hlim1 : Tendsto (fun ε : ℝ ↦ |ε| ^ ((3 - 2 * β) / (2 - β))) (𝓝 0) (𝓝 0) := by
    have h1 := ((continuous_abs.tendsto (0 : ℝ)).rpow_const (Or.inr hβ_pos.le))
    simpa [Real.zero_rpow hβ_pos.ne'] using h1
  have hlim2 : Tendsto (fun ε : ℝ ↦
      if hε : ε ≠ 0 then ε ^ 2 * ‖rescaleTrilinear T hε σ σ σ‖ else 0) (𝓝 0) (𝓝 0) := by
    have hprod : Tendsto (fun ε : ℝ ↦
        |ε| * (if hε : ε ≠ 0 then |ε| * ‖rescaleTrilinear T hε σ σ σ‖ else 0)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul
        hT.tendsto_soliton
    have hprod' : Tendsto (fun ε : ℝ ↦
        if hε : ε ≠ 0 then ε ^ 2 * ‖rescaleTrilinear T hε σ σ σ‖ else 0) (𝓝[≠] 0) (𝓝 0) := by
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
      simp only [dite_eq_left hε, ← mul_assoc, abs_mul_abs_self, sq]
    rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hprod' r hr
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
    by_cases h0 : ε = 0
    · subst h0; simpa using hr
    · exact h h0 hε
  have hlim_sum : Tendsto (fun ε : ℝ ↦ C * (|ε| ^ ((3 - 2 * β) / (2 - β)) +
      if hε : ε ≠ 0 then ε ^ 2 * ‖rescaleTrilinear T hε σ σ σ‖ else 0)) (𝓝 0) (𝓝 0) := by
    simpa using (hlim1.add hlim2).const_mul C
  rw [ContinuousAt, phiMap_soliton_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' ?_ ?_ hlim_sum)
  · exact Eventually.of_forall fun ε ↦ norm_nonneg _
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    by_cases hε0 : ε = 0
    · subst hε0
      dsimp only [σ, γ]
      rw [phiMap_soliton_zero, norm_zero, abs_zero, Real.zero_rpow hβ_pos.ne']
      simp
    · simpa [dite_eq_left hε0] using hbound ε hε0 hε.le

end PhiExpansionsAndContinuity

end Papers.arxiv_2011_09543

end
