module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Cecilia Herrera, Marcos Origlia,
   "Invariant Conformal Killing-Yano $2$-forms on five dimensional Lie Groups",
   arXiv:2012.11054, https://arxiv.org/abs/2012.11054. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2012_11054.HigherCenterModels
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations

/-!
# Classification of $5$-Dimensional Metric Lie Algebras with Higher-Dimensional Center

Formalizes Table 3, Remark 5.3 (non-Sasakian property),
Erratum 3 counterexamples to the printed Table 3 Row 2 and Row 3 `x^* \wedge y^*` coefficients,
and Theorem 5.4 of `arXiv:2012.11054`.

## Main declarations

* `Papers.arxiv_2012_11054.l59CKYForm`, `Papers.arxiv_2012_11054.l59CKYEnd`,
  `Papers.arxiv_2012_11054.l59ToGrsEquiv_pullback_grsCKYForm`,
  `Papers.arxiv_2012_11054.l59CKYForm_mem_ckyFormSubmodule`,
  `Papers.arxiv_2012_11054.l59CKYEnd_isStrictCKY`: Table 3 Row 1 strict CKY $2$-form and
  tensor on `(L_{5,9}, \langle\cdot,\cdot\rangle_r)`.
* `Papers.arxiv_2012_11054.r2Su2CKYForm`, `Papers.arxiv_2012_11054.r2Su2CKYEnd`,
  `Papers.arxiv_2012_11054.r2Su2ToGrsEquiv_pullback_grsCKYForm`,
  `Papers.arxiv_2012_11054.r2Su2CKYForm_mem_ckyFormSubmodule`,
  `Papers.arxiv_2012_11054.r2Su2CKYEnd_isStrictCKY`: repaired Table 3 Row 2 strict CKY
  $2$-form and tensor on `(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})`.
* `Papers.arxiv_2012_11054.r2Sl2CKYForm`, `Papers.arxiv_2012_11054.r2Sl2CKYEnd`,
  `Papers.arxiv_2012_11054.r2Sl2ToGrsEquiv_pullback_grsCKYForm`,
  `Papers.arxiv_2012_11054.r2Sl2CKYForm_mem_ckyFormSubmodule`,
  `Papers.arxiv_2012_11054.r2Sl2CKYEnd_isStrictCKY`: repaired Table 3 Row 3 strict CKY
  $2$-form and tensor on
  `(\mathbb{R}^2 \times \mathfrak{sl}(2,\mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})`.
* `Papers.arxiv_2012_11054.table3_row2_printed_not_cky`,
  `Papers.arxiv_2012_11054.table3_row3_printed_not_cky`: genuine-carrier counterexamples to
  the printed Table 3 Row 2 (`r=1, s=2`) and Row 3 (`r=2, s=1`) `x^* \wedge y^*` coefficients.
* `Papers.arxiv_2012_11054.l59Lie_not_isSasakianMetricLieAlgebra`,
  `Papers.arxiv_2012_11054.r2Su2Lie_not_isSasakianMetricLieAlgebra`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_not_isSasakianMetricLieAlgebra`: Remark 5.3.
* `Papers.arxiv_2012_11054.finrank_center_eq_two_of_exists_isStrictCKY`,
  `Papers.arxiv_2012_11054.l59Lie_not_isIsometricLieIsomorphic_r2Su2Lie`,
  `Papers.arxiv_2012_11054.l59Lie_not_isIsometricLieIsomorphic_r2Sl2Lie`,
  `Papers.arxiv_2012_11054.r2Su2Lie_not_isIsometricLieIsomorphic_r2Sl2Lie`,
  `Papers.arxiv_2012_11054.higherCenter_classification_5d`: Theorem 5.4.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 5.2, Table 3: `l59CKYForm`, `r2Su2CKYForm`,
  `r2Sl2CKYForm`, `table3_row2_printed_not_cky`, `table3_row3_printed_not_cky`.
* Section 5.2, Remark 5.3: `l59Lie_not_isSasakianMetricLieAlgebra`,
  `r2Su2Lie_not_isSasakianMetricLieAlgebra`, `r2Sl2Lie_not_isSasakianMetricLieAlgebra`.
* Section 5.2, Theorem 5.4: `higherCenter_classification_5d`.

## Formalization Notes

* Table 3, Rows 2 and 3 (lines 1308 and 1332): the printed
  `x^* \wedge y^*` coefficient `-2(s^2 + 2r^2) / (s(s^2 - r^2)^3)` omits the squaring of the
  numerator terms; the true CKY $2$-form coefficient is `-2(s^4 + 2r^4) / (s(s^2 - r^2)^3)`
  in both rows. Refuted on `r2Su2Lie 1 2` (`table3_row2_printed_not_cky`) and `r2Sl2Lie 2 1`
  (`table3_row3_printed_not_cky`), and proved CKY in `r2Su2CKYForm_mem_ckyFormSubmodule` and
  `r2Sl2CKYForm_mem_ckyFormSubmodule`.
-/

public section

open Module TauCeti
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2012_11054

section PrivateHelpers

private lemma grsA4_eq (r s : ℝ) : grsA4 r s = (s ^ 2 - r ^ 2) / s := rfl

private lemma grsCKYForm_eq_twoFormOfEnd (r s : ℝ) :
    grsCKYForm r s = twoFormOfEnd (grsCKYEnd r s) (isSkewSymmetric_grsCKYEnd r s) := rfl

private def wedgeOneForms {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (α β : L [⋀^Fin 1]→L[ℝ] ℝ) : L [⋀^Fin 2]→L[ℝ] ℝ :=
  α.wedge β

private theorem wedgeOneForms_apply {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (α β : L [⋀^Fin 1]→L[ℝ] ℝ) (x y : L) :
    wedgeOneForms α β ![x, y] = α ![x] * β ![y] - α ![y] * β ![x] :=
  ContinuousAlternatingMap.wedge_apply_one_one α β x y

private lemma twoForm_apply_sum_basis {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ω : L [⋀^Fin 2]→L[ℝ] ℝ) (x y : L) :
    ω ![x, y] = ∑ i : Fin n, ∑ j : Fin n, b.repr x i * b.repr y j * ω ![b i, b j] := by
  have h1 : ∀ u v : L, ω ![u + v, y] = ω ![u, y] + ω ![v, y] := fun u v ↦ by
    have h := ω.map_update_add ![u, y] (0 : Fin 2) u v
    have hu1 : Function.update ![u, y] 0 (u + v) = ![u + v, y] := by ext k; fin_cases k <;> rfl
    have hu2 : Function.update ![u, y] 0 u = ![u, y] := by ext k; fin_cases k <;> rfl
    have hu3 : Function.update ![u, y] 0 v = ![v, y] := by ext k; fin_cases k <;> rfl
    rwa [hu1, hu2, hu3] at h
  have h2 : ∀ (c : ℝ) (u : L), ω ![c • u, y] = c * ω ![u, y] := fun c u ↦ by
    have h := ω.map_update_smul ![u, y] (0 : Fin 2) c u
    have hu1 : Function.update ![u, y] 0 (c • u) = ![c • u, y] := by ext k; fin_cases k <;> rfl
    have hu2 : Function.update ![u, y] 0 u = ![u, y] := by ext k; fin_cases k <;> rfl
    rw [hu1, hu2] at h; simpa using h
  have h3 : ∀ u v w : L, ω ![u, v + w] = ω ![u, v] + ω ![u, w] := fun u v w ↦ by
    have h := ω.map_update_add ![u, v] (1 : Fin 2) v w
    have hu1 : Function.update ![u, v] 1 (v + w) = ![u, v + w] := by ext k; fin_cases k <;> rfl
    have hu2 : Function.update ![u, v] 1 v = ![u, v] := by ext k; fin_cases k <;> rfl
    have hu3 : Function.update ![u, v] 1 w = ![u, w] := by ext k; fin_cases k <;> rfl
    rwa [hu1, hu2, hu3] at h
  have h4 : ∀ (c : ℝ) (u v : L), ω ![u, c • v] = c * ω ![u, v] := fun c u v ↦ by
    have h := ω.map_update_smul ![u, v] (1 : Fin 2) c v
    have hu1 : Function.update ![u, v] 1 (c • v) = ![u, c • v] := by ext k; fin_cases k <;> rfl
    have hu2 : Function.update ![u, v] 1 v = ![u, v] := by ext k; fin_cases k <;> rfl
    rw [hu1, hu2] at h; simpa using h
  let fL : L →ₗ[ℝ] ℝ := { toFun := fun u ↦ ω ![u, y], map_add' := h1, map_smul' := h2 }
  have hx : ω ![x, y] = ∑ i : Fin n, b.repr x i * ω ![b i, y] := by
    change fL x = _
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]; rfl
  rw [hx]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  let fR : L →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ω ![b i, v], map_add' := h3 (b i), map_smul' := fun c v ↦ h4 c (b i) v }
  have hy : ω ![b i, y] = ∑ j : Fin n, b.repr y j * ω ![b i, b j] := by
    change fR y = _
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]; rfl
  rw [hy, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma twoForm_ext_basis {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ L) (ω₁ ω₂ : L [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ i j : Fin n, ω₁ ![b i, b j] = ω₂ ![b i, b j]) :
    ω₁ = ω₂ := by
  ext v
  have hv : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
  rw [hv, twoForm_apply_sum_basis b ω₁, twoForm_apply_sum_basis b ω₂]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h i j]

private lemma l59Basis_eq (r : ℝ) (hr : 0 < r) :
    l59Basis r hr = GramLieAlgebra.basis := rfl

private lemma r2Su2Basis_eq (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    r2Su2Basis r s hr hrs = GramLieAlgebra.basis := rfl

private lemma r2Sl2Basis_eq (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    r2Sl2Basis r s hs hsr = GramLieAlgebra.basis := rfl

private lemma grsCKYForm_apply (r s : ℝ) (u v : grsLie r s) :
    grsCKYForm r s ![u, v] =
      (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) *
          (u.toLie.toFun 1 * v.toLie.toFun 2 - v.toLie.toFun 1 * u.toLie.toFun 2) +
        (2 / r) *
          ((u.toLie.toFun 1 * v.toLie.toFun 3 - v.toLie.toFun 1 * u.toLie.toFun 3) +
           (u.toLie.toFun 2 * v.toLie.toFun 4 - v.toLie.toFun 2 * u.toLie.toFun 4)) +
        (4 / s) * (u.toLie.toFun 3 * v.toLie.toFun 4 - v.toLie.toFun 3 * u.toLie.toFun 4) := by
  rw [grsCKYForm_eq_wedge]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    wedgeLeftForm_one_apply, dualOneForm_apply, Matrix.cons_val_fin_one, grsLie_inner_basis]

private lemma pullback_grsCKYForm_strictCKY {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {φ : L ≃ₗᵢ[ℝ] grsLie r s} (hφ : IsIsometricLieEquiv φ)
    {ω : L [⋀^Fin 2]→L[ℝ] ℝ} (hω : pullbackFormEquiv φ 2 (grsCKYForm r s) = ω) :
    ω ∈ ckyFormSubmodule L 1 ∧ IsStrictCKY (endOfTwoForm ω) := by
  have hmem : ω ∈ ckyFormSubmodule L 1 := by
    rw [← hω, mem_ckyFormSubmodule_iff, isCKYForm_pullback_iff hφ]
    exact grsCKYForm_mem_ckyFormSubmodule hr hs
  have hend : endOfTwoForm ω = φ.symm.toLinearEquiv.conj (grsCKYEnd r s) := by
    ext x; refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_endOfTwoForm, ← hω, pullbackFormEquiv_apply]
    have hcomp : φ ∘ ![x, y] = ![φ x, φ y] := by ext k; fin_cases k <;> rfl
    rw [hcomp, grsCKYForm_eq_twoFormOfEnd, twoFormOfEnd_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ← φ.symm.inner_map_map (grsCKYEnd r s (φ x)) (φ y), φ.symm_apply_apply]
    rfl
  refine ⟨hmem, φ.symm (grsBasis r s 0), ?_, ?_⟩
  · intro h0
    exact (grsBasis r s).orthonormal.ne_zero 0 (φ.symm.injective (by simpa using h0))
  · rw [hend]
    exact hφ.symm.isCKYWith_conj (grsCKYEnd_isCKYWith hr hs)

private lemma gram_r2Su2Form_eval {L₀ : Type*} [LieRing L₀] [LieAlgebra ℝ L₀]
    {b : Module.Basis (Fin 5) ℝ L₀} {G : Matrix (Fin 5) (Fin 5) ℝ} {hG : G.PosDef}
    (a c d : ℝ) (i j : Fin 5) :
    let z₁ := GramLieAlgebra.coordOneFormBasis (b := b) (G := G) (hG := hG) 1
    let z₂ := GramLieAlgebra.coordOneFormBasis (b := b) (G := G) (hG := hG) 2
    let xStar := GramLieAlgebra.coordOneFormBasis (b := b) (G := G) (hG := hG) 3
    let yStar := GramLieAlgebra.coordOneFormBasis (b := b) (G := G) (hG := hG) 4
    (a • (z₁.wedge z₂) - c • (z₁.wedge yStar + z₂.wedge xStar) - d • (xStar.wedge yStar))
      ![GramLieAlgebra.basis i, GramLieAlgebra.basis j] =
      a * ((if (1 : Fin 5) = i then (1 : ℝ) else 0) * (if (2 : Fin 5) = j then 1 else 0) -
           (if (1 : Fin 5) = j then (1 : ℝ) else 0) * (if (2 : Fin 5) = i then 1 else 0)) -
      c * (((if (1 : Fin 5) = i then (1 : ℝ) else 0) * (if (4 : Fin 5) = j then 1 else 0) -
            (if (1 : Fin 5) = j then (1 : ℝ) else 0) * (if (4 : Fin 5) = i then 1 else 0)) +
           ((if (2 : Fin 5) = i then (1 : ℝ) else 0) * (if (3 : Fin 5) = j then 1 else 0) -
            (if (2 : Fin 5) = j then (1 : ℝ) else 0) * (if (3 : Fin 5) = i then 1 else 0))) -
      d * ((if (3 : Fin 5) = i then (1 : ℝ) else 0) * (if (4 : Fin 5) = j then 1 else 0) -
           (if (3 : Fin 5) = j then (1 : ℝ) else 0) * (if (4 : Fin 5) = i then 1 else 0)) := by
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.wedge_apply_one_one, GramLieAlgebra.coordOneFormBasis_apply_basis]

private lemma gram_r2Sl2Form_eval {L₀ : Type*} [LieRing L₀] [LieAlgebra ℝ L₀]
    {b : Module.Basis (Fin 5) ℝ L₀} {G : Matrix (Fin 5) (Fin 5) ℝ} {hG : G.PosDef}
    (a c d : ℝ) (i j : Fin 5) :
    let z₁ := GramLieAlgebra.coordOneFormBasis (b := b) (G := G) (hG := hG) 1
    let z₂ := GramLieAlgebra.coordOneFormBasis (b := b) (G := G) (hG := hG) 2
    let xStar := GramLieAlgebra.coordOneFormBasis (b := b) (G := G) (hG := hG) 3
    let yStar := GramLieAlgebra.coordOneFormBasis (b := b) (G := G) (hG := hG) 4
    (a • (z₁.wedge z₂) + c • (z₁.wedge yStar - z₂.wedge xStar) - d • (xStar.wedge yStar))
      ![GramLieAlgebra.basis i, GramLieAlgebra.basis j] =
      a * ((if (1 : Fin 5) = i then (1 : ℝ) else 0) * (if (2 : Fin 5) = j then 1 else 0) -
           (if (1 : Fin 5) = j then (1 : ℝ) else 0) * (if (2 : Fin 5) = i then 1 else 0)) +
      c * (((if (1 : Fin 5) = i then (1 : ℝ) else 0) * (if (4 : Fin 5) = j then 1 else 0) -
            (if (1 : Fin 5) = j then (1 : ℝ) else 0) * (if (4 : Fin 5) = i then 1 else 0)) -
           ((if (2 : Fin 5) = i then (1 : ℝ) else 0) * (if (3 : Fin 5) = j then 1 else 0) -
            (if (2 : Fin 5) = j then (1 : ℝ) else 0) * (if (3 : Fin 5) = i then 1 else 0))) -
      d * ((if (3 : Fin 5) = i then (1 : ℝ) else 0) * (if (4 : Fin 5) = j then 1 else 0) -
           (if (3 : Fin 5) = j then (1 : ℝ) else 0) * (if (4 : Fin 5) = i then 1 else 0)) := by
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.wedge_apply_one_one, GramLieAlgebra.coordOneFormBasis_apply_basis]

private lemma r2Su2_table3_entry_eq (r s w : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (hd : s ^ 2 - r ^ 2 ≠ 0) (hw0 : w ≠ 0) (hw : w ^ 2 = s ^ 2 - r ^ 2) (i j : Fin 5) :
    let u₁ : Fin 5 → ℝ := fun k ↦
      (if k = 1 then 1 else 0) + (r / ((s ^ 2 - r ^ 2) * w / s)) * (if k = 3 then 1 else 0)
    let u₂ : Fin 5 → ℝ := fun k ↦
      (if k = 2 then 1 else 0) - (r / ((s ^ 2 - r ^ 2) * w / s)) * (if k = 4 then 1 else 0)
    let u₃ : Fin 5 → ℝ := fun k ↦ (if k = 4 then 1 else 0) / w
    let u₄ : Fin 5 → ℝ := fun k ↦ (if k = 3 then 1 else 0) / w
    (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) * (u₁ i * u₂ j - u₁ j * u₂ i) +
      (2 / r) * ((u₁ i * u₃ j - u₁ j * u₃ i) + (u₂ i * u₄ j - u₂ j * u₄ i)) +
      (4 / s) * (u₃ i * u₄ j - u₃ j * u₄ i) =
    (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) *
        ((if (1 : Fin 5) = i then (1 : ℝ) else 0) * (if (2 : Fin 5) = j then 1 else 0) -
         (if (1 : Fin 5) = j then (1 : ℝ) else 0) * (if (2 : Fin 5) = i then 1 else 0)) -
      (6 * r / ((s ^ 2 - r ^ 2) * w)) *
        (((if (1 : Fin 5) = i then (1 : ℝ) else 0) * (if (4 : Fin 5) = j then 1 else 0) -
          (if (1 : Fin 5) = j then (1 : ℝ) else 0) * (if (4 : Fin 5) = i then 1 else 0)) +
         ((if (2 : Fin 5) = i then (1 : ℝ) else 0) * (if (3 : Fin 5) = j then 1 else 0) -
          (if (2 : Fin 5) = j then (1 : ℝ) else 0) * (if (3 : Fin 5) = i then 1 else 0))) -
      (2 * (s ^ 4 + 2 * r ^ 4) / (s * (s ^ 2 - r ^ 2) ^ 3)) *
        ((if (3 : Fin 5) = i then (1 : ℝ) else 0) * (if (4 : Fin 5) = j then 1 else 0) -
         (if (3 : Fin 5) = j then (1 : ℝ) else 0) * (if (4 : Fin 5) = i then 1 else 0)) := by
  dsimp only
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Fin.isValue]
  all_goals try ring1
  all_goals field_simp [hr, hs, hd, hw0]
  all_goals first | ring1 | (ring_nf; rw [hw]; ring1)

private lemma r2Sl2_table3_entry_eq (r s w : ℝ) (hr : r ≠ 0) (hs : s ≠ 0)
    (hd : r ^ 2 - s ^ 2 ≠ 0) (hd' : s ^ 2 - r ^ 2 ≠ 0) (hw0 : w ≠ 0)
    (hw : w ^ 2 = r ^ 2 - s ^ 2) (i j : Fin 5) :
    let u₁ : Fin 5 → ℝ := fun k ↦
      (if k = 1 then 1 else 0) + (r / ((r ^ 2 - s ^ 2) * w / s)) * (if k = 3 then 1 else 0)
    let u₂ : Fin 5 → ℝ := fun k ↦
      (if k = 2 then 1 else 0) + (r / ((r ^ 2 - s ^ 2) * w / s)) * (if k = 4 then 1 else 0)
    let u₃ : Fin 5 → ℝ := fun k ↦ (if k = 4 then 1 else 0) / w
    let u₄ : Fin 5 → ℝ := fun k ↦ -((if k = 3 then 1 else 0) / w)
    (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) * (u₁ i * u₂ j - u₁ j * u₂ i) +
      (2 / r) * ((u₁ i * u₃ j - u₁ j * u₃ i) + (u₂ i * u₄ j - u₂ j * u₄ i)) +
      (4 / s) * (u₃ i * u₄ j - u₃ j * u₄ i) =
    (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) *
        ((if (1 : Fin 5) = i then (1 : ℝ) else 0) * (if (2 : Fin 5) = j then 1 else 0) -
         (if (1 : Fin 5) = j then (1 : ℝ) else 0) * (if (2 : Fin 5) = i then 1 else 0)) +
      (6 * r / ((r ^ 2 - s ^ 2) * w)) *
        (((if (1 : Fin 5) = i then (1 : ℝ) else 0) * (if (4 : Fin 5) = j then 1 else 0) -
          (if (1 : Fin 5) = j then (1 : ℝ) else 0) * (if (4 : Fin 5) = i then 1 else 0)) -
         ((if (2 : Fin 5) = i then (1 : ℝ) else 0) * (if (3 : Fin 5) = j then 1 else 0) -
          (if (2 : Fin 5) = j then (1 : ℝ) else 0) * (if (3 : Fin 5) = i then 1 else 0))) -
      (2 * (s ^ 4 + 2 * r ^ 4) / (s * (s ^ 2 - r ^ 2) ^ 3)) *
        ((if (3 : Fin 5) = i then (1 : ℝ) else 0) * (if (4 : Fin 5) = j then 1 else 0) -
         (if (3 : Fin 5) = j then (1 : ℝ) else 0) * (if (4 : Fin 5) = i then 1 else 0)) := by
  dsimp only
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Fin.isValue]
  all_goals try ring1
  all_goals field_simp [hr, hs, hd, hd', hw0]
  all_goals first | ring1 | (ring_nf; rw [hw]; ring1)

end PrivateHelpers

/-! ### 1. Section 5.2 & Table 3: Explicit Strict CKY $2$-Forms and Erratum 3 Counterexamples -/

section Table3Forms

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Table 3, Row 1 strict CKY `2`-form on `(L_{5,9}, \langle\cdot,\cdot\rangle_r)` (`r > 0`):
`6 r^3 z¹ ∧ z² - 2 r (z¹ ∧ x* + z² ∧ y*) + (4 / r) x* ∧ y*`. -/
def l59CKYForm (r : ℝ) (hr : 0 < r) : (l59Lie r hr) [⋀^Fin 2]→L[ℝ] ℝ :=
  let z₁ := GramLieAlgebra.coordOneFormBasis (b := L59Raw.basis) (G := l59Gram r)
    (hG := l59Gram_posDef hr) 1
  let z₂ := GramLieAlgebra.coordOneFormBasis (b := L59Raw.basis) (G := l59Gram r)
    (hG := l59Gram_posDef hr) 2
  let xStar := GramLieAlgebra.coordOneFormBasis (b := L59Raw.basis) (G := l59Gram r)
    (hG := l59Gram_posDef hr) 3
  let yStar := GramLieAlgebra.coordOneFormBasis (b := L59Raw.basis) (G := l59Gram r)
    (hG := l59Gram_posDef hr) 4
  (6 * r ^ 3) • (z₁.wedge z₂) - (2 * r) • (z₁.wedge xStar + z₂.wedge yStar) +
    (4 / r) • (xStar.wedge yStar)

theorem l59CKYForm_def (r : ℝ) (hr : 0 < r) :
    l59CKYForm r hr =
      let z₁ := GramLieAlgebra.coordOneFormBasis (b := L59Raw.basis) (G := l59Gram r)
        (hG := l59Gram_posDef hr) 1
      let z₂ := GramLieAlgebra.coordOneFormBasis (b := L59Raw.basis) (G := l59Gram r)
        (hG := l59Gram_posDef hr) 2
      let xStar := GramLieAlgebra.coordOneFormBasis (b := L59Raw.basis) (G := l59Gram r)
        (hG := l59Gram_posDef hr) 3
      let yStar := GramLieAlgebra.coordOneFormBasis (b := L59Raw.basis) (G := l59Gram r)
        (hG := l59Gram_posDef hr) 4
      (6 * r ^ 3) • (z₁.wedge z₂) - (2 * r) • (z₁.wedge xStar + z₂.wedge yStar) +
        (4 / r) • (xStar.wedge yStar) := by
  unfold l59CKYForm; rfl

/-- Pullback of `grsCKYForm r r` along `l59ToGrsEquiv r hr` equals `l59CKYForm r hr`. -/
theorem l59ToGrsEquiv_pullback_grsCKYForm (r : ℝ) (hr : 0 < r) :
    pullbackFormEquiv (l59ToGrsEquiv r hr) 2 (grsCKYForm r r) = l59CKYForm r hr := by
  refine twoForm_ext_basis (l59Basis r hr) _ _ fun i j ↦ ?_
  rw [pullbackFormEquiv_apply]
  have hcomp : l59ToGrsEquiv r hr ∘ ![l59Basis r hr i, l59Basis r hr j] =
      ![l59ToGrsEquiv r hr (l59Basis r hr i), l59ToGrsEquiv r hr (l59Basis r hr j)] := by
    ext k; fin_cases k <;> rfl
  rw [hcomp, grsCKYForm_apply, l59ToGrsEquiv_coord, l59ToGrsEquiv_coord, l59CKYForm_def]
  dsimp only
  simp only [l59Basis_toLie]
  rw [l59Basis_eq]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.wedge_apply_one_one, GramLieAlgebra.coordOneFormBasis_apply_basis]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      Fin.isValue]
  all_goals field_simp [hr.ne']
  all_goals ring1

theorem l59CKYForm_mem_ckyFormSubmodule (r : ℝ) (hr : 0 < r) :
    l59CKYForm r hr ∈ ckyFormSubmodule (l59Lie r hr) 1 :=
  (pullback_grsCKYForm_strictCKY hr hr (l59ToGrsEquiv_isIsometricLieEquiv r hr)
    (l59ToGrsEquiv_pullback_grsCKYForm r hr)).1

/-- Strict CKY endomorphism associated to `l59CKYForm r hr`. -/
def l59CKYEnd (r : ℝ) (hr : 0 < r) : l59Lie r hr →ₗ[ℝ] l59Lie r hr :=
  endOfTwoForm (l59CKYForm r hr)

theorem l59CKYEnd_def (r : ℝ) (hr : 0 < r) :
    l59CKYEnd r hr = endOfTwoForm (l59CKYForm r hr) := by
  unfold l59CKYEnd; rfl

theorem l59CKYEnd_isSkewSymmetric (r : ℝ) (hr : 0 < r) : IsSkewSymmetric (l59CKYEnd r hr) := by
  rw [l59CKYEnd_def]
  exact isSkewSymmetric_endOfTwoForm _

theorem l59CKYEnd_twoForm (r : ℝ) (hr : 0 < r) :
    twoFormOfEnd (l59CKYEnd r hr) (l59CKYEnd_isSkewSymmetric r hr) = l59CKYForm r hr := by
  ext v
  rw [twoFormOfEnd_apply, l59CKYEnd_def, inner_endOfTwoForm]
  have hv : ![v 0, v 1] = v := by ext k; fin_cases k <;> rfl
  rw [hv]

theorem l59CKYEnd_isStrictCKY (r : ℝ) (hr : 0 < r) : IsStrictCKY (l59CKYEnd r hr) :=
  (pullback_grsCKYForm_strictCKY hr hr (l59ToGrsEquiv_isIsometricLieEquiv r hr)
    (l59ToGrsEquiv_pullback_grsCKYForm r hr)).2

/-- Repaired Table 3, Row 2 strict CKY `2`-form on
`(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})` (`0 < r < s`):
`(2(s^2 + 2r^2) / (r^2 s)) z¹ ∧ z² - (6r / (s^2 - r^2)^{3/2}) (z¹ ∧ y* + z² ∧ x*) -`
`(2(s^4 + 2r^4) / (s (s^2 - r^2)^3)) x* ∧ y*`. -/
def r2Su2CKYForm (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    (r2Su2Lie r s hr hrs) [⋀^Fin 2]→L[ℝ] ℝ :=
  let z₁ := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram r s)
    (hG := r2Su2Gram_posDef hr hrs) 1
  let z₂ := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram r s)
    (hG := r2Su2Gram_posDef hr hrs) 2
  let xStar := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram r s)
    (hG := r2Su2Gram_posDef hr hrs) 3
  let yStar := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram r s)
    (hG := r2Su2Gram_posDef hr hrs) 4
  (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) • (z₁.wedge z₂) -
    (6 * r / (s ^ 2 - r ^ 2) ^ (3 / 2 : ℝ)) • (z₁.wedge yStar + z₂.wedge xStar) -
    (2 * (s ^ 4 + 2 * r ^ 4) / (s * (s ^ 2 - r ^ 2) ^ 3)) • (xStar.wedge yStar)

theorem r2Su2CKYForm_def (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    r2Su2CKYForm r s hr hrs =
      let z₁ := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram r s)
        (hG := r2Su2Gram_posDef hr hrs) 1
      let z₂ := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram r s)
        (hG := r2Su2Gram_posDef hr hrs) 2
      let xStar := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram r s)
        (hG := r2Su2Gram_posDef hr hrs) 3
      let yStar := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram r s)
        (hG := r2Su2Gram_posDef hr hrs) 4
      (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) • (z₁.wedge z₂) -
        (6 * r / (s ^ 2 - r ^ 2) ^ (3 / 2 : ℝ)) • (z₁.wedge yStar + z₂.wedge xStar) -
        (2 * (s ^ 4 + 2 * r ^ 4) / (s * (s ^ 2 - r ^ 2) ^ 3)) • (xStar.wedge yStar) := by
  unfold r2Su2CKYForm; rfl

/-- Pullback of `grsCKYForm r s` along `r2Su2ToGrsEquiv r s hr hrs` equals `r2Su2CKYForm`. -/
theorem r2Su2ToGrsEquiv_pullback_grsCKYForm (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    pullbackFormEquiv (r2Su2ToGrsEquiv r s hr hrs) 2 (grsCKYForm r s) =
      r2Su2CKYForm r s hr hrs := by
  have hs : 0 < s := hr.trans hrs
  have hd : 0 < s ^ 2 - r ^ 2 := by nlinarith
  have ha4 : 0 < grsA4 r s := by rw [grsA4_eq]; exact div_pos hd hs
  have hrpow : (s ^ 2 - r ^ 2) ^ (3 / 2 : ℝ) = (s ^ 2 - r ^ 2) * Real.sqrt (s ^ 2 - r ^ 2) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsqrt_w : Real.sqrt (grsA4 r s * s) = Real.sqrt (s ^ 2 - r ^ 2) := by
    rw [grsA4_eq, div_mul_cancel₀ _ hs.ne']
  have hsqrt_u : Real.sqrt (grsA4 r s ^ 3 * s) =
      (s ^ 2 - r ^ 2) * Real.sqrt (s ^ 2 - r ^ 2) / s := by
    rw [show grsA4 r s ^ 3 * s = grsA4 r s ^ 2 * (grsA4 r s * s) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha4.le, hsqrt_w, grsA4_eq]
    ring
  have hsq_w : Real.sqrt (s ^ 2 - r ^ 2) ^ 2 = s ^ 2 - r ^ 2 := Real.sq_sqrt hd.le
  have hcoord : ∀ i k : Fin 5,
      r2Su2ProdBasis.equivFun (r2Su2Basis r s hr hrs i).toLie k = if i = k then 1 else 0 :=
    fun i k ↦ by
      rw [← r2Su2Basis_equivFun, Module.Basis.equivFun_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
  refine twoForm_ext_basis (r2Su2Basis r s hr hrs) _ _ fun i j ↦ ?_
  rw [pullbackFormEquiv_apply]
  have hcomp : r2Su2ToGrsEquiv r s hr hrs ∘ ![r2Su2Basis r s hr hrs i, r2Su2Basis r s hr hrs j] =
      ![r2Su2ToGrsEquiv r s hr hrs (r2Su2Basis r s hr hrs i),
        r2Su2ToGrsEquiv r s hr hrs (r2Su2Basis r s hr hrs j)] := by
    ext k; fin_cases k <;> rfl
  rw [hcomp, grsCKYForm_apply, r2Su2ToGrsEquiv_coord, r2Su2ToGrsEquiv_coord]
  simp only [hcoord, hsqrt_w, hsqrt_u, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  rw [r2Su2CKYForm_def, r2Su2Basis_eq, gram_r2Su2Form_eval, hrpow]
  exact r2Su2_table3_entry_eq r s (Real.sqrt (s ^ 2 - r ^ 2)) hr.ne' hs.ne' hd.ne'
    (Real.sqrt_pos.mpr hd).ne' hsq_w i j

theorem r2Su2CKYForm_mem_ckyFormSubmodule (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    r2Su2CKYForm r s hr hrs ∈ ckyFormSubmodule (r2Su2Lie r s hr hrs) 1 :=
  (pullback_grsCKYForm_strictCKY hr (hr.trans hrs)
    (r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs)
    (r2Su2ToGrsEquiv_pullback_grsCKYForm r s hr hrs)).1

/-- Strict CKY endomorphism associated to `r2Su2CKYForm r s hr hrs`. -/
def r2Su2CKYEnd (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    r2Su2Lie r s hr hrs →ₗ[ℝ] r2Su2Lie r s hr hrs :=
  endOfTwoForm (r2Su2CKYForm r s hr hrs)

theorem r2Su2CKYEnd_def (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    r2Su2CKYEnd r s hr hrs = endOfTwoForm (r2Su2CKYForm r s hr hrs) := by
  unfold r2Su2CKYEnd; rfl

theorem r2Su2CKYEnd_isSkewSymmetric (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    IsSkewSymmetric (r2Su2CKYEnd r s hr hrs) := by
  rw [r2Su2CKYEnd_def]
  exact isSkewSymmetric_endOfTwoForm _

theorem r2Su2CKYEnd_twoForm (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    twoFormOfEnd (r2Su2CKYEnd r s hr hrs) (r2Su2CKYEnd_isSkewSymmetric r s hr hrs) =
      r2Su2CKYForm r s hr hrs := by
  ext v
  rw [twoFormOfEnd_apply, r2Su2CKYEnd_def, inner_endOfTwoForm]
  have hv : ![v 0, v 1] = v := by ext k; fin_cases k <;> rfl
  rw [hv]

theorem r2Su2CKYEnd_isStrictCKY (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    IsStrictCKY (r2Su2CKYEnd r s hr hrs) :=
  (pullback_grsCKYForm_strictCKY hr (hr.trans hrs)
    (r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs)
    (r2Su2ToGrsEquiv_pullback_grsCKYForm r s hr hrs)).2

/-- Repaired Table 3, Row 3 strict CKY `2`-form on
`(\mathbb{R}^2 \times \mathfrak{sl}(2, \mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})`
(`0 < s < r`):
`(2(s^2 + 2r^2) / (r^2 s)) z¹ ∧ z² + (6r / (r^2 - s^2)^{3/2}) (z¹ ∧ y* - z² ∧ x*) -`
`(2(s^4 + 2r^4) / (s (s^2 - r^2)^3)) x* ∧ y*`. -/
def r2Sl2CKYForm (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    (r2Sl2Lie r s hs hsr) [⋀^Fin 2]→L[ℝ] ℝ :=
  let z₁ := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram r s)
    (hG := r2Sl2Gram_posDef hs hsr) 1
  let z₂ := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram r s)
    (hG := r2Sl2Gram_posDef hs hsr) 2
  let xStar := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram r s)
    (hG := r2Sl2Gram_posDef hs hsr) 3
  let yStar := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram r s)
    (hG := r2Sl2Gram_posDef hs hsr) 4
  (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) • (z₁.wedge z₂) +
    (6 * r / (r ^ 2 - s ^ 2) ^ (3 / 2 : ℝ)) • (z₁.wedge yStar - z₂.wedge xStar) -
    (2 * (s ^ 4 + 2 * r ^ 4) / (s * (s ^ 2 - r ^ 2) ^ 3)) • (xStar.wedge yStar)

theorem r2Sl2CKYForm_def (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    r2Sl2CKYForm r s hs hsr =
      let z₁ := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram r s)
        (hG := r2Sl2Gram_posDef hs hsr) 1
      let z₂ := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram r s)
        (hG := r2Sl2Gram_posDef hs hsr) 2
      let xStar := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram r s)
        (hG := r2Sl2Gram_posDef hs hsr) 3
      let yStar := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram r s)
        (hG := r2Sl2Gram_posDef hs hsr) 4
      (2 * (s ^ 2 + 2 * r ^ 2) / (r ^ 2 * s)) • (z₁.wedge z₂) +
        (6 * r / (r ^ 2 - s ^ 2) ^ (3 / 2 : ℝ)) • (z₁.wedge yStar - z₂.wedge xStar) -
        (2 * (s ^ 4 + 2 * r ^ 4) / (s * (s ^ 2 - r ^ 2) ^ 3)) • (xStar.wedge yStar) := by
  unfold r2Sl2CKYForm; rfl

/-- Pullback of `grsCKYForm r s` along `r2Sl2ToGrsEquiv r s hs hsr` equals `r2Sl2CKYForm`. -/
theorem r2Sl2ToGrsEquiv_pullback_grsCKYForm (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    pullbackFormEquiv (r2Sl2ToGrsEquiv r s hs hsr) 2 (grsCKYForm r s) =
      r2Sl2CKYForm r s hs hsr := by
  have hr : 0 < r := hs.trans hsr
  have hd : 0 < r ^ 2 - s ^ 2 := by nlinarith
  have hd' : s ^ 2 - r ^ 2 ≠ 0 := by nlinarith
  have ha4_neg : grsA4 r s < 0 := by rw [grsA4_eq]; exact div_neg_of_neg_of_pos (by nlinarith) hs
  have habs_pos : 0 < |grsA4 r s| := abs_pos.mpr ha4_neg.ne
  have habs_eq : |grsA4 r s| = (r ^ 2 - s ^ 2) / s := by
    rw [abs_of_neg ha4_neg, grsA4_eq]; ring
  have hrpow : (r ^ 2 - s ^ 2) ^ (3 / 2 : ℝ) = (r ^ 2 - s ^ 2) * Real.sqrt (r ^ 2 - s ^ 2) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hd, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsqrt_w : Real.sqrt (|grsA4 r s| * s) = Real.sqrt (r ^ 2 - s ^ 2) := by
    rw [habs_eq, div_mul_cancel₀ _ hs.ne']
  have hsqrt_u : Real.sqrt (|grsA4 r s| ^ 3 * s) =
      (r ^ 2 - s ^ 2) * Real.sqrt (r ^ 2 - s ^ 2) / s := by
    rw [show |grsA4 r s| ^ 3 * s = |grsA4 r s| ^ 2 * (|grsA4 r s| * s) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq habs_pos.le, hsqrt_w, habs_eq]
    ring
  have hsq_w : Real.sqrt (r ^ 2 - s ^ 2) ^ 2 = r ^ 2 - s ^ 2 := Real.sq_sqrt hd.le
  have hcoord : ∀ i k : Fin 5,
      r2Sl2ProdBasis.equivFun (r2Sl2Basis r s hs hsr i).toLie k = if i = k then 1 else 0 :=
    fun i k ↦ by
      rw [← r2Sl2Basis_equivFun, Module.Basis.equivFun_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
  refine twoForm_ext_basis (r2Sl2Basis r s hs hsr) _ _ fun i j ↦ ?_
  rw [pullbackFormEquiv_apply]
  have hcomp : r2Sl2ToGrsEquiv r s hs hsr ∘ ![r2Sl2Basis r s hs hsr i, r2Sl2Basis r s hs hsr j] =
      ![r2Sl2ToGrsEquiv r s hs hsr (r2Sl2Basis r s hs hsr i),
        r2Sl2ToGrsEquiv r s hs hsr (r2Sl2Basis r s hs hsr j)] := by
    ext k; fin_cases k <;> rfl
  rw [hcomp, grsCKYForm_apply, r2Sl2ToGrsEquiv_coord, r2Sl2ToGrsEquiv_coord]
  simp only [hcoord, hsqrt_w, hsqrt_u, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue]
  rw [r2Sl2CKYForm_def, r2Sl2Basis_eq, gram_r2Sl2Form_eval, hrpow]
  exact r2Sl2_table3_entry_eq r s (Real.sqrt (r ^ 2 - s ^ 2)) hr.ne' hs.ne' hd.ne' hd'
    (Real.sqrt_pos.mpr hd).ne' hsq_w i j

theorem r2Sl2CKYForm_mem_ckyFormSubmodule (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    r2Sl2CKYForm r s hs hsr ∈ ckyFormSubmodule (r2Sl2Lie r s hs hsr) 1 :=
  (pullback_grsCKYForm_strictCKY (hs.trans hsr) hs
    (r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr)
    (r2Sl2ToGrsEquiv_pullback_grsCKYForm r s hs hsr)).1

/-- Strict CKY endomorphism associated to `r2Sl2CKYForm r s hs hsr`. -/
def r2Sl2CKYEnd (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    r2Sl2Lie r s hs hsr →ₗ[ℝ] r2Sl2Lie r s hs hsr :=
  endOfTwoForm (r2Sl2CKYForm r s hs hsr)

theorem r2Sl2CKYEnd_def (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    r2Sl2CKYEnd r s hs hsr = endOfTwoForm (r2Sl2CKYForm r s hs hsr) := by
  unfold r2Sl2CKYEnd; rfl

theorem r2Sl2CKYEnd_isSkewSymmetric (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    IsSkewSymmetric (r2Sl2CKYEnd r s hs hsr) := by
  rw [r2Sl2CKYEnd_def]
  exact isSkewSymmetric_endOfTwoForm _

theorem r2Sl2CKYEnd_twoForm (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    twoFormOfEnd (r2Sl2CKYEnd r s hs hsr) (r2Sl2CKYEnd_isSkewSymmetric r s hs hsr) =
      r2Sl2CKYForm r s hs hsr := by
  ext v
  rw [twoFormOfEnd_apply, r2Sl2CKYEnd_def, inner_endOfTwoForm]
  have hv : ![v 0, v 1] = v := by ext k; fin_cases k <;> rfl
  rw [hv]

theorem r2Sl2CKYEnd_isStrictCKY (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    IsStrictCKY (r2Sl2CKYEnd r s hs hsr) :=
  (pullback_grsCKYForm_strictCKY (hs.trans hsr) hs
    (r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr)
    (r2Sl2ToGrsEquiv_pullback_grsCKYForm r s hs hsr)).2

private lemma not_ckyForm_of_printed_diff {L₀ : Type*} [LieRing L₀] [LieAlgebra ℝ L₀]
    {b : Module.Basis (Fin 5) ℝ L₀} {G : Matrix (Fin 5) (Fin 5) ℝ} {hG : G.PosDef}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (φ : GramLieAlgebra 5 L₀ b G hG ≃ₗᵢ[ℝ] grsLie r s) (hφ : IsIsometricLieEquiv φ)
    (hφ1 : φ (GramLieAlgebra.basis 1) = grsBasis r s 1)
    {ω_rep ω_pr : (GramLieAlgebra 5 L₀ b G hG) [⋀^Fin 2]→L[ℝ] ℝ}
    (hrep : pullbackFormEquiv φ 2 (grsCKYForm r s) = ω_rep)
    (h12_ne : ω_rep ![GramLieAlgebra.basis 1, GramLieAlgebra.basis 2] ≠ 0)
    (k : ℝ) (hk : k ≠ 0)
    (hdiff : ω_pr = ω_rep +
      k • ((GramLieAlgebra.coordOneFormBasis (b := b) (G := G) (hG := hG) 3).wedge
        (GramLieAlgebra.coordOneFormBasis 4))) :
    ω_pr ∉ ckyFormSubmodule (GramLieAlgebra 5 L₀ b G hG) 1 := by
  intro hmem
  have h5 : Module.finrank ℝ (GramLieAlgebra 5 L₀ b G hG) = 5 := GramLieAlgebra.finrank
  have h2dim : 2 ≤ Module.finrank ℝ (GramLieAlgebra 5 L₀ b G hG) := by rw [h5]; decide
  let T := endOfTwoForm ω_pr
  have hT_cky : IsCKY T := by
    rw [isCKY_iff_mem_ckyFormSubmodule h2dim T (isSkewSymmetric_endOfTwoForm ω_pr),
      twoFormOfEnd_endOfTwoForm]
    exact hmem
  obtain ⟨ξ, hξ_eq⟩ := hT_cky
  by_cases hξ0 : ξ = 0
  · let T' := φ.toLinearEquiv.conj T
    have hT'_ky : IsCKYWith T' 0 := by
      have hc := hφ.isCKYWith_conj hξ_eq
      rwa [hξ0, map_zero] at hc
    have hT'_e1 : T' (grsBasis r s 1) = grsCKYEnd r s (grsBasis r s 1) := by
      refine ext_inner_right ℝ fun v ↦ ?_
      change ⟪φ (T (φ.symm (grsBasis r s 1))), v⟫ = _
      rw [← φ.apply_symm_apply v, φ.inner_map_map, ← hφ1, φ.symm_apply_apply,
        inner_endOfTwoForm, hdiff, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        ContinuousAlternatingMap.wedge_apply_one_one,
        GramLieAlgebra.coordOneFormBasis_apply_basis,
        GramLieAlgebra.coordOneFormBasis_apply_basis]
      simp only [Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, sub_self, add_zero, ← hrep,
        pullbackFormEquiv_apply]
      have hcomp : φ ∘ ![GramLieAlgebra.basis 1, φ.symm v] = ![grsBasis r s 1, v] := by
        ext m; fin_cases m <;> simp [hφ1]
      rw [hcomp, grsCKYForm_eq_twoFormOfEnd, twoFormOfEnd_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hφ1, φ.apply_symm_apply]
    have hdim2 : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ (grsLie r s)) := by
      rw [grsLie_finrank_center hr hs]
    have hz1 : grsBasis r s 1 ∈ LieAlgebra.center ℝ (grsLie r s) :=
      (grsLie_mem_center_iff hr hs _).mpr (by simp)
    have h0 := hT'_ky.center_eq_lema21simple hdim2 hz1 (grsBasis r s 0)
    have h1 := (grsCKYEnd_isCKYWith hr hs).center_eq_lema21simple hdim2 hz1 (grsBasis r s 0)
    rw [hT'_e1, inner_zero_left, mul_zero] at h0
    rw [h0, (grsBasis r s).orthonormal.1 1, real_inner_self_eq_norm_sq,
      (grsBasis r s).orthonormal.1 0] at h1
    norm_num at h1
  · have hT_strict : IsStrictCKY T := ⟨ξ, hξ0, hξ_eq⟩
    have hTrep_strict : IsStrictCKY (endOfTwoForm ω_rep) :=
      (pullback_grsCKYForm_strictCKY hr hs hφ hrep).2
    have hzc : Module.finrank ℝ (LieAlgebra.center ℝ (GramLieAlgebra 5 L₀ b G hG)) = 2 :=
      hφ.finrank_center_eq.trans (grsLie_finrank_center hr hs)
    obtain ⟨c, _, hc⟩ := isStrictCKY_unique_up_to_smul h5 hzc hTrep_strict hT_strict
    have hω_eval : ∀ x y : GramLieAlgebra 5 L₀ b G hG, ω_pr ![x, y] = c * ω_rep ![x, y] := by
      intro x y
      rw [← inner_endOfTwoForm ω_pr x y]
      change ⟪T x, y⟫ = _
      rw [hc, LinearMap.smul_apply, real_inner_smul_left, inner_endOfTwoForm]
    have h12_eq : ω_pr ![GramLieAlgebra.basis 1, GramLieAlgebra.basis 2] =
        ω_rep ![GramLieAlgebra.basis 1, GramLieAlgebra.basis 2] := by
      rw [hdiff]
      simp [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.wedge_apply_one_one]
    have hc1 : c = 1 := by
      have h := hω_eval (GramLieAlgebra.basis 1) (GramLieAlgebra.basis 2)
      rw [h12_eq] at h
      have h0 : (c - 1) * ω_rep ![GramLieAlgebra.basis 1, GramLieAlgebra.basis 2] = 0 := by
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right h12_ne)
    have h34 := hω_eval (GramLieAlgebra.basis 3) (GramLieAlgebra.basis 4)
    rw [hc1, one_mul, hdiff] at h34
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, ContinuousAlternatingMap.wedge_apply_one_one,
      GramLieAlgebra.coordOneFormBasis_apply_basis, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero,
      sub_zero] at h34
    exact hk (by linarith)

/-- **Erratum 3 counterexample (Table 3, Row 2)**: on `r2Su2Lie 1 2` (`r = 1, s = 2`), the
printed `2`-form with `x* ∧ y*` coefficient `-(2(s^2 + 2r^2) / (s(s^2 - r^2)^3))` is not in
`ckyFormSubmodule (r2Su2Lie 1 2) 1`. -/
theorem table3_row2_printed_not_cky :
    let z₁ := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram 1 2)
      (hG := r2Su2Gram_posDef zero_lt_one (by norm_num)) 1
    let z₂ := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram 1 2)
      (hG := r2Su2Gram_posDef zero_lt_one (by norm_num)) 2
    let xStar := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram 1 2)
      (hG := r2Su2Gram_posDef zero_lt_one (by norm_num)) 3
    let yStar := GramLieAlgebra.coordOneFormBasis (b := r2Su2ProdBasis) (G := r2Su2Gram 1 2)
      (hG := r2Su2Gram_posDef zero_lt_one (by norm_num)) 4
    ((2 * ((2 : ℝ) ^ 2 + 2 * 1 ^ 2) / (1 ^ 2 * 2)) • (z₁.wedge z₂) -
      (6 * 1 / ((2 : ℝ) ^ 2 - 1 ^ 2) ^ (3 / 2 : ℝ)) • (z₁.wedge yStar + z₂.wedge xStar) -
      ((2 * ((2 : ℝ) ^ 2 + 2 * 1 ^ 2) / (2 * ((2 : ℝ) ^ 2 - 1 ^ 2) ^ 3)) •
        (xStar.wedge yStar) :
        (r2Su2Lie 1 2 zero_lt_one (by norm_num)) [⋀^Fin 2]→L[ℝ] ℝ)) ∉
      ckyFormSubmodule (r2Su2Lie 1 2 zero_lt_one (by norm_num)) 1 := by
  have h12 : r2Su2ToGrsEquiv 1 2 zero_lt_one (by norm_num) (GramLieAlgebra.basis 1) =
      grsBasis 1 2 1 := by
    apply (grsBasis 1 2).repr.injective; ext m
    rw [OrthonormalBasis.repr_apply_apply, grsLie_inner_basis, OrthonormalBasis.repr_apply_apply,
      grsLie_inner_basis, grsBasis_toLie, ← r2Su2Basis_eq 1 2 zero_lt_one (by norm_num),
      r2Su2ToGrsEquiv_coord 1 2 zero_lt_one (by norm_num),
      ← r2Su2Basis_equivFun 1 2 zero_lt_one (by norm_num), Module.Basis.equivFun_apply,
      Module.Basis.repr_self]
    fin_cases m <;> simp
  have h12_ne :
      r2Su2CKYForm 1 2 zero_lt_one (by norm_num) ![GramLieAlgebra.basis 1, GramLieAlgebra.basis 2] ≠
        0 := by
    rw [r2Su2CKYForm_def]
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.wedge_apply_one_one, GramLieAlgebra.coordOneFormBasis_apply_basis]
    norm_num
  refine not_ckyForm_of_printed_diff zero_lt_one (by norm_num)
    (r2Su2ToGrsEquiv 1 2 zero_lt_one (by norm_num))
    (r2Su2ToGrsEquiv_isIsometricLieEquiv 1 2 zero_lt_one (by norm_num)) h12
    (r2Su2ToGrsEquiv_pullback_grsCKYForm 1 2 zero_lt_one (by norm_num)) h12_ne (4 / 9)
    (by norm_num) ?_
  rw [r2Su2CKYForm_def]
  ext v; have hv : v = ![v 0, v 1] := by ext m; fin_cases m <;> rfl
  rw [hv]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.wedge_apply_one_one]
  ring

/-- **Erratum 3 counterexample (Table 3, Row 3)**: on `r2Sl2Lie 2 1` (`r = 2, s = 1`), the
printed `2`-form with `x* ∧ y*` coefficient `-(2(s^2 + 2r^2) / (s(s^2 - r^2)^3))` is not in
`ckyFormSubmodule (r2Sl2Lie 2 1) 1`. -/
theorem table3_row3_printed_not_cky :
    let z₁ := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram 2 1)
      (hG := r2Sl2Gram_posDef zero_lt_one (by norm_num)) 1
    let z₂ := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram 2 1)
      (hG := r2Sl2Gram_posDef zero_lt_one (by norm_num)) 2
    let xStar := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram 2 1)
      (hG := r2Sl2Gram_posDef zero_lt_one (by norm_num)) 3
    let yStar := GramLieAlgebra.coordOneFormBasis (b := r2Sl2ProdBasis) (G := r2Sl2Gram 2 1)
      (hG := r2Sl2Gram_posDef zero_lt_one (by norm_num)) 4
    ((2 * ((1 : ℝ) ^ 2 + 2 * 2 ^ 2) / (2 ^ 2 * 1)) • (z₁.wedge z₂) +
      (6 * 2 / ((2 : ℝ) ^ 2 - 1 ^ 2) ^ (3 / 2 : ℝ)) • (z₁.wedge yStar - z₂.wedge xStar) -
      ((2 * ((1 : ℝ) ^ 2 + 2 * 2 ^ 2) / (1 * ((1 : ℝ) ^ 2 - 2 ^ 2) ^ 3)) •
        (xStar.wedge yStar) :
        (r2Sl2Lie 2 1 zero_lt_one (by norm_num)) [⋀^Fin 2]→L[ℝ] ℝ)) ∉
      ckyFormSubmodule (r2Sl2Lie 2 1 zero_lt_one (by norm_num)) 1 := by
  have h12 : r2Sl2ToGrsEquiv 2 1 zero_lt_one (by norm_num) (GramLieAlgebra.basis 1) =
      grsBasis 2 1 1 := by
    apply (grsBasis 2 1).repr.injective; ext m
    rw [OrthonormalBasis.repr_apply_apply, grsLie_inner_basis, OrthonormalBasis.repr_apply_apply,
      grsLie_inner_basis, grsBasis_toLie, ← r2Sl2Basis_eq 2 1 zero_lt_one (by norm_num),
      r2Sl2ToGrsEquiv_coord 2 1 zero_lt_one (by norm_num),
      ← r2Sl2Basis_equivFun 2 1 zero_lt_one (by norm_num), Module.Basis.equivFun_apply,
      Module.Basis.repr_self]
    fin_cases m <;> simp
  have h12_ne :
      r2Sl2CKYForm 2 1 zero_lt_one (by norm_num) ![GramLieAlgebra.basis 1, GramLieAlgebra.basis 2] ≠
        0 := by
    rw [r2Sl2CKYForm_def]
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.wedge_apply_one_one, GramLieAlgebra.coordOneFormBasis_apply_basis]
    norm_num
  refine not_ckyForm_of_printed_diff (by norm_num) zero_lt_one
    (r2Sl2ToGrsEquiv 2 1 zero_lt_one (by norm_num))
    (r2Sl2ToGrsEquiv_isIsometricLieEquiv 2 1 zero_lt_one (by norm_num)) h12
    (r2Sl2ToGrsEquiv_pullback_grsCKYForm 2 1 zero_lt_one (by norm_num)) h12_ne (-16 / 9)
    (by norm_num) ?_
  rw [r2Sl2CKYForm_def]
  ext v; have hv : v = ![v 0, v 1] := by ext m; fin_cases m <;> rfl
  rw [hv]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.wedge_apply_one_one]
  ring

end Table3Forms

/-! ### 2. Remark 5.3, Center Dimension Bound, Mutual Exclusivity, and Theorem 5.4 -/

section ClassificationTheorem

theorem l59Lie_finrank_center (r : ℝ) (hr : 0 < r) :
    Module.finrank ℝ (LieAlgebra.center ℝ (l59Lie r hr)) = 2 :=
  (l59ToGrsEquiv_isIsometricLieEquiv r hr).finrank_center_eq.trans (grsLie_finrank_center hr hr)

theorem r2Su2Lie_finrank_center (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    Module.finrank ℝ (LieAlgebra.center ℝ (r2Su2Lie r s hr hrs)) = 2 :=
  (r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs).finrank_center_eq.trans
    (grsLie_finrank_center hr (hr.trans hrs))

theorem r2Sl2Lie_finrank_center (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    Module.finrank ℝ (LieAlgebra.center ℝ (r2Sl2Lie r s hs hsr)) = 2 :=
  (r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr).finrank_center_eq.trans
    (grsLie_finrank_center (hs.trans hsr) hs)

/-- **Remark 5.3 (part 1)**: `(L_{5,9}, \langle\cdot,\cdot\rangle_r)` admits no Sasakian
structure. -/
theorem l59Lie_not_isSasakianMetricLieAlgebra (r : ℝ) (hr : 0 < r) :
    ¬ IsSasakianMetricLieAlgebra (l59Lie r hr) := fun h ↦ by
  have h1 := h.finrank_center_le_one
  rw [l59Lie_finrank_center r hr] at h1
  omega

/-- **Remark 5.3 (part 2)**:
`(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})` admits no Sasakian
structure. -/
theorem r2Su2Lie_not_isSasakianMetricLieAlgebra (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    ¬ IsSasakianMetricLieAlgebra (r2Su2Lie r s hr hrs) := fun h ↦ by
  have h1 := h.finrank_center_le_one
  rw [r2Su2Lie_finrank_center r s hr hrs] at h1
  omega

/-- **Remark 5.3 (part 3)**:
`(\mathbb{R}^2 \times \mathfrak{sl}(2, \mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})` admits no
Sasakian structure. -/
theorem r2Sl2Lie_not_isSasakianMetricLieAlgebra (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    ¬ IsSasakianMetricLieAlgebra (r2Sl2Lie r s hs hsr) := fun h ↦ by
  have h1 := h.finrank_center_le_one
  rw [r2Sl2Lie_finrank_center r s hs hsr] at h1
  omega

/-- Any `5`-dimensional metric Lie algebra with `dim 𝔷 > 1` admitting a strict CKY tensor has
`dim 𝔷 = 2` (cases `dim 𝔷 = 3` by Lemma 5.1 and `dim 𝔷 ≥ 4` because `L = 𝔷 ⊕ ℝξ` is abelian,
contradicting Lemma 2.3). -/
theorem finrank_center_eq_two_of_exists_isStrictCKY {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5)
    (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L))
    (hex : ∃ T : L →ₗ[ℝ] L, IsStrictCKY T) :
    Module.finrank ℝ (LieAlgebra.center ℝ L) = 2 := by
  have hle : Module.finrank ℝ (LieAlgebra.center ℝ L) ≤ 5 := by
    change Module.finrank ℝ (LieAlgebra.center ℝ L).toSubmodule ≤ 5
    rw [← h5]
    exact Submodule.finrank_le _
  have hne3 : Module.finrank ℝ (LieAlgebra.center ℝ L) ≠ 3 :=
    fun h3 ↦ not_exists_isStrictCKY_of_finrank_center_eq_three h5 h3 hex
  have hlt4 : Module.finrank ℝ (LieAlgebra.center ℝ L) < 4 := by
    by_contra hge4
    push Not at hge4
    obtain ⟨T, ξ, hξ, hcky⟩ := hex
    let Z : Submodule ℝ L := (LieAlgebra.center ℝ L).toSubmodule
    have hξz : ξ ∈ Zᗮ := hcky.mem_center_orthogonal (by omega)
    have hZorth : Module.finrank ℝ Zᗮ ≤ 1 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal Z
      change Module.finrank ℝ (LieAlgebra.center ℝ L) + Module.finrank ℝ Zᗮ =
        Module.finrank ℝ L at hadd
      omega
    have hZorth_eq : Zᗮ = ℝ ∙ ξ := by
      have hle' : ℝ ∙ ξ ≤ Zᗮ := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hξz)
      have hle_fin := Submodule.finrank_mono hle'
      rw [finrank_span_singleton hξ] at hle_fin
      exact (Submodule.eq_of_le_of_finrank_eq hle'
        (by rw [finrank_span_singleton hξ]; omega)).symm
    have hdecomp : ∀ u : L, ∃ z ∈ LieAlgebra.center ℝ L, ∃ c : ℝ, z + c • ξ = u := by
      intro u
      have hu : u ∈ Z ⊔ Zᗮ := by
        rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
      rw [hZorth_eq] at hu
      obtain ⟨z, hz, v, hv, hzv⟩ := Submodule.mem_sup.mp hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact ⟨z, hz, c, hzv⟩
    have hbr0 : ∀ u v : L, ⁅u, v⁆ = 0 := fun u v ↦ by
      obtain ⟨z₁, hz₁, c₁, rfl⟩ := hdecomp u
      obtain ⟨z₂, hz₂, c₂, rfl⟩ := hdecomp v
      have hz1_l : ∀ w : L, ⁅z₁, w⁆ = 0 := fun w ↦ by
        rw [← lie_skew z₁ w, (LieModule.mem_maxTrivSubmodule ℝ L L z₁).mp hz₁ w, neg_zero]
      have hz2_r : ∀ w : L, ⁅w, z₂⁆ = 0 :=
        fun w ↦ (LieModule.mem_maxTrivSubmodule ℝ L L z₂).mp hz₂ w
      rw [add_lie, hz1_l, zero_add, smul_lie, lie_add, lie_smul, hz2_r, lie_self, smul_zero,
        add_zero, smul_zero]
    obtain ⟨w, hw, hwne⟩ := hcky.exists_mem_commutator_inner_ne_zero hξ (by omega)
    have hw' : w ∈ Submodule.span ℝ {⁅u, v⁆ | (u : L) (v : L)} := by
      rwa [← LieAlgebra.coe_derivedSeries_one_eq]
    have hzero : ∀ v ∈ Submodule.span ℝ {⁅u, v⁆ | (u : L) (v : L)}, v = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem _ h => obtain ⟨u, w', rfl⟩ := h; exact hbr0 u w'
      | zero => rfl
      | add _ _ _ _ h1 h2 => rw [h1, h2, add_zero]
      | smul c _ _ h1 => rw [h1, smul_zero]
    have hw0 : w = 0 := hzero w hw'
    exact hwne (by rw [hw0, inner_zero_right])
  omega

theorem l59Lie_not_isIsometricLieIsomorphic_r2Su2Lie {r r' s' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (hrs' : r' < s') :
    ¬ IsIsometricLieIsomorphic (l59Lie r hr) (r2Su2Lie r' s' hr' hrs') := fun h ↦ by
  have hgrs := (l59Lie_isIsometricLieIsomorphic_grsLie r hr).symm.trans
    (h.trans (r2Su2Lie_isIsometricLieIsomorphic_grsLie r' s' hr' hrs'))
  obtain ⟨hr_eq, hs_eq⟩ := (grsLie_isIsometricLieIsomorphic_iff hr hr hr' (hr'.trans hrs')).mp hgrs
  linarith

theorem l59Lie_not_isIsometricLieIsomorphic_r2Sl2Lie {r r' s' : ℝ} (hr : 0 < r)
    (hs' : 0 < s') (hsr' : s' < r') :
    ¬ IsIsometricLieIsomorphic (l59Lie r hr) (r2Sl2Lie r' s' hs' hsr') := fun h ↦ by
  have hgrs := (l59Lie_isIsometricLieIsomorphic_grsLie r hr).symm.trans
    (h.trans (r2Sl2Lie_isIsometricLieIsomorphic_grsLie r' s' hs' hsr'))
  obtain ⟨hr_eq, hs_eq⟩ := (grsLie_isIsometricLieIsomorphic_iff hr hr (hs'.trans hsr') hs').mp hgrs
  linarith

theorem r2Su2Lie_not_isIsometricLieIsomorphic_r2Sl2Lie {r s r' s' : ℝ} (hr : 0 < r)
    (hrs : r < s) (hs' : 0 < s') (hsr' : s' < r') :
    ¬ IsIsometricLieIsomorphic (r2Su2Lie r s hr hrs) (r2Sl2Lie r' s' hs' hsr') := fun h ↦ by
  have hgrs := (r2Su2Lie_isIsometricLieIsomorphic_grsLie r s hr hrs).symm.trans
    (h.trans (r2Sl2Lie_isIsometricLieIsomorphic_grsLie r' s' hs' hsr'))
  obtain ⟨hr_eq, hs_eq⟩ :=
    (grsLie_isIsometricLieIsomorphic_iff hr (hr.trans hrs) (hs'.trans hsr') hs').mp hgrs
  linarith

private lemma strictCKY_pullback_from_model {L M : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [TauCeti.NormedLieRing M] [LieAlgebra.InnerProductLieAlgebra ℝ M] [FiniteDimensional ℝ M]
    (h5 : Module.finrank ℝ L = 5) (h2 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 2)
    (φ : L ≃ₗᵢ[ℝ] M) (hφ : IsIsometricLieEquiv φ)
    {ωM : M [⋀^Fin 2]→L[ℝ] ℝ} {TM : M →ₗ[ℝ] M}
    (hTM_def : TM = endOfTwoForm ωM) (hTM_strict : IsStrictCKY TM)
    {T : L →ₗ[ℝ] L} {ξ : L} (hξ : ξ ≠ 0) (hT : IsCKYWith T ξ) :
    ∃ c : ℝ, c ≠ 0 ∧ T = c • φ.symm.toLinearEquiv.conj TM ∧
      twoFormOfEnd T hT.1 = c • pullbackFormEquiv φ 2 ωM := by
  obtain ⟨ξM, hξM, hckyM⟩ := hTM_strict
  have hTpull_strict : IsStrictCKY (φ.symm.toLinearEquiv.conj TM) := by
    refine ⟨φ.symm ξM, fun h0 ↦ hξM (φ.symm.injective (by simpa using h0)), ?_⟩
    exact hφ.symm.isCKYWith_conj hckyM
  obtain ⟨c, hc, hTeq⟩ := isStrictCKY_unique_up_to_smul h5 h2 hTpull_strict ⟨ξ, hξ, hT⟩
  refine ⟨c, hc, hTeq, ?_⟩
  ext v; have hv : v = ![v 0, v 1] := by ext m; fin_cases m <;> rfl
  rw [hv, twoFormOfEnd_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    pullbackFormEquiv_apply, hTeq, LinearMap.smul_apply, real_inner_smul_left,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hconj : ⟪(φ.symm.toLinearEquiv.conj TM) (v 0), v 1⟫ = ωM (φ ∘ ![v 0, v 1]) := by
    change ⟪φ.symm (TM (φ (v 0))), v 1⟫ = _
    rw [← φ.inner_map_map, φ.apply_symm_apply, hTM_def, inner_endOfTwoForm]
    have hcomp : φ ∘ ![v 0, v 1] = ![φ (v 0), φ (v 1)] := by ext m; fin_cases m <;> rfl
    rw [hcomp]
  rw [hconj]

/-- **Theorem 5.4**: Classification of `5`-dimensional metric Lie algebras
with center of dimension greater than `1` admitting a strict CKY tensor.
Any such metric Lie algebra `(L, ⟨·,·⟩)` has `dim 𝔷 = 2`, admits a unique strict CKY tensor up to
nonzero scaling, and is isometrically Lie isomorphic to a unique member of one and only one of
the three families:
1. `(L_{5,9}, ⟨·,·⟩_r)` (`r > 0`), with strict CKY `2`-form `l59CKYForm r hr`;
2. `(ℝ² × su(2), ⟨·,·⟩_{r,s})` (`0 < r < s`), with strict CKY `2`-form `r2Su2CKYForm r s hr hrs`;
3. `(ℝ² × sl(2, ℝ), ⟨·,·⟩_{r,s})` (`0 < s < r`), with strict CKY `2`-form
   `r2Sl2CKYForm r s hs hsr`. -/
theorem higherCenter_classification_5d {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L))
    (hex : ∃ T : L →ₗ[ℝ] L, IsStrictCKY T) :
    Module.finrank ℝ (LieAlgebra.center ℝ L) = 2 ∧
    (∀ {T₁ T₂ : L →ₗ[ℝ] L}, IsStrictCKY T₁ → IsStrictCKY T₂ → ∃ c : ℝ, c ≠ 0 ∧ T₂ = c • T₁) ∧
    ((∃ (r : ℝ) (hr : 0 < r) (φ : L ≃ₗᵢ[ℝ] l59Lie r hr), IsIsometricLieEquiv φ ∧
        (∀ r' hr', IsIsometricLieIsomorphic L (l59Lie r' hr') → r' = r) ∧
        (¬ ∃ r' s' hr' hrs', IsIsometricLieIsomorphic L (r2Su2Lie r' s' hr' hrs')) ∧
        (¬ ∃ r' s' hs' hsr', IsIsometricLieIsomorphic L (r2Sl2Lie r' s' hs' hsr')) ∧
        (∀ {T : L →ₗ[ℝ] L} {ξ : L}, ξ ≠ 0 → (hT : IsCKYWith T ξ) →
          ∃ c : ℝ, c ≠ 0 ∧ T = c • φ.symm.toLinearEquiv.conj (l59CKYEnd r hr) ∧
            twoFormOfEnd T hT.1 = c • pullbackFormEquiv φ 2 (l59CKYForm r hr))) ∨
     (∃ (r s : ℝ) (hr : 0 < r) (hrs : r < s) (φ : L ≃ₗᵢ[ℝ] r2Su2Lie r s hr hrs),
        IsIsometricLieEquiv φ ∧
        (∀ r' s' hr' hrs', IsIsometricLieIsomorphic L (r2Su2Lie r' s' hr' hrs') →
          r' = r ∧ s' = s) ∧
        (¬ ∃ r' hr', IsIsometricLieIsomorphic L (l59Lie r' hr')) ∧
        (¬ ∃ r' s' hs' hsr', IsIsometricLieIsomorphic L (r2Sl2Lie r' s' hs' hsr')) ∧
        (∀ {T : L →ₗ[ℝ] L} {ξ : L}, ξ ≠ 0 → (hT : IsCKYWith T ξ) →
          ∃ c : ℝ, c ≠ 0 ∧ T = c • φ.symm.toLinearEquiv.conj (r2Su2CKYEnd r s hr hrs) ∧
            twoFormOfEnd T hT.1 = c • pullbackFormEquiv φ 2 (r2Su2CKYForm r s hr hrs))) ∨
     (∃ (r s : ℝ) (hs : 0 < s) (hsr : s < r) (φ : L ≃ₗᵢ[ℝ] r2Sl2Lie r s hs hsr),
        IsIsometricLieEquiv φ ∧
        (∀ r' s' hs' hsr', IsIsometricLieIsomorphic L (r2Sl2Lie r' s' hs' hsr') →
          r' = r ∧ s' = s) ∧
        (¬ ∃ r' hr', IsIsometricLieIsomorphic L (l59Lie r' hr')) ∧
        (¬ ∃ r' s' hr' hrs', IsIsometricLieIsomorphic L (r2Su2Lie r' s' hr' hrs')) ∧
        (∀ {T : L →ₗ[ℝ] L} {ξ : L}, ξ ≠ 0 → (hT : IsCKYWith T ξ) →
          ∃ c : ℝ, c ≠ 0 ∧ T = c • φ.symm.toLinearEquiv.conj (r2Sl2CKYEnd r s hs hsr) ∧
            twoFormOfEnd T hT.1 = c • pullbackFormEquiv φ 2 (r2Sl2CKYForm r s hs hsr)))) := by
  have h2 : Module.finrank ℝ (LieAlgebra.center ℝ L) = 2 :=
    finrank_center_eq_two_of_exists_isStrictCKY h5 hgt hex
  refine ⟨h2, fun h1 h2' ↦ isStrictCKY_unique_up_to_smul h5 h2 h1 h2', ?_⟩
  obtain ⟨r, s, hr, hs, ψ, hψ⟩ :=
    (exists_isStrictCKY_iff_exists_isIsometricLieIsomorphic_grsLie h5 h2).mp hex
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · right; left
    let φ := ψ.trans (r2Su2ToGrsEquiv r s hr hrs).symm
    have hφ : IsIsometricLieEquiv φ :=
      hψ.trans (r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs).symm
    have hL : IsIsometricLieIsomorphic L (r2Su2Lie r s hr hrs) := ⟨φ, hφ⟩
    refine ⟨r, s, hr, hrs, φ, hφ, ?_, ?_, ?_, fun hξ hT ↦ ?_⟩
    · intro r' s' hr' hrs' h'
      exact ((r2Su2Lie_isIsometricLieIsomorphic_iff hr' hrs' hr hrs).mp (h'.symm.trans hL))
    · rintro ⟨r', hr', h'⟩
      exact l59Lie_not_isIsometricLieIsomorphic_r2Su2Lie hr' hr hrs (h'.symm.trans hL)
    · rintro ⟨r', s', hs', hsr', h'⟩
      exact r2Su2Lie_not_isIsometricLieIsomorphic_r2Sl2Lie hr hrs hs' hsr' (hL.symm.trans h')
    · exact strictCKY_pullback_from_model h5 h2 φ hφ (r2Su2CKYEnd_def r s hr hrs)
        (r2Su2CKYEnd_isStrictCKY r s hr hrs) hξ hT
  · left
    let φ := ψ.trans (l59ToGrsEquiv r hr).symm
    have hφ : IsIsometricLieEquiv φ := hψ.trans (l59ToGrsEquiv_isIsometricLieEquiv r hr).symm
    have hL : IsIsometricLieIsomorphic L (l59Lie r hr) := ⟨φ, hφ⟩
    refine ⟨r, hr, φ, hφ, ?_, ?_, ?_, fun hξ hT ↦ ?_⟩
    · intro r' hr' h'
      exact (l59Lie_isIsometricLieIsomorphic_iff hr' hr).mp (h'.symm.trans hL)
    · rintro ⟨r', s', hr', hrs', h'⟩
      exact l59Lie_not_isIsometricLieIsomorphic_r2Su2Lie hr hr' hrs' (hL.symm.trans h')
    · rintro ⟨r', s', hs', hsr', h'⟩
      exact l59Lie_not_isIsometricLieIsomorphic_r2Sl2Lie hr hs' hsr' (hL.symm.trans h')
    · exact strictCKY_pullback_from_model h5 h2 φ hφ (l59CKYEnd_def r hr)
        (l59CKYEnd_isStrictCKY r hr) hξ hT
  · right; right
    let φ := ψ.trans (r2Sl2ToGrsEquiv r s hs hsr).symm
    have hφ : IsIsometricLieEquiv φ :=
      hψ.trans (r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr).symm
    have hL : IsIsometricLieIsomorphic L (r2Sl2Lie r s hs hsr) := ⟨φ, hφ⟩
    refine ⟨r, s, hs, hsr, φ, hφ, ?_, ?_, ?_, fun hξ hT ↦ ?_⟩
    · intro r' s' hs' hsr' h'
      exact ((r2Sl2Lie_isIsometricLieIsomorphic_iff hs' hsr' hs hsr).mp (h'.symm.trans hL))
    · rintro ⟨r', hr', h'⟩
      exact l59Lie_not_isIsometricLieIsomorphic_r2Sl2Lie hr' hs hsr (h'.symm.trans hL)
    · rintro ⟨r', s', hr', hrs', h'⟩
      exact r2Su2Lie_not_isIsometricLieIsomorphic_r2Sl2Lie hr' hrs' hs hsr (h'.symm.trans hL)
    · exact strictCKY_pullback_from_model h5 h2 φ hφ (r2Sl2CKYEnd_def r s hs hsr)
        (r2Sl2CKYEnd_isStrictCKY r s hs hsr) hξ hT

/-- **Theorem 5.4 (converse)**: every member of the three families `(L_{5,9}, ⟨·,·⟩_r)`,
`(ℝ² × su(2), ⟨·,·⟩_{r,s})` (`0 < r < s`), and `(ℝ² × sl(2, ℝ), ⟨·,·⟩_{r,s})` (`0 < s < r`) is
`5`-dimensional with `dim 𝔷 = 2` and admits a strict CKY tensor. -/
theorem higherCenter_classification_5d_converse :
    (∀ (r : ℝ) (hr : 0 < r),
      Module.finrank ℝ (l59Lie r hr) = 5 ∧
      1 < Module.finrank ℝ (LieAlgebra.center ℝ (l59Lie r hr)) ∧
      ∃ T, IsStrictCKY (L := l59Lie r hr) T) ∧
    (∀ (r s : ℝ) (hr : 0 < r) (hrs : r < s),
      Module.finrank ℝ (r2Su2Lie r s hr hrs) = 5 ∧
      1 < Module.finrank ℝ (LieAlgebra.center ℝ (r2Su2Lie r s hr hrs)) ∧
      ∃ T, IsStrictCKY (L := r2Su2Lie r s hr hrs) T) ∧
    (∀ (r s : ℝ) (hs : 0 < s) (hsr : s < r),
      Module.finrank ℝ (r2Sl2Lie r s hs hsr) = 5 ∧
      1 < Module.finrank ℝ (LieAlgebra.center ℝ (r2Sl2Lie r s hs hsr)) ∧
      ∃ T, IsStrictCKY (L := r2Sl2Lie r s hs hsr) T) :=
  ⟨fun r hr ↦ ⟨l59Lie_finrank r hr, by rw [l59Lie_finrank_center r hr]; decide,
      ⟨l59CKYEnd r hr, l59CKYEnd_isStrictCKY r hr⟩⟩,
   fun r s hr hrs ↦ ⟨r2Su2Lie_finrank r s hr hrs,
      by rw [r2Su2Lie_finrank_center r s hr hrs]; decide,
      ⟨r2Su2CKYEnd r s hr hrs, r2Su2CKYEnd_isStrictCKY r s hr hrs⟩⟩,
   fun r s hs hsr ↦ ⟨r2Sl2Lie_finrank r s hs hsr,
      by rw [r2Sl2Lie_finrank_center r s hs hsr]; decide,
      ⟨r2Sl2CKYEnd r s hs hsr, r2Sl2CKYEnd_isStrictCKY r s hs hsr⟩⟩⟩

end ClassificationTheorem

end Papers.arxiv_2012_11054

end
