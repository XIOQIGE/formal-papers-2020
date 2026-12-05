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

public import Papers.arxiv_2012_11054.HigherCenterClassification
public import Papers.arxiv_2012_11054.VectorSpaceCKY

/-!
# Spaces of CKY, KY, and $*$-KY Forms on the Table 3 Metric Lie Algebras

Formalizes Remark 6.5 (`main.tex` lines 1528–1530) and the Table 3 consequences of Propositions
`\label{never_closed}` and
`\label{kyT0}`, Theorem `\label{CKYspace}`, Remark 6.3, and Corollary `\label{3forms}` of
`arXiv:2012.11054` for all three higher-center families:
1. `(L_{5,9}, \langle\cdot,\cdot\rangle_r)` (`l59Lie r hr`, `r > 0`);
2. `(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})`
   (`r2Su2Lie r s hr hrs`, `0 < r < s`);
3. `(\mathbb{R}^2 \times \mathfrak{sl}(2,\mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})`
   (`r2Sl2Lie r s hs hsr`, `0 < s < r`).

## Main declarations

* `Papers.arxiv_2012_11054.l59Lie_kyFormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.l59Lie_starKyFormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.l59Lie_ckyFormSubmodule_eq_span`,
  `Papers.arxiv_2012_11054.l59Lie_finrank_ckyFormSubmodule`,
  `Papers.arxiv_2012_11054.l59Lie_ky3FormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.l59Lie_starKy3FormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.l59Lie_cky3FormSubmodule_eq_span`,
  `Papers.arxiv_2012_11054.l59Lie_finrank_cky3FormSubmodule`,
  `Papers.arxiv_2012_11054.l59Lie_ckySpace_two_and_three_forms`,
  `Papers.arxiv_2012_11054.l59CKYForm_not_isClosedForm`,
  `Papers.arxiv_2012_11054.l59Lie_isKY_eq_zero`: CKY, KY, and $*$-KY spaces and tensor
  consequences on `(L_{5,9}, \langle\cdot,\cdot\rangle_r)`.
* `Papers.arxiv_2012_11054.r2Su2Lie_kyFormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.r2Su2Lie_starKyFormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.r2Su2Lie_ckyFormSubmodule_eq_span`,
  `Papers.arxiv_2012_11054.r2Su2Lie_finrank_ckyFormSubmodule`,
  `Papers.arxiv_2012_11054.r2Su2Lie_ky3FormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.r2Su2Lie_starKy3FormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.r2Su2Lie_cky3FormSubmodule_eq_span`,
  `Papers.arxiv_2012_11054.r2Su2Lie_finrank_cky3FormSubmodule`,
  `Papers.arxiv_2012_11054.r2Su2Lie_ckySpace_two_and_three_forms`,
  `Papers.arxiv_2012_11054.r2Su2CKYForm_not_isClosedForm`,
  `Papers.arxiv_2012_11054.r2Su2Lie_isKY_eq_zero`: CKY, KY, and $*$-KY spaces and tensor
  consequences on `(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})`.
* `Papers.arxiv_2012_11054.r2Sl2Lie_kyFormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_starKyFormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_ckyFormSubmodule_eq_span`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_finrank_ckyFormSubmodule`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_ky3FormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_starKy3FormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_cky3FormSubmodule_eq_span`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_finrank_cky3FormSubmodule`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_ckySpace_two_and_three_forms`,
  `Papers.arxiv_2012_11054.r2Sl2CKYForm_not_isClosedForm`,
  `Papers.arxiv_2012_11054.r2Sl2Lie_isKY_eq_zero`: CKY, KY, and $*$-KY spaces and tensor
  consequences on
  `(\mathbb{R}^2 \times \mathfrak{sl}(2,\mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})`.
* `Papers.arxiv_2012_11054.table3_ckySpace_two_and_three_forms`: combined statement for all
  three families.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 6, Remark 6.5 (lines 1528–1530) and Table 3
  consequences of `\label{never_closed}`, Remark 6.3, and
  `\label{3forms}`.

## Formalization Notes

None (uses the repaired `r2Su2CKYForm` and `r2Sl2CKYForm` from
`Papers/arxiv_2012_11054/HigherCenterClassification.lean`).
-/

public section

open Module TauCeti

noncomputable section

namespace Papers.arxiv_2012_11054

section PrivateHelpers

private lemma cky3FormSubmodule_eq_span_of_orientation_of_cky1 {L : Type*}
    [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) [Fact (Module.finrank ℝ L = 5)]
    (o : Orientation ℝ L (Fin 5)) {ω : L [⋀^Fin 2]→L[ℝ] ℝ}
    (hspan : ckyFormSubmodule L 1 = ℝ ∙ ω) :
    ckyFormSubmodule L 2 = ℝ ∙ (o.formHodgeStar (k := 2) (l := 3) (by omega) ω) := by
  let eqv := ckyFormHodgeStarEquiv o (p := 1) (q := 2) (by omega)
  have hmem0 : ω ∈ ckyFormSubmodule L 1 := hspan ▸ Submodule.mem_span_singleton_self ω
  refine le_antisymm (fun η hη ↦ ?_) ?_
  · obtain ⟨⟨α, hα⟩, heqv⟩ := eqv.surjective ⟨η, hη⟩
    have hη_eq : o.formHodgeStar (k := 2) (l := 3) (by omega) α = η := congrArg Subtype.val heqv
    rw [hspan, Submodule.mem_span_singleton] at hα
    obtain ⟨c, rfl⟩ := hα
    rw [← hη_eq, map_smul]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact (eqv ⟨ω, hmem0⟩).2

private lemma isKY_eq_zero_of_equiv_grs {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {φ : L ≃ₗᵢ[ℝ] grsLie r s}
    (hφ : IsIsometricLieEquiv φ) {T : L →ₗ[ℝ] L} (hT : IsKY T) : T = 0 := by
  have hconj : IsKY (φ.toLinearEquiv.conj T) := by
    have hc := hφ.isCKYWith_conj hT
    rwa [map_zero] at hc
  have h0 := grsLie_isKY_eq_zero hr hs hconj
  ext x
  apply φ.injective
  have hc : φ (T x) = (φ.toLinearEquiv.conj T) (φ x) := by simp [LinearEquiv.conj_apply]
  simp [hc, h0]

end PrivateHelpers

/-! ### 1. Table 3 Row 1: $(L_{5,9}, \langle\cdot,\cdot\rangle_r)$ (`r > 0`) -/

section L59Spaces

/-- The space of left-invariant Killing-Yano `2`-forms on `l59Lie r hr` is trivial. -/
theorem l59Lie_kyFormSubmodule_eq_bot (r : ℝ) (hr : 0 < r) :
    kyFormSubmodule (l59Lie r hr) 1 = ⊥ :=
  ((l59ToGrsEquiv_isIsometricLieEquiv r hr).kyFormSubmodule_eq_bot_iff 1).mpr
    (grsLie_kyFormSubmodule_eq_bot hr hr)

/-- The space of left-invariant $*$-Killing-Yano `2`-forms on `l59Lie r hr` is trivial. -/
theorem l59Lie_starKyFormSubmodule_eq_bot (r : ℝ) (hr : 0 < r) :
    starKyFormSubmodule (l59Lie r hr) 1 = ⊥ :=
  ((l59ToGrsEquiv_isIsometricLieEquiv r hr).starKyFormSubmodule_eq_bot_iff 1).mpr
    (grsLie_starKyFormSubmodule_eq_bot hr hr)

/-- The space of left-invariant CKY `2`-forms on `l59Lie r hr` is spanned by `l59CKYForm r hr`. -/
theorem l59Lie_ckyFormSubmodule_eq_span (r : ℝ) (hr : 0 < r) :
    ckyFormSubmodule (l59Lie r hr) 1 = ℝ ∙ l59CKYForm r hr := by
  rw [← l59ToGrsEquiv_pullback_grsCKYForm r hr]
  exact (l59ToGrsEquiv_isIsometricLieEquiv r hr).ckyFormSubmodule_eq_span_pullback 1
    (grsLie_ckyFormSubmodule_eq_span hr hr)

/-- The space of left-invariant CKY `2`-forms on `l59Lie r hr` is `1`-dimensional. -/
theorem l59Lie_finrank_ckyFormSubmodule (r : ℝ) (hr : 0 < r) :
    Module.finrank ℝ (ckyFormSubmodule (l59Lie r hr) 1) = 1 :=
  ((l59ToGrsEquiv_isIsometricLieEquiv r hr).finrank_ckyFormSubmodule_eq 1).trans
    (grsLie_finrank_ckyFormSubmodule hr hr)

/-- The space of left-invariant Killing-Yano `3`-forms on `l59Lie r hr` is trivial. -/
theorem l59Lie_ky3FormSubmodule_eq_bot (r : ℝ) (hr : 0 < r) :
    kyFormSubmodule (l59Lie r hr) 2 = ⊥ :=
  ((l59ToGrsEquiv_isIsometricLieEquiv r hr).kyFormSubmodule_eq_bot_iff 2).mpr
    (grsLie_ky3FormSubmodule_eq_bot hr hr)

/-- The space of left-invariant $*$-Killing-Yano `3`-forms on `l59Lie r hr` is trivial. -/
theorem l59Lie_starKy3FormSubmodule_eq_bot (r : ℝ) (hr : 0 < r) :
    starKyFormSubmodule (l59Lie r hr) 2 = ⊥ :=
  ((l59ToGrsEquiv_isIsometricLieEquiv r hr).starKyFormSubmodule_eq_bot_iff 2).mpr
    (grsLie_starKy3FormSubmodule_eq_bot hr hr)

/-- The space of left-invariant CKY `3`-forms on `l59Lie r hr` is spanned by the pullback of
`grsCKYThreeForm r r` along `l59ToGrsEquiv r hr`. -/
theorem l59Lie_cky3FormSubmodule_eq_span (r : ℝ) (hr : 0 < r) :
    ckyFormSubmodule (l59Lie r hr) 2 =
      ℝ ∙ pullbackFormEquiv (l59ToGrsEquiv r hr) 3 (grsCKYThreeForm r r) :=
  (l59ToGrsEquiv_isIsometricLieEquiv r hr).ckyFormSubmodule_eq_span_pullback 2
    (grsLie_cky3FormSubmodule_eq_span hr hr)

/-- The space of left-invariant CKY `3`-forms on `l59Lie r hr` is spanned by the Hodge dual of
`l59CKYForm r hr` with respect to any orientation `o`. -/
theorem l59Lie_cky3FormSubmodule_eq_span_of_orientation (r : ℝ) (hr : 0 < r)
    [Fact (Module.finrank ℝ (l59Lie r hr) = 5)] (o : Orientation ℝ (l59Lie r hr) (Fin 5)) :
    ckyFormSubmodule (l59Lie r hr) 2 =
      ℝ ∙ (o.formHodgeStar (k := 2) (l := 3) (by rw [l59Lie_finrank]) (l59CKYForm r hr)) :=
  cky3FormSubmodule_eq_span_of_orientation_of_cky1 (l59Lie_finrank r hr) o
    (l59Lie_ckyFormSubmodule_eq_span r hr)

/-- The space of left-invariant CKY `3`-forms on `l59Lie r hr` is `1`-dimensional. -/
theorem l59Lie_finrank_cky3FormSubmodule (r : ℝ) (hr : 0 < r) :
    Module.finrank ℝ (ckyFormSubmodule (l59Lie r hr) 2) = 1 :=
  ((l59ToGrsEquiv_isIsometricLieEquiv r hr).finrank_ckyFormSubmodule_eq 2).trans
    (grsLie_finrank_cky3FormSubmodule hr hr)

/-- Combined `2`-form and `3`-form characterization on `l59Lie r hr`: trivial KY and $*$-KY
subspaces and `1`-dimensional CKY spaces in degrees `2` and `3`. -/
theorem l59Lie_ckySpace_two_and_three_forms (r : ℝ) (hr : 0 < r) :
    kyFormSubmodule (l59Lie r hr) 1 = ⊥ ∧
      starKyFormSubmodule (l59Lie r hr) 1 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule (l59Lie r hr) 1) = 1 ∧
      kyFormSubmodule (l59Lie r hr) 2 = ⊥ ∧
      starKyFormSubmodule (l59Lie r hr) 2 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule (l59Lie r hr) 2) = 1 :=
  (l59ToGrsEquiv_isIsometricLieEquiv r hr).ckySpace_two_and_three_forms_iff.mpr
    ⟨grsLie_kyFormSubmodule_eq_bot hr hr,
      grsLie_starKyFormSubmodule_eq_bot hr hr,
      grsLie_finrank_ckyFormSubmodule hr hr,
      grsLie_ky3FormSubmodule_eq_bot hr hr,
      grsLie_starKy3FormSubmodule_eq_bot hr hr,
      grsLie_finrank_cky3FormSubmodule hr hr⟩

/-- The canonical strict CKY `2`-form `l59CKYForm r hr` on `l59Lie r hr` is not closed. -/
theorem l59CKYForm_not_isClosedForm (r : ℝ) (hr : 0 < r) :
    ¬ IsClosedForm (l59CKYForm r hr) := by
  rw [← l59ToGrsEquiv_pullback_grsCKYForm r hr,
    isClosedForm_pullback_iff (l59ToGrsEquiv_isIsometricLieEquiv r hr) 2]
  exact grsCKYForm_not_isClosedForm hr hr

/-- The canonical strict CKY `2`-form `l59CKYForm r hr` does not lie in the $*$-KY subspace of
`l59Lie r hr`. -/
theorem l59CKYForm_notMem_starKyFormSubmodule (r : ℝ) (hr : 0 < r) :
    l59CKYForm r hr ∉ starKyFormSubmodule (l59Lie r hr) 1 := fun hmem ↦
  l59CKYForm_not_isClosedForm r hr ((isStarKYForm_iff _).mp hmem).2

/-- On `l59Lie r hr`, the sum of KY and $*$-KY `2`-forms is strictly contained in the space of
CKY `2`-forms. -/
theorem l59Lie_ky_sup_starKy_lt_cky (r : ℝ) (hr : 0 < r) :
    (kyFormSubmodule (l59Lie r hr) 1 ⊔ starKyFormSubmodule (l59Lie r hr) 1) <
      ckyFormSubmodule (l59Lie r hr) 1 :=
  ky_sup_starKy_lt_cky_of_isStrictCKY_higher_center (l59Lie_finrank r hr)
    (by rw [l59Lie_finrank_center r hr]; decide)
    ⟨l59CKYEnd r hr, l59CKYEnd_isStrictCKY r hr⟩

/-- Every left-invariant Killing-Yano tensor on `l59Lie r hr` vanishes. -/
theorem l59Lie_isKY_eq_zero (r : ℝ) (hr : 0 < r)
    {T : l59Lie r hr →ₗ[ℝ] l59Lie r hr} (hT : IsKY T) : T = 0 :=
  isKY_eq_zero_of_equiv_grs hr hr (l59ToGrsEquiv_isIsometricLieEquiv r hr) hT

/-- Every parallel skew-symmetric endomorphism on `l59Lie r hr` vanishes. -/
theorem l59Lie_isParallelEnd_eq_zero (r : ℝ) (hr : 0 < r)
    {T : l59Lie r hr →ₗ[ℝ] l59Lie r hr} (hsk : IsSkewSymmetric T) (hpar : IsParallelEnd T) :
    T = 0 :=
  l59Lie_isKY_eq_zero r hr (hpar.isKY hsk)

end L59Spaces

/-! ### 2. Table 3 Row 2:
$(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})$ (`0 < r < s`) -/

section R2Su2Spaces

/-- The space of left-invariant Killing-Yano `2`-forms on `r2Su2Lie r s hr hrs` is trivial. -/
theorem r2Su2Lie_kyFormSubmodule_eq_bot (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    kyFormSubmodule (r2Su2Lie r s hr hrs) 1 = ⊥ :=
  ((r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs).kyFormSubmodule_eq_bot_iff 1).mpr
    (grsLie_kyFormSubmodule_eq_bot hr (hr.trans hrs))

/-- The space of left-invariant $*$-Killing-Yano `2`-forms on `r2Su2Lie r s hr hrs` is
trivial. -/
theorem r2Su2Lie_starKyFormSubmodule_eq_bot (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    starKyFormSubmodule (r2Su2Lie r s hr hrs) 1 = ⊥ :=
  ((r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs).starKyFormSubmodule_eq_bot_iff 1).mpr
    (grsLie_starKyFormSubmodule_eq_bot hr (hr.trans hrs))

/-- The space of left-invariant CKY `2`-forms on `r2Su2Lie r s hr hrs` is spanned by
`r2Su2CKYForm r s hr hrs`. -/
theorem r2Su2Lie_ckyFormSubmodule_eq_span (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    ckyFormSubmodule (r2Su2Lie r s hr hrs) 1 = ℝ ∙ r2Su2CKYForm r s hr hrs := by
  rw [← r2Su2ToGrsEquiv_pullback_grsCKYForm r s hr hrs]
  exact (r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs).ckyFormSubmodule_eq_span_pullback 1
    (grsLie_ckyFormSubmodule_eq_span hr (hr.trans hrs))

/-- The space of left-invariant CKY `2`-forms on `r2Su2Lie r s hr hrs` is `1`-dimensional. -/
theorem r2Su2Lie_finrank_ckyFormSubmodule (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    Module.finrank ℝ (ckyFormSubmodule (r2Su2Lie r s hr hrs) 1) = 1 :=
  ((r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs).finrank_ckyFormSubmodule_eq 1).trans
    (grsLie_finrank_ckyFormSubmodule hr (hr.trans hrs))

/-- The space of left-invariant Killing-Yano `3`-forms on `r2Su2Lie r s hr hrs` is trivial. -/
theorem r2Su2Lie_ky3FormSubmodule_eq_bot (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    kyFormSubmodule (r2Su2Lie r s hr hrs) 2 = ⊥ :=
  ((r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs).kyFormSubmodule_eq_bot_iff 2).mpr
    (grsLie_ky3FormSubmodule_eq_bot hr (hr.trans hrs))

/-- The space of left-invariant $*$-Killing-Yano `3`-forms on `r2Su2Lie r s hr hrs` is
trivial. -/
theorem r2Su2Lie_starKy3FormSubmodule_eq_bot (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    starKyFormSubmodule (r2Su2Lie r s hr hrs) 2 = ⊥ :=
  ((r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs).starKyFormSubmodule_eq_bot_iff 2).mpr
    (grsLie_starKy3FormSubmodule_eq_bot hr (hr.trans hrs))

/-- The space of left-invariant CKY `3`-forms on `r2Su2Lie r s hr hrs` is spanned by the
pullback of `grsCKYThreeForm r s` along `r2Su2ToGrsEquiv r s hr hrs`. -/
theorem r2Su2Lie_cky3FormSubmodule_eq_span (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    ckyFormSubmodule (r2Su2Lie r s hr hrs) 2 =
      ℝ ∙ pullbackFormEquiv (r2Su2ToGrsEquiv r s hr hrs) 3 (grsCKYThreeForm r s) :=
  (r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs).ckyFormSubmodule_eq_span_pullback 2
    (grsLie_cky3FormSubmodule_eq_span hr (hr.trans hrs))

/-- The space of left-invariant CKY `3`-forms on `r2Su2Lie r s hr hrs` is spanned by the Hodge
dual of `r2Su2CKYForm r s hr hrs` with respect to any orientation `o`. -/
theorem r2Su2Lie_cky3FormSubmodule_eq_span_of_orientation (r s : ℝ) (hr : 0 < r) (hrs : r < s)
    [Fact (Module.finrank ℝ (r2Su2Lie r s hr hrs) = 5)]
    (o : Orientation ℝ (r2Su2Lie r s hr hrs) (Fin 5)) :
    ckyFormSubmodule (r2Su2Lie r s hr hrs) 2 =
      ℝ ∙ (o.formHodgeStar (k := 2) (l := 3) (by rw [r2Su2Lie_finrank])
        (r2Su2CKYForm r s hr hrs)) :=
  cky3FormSubmodule_eq_span_of_orientation_of_cky1 (r2Su2Lie_finrank r s hr hrs) o
    (r2Su2Lie_ckyFormSubmodule_eq_span r s hr hrs)

/-- The space of left-invariant CKY `3`-forms on `r2Su2Lie r s hr hrs` is `1`-dimensional. -/
theorem r2Su2Lie_finrank_cky3FormSubmodule (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    Module.finrank ℝ (ckyFormSubmodule (r2Su2Lie r s hr hrs) 2) = 1 :=
  ((r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs).finrank_ckyFormSubmodule_eq 2).trans
    (grsLie_finrank_cky3FormSubmodule hr (hr.trans hrs))

/-- Combined `2`-form and `3`-form characterization on `r2Su2Lie r s hr hrs`: trivial KY and
$*$-KY subspaces and `1`-dimensional CKY spaces in degrees `2` and `3`. -/
theorem r2Su2Lie_ckySpace_two_and_three_forms (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    kyFormSubmodule (r2Su2Lie r s hr hrs) 1 = ⊥ ∧
      starKyFormSubmodule (r2Su2Lie r s hr hrs) 1 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule (r2Su2Lie r s hr hrs) 1) = 1 ∧
      kyFormSubmodule (r2Su2Lie r s hr hrs) 2 = ⊥ ∧
      starKyFormSubmodule (r2Su2Lie r s hr hrs) 2 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule (r2Su2Lie r s hr hrs) 2) = 1 :=
  (r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs).ckySpace_two_and_three_forms_iff.mpr
    ⟨grsLie_kyFormSubmodule_eq_bot hr (hr.trans hrs),
      grsLie_starKyFormSubmodule_eq_bot hr (hr.trans hrs),
      grsLie_finrank_ckyFormSubmodule hr (hr.trans hrs),
      grsLie_ky3FormSubmodule_eq_bot hr (hr.trans hrs),
      grsLie_starKy3FormSubmodule_eq_bot hr (hr.trans hrs),
      grsLie_finrank_cky3FormSubmodule hr (hr.trans hrs)⟩

/-- The canonical strict CKY `2`-form `r2Su2CKYForm r s hr hrs` on `r2Su2Lie r s hr hrs` is not
closed. -/
theorem r2Su2CKYForm_not_isClosedForm (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    ¬ IsClosedForm (r2Su2CKYForm r s hr hrs) := by
  rw [← r2Su2ToGrsEquiv_pullback_grsCKYForm r s hr hrs,
    isClosedForm_pullback_iff (r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs) 2]
  exact grsCKYForm_not_isClosedForm hr (hr.trans hrs)

/-- The canonical strict CKY `2`-form `r2Su2CKYForm r s hr hrs` does not lie in the $*$-KY
subspace of `r2Su2Lie r s hr hrs`. -/
theorem r2Su2CKYForm_notMem_starKyFormSubmodule (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    r2Su2CKYForm r s hr hrs ∉ starKyFormSubmodule (r2Su2Lie r s hr hrs) 1 := fun hmem ↦
  r2Su2CKYForm_not_isClosedForm r s hr hrs ((isStarKYForm_iff _).mp hmem).2

/-- On `r2Su2Lie r s hr hrs`, the sum of KY and $*$-KY `2`-forms is strictly contained in the
space of CKY `2`-forms. -/
theorem r2Su2Lie_ky_sup_starKy_lt_cky (r s : ℝ) (hr : 0 < r) (hrs : r < s) :
    (kyFormSubmodule (r2Su2Lie r s hr hrs) 1 ⊔
        starKyFormSubmodule (r2Su2Lie r s hr hrs) 1) <
      ckyFormSubmodule (r2Su2Lie r s hr hrs) 1 :=
  ky_sup_starKy_lt_cky_of_isStrictCKY_higher_center (r2Su2Lie_finrank r s hr hrs)
    (by rw [r2Su2Lie_finrank_center r s hr hrs]; decide)
    ⟨r2Su2CKYEnd r s hr hrs, r2Su2CKYEnd_isStrictCKY r s hr hrs⟩

/-- Every left-invariant Killing-Yano tensor on `r2Su2Lie r s hr hrs` vanishes. -/
theorem r2Su2Lie_isKY_eq_zero (r s : ℝ) (hr : 0 < r) (hrs : r < s)
    {T : r2Su2Lie r s hr hrs →ₗ[ℝ] r2Su2Lie r s hr hrs} (hT : IsKY T) : T = 0 :=
  isKY_eq_zero_of_equiv_grs hr (hr.trans hrs)
    (r2Su2ToGrsEquiv_isIsometricLieEquiv r s hr hrs) hT

/-- Every parallel skew-symmetric endomorphism on `r2Su2Lie r s hr hrs` vanishes. -/
theorem r2Su2Lie_isParallelEnd_eq_zero (r s : ℝ) (hr : 0 < r) (hrs : r < s)
    {T : r2Su2Lie r s hr hrs →ₗ[ℝ] r2Su2Lie r s hr hrs} (hsk : IsSkewSymmetric T)
    (hpar : IsParallelEnd T) : T = 0 :=
  r2Su2Lie_isKY_eq_zero r s hr hrs (hpar.isKY hsk)

end R2Su2Spaces

/-! ### 3. Table 3 Row 3:
$(\mathbb{R}^2 \times \mathfrak{sl}(2, \mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})$
(`0 < s < r`) -/

section R2Sl2Spaces

/-- The space of left-invariant Killing-Yano `2`-forms on `r2Sl2Lie r s hs hsr` is trivial. -/
theorem r2Sl2Lie_kyFormSubmodule_eq_bot (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    kyFormSubmodule (r2Sl2Lie r s hs hsr) 1 = ⊥ :=
  ((r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr).kyFormSubmodule_eq_bot_iff 1).mpr
    (grsLie_kyFormSubmodule_eq_bot (hs.trans hsr) hs)

/-- The space of left-invariant $*$-Killing-Yano `2`-forms on `r2Sl2Lie r s hs hsr` is
trivial. -/
theorem r2Sl2Lie_starKyFormSubmodule_eq_bot (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    starKyFormSubmodule (r2Sl2Lie r s hs hsr) 1 = ⊥ :=
  ((r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr).starKyFormSubmodule_eq_bot_iff 1).mpr
    (grsLie_starKyFormSubmodule_eq_bot (hs.trans hsr) hs)

/-- The space of left-invariant CKY `2`-forms on `r2Sl2Lie r s hs hsr` is spanned by
`r2Sl2CKYForm r s hs hsr`. -/
theorem r2Sl2Lie_ckyFormSubmodule_eq_span (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    ckyFormSubmodule (r2Sl2Lie r s hs hsr) 1 = ℝ ∙ r2Sl2CKYForm r s hs hsr := by
  rw [← r2Sl2ToGrsEquiv_pullback_grsCKYForm r s hs hsr]
  exact (r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr).ckyFormSubmodule_eq_span_pullback 1
    (grsLie_ckyFormSubmodule_eq_span (hs.trans hsr) hs)

/-- The space of left-invariant CKY `2`-forms on `r2Sl2Lie r s hs hsr` is `1`-dimensional. -/
theorem r2Sl2Lie_finrank_ckyFormSubmodule (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    Module.finrank ℝ (ckyFormSubmodule (r2Sl2Lie r s hs hsr) 1) = 1 :=
  ((r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr).finrank_ckyFormSubmodule_eq 1).trans
    (grsLie_finrank_ckyFormSubmodule (hs.trans hsr) hs)

/-- The space of left-invariant Killing-Yano `3`-forms on `r2Sl2Lie r s hs hsr` is trivial. -/
theorem r2Sl2Lie_ky3FormSubmodule_eq_bot (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    kyFormSubmodule (r2Sl2Lie r s hs hsr) 2 = ⊥ :=
  ((r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr).kyFormSubmodule_eq_bot_iff 2).mpr
    (grsLie_ky3FormSubmodule_eq_bot (hs.trans hsr) hs)

/-- The space of left-invariant $*$-Killing-Yano `3`-forms on `r2Sl2Lie r s hs hsr` is
trivial. -/
theorem r2Sl2Lie_starKy3FormSubmodule_eq_bot (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    starKyFormSubmodule (r2Sl2Lie r s hs hsr) 2 = ⊥ :=
  ((r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr).starKyFormSubmodule_eq_bot_iff 2).mpr
    (grsLie_starKy3FormSubmodule_eq_bot (hs.trans hsr) hs)

/-- The space of left-invariant CKY `3`-forms on `r2Sl2Lie r s hs hsr` is spanned by the
pullback of `grsCKYThreeForm r s` along `r2Sl2ToGrsEquiv r s hs hsr`. -/
theorem r2Sl2Lie_cky3FormSubmodule_eq_span (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    ckyFormSubmodule (r2Sl2Lie r s hs hsr) 2 =
      ℝ ∙ pullbackFormEquiv (r2Sl2ToGrsEquiv r s hs hsr) 3 (grsCKYThreeForm r s) :=
  (r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr).ckyFormSubmodule_eq_span_pullback 2
    (grsLie_cky3FormSubmodule_eq_span (hs.trans hsr) hs)

/-- The space of left-invariant CKY `3`-forms on `r2Sl2Lie r s hs hsr` is spanned by the Hodge
dual of `r2Sl2CKYForm r s hs hsr` with respect to any orientation `o`. -/
theorem r2Sl2Lie_cky3FormSubmodule_eq_span_of_orientation (r s : ℝ) (hs : 0 < s) (hsr : s < r)
    [Fact (Module.finrank ℝ (r2Sl2Lie r s hs hsr) = 5)]
    (o : Orientation ℝ (r2Sl2Lie r s hs hsr) (Fin 5)) :
    ckyFormSubmodule (r2Sl2Lie r s hs hsr) 2 =
      ℝ ∙ (o.formHodgeStar (k := 2) (l := 3) (by rw [r2Sl2Lie_finrank])
        (r2Sl2CKYForm r s hs hsr)) :=
  cky3FormSubmodule_eq_span_of_orientation_of_cky1 (r2Sl2Lie_finrank r s hs hsr) o
    (r2Sl2Lie_ckyFormSubmodule_eq_span r s hs hsr)

/-- The space of left-invariant CKY `3`-forms on `r2Sl2Lie r s hs hsr` is `1`-dimensional. -/
theorem r2Sl2Lie_finrank_cky3FormSubmodule (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    Module.finrank ℝ (ckyFormSubmodule (r2Sl2Lie r s hs hsr) 2) = 1 :=
  ((r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr).finrank_ckyFormSubmodule_eq 2).trans
    (grsLie_finrank_cky3FormSubmodule (hs.trans hsr) hs)

/-- Combined `2`-form and `3`-form characterization on `r2Sl2Lie r s hs hsr`: trivial KY and
$*$-KY subspaces and `1`-dimensional CKY spaces in degrees `2` and `3`. -/
theorem r2Sl2Lie_ckySpace_two_and_three_forms (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    kyFormSubmodule (r2Sl2Lie r s hs hsr) 1 = ⊥ ∧
      starKyFormSubmodule (r2Sl2Lie r s hs hsr) 1 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule (r2Sl2Lie r s hs hsr) 1) = 1 ∧
      kyFormSubmodule (r2Sl2Lie r s hs hsr) 2 = ⊥ ∧
      starKyFormSubmodule (r2Sl2Lie r s hs hsr) 2 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule (r2Sl2Lie r s hs hsr) 2) = 1 :=
  (r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr).ckySpace_two_and_three_forms_iff.mpr
    ⟨grsLie_kyFormSubmodule_eq_bot (hs.trans hsr) hs,
      grsLie_starKyFormSubmodule_eq_bot (hs.trans hsr) hs,
      grsLie_finrank_ckyFormSubmodule (hs.trans hsr) hs,
      grsLie_ky3FormSubmodule_eq_bot (hs.trans hsr) hs,
      grsLie_starKy3FormSubmodule_eq_bot (hs.trans hsr) hs,
      grsLie_finrank_cky3FormSubmodule (hs.trans hsr) hs⟩

/-- The canonical strict CKY `2`-form `r2Sl2CKYForm r s hs hsr` on `r2Sl2Lie r s hs hsr` is not
closed. -/
theorem r2Sl2CKYForm_not_isClosedForm (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    ¬ IsClosedForm (r2Sl2CKYForm r s hs hsr) := by
  rw [← r2Sl2ToGrsEquiv_pullback_grsCKYForm r s hs hsr,
    isClosedForm_pullback_iff (r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr) 2]
  exact grsCKYForm_not_isClosedForm (hs.trans hsr) hs

/-- The canonical strict CKY `2`-form `r2Sl2CKYForm r s hs hsr` does not lie in the $*$-KY
subspace of `r2Sl2Lie r s hs hsr`. -/
theorem r2Sl2CKYForm_notMem_starKyFormSubmodule (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    r2Sl2CKYForm r s hs hsr ∉ starKyFormSubmodule (r2Sl2Lie r s hs hsr) 1 := fun hmem ↦
  r2Sl2CKYForm_not_isClosedForm r s hs hsr ((isStarKYForm_iff _).mp hmem).2

/-- On `r2Sl2Lie r s hs hsr`, the sum of KY and $*$-KY `2`-forms is strictly contained in the
space of CKY `2`-forms. -/
theorem r2Sl2Lie_ky_sup_starKy_lt_cky (r s : ℝ) (hs : 0 < s) (hsr : s < r) :
    (kyFormSubmodule (r2Sl2Lie r s hs hsr) 1 ⊔
        starKyFormSubmodule (r2Sl2Lie r s hs hsr) 1) <
      ckyFormSubmodule (r2Sl2Lie r s hs hsr) 1 :=
  ky_sup_starKy_lt_cky_of_isStrictCKY_higher_center (r2Sl2Lie_finrank r s hs hsr)
    (by rw [r2Sl2Lie_finrank_center r s hs hsr]; decide)
    ⟨r2Sl2CKYEnd r s hs hsr, r2Sl2CKYEnd_isStrictCKY r s hs hsr⟩

/-- Every left-invariant Killing-Yano tensor on `r2Sl2Lie r s hs hsr` vanishes. -/
theorem r2Sl2Lie_isKY_eq_zero (r s : ℝ) (hs : 0 < s) (hsr : s < r)
    {T : r2Sl2Lie r s hs hsr →ₗ[ℝ] r2Sl2Lie r s hs hsr} (hT : IsKY T) : T = 0 :=
  isKY_eq_zero_of_equiv_grs (hs.trans hsr) hs
    (r2Sl2ToGrsEquiv_isIsometricLieEquiv r s hs hsr) hT

/-- Every parallel skew-symmetric endomorphism on `r2Sl2Lie r s hs hsr` vanishes. -/
theorem r2Sl2Lie_isParallelEnd_eq_zero (r s : ℝ) (hs : 0 < s) (hsr : s < r)
    {T : r2Sl2Lie r s hs hsr →ₗ[ℝ] r2Sl2Lie r s hs hsr} (hsk : IsSkewSymmetric T)
    (hpar : IsParallelEnd T) : T = 0 :=
  r2Sl2Lie_isKY_eq_zero r s hs hsr (hpar.isKY hsk)

end R2Sl2Spaces

/-! ### 4. Combined Remark 6.5 Summary Across All Three Families -/

/-- Combined CKY, KY, and $*$-KY `2`-form and `3`-form space characterization for all three
families `(L_{5,9}, \langle\cdot,\cdot\rangle_r)`,
`(\mathbb{R}^2 \times \mathfrak{su}(2), \langle\cdot,\cdot\rangle_{r,s})`, and
`(\mathbb{R}^2 \times \mathfrak{sl}(2,\mathbb{R}), \langle\cdot,\cdot\rangle_{r,s})`. -/
theorem table3_ckySpace_two_and_three_forms :
    (∀ (r : ℝ) (hr : 0 < r),
      kyFormSubmodule (l59Lie r hr) 1 = ⊥ ∧
        starKyFormSubmodule (l59Lie r hr) 1 = ⊥ ∧
        Module.finrank ℝ (ckyFormSubmodule (l59Lie r hr) 1) = 1 ∧
        kyFormSubmodule (l59Lie r hr) 2 = ⊥ ∧
        starKyFormSubmodule (l59Lie r hr) 2 = ⊥ ∧
        Module.finrank ℝ (ckyFormSubmodule (l59Lie r hr) 2) = 1) ∧
    (∀ (r s : ℝ) (hr : 0 < r) (hrs : r < s),
      kyFormSubmodule (r2Su2Lie r s hr hrs) 1 = ⊥ ∧
        starKyFormSubmodule (r2Su2Lie r s hr hrs) 1 = ⊥ ∧
        Module.finrank ℝ (ckyFormSubmodule (r2Su2Lie r s hr hrs) 1) = 1 ∧
        kyFormSubmodule (r2Su2Lie r s hr hrs) 2 = ⊥ ∧
        starKyFormSubmodule (r2Su2Lie r s hr hrs) 2 = ⊥ ∧
        Module.finrank ℝ (ckyFormSubmodule (r2Su2Lie r s hr hrs) 2) = 1) ∧
    (∀ (r s : ℝ) (hs : 0 < s) (hsr : s < r),
      kyFormSubmodule (r2Sl2Lie r s hs hsr) 1 = ⊥ ∧
        starKyFormSubmodule (r2Sl2Lie r s hs hsr) 1 = ⊥ ∧
        Module.finrank ℝ (ckyFormSubmodule (r2Sl2Lie r s hs hsr) 1) = 1 ∧
        kyFormSubmodule (r2Sl2Lie r s hs hsr) 2 = ⊥ ∧
        starKyFormSubmodule (r2Sl2Lie r s hs hsr) 2 = ⊥ ∧
        Module.finrank ℝ (ckyFormSubmodule (r2Sl2Lie r s hs hsr) 2) = 1) :=
  ⟨l59Lie_ckySpace_two_and_three_forms,
    r2Su2Lie_ckySpace_two_and_three_forms,
    r2Sl2Lie_ckySpace_two_and_three_forms⟩

end Papers.arxiv_2012_11054

end
