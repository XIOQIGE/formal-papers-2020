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

public import Papers.arxiv_2012_11054.HigherCenterGrs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Orientation

/-!
# Spaces of CKY, KY, and $*$-KY $2$-Forms and $3$-Forms in Higher Center Dimension

Formalizes the second half of Section 6 of `arXiv:2012.11054` (the $\dim \mathfrak{z} > 1$
regime): non-closedness of strict CKY $2$-forms (Proposition `\label{never_closed}`), vanishing of
Killing-Yano and parallel skew-symmetric tensors on
$(\mathfrak{g}_{r,s}, \langle\cdot,\cdot\rangle)$ (Proposition `\label{kyT0}`), determination of
$\mathcal{KY}^p$, $*\mathcal{KY}^p$, and $\mathcal{CKY}^p$ for $p = 2$ (Theorem `\label{CKYspace}`
and Remark 6.3) and $p = 3$ (Corollary `\label{3forms}`), and isometric Lie transport for $2$-forms
and $3$-forms.

## Main declarations

* `Papers.arxiv_2012_11054.IsIsometricLieEquiv.ckySpace_triple_iff`,
  `Papers.arxiv_2012_11054.IsIsometricLieEquiv.ckySpace_two_and_three_forms_iff`,
  `Papers.arxiv_2012_11054.IsIsometricLieIsomorphic.ckySpace_two_and_three_forms_iff`:
  isometric Lie transport of $\mathcal{KY}^{p+1}$, $*\mathcal{KY}^{p+1}$, and $\mathcal{CKY}^{p+1}$
  for arbitrary $p$ and jointly for $2$-forms ($p = 1$) and $3$-forms ($p = 2$).
* `Papers.arxiv_2012_11054.extDerivForm_grsCKYForm_apply`,
  `Papers.arxiv_2012_11054.grsCKYForm_not_isClosedForm`,
  `Papers.arxiv_2012_11054.grsCKYForm_notMem_starKyFormSubmodule`,
  `Papers.arxiv_2012_11054.not_isClosedForm_of_isStrictCKY_higher_center`,
  `Papers.arxiv_2012_11054.not_isClosedForm_of_codiffSucc_ne_zero_higher_center`: Proposition 6.3.
* `Papers.arxiv_2012_11054.grsLie_isKY_eq_zero`,
  `Papers.arxiv_2012_11054.grsLie_isParallelEnd_eq_zero`,
  `Papers.arxiv_2012_11054.isKY_eq_zero_of_isStrictCKY_higher_center`,
  `Papers.arxiv_2012_11054.isParallelEnd_eq_zero_of_isStrictCKY_higher_center`: Proposition 6.4.
* `Papers.arxiv_2012_11054.grsLie_kyFormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.grsLie_starKyFormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.grsLie_ckyFormSubmodule_eq_span`,
  `Papers.arxiv_2012_11054.grsLie_finrank_ckyFormSubmodule`,
  `Papers.arxiv_2012_11054.ckySpace_dim_five_of_isStrictCKY_higher_center`: Theorem 6.5.
* `Papers.arxiv_2012_11054.grsLie_ky_sup_starKy_lt_cky`,
  `Papers.arxiv_2012_11054.ky_sup_starKy_lt_cky_of_isStrictCKY_higher_center`: Remark 6.3 after
  Theorem `\label{CKYspace}`.
* `Papers.arxiv_2012_11054.grsCKYThreeForm`,
  `Papers.arxiv_2012_11054.grsLie_ky3FormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.grsLie_starKy3FormSubmodule_eq_bot`,
  `Papers.arxiv_2012_11054.grsLie_cky3FormSubmodule_eq_span`,
  `Papers.arxiv_2012_11054.grsLie_finrank_cky3FormSubmodule`,
  `Papers.arxiv_2012_11054.cky3Space_dim_five_of_isStrictCKY_higher_center`: Corollary 6.6.

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 6: `extDerivForm_grsCKYForm_apply`,
  `grsCKYForm_not_isClosedForm`, `grsCKYForm_notMem_starKyFormSubmodule`,
  `not_isClosedForm_of_isStrictCKY_higher_center`,
  `not_isClosedForm_of_codiffSucc_ne_zero_higher_center`.
* Section 6: `grsLie_isKY_eq_zero`, `grsLie_isParallelEnd_eq_zero`,
  `isKY_eq_zero_of_isStrictCKY_higher_center`,
  `isParallelEnd_eq_zero_of_isStrictCKY_higher_center`.
* Section 6 (`\label{CKYspace}` and Remark 6.3): `grsLie_kyFormSubmodule_eq_bot`,
  `grsLie_starKyFormSubmodule_eq_bot`, `grsLie_ckyFormSubmodule_eq_span`,
  `grsLie_finrank_ckyFormSubmodule`, `ckySpace_dim_five_of_isStrictCKY_higher_center`,
  `grsLie_ky_sup_starKy_lt_cky`, `ky_sup_starKy_lt_cky_of_isStrictCKY_higher_center`.
* Section 6: `grsCKYThreeForm`, `grsLie_ky3FormSubmodule_eq_bot`,
  `grsLie_starKy3FormSubmodule_eq_bot`, `grsLie_cky3FormSubmodule_eq_span`,
  `grsLie_finrank_cky3FormSubmodule`, `cky3Space_dim_five_of_isStrictCKY_higher_center`.

## Formalization Notes

None.
-/

public section

open Module TauCeti
open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2012_11054

private theorem lie_right_eq_zero_of_mem_center {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) (x : L) : ⁅x, z⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule ℝ L L z).mp hz x

private theorem lie_left_eq_zero_of_mem_center {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {z : L} (hz : z ∈ LieAlgebra.center ℝ L) (x : L) : ⁅z, x⁆ = 0 := by
  rw [← lie_skew z x, lie_right_eq_zero_of_mem_center hz x, neg_zero]

private theorem grsRaw_bracket_toFun (r s : ℝ) (u v : GrsRaw r s) :
    (GrsRaw.bracket r s u v).toFun =
      ![s * (u.toFun 3 * v.toFun 4 - u.toFun 4 * v.toFun 3),
        r * (u.toFun 0 * v.toFun 3 - u.toFun 3 * v.toFun 0),
        r * (u.toFun 0 * v.toFun 4 - u.toFun 4 * v.toFun 0),
        -grsA4 r s * (u.toFun 0 * v.toFun 4 - u.toFun 4 * v.toFun 0),
        grsA4 r s * (u.toFun 0 * v.toFun 3 - u.toFun 3 * v.toFun 0)] := rfl

private theorem grsA4_eq (r s : ℝ) : grsA4 r s = (s ^ 2 - r ^ 2) / s := rfl

private theorem grsCKYForm_apply (r s : ℝ) (v : Fin 2 → grsLie r s) :
    grsCKYForm r s v = ⟪grsCKYEnd r s (v 0), v 1⟫ := rfl

private lemma submodule_eq_bot_iff_of_equiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℝ M₁]
    [AddCommGroup M₂] [Module ℝ M₂] {S₁ : Submodule ℝ M₁} {S₂ : Submodule ℝ M₂}
    (eqv : S₁ ≃ₗ[ℝ] S₂) : S₁ = ⊥ ↔ S₂ = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr fun y hy ↦ ?_, fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  · have hx : eqv.symm ⟨y, hy⟩ = 0 :=
      Subtype.ext ((Submodule.mem_bot ℝ).mp (le_of_eq h (eqv.symm ⟨y, hy⟩).2))
    have hy0 := congrArg (fun z : S₁ ↦ (eqv z : M₂)) hx
    simp only [LinearEquiv.apply_symm_apply, map_zero, ZeroMemClass.coe_zero] at hy0
    exact (Submodule.mem_bot ℝ).mpr hy0
  · have hy : eqv ⟨x, hx⟩ = 0 :=
      Subtype.ext ((Submodule.mem_bot ℝ).mp (le_of_eq h (eqv ⟨x, hx⟩).2))
    have hx0 := congrArg (fun z : S₂ ↦ (eqv.symm z : M₁)) hy
    simp only [LinearEquiv.symm_apply_apply, map_zero, ZeroMemClass.coe_zero] at hx0
    exact (Submodule.mem_bot ℝ).mpr hx0

/-! ### 1. Isometric Lie Transport and Hodge Duality Utilities -/

section TransportAndDuality

variable {L₁ L₂ : Type*}
  [TauCeti.NormedLieRing L₁] [LieAlgebra.InnerProductLieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
  [TauCeti.NormedLieRing L₂] [LieAlgebra.InnerProductLieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]

/-- Pullback of `twoFormOfEnd` of a conjugated skew-symmetric endomorphism along an isometric Lie
equivalence. -/
theorem pullbackFormEquiv_twoFormOfEnd_conj {e : L₁ ≃ₗᵢ[ℝ] L₂} {T : L₁ →ₗ[ℝ] L₁}
    (hT : IsSkewSymmetric T) (hT₂ : IsSkewSymmetric (e.toLinearEquiv.conj T)) :
    pullbackFormEquiv e 2 (twoFormOfEnd (e.toLinearEquiv.conj T) hT₂) = twoFormOfEnd T hT := by
  ext v
  simp only [pullbackFormEquiv_apply, twoFormOfEnd_apply, Function.comp_apply,
    LinearEquiv.conj_apply]
  change ⟪e (T (e.symm (e (v 0)))), e (v 1)⟫ = ⟪T (v 0), v 1⟫
  rw [e.symm_apply_apply, e.inner_map_map]

/-- Triviality of `kyFormSubmodule L p` is preserved under isometric Lie equivalences. -/
theorem IsIsometricLieEquiv.kyFormSubmodule_eq_bot_iff {e : L₁ ≃ₗᵢ[ℝ] L₂}
    (he : IsIsometricLieEquiv e) (p : ℕ) :
    kyFormSubmodule L₁ p = ⊥ ↔ kyFormSubmodule L₂ p = ⊥ :=
  (submodule_eq_bot_iff_of_equiv (he.kyFormEquiv p)).symm

/-- Triviality of `starKyFormSubmodule L p` is preserved under isometric Lie equivalences. -/
theorem IsIsometricLieEquiv.starKyFormSubmodule_eq_bot_iff {e : L₁ ≃ₗᵢ[ℝ] L₂}
    (he : IsIsometricLieEquiv e) (p : ℕ) :
    starKyFormSubmodule L₁ p = ⊥ ↔ starKyFormSubmodule L₂ p = ⊥ :=
  (submodule_eq_bot_iff_of_equiv (he.starKyFormEquiv p)).symm

/-- Dimension of `ckyFormSubmodule L p` is preserved under isometric Lie equivalences. -/
theorem IsIsometricLieEquiv.finrank_ckyFormSubmodule_eq {e : L₁ ≃ₗᵢ[ℝ] L₂}
    (he : IsIsometricLieEquiv e) (p : ℕ) :
    Module.finrank ℝ (ckyFormSubmodule L₁ p) = Module.finrank ℝ (ckyFormSubmodule L₂ p) :=
  (he.ckyFormEquiv p).symm.finrank_eq

/-- Pullback of a cyclic `ckyFormSubmodule` along an isometric Lie equivalence. -/
theorem IsIsometricLieEquiv.ckyFormSubmodule_eq_span_pullback {e : L₁ ≃ₗᵢ[ℝ] L₂}
    (he : IsIsometricLieEquiv e) (p : ℕ) {η : L₂ [⋀^Fin (p + 1)]→L[ℝ] ℝ}
    (hspan : ckyFormSubmodule L₂ p = ℝ ∙ η) :
    ckyFormSubmodule L₁ p = ℝ ∙ pullbackFormEquiv e (p + 1) η := by
  have hη : η ∈ ckyFormSubmodule L₂ p := hspan ▸ Submodule.mem_span_singleton_self η
  refine le_antisymm (fun ω hω ↦ ?_) ?_
  · let eqv := he.ckyFormEquiv p
    obtain ⟨⟨η', hη'⟩, heqv⟩ := eqv.surjective ⟨ω, hω⟩
    have hω_eq : pullbackFormEquiv e (p + 1) η' = ω := congrArg Subtype.val heqv
    rw [hspan, Submodule.mem_span_singleton] at hη'
    obtain ⟨c, rfl⟩ := hη'
    rw [← hω_eq, map_smul]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem, mem_ckyFormSubmodule_iff]
    exact (isCKYForm_pullback_iff he p η).mpr ((mem_ckyFormSubmodule_iff η).mp hη)

/-- Joint isometric Lie transport of `kyFormSubmodule L p = ⊥`, `starKyFormSubmodule L p = ⊥`,
and `finrank ℝ (ckyFormSubmodule L p) = 1` for arbitrary form degree `p + 1`. -/
theorem IsIsometricLieEquiv.ckySpace_triple_iff {e : L₁ ≃ₗᵢ[ℝ] L₂}
    (he : IsIsometricLieEquiv e) (p : ℕ) :
    (kyFormSubmodule L₁ p = ⊥ ∧ starKyFormSubmodule L₁ p = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₁ p) = 1) ↔
    (kyFormSubmodule L₂ p = ⊥ ∧ starKyFormSubmodule L₂ p = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₂ p) = 1) := by
  rw [he.kyFormSubmodule_eq_bot_iff p, he.starKyFormSubmodule_eq_bot_iff p,
    he.finrank_ckyFormSubmodule_eq p]

/-- Simultaneous isometric Lie transport of the `2`-form (`p = 1`) and `3`-form (`p = 2`) CKY, KY,
and $*$-KY space properties. -/
theorem IsIsometricLieEquiv.ckySpace_two_and_three_forms_iff {e : L₁ ≃ₗᵢ[ℝ] L₂}
    (he : IsIsometricLieEquiv e) :
    (kyFormSubmodule L₁ 1 = ⊥ ∧ starKyFormSubmodule L₁ 1 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₁ 1) = 1 ∧
      kyFormSubmodule L₁ 2 = ⊥ ∧ starKyFormSubmodule L₁ 2 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₁ 2) = 1) ↔
    (kyFormSubmodule L₂ 1 = ⊥ ∧ starKyFormSubmodule L₂ 1 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₂ 1) = 1 ∧
      kyFormSubmodule L₂ 2 = ⊥ ∧ starKyFormSubmodule L₂ 2 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₂ 2) = 1) := by
  rw [he.kyFormSubmodule_eq_bot_iff 1, he.starKyFormSubmodule_eq_bot_iff 1,
    he.finrank_ckyFormSubmodule_eq 1, he.kyFormSubmodule_eq_bot_iff 2,
    he.starKyFormSubmodule_eq_bot_iff 2, he.finrank_ckyFormSubmodule_eq 2]

/-- Existential `IsIsometricLieIsomorphic` transport for `p`-forms. -/
theorem IsIsometricLieIsomorphic.ckySpace_triple_iff (hiso : IsIsometricLieIsomorphic L₁ L₂)
    (p : ℕ) :
    (kyFormSubmodule L₁ p = ⊥ ∧ starKyFormSubmodule L₁ p = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₁ p) = 1) ↔
    (kyFormSubmodule L₂ p = ⊥ ∧ starKyFormSubmodule L₂ p = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₂ p) = 1) := by
  obtain ⟨e, he⟩ := hiso
  exact he.ckySpace_triple_iff p

/-- Existential `IsIsometricLieIsomorphic` transport jointly for `2`-forms and `3`-forms. -/
theorem IsIsometricLieIsomorphic.ckySpace_two_and_three_forms_iff
    (hiso : IsIsometricLieIsomorphic L₁ L₂) :
    (kyFormSubmodule L₁ 1 = ⊥ ∧ starKyFormSubmodule L₁ 1 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₁ 1) = 1 ∧
      kyFormSubmodule L₁ 2 = ⊥ ∧ starKyFormSubmodule L₁ 2 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₁ 2) = 1) ↔
    (kyFormSubmodule L₂ 1 = ⊥ ∧ starKyFormSubmodule L₂ 1 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₂ 1) = 1 ∧
      kyFormSubmodule L₂ 2 = ⊥ ∧ starKyFormSubmodule L₂ 2 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L₂ 2) = 1) := by
  obtain ⟨e, he⟩ := hiso
  exact he.ckySpace_two_and_three_forms_iff

section DimFiveHodge

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

private def stdOrientationFive (h5 : Module.finrank ℝ L = 5) : Orientation ℝ L (Fin 5) :=
  ((stdOrthonormalBasis ℝ L).toBasis.reindex (finCongr h5)).orientation

/-- In dimension `5`, `kyFormSubmodule L 2 = ⊥` iff `starKyFormSubmodule L 1 = ⊥`. -/
theorem kyFormSubmodule_two_eq_bot_iff_of_finrank_eq_five (h5 : Module.finrank ℝ L = 5) :
    kyFormSubmodule L 2 = ⊥ ↔ starKyFormSubmodule L 1 = ⊥ := by
  have : Fact (Module.finrank ℝ L = 5) := ⟨h5⟩
  exact (submodule_eq_bot_iff_of_equiv
    (starKyFormHodgeStarEquiv (stdOrientationFive h5) (p := 1) (q := 2) (by omega))).symm

/-- In dimension `5`, `starKyFormSubmodule L 2 = ⊥` iff `kyFormSubmodule L 1 = ⊥`. -/
theorem starKyFormSubmodule_two_eq_bot_iff_of_finrank_eq_five (h5 : Module.finrank ℝ L = 5) :
    starKyFormSubmodule L 2 = ⊥ ↔ kyFormSubmodule L 1 = ⊥ := by
  have : Fact (Module.finrank ℝ L = 5) := ⟨h5⟩
  exact (submodule_eq_bot_iff_of_equiv
    (kyFormHodgeStarEquiv (stdOrientationFive h5) (p := 1) (q := 2) (by omega))).symm

/-- In dimension `5`, `finrank ℝ (ckyFormSubmodule L 2) = finrank ℝ (ckyFormSubmodule L 1)`. -/
theorem finrank_ckyFormSubmodule_two_eq_of_finrank_eq_five (h5 : Module.finrank ℝ L = 5) :
    Module.finrank ℝ (ckyFormSubmodule L 2) = Module.finrank ℝ (ckyFormSubmodule L 1) := by
  have : Fact (Module.finrank ℝ L = 5) := ⟨h5⟩
  exact (ckyFormHodgeStarEquiv (stdOrientationFive h5) (p := 1) (q := 2) (by omega)).symm.finrank_eq

/-- Any `5`-dimensional metric Lie algebra with `1 < dim 𝔷` admitting a strict CKY tensor has
`dim 𝔷 = 2` (by Lemma 2.3 and Lemma 5.1). -/
theorem finrank_center_eq_two_of_isCKYWith_higher_center (h5 : Module.finrank ℝ L = 5)
    (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L)) {T : L →ₗ[ℝ] L} {ξ : L}
    (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0) :
    Module.finrank ℝ (LieAlgebra.center ℝ L) = 2 := by
  let Z := (LieAlgebra.center ℝ L).toSubmodule
  have hZ_le : Module.finrank ℝ Z ≤ 5 := by
    simpa [h5] using Submodule.finrank_le Z
  have hne3 : Module.finrank ℝ (LieAlgebra.center ℝ L) ≠ 3 := fun h3 ↦
    not_exists_isStrictCKY_of_finrank_center_eq_three h5 h3 ⟨T, ξ, hξ, hT⟩
  have hlt4 : ¬ (4 ≤ Module.finrank ℝ Z) := by
    intro h4
    let W := Zᗮ
    have hadd : Module.finrank ℝ Z + Module.finrank ℝ W = 5 := by
      simpa [W, h5] using Submodule.finrank_add_finrank_orthogonal Z
    have hW_le : Module.finrank ℝ W ≤ 1 := by omega
    have hW_comm : ∀ u ∈ W, ∀ v ∈ W, ⁅u, v⁆ = 0 := by
      intro u hu v hv
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hW_le with hW0 | hW1
      · have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW0
        have hu0 : u = 0 := by rwa [hbot, Submodule.mem_bot] at hu
        rw [hu0, zero_lie]
      · have hpos : 0 < Module.finrank ℝ W := by omega
        have : Nontrivial W := Module.finrank_pos_iff.mp hpos
        obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
        have htop : (ℝ ∙ w₀) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton (K := ℝ) hw₀, hW1])
        obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp
          (htop.symm ▸ Submodule.mem_top : (⟨u, hu⟩ : W) ∈ _)
        obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp
          (htop.symm ▸ Submodule.mem_top : (⟨v, hv⟩ : W) ∈ _)
        have hu_eq : u = c₁ • (w₀ : L) := congrArg Subtype.val hc₁.symm
        have hv_eq : v = c₂ • (w₀ : L) := congrArg Subtype.val hc₂.symm
        rw [hu_eq, hv_eq, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    have hdecomp : ∀ x : L, ∃ z ∈ Z, ∃ w ∈ W, x = z + w := fun x ↦ by
      have hmem : x ∈ Z ⊔ W := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
      obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp hmem
      exact ⟨z, hz, w, hw, hzw.symm⟩
    have hab : ∀ x y : L, ⁅x, y⁆ = 0 := fun x y ↦ by
      obtain ⟨z₁, hz₁, w₁, hw₁, rfl⟩ := hdecomp x
      obtain ⟨z₂, hz₂, w₂, hw₂, rfl⟩ := hdecomp y
      rw [add_lie, lie_add, lie_add, lie_left_eq_zero_of_mem_center hz₁,
        lie_left_eq_zero_of_mem_center hz₁, lie_right_eq_zero_of_mem_center hz₂,
        hW_comm w₁ hw₁ w₂ hw₂]
      simp
    obtain ⟨w, hw, hwne⟩ := hT.exists_mem_commutator_inner_ne_zero hξ (by omega)
    have hw_span : w ∈ Submodule.span ℝ {⁅x, y⁆ | (x : L) (y : L)} := by
      rwa [← LieAlgebra.coe_derivedSeries_one_eq]
    have hspan_bot : Submodule.span ℝ {⁅x, y⁆ | (x : L) (y : L)} ≤ ⊥ := by
      rw [Submodule.span_le]; rintro _ ⟨x, y, rfl⟩; simp [hab x y]
    have hw0 : w = 0 := (Submodule.mem_bot ℝ).mp (hspan_bot hw_span)
    exact hwne (by rw [hw0, inner_zero_right])
  change Module.finrank ℝ Z = 2
  change 1 < Module.finrank ℝ Z at hgt
  change Module.finrank ℝ Z ≠ 3 at hne3
  omega

private lemma isCKYWith_endOfTwoForm_of_codiffSucc_ne_zero (hdim : 2 ≤ Module.finrank ℝ L)
    (ω : L [⋀^Fin 2]→L[ℝ] ℝ) (hcky : ω ∈ ckyFormSubmodule L 1) (hne : codiffSucc 1 ω ≠ 0) :
    IsCKYWith (endOfTwoForm ω) (ckyVector (endOfTwoForm ω)) ∧
      ckyVector (endOfTwoForm ω) ≠ 0 := by
  have hT := isSkewSymmetric_endOfTwoForm ω
  have hckyT : IsCKY (endOfTwoForm ω) := by
    rw [isCKY_iff_mem_ckyFormSubmodule hdim _ hT, twoFormOfEnd_endOfTwoForm]; exact hcky
  refine ⟨(isCKYWith_iff_eq_ckyVector hdim).mpr ⟨hckyT, rfl⟩, ?_⟩
  intro h0
  apply hne
  ext v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv]
  change codiffSucc 1 ω ![v 0] = 0
  have heq := inner_codiffVector_eq_codiffSucc (endOfTwoForm ω) hT (v 0)
  rw [twoFormOfEnd_endOfTwoForm] at heq
  rw [← heq]
  have h1 : ⟪ckyVector (endOfTwoForm ω), v 0⟫ = 0 := by rw [h0, inner_zero_left]
  rw [ckyVector_def, real_inner_smul_left] at h1
  have hdim_ne : (Module.finrank ℝ L : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ L : ℝ) := by exact_mod_cast hdim
    linarith
  exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (inv_ne_zero hdim_ne))

end DimFiveHodge

end TransportAndDuality

/-! ### 2. Proposition 6.3: Strict CKY $2$-Forms Are Never Closed -/

section Proposition63

/-- Explicit evaluation of `d(grsCKYForm r s)` on `(x, z₂, ξ) = (e₃, e₂, e₀)` in `grsLie r s`,
yielding `-6r / s` as in Proposition 6.3. -/
theorem extDerivForm_grsCKYForm_apply (r s : ℝ) :
    extDerivForm 2 (grsCKYForm r s) ![grsBasis r s 3, grsBasis r s 2, grsBasis r s 0] =
      -6 * r / s := by
  rw [extDerivForm_two_apply]
  have h32 : ⁅grsBasis r s 3, grsBasis r s 2⁆ = 0 := by
    apply (grsBasis r s).repr.injective; ext k
    simp only [OrthonormalBasis.repr_apply_apply, grsLie_inner_basis, grsLie_bracket_toLie,
      grsRaw_bracket_toFun, grsBasis_toLie, map_zero, PiLp.zero_apply]
    fin_cases k <;> simp
  have h20 : ⁅grsBasis r s 2, grsBasis r s 0⁆ = 0 := by
    apply (grsBasis r s).repr.injective; ext k
    simp only [OrthonormalBasis.repr_apply_apply, grsLie_inner_basis, grsLie_bracket_toLie,
      grsRaw_bracket_toFun, grsBasis_toLie, map_zero, PiLp.zero_apply]
    fin_cases k <;> simp
  have h0_zero : ∀ u : grsLie r s, grsCKYForm r s ![0, u] = 0 := fun u ↦ by
    rw [grsCKYForm_apply, Matrix.cons_val_zero, map_zero, inner_zero_left]
  rw [h32, h20, h0_zero, h0_zero, grsBasis_lie_0_3, grsCKYForm_eq_wedge]
  simp only [neg_zero, zero_sub, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedgeLeftForm_one_apply, dualOneForm_apply,
    Matrix.cons_val_fin_one, inner_add_right, real_inner_smul_right,
    orthonormal_iff_ite.mp (grsBasis r s).orthonormal, Fin.reduceEq, ↓reduceIte, grsA4_eq]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · by_cases hs0 : s = 0
    · subst hs0; simp
    · field_simp [hr0, hs0]; ring

/-- For `r, s > 0`, `grsCKYForm r s` is not closed (`¬ IsClosedForm (grsCKYForm r s)`). -/
theorem grsCKYForm_not_isClosedForm {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ¬ IsClosedForm (grsCKYForm r s) := by
  intro hcl
  have h0 :
      extDerivForm 2 (grsCKYForm r s) ![grsBasis r s 3, grsBasis r s 2, grsBasis r s 0] = 0 := by
    rw [(isClosedForm_iff _).mp hcl]; simp
  rw [extDerivForm_grsCKYForm_apply] at h0
  have hne : -6 * r / s ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hr.ne') hs.ne'
  exact hne h0

/-- For `r, s > 0`, `grsCKYForm r s` is nonzero. -/
theorem grsCKYForm_ne_zero {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    grsCKYForm r s ≠ 0 := fun h0 ↦
  grsCKYForm_not_isClosedForm hr hs (by rw [isClosedForm_iff, h0, extDerivForm_zero])

/-- For `r, s > 0`, `grsCKYForm r s` does not belong to `starKyFormSubmodule (grsLie r s) 1`. -/
theorem grsCKYForm_notMem_starKyFormSubmodule {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    grsCKYForm r s ∉ starKyFormSubmodule (grsLie r s) 1 := fun hmem ↦
  grsCKYForm_not_isClosedForm hr hs ((isStarKYForm_iff _).mp hmem).2

/-- On `grsLie r s` (`r, s > 0`), any strict CKY tensor `(T, ξ)` has non-closed `2`-form. -/
theorem grsLie_not_isClosedForm_of_isCKYWith {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {T : grsLie r s →ₗ[ℝ] grsLie r s} {ξ : grsLie r s} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0) :
    ¬ IsClosedForm (twoFormOfEnd T hT.1) := by
  obtain ⟨c, hc, rfl, _⟩ := grsLie_isCKYWith_eq_smul hr hs hT hξ
  intro hcl
  have heq : twoFormOfEnd (c • grsCKYEnd r s) hT.1 = c • grsCKYForm r s := by
    ext v
    simp only [twoFormOfEnd_apply, LinearMap.smul_apply, real_inner_smul_left,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, grsCKYForm_apply]
  rw [heq, isClosedForm_iff, extDerivForm_smul, smul_eq_zero] at hcl
  exact grsCKYForm_not_isClosedForm hr hs (hcl.resolve_left hc)

/-- **Proposition 6.3**, tensor form: on any `5`-dimensional metric Lie
algebra `L` with `dim 𝔷 > 1`, the `2`-form associated to any strict CKY tensor is never closed. -/
theorem not_isClosedForm_of_isStrictCKY_higher_center {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L))
    {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0) :
    ¬ IsClosedForm (twoFormOfEnd T hT.1) := by
  have h2 := finrank_center_eq_two_of_isCKYWith_higher_center h5 hgt hT hξ
  obtain ⟨r, s, hr, hs, φ, hφ⟩ :=
    (exists_isStrictCKY_iff_exists_isIsometricLieIsomorphic_grsLie h5 h2).mp ⟨T, ξ, hξ, hT⟩
  have hconj := hφ.isCKYWith_conj hT
  have hφξ : φ ξ ≠ 0 := fun h0 ↦ hξ (φ.injective (by simpa using h0))
  have hnot := grsLie_not_isClosedForm_of_isCKYWith hr hs hconj hφξ
  rw [← pullbackFormEquiv_twoFormOfEnd_conj hT.1 hconj.1, isClosedForm_pullback_iff hφ 2]
  exact hnot

/-- **Proposition 6.3**, `2`-form version: on any `5`-dimensional metric
Lie algebra `L` with `dim 𝔷 > 1`, any strict CKY `2`-form (`d*ω ≠ 0`) is never closed. -/
theorem not_isClosedForm_of_codiffSucc_ne_zero_higher_center {L : Type*}
    [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (h5 : Module.finrank ℝ L = 5)
    (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L)) (ω : L [⋀^Fin 2]→L[ℝ] ℝ)
    (hcky : ω ∈ ckyFormSubmodule L 1) (hne : codiffSucc 1 ω ≠ 0) :
    ¬ IsClosedForm ω := by
  obtain ⟨hwith, hξ⟩ := isCKYWith_endOfTwoForm_of_codiffSucc_ne_zero (by omega) ω hcky hne
  have hnot := not_isClosedForm_of_isStrictCKY_higher_center h5 hgt hwith hξ
  rwa [twoFormOfEnd_endOfTwoForm] at hnot

/-- Corollary of Proposition 6.3: on any `5`-dimensional metric Lie algebra `L` with `dim 𝔷 > 1`,
no strict CKY `2`-form lies in `*𝒦𝒴²(L)`. -/
theorem notMem_starKyFormSubmodule_of_codiffSucc_ne_zero_higher_center {L : Type*}
    [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (h5 : Module.finrank ℝ L = 5)
    (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L)) (ω : L [⋀^Fin 2]→L[ℝ] ℝ)
    (hcky : ω ∈ ckyFormSubmodule L 1) (hne : codiffSucc 1 ω ≠ 0) :
    ω ∉ starKyFormSubmodule L 1 := fun hmem ↦
  not_isClosedForm_of_codiffSucc_ne_zero_higher_center h5 hgt ω hcky hne
    ((isStarKYForm_iff ω).mp hmem).2

end Proposition63

/-! ### 3. Proposition 6.4: Vanishing of KY and Parallel Tensors -/

section Proposition64

/-- **Proposition 6.4**: for `r, s > 0`, any Killing-Yano tensor `T` on
`grsLie r s` vanishes (`T = 0`). -/
theorem grsLie_isKY_eq_zero {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {T : grsLie r s →ₗ[ℝ] grsLie r s} (hT : IsKY T) : T = 0 := by
  have hdim2 : 2 ≤ Module.finrank ℝ (LieAlgebra.center ℝ (grsLie r s)) := by
    rw [grsLie_finrank_center hr hs]
  let e := grsBasis r s
  have hz1 : e 1 ∈ LieAlgebra.center ℝ (grsLie r s) :=
    (grsLie_mem_center_iff hr hs _).mpr (by simp [e])
  have hz2 : e 2 ∈ LieAlgebra.center ℝ (grsLie r s) :=
    (grsLie_mem_center_iff hr hs _).mpr (by simp [e])
  have h0P : e 0 ∈ (LieAlgebra.center ℝ (grsLie r s)).toSubmoduleᗮ :=
    (grsLie_mem_center_orthogonal_iff hr hs _).mpr (by simp [e])
  have h3P : e 3 ∈ (LieAlgebra.center ℝ (grsLie r s)).toSubmoduleᗮ :=
    (grsLie_mem_center_orthogonal_iff hr hs _).mpr (by simp [e])
  have h4P : e 4 ∈ (LieAlgebra.center ℝ (grsLie r s)).toSubmoduleᗮ :=
    (grsLie_mem_center_orthogonal_iff hr hs _).mpr (by simp [e])
  have horth : ∀ i j : Fin 5, ⟪e i, e j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal
  have hl1 : ∀ u : grsLie r s, ⁅e 1, u⁆ = 0 := fun u ↦ lie_left_eq_zero_of_mem_center hz1 u
  have hl2 : ∀ u : grsLie r s, ⁅e 2, u⁆ = 0 := fun u ↦ lie_left_eq_zero_of_mem_center hz2 u
  have hr1 : ∀ u : grsLie r s, ⁅u, e 1⁆ = 0 := fun u ↦ lie_right_eq_zero_of_mem_center hz1 u
  have hr2 : ∀ u : grsLie r s, ⁅u, e 2⁆ = 0 := fun u ↦ lie_right_eq_zero_of_mem_center hz2 u
  have h03 : ⁅e 0, e 3⁆ = r • e 1 + grsA4 r s • e 4 := grsBasis_lie_0_3 r s
  have h04 : ⁅e 0, e 4⁆ = r • e 2 - grsA4 r s • e 3 := grsBasis_lie_0_4 r s
  have h34 : ⁅e 3, e 4⁆ = s • e 0 := grsBasis_lie_3_4 r s
  have h30 : ⁅e 3, e 0⁆ = -(r • e 1 + grsA4 r s • e 4) := by rw [← lie_skew (e 3) (e 0), h03]
  have h40 : ⁅e 4, e 0⁆ = -(r • e 2 - grsA4 r s • e 3) := by rw [← lie_skew (e 4) (e 0), h04]
  have h43 : ⁅e 4, e 3⁆ = -(s • e 0) := by rw [← lie_skew (e 4) (e 3), h34]
  set a := ⟪T (e 0), e 1⟫
  set b := ⟪T (e 0), e 2⟫
  set c := ⟪T (e 0), e 3⟫
  set d := ⟪T (e 0), e 4⟫
  set ev := ⟪T (e 1), e 2⟫
  set f := ⟪T (e 1), e 3⟫
  set g := ⟪T (e 1), e 4⟫
  set hv := ⟪T (e 2), e 3⟫
  set iv := ⟪T (e 2), e 4⟫
  set j := ⟪T (e 3), e 4⟫
  have hskew_inner : ∀ u v, ⟪u, T v⟫ = -⟪T u, v⟫ := fun u v ↦ by rw [hT.1 u v, neg_neg]
  have hT_exp : ∀ u, T u = ⟪e 0, T u⟫ • e 0 + ⟪e 1, T u⟫ • e 1 + ⟪e 2, T u⟫ • e 2 +
      ⟪e 3, T u⟫ • e 3 + ⟪e 4, T u⟫ • e 4 := fun u ↦ by
    have hr' := (e.sum_repr' (T u)).symm
    rw [Fin.sum_univ_five] at hr'
    simpa [add_assoc] using hr'
  have hTe0 : T (e 0) = a • e 1 + b • e 2 + c • e 3 + d • e 4 := by
    have ht := hT_exp (e 0)
    rw [hskew_inner (e 0) (e 0), hT.1.inner_self, neg_zero, zero_smul, zero_add,
      real_inner_comm (T (e 0)) (e 1), real_inner_comm (T (e 0)) (e 2),
      real_inner_comm (T (e 0)) (e 3), real_inner_comm (T (e 0)) (e 4)] at ht
    simpa [add_assoc] using ht
  have hTe1 : T (e 1) = (-a) • e 0 + ev • e 2 + f • e 3 + g • e 4 := by
    have ht := hT_exp (e 1)
    rw [hskew_inner (e 0) (e 1), hskew_inner (e 1) (e 1), hT.1.inner_self, neg_zero, zero_smul,
      add_zero, real_inner_comm (T (e 1)) (e 2), real_inner_comm (T (e 1)) (e 3),
      real_inner_comm (T (e 1)) (e 4)] at ht
    simpa [add_assoc] using ht
  have hTe2 : T (e 2) = (-b) • e 0 + (-ev) • e 1 + hv • e 3 + iv • e 4 := by
    have ht := hT_exp (e 2)
    rw [hskew_inner (e 0) (e 2), hskew_inner (e 1) (e 2), hskew_inner (e 2) (e 2),
      hT.1.inner_self, neg_zero, zero_smul, add_zero, real_inner_comm (T (e 2)) (e 3),
      real_inner_comm (T (e 2)) (e 4)] at ht
    simpa [add_assoc] using ht
  have hTe3 : T (e 3) = (-c) • e 0 + (-f) • e 1 + (-hv) • e 2 + j • e 4 := by
    have ht := hT_exp (e 3)
    rw [hskew_inner (e 0) (e 3), hskew_inner (e 1) (e 3), hskew_inner (e 2) (e 3),
      hskew_inner (e 3) (e 3), hT.1.inner_self, neg_zero, zero_smul, add_zero,
      real_inner_comm (T (e 3)) (e 4)] at ht
    simpa [add_assoc] using ht
  have hTe4 : T (e 4) = (-d) • e 0 + (-g) • e 1 + (-iv) • e 2 + (-j) • e 3 := by
    have ht := hT_exp (e 4)
    rw [hskew_inner (e 0) (e 4), hskew_inner (e 1) (e 4), hskew_inner (e 2) (e 4),
      hskew_inner (e 3) (e 4), hskew_inner (e 4) (e 4), hT.1.inner_self, neg_zero, zero_smul,
      add_zero] at ht
    simpa [add_assoc] using ht
  have ha0 : a = 0 := by
    have h1 := (hT.center_eq_lema21_1 hdim2 hz1 hz1 (e 3)).1
    rw [hTe1, lie_add, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul,
      hr2, lie_self, h30, h34, smul_zero, smul_zero, add_zero, add_zero,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      horth 1 1, horth 4 1, horth 0 1] at h1
    simp only [↓reduceIte, Fin.reduceEq, inner_zero_left] at h1
    have hprod : a * r = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hr.ne'
  have hb0 : b = 0 := by
    have h1 := (hT.center_eq_lema21_1 hdim2 hz2 hz1 (e 3)).1
    rw [hTe2, lie_add, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul,
      hr1, lie_self, h30, h34, smul_zero, smul_zero, add_zero, add_zero,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_neg_left,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      horth 1 1, horth 4 1, horth 0 1] at h1
    simp only [↓reduceIte, Fin.reduceEq, inner_zero_left] at h1
    have hprod : b * r = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hr.ne'
  have hf0 : f = 0 := by
    have h1 := (hT.center_eq_lema21_1 hdim2 hz1 hz1 (e 0)).1
    rw [hTe1, lie_add, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul,
      lie_self, hr2, h03, h04, smul_zero, smul_zero, zero_add, zero_add,
      inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left,
      horth 1 1, horth 4 1, horth 2 1, horth 3 1] at h1
    simp only [↓reduceIte, Fin.reduceEq, inner_zero_left] at h1
    have hprod : f * r = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hr.ne'
  have hg0 : g = 0 := by
    have h1 := (hT.center_eq_lema21_1 hdim2 hz1 hz2 (e 0)).1
    rw [hTe1, lie_add, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul,
      lie_self, hr2, h03, h04, smul_zero, smul_zero, zero_add, zero_add,
      inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left,
      horth 1 2, horth 4 2, horth 2 2, horth 3 2] at h1
    simp only [↓reduceIte, Fin.reduceEq, inner_zero_left] at h1
    have hprod : g * r = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hr.ne'
  have hhv0 : hv = 0 := by
    have h1 := (hT.center_eq_lema21_1 hdim2 hz2 hz1 (e 0)).1
    rw [hTe2, lie_add, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul,
      lie_self, hr1, h03, h04, smul_zero, smul_zero, zero_add, zero_add,
      inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left,
      horth 1 1, horth 4 1, horth 2 1, horth 3 1] at h1
    simp only [↓reduceIte, Fin.reduceEq, inner_zero_left] at h1
    have hprod : hv * r = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hr.ne'
  have hiv0 : iv = 0 := by
    have h1 := (hT.center_eq_lema21_1 hdim2 hz2 hz2 (e 0)).1
    rw [hTe2, lie_add, lie_add, lie_add, lie_smul, lie_smul, lie_smul, lie_smul,
      lie_self, hr1, h03, h04, smul_zero, smul_zero, zero_add, zero_add,
      inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left,
      horth 1 2, horth 4 2, horth 2 2, horth 3 2] at h1
    simp only [↓reduceIte, Fin.reduceEq, inner_zero_left] at h1
    have hprod : iv * r = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hr.ne'
  rw [ha0, hb0, zero_smul, zero_smul, zero_add, zero_add] at hTe0
  rw [ha0, hf0, hg0, neg_zero, zero_smul, zero_smul, zero_smul,
    zero_add, add_zero, add_zero] at hTe1
  rw [hb0, hhv0, hiv0, neg_zero, zero_smul, zero_smul, zero_smul,
    zero_add, add_zero, add_zero] at hTe2
  rw [hf0, hhv0, neg_zero, zero_smul, zero_smul, add_zero, add_zero] at hTe3
  rw [hg0, hiv0, neg_zero, zero_smul, zero_smul, add_zero, add_zero] at hTe4
  have hj0 : j = 0 := by
    have h1 := hT.center_eq_xyz1 hdim2 hz2 h0P h3P
    simp only [hTe2, hTe3, hTe0, lie_add, smul_lie, lie_smul, lie_self, hl1, h04, h34,
      smul_zero, zero_add, inner_zero_left, inner_sub_left, real_inner_smul_left, horth, ite_true,
      Fin.reduceEq, ite_false] at h1
    have hprod : j * r = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hr.ne'
  rw [hj0, zero_smul, add_zero] at hTe3
  rw [hj0, neg_zero, zero_smul, add_zero] at hTe4
  have hd0 : d = 0 := by
    have h1 := hT.center_eq_xyz2 hdim2 hz1 h3P h4P
    simp only [hTe1, hTe3, hTe4, smul_lie, hl2, h43, h03, h04, smul_zero, inner_zero_left,
      inner_neg_left, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, horth, ite_true, Fin.reduceEq, ite_false] at h1
    have hprod : d * r = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hr.ne'
  rw [hd0, neg_zero, zero_smul] at hTe4
  have hc0 : c = 0 := by
    have h1 := hT.center_eq_xyz2 hdim2 hz2 h3P h4P
    simp only [hTe2, hTe3, hTe4, smul_lie, hl1, h43, h04, zero_lie, smul_zero, inner_zero_left,
      inner_neg_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right, horth,
      ite_true, Fin.reduceEq, ite_false] at h1
    have hprod : c * r = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hr.ne'
  rw [hc0, hd0, zero_smul, zero_smul, add_zero] at hTe0
  rw [hc0, neg_zero, zero_smul] at hTe3
  have hev0 : ev = 0 := by
    have hcky := hT.2 (e 0) (e 2) (e 3)
    simp only [inner_zero_left] at hcky
    have hlhs := two_mul_ckyLHS hT.1 (e 0) (e 2) (e 3)
    simp only [hTe0, hTe3, hTe2, lie_zero, zero_lie, smul_lie, lie_smul, hl1, hr1, h30,
      smul_zero, inner_zero_left, inner_zero_right, inner_neg_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_right, horth, ite_true, Fin.reduceEq,
      ite_false] at hlhs
    have hprod : ev * r = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_right hr.ne'
  rw [hev0, neg_zero, zero_smul] at hTe2
  rw [hev0, zero_smul] at hTe1
  ext u
  rw [← e.sum_repr' u, map_sum, Fin.sum_univ_five]
  simp only [map_smul, hTe0, hTe1, hTe2, hTe3, hTe4, smul_zero, add_zero, LinearMap.zero_apply]

/-- **Proposition 6.4** (`\label{kyT0}`, parallel tensor corollary): for `r, s > 0`, `grsLie r s`
admits no nonzero parallel skew-symmetric endomorphism. -/
theorem grsLie_isParallelEnd_eq_zero {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {T : grsLie r s →ₗ[ℝ] grsLie r s} (hsk : IsSkewSymmetric T) (hpar : IsParallelEnd T) :
    T = 0 :=
  grsLie_isKY_eq_zero hr hs (hpar.isKY hsk)

/-- General `5`-dimensional `dim 𝔷 > 1` version of Proposition 6.4: if `L` admits
a strict CKY tensor, then every Killing-Yano tensor on `L` is zero. -/
theorem isKY_eq_zero_of_isStrictCKY_higher_center {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L))
    (hstrict : ∃ T₀ : L →ₗ[ℝ] L, IsStrictCKY T₀) {T : L →ₗ[ℝ] L} (hT : IsKY T) :
    T = 0 := by
  obtain ⟨T₀, ξ₀, hξ₀, hT₀⟩ := hstrict
  have h2 := finrank_center_eq_two_of_isCKYWith_higher_center h5 hgt hT₀ hξ₀
  obtain ⟨r, s, hr, hs, φ, hφ⟩ :=
    (exists_isStrictCKY_iff_exists_isIsometricLieIsomorphic_grsLie h5 h2).mp ⟨T₀, ξ₀, hξ₀, hT₀⟩
  have hconj : IsKY (φ.toLinearEquiv.conj T) := by
    have hc := hφ.isCKYWith_conj hT
    rwa [map_zero] at hc
  have h0 := grsLie_isKY_eq_zero hr hs hconj
  ext x
  apply φ.injective
  have hc : φ (T x) = (φ.toLinearEquiv.conj T) (φ x) := by simp [LinearEquiv.conj_apply]
  simp [hc, h0]

/-- General `5`-dimensional `dim 𝔷 > 1` version of Proposition 6.4 (`\label{kyT0}`, parallel
tensors): if `L` admits a strict CKY tensor, then every parallel skew-symmetric endomorphism on `L`
is zero. -/
theorem isParallelEnd_eq_zero_of_isStrictCKY_higher_center {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L))
    (hstrict : ∃ T₀ : L →ₗ[ℝ] L, IsStrictCKY T₀) {T : L →ₗ[ℝ] L}
    (hsk : IsSkewSymmetric T) (hpar : IsParallelEnd T) :
    T = 0 :=
  isKY_eq_zero_of_isStrictCKY_higher_center h5 hgt hstrict (hpar.isKY hsk)

end Proposition64

/-! ### 4. Theorem 6.5, Remark 6.3, and Corollary 6.6 -/

section Theorem65AndCorollary66

/-- **Theorem 6.5 (part 1)**: `𝒦𝒴²(𝔤_{r,s}) = 0` for `r, s > 0`. -/
theorem grsLie_kyFormSubmodule_eq_bot {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    kyFormSubmodule (grsLie r s) 1 = ⊥ := by
  have hdim2 : 2 ≤ Module.finrank ℝ (grsLie r s) := by rw [grsLie_finrank]; decide
  rw [eq_bot_iff]; intro ω hω; rw [Submodule.mem_bot]
  have hky := (isKY_iff_mem_kyFormSubmodule hdim2 (endOfTwoForm ω)
    (isSkewSymmetric_endOfTwoForm ω)).mpr (by simpa using hω)
  have h0 := grsLie_isKY_eq_zero hr hs hky
  ext v
  rw [← twoFormOfEnd_endOfTwoForm ω, twoFormOfEnd_apply, h0]
  simp

/-- **Theorem 6.5 (part 2)**: `𝒞𝒦𝒴²(𝔤_{r,s}) = ℝ · grsCKYForm r s`
for `r, s > 0`. -/
theorem grsLie_ckyFormSubmodule_eq_span {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ckyFormSubmodule (grsLie r s) 1 = ℝ ∙ grsCKYForm r s := by
  have hdim2 : 2 ≤ Module.finrank ℝ (grsLie r s) := by rw [grsLie_finrank]; decide
  refine le_antisymm (fun ω hω ↦ ?_) ?_
  · have hsk := isSkewSymmetric_endOfTwoForm ω
    obtain ⟨ξ, hT⟩ := (isCKY_iff_mem_ckyFormSubmodule hdim2 _ hsk).mpr
      (by rwa [twoFormOfEnd_endOfTwoForm])
    by_cases hξ : ξ = 0
    · subst hξ
      have h0 := grsLie_isKY_eq_zero hr hs hT
      have hω0 : ω = 0 := by
        ext v; rw [← twoFormOfEnd_endOfTwoForm ω, twoFormOfEnd_apply, h0]; simp
      rw [hω0]; exact Submodule.zero_mem _
    · obtain ⟨c, _, hcT, _⟩ := grsLie_isCKYWith_eq_smul hr hs hT hξ
      have hω_eq : ω = c • grsCKYForm r s := by
        ext v
        rw [← twoFormOfEnd_endOfTwoForm ω, twoFormOfEnd_apply, hcT, LinearMap.smul_apply,
          real_inner_smul_left, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          grsCKYForm_apply]
      rw [hω_eq]; exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (grsCKYForm_mem_ckyFormSubmodule hr hs)

/-- **Theorem 6.5 (part 3)**: `*𝒦𝒴²(𝔤_{r,s}) = 0` for `r, s > 0`. -/
theorem grsLie_starKyFormSubmodule_eq_bot {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    starKyFormSubmodule (grsLie r s) 1 = ⊥ := by
  rw [eq_bot_iff]; intro ω hω; rw [Submodule.mem_bot]
  have hmem : ω ∈ ckyFormSubmodule (grsLie r s) 1 := starKyFormSubmodule_le_ckyFormSubmodule 1 hω
  rw [grsLie_ckyFormSubmodule_eq_span hr hs, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, rfl⟩ := hmem
  have hcl : IsClosedForm (c • grsCKYForm r s) := ((isStarKYForm_iff _).mp hω).2
  rw [isClosedForm_iff, extDerivForm_smul, smul_eq_zero] at hcl
  rcases hcl with rfl | hcl0
  · exact zero_smul ℝ _
  · exact absurd ((isClosedForm_iff _).mpr hcl0) (grsCKYForm_not_isClosedForm hr hs)

/-- **Theorem 6.5 (part 4)**: `dim 𝒞𝒦𝒴²(𝔤_{r,s}) = 1` for `r, s > 0`. -/
theorem grsLie_finrank_ckyFormSubmodule {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Module.finrank ℝ (ckyFormSubmodule (grsLie r s) 1) = 1 := by
  rw [grsLie_ckyFormSubmodule_eq_span hr hs, finrank_span_singleton (grsCKYForm_ne_zero hr hs)]

/-- **Theorem 6.5**, general `5`-dimensional `dim 𝔷 > 1` version: if `L`
admits a strict CKY tensor, then `𝒦𝒴²(L) = 0`, `*𝒦𝒴²(L) = 0`, and `dim 𝒞𝒦𝒴²(L) = 1`. -/
theorem ckySpace_dim_five_of_isStrictCKY_higher_center {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L))
    (hstrict : ∃ T : L →ₗ[ℝ] L, IsStrictCKY T) :
    kyFormSubmodule L 1 = ⊥ ∧
      starKyFormSubmodule L 1 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 := by
  obtain ⟨T₀, ξ₀, hξ₀, hT₀⟩ := hstrict
  have h2 := finrank_center_eq_two_of_isCKYWith_higher_center h5 hgt hT₀ hξ₀
  obtain ⟨r, s, hr, hs, φ, hφ⟩ :=
    (exists_isStrictCKY_iff_exists_isIsometricLieIsomorphic_grsLie h5 h2).mp ⟨T₀, ξ₀, hξ₀, hT₀⟩
  exact (hφ.ckySpace_triple_iff 1).mpr
    ⟨grsLie_kyFormSubmodule_eq_bot hr hs, grsLie_starKyFormSubmodule_eq_bot hr hs,
      grsLie_finrank_ckyFormSubmodule hr hs⟩

/-- **Remark 6.3** (after Theorem `\label{CKYspace}`): on `grsLie r s` (`r, s > 0`), the sum of
KY and $*$-KY $2$-forms is strictly contained in the space of CKY $2$-forms. -/
theorem grsLie_ky_sup_starKy_lt_cky {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (kyFormSubmodule (grsLie r s) 1 ⊔ starKyFormSubmodule (grsLie r s) 1) <
      ckyFormSubmodule (grsLie r s) 1 := by
  rw [grsLie_kyFormSubmodule_eq_bot hr hs, grsLie_starKyFormSubmodule_eq_bot hr hs, sup_bot_eq]
  refine lt_of_le_of_ne bot_le fun hbot ↦ grsCKYForm_ne_zero hr hs ?_
  have hmem := grsCKYForm_mem_ckyFormSubmodule hr hs
  rwa [← hbot, Submodule.mem_bot] at hmem

/-- **Remark 6.3** (pointwise form): `grsCKYForm r s` cannot be written as a sum of a KY $2$-form
and a $*$-KY $2$-form on `grsLie r s`. -/
theorem grsCKYForm_notMem_ky_sup_starKy {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    grsCKYForm r s ∉ kyFormSubmodule (grsLie r s) 1 ⊔ starKyFormSubmodule (grsLie r s) 1 := by
  rw [grsLie_kyFormSubmodule_eq_bot hr hs, grsLie_starKyFormSubmodule_eq_bot hr hs, sup_bot_eq,
    Submodule.mem_bot]
  exact grsCKYForm_ne_zero hr hs

/-- **Remark 6.3** (general `5`-dimensional `dim 𝔷 > 1` form): if `L` admits a strict CKY tensor,
then `𝒦𝒴²(L) ⊔ *𝒦𝒴²(L) < 𝒞𝒦𝒴²(L)`. -/
theorem ky_sup_starKy_lt_cky_of_isStrictCKY_higher_center {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L))
    (hstrict : ∃ T : L →ₗ[ℝ] L, IsStrictCKY T) :
    (kyFormSubmodule L 1 ⊔ starKyFormSubmodule L 1) < ckyFormSubmodule L 1 := by
  obtain ⟨hky, hstar, hfin⟩ := ckySpace_dim_five_of_isStrictCKY_higher_center h5 hgt hstrict
  rw [hky, hstar, sup_bot_eq]
  refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
  rw [← hbot, finrank_bot] at hfin
  omega

/-- Canonical `3`-form generator `⋆(grsCKYForm r s)` on `grsLie r s` with respect to the
orientation induced by `grsBasis r s`. -/
@[expose] def grsCKYThreeForm (r s : ℝ) : (grsLie r s) [⋀^Fin 3]→L[ℝ] ℝ :=
  @Orientation.formHodgeStar (grsLie r s) _ _ _ 5 ⟨grsLie_finrank r s⟩
    (grsBasis r s).toBasis.orientation 2 3 (by rw [grsLie_finrank]) (grsCKYForm r s)

/-- Definitional characterization of `grsCKYThreeForm`. -/
theorem grsCKYThreeForm_def (r s : ℝ) :
    grsCKYThreeForm r s =
      @Orientation.formHodgeStar (grsLie r s) _ _ _ 5 ⟨grsLie_finrank r s⟩
        (grsBasis r s).toBasis.orientation 2 3 (by rw [grsLie_finrank]) (grsCKYForm r s) := rfl

/-- **Corollary 6.6 (part 1)**: `𝒦𝒴³(𝔤_{r,s}) = 0` for `r, s > 0`. -/
theorem grsLie_ky3FormSubmodule_eq_bot {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    kyFormSubmodule (grsLie r s) 2 = ⊥ :=
  (kyFormSubmodule_two_eq_bot_iff_of_finrank_eq_five (grsLie_finrank r s)).mpr
    (grsLie_starKyFormSubmodule_eq_bot hr hs)

/-- **Corollary 6.6 (part 2)**: `*𝒦𝒴³(𝔤_{r,s}) = 0` for `r, s > 0`. -/
theorem grsLie_starKy3FormSubmodule_eq_bot {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    starKyFormSubmodule (grsLie r s) 2 = ⊥ :=
  (starKyFormSubmodule_two_eq_bot_iff_of_finrank_eq_five (grsLie_finrank r s)).mpr
    (grsLie_kyFormSubmodule_eq_bot hr hs)

/-- **Corollary 6.6 (part 3, cyclic generator, arbitrary orientation)**:
`𝒞𝒦𝒴³(𝔤_{r,s})` is spanned by `o.formHodgeStar _ (grsCKYForm r s)` for any orientation `o`. -/
theorem grsLie_cky3FormSubmodule_eq_span_of_orientation {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    [Fact (Module.finrank ℝ (grsLie r s) = 5)] (o : Orientation ℝ (grsLie r s) (Fin 5)) :
    ckyFormSubmodule (grsLie r s) 2 =
      ℝ ∙ (o.formHodgeStar (k := 2) (l := 3) (by rw [grsLie_finrank]) (grsCKYForm r s)) := by
  let eqv := ckyFormHodgeStarEquiv o (p := 1) (q := 2) (by rw [grsLie_finrank])
  have hmem0 : grsCKYForm r s ∈ ckyFormSubmodule (grsLie r s) 1 :=
    grsCKYForm_mem_ckyFormSubmodule hr hs
  refine le_antisymm (fun η hη ↦ ?_) ?_
  · obtain ⟨⟨ω, hω⟩, heqv⟩ := eqv.surjective ⟨η, hη⟩
    have hη_eq : o.formHodgeStar (k := 2) (l := 3) (by rw [grsLie_finrank]) ω = η :=
      congrArg Subtype.val heqv
    rw [grsLie_ckyFormSubmodule_eq_span hr hs, Submodule.mem_span_singleton] at hω
    obtain ⟨c, rfl⟩ := hω
    rw [← hη_eq, map_smul]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact (eqv ⟨grsCKYForm r s, hmem0⟩).2

/-- **Corollary 6.6 (part 3, cyclic generator)**: `𝒞𝒦𝒴³(𝔤_{r,s})` is spanned
by `grsCKYThreeForm r s` (the Hodge dual of `grsCKYForm r s` under `grsBasis r s`). -/
theorem grsLie_cky3FormSubmodule_eq_span {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ckyFormSubmodule (grsLie r s) 2 = ℝ ∙ grsCKYThreeForm r s := by
  have : Fact (Module.finrank ℝ (grsLie r s) = 5) := ⟨grsLie_finrank r s⟩
  simpa only [grsCKYThreeForm_def] using
    grsLie_cky3FormSubmodule_eq_span_of_orientation hr hs (grsBasis r s).toBasis.orientation

/-- **Corollary 6.6 (part 4)**: `dim 𝒞𝒦𝒴³(𝔤_{r,s}) = 1` for `r, s > 0`. -/
theorem grsLie_finrank_cky3FormSubmodule {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Module.finrank ℝ (ckyFormSubmodule (grsLie r s) 2) = 1 := by
  rw [finrank_ckyFormSubmodule_two_eq_of_finrank_eq_five (grsLie_finrank r s),
    grsLie_finrank_ckyFormSubmodule hr hs]

/-- **Corollary 6.6**, general `5`-dimensional `dim 𝔷 > 1` version: if `L`
admits a strict CKY tensor, then `𝒦𝒴³(L) = 0`, `*𝒦𝒴³(L) = 0`, and `dim 𝒞𝒦𝒴³(L) = 1`. -/
theorem cky3Space_dim_five_of_isStrictCKY_higher_center {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L))
    (hstrict : ∃ T : L →ₗ[ℝ] L, IsStrictCKY T) :
    kyFormSubmodule L 2 = ⊥ ∧
      starKyFormSubmodule L 2 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L 2) = 1 := by
  obtain ⟨hky, hstar, hfin⟩ := ckySpace_dim_five_of_isStrictCKY_higher_center h5 hgt hstrict
  exact ⟨(kyFormSubmodule_two_eq_bot_iff_of_finrank_eq_five h5).mpr hstar,
    (starKyFormSubmodule_two_eq_bot_iff_of_finrank_eq_five h5).mpr hky,
    (finrank_ckyFormSubmodule_two_eq_of_finrank_eq_five h5).trans hfin⟩

/-- Combined `2`-form and `3`-form characterization on any `5`-dimensional metric Lie algebra `L`
with `dim 𝔷 > 1` admitting a strict CKY tensor. -/
theorem ckySpace_two_and_three_forms_of_isStrictCKY_higher_center {L : Type*}
    [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
    [FiniteDimensional ℝ L] (h5 : Module.finrank ℝ L = 5)
    (hgt : 1 < Module.finrank ℝ (LieAlgebra.center ℝ L))
    (hstrict : ∃ T : L →ₗ[ℝ] L, IsStrictCKY T) :
    kyFormSubmodule L 1 = ⊥ ∧ starKyFormSubmodule L 1 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      kyFormSubmodule L 2 = ⊥ ∧ starKyFormSubmodule L 2 = ⊥ ∧
      Module.finrank ℝ (ckyFormSubmodule L 2) = 1 := by
  obtain ⟨hky1, hstar1, hfin1⟩ := ckySpace_dim_five_of_isStrictCKY_higher_center h5 hgt hstrict
  obtain ⟨hky2, hstar2, hfin2⟩ := cky3Space_dim_five_of_isStrictCKY_higher_center h5 hgt hstrict
  exact ⟨hky1, hstar1, hfin1, hky2, hstar2, hfin2⟩

end Theorem65AndCorollary66

end Papers.arxiv_2012_11054

end
