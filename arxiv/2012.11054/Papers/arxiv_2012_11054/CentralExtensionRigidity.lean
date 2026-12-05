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

public import Papers.arxiv_2012_11054.CentralExtension

/-!
# Closedness and Uniform Rigidity of CKY $2$-Forms on $5$-Dimensional Central Extensions

Formalizes the first half of Section 6 of `arXiv:2012.11054` (the $\dim \mathfrak{z} = 1$ /
central-vector regime): closedness of central strict CKY $2$-forms in dimension $5$
(Proposition `\label{closed}`), uniform rigidity of the full CKY space on metric central extensions
associated to an invertible parallel skew-symmetric endomorphism (Theorem
`\label{CKYspace_extensiones}`), and the consequence that no strict CKY $2$-form on such a
$5$-dimensional metric Lie algebra can have non-central associated vector (Remark after Theorem
`\label{CKYspace_extensiones}`).

## Main declarations

* `Papers.arxiv_2012_11054.IsCKYWith.isClosedForm_of_mem_center_dim_five`,
  `Papers.arxiv_2012_11054.isStarKYForm_of_isCKYWith_center`,
  `Papers.arxiv_2012_11054.mem_starKyFormSubmodule_of_mem_center_dim_five`: Proposition 6.1.
* `Papers.arxiv_2012_11054.centralExt_isCKYWith_eq_smul`,
  `Papers.arxiv_2012_11054.isCKYWith_eq_smul_of_mem_center_dim_five`,
  `Papers.arxiv_2012_11054.ckySpace_dim_five_of_isCKYWith_center`,
  `ckySpace_dim_five_of_strictCKY_center`: Theorem 6.2, proved uniformly without Sage or Table 1
  case splitting.
* `Papers.arxiv_2012_11054.mem_center_of_isCKYWith_center_dim_five`,
  `Papers.arxiv_2012_11054.ckyVector_mem_center_of_strictCKY_center`: Remark 6.1 (every CKY
  $2$-form on such a metric Lie algebra has central associated vector).

## Source correspondence

In `main.tex` (`arXiv:2012.11054`):
* Section 6: `IsCKYWith.isClosedForm_of_mem_center_dim_five`,
  `isStarKYForm_of_isCKYWith_center`, `mem_starKyFormSubmodule_of_mem_center_dim_five`.
* Section 6 (`\label{CKYspace_extensiones}` and Remark 6.1): `centralExt_isCKYWith_eq_smul`,
  `isCKYWith_eq_smul_of_mem_center_dim_five`, `ckySpace_dim_five_of_isCKYWith_center`,
  `ckySpace_dim_five_of_strictCKY_center`, `mem_center_of_isCKYWith_center_dim_five`,
  `ckyVector_mem_center_of_strictCKY_center`.

## Formalization Notes

None.
-/

@[expose] public section

open Module TauCeti
open scoped RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2012_11054

private lemma strictCKY_twoForm_of_center {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) (ω : L [⋀^Fin 2]→L[ℝ] ℝ)
    (hcky : ω ∈ ckyFormSubmodule L 1) (hne : codiffSucc 1 ω ≠ 0)
    (hdual : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, codiffSucc 1 ω ![x] = 0) :
    IsCKYWith (endOfTwoForm ω) (ckyVector (endOfTwoForm ω)) ∧
      ckyVector (endOfTwoForm ω) ≠ 0 ∧ ckyVector (endOfTwoForm ω) ∈ LieAlgebra.center ℝ L := by
  have hT := isSkewSymmetric_endOfTwoForm ω
  have hckyT : IsCKY (endOfTwoForm ω) := by
    rw [isCKY_iff_mem_ckyFormSubmodule (by omega) _ hT, twoFormOfEnd_endOfTwoForm]; exact hcky
  refine ⟨(isCKYWith_iff_eq_ckyVector (by omega)).mpr ⟨hckyT, rfl⟩, ?_, ?_⟩
  · intro h0; apply hne; ext v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv]; change codiffSucc 1 ω ![v 0] = 0
    have heq := inner_codiffVector_eq_codiffSucc (endOfTwoForm ω) hT (v 0)
    rw [twoFormOfEnd_endOfTwoForm] at heq; rw [← heq]
    have h1 : ⟪ckyVector (endOfTwoForm ω), v 0⟫ = 0 := by rw [h0, inner_zero_left]
    rw [ckyVector_def, real_inner_smul_left] at h1
    have hdim_ne : (Module.finrank ℝ L : ℝ) - 1 ≠ 0 := by
      have : (Module.finrank ℝ L : ℝ) = 5 := by exact_mod_cast h5
      linarith
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (inv_ne_zero hdim_ne))
  · rw [← LieSubmodule.mem_toSubmodule,
      ← Submodule.orthogonal_orthogonal (K := (LieAlgebra.center ℝ L).toSubmodule),
      Submodule.mem_orthogonal]
    intro x hx
    have heq := inner_codiffVector_eq_codiffSucc (endOfTwoForm ω) hT x
    rw [twoFormOfEnd_endOfTwoForm, hdual x hx] at heq
    rw [ckyVector_def, real_inner_smul_right, real_inner_comm (codiffVector (endOfTwoForm ω)) x,
      heq, mul_zero]

/-! ### 1. Proposition 6.1: Closedness of Central CKY $2$-Forms in Dim $5$ -/

section Prop61

variable {L : Type*} [TauCeti.NormedLieRing L] [LieAlgebra.InnerProductLieAlgebra ℝ L]
  [FiniteDimensional ℝ L]

/-- **Proposition 6.1**, tensor form: on a `5`-dimensional metric Lie algebra,
any strict CKY tensor `(T, ξ)` with `ξ ∈ center ℝ L` has closed associated `2`-form. -/
theorem IsCKYWith.isClosedForm_of_mem_center_dim_five (h5 : Module.finrank ℝ L = 5)
    {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) : IsClosedForm (twoFormOfEnd T hT.1) := by
  let H := OrthoLieAlgebra L ξ hξ hz; let S := orthoEnd hT hξ hz
  have h4 : Module.finrank ℝ H = 4 := by
    have hsucc := OrthoLieAlgebra.finrank_succ (hξ := hξ) (hz := hz); linarith
  have hS_par := IsKY.isParallelEnd_of_finrank_eq_four h4 (orthoEnd_isKY hT hξ hz)
  have hω_H := hS_par.isClosedForm (orthoEnd_isSkewSymmetric hT hξ hz)
  rw [isClosedForm_iff]; ext v
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv, extDerivForm_two_apply]
  change -(twoFormOfEnd T hT.1) ![⁅v 0, v 1⁆, v 2] -
    (twoFormOfEnd T hT.1) ![⁅v 1, v 2⁆, v 0] -
    (twoFormOfEnd T hT.1) ![⁅v 2, v 0⁆, v 1] = 0
  simp only [twoFormOfEnd_apply]
  let pr : L → OrthoLieAlgebra L ξ hξ hz := fun w ↦
    OrthoLieAlgebra.ofSub ((ℝ ∙ ξ)ᗮ.orthogonalProjectionOnto w)
  have hbr_pr : ∀ a b : L, ⁅a, b⁆ = ⁅((pr a).toSub : L), ((pr b).toSub : L)⁆ := fun a b ↦ by
    conv_lhs => rw [OrthoLieAlgebra.ortho_split ξ a, OrthoLieAlgebra.ortho_split ξ b]
    have hzx : ∀ w : L, ⁅ξ, w⁆ = 0 := fun w ↦ by
      rw [← lie_skew ξ w, (LieModule.mem_maxTrivSubmodule ℝ L L ξ).mp hz w, neg_zero]
    simp only [add_lie, lie_add, smul_lie, lie_smul,
      (LieModule.mem_maxTrivSubmodule ℝ L L ξ).mp hz _, hzx, smul_zero, add_zero]; rfl
  have hterm : ∀ a b c : L, ⟪T ⁅a, b⁆, c⟫ = ⟪S ⁅pr a, pr b⁆, pr c⟫ := fun a b c ↦ by
    rw [hbr_pr a b, hT.1 _ c]
    conv_lhs => rw [OrthoLieAlgebra.ortho_split ξ c, map_add, map_smul, hT.apply_eq_zero,
      smul_zero, add_zero]
    have hc : T ((ℝ ∙ ξ)ᗮ.starProjection c) = ((S (pr c)).toSub : L) := rfl
    rw [hc, ← OrthoLieAlgebra.inner_bracket_eq (pr a) (pr b) (S (pr c)),
      ← OrthoLieAlgebra.inner_eq ⁅pr a, pr b⁆ (S (pr c)),
      orthoEnd_isSkewSymmetric hT hξ hz ⁅pr a, pr b⁆ (pr c)]
  change -⟪T ⁅v 0, v 1⁆, v 2⟫ - ⟪T ⁅v 1, v 2⁆, v 0⟫ - ⟪T ⁅v 2, v 0⁆, v 1⟫ = 0
  rw [hterm, hterm, hterm]
  have hc := DFunLike.congr_fun ((isClosedForm_iff _).mp hω_H) ![pr (v 0), pr (v 1), pr (v 2)]
  rw [extDerivForm_two_apply] at hc
  simpa only [twoFormOfEnd_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply] using hc

/-- **Proposition 6.1**: on a `5`-dimensional metric Lie algebra, any strict
CKY tensor `(T, ξ)` with `ξ ∈ center ℝ L` gives a `*`-KY `2`-form `ω_T`. -/
theorem isStarKYForm_of_isCKYWith_center (h5 : Module.finrank ℝ L = 5)
    {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) : IsStarKYForm (twoFormOfEnd T hT.1) :=
  ⟨(isCKY_iff_mem_ckyFormSubmodule (by omega) T hT.1).mp ⟨ξ, hT⟩,
   hT.isClosedForm_of_mem_center_dim_five h5 hξ hz⟩

/-- **Proposition 6.1**, `2`-form hypothesis version: any strict CKY `2`-form
whose codifferential lies in the dual of the center belongs to `*𝒦𝒴^2(L)`. -/
theorem mem_starKyFormSubmodule_of_mem_center_dim_five (h5 : Module.finrank ℝ L = 5)
    (ω : L [⋀^Fin 2]→L[ℝ] ℝ) (hcky : ω ∈ ckyFormSubmodule L 1) (hne : codiffSucc 1 ω ≠ 0)
    (hdual : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, codiffSucc 1 ω ![x] = 0) :
    ω ∈ starKyFormSubmodule L 1 := by
  obtain ⟨hwith, hξ, hz⟩ := strictCKY_twoForm_of_center h5 ω hcky hne hdual
  have hstar := isStarKYForm_of_isCKYWith_center h5 hwith hξ hz
  rw [twoFormOfEnd_endOfTwoForm] at hstar; exact (mem_starKyFormSubmodule_iff ω).mpr hstar

end Prop61

/-! ### 2. Theorem 6.2 and Remark 6.1 -/

section Theorem62

open CentralExtLieAlgebra (ofProd toProd incl xi)

private lemma centralExt_lc_ofProd {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {S : H →ₗ[ℝ] H} (hS : IsSkewSymmetric S) (hbij : Function.Bijective S)
    (hμ : IsClosedForm (centralExtTwoForm S hS hbij)) {r : ℝ} (hr : 0 < r)
    (x : H) (α : ℝ) (y : H) (β : ℝ) :
    LieAlgebra.metricLeviCivita
        (ofProd (x, α) : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr)
        (ofProd (y, β)) =
      ofProd (LieAlgebra.metricLeviCivita x y +
          r ^ 2 • (α • (LinearEquiv.ofBijective S hbij).symm y +
            β • (LinearEquiv.ofBijective S hbij).symm x),
        -⟪(LinearEquiv.ofBijective S hbij).symm x, y⟫) := by
  rw [CentralExtLieAlgebra.metricLeviCivita_eq]
  have hend : endOfTwoForm (centralExtTwoForm S hS hbij) =
      (-2 : ℝ) • (LinearEquiv.ofBijective S hbij).symm.toLinearMap := endOfTwoForm_twoFormOfEnd _ _
  ext
  · simp only [CentralExtLieAlgebra.toProd_ofProd, hend, LinearMap.smul_apply,
      LinearEquiv.coe_toLinearMap]; module
  · simp only [CentralExtLieAlgebra.toProd_ofProd, centralExtTwoForm_apply]; ring

private lemma centralExt_lc_xi_xi {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {S : H →ₗ[ℝ] H} (hS : IsSkewSymmetric S) (hbij : Function.Bijective S)
    (hμ : IsClosedForm (centralExtTwoForm S hS hbij)) {r : ℝ} (hr : 0 < r) :
    LieAlgebra.metricLeviCivita
      (xi : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr) xi = 0 := by
  change LieAlgebra.metricLeviCivita
    (ofProd (0, 1) : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr)
    (ofProd (0, 1)) = 0
  rw [centralExt_lc_ofProd hS hbij hμ hr]; ext <;> simp

private lemma centralExt_lc_incl_incl {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {S : H →ₗ[ℝ] H} (hS : IsSkewSymmetric S) (hbij : Function.Bijective S)
    (hμ : IsClosedForm (centralExtTwoForm S hS hbij)) {r : ℝ} (hr : 0 < r) (x y : H) :
    LieAlgebra.metricLeviCivita
        (incl x : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr) (incl y) =
      ofProd (LieAlgebra.metricLeviCivita x y, -⟪(LinearEquiv.ofBijective S hbij).symm x, y⟫) := by
  change LieAlgebra.metricLeviCivita
    (ofProd (x, 0) : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr)
    (ofProd (y, 0)) = _
  rw [centralExt_lc_ofProd hS hbij hμ hr]; ext <;> simp

private lemma centralExt_step3 {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {S : H →ₗ[ℝ] H} (hS : IsSkewSymmetric S) (hbij : Function.Bijective S)
    (hμ : IsClosedForm (centralExtTwoForm S hS hbij)) {r : ℝ} (hr : 0 < r)
    {T' : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr →ₗ[ℝ]
      CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr}
    {ξ' : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr}
    (hT' : IsCKYWith T' ξ') (A : H →ₗ[ℝ] H)
    (hT'_xi : T' xi = ofProd (S ξ'.toProd.1, 0))
    (hT'_incl : ∀ x : H, T' (incl x) = ofProd (A x, -(r ^ 2)⁻¹ * ⟪S ξ'.toProd.1, x⟫))
    (x y : H) :
    ⟪LieAlgebra.metricLeviCivita x (S ξ'.toProd.1), y⟫ +
      r ^ 2 * ⟪(LinearEquiv.ofBijective S hbij).symm (A x) -
        (2 : ℝ) • A ((LinearEquiv.ofBijective S hbij).symm x), y⟫ =
      -ξ'.toProd.2 * r ^ 2 * ⟪x, y⟫ := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hcky := hT'.2 (incl x) xi (incl y)
  have hT'_prod : ∀ z : H, T' (ofProd (r ^ 2 • z, 0)) =
      ofProd (r ^ 2 • A z, -(r ^ 2)⁻¹ * ⟪S ξ'.toProd.1, r ^ 2 • z⟫) := fun z ↦ by
    change T' (incl (r ^ 2 • z)) = _; rw [hT'_incl, map_smul]
  have hcov1 : covariantDerivEnd (incl x) T' xi = ofProd
      (LieAlgebra.metricLeviCivita x (S ξ'.toProd.1) -
        r ^ 2 • A ((LinearEquiv.ofBijective S hbij).symm x),
       -⟪(LinearEquiv.ofBijective S hbij).symm x, S ξ'.toProd.1⟫ +
        ⟪S ξ'.toProd.1, (LinearEquiv.ofBijective S hbij).symm x⟫) := by
    rw [covariantDerivEnd_apply, hT'_xi]
    change LieAlgebra.metricLeviCivita (ofProd (x, 0)) (ofProd (S ξ'.toProd.1, 0)) -
      T' (LieAlgebra.metricLeviCivita (ofProd (x, 0)) (ofProd (0, 1))) = _
    rw [centralExt_lc_ofProd hS hbij hμ hr, centralExt_lc_ofProd hS hbij hμ hr]
    simp only [LieAlgebra.metricLeviCivita_zero_right, zero_smul, add_zero, one_smul, zero_add,
      inner_zero_right, neg_zero]
    rw [hT'_prod]; ext
    · simp
    · simp only [CentralExtLieAlgebra.sub_snd, CentralExtLieAlgebra.toProd_ofProd,
        real_inner_smul_right]; field_simp [hr2]; ring
  have hcov2 : covariantDerivEnd xi T' (incl x) =
      ofProd (r ^ 2 • (LinearEquiv.ofBijective S hbij).symm (A x) -
        r ^ 2 • A ((LinearEquiv.ofBijective S hbij).symm x),
        ⟪S ξ'.toProd.1, (LinearEquiv.ofBijective S hbij).symm x⟫) := by
    rw [covariantDerivEnd_apply, hT'_incl]
    change LieAlgebra.metricLeviCivita (ofProd (0, 1))
        (ofProd (A x, -(r ^ 2)⁻¹ * ⟪S ξ'.toProd.1, x⟫)) -
      T' (LieAlgebra.metricLeviCivita (ofProd (0, 1)) (ofProd (x, 0))) = _
    rw [centralExt_lc_ofProd hS hbij hμ hr, centralExt_lc_ofProd hS hbij hμ hr]
    simp only [LieAlgebra.metricLeviCivita_zero_left, zero_smul, add_zero, one_smul, zero_add,
      map_zero, inner_zero_left, neg_zero]
    rw [hT'_prod]; ext
    · simp
    · simp only [CentralExtLieAlgebra.sub_snd, CentralExtLieAlgebra.toProd_ofProd,
        real_inner_smul_right]; field_simp [hr2]; ring
  have hi1 : ⟪covariantDerivEnd (incl x) T' xi, incl y⟫ =
      ⟪LieAlgebra.metricLeviCivita x (S ξ'.toProd.1), y⟫ -
        r ^ 2 * ⟪A ((LinearEquiv.ofBijective S hbij).symm x), y⟫ := by
    rw [hcov1, CentralExtLieAlgebra.inner_eq]
    simp only [CentralExtLieAlgebra.toProd_ofProd, CentralExtLieAlgebra.incl_fst,
      CentralExtLieAlgebra.incl_snd, mul_zero, add_zero, inner_sub_left, real_inner_smul_left]
  have hi2 : ⟪covariantDerivEnd xi T' (incl x), incl y⟫ =
      r ^ 2 * ⟪(LinearEquiv.ofBijective S hbij).symm (A x), y⟫ -
        r ^ 2 * ⟪A ((LinearEquiv.ofBijective S hbij).symm x), y⟫ := by
    rw [hcov2, CentralExtLieAlgebra.inner_eq]
    simp only [CentralExtLieAlgebra.toProd_ofProd, CentralExtLieAlgebra.incl_fst,
      CentralExtLieAlgebra.incl_snd, mul_zero, add_zero, inner_sub_left, real_inner_smul_left]
  have hi3 : ⟪(incl x : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr),
      incl y⟫ = ⟪x, y⟫ := by
    rw [CentralExtLieAlgebra.inner_eq]
    simp only [CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, mul_zero, add_zero]
  have hi4 : ⟪(xi : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr),
      incl y⟫ = 0 := by
    rw [CentralExtLieAlgebra.inner_eq]
    simp only [CentralExtLieAlgebra.xi_fst, CentralExtLieAlgebra.incl_snd, inner_zero_left,
      mul_zero, add_zero]
  have hi5 : ⟪ξ', incl x⟫ = ⟪ξ'.toProd.1, x⟫ := by
    rw [CentralExtLieAlgebra.inner_eq]
    simp only [CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, mul_zero, add_zero]
  have hi6 : ⟪ξ', xi⟫ = r ^ 2 * ξ'.toProd.2 := by
    rw [CentralExtLieAlgebra.inner_eq]
    simp only [CentralExtLieAlgebra.xi_fst, CentralExtLieAlgebra.xi_snd, inner_zero_right,
      mul_one, zero_add]
  have hix : ⟪(incl x : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr), xi⟫ = 0 := by
    simp [CentralExtLieAlgebra.inner_eq]
  rw [hi1, hi2, hi3, hi4, hi5, hi6, hix] at hcky
  simp only [inner_sub_left, real_inner_smul_left]; linarith

private lemma centralExt_step6_contra {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {S : H →ₗ[ℝ] H} (hS : IsSkewSymmetric S) (hbij : Function.Bijective S)
    (hμ : IsClosedForm (centralExtTwoForm S hS hbij)) {r : ℝ} (hr : 0 < r)
    {T' : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr →ₗ[ℝ]
      CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr}
    {ξ' : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr}
    (hT' : IsCKYWith T' ξ') (A : H →ₗ[ℝ] H) (hA_skew : IsSkewSymmetric A)
    (hT'_incl : ∀ x : H, T' (incl x) = ofProd (A x, -(r ^ 2)⁻¹ * ⟪S ξ'.toProd.1, x⟫))
    (hAv0 : A ξ'.toProd.1 = 0) (hASv : A (S ξ'.toProd.1) = 0) (hv_ne : ξ'.toProd.1 ≠ 0) :
    False := by
  let v := ξ'.toProd.1; have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have hinv_Sv : (LinearEquiv.ofBijective S hbij).symm (S v) = v :=
    (LinearEquiv.ofBijective S hbij).symm_apply_apply v
  have hcky := hT'.2 (incl (S v)) (incl (S v)) (incl v)
  have hT'_sv : T' (incl (S v)) = ofProd (0, -(r ^ 2)⁻¹ * ‖S v‖ ^ 2) := by
    rw [hT'_incl, hASv, real_inner_self_eq_norm_sq]
  have hT'_lc2 : T' (LieAlgebra.metricLeviCivita (incl (S v)) (incl (S v))) =
      ofProd (A (LieAlgebra.metricLeviCivita (S v) (S v)),
        -(r ^ 2)⁻¹ * ⟪S v, LieAlgebra.metricLeviCivita (S v) (S v)⟫) := by
    rw [centralExt_lc_incl_incl hS hbij hμ hr, hinv_Sv,
      show ⟪v, S v⟫ = 0 by rw [real_inner_comm]; exact hS.inner_self v, neg_zero]
    exact hT'_incl (LieAlgebra.metricLeviCivita (S v) (S v))
  have hlc1_sv : LieAlgebra.metricLeviCivita (incl (S v)) (T' (incl (S v))) =
      ofProd (-(‖S v‖ ^ 2) • v, 0) := by
    rw [hT'_sv]
    change LieAlgebra.metricLeviCivita (ofProd (S v, 0))
      (ofProd (0, -(r ^ 2)⁻¹ * ‖S v‖ ^ 2)) = _
    rw [centralExt_lc_ofProd hS hbij hμ hr, hinv_Sv]; ext
    · simp only [CentralExtLieAlgebra.toProd_ofProd, LieAlgebra.metricLeviCivita_zero_right,
        map_zero, smul_zero, zero_add]
      rw [smul_smul, show r ^ 2 * (-(r ^ 2)⁻¹ * ‖S v‖ ^ 2) = -(‖S v‖ ^ 2) by field_simp [hr2]]
    · simp
  have hcov_sv : ⟪covariantDerivEnd (incl (S v)) T' (incl (S v)), incl v⟫ =
      -(‖S v‖ ^ 2 * ‖v‖ ^ 2) := by
    rw [covariantDerivEnd_apply, inner_sub_left, hlc1_sv, hT'_lc2]
    have hAv_perp : ⟪A (LieAlgebra.metricLeviCivita (S v) (S v)), v⟫ = 0 := by
      rw [hA_skew, hAv0, inner_zero_right, neg_zero]
    simp only [CentralExtLieAlgebra.inner_eq, CentralExtLieAlgebra.toProd_ofProd,
      CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd, mul_zero, add_zero,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hAv_perp, sub_zero]; ring
  have hinner_sv : ⟪(incl (S v) :
      CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr), incl (S v)⟫ = ‖S v‖ ^ 2 := by
    rw [CentralExtLieAlgebra.inner_eq, ← real_inner_self_eq_norm_sq]
    simp
  have hinner_ξ' : ⟪ξ', (incl v :
      CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr)⟫ = ‖v‖ ^ 2 := by
    simp [CentralExtLieAlgebra.inner_eq, v]
  rw [hcov_sv, hinner_sv, hinner_ξ'] at hcky
  simp only [CentralExtLieAlgebra.inner_eq, CentralExtLieAlgebra.incl_fst,
    CentralExtLieAlgebra.incl_snd, mul_zero, add_zero, hS.inner_self v, zero_mul] at hcky
  have hSv_ne : S v ≠ 0 := fun h0 ↦ hv_ne (hbij.1 (h0.trans (map_zero S).symm))
  linarith [show 0 < 4 * ‖S v‖ ^ 2 * ‖v‖ ^ 2 by positivity]

/-- General uniform rigidity for central extensions `H ⊕_μ ℝξ` associated to an invertible
parallel skew-symmetric endomorphism `S` on `H` (any dimension): every CKY tensor `(T', ξ')` on
`CentralExtLieAlgebra H μ hμ r hr` is a scalar multiple of `(centralExtEnd S, xi)`. -/
theorem centralExt_isCKYWith_eq_smul {H : Type*} [TauCeti.NormedLieRing H]
    [LieAlgebra.InnerProductLieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {S : H →ₗ[ℝ] H} (hS : IsSkewSymmetric S) (hbij : Function.Bijective S)
    (hpar : IsParallelEnd S) (hμ : IsClosedForm (centralExtTwoForm S hS hbij))
    {r : ℝ} (hr : 0 < r)
    {T' : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr →ₗ[ℝ]
      CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr}
    {ξ' : CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr}
    (hT' : IsCKYWith T' ξ') :
    ∃ c : ℝ, T' = c • centralExtEnd S ∧ ξ' = c • xi := by
  let eS := LinearEquiv.ofBijective S hbij
  let v : H := ξ'.toProd.1; let c : ℝ := ξ'.toProd.2; let a : H := (T' xi).toProd.1
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have ha_snd : (T' xi).toProd.2 = 0 := by
    have h0 := hT'.1.inner_self xi; rw [CentralExtLieAlgebra.inner_eq] at h0
    simp only [CentralExtLieAlgebra.xi_fst, CentralExtLieAlgebra.xi_snd,
      inner_zero_right, mul_one, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_left hr2
  let A : H →ₗ[ℝ] H :=
    { toFun := fun x ↦ (T' (incl x)).toProd.1
      map_add' := fun _ _ ↦ by rw [CentralExtLieAlgebra.incl_add, map_add]; rfl
      map_smul' := fun _ _ ↦ by rw [CentralExtLieAlgebra.incl_smul, map_smul]; rfl }
  have hA_skew : IsSkewSymmetric A := fun x y ↦ by
    have h := hT'.1 (incl x) (incl y)
    rw [CentralExtLieAlgebra.inner_eq, CentralExtLieAlgebra.inner_eq] at h
    simp only [CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd,
      mul_zero, zero_mul, add_zero] at h; exact h
  have hT'_xi_eq : T' xi = ofProd (a, 0) := by
    ext
    · rfl
    · exact ha_snd
  have hT'_incl_eq : ∀ x : H, T' (incl x) = ofProd (A x, -(r ^ 2)⁻¹ * ⟪a, x⟫) := fun x ↦ by
    ext
    · rfl
    · have h := hT'.1 xi (incl x)
      rw [CentralExtLieAlgebra.inner_eq, CentralExtLieAlgebra.inner_eq] at h
      simp only [CentralExtLieAlgebra.incl_fst, CentralExtLieAlgebra.incl_snd,
        CentralExtLieAlgebra.xi_fst, CentralExtLieAlgebra.xi_snd,
        mul_zero, add_zero, one_mul, inner_zero_left] at h
      have h1 : r ^ 2 * (T' (incl x)).toProd.2 = -⟪a, x⟫ := by linarith
      change (T' (incl x)).toProd.2 = -(r ^ 2)⁻¹ * ⟪a, x⟫
      calc (T' (incl x)).toProd.2 = (r ^ 2)⁻¹ * (r ^ 2 * (T' (incl x)).toProd.2) := by
            field_simp [hr2]
        _ = -(r ^ 2)⁻¹ * ⟪a, x⟫ := by rw [h1]; ring
  have ha_eq : a = S v := by
    have hinv : eS.symm a = v := ext_inner_right ℝ fun x ↦ by
      have hcky := hT'.2 xi xi (incl x)
      have hcov_xi_xi : covariantDerivEnd xi T' xi = ofProd (r ^ 2 • eS.symm a, 0) := by
        rw [covariantDerivEnd_apply, hT'_xi_eq, centralExt_lc_xi_xi hS hbij hμ hr, map_zero,
          sub_zero]
        change LieAlgebra.metricLeviCivita (ofProd (0, 1)) (ofProd (a, 0)) = _
        rw [centralExt_lc_ofProd hS hbij hμ hr]
        ext <;> simp [eS, LieAlgebra.metricLeviCivita_zero_left]
      rw [hcov_xi_xi] at hcky
      simp only [CentralExtLieAlgebra.inner_eq, CentralExtLieAlgebra.toProd_ofProd,
        CentralExtLieAlgebra.xi_fst, CentralExtLieAlgebra.xi_snd, CentralExtLieAlgebra.incl_fst,
        CentralExtLieAlgebra.incl_snd, inner_zero_left, inner_zero_right, mul_zero, zero_mul,
        one_mul, add_zero, zero_add, real_inner_smul_left] at hcky
      have hv_eq : ξ'.toProd.1 = v := rfl; rw [hv_eq] at hcky; nlinarith [sq_pos_of_pos hr]
    rw [← hinv, show S (eS.symm a) = a from eS.apply_symm_apply a]
  rw [ha_eq] at hT'_xi_eq hT'_incl_eq
  have hAv : A v = -c • S v := by
    have happ := hT'.apply_eq_zero
    have hsplit : ξ' = incl v + c • xi := by ext <;> simp [v, c]
    rw [hsplit, map_add, map_smul, hT'_incl_eq, hT'_xi_eq] at happ
    have h1 := congrArg (fun u ↦ u.toProd.1) happ
    simp only [CentralExtLieAlgebra.add_fst, CentralExtLieAlgebra.smul_fst,
      CentralExtLieAlgebra.toProd_ofProd, CentralExtLieAlgebra.zero_fst] at h1
    rw [eq_neg_of_add_eq_zero_left h1, neg_smul]
  have hstep3 := centralExt_step3 hS hbij hμ hr hT' A hT'_xi_eq hT'_incl_eq
  have hstep3_vec : ∀ x : H,
      LieAlgebra.metricLeviCivita x (S v) +
        r ^ 2 • (eS.symm (A x) - (2 : ℝ) • A (eS.symm x)) = (-c * r ^ 2) • x := fun x ↦
    ext_inner_right ℝ fun y ↦ by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; exact hstep3 x y
  have hASv : A (S v) = 0 := by
    have he0 : eS.symm (A (S v)) = 0 := ext_inner_left ℝ fun x ↦ by
      have h3 := hstep3 x (S v)
      have hmet : ⟪LieAlgebra.metricLeviCivita x (S v), S v⟫ = 0 := by
        linarith [LieAlgebra.inner_metricLeviCivita_add x (S v) (S v),
          real_inner_comm (LieAlgebra.metricLeviCivita x (S v)) (S v)]
      have h1 : ⟪eS.symm (A x), S v⟫ = -c * ⟪x, S v⟫ := by
        have hs1 := (hS.symm_linearEquiv hbij) (A x) (S v)
        change ⟪eS.symm (A x), S v⟫ = -⟪A x, eS.symm (S v)⟫ at hs1
        rw [show eS.symm (S v) = v from eS.symm_apply_apply v, hA_skew x v, hAv,
          real_inner_smul_right] at hs1; linarith
      have h2 : ⟪A (eS.symm x), S v⟫ = ⟪x, eS.symm (A (S v))⟫ := by
        rw [hA_skew (eS.symm x) (S v)]
        have hs1 := (hS.symm_linearEquiv hbij) x (A (S v))
        change ⟪eS.symm x, A (S v)⟫ = -⟪x, eS.symm (A (S v))⟫ at hs1; linarith
      rw [inner_sub_left, real_inner_smul_left, hmet, h1, h2, zero_add] at h3
      have hprod : r ^ 2 * ⟪x, eS.symm (A (S v))⟫ = 0 := by linarith
      simpa [hr2] using hprod
    exact eS.symm.injective (he0.trans (map_zero _).symm)
  have hc_norm : c * ‖v‖ ^ 2 = 0 := by
    by_cases hξ0 : ξ' = 0
    · simp [v, hξ0]
    · have hLC_split : LieAlgebra.metricLeviCivita ξ' ξ' =
          ofProd (LieAlgebra.metricLeviCivita v v + (2 * c * r ^ 2) • eS.symm v, 0) := by
        have hlc := centralExt_lc_ofProd hS hbij hμ hr v c v c
        have hself0 : ⟪(LinearEquiv.ofBijective S hbij).symm v, v⟫ = 0 :=
          (hS.symm_linearEquiv hbij).inner_self v
        rw [hself0, neg_zero] at hlc
        have hξ_eq : (ofProd (v, c) :
            CentralExtLieAlgebra H (centralExtTwoForm S hS hbij) hμ r hr) = ξ' := by ext <;> rfl
        rw [hξ_eq] at hlc; rw [hlc]; ext
        · simp only [CentralExtLieAlgebra.toProd_ofProd, eS]; module
        · rfl
      have hLC_vv : LieAlgebra.metricLeviCivita v v = (-2 * c * r ^ 2) • eS.symm v := by
        have h1 := congrArg (fun u ↦ u.toProd.1)
          (hLC_split.symm.trans (hT'.metricLeviCivita_self hξ0))
        simp only [CentralExtLieAlgebra.toProd_ofProd, CentralExtLieAlgebra.zero_fst] at h1
        rw [eq_neg_of_add_eq_zero_left h1, ← neg_smul]; congr 1; ring
      have hpar_v : LieAlgebra.metricLeviCivita v (S v) = (-2 * c * r ^ 2) • v := by
        have hp0 := LinearMap.congr_fun (hpar v) v
        rw [covariantDerivEnd_apply, LinearMap.zero_apply, sub_eq_zero] at hp0
        rw [hp0, hLC_vv, map_smul, show S (eS.symm v) = v from eS.apply_symm_apply v]
      have h3v := hstep3_vec v
      rw [hpar_v, hAv, neg_smul, map_neg, map_smul,
        show eS.symm (S v) = v from eS.symm_apply_apply v] at h3v
      have hA_inv_v : A (eS.symm v) = (-c) • v := by
        have hsum : r ^ 2 • (-(c • v) - (2 : ℝ) • A (eS.symm v)) =
            r ^ 2 • ((-c) • v - (-2 * c) • v) := by
          have hs := congrArg (· - (-2 * c * r ^ 2) • v) h3v
          simp only [add_sub_cancel_left] at hs; rw [hs]; module
        have hsub := smul_right_injective H hr2 hsum
        have h2A : (2 : ℝ) • A (eS.symm v) = (2 : ℝ) • ((-c) • v) := by
          have hs := congrArg (fun w ↦ -(c • v) - w) hsub
          calc (2 : ℝ) • A (eS.symm v)
              = -(c • v) - (-(c • v) - (2 : ℝ) • A (eS.symm v)) := by module
            _ = -(c • v) - ((-c) • v - (-2 * c) • v) := hs
            _ = (2 : ℝ) • ((-c) • v) := by module
        exact smul_right_injective H (by norm_num) h2A
      have hpar_orth : ∀ x : H, ⟪LieAlgebra.metricLeviCivita x (S v), eS.symm v⟫ = 0 := fun x ↦ by
        have hp0 := LinearMap.congr_fun (hpar x) v
        rw [covariantDerivEnd_apply, LinearMap.zero_apply, sub_eq_zero] at hp0
        rw [hp0, hS (LieAlgebra.metricLeviCivita x v) (eS.symm v),
          show S (eS.symm v) = v from eS.apply_symm_apply v]
        linarith [LieAlgebra.inner_metricLeviCivita_add x v v,
          real_inner_comm (LieAlgebra.metricLeviCivita x v) v]
      have hA_inv2 : A (eS.symm (eS.symm v)) = (-3 * c) • eS.symm v :=
        ext_inner_right ℝ fun x ↦ by
          have h3 := hstep3 x (eS.symm v)
          rw [hpar_orth x, zero_add, inner_sub_left, real_inner_smul_left] at h3
          have ht1 : ⟪eS.symm (A x), eS.symm v⟫ = ⟪x, A (eS.symm (eS.symm v))⟫ := by
            have hs := (hS.symm_linearEquiv hbij) (A x) (eS.symm v)
            change ⟪eS.symm (A x), eS.symm v⟫ = -⟪A x, eS.symm (eS.symm v)⟫ at hs
            rw [hs, hA_skew x (eS.symm (eS.symm v)), neg_neg]
          have ht2 : ⟪A (eS.symm x), eS.symm v⟫ = -c * ⟪x, eS.symm v⟫ := by
            rw [hA_skew (eS.symm x) (eS.symm v), hA_inv_v, real_inner_smul_right]
            have hss := (hS.symm_linearEquiv hbij) x v
            change ⟪eS.symm x, v⟫ = -⟪x, eS.symm v⟫ at hss; rw [hss]; ring
          rw [ht1, ht2] at h3
          have hprod : r ^ 2 * (⟪x, A (eS.symm (eS.symm v))⟫ - (-3 * c) * ⟪x, eS.symm v⟫) = 0 := by
            linarith
          have hdiff := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hr2)
          rw [real_inner_comm x (A (eS.symm (eS.symm v))), real_inner_smul_left,
            real_inner_comm x (eS.symm v), hdiff]
      have hinner_Sv := congrArg (fun w ↦ ⟪S v, w⟫) hA_inv2
      have hlhs0 : ⟪S v, A (eS.symm (eS.symm v))⟫ = 0 := by
        rw [real_inner_comm, hA_skew, hASv, inner_zero_right, neg_zero]
      have hrhs_eq : ⟪S v, (-3 * c) • eS.symm v⟫ = (3 * c) * ‖v‖ ^ 2 := by
        rw [real_inner_smul_right, hS v (eS.symm v),
          show S (eS.symm v) = v from eS.apply_symm_apply v, real_inner_self_eq_norm_sq]; ring
      rw [hlhs0, hrhs_eq] at hinner_Sv; linarith
  have hv0 : v = 0 := by
    by_contra hv_ne
    have hc0 : c = 0 :=
      (mul_eq_zero.mp hc_norm).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne))
    exact centralExt_step6_contra hS hbij hμ hr hT' A hA_skew hT'_incl_eq
      (by rw [hAv, hc0, neg_zero, zero_smul]) hASv hv_ne
  let B : H →ₗ[ℝ] H := A - c • S
  have hB_skew : IsSkewSymmetric B := fun x y ↦ by
    simp only [B, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hA_skew x y, hS x y]; ring
  have hB_comm : ∀ x : H, B (S x) = (2 : ℝ) • S (B x) := fun x ↦ by
    have hstep3_0 : ∀ y : H, eS.symm (A y) - (2 : ℝ) • A (eS.symm y) = (-c) • y := fun y ↦ by
      have h3 := hstep3_vec y
      rw [hv0, map_zero, LieAlgebra.metricLeviCivita_zero_right, zero_add] at h3
      exact smul_right_injective H hr2 (by simpa only [smul_smul, mul_comm (-c) (r ^ 2)] using h3)
    have hS_app := congrArg S (hstep3_0 (S x))
    rw [show eS.symm (S x) = x from eS.symm_apply_apply x, map_sub, map_smul,
      show S (eS.symm (A (S x))) = A (S x) from eS.apply_symm_apply _, map_smul] at hS_app
    change A (S x) - (2 : ℝ) • S (A x) = (-c) • S (S x) at hS_app
    calc B (S x) = A (S x) - c • S (S x) := rfl
      _ = (-c) • S (S x) + (2 : ℝ) • S (A x) - c • S (S x) := by rw [eq_add_of_sub_eq hS_app]
      _ = (2 : ℝ) • S (A x - c • S x) := by rw [map_sub, map_smul]; module
  have hSB_zero : ∀ x : H, S (B x) = 0 := by
    let e := stdOrthonormalBasis ℝ H
    have hsum_eq : ∑ i, ∑ j, ⟪B (S (e i)), e j⟫ ^ 2 = ∑ i, ∑ j, ⟪S (B (e i)), e j⟫ ^ 2 := by
      have h3 : ∀ i j, ⟪B (S (e i)), e j⟫ ^ 2 = ⟪S (B (e j)), e i⟫ ^ 2 := fun i j ↦ by
        rw [hB_skew (S (e i)) (e j), hS (e i) (B (e j)), neg_neg, real_inner_comm (e i)]
      simp_rw [h3]; exact Finset.sum_comm
    have h4mul : ∑ i, ∑ j, ⟪B (S (e i)), e j⟫ ^ 2 = 4 * ∑ i, ∑ j, ⟪S (B (e i)), e j⟫ ^ 2 := by
      have hterm : ∀ i j, ⟪B (S (e i)), e j⟫ ^ 2 = 4 * ⟪S (B (e i)), e j⟫ ^ 2 := fun i j ↦ by
        rw [hB_comm, real_inner_smul_left]; ring
      simp_rw [hterm, ← Finset.mul_sum]
    have hzero_sum : ∑ i, ∑ j, ⟪S (B (e i)), e j⟫ ^ 2 = 0 := by linarith
    have hsq_zero : ∀ i j, ⟪S (B (e i)), e j⟫ = 0 := fun i j ↦ sq_eq_zero_iff.mp <|
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hzero_sum i (Finset.mem_univ i))
        j (Finset.mem_univ j))
    have hbasis_zero : ∀ i, S (B (e i)) = 0 := fun i ↦ ext_inner_right ℝ fun y ↦ by
      rw [inner_zero_left, ← e.sum_repr' y, inner_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [real_inner_smul_right, hsq_zero i j, mul_zero]
    intro x; rw [← e.sum_repr' x, map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, map_smul, hbasis_zero i, smul_zero]
  have hA_eq : A = c • S := by
    ext x; exact sub_eq_zero.mp (hbij.1 ((hSB_zero x).trans (map_zero S).symm))
  refine ⟨c, ?_, by ext <;> simp [v, c, hv0]⟩
  ext u
  all_goals
    have hu : u = incl u.toProd.1 + u.toProd.2 • xi := by ext <;> simp
    conv_lhs => rw [hu, map_add, map_smul, hT'_incl_eq, hT'_xi_eq, hv0, map_zero, hA_eq]
    simp

/-- Bridge transferring `centralExt_isCKYWith_eq_smul` to any `5`-dimensional metric Lie algebra
admitting a strict CKY tensor `(T, ξ)` with `ξ ∈ center ℝ L`. -/
theorem isCKYWith_eq_smul_of_mem_center_dim_five {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) {T' : L →ₗ[ℝ] L} {ξ' : L} (hT' : IsCKYWith T' ξ') :
    ∃ c : ℝ, T' = c • T ∧ ξ' = c • ξ := by
  let H := OrthoLieAlgebra L ξ hξ hz
  have h4 : Module.finrank ℝ H = 4 := by
    have hsucc := OrthoLieAlgebra.finrank_succ (hξ := hξ) (hz := hz); linarith
  have hS_par := IsKY.isParallelEnd_of_finrank_eq_four h4 (orthoEnd_isKY hT hξ hz)
  let e := centralExtEquivOfCenter hT hξ hz
  have he := centralExtEquivOfCenter_isIsometricLieEquiv hT hξ hz
  obtain ⟨c, hTc, hξc⟩ := centralExt_isCKYWith_eq_smul
    (orthoEnd_isSkewSymmetric hT hξ hz) (orthoEnd_bijective hT hξ hz)
    hS_par (orthoEnd_twoForm_isClosed hT hξ hz) (norm_pos_iff.mpr hξ) (he.isCKYWith_conj hT')
  refine ⟨c, ?_, ?_⟩
  · ext u; apply e.injective
    have hconj_app : e (T' u) = (e.toLinearEquiv.conj T') (e u) := by simp [LinearEquiv.conj_apply]
    rw [hconj_app, hTc, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      centralExtEquivOfCenter_map_end]
  · apply e.injective; rw [hξc, map_smul, centralExtEquivOfCenter_apply_xi]

/-- **Theorem 6.2**, tensor hypothesis version: on any
`5`-dimensional metric Lie algebra `L` admitting a strict CKY tensor `(T, ξ)` with
`ξ ∈ center ℝ L`, we have `𝒦𝒴²(L) = 0`, `*𝒦𝒴²(L) = 𝒞𝒦𝒴²(L)`, `dim 𝒞𝒦𝒴²(L) = 1`, and `L`
admits no nonzero parallel skew-symmetric endomorphisms. -/
theorem ckySpace_dim_five_of_isCKYWith_center {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) :
    kyFormSubmodule L 1 = ⊥ ∧
      starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0) := by
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have hS0 : orthoEnd hT hξ hz = 0 := by ext x; simp [h0]
    have h4 : Module.finrank ℝ (OrthoLieAlgebra L ξ hξ hz) = 4 := by
      have hsucc := OrthoLieAlgebra.finrank_succ (hξ := hξ) (hz := hz); linarith
    have hne : Nontrivial (OrthoLieAlgebra L ξ hξ hz) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : OrthoLieAlgebra L ξ hξ hz)
    exact hx ((orthoEnd_bijective hT hξ hz).1 (by simp [hS0] :
      orthoEnd hT hξ hz x = orthoEnd hT hξ hz 0))
  have hω_ne : twoFormOfEnd T hT.1 ≠ 0 := fun h0 ↦ hT_ne (by
    have hz0 : endOfTwoForm (0 : L [⋀^Fin 2]→L[ℝ] ℝ) = 0 := by
      ext x; refine ext_inner_right ℝ fun y ↦ by simp
    rw [← endOfTwoForm_twoFormOfEnd T hT.1, h0, hz0])
  have hcky_span : ckyFormSubmodule L 1 = ℝ ∙ twoFormOfEnd T hT.1 := by
    refine le_antisymm (fun ω hω ↦ ?_) ?_
    · have hsk := isSkewSymmetric_endOfTwoForm ω
      obtain ⟨ξ', hT'⟩ := (isCKY_iff_mem_ckyFormSubmodule (by omega) _ hsk).mpr
        (by rwa [twoFormOfEnd_endOfTwoForm])
      obtain ⟨c, hcT, _⟩ := isCKYWith_eq_smul_of_mem_center_dim_five h5 hT hξ hz hT'
      have hω_eq : ω = c • twoFormOfEnd T hT.1 := by
        ext v; have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
        rw [hv, ContinuousAlternatingMap.smul_apply, twoFormOfEnd_apply, smul_eq_mul,
          ← inner_endOfTwoForm ω (v 0) (v 1), hcT, LinearMap.smul_apply, real_inner_smul_left]
        rfl
      rw [hω_eq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem, mem_ckyFormSubmodule_iff]
      exact (isCKY_iff_mem_ckyFormSubmodule (by omega) T hT.1).mp ⟨ξ, hT⟩
  have hky_bot : kyFormSubmodule L 1 = ⊥ := by
    rw [eq_bot_iff]; intro ω hω; rw [Submodule.mem_bot]
    have hky_end := (isKY_iff_mem_kyFormSubmodule (by omega) (endOfTwoForm ω)
      (isSkewSymmetric_endOfTwoForm ω)).mpr (by simpa using hω)
    obtain ⟨c, hcT, hξc⟩ := isCKYWith_eq_smul_of_mem_center_dim_five h5 hT hξ hz hky_end
    have hc0 : c = 0 := (smul_eq_zero.mp hξc.symm).resolve_right hξ
    ext v; rw [← twoFormOfEnd_endOfTwoForm ω, twoFormOfEnd_apply, hcT, hc0, zero_smul]; simp
  have hstar_eq : starKyFormSubmodule L 1 = ckyFormSubmodule L 1 := by
    refine le_antisymm (starKyFormSubmodule_le_ckyFormSubmodule 1) ?_
    rw [hcky_span, Submodule.span_singleton_le_iff_mem, mem_starKyFormSubmodule_iff]
    exact isStarKYForm_of_isCKYWith_center h5 hT hξ hz
  refine ⟨hky_bot, hstar_eq, by rw [hcky_span, finrank_span_singleton hω_ne],
    fun T' hT'sk hT'par ↦ ?_⟩
  obtain ⟨c, hcT, hξc⟩ := isCKYWith_eq_smul_of_mem_center_dim_five h5 hT hξ hz (hT'par.isKY hT'sk)
  rw [hcT, (smul_eq_zero.mp hξc.symm).resolve_right hξ, zero_smul]

/-- **Theorem 6.2**, verbatim `2`-form hypothesis version:
on a `5`-dimensional metric Lie algebra `L` admitting a strict CKY `2`-form whose codifferential
lies in the dual of the center, `𝒦𝒴²(L) = 0`, `*𝒦𝒴²(L) = 𝒞𝒦𝒴²(L)`, `dim 𝒞𝒦𝒴²(L) = 1`, and
`L` admits no nonzero parallel skew-symmetric endomorphisms. -/
theorem ckySpace_dim_five_of_strictCKY_center {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) (ω : L [⋀^Fin 2]→L[ℝ] ℝ)
    (hcky : ω ∈ ckyFormSubmodule L 1) (hne : codiffSucc 1 ω ≠ 0)
    (hdual : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, codiffSucc 1 ω ![x] = 0) :
    kyFormSubmodule L 1 = ⊥ ∧
      starKyFormSubmodule L 1 = ckyFormSubmodule L 1 ∧
      Module.finrank ℝ (ckyFormSubmodule L 1) = 1 ∧
      (∀ T' : L →ₗ[ℝ] L, IsSkewSymmetric T' → IsParallelEnd T' → T' = 0) := by
  obtain ⟨hwith, hξ, hz⟩ := strictCKY_twoForm_of_center h5 ω hcky hne hdual
  exact ckySpace_dim_five_of_isCKYWith_center h5 hwith hξ hz

/-- **Remark 6.1** (tensor form): on a `5`-dimensional metric Lie algebra admitting a strict CKY
tensor `(T, ξ)` with `ξ ∈ center ℝ L`, every CKY tensor `(T', ξ')` on `L` has `ξ' ∈ center ℝ L`
(so `L` admits no strict CKY tensor with non-central associated vector). -/
theorem mem_center_of_isCKYWith_center_dim_five {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) {T : L →ₗ[ℝ] L} {ξ : L} (hT : IsCKYWith T ξ) (hξ : ξ ≠ 0)
    (hz : ξ ∈ LieAlgebra.center ℝ L) {T' : L →ₗ[ℝ] L} {ξ' : L} (hT' : IsCKYWith T' ξ') :
    ξ' ∈ LieAlgebra.center ℝ L := by
  obtain ⟨c, _, rfl⟩ := isCKYWith_eq_smul_of_mem_center_dim_five h5 hT hξ hz hT'
  exact (LieAlgebra.center ℝ L).smul_mem c hz

/-- **Remark 6.1** (`2`-form form): on a `5`-dimensional metric Lie algebra admitting a strict CKY
`2`-form whose codifferential lies in the dual of the center, every CKY `2`-form `ω'` has
`ckyVector (endOfTwoForm ω') ∈ center ℝ L`. -/
theorem ckyVector_mem_center_of_strictCKY_center {L : Type*} [TauCeti.NormedLieRing L]
    [LieAlgebra.InnerProductLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (h5 : Module.finrank ℝ L = 5) {ω : L [⋀^Fin 2]→L[ℝ] ℝ}
    (hcky : ω ∈ ckyFormSubmodule L 1) (hne : codiffSucc 1 ω ≠ 0)
    (hdual : ∀ x ∈ (LieAlgebra.center ℝ L).toSubmoduleᗮ, codiffSucc 1 ω ![x] = 0)
    {ω' : L [⋀^Fin 2]→L[ℝ] ℝ} (hω' : ω' ∈ ckyFormSubmodule L 1) :
    ckyVector (endOfTwoForm ω') ∈ LieAlgebra.center ℝ L := by
  obtain ⟨hwith, hξ, hz⟩ := strictCKY_twoForm_of_center h5 ω hcky hne hdual
  have hsk := isSkewSymmetric_endOfTwoForm ω'
  have hckyT : IsCKY (endOfTwoForm ω') := by
    rw [isCKY_iff_mem_ckyFormSubmodule (by omega) _ hsk, twoFormOfEnd_endOfTwoForm]; exact hω'
  have hT' := (isCKYWith_iff_eq_ckyVector (by omega)).mpr ⟨hckyT, rfl⟩
  exact mem_center_of_isCKYWith_center_dim_five h5 hwith hξ hz hT'

end Theorem62

end Papers.arxiv_2012_11054

end
