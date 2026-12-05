module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekaterina Epshteyn, Thuong Nguyen,
   "Adaptive Central-Upwind Scheme on Triangular Grids for the Saint-Venant System",
   arXiv:2011.06143 (v1), https://arxiv.org/abs/2011.06143v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06143.SaintVenantSystem
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Weak Mass Conservation and Manning Bottom Friction Dissipation

Weak integral formulation of shallow-water mass conservation and Manning bottom-friction extension
for the two-dimensional Saint-Venant system, formalized from Sections 3.4 and 4.3 of Epshteyn and
Nguyen (`arXiv:2011.06143v1`) under standard Lean axioms. We prove classical-to-weak soundness on
space-time cylinders via the compactly supported divergence theorem and fundamental theorem of
calculus, provide non-tautology jump witnesses, and establish the exact mechanical energy balance
and dissipation inequality under Manning bottom friction.

## Main declarations
* `IsWeakMassConservation`, `isWeakMassConservation_of_classical`,
  `isWeakMassConservation_of_saintVenantConservative`,
  `not_isWeakMassConservation_const_mismatch`, `not_isWeakMassConservation_univ_const_mismatch`.
* `manningFrictionSource`, `SatisfiesSaintVenantManning`, `satisfiesSaintVenantManning_lakeAtRest`,
  `satisfiesSaintVenantManning_zero_iff`, `sweMechanicalEnergy`, `sweMechanicalEnergyFlux`,
  `sweMechanicalEnergy_balance_of_manning`, `sweMechanicalEnergy_dissipation_nonpos_of_manning`,
  `sweMechanicalEnergy_conservation_of_conservative`.

## Source correspondence
* Section 3.4, weak integral form of mass conservation  `(3.6)`
  (`arXiv:2011.06143v1`): `IsWeakMassConservation`, `isWeakMassConservation_of_classical`,
  `isWeakMassConservation_of_saintVenantConservative`.
* Section 4.3, Manning friction momentum equations (Example 3, lines 2008–2013):
  `manningFrictionSource`, `SatisfiesSaintVenantManning`,
  `sweMechanicalEnergy_balance_of_manning`, `sweMechanicalEnergy_dissipation_nonpos_of_manning`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2011_06143

open FiniteElement.TaylorHood MeasureTheory
open scoped Topology

/-! ### 1. Weak Mass Conservation and Classical-to-Weak Soundness -/

/-- Weak integral formulation of shallow-water mass conservation on `[0, T_final] × Ω`, tested
against $C^1$ space-time test functions `φ` with compact support contained in
`(-∞, T_final) × Ω`. -/
def IsWeakMassConservation (T_final : ℝ) (Ω : Set Vec2) (w hu hv : ℝ → Vec2 → ℝ) : Prop :=
  ∀ φ : ℝ → Vec2 → ℝ,
    ContDiff ℝ 1 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
    tsupport (Function.uncurry φ) ⊆ Set.Iio T_final ×ˢ Ω →
    (∫ t in Set.Icc 0 T_final,
      ∫ x in Ω, (w t x * partialT φ t x + hu t x * partialX (φ t) x +
        hv t x * partialY (φ t) x)) + ∫ x in Ω, w 0 x * φ 0 x = 0

theorem isWeakMassConservation_def (T_final : ℝ) (Ω : Set Vec2) (w hu hv : ℝ → Vec2 → ℝ) :
    IsWeakMassConservation T_final Ω w hu hv =
      (∀ φ : ℝ → Vec2 → ℝ,
        ContDiff ℝ 1 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
        tsupport (Function.uncurry φ) ⊆ Set.Iio T_final ×ˢ Ω →
        (∫ t in Set.Icc 0 T_final, ∫ x in Ω, (w t x * partialT φ t x +
          hu t x * partialX (φ t) x + hv t x * partialY (φ t) x)) +
          ∫ x in Ω, w 0 x * φ 0 x = 0) := by rfl

theorem isWeakMassConservation_iff (T_final : ℝ) (Ω : Set Vec2) (w hu hv : ℝ → Vec2 → ℝ) :
    IsWeakMassConservation T_final Ω w hu hv ↔
      ∀ φ : ℝ → Vec2 → ℝ,
        ContDiff ℝ 1 (Function.uncurry φ) → HasCompactSupport (Function.uncurry φ) →
        tsupport (Function.uncurry φ) ⊆ Set.Iio T_final ×ˢ Ω →
        (∫ t in Set.Icc 0 T_final, ∫ x in Ω, (w t x * partialT φ t x +
          hu t x * partialX (φ t) x + hv t x * partialY (φ t) x)) +
          ∫ x in Ω, w 0 x * φ 0 x = 0 := by exact Iff.rfl

private lemma hasScalarPartialsAt2D_add {φ ψ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    HasScalarPartialsAt2D (fun y ↦ φ y + ψ y) x := ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩

private lemma hasScalarPartialsAt2D_mul {φ ψ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    HasScalarPartialsAt2D (fun y ↦ φ y * ψ y) x := ⟨hφ.1.mul hψ.1, hφ.2.mul hψ.2⟩

private lemma hasScalarPartialsAt2D_smul (c : ℝ) {φ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) :
    HasScalarPartialsAt2D (fun y ↦ c * φ y) x := ⟨hφ.1.const_mul c, hφ.2.const_mul c⟩

private lemma hasScalarPartialsAt2D_sq {φ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) :
    HasScalarPartialsAt2D (fun y ↦ (φ y) ^ 2) x := ⟨hφ.1.pow 2, hφ.2.pow 2⟩

private lemma partialX_mul {φ ψ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    partialX (fun y ↦ φ y * ψ y) x = partialX φ x * ψ x + φ x * partialX ψ x := by
  have hm := deriv_fun_mul hφ.1 hψ.1
  rwa [show x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = x by simp] at hm

private lemma partialY_mul {φ ψ : Vec2 → ℝ} {x : Vec2}
    (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    partialY (fun y ↦ φ y * ψ y) x = partialY φ x * ψ x + φ x * partialY ψ x := by
  have hm := deriv_fun_mul hφ.2 hψ.2
  rwa [show x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = x by simp] at hm

private lemma partialX_sq {φ : Vec2 → ℝ} {x : Vec2} (hφ : HasScalarPartialsAt2D φ x) :
    partialX (fun y ↦ (φ y) ^ 2) x = 2 * φ x * partialX φ x := by
  simpa only [sq] using (partialX_mul hφ hφ).trans (by ring)

private lemma partialY_sq {φ : Vec2 → ℝ} {x : Vec2} (hφ : HasScalarPartialsAt2D φ x) :
    partialY (fun y ↦ (φ y) ^ 2) x = 2 * φ x * partialY φ x := by
  simpa only [sq] using (partialY_mul hφ hφ).trans (by ring)

private lemma contDiff_mul_of_tsupport_subset {Ω : Set Vec2} (hΩ : IsOpen Ω)
    {f χ : Vec2 → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hχ : ContDiff ℝ 1 χ)
    (hsub : tsupport χ ⊆ Ω) : ContDiff ℝ 1 (fun y ↦ f y * χ y) := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hx : x ∈ Ω
  · exact (hf.mul hχ.contDiffOn).contDiffAt (hΩ.mem_nhds hx)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun hm ↦ hx (hsub hm)] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

private lemma partialT_eq_fderiv {φ : ℝ → Vec2 → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (t : ℝ) (x : Vec2) : partialT φ t x = fderiv ℝ (Function.uncurry φ) (t, x) (1, 0) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  rw [partialT_def]
  exact (((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t h1).deriv

private lemma coord_slice_deriv_eq_fderiv {ψ : Vec2 → ℝ} {x : Vec2} (i : Fin 2)
    (hψ : DifferentiableAt ℝ ψ x) :
    deriv (fun s : ℝ ↦ ψ (x + s • EuclideanSpace.single i (1 : ℝ))) 0 =
      fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) := by
  have h0 : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hψ.hasFDerivAt
  exact (h0.comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
    (EuclideanSpace.single i (1 : ℝ))).const_add x)).deriv

private lemma hasScalarPartialsAt2D_of_diffAt {ψ : Vec2 → ℝ} {x : Vec2}
    (hd : DifferentiableAt ℝ ψ x) : HasScalarPartialsAt2D ψ x :=
  have hc := fun i : Fin 2 ↦ (show DifferentiableAt ℝ ψ
    (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) by simpa using hd).comp 0
    (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
      x).differentiableAt
  ⟨hc 0, hc 1⟩

private lemma integral_div2D_eq_zero_of_compactSupport {ψ₁ ψ₂ : Vec2 → ℝ}
    (hψ₁ : ContDiff ℝ 1 ψ₁) (hsupp₁ : HasCompactSupport ψ₁)
    (hψ₂ : ContDiff ℝ 1 ψ₂) (hsupp₂ : HasCompactSupport ψ₂) :
    ∫ x : Vec2, (partialX ψ₁ x + partialY ψ₂ x) = 0 := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] Vec2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ ![ψ₁ (e z), ψ₂ (e z)]
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [hψ₁.comp e.contDiff, hψ₂.comp e.contDiff]
  have hFsupp : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact
      ((hsupp₁.union hsupp₂).image e.symm.continuous) fun z hz ↦ by
        by_contra hnot
        have hnot' : e z ∉ tsupport ψ₁ ∪ tsupport ψ₂ := fun hm ↦
          hnot ⟨e z, hm, e.symm_apply_apply z⟩
        exact hz (funext fun i ↦ by
          fin_cases i <;> simp [F, image_eq_zero_of_notMem_tsupport fun hm ↦ hnot' (Or.inl hm),
            image_eq_zero_of_notMem_tsupport fun hm ↦ hnot' (Or.inr hm)])
  have hdiv := (MeasureTheory.integral_divergence_eq_zero (f := F) hF hFsupp).2
  have hcoord : ∀ (i : Fin 2) (ψ : Vec2 → ℝ), ContDiff ℝ 1 ψ → (∀ w, F w i = ψ (e w)) →
      ∀ z : Fin 2 → ℝ, fderiv ℝ F z (Pi.single i 1) i =
        fderiv ℝ ψ (WithLp.toLp 2 z) (EuclideanSpace.single i 1) := by
    intro i ψ hψ hFi z
    have hc1 : HasFDerivAt (fun w : Fin 2 → ℝ ↦ F w i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp (fderiv ℝ F z)) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp z
        (hF.differentiable one_ne_zero z).hasFDerivAt
    have hproj : fderiv ℝ F z (Pi.single i 1) i = fderiv ℝ (fun w ↦ F w i) z (Pi.single i 1) := by
      rw [hc1.fderiv]; rfl
    have hFcomp : fderiv ℝ (fun w ↦ ψ (e w)) z =
        (fderiv ℝ ψ (e z)).comp e.toContinuousLinearMap :=
      (((hψ.differentiable one_ne_zero (e z)).hasFDerivAt).comp z
        e.toContinuousLinearMap.hasFDerivAt).fderiv
    have he1 : e (Pi.single i 1) = EuclideanSpace.single i 1 := by
      ext j
      change Pi.single (M := fun _ : Fin 2 ↦ ℝ) i (1 : ℝ) j =
        (EuclideanSpace.single i (1 : ℝ)).ofLp j
      simp [Pi.single_apply]
    rw [hproj, funext hFi, hFcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      he1]; rfl
  have hpt : ∀ z : Fin 2 → ℝ, (∑ i : Fin 2, fderiv ℝ F z (Pi.single i 1) i) =
      partialX ψ₁ (WithLp.toLp 2 z) + partialY ψ₂ (WithLp.toLp 2 z) := fun z ↦ by
    rw [Fin.sum_univ_two, hcoord 0 ψ₁ hψ₁ (fun _ ↦ rfl) z, hcoord 1 ψ₂ hψ₂ (fun _ ↦ rfl) z,
      ← coord_slice_deriv_eq_fderiv 0 (hψ₁.differentiable one_ne_zero _),
      ← coord_slice_deriv_eq_fderiv 1 (hψ₂.differentiable one_ne_zero _)]; rfl
  simp_rw [hpt] at hdiv
  rwa [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding]

/-- Classical-to-weak soundness: if `0 < T_final`, `Ω` is open, and `w`, `hu`, `hv` are $C^1$
on `[0, T_final] × Ω` satisfying `∂_t w + ∂_x(hu) + ∂_y(hv) = 0` on `[0, T_final] × Ω`, then
`(w, hu, hv)` satisfies `IsWeakMassConservation T_final Ω w hu hv`. -/
theorem isWeakMassConservation_of_classical {T_final : ℝ} {Ω : Set Vec2}
    {w hu hv : ℝ → Vec2 → ℝ} (hT : 0 < T_final) (hΩ : IsOpen Ω)
    (hw : ContDiffOn ℝ 1 (Function.uncurry w) (Set.Icc 0 T_final ×ˢ Ω))
    (hhu : ContDiffOn ℝ 1 (Function.uncurry hu) (Set.Icc 0 T_final ×ˢ Ω))
    (hhv : ContDiffOn ℝ 1 (Function.uncurry hv) (Set.Icc 0 T_final ×ˢ Ω))
    (hpde : ∀ t ∈ Set.Icc 0 T_final, ∀ x ∈ Ω,
      partialT w t x + partialX (hu t) x + partialY (hv t) x = 0) :
    IsWeakMassConservation T_final Ω w hu hv := by
  intro φ hφ hsupp hsub
  let S : Set (ℝ × Vec2) := Set.Icc 0 T_final ×ˢ Ω
  let U : Set (ℝ × Vec2) := Set.Ioo 0 T_final ×ˢ Ω
  have hU_open : IsOpen U := isOpen_Ioo.prod hΩ
  have hU_sub : U ⊆ S := Set.prod_mono Set.Ioo_subset_Icc_self subset_rfl
  let Kx : Set Vec2 := Prod.snd '' tsupport (Function.uncurry φ)
  have hKx_compact : IsCompact Kx := hsupp.image continuous_snd
  have hKx_sub : Kx ⊆ Ω := by rintro _ ⟨p, hp, rfl⟩; exact (hsub hp).2
  have hφt_cd : ∀ t : ℝ, ContDiff ℝ 1 (φ t) := fun t ↦ hφ.comp (contDiff_const.prodMk contDiff_id)
  have hφt_tsupp : ∀ t : ℝ, tsupport (φ t) ⊆ Kx := fun t ↦
    closure_minimal (fun x hx ↦ ⟨(t, x), subset_tsupport _ hx, rfl⟩) hKx_compact.isClosed
  have hφt_supp : ∀ t : ℝ, HasCompactSupport (φ t) := fun t ↦
    HasCompactSupport.of_support_subset_isCompact hKx_compact fun x hx ↦
      hφt_tsupp t (subset_tsupport _ hx)
  have hφ_zero_off : ∀ t : ℝ, ∀ x ∉ Kx, φ t x = 0 := fun t x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφt_tsupp t hm)
  have hpT_φ_zero_off : ∀ t : ℝ, ∀ x ∉ Kx, partialT φ t x = 0 := fun t x hx ↦ by
    rw [partialT_eq_fderiv hφ t x,
      fderiv_of_notMem_tsupport ℝ fun hm ↦ hx ⟨(t, x), hm, rfl⟩]; simp
  have hspace_ibp : ∀ t ∈ Set.Ioo 0 T_final,
      ∫ x in Ω, (w t x * partialT φ t x + hu t x * partialX (φ t) x +
        hv t x * partialY (φ t) x) =
      ∫ x in Ω, (w t x * partialT φ t x + partialT w t x * φ t x) := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc 0 T_final := Set.Ioo_subset_Icc_self ht
    have hhu_t : ContDiffOn ℝ 1 (hu t) Ω :=
      hhu.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx ↦ ⟨ht_Icc, hx⟩
    have hhv_t : ContDiffOn ℝ 1 (hv t) Ω :=
      hhv.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx ↦ ⟨ht_Icc, hx⟩
    let ψ₁ : Vec2 → ℝ := fun y ↦ hu t y * φ t y
    let ψ₂ : Vec2 → ℝ := fun y ↦ hv t y * φ t y
    have hψ₁ := contDiff_mul_of_tsupport_subset hΩ hhu_t (hφt_cd t) ((hφt_tsupp t).trans hKx_sub)
    have hψ₂ := contDiff_mul_of_tsupport_subset hΩ hhv_t (hφt_cd t) ((hφt_tsupp t).trans hKx_sub)
    have hdiv0 : ∫ x in Ω, (partialX ψ₁ x + partialY ψ₂ x) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact integral_div2D_eq_zero_of_compactSupport hψ₁ (hφt_supp t).mul_left
          hψ₂ (hφt_supp t).mul_left
      · intro x hx
        have hxK : x ∉ Kx := fun hm ↦ hx (hKx_sub hm)
        change deriv _ 0 + deriv _ 0 = 0
        rw [coord_slice_deriv_eq_fderiv 0 (hψ₁.differentiable one_ne_zero x),
          coord_slice_deriv_eq_fderiv 1 (hψ₂.differentiable one_ne_zero x),
          fderiv_of_notMem_tsupport ℝ fun hm ↦ hxK (hφt_tsupp t (tsupport_mul_subset_right hm)),
          fderiv_of_notMem_tsupport ℝ fun hm ↦ hxK (hφt_tsupp t (tsupport_mul_subset_right hm))]
        simp
    have hcont_pφ : ∀ i : Fin 2, Continuous (fun x : Vec2 ↦
        deriv (fun s : ℝ ↦ φ t (x + s • EuclideanSpace.single i (1 : ℝ))) 0) := fun i ↦ by
      rw [funext fun x ↦ coord_slice_deriv_eq_fderiv i ((hφt_cd t).differentiable one_ne_zero x)]
      exact ((hφt_cd t).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcont_pq : ∀ {q : Vec2 → ℝ} (hq : ContDiffOn ℝ 1 q Ω) (i : Fin 2), ContinuousOn
        (fun x : Vec2 ↦ deriv (fun s : ℝ ↦ q (x + s • EuclideanSpace.single i (1 : ℝ))) 0) Ω :=
      fun {q} hq i ↦ ((hq.continuousOn_fderivWithin hΩ.uniqueDiffOn le_rfl).clm_apply
        (continuousOn_const (c := EuclideanSpace.single i (1 : ℝ)))).congr fun x hx ↦ by
          rw [coord_slice_deriv_eq_fderiv i
            ((hq.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)]
          simp only [fderivWithin_of_isOpen hΩ hx]
    have hint_on : ∀ {g₀ : Vec2 → ℝ}, ContinuousOn g₀ Ω → (∀ x ∈ Ω, x ∉ Kx → g₀ x = 0) →
        IntegrableOn g₀ Ω := fun {g₀} hg₀ hzero ↦
      ((hg₀.mono hKx_sub).integrableOn_compact hKx_compact).of_forall_sdiff_eq_zero
        hΩ.measurableSet fun x hx ↦ hzero x hx.1 hx.2
    have hcont_pTφ : Continuous (fun x : Vec2 ↦ partialT φ t x) := by
      rw [funext (partialT_eq_fderiv hφ t)]
      exact ((hφ.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk continuous_id)).clm_apply continuous_const
    have hint_w : IntegrableOn (fun x ↦ w t x * partialT φ t x) Ω :=
      hint_on ((hw.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨ht_Icc, hx⟩).mul hcont_pTφ.continuousOn) fun x _ hxK ↦ by
          simp [hpT_φ_zero_off t x hxK]
    have hint_flux : IntegrableOn
        (fun x ↦ hu t x * partialX (φ t) x + hv t x * partialY (φ t) x) Ω :=
      hint_on ((hhu_t.continuousOn.mul (hcont_pφ 0).continuousOn).add
        (hhv_t.continuousOn.mul (hcont_pφ 1).continuousOn)) fun x _ hxK ↦ by
        have hxnot : x ∉ tsupport (φ t) := fun hm ↦ hxK (hφt_tsupp t hm)
        change hu t x * deriv _ 0 + hv t x * deriv _ 0 = 0
        rw [coord_slice_deriv_eq_fderiv 0 ((hφt_cd t).differentiable one_ne_zero x),
          coord_slice_deriv_eq_fderiv 1 ((hφt_cd t).differentiable one_ne_zero x),
          fderiv_of_notMem_tsupport ℝ hxnot]; simp
    have hint_divu : IntegrableOn
        (fun x ↦ (partialX (hu t) x + partialY (hv t) x) * φ t x) Ω :=
      hint_on (((hcont_pq hhu_t 0).add (hcont_pq hhv_t 1)).mul
        (hφt_cd t).continuous.continuousOn) fun x _ hxK ↦ by simp [hφ_zero_off t x hxK]
    have hleib_eq : ∫ x in Ω, (partialX ψ₁ x + partialY ψ₂ x) =
        ∫ x in Ω, ((partialX (hu t) x + partialY (hv t) x) * φ t x +
          (hu t x * partialX (φ t) x + hv t x * partialY (φ t) x)) :=
      setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
        simp only [ψ₁, ψ₂]
        rw [partialX_mul (hasScalarPartialsAt2D_of_diffAt
              ((hhu_t.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero))
              (hasScalarPartialsAt2D_of_diffAt ((hφt_cd t).differentiable one_ne_zero x)),
          partialY_mul (hasScalarPartialsAt2D_of_diffAt
              ((hhv_t.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero))
              (hasScalarPartialsAt2D_of_diffAt ((hφt_cd t).differentiable one_ne_zero x))]
        ring
    rw [hleib_eq, integral_add hint_divu hint_flux] at hdiv0
    have hpde_int : ∫ x in Ω, (partialX (hu t) x + partialY (hv t) x) * φ t x =
        -∫ x in Ω, partialT w t x * φ t x := by
      rw [← integral_neg]
      exact setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
        have hp := hpde t ht_Icc x hx
        rw [show partialX (hu t) x + partialY (hv t) x = -partialT w t x by linarith, neg_mul]
    have hint_pTw : IntegrableOn (fun x ↦ partialT w t x * φ t x) Ω :=
      hint_divu.neg.congr_fun (fun x hx ↦ by
        have hp := hpde t ht_Icc x hx
        simp only [Pi.neg_apply]
        rw [show partialT w t x = -(partialX (hu t) x + partialY (hv t) x) by linarith, neg_mul])
        hΩ.measurableSet
    have hflux_eq : ∫ x in Ω, (hu t x * partialX (φ t) x + hv t x * partialY (φ t) x) =
        ∫ x in Ω, partialT w t x * φ t x := by linarith
    have hassoc : (fun x ↦ w t x * partialT φ t x + hu t x * partialX (φ t) x +
          hv t x * partialY (φ t) x) = fun x ↦ w t x * partialT φ t x +
          (hu t x * partialX (φ t) x + hv t x * partialY (φ t) x) :=
      funext fun _ ↦ add_assoc _ _ _
    rw [hassoc, integral_add hint_w hint_flux, hflux_eq, ← integral_add hint_w hint_pTw]
  rw [integral_Icc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hspace_ibp]
  let dtw : ℝ × Vec2 → ℝ := fun p ↦ fderivWithin ℝ (Function.uncurry w) S p (1, 0)
  have hdtw_cont : ContinuousOn dtw S :=
    (hw.continuousOn_fderivWithin ((uniqueDiffOn_Icc hT).prod hΩ.uniqueDiffOn) le_rfl).clm_apply
      continuousOn_const
  have hdtw_eq : ∀ t ∈ Set.Ioo 0 T_final, ∀ x ∈ Ω, dtw (t, x) = partialT w t x := by
    intro t ht x hx
    have hpU : (t, x) ∈ U := ⟨ht, hx⟩
    have hda : DifferentiableAt ℝ (Function.uncurry w) (t, x) :=
      ((hw.mono hU_sub).contDiffAt (hU_open.mem_nhds hpU)).differentiableAt one_ne_zero
    have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hder : deriv (fun s : ℝ ↦ w s x) t = fderiv ℝ (Function.uncurry w) (t, x) (1, 0) := by
      simpa [Function.comp_def] using (HasFDerivAt.comp_hasDerivAt t hda.hasFDerivAt h1).deriv
    rw [partialT_def, hder]
    change fderivWithin ℝ (Function.uncurry w) S (t, x) (1, 0) = _
    rw [fderivWithin_eq_fderiv (((uniqueDiffOn_Icc hT).prod hΩ.uniqueDiffOn) (t, x) (hU_sub hpU))
      hda]
  have hrewrite_dtw : ∫ t in Set.Ioo 0 T_final,
        ∫ x in Ω, (w t x * partialT φ t x + partialT w t x * φ t x) =
      ∫ t in Set.Ioo 0 T_final, ∫ x in Ω, (w t x * partialT φ t x + dtw (t, x) * φ t x) :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by rw [hdtw_eq t ht x hx]
  rw [hrewrite_dtw]
  let G : ℝ × Vec2 → ℝ := fun p ↦ w p.1 p.2 * partialT φ p.1 p.2 + dtw p * φ p.1 p.2
  have hG_cont : ContinuousOn G S := by
    have hc_pTφ : Continuous (fun p : ℝ × Vec2 ↦ partialT φ p.1 p.2) := by
      rw [funext fun p : ℝ × Vec2 ↦ partialT_eq_fderiv hφ p.1 p.2]
      exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hw.continuousOn.mul hc_pTφ.continuousOn).add (hdtw_cont.mul hφ.continuous.continuousOn)
  have hG_int_prod : Integrable G
      ((volume.restrict (Set.Ioo 0 T_final)).prod (volume.restrict Ω)) := by
    have hG_S : IntegrableOn G S :=
      ((hG_cont.mono (Set.prod_mono subset_rfl hKx_sub)).integrableOn_compact
        (isCompact_Icc.prod hKx_compact)).of_forall_sdiff_eq_zero
        (measurableSet_Icc.prod hΩ.measurableSet) fun p hp ↦ by
          have hpK : p.2 ∉ Kx := fun hm ↦ hp.2 ⟨hp.1.1, hm⟩
          simp [G, hφ_zero_off p.1 p.2 hpK, hpT_φ_zero_off p.1 p.2 hpK]
    rw [Measure.prod_restrict]; exact hG_S.mono_set hU_sub
  change (∫ t in Set.Ioo 0 T_final, ∫ x in Ω, G (t, x)) + ∫ x in Ω, w 0 x * φ 0 x = 0
  rw [integral_integral_swap hG_int_prod]
  have htime_ftc : ∀ x ∈ Ω, ∫ t in Set.Ioo 0 T_final, G (t, x) = -(w 0 x * φ 0 x) := by
    intro x hx
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
    have hcont_slice : ContinuousOn (fun t ↦ w t x * φ t x) (Set.Icc 0 T_final) :=
      (hw.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, hx⟩).mul
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hcont_Gslice : ContinuousOn (fun t ↦ G (t, x)) (Set.Icc 0 T_final) :=
      hG_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, hx⟩
    have hder_slice : ∀ t ∈ Set.Ioo 0 T_final,
        HasDerivAt (fun s ↦ w s x * φ s x) (G (t, x)) t := by
      intro t ht
      have hpU : (t, x) ∈ U := ⟨ht, hx⟩
      have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have hdw : HasDerivAt (fun s ↦ w s x) (partialT w t x) t := by
        have hc : HasDerivAt (fun s : ℝ ↦ w s x)
            (fderiv ℝ (Function.uncurry w) (t, x) (1, 0)) t := by
          simpa [Function.comp_def] using
            (((hw.mono hU_sub).contDiffAt (hU_open.mem_nhds hpU)).differentiableAt
              one_ne_zero |>.hasFDerivAt).comp_hasDerivAt t h1
        rw [partialT_def, hc.deriv]; exact hc
      have hdφ : HasDerivAt (fun s ↦ φ s x) (partialT φ t x) t := by
        have hc : HasDerivAt (fun s : ℝ ↦ φ s x)
            (fderiv ℝ (Function.uncurry φ) (t, x) (1, 0)) t := by
          simpa [Function.comp_def] using
            ((hφ.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t h1
        rw [partialT_def, hc.deriv]; exact hc
      exact (hdw.fun_mul hdφ).congr_deriv (by simp [G, hdtw_eq t ht x hx, add_comm])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcont_slice hder_slice
      (hcont_Gslice.intervalIntegrable_of_Icc hT.le)]
    have hT_zero : φ T_final x = 0 :=
      image_eq_zero_of_notMem_tsupport (f := Function.uncurry φ) (x := (T_final, x)) fun hm ↦
        lt_irrefl T_final (hsub hm).1
    simp [hT_zero]
  rw [setIntegral_congr_fun hΩ.measurableSet htime_ftc, integral_neg, neg_add_cancel]

/-- Classical solutions `(h, u, v)` of `SatisfiesSaintVenantConservative` on `[0, T_final] × Ω`
with $C^1$ fields and time-independent $C^1$ bottom topography `B` satisfy weak mass conservation
for `(w, hu, hv) = (h + B, h u, h v)`. -/
theorem isWeakMassConservation_of_saintVenantConservative {g T_final : ℝ} {Ω : Set Vec2}
    {B : Vec2 → ℝ} {h u v : ℝ → Vec2 → ℝ} (hT : 0 < T_final) (hΩ : IsOpen Ω)
    (hB : ContDiffOn ℝ 1 B Ω)
    (hh : ContDiffOn ℝ 1 (Function.uncurry h) (Set.Icc 0 T_final ×ˢ Ω))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Icc 0 T_final ×ˢ Ω))
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (Set.Icc 0 T_final ×ˢ Ω))
    (hsol : SatisfiesSaintVenantConservative g (Set.Icc 0 T_final) Ω B h u v) :
    IsWeakMassConservation T_final Ω (fun t x ↦ h t x + B x)
      (fun t x ↦ h t x * u t x) (fun t x ↦ h t x * v t x) := by
  refine isWeakMassConservation_of_classical hT hΩ
    (hh.add (hB.comp contDiffOn_snd fun _ hp ↦ hp.2)) (hh.mul hu) (hh.mul hv) fun t ht x hx ↦ ?_
  obtain ⟨_, hh_reg, _, _, hmass, _, _⟩ :=
    (satisfiesSaintVenantConservative_iff g (Set.Icc 0 T_final) Ω B h u v).mp hsol t ht x hx
  have hh_t : DifferentiableAt ℝ (fun s ↦ h s x) t :=
    ((hasSpaceTimePartialsAt_iff h t x).mp hh_reg).1
  rwa [partialT_add hh_t (differentiableAt_const (B x)), partialT_timeIndep, add_zero]

/-- Non-tautology witness for weak mass conservation: a piecewise-constant profile jumping at
`t = 0` from `w(0, x) = c₀` to `w(t, x) = c₁` for `t ≠ 0` with `c₀ ≠ c₁` and zero discharges fails
`IsWeakMassConservation` on every nonempty open domain `Ω` and positive horizon `T_final > 0`. -/
theorem not_isWeakMassConservation_const_mismatch {T_final : ℝ} {Ω : Set Vec2}
    (hT : 0 < T_final) (hΩ : IsOpen Ω) (hne_Ω : Ω.Nonempty) {c₀ c₁ : ℝ} (hne : c₀ ≠ c₁) :
    ¬ IsWeakMassConservation T_final Ω (fun t _ ↦ if t = 0 then c₀ else c₁)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  intro hweak
  obtain ⟨x₀, hx₀⟩ := hne_Ω
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx₀)
  let r : ℝ := ε / 3
  have hr : 0 < r := by positivity
  have hball_sub : Metric.closedBall x₀ (2 * r) ⊆ Ω :=
    (Metric.closedBall_subset_closedBall (by dsimp [r]; linarith)).trans hball
  let τ : ℝ := T_final / 3
  have hτ : 0 < τ := by positivity
  let bx : ContDiffBump x₀ := ⟨r, 2 * r, hr, by linarith⟩
  let bt : ContDiffBump (0 : ℝ) := ⟨τ, 2 * τ, hτ, by linarith⟩
  let φ : ℝ → Vec2 → ℝ := fun t x ↦ bt t * bx x
  have hφ : ContDiff ℝ 1 (Function.uncurry φ) :=
    ((bt.contDiff : ContDiff ℝ 1 (bt : ℝ → ℝ)).comp contDiff_fst).mul
      ((bx.contDiff : ContDiff ℝ 1 (bx : Vec2 → ℝ)).comp contDiff_snd)
  have hsupp : HasCompactSupport (Function.uncurry φ) :=
    HasCompactSupport.of_support_subset_isCompact (bt.hasCompactSupport.prod bx.hasCompactSupport)
      fun p hp ↦ ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
        subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  have hsub : tsupport (Function.uncurry φ) ⊆ Set.Iio T_final ×ˢ Ω := by
    have hclosed : IsClosed (Metric.closedBall (0 : ℝ) (2 * τ) ×ˢ
        Metric.closedBall x₀ (2 * r)) :=
      Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
    refine (closure_minimal ?_ hclosed).trans (Set.prod_mono ?_ hball_sub)
    · intro p hp
      have ht_mem : p.1 ∈ tsupport bt := subset_tsupport _ (left_ne_zero_of_mul hp)
      have hx_mem : p.2 ∈ tsupport bx := subset_tsupport _ (right_ne_zero_of_mul hp)
      rw [bt.tsupport_eq] at ht_mem; rw [bx.tsupport_eq] at hx_mem; exact ⟨ht_mem, hx_mem⟩
    · intro t ht
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
      exact lt_of_le_of_lt ((le_abs_self t).trans ht) (by dsimp [τ]; linarith)
  have hconst_weak := isWeakMassConservation_of_classical (w := fun _ _ ↦ c₁)
    (hu := fun _ _ ↦ 0) (hv := fun _ _ ↦ 0) hT hΩ contDiffOn_const contDiffOn_const
    contDiffOn_const fun _ _ _ _ ↦ by simp
  have hw1 := hweak φ hφ hsupp hsub
  have hw2 := hconst_weak φ hφ hsupp hsub
  have hevol_eq :
      (∫ t in Set.Icc 0 T_final, ∫ x in Ω,
        ((if t = 0 then c₀ else c₁) * partialT φ t x + 0 * partialX (φ t) x +
          0 * partialY (φ t) x)) =
      ∫ t in Set.Icc 0 T_final, ∫ x in Ω,
        (c₁ * partialT φ t x + 0 * partialX (φ t) x + 0 * partialY (φ t) x) := by
    rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp [ht.1.ne']
  rw [hevol_eq] at hw1
  have hbt0 : bt 0 = 1 := bt.one_of_mem_closedBall (Metric.mem_closedBall_self hτ.le)
  have hφ0 : ∀ x, φ 0 x = bx x := fun x ↦ by simp [φ, hbt0]
  simp only [↓reduceIte, hφ0, integral_const_mul] at hw1
  simp only [hφ0, integral_const_mul] at hw2
  have hdiff : (c₀ - c₁) * ∫ x in Ω, bx x = 0 := by linarith
  have hbx_int_eq : ∫ x in Ω, bx x = ∫ x : Vec2, bx x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (by
        rw [bx.tsupport_eq] at hm; exact hball_sub hm)
  rw [hbx_int_eq] at hdiff
  exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right bx.integral_pos.ne'))

/-- Whole-plane specialization of `not_isWeakMassConservation_const_mismatch`. -/
theorem not_isWeakMassConservation_univ_const_mismatch {T_final : ℝ} (hT : 0 < T_final)
    {c₀ c₁ : ℝ} (hne : c₀ ≠ c₁) :
    ¬ IsWeakMassConservation T_final Set.univ (fun t _ ↦ if t = 0 then c₀ else c₁)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  not_isWeakMassConservation_const_mismatch hT isOpen_univ Set.univ_nonempty hne

/-! ### 2. Manning Bottom Friction Extension and Mechanical Energy Dissipation -/

/-- Planar Manning bottom-friction momentum source
`(-g n_b² u √(u² + v²) / h^{1/3}, -g n_b² v √(u² + v²) / h^{1/3})`. -/
noncomputable def manningFrictionSource (g n_b h u v : ℝ) : Vec2 :=
  vec2 (-g * n_b ^ 2 * u * Real.sqrt (u ^ 2 + v ^ 2) / h ^ ((1 : ℝ) / 3))
    (-g * n_b ^ 2 * v * Real.sqrt (u ^ 2 + v ^ 2) / h ^ ((1 : ℝ) / 3))

theorem manningFrictionSource_def (g n_b h u v : ℝ) :
    manningFrictionSource g n_b h u v =
      vec2 (-g * n_b ^ 2 * u * Real.sqrt (u ^ 2 + v ^ 2) / h ^ ((1 : ℝ) / 3))
        (-g * n_b ^ 2 * v * Real.sqrt (u ^ 2 + v ^ 2) / h ^ ((1 : ℝ) / 3)) := by rfl
@[simp, grind =] theorem manningFrictionSource_zero (g n_b h u v : ℝ) :
    manningFrictionSource g n_b h u v 0 =
      -g * n_b ^ 2 * u * Real.sqrt (u ^ 2 + v ^ 2) / h ^ ((1 : ℝ) / 3) := by rfl
@[simp, grind =] theorem manningFrictionSource_one (g n_b h u v : ℝ) :
    manningFrictionSource g n_b h u v 1 =
      -g * n_b ^ 2 * v * Real.sqrt (u ^ 2 + v ^ 2) / h ^ ((1 : ℝ) / 3) := by rfl
@[simp, grind =] theorem manningFrictionSource_coeff_zero (g h u v : ℝ) :
    manningFrictionSource g 0 h u v = 0 := by
  ext i; fin_cases i <;> simp [manningFrictionSource_def]
@[simp, grind =] theorem manningFrictionSource_velocity_zero (g n_b h : ℝ) :
    manningFrictionSource g n_b h 0 0 = 0 := by
  ext i; fin_cases i <;> simp [manningFrictionSource_def]

/-- Classical 2-D Saint-Venant shallow-water equations with Manning bottom-friction coefficient
`n_b` on strictly wet states (`0 < h`). -/
def SatisfiesSaintVenantManning (g n_b : ℝ) (I : Set ℝ) (Ω : Set Vec2) (B : Vec2 → ℝ)
    (h u v : ℝ → Vec2 → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    0 < h t x ∧ HasScalarPartialsAt2D B x ∧ HasSpaceTimePartialsAt h t x ∧
    HasSpaceTimePartialsAt u t x ∧ HasSpaceTimePartialsAt v t x ∧
    partialT h t x + partialX (fun y ↦ h t y * u t y) x +
      partialY (fun y ↦ h t y * v t y) x = 0 ∧
    partialT (fun s y ↦ h s y * u s y) t x +
      partialX (fun y ↦ h t y * (u t y) ^ 2 + g / 2 * (h t y) ^ 2) x +
      partialY (fun y ↦ h t y * u t y * v t y) x =
      -g * h t x * partialX B x + manningFrictionSource g n_b (h t x) (u t x) (v t x) 0 ∧
    partialT (fun s y ↦ h s y * v s y) t x + partialX (fun y ↦ h t y * u t y * v t y) x +
      partialY (fun y ↦ h t y * (v t y) ^ 2 + g / 2 * (h t y) ^ 2) x =
      -g * h t x * partialY B x + manningFrictionSource g n_b (h t x) (u t x) (v t x) 1

theorem satisfiesSaintVenantManning_def (g n_b : ℝ) (I : Set ℝ) (Ω : Set Vec2) (B : Vec2 → ℝ)
    (h u v : ℝ → Vec2 → ℝ) :
    SatisfiesSaintVenantManning g n_b I Ω B h u v =
      (∀ t ∈ I, ∀ x ∈ Ω, 0 < h t x ∧ HasScalarPartialsAt2D B x ∧ HasSpaceTimePartialsAt h t x ∧
        HasSpaceTimePartialsAt u t x ∧ HasSpaceTimePartialsAt v t x ∧
        partialT h t x + partialX (fun y ↦ h t y * u t y) x +
          partialY (fun y ↦ h t y * v t y) x = 0 ∧
        partialT (fun s y ↦ h s y * u s y) t x +
          partialX (fun y ↦ h t y * (u t y) ^ 2 + g / 2 * (h t y) ^ 2) x +
          partialY (fun y ↦ h t y * u t y * v t y) x =
          -g * h t x * partialX B x + manningFrictionSource g n_b (h t x) (u t x) (v t x) 0 ∧
        partialT (fun s y ↦ h s y * v s y) t x + partialX (fun y ↦ h t y * u t y * v t y) x +
          partialY (fun y ↦ h t y * (v t y) ^ 2 + g / 2 * (h t y) ^ 2) x =
          -g * h t x * partialY B x +
            manningFrictionSource g n_b (h t x) (u t x) (v t x) 1) := by rfl

theorem satisfiesSaintVenantManning_iff (g n_b : ℝ) (I : Set ℝ) (Ω : Set Vec2) (B : Vec2 → ℝ)
    (h u v : ℝ → Vec2 → ℝ) :
    SatisfiesSaintVenantManning g n_b I Ω B h u v ↔
      ∀ t ∈ I, ∀ x ∈ Ω, 0 < h t x ∧ HasScalarPartialsAt2D B x ∧ HasSpaceTimePartialsAt h t x ∧
        HasSpaceTimePartialsAt u t x ∧ HasSpaceTimePartialsAt v t x ∧
        partialT h t x + partialX (fun y ↦ h t y * u t y) x +
          partialY (fun y ↦ h t y * v t y) x = 0 ∧
        partialT (fun s y ↦ h s y * u s y) t x +
          partialX (fun y ↦ h t y * (u t y) ^ 2 + g / 2 * (h t y) ^ 2) x +
          partialY (fun y ↦ h t y * u t y * v t y) x =
          -g * h t x * partialX B x + manningFrictionSource g n_b (h t x) (u t x) (v t x) 0 ∧
        partialT (fun s y ↦ h s y * v s y) t x + partialX (fun y ↦ h t y * u t y * v t y) x +
          partialY (fun y ↦ h t y * (v t y) ^ 2 + g / 2 * (h t y) ^ 2) x =
          -g * h t x * partialY B x + manningFrictionSource g n_b (h t x) (u t x) (v t x) 1 :=
  by exact Iff.rfl

/-- Submerged lake-at-rest steady states `h(t, x) = w₀ - B(x) > 0` with `u = v = 0` satisfy the
Saint-Venant system with Manning bottom friction for every roughness coefficient `n_b`. -/
theorem satisfiesSaintVenantManning_lakeAtRest (g n_b w₀ : ℝ) (I : Set ℝ) (Ω : Set Vec2)
    {B : Vec2 → ℝ} (hB : ∀ x ∈ Ω, HasScalarPartialsAt2D B x) (hw₀ : ∀ x ∈ Ω, B x < w₀) :
    SatisfiesSaintVenantManning g n_b I Ω B (fun _ x ↦ w₀ - B x) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
  have hcons := (satisfiesSaintVenantConservative_iff g I Ω B (fun _ x ↦ w₀ - B x)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0)).mp (satisfiesSaintVenantConservative_lakeAtRest g w₀ I Ω hB)
  intro t ht x hx
  obtain ⟨hBx, hh_reg, hu_reg, hv_reg, hm0, hm1, hm2⟩ := hcons t ht x hx
  exact ⟨sub_pos.mpr (hw₀ x hx), hBx, hh_reg, hu_reg, hv_reg, hm0, by simpa using hm1,
    by simpa using hm2⟩

/-- Setting the Manning roughness coefficient `n_b = 0` reduces `SatisfiesSaintVenantManning` to
`SatisfiesSaintVenantConservative` on strictly wet states (`0 < h`). -/
theorem satisfiesSaintVenantManning_zero_iff (g : ℝ) (I : Set ℝ) (Ω : Set Vec2) (B : Vec2 → ℝ)
    (h u v : ℝ → Vec2 → ℝ) :
    SatisfiesSaintVenantManning g 0 I Ω B h u v ↔
      (∀ t ∈ I, ∀ x ∈ Ω, 0 < h t x) ∧ SatisfiesSaintVenantConservative g I Ω B h u v := by
  rw [satisfiesSaintVenantManning_iff, satisfiesSaintVenantConservative_iff]
  constructor
  · intro hm
    refine ⟨fun t ht x hx ↦ (hm t ht x hx).1, fun t ht x hx ↦ ?_⟩
    obtain ⟨_, hBx, hh_reg, hu_reg, hv_reg, e0, e1, e2⟩ := hm t ht x hx
    simp only [manningFrictionSource_coeff_zero, PiLp.zero_apply, add_zero] at e1 e2
    exact ⟨hBx, hh_reg, hu_reg, hv_reg, e0, e1, e2⟩
  · rintro ⟨hpos, hcons⟩ t ht x hx
    obtain ⟨hBx, hh_reg, hu_reg, hv_reg, e0, e1, e2⟩ := hcons t ht x hx
    exact ⟨hpos t ht x hx, hBx, hh_reg, hu_reg, hv_reg, e0,
      by simpa [manningFrictionSource_coeff_zero] using e1,
      by simpa [manningFrictionSource_coeff_zero] using e2⟩

/-- Shallow-water mechanical energy density
`η(g, B, h, u, v) = (1 / 2) h (u² + v²) + (1 / 2) g h² + g h B`. -/
noncomputable def sweMechanicalEnergy (g B h u v : ℝ) : ℝ :=
  (1 / 2) * h * (u ^ 2 + v ^ 2) + (1 / 2) * g * h ^ 2 + g * h * B

theorem sweMechanicalEnergy_def (g B h u v : ℝ) :
    sweMechanicalEnergy g B h u v =
      (1 / 2) * h * (u ^ 2 + v ^ 2) + (1 / 2) * g * h ^ 2 + g * h * B := by rfl

/-- Shallow-water planar mechanical energy flux vector `Q(g, B, h, u, v)` with components
`h u ((1 / 2) (u² + v²) + g (h + B))` and `h v ((1 / 2) (u² + v²) + g (h + B))`. -/
noncomputable def sweMechanicalEnergyFlux (g B h u v : ℝ) : Vec2 :=
  vec2 (h * u * ((1 / 2) * (u ^ 2 + v ^ 2) + g * (h + B)))
    (h * v * ((1 / 2) * (u ^ 2 + v ^ 2) + g * (h + B)))

theorem sweMechanicalEnergyFlux_def (g B h u v : ℝ) :
    sweMechanicalEnergyFlux g B h u v =
      vec2 (h * u * ((1 / 2) * (u ^ 2 + v ^ 2) + g * (h + B)))
        (h * v * ((1 / 2) * (u ^ 2 + v ^ 2) + g * (h + B))) := by rfl
@[simp, grind =] theorem sweMechanicalEnergyFlux_zero (g B h u v : ℝ) :
    sweMechanicalEnergyFlux g B h u v 0 =
      h * u * ((1 / 2) * (u ^ 2 + v ^ 2) + g * (h + B)) := by rfl
@[simp, grind =] theorem sweMechanicalEnergyFlux_one (g B h u v : ℝ) :
    sweMechanicalEnergyFlux g B h u v 1 =
      h * v * ((1 / 2) * (u ^ 2 + v ^ 2) + g * (h + B)) := by rfl

private lemma mechanicalEnergy_lhs_expand {g : ℝ} {B : Vec2 → ℝ} {h u v : ℝ → Vec2 → ℝ}
    {t : ℝ} {x : Vec2} (hBx : HasScalarPartialsAt2D B x)
    (hh_reg : HasSpaceTimePartialsAt h t x) (hu_reg : HasSpaceTimePartialsAt u t x)
    (hv_reg : HasSpaceTimePartialsAt v t x) :
    partialT (fun s y ↦ sweMechanicalEnergy g (B y) (h s y) (u s y) (v s y)) t x +
      partialX (fun y ↦ sweMechanicalEnergyFlux g (B y) (h t y) (u t y) (v t y) 0) x +
      partialY (fun y ↦ sweMechanicalEnergyFlux g (B y) (h t y) (u t y) (v t y) 1) x =
      (g * (h t x + B x) - 1 / 2 * ((u t x) ^ 2 + (v t x) ^ 2)) *
        (partialT h t x + partialX (fun y ↦ h t y * u t y) x +
          partialY (fun y ↦ h t y * v t y) x) +
      u t x *
        (partialT (fun s y ↦ h s y * u s y) t x +
          partialX (fun y ↦ h t y * (u t y) ^ 2 + g / 2 * (h t y) ^ 2) x +
          partialY (fun y ↦ h t y * u t y * v t y) x + g * h t x * partialX B x) +
      v t x *
        (partialT (fun s y ↦ h s y * v s y) t x +
          partialX (fun y ↦ h t y * u t y * v t y) x +
          partialY (fun y ↦ h t y * (v t y) ^ 2 + g / 2 * (h t y) ^ 2) x +
          g * h t x * partialY B x) := by
  rw [hasSpaceTimePartialsAt_iff] at hh_reg hu_reg hv_reg
  have huv2_t : DifferentiableAt ℝ (fun s ↦ (u s x) ^ 2 + (v s x) ^ 2) t :=
    (hu_reg.1.pow 2).add (hv_reg.1.pow 2)
  have hkin_t : DifferentiableAt ℝ (fun s ↦ 1 / 2 * h s x * ((u s x) ^ 2 + (v s x) ^ 2)) t :=
    (hh_reg.1.const_mul (1 / 2)).mul huv2_t
  have hpot1_t : DifferentiableAt ℝ (fun s ↦ 1 / 2 * g * (h s x) ^ 2) t :=
    (hh_reg.1.pow 2).const_mul (1 / 2 * g)
  have hpot2_t : DifferentiableAt ℝ (fun s ↦ g * h s x * B x) t :=
    (hh_reg.1.const_mul g).mul_const (B x)
  have heta_t : partialT (fun s y ↦ sweMechanicalEnergy g (B y) (h s y) (u s y) (v s y)) t x =
      1 / 2 * partialT h t x * ((u t x) ^ 2 + (v t x) ^ 2) +
        h t x * (u t x * partialT u t x + v t x * partialT v t x) +
        g * h t x * partialT h t x + g * partialT h t x * B x := by
    simp only [sweMechanicalEnergy_def]
    rw [partialT_add (hkin_t.add hpot1_t) hpot2_t, partialT_add hkin_t hpot1_t,
      partialT_mul (hh_reg.1.const_mul (1 / 2)) huv2_t, partialT_smul (1 / 2) hh_reg.1,
      partialT_add (hu_reg.1.pow 2) (hv_reg.1.pow 2), partialT_sq hu_reg.1, partialT_sq hv_reg.1,
      partialT_smul (1 / 2 * g) (hh_reg.1.pow 2), partialT_sq hh_reg.1,
      partialT_mul (hh_reg.1.const_mul g) (differentiableAt_const (B x)),
      partialT_smul g hh_reg.1, partialT_timeIndep]; ring
  have hhx := hh_reg.2; have hux := hu_reg.2; have hvx := hv_reg.2
  have huv2_x := hasScalarPartialsAt2D_add (hasScalarPartialsAt2D_sq hux)
    (hasScalarPartialsAt2D_sq hvx)
  have hhead_x := hasScalarPartialsAt2D_add (hasScalarPartialsAt2D_smul (1 / 2) huv2_x)
    (hasScalarPartialsAt2D_smul g (hasScalarPartialsAt2D_add hhx hBx))
  have hQx : partialX (fun y ↦ sweMechanicalEnergyFlux g (B y) (h t y) (u t y) (v t y) 0) x =
      (partialX (h t) x * u t x + h t x * partialX (u t) x) *
        (1 / 2 * ((u t x) ^ 2 + (v t x) ^ 2) + g * (h t x + B x)) +
      h t x * u t x * (1 / 2 * (2 * u t x * partialX (u t) x + 2 * v t x * partialX (v t) x) +
        g * (partialX (h t) x + partialX B x)) := by
    simp only [sweMechanicalEnergyFlux_zero]
    rw [partialX_mul (hasScalarPartialsAt2D_mul hhx hux) hhead_x, partialX_mul hhx hux,
      partialX_add (hasScalarPartialsAt2D_smul (1 / 2) huv2_x)
        (hasScalarPartialsAt2D_smul g (hasScalarPartialsAt2D_add hhx hBx)),
      partialX_smul (1 / 2) huv2_x,
      partialX_add (hasScalarPartialsAt2D_sq hux) (hasScalarPartialsAt2D_sq hvx),
      partialX_sq hux, partialX_sq hvx,
      partialX_smul g (hasScalarPartialsAt2D_add hhx hBx), partialX_add hhx hBx]
  have hQy : partialY (fun y ↦ sweMechanicalEnergyFlux g (B y) (h t y) (u t y) (v t y) 1) x =
      (partialY (h t) x * v t x + h t x * partialY (v t) x) *
        (1 / 2 * ((u t x) ^ 2 + (v t x) ^ 2) + g * (h t x + B x)) +
      h t x * v t x * (1 / 2 * (2 * u t x * partialY (u t) x + 2 * v t x * partialY (v t) x) +
        g * (partialY (h t) x + partialY B x)) := by
    simp only [sweMechanicalEnergyFlux_one]
    rw [partialY_mul (hasScalarPartialsAt2D_mul hhx hvx) hhead_x, partialY_mul hhx hvx,
      partialY_add (hasScalarPartialsAt2D_smul (1 / 2) huv2_x)
        (hasScalarPartialsAt2D_smul g (hasScalarPartialsAt2D_add hhx hBx)),
      partialY_smul (1 / 2) huv2_x,
      partialY_add (hasScalarPartialsAt2D_sq hux) (hasScalarPartialsAt2D_sq hvx),
      partialY_sq hux, partialY_sq hvx,
      partialY_smul g (hasScalarPartialsAt2D_add hhx hBx), partialY_add hhx hBx]
  have hfx1 : partialX (fun y ↦ h t y * (u t y) ^ 2 + g / 2 * (h t y) ^ 2) x =
      partialX (h t) x * (u t x) ^ 2 + h t x * (2 * u t x * partialX (u t) x) +
        g / 2 * (2 * h t x * partialX (h t) x) := by
    rw [partialX_add (hasScalarPartialsAt2D_mul hhx (hasScalarPartialsAt2D_sq hux))
        (hasScalarPartialsAt2D_smul (g / 2) (hasScalarPartialsAt2D_sq hhx)),
      partialX_mul hhx (hasScalarPartialsAt2D_sq hux), partialX_sq hux,
      partialX_smul (g / 2) (hasScalarPartialsAt2D_sq hhx), partialX_sq hhx]
  have hgy2 : partialY (fun y ↦ h t y * (v t y) ^ 2 + g / 2 * (h t y) ^ 2) x =
      partialY (h t) x * (v t x) ^ 2 + h t x * (2 * v t x * partialY (v t) x) +
        g / 2 * (2 * h t x * partialY (h t) x) := by
    rw [partialY_add (hasScalarPartialsAt2D_mul hhx (hasScalarPartialsAt2D_sq hvx))
        (hasScalarPartialsAt2D_smul (g / 2) (hasScalarPartialsAt2D_sq hhx)),
      partialY_mul hhx (hasScalarPartialsAt2D_sq hvx), partialY_sq hvx,
      partialY_smul (g / 2) (hasScalarPartialsAt2D_sq hhx), partialY_sq hhx]
  rw [heta_t, hQx, hQy, partialX_mul (hasScalarPartialsAt2D_mul hhx hux) hvx,
    partialY_mul (hasScalarPartialsAt2D_mul hhx hux) hvx, partialX_mul hhx hux,
    partialY_mul hhx hux, partialY_mul hhx hvx, partialT_mul hh_reg.1 hu_reg.1,
    partialT_mul hh_reg.1 hv_reg.1, hfx1, hgy2]
  ring

/-- Exact mechanical energy balance for classical solutions of `SatisfiesSaintVenantManning`:
`∂_t η + ∂_x Q_x + ∂_y Q_y = -g n_b² (√(u² + v²))³ / h^{1/3}`. -/
theorem sweMechanicalEnergy_balance_of_manning {g n_b : ℝ} {I : Set ℝ} {Ω : Set Vec2}
    {B : Vec2 → ℝ} {h u v : ℝ → Vec2 → ℝ}
    (hm : SatisfiesSaintVenantManning g n_b I Ω B h u v)
    {t : ℝ} (ht : t ∈ I) {x : Vec2} (hx : x ∈ Ω) :
    partialT (fun s y ↦ sweMechanicalEnergy g (B y) (h s y) (u s y) (v s y)) t x +
      partialX (fun y ↦ sweMechanicalEnergyFlux g (B y) (h t y) (u t y) (v t y) 0) x +
      partialY (fun y ↦ sweMechanicalEnergyFlux g (B y) (h t y) (u t y) (v t y) 1) x =
      -g * n_b ^ 2 * (Real.sqrt ((u t x) ^ 2 + (v t x) ^ 2)) ^ 3 /
        (h t x) ^ ((1 : ℝ) / 3) := by
  obtain ⟨_, hBx, hh_reg, hu_reg, hv_reg, e0, e1, e2⟩ := hm t ht x hx
  rw [mechanicalEnergy_lhs_expand hBx hh_reg hu_reg hv_reg, e0]
  have he1 : partialT (fun s y ↦ h s y * u s y) t x +
      partialX (fun y ↦ h t y * (u t y) ^ 2 + g / 2 * (h t y) ^ 2) x +
      partialY (fun y ↦ h t y * u t y * v t y) x + g * h t x * partialX B x =
      manningFrictionSource g n_b (h t x) (u t x) (v t x) 0 := by linarith
  have he2 : partialT (fun s y ↦ h s y * v s y) t x +
      partialX (fun y ↦ h t y * u t y * v t y) x +
      partialY (fun y ↦ h t y * (v t y) ^ 2 + g / 2 * (h t y) ^ 2) x + g * h t x * partialY B x =
      manningFrictionSource g n_b (h t x) (u t x) (v t x) 1 := by linarith
  rw [he1, he2, manningFrictionSource_zero, manningFrictionSource_one]
  have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (u t x)) (sq_nonneg (v t x)))
  have hcube : (Real.sqrt ((u t x) ^ 2 + (v t x) ^ 2)) ^ 3 =
      ((u t x) ^ 2 + (v t x) ^ 2) * Real.sqrt ((u t x) ^ 2 + (v t x) ^ 2) := by
    linear_combination Real.sqrt ((u t x) ^ 2 + (v t x) ^ 2) * hsq
  rw [hcube]; ring

/-- Mechanical energy dissipation inequality: for nonnegative gravity `0 ≤ g`, every classical
solution of `SatisfiesSaintVenantManning` satisfies `∂_t η + ∂_x Q_x + ∂_y Q_y ≤ 0`. -/
theorem sweMechanicalEnergy_dissipation_nonpos_of_manning {g n_b : ℝ} {I : Set ℝ} {Ω : Set Vec2}
    {B : Vec2 → ℝ} {h u v : ℝ → Vec2 → ℝ} (hg : 0 ≤ g)
    (hm : SatisfiesSaintVenantManning g n_b I Ω B h u v)
    {t : ℝ} (ht : t ∈ I) {x : Vec2} (hx : x ∈ Ω) :
    partialT (fun s y ↦ sweMechanicalEnergy g (B y) (h s y) (u s y) (v s y)) t x +
      partialX (fun y ↦ sweMechanicalEnergyFlux g (B y) (h t y) (u t y) (v t y) 0) x +
      partialY (fun y ↦ sweMechanicalEnergyFlux g (B y) (h t y) (u t y) (v t y) 1) x ≤ 0 := by
  rw [sweMechanicalEnergy_balance_of_manning hm ht hx]
  have hquot_nonneg : 0 ≤ g * n_b ^ 2 * (Real.sqrt ((u t x) ^ 2 + (v t x) ^ 2)) ^ 3 /
      (h t x) ^ ((1 : ℝ) / 3) :=
    div_nonneg (mul_nonneg (mul_nonneg hg (sq_nonneg n_b)) (pow_nonneg (Real.sqrt_nonneg _) 3))
      (Real.rpow_pos_of_pos (hm t ht x hx).1 ((1 : ℝ) / 3)).le
  rw [show -g * n_b ^ 2 * (Real.sqrt ((u t x) ^ 2 + (v t x) ^ 2)) ^ 3 /
      (h t x) ^ ((1 : ℝ) / 3) = -(g * n_b ^ 2 * (Real.sqrt ((u t x) ^ 2 + (v t x) ^ 2)) ^ 3 /
      (h t x) ^ ((1 : ℝ) / 3)) by ring]
  linarith

/-- Exact mechanical energy conservation `∂_t η + ∂_x Q_x + ∂_y Q_y = 0` for frictionless
classical solutions of `SatisfiesSaintVenantConservative`. -/
theorem sweMechanicalEnergy_conservation_of_conservative {g : ℝ} {I : Set ℝ} {Ω : Set Vec2}
    {B : Vec2 → ℝ} {h u v : ℝ → Vec2 → ℝ}
    (hc : SatisfiesSaintVenantConservative g I Ω B h u v)
    {t : ℝ} (ht : t ∈ I) {x : Vec2} (hx : x ∈ Ω) :
    partialT (fun s y ↦ sweMechanicalEnergy g (B y) (h s y) (u s y) (v s y)) t x +
      partialX (fun y ↦ sweMechanicalEnergyFlux g (B y) (h t y) (u t y) (v t y) 0) x +
      partialY (fun y ↦ sweMechanicalEnergyFlux g (B y) (h t y) (u t y) (v t y) 1) x = 0 := by
  obtain ⟨hBx, hh_reg, hu_reg, hv_reg, e0, e1, e2⟩ :=
    (satisfiesSaintVenantConservative_iff g I Ω B h u v).mp hc t ht x hx
  rw [mechanicalEnergy_lhs_expand hBx hh_reg hu_reg hv_reg, e0]
  have he1 : partialT (fun s y ↦ h s y * u s y) t x +
      partialX (fun y ↦ h t y * (u t y) ^ 2 + g / 2 * (h t y) ^ 2) x +
      partialY (fun y ↦ h t y * u t y * v t y) x + g * h t x * partialX B x = 0 := by linarith
  have he2 : partialT (fun s y ↦ h s y * v s y) t x +
      partialX (fun y ↦ h t y * u t y * v t y) x +
      partialY (fun y ↦ h t y * (v t y) ^ 2 + g / 2 * (h t y) ^ 2) x + g * h t x * partialY B x =
      0 := by linarith
  rw [he1, he2]; ring

end Papers.arxiv_2011_06143
