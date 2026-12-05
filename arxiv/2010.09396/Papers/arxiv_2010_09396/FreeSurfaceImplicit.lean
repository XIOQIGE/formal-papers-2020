module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iulian Martin, Ronald Quirchmayr,
   "Explicit and exact solutions concerning the Antarctic Circumpolar Current with variable
   density in spherical coordinates", arXiv:2010.09396 (v1), https://arxiv.org/abs/2010.09396,
   DOI: https://doi.org/10.1063/1.5120627. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2010_09396.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Implicit Free-Surface Existence for the Antarctic Circumpolar Current

Banach-space implicit function analysis for the dimensionless nonlinear free-surface operator
`freeSurfaceOp` on `C(ACCLat, ℝ)` around the undisturbed flat-surface state `(h ≡ 0, P₀)`,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2010_09396.freeSurfaceOp_zero_self`: the undisturbed state `(0, P₀)` solves
  `freeSurfaceOp ... ⟨0, zero_mem_freeSurfaceBall⟩ P₀ = 0`.
- `Papers.arxiv_2010_09396.freeSurfaceMultiplier_ne_zero_of_subcritical`: nonvanishing of the
  linearization multiplier `m(θ)` under the subcritical Froude condition
  `(w(R, θ) + Ω R sin θ)^2 < g R`.
- `Papers.arxiv_2010_09396.freeSurfaceLinDeriv_equiv`, `freeSurfaceLinDeriv_isInvertible`:
  realization of `freeSurfaceLinDeriv` as a linear topological homeomorphism
  `C(ACCLat, ℝ) ≃L[ℝ] C(ACCLat, ℝ)`.
- `Papers.arxiv_2010_09396.hasStrictFDerivAt_freeSurfaceOp`: strict Fréchet differentiability of
  any extension of `(P, h) ↦ freeSurfaceOp ... h P` around `(P₀, 0)`.
- `Papers.arxiv_2010_09396.exists_unique_implicit_freeSurface`: local existence, uniqueness,
  differentiability, and nontriviality of the implicit free-surface elevation `h = Φ(P)` in
  `freeSurfaceBall` for small perturbations `P` of `P₀`.

## Source correspondence

- `freeSurfaceOp_zero_self`: undisturbed flat-surface solution (`ACCdensity_final.tex`,
  Section 3.2, Eq. (3.36)).
- `freeSurfaceMultiplier_ne_zero_of_subcritical`, `freeSurfaceLinDeriv_equiv`,
  `freeSurfaceLinDeriv_isInvertible`: Fréchet derivative `D_h F(0, P₀)` and its invertibility on
  `C(I)` (`ACCdensity_final.tex`, Section 3.2, Eqs. (3.38)–(3.39)).
- `hasStrictFDerivAt_freeSurfaceOp`, `exists_unique_implicit_freeSurface`: local solvability and
  uniqueness via the Banach-space implicit function theorem (`ACCdensity_final.tex`, Section 3.2).
-/

public section

namespace Papers.arxiv_2010_09396

section UndisturbedState

/-- The undisturbed flat-surface elevation `h ≡ 0` paired with the dimensionless reference
surface pressure `P₀` satisfies `F(0, P₀) = 0`. -/
theorem freeSurfaceOp_zero_self (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (a b R : ℝ) (hP0 : ContinuousOn (surfacePressure0 g ρ ρθ Hr F H a b R) accLatSet)
    (hP : ∀ h ∈ freeSurfaceBall,
      Continuous fun θ : ACCLat ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + h θ) * R) θ.1) :
    freeSurfaceOp g ρ ρθ Hr F H a b R hP ⟨0, zero_mem_freeSurfaceBall⟩
      (nondimSurfacePressure0 g ρ ρθ Hr F H a b R hP0) = 0 := by
  ext θ
  simp [surfacePressure0_def]

/-- At zero surface elevation `h ≡ 0`, the free-surface equation `F(0, P) = 0` holds if and only
if `P = P₀`. -/
theorem freeSurfaceOp_zero_eq_zero_iff (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ) (H : ℝ → ℝ → ℝ)
    (a b R : ℝ) (hP0 : ContinuousOn (surfacePressure0 g ρ ρθ Hr F H a b R) accLatSet)
    (hP : ∀ h ∈ freeSurfaceBall,
      Continuous fun θ : ACCLat ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + h θ) * R) θ.1)
    (P : C(ACCLat, ℝ)) :
    freeSurfaceOp g ρ ρθ Hr F H a b R hP ⟨0, zero_mem_freeSurfaceBall⟩ P = 0 ↔
      P = nondimSurfacePressure0 g ρ ρθ Hr F H a b R hP0 := by
  constructor
  · intro h0
    ext θ
    have hθ : (freeSurfaceOp g ρ ρθ Hr F H a b R hP ⟨0, zero_mem_freeSurfaceBall⟩ P) θ = 0 := by
      simp [h0]
    simp only [freeSurfaceOp_apply, ContinuousMap.coe_zero, Pi.zero_apply, add_zero, one_mul,
      nondimSurfacePressure0_apply, surfacePressure0_def] at hθ ⊢
    linarith
  · rintro rfl
    exact freeSurfaceOp_zero_self g ρ ρθ Hr F H a b R hP0 hP

end UndisturbedState

section Linearization

/-- Under the physically subcritical Froude condition `(w(R, θ) + Ω R sin θ)^2 < g R` with
`ρ(R, θ) ≠ 0` and `P_a ≠ 0`, the multiplier `m(θ)` of `D_h F(0, P₀)` is nonzero. -/
theorem freeSurfaceMultiplier_ne_zero_of_subcritical (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ)
    (F : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (a b R θ : ℝ)
    (hPa : atmPressureRef g ρ ρθ Hr F H a b R ≠ 0) (hρ : ρ R θ ≠ 0)
    (hsub : (explicitAzimuthalVel Ω g ρ ρθ Hr F R θ + Ω * R * Real.sin θ) ^ 2 < g * R) :
    freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ ≠ 0 := by
  rw [freeSurfaceMultiplier_def]
  exact mul_ne_zero (div_ne_zero hρ hPa) (by linarith)

/-- When the multiplier `m(θ)` is continuous and nowhere vanishing on `accLatSet`, the linearized
operator `D_h F(0, P₀)` defines a continuous linear equivalence `C(ACCLat, ℝ) ≃L[ℝ] C(ACCLat, ℝ)`
whose inverse multiplies pointwise by `m(θ)⁻¹`. -/
noncomputable def freeSurfaceLinDeriv_equiv (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hm : ContinuousOn (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R) accLatSet)
    (hm_ne : ∀ θ ∈ accLatSet, freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ ≠ 0) :
    C(ACCLat, ℝ) ≃L[ℝ] C(ACCLat, ℝ) where
  toFun φ := ⟨fun θ ↦ freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ.1 * φ θ,
    (hm.comp_continuous continuous_subtype_val fun θ ↦ θ.2).mul φ.continuous⟩
  invFun ψ := ⟨fun θ ↦ (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ.1)⁻¹ * ψ θ,
    ((hm.comp_continuous continuous_subtype_val fun θ ↦ θ.2).inv₀
      fun θ ↦ hm_ne θ.1 θ.2).mul ψ.continuous⟩
  left_inv φ := by
    ext θ
    simp [inv_mul_cancel_left₀ (hm_ne θ.1 θ.2)]
  right_inv ψ := by
    ext θ
    simp [mul_inv_cancel_left₀ (hm_ne θ.1 θ.2)]
  map_add' φ ψ := by
    ext θ
    simp [mul_add]
  map_smul' c φ := by
    ext θ
    simp
    ring
  continuous_toFun := by
    let mC : C(ACCLat, ℝ) := ⟨fun θ ↦ freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ.1,
      hm.comp_continuous continuous_subtype_val fun θ ↦ θ.2⟩
    have hmul : Continuous fun φ : C(ACCLat, ℝ) ↦ mC * φ := continuous_const.mul continuous_id
    convert hmul using 1
  continuous_invFun := by
    let mInvC : C(ACCLat, ℝ) := ⟨fun θ ↦ (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ.1)⁻¹,
      (hm.comp_continuous continuous_subtype_val fun θ ↦ θ.2).inv₀ fun θ ↦ hm_ne θ.1 θ.2⟩
    have hmul : Continuous fun ψ : C(ACCLat, ℝ) ↦ mInvC * ψ := continuous_const.mul continuous_id
    convert hmul using 1

@[simp]
theorem freeSurfaceLinDeriv_equiv_apply (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hm : ContinuousOn (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R) accLatSet)
    (hm_ne : ∀ θ ∈ accLatSet, freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ ≠ 0)
    (φ : C(ACCLat, ℝ)) (θ : ACCLat) :
    freeSurfaceLinDeriv_equiv Ω g ρ ρθ Hr F H a b R hm hm_ne φ θ =
      freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ.1 * φ θ := by
  unfold freeSurfaceLinDeriv_equiv
  rfl

@[simp]
theorem freeSurfaceLinDeriv_equiv_symm_apply (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hm : ContinuousOn (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R) accLatSet)
    (hm_ne : ∀ θ ∈ accLatSet, freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ ≠ 0)
    (ψ : C(ACCLat, ℝ)) (θ : ACCLat) :
    (freeSurfaceLinDeriv_equiv Ω g ρ ρθ Hr F H a b R hm hm_ne).symm ψ θ =
      (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ.1)⁻¹ * ψ θ := by
  unfold freeSurfaceLinDeriv_equiv
  rfl

@[simp]
theorem coe_freeSurfaceLinDeriv_equiv (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hm : ContinuousOn (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R) accLatSet)
    (hm_ne : ∀ θ ∈ accLatSet, freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ ≠ 0) :
    (freeSurfaceLinDeriv_equiv Ω g ρ ρθ Hr F H a b R hm hm_ne :
      C(ACCLat, ℝ) →L[ℝ] C(ACCLat, ℝ)) =
      freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm := by
  ext φ θ
  simp

/-- Invertibility of the linearized operator `D_h F(0, P₀)` as a `ContinuousLinearMap`. -/
theorem freeSurfaceLinDeriv_isInvertible (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hm : ContinuousOn (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R) accLatSet)
    (hm_ne : ∀ θ ∈ accLatSet, freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ ≠ 0) :
    (freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm).IsInvertible := by
  rw [← coe_freeSurfaceLinDeriv_equiv Ω g ρ ρθ Hr F H a b R hm hm_ne]
  exact ContinuousLinearMap.isInvertible_equiv

end Linearization

section StrictDifferentiability

private theorem accLatSet_subset_Ioo_zero_pi : accLatSet ⊆ Set.Ioo 0 Real.pi := by
  intro θ hθ
  rw [accLatSet_def, Set.mem_Icc] at hθ
  have hpi := Real.pi_pos
  exact ⟨by linarith, by linarith⟩

private theorem radialBox_prod_accLatSet_subset {R δ : ℝ} (hδ0 : 0 < δ) (hδR : δ ≤ R / 4) :
    Set.Icc (R - δ) (R + δ) ×ˢ accLatSet ⊆
      Set.Ioo (R / 2) (3 * R / 2) ×ˢ Set.Ioo 0 Real.pi := by
  rintro ⟨r, θ⟩ ⟨hr, hθ⟩
  rw [Set.mem_Icc] at hr
  refine ⟨⟨?_, ?_⟩, accLatSet_subset_Ioo_zero_pi hθ⟩
  · linarith
  · linarith

private theorem exists_lipschitz_radialDeriv {p : ℝ → ℝ → ℝ} {R δ : ℝ}
    (hδ0 : 0 < δ) (hδR : δ ≤ R / 4)
    (hp_smooth : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ p q.1 q.2)
      (Set.Ioo (R / 2) (3 * R / 2) ×ˢ Set.Ioo 0 Real.pi)) :
    let pr : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (fun q' : ℝ × ℝ ↦ p q'.1 q'.2) q (1, 0)
    (∀ q ∈ Set.Ioo (R / 2) (3 * R / 2) ×ˢ Set.Ioo 0 Real.pi,
      HasDerivAt (fun t ↦ p t q.2) (pr q) q.1) ∧
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r ∈ Set.Icc (R - δ) (R + δ), ∀ θ ∈ accLatSet,
      |pr (r, θ) - pr (R, θ)| ≤ L * |r - R| := by
  intro pr
  let U : Set (ℝ × ℝ) := Set.Ioo (R / 2) (3 * R / 2) ×ˢ Set.Ioo 0 Real.pi
  let K : Set (ℝ × ℝ) := Set.Icc (R - δ) (R + δ) ×ˢ accLatSet
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hKU : K ⊆ U := radialBox_prod_accLatSet_subset hδ0 hδR
  have hpr_cd1 : ∀ q ∈ U, ContDiffAt ℝ 1 pr q := by
    intro q hq
    have hcd2 : ContDiffAt ℝ 2 (fun q' : ℝ × ℝ ↦ p q'.1 q'.2) q :=
      hp_smooth.contDiffAt (hU_open.mem_nhds hq)
    have hfderiv_cd1 : ContDiffAt ℝ 1 (fderiv ℝ fun q' : ℝ × ℝ ↦ p q'.1 q'.2) q :=
      hcd2.fderiv_right (by norm_num)
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp q hfderiv_cd1
  refine ⟨?_, ?_⟩
  · intro q hq
    have hdiff : DifferentiableAt ℝ (fun q' : ℝ × ℝ ↦ p q'.1 q'.2) q :=
      (hp_smooth.contDiffAt (hU_open.mem_nhds hq)).differentiableAt (by norm_num)
    have hline : HasFDerivAt (fun t : ℝ ↦ (t, q.2))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) q.1 :=
      (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1)
    have hcomp := hdiff.hasFDerivAt.comp q.1 hline
    exact hcomp.hasDerivAt
  · have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hK_convex : Convex ℝ K := (convex_Icc _ _).prod (convex_Icc _ _)
    have hfderiv_cont : ContinuousOn (fun q ↦ ‖fderiv ℝ pr q‖) K := fun q hq ↦
      (continuous_norm.continuousAt.comp
        ((hpr_cd1 q (hKU hq)).continuousAt_fderiv (by norm_num))).continuousWithinAt
    obtain ⟨C, hC⟩ := hK_compact.bddAbove_image hfderiv_cont
    refine ⟨max C 0, le_max_right C 0, fun r hr θ hθ ↦ ?_⟩
    have hq₁ : (R, θ) ∈ K := ⟨⟨by linarith, by linarith⟩, hθ⟩
    have hq₂ : (r, θ) ∈ K := ⟨hr, hθ⟩
    have hderivWithin : ∀ q ∈ K, HasFDerivWithinAt pr (fderiv ℝ pr q) K q := fun q hq ↦
      ((hpr_cd1 q (hKU hq)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    have hbound : ∀ q ∈ K, ‖fderiv ℝ pr q‖ ≤ max C 0 := fun q hq ↦
      (hC ⟨q, hq, rfl⟩).trans (le_max_left C 0)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hderivWithin hbound hK_convex hq₁ hq₂
    have hnorm_diff : ‖((r, θ) : ℝ × ℝ) - (R, θ)‖ = |r - R| := by
      simp [Prod.norm_def]
    simpa [Real.norm_eq_abs, hnorm_diff] using hmvt

private theorem radialDeriv_at_R_eq (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ) (hR : 0 < R) (hPa : atmPressureRef g ρ ρθ Hr F H a b R ≠ 0)
    (hp_smooth : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ explicitPressure g ρ ρθ Hr F H a b q.1 q.2)
      (Set.Ioo (R / 2) (3 * R / 2) ×ˢ Set.Ioo 0 Real.pi))
    (hp_deriv : ∀ θ ∈ accLatSet, HasDerivAt (fun r ↦ explicitPressure g ρ ρθ Hr F H a b r θ)
      (ρ R θ * (-g + (explicitAzimuthalVel Ω g ρ ρθ Hr F R θ + Ω * R * Real.sin θ) ^ 2 / R)) R)
    {θ : ℝ} (hθ : θ ∈ accLatSet) :
    (R / atmPressureRef g ρ ρθ Hr F H a b R) *
      fderiv ℝ (fun q : ℝ × ℝ ↦ explicitPressure g ρ ρθ Hr F H a b q.1 q.2) (R, θ) (1, 0) =
      freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ := by
  have hδ0 : (0 : ℝ) < R / 4 := by linarith
  obtain ⟨hhasDeriv, _⟩ := exists_lipschitz_radialDeriv hδ0 le_rfl hp_smooth
  have hmem : (R, θ) ∈ Set.Ioo (R / 2) (3 * R / 2) ×ˢ Set.Ioo 0 Real.pi :=
    radialBox_prod_accLatSet_subset hδ0 le_rfl ⟨⟨by linarith, by linarith⟩, hθ⟩
  have heq : fderiv ℝ (fun q : ℝ × ℝ ↦ explicitPressure g ρ ρθ Hr F H a b q.1 q.2) (R, θ) (1, 0) =
      ρ R θ * (-g + (explicitAzimuthalVel Ω g ρ ρθ Hr F R θ + Ω * R * Real.sin θ) ^ 2 / R) :=
    (hhasDeriv (R, θ) hmem).unique (hp_deriv θ hθ)
  rw [heq, freeSurfaceMultiplier_def]
  have hR_ne : R ≠ 0 := hR.ne'
  field_simp [hPa, hR_ne]

private noncomputable def nondimSurfacePressureMap (g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ)
    (hP : ∀ h ∈ freeSurfaceBall,
      Continuous fun θ : ACCLat ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + h θ) * R) θ.1)
    (h : C(ACCLat, ℝ)) : C(ACCLat, ℝ) :=
  @dite _ (h ∈ freeSurfaceBall) (Classical.propDecidable _)
    (fun hh ↦ ⟨fun θ ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + h θ) * R) θ.1 /
        atmPressureRef g ρ ρθ Hr F H a b R,
      (hP h hh).div_const _⟩)
    (fun _ ↦ 0)

private lemma nondimSurfacePressureMap_of_mem {g : ℝ} {ρ ρθ Hr : ℝ → ℝ → ℝ} {F : ℝ → ℝ}
    {H : ℝ → ℝ → ℝ} {a b R : ℝ}
    {hP : ∀ h ∈ freeSurfaceBall,
      Continuous fun θ : ACCLat ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + h θ) * R) θ.1}
    {h : C(ACCLat, ℝ)} (hh : h ∈ freeSurfaceBall) (θ : ACCLat) :
    nondimSurfacePressureMap g ρ ρθ Hr F H a b R hP h θ =
      explicitPressure g ρ ρθ Hr F H a b ((1 + h θ) * R) θ.1 /
        atmPressureRef g ρ ρθ Hr F H a b R := by
  unfold nondimSurfacePressureMap
  simp [hh]

private theorem hasStrictFDerivAt_nondimSurfacePressureMap (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ)
    (F : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (a b R : ℝ) (hR : 0 < R)
    (hPa : atmPressureRef g ρ ρθ Hr F H a b R ≠ 0)
    (hP : ∀ h ∈ freeSurfaceBall,
      Continuous fun θ : ACCLat ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + h θ) * R) θ.1)
    (hm : ContinuousOn (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R) accLatSet)
    (hp_smooth : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ explicitPressure g ρ ρθ Hr F H a b q.1 q.2)
      (Set.Ioo (R / 2) (3 * R / 2) ×ˢ Set.Ioo 0 Real.pi))
    (hp_deriv : ∀ θ ∈ accLatSet, HasDerivAt (fun r ↦ explicitPressure g ρ ρθ Hr F H a b r θ)
      (ρ R θ * (-g + (explicitAzimuthalVel Ω g ρ ρθ Hr F R θ + Ω * R * Real.sin θ) ^ 2 / R)) R) :
    HasStrictFDerivAt (nondimSurfacePressureMap g ρ ρθ Hr F H a b R hP)
      (freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm) 0 := by
  let δ : ℝ := R / 4
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  let p : ℝ → ℝ → ℝ := explicitPressure g ρ ρθ Hr F H a b
  let pr : ℝ × ℝ → ℝ := fun q ↦ fderiv ℝ (fun q' : ℝ × ℝ ↦ p q'.1 q'.2) q (1, 0)
  let Pa : ℝ := atmPressureRef g ρ ρθ Hr F H a b R
  obtain ⟨hhasDeriv, L, hL0, hLip⟩ := exists_lipschitz_radialDeriv hδ0 le_rfl hp_smooth
  have hpoint_bound : ∀ h₁ h₂ : C(ACCLat, ℝ),
      h₁ ∈ freeSurfaceBall → h₂ ∈ freeSurfaceBall →
      ‖nondimSurfacePressureMap g ρ ρθ Hr F H a b R hP h₁ -
        nondimSurfacePressureMap g ρ ρθ Hr F H a b R hP h₂ -
        freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm (h₁ - h₂)‖ ≤
        (|Pa|⁻¹ * L * R ^ 2 * max ‖h₁‖ ‖h₂‖) * ‖h₁ - h₂‖ := by
    intro h₁ h₂ hh₁_ball hh₂_ball
    have hh₁ : ‖h₁‖ < δ / R := by
      rw [freeSurfaceBall_def, Metric.mem_ball, dist_zero_right] at hh₁_ball
      have hdiv : δ / R = 1 / 4 := by dsimp [δ]; field_simp [hR.ne']
      rw [hdiv]
      linarith [show (10 : ℝ) ^ (-5 : ℤ) < 1 / 4 by norm_num]
    have hh₂ : ‖h₂‖ < δ / R := by
      rw [freeSurfaceBall_def, Metric.mem_ball, dist_zero_right] at hh₂_ball
      have hdiv : δ / R = 1 / 4 := by dsimp [δ]; field_simp [hR.ne']
      rw [hdiv]
      linarith [show (10 : ℝ) ^ (-5 : ℤ) < 1 / 4 by norm_num]
    have hC0 : 0 ≤ (|Pa|⁻¹ * L * R ^ 2 * max ‖h₁‖ ‖h₂‖) * ‖h₁ - h₂‖ := by
      have : 0 ≤ max ‖h₁‖ ‖h₂‖ := le_max_of_le_left (norm_nonneg h₁)
      positivity
    rw [ContinuousMap.norm_le _ hC0]
    intro θ
    rw [Real.norm_eq_abs]
    let r₁ : ℝ := (1 + h₁ θ) * R
    let r₂ : ℝ := (1 + h₂ θ) * R
    have hr₁_dist : |r₁ - R| ≤ ‖h₁‖ * R := by
      have : r₁ - R = h₁ θ * R := by dsimp [r₁]; ring
      rw [this, abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm h₁ θ) hR.le
    have hr₂_dist : |r₂ - R| ≤ ‖h₂‖ * R := by
      have : r₂ - R = h₂ θ * R := by dsimp [r₂]; ring
      rw [this, abs_mul, abs_of_pos hR]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm h₂ θ) hR.le
    have hr₁_mem : r₁ ∈ Set.Icc (R - δ) (R + δ) := by
      have h1 : |r₁ - R| ≤ δ := hr₁_dist.trans ((lt_div_iff₀ hR).mp hh₁).le
      rw [abs_le] at h1
      exact ⟨by linarith, by linarith⟩
    have hr₂_mem : r₂ ∈ Set.Icc (R - δ) (R + δ) := by
      have h2 : |r₂ - R| ≤ δ := hr₂_dist.trans ((lt_div_iff₀ hR).mp hh₂).le
      rw [abs_le] at h2
      exact ⟨by linarith, by linarith⟩
    let ψ : ℝ → ℝ := fun t ↦ p t θ.1 - pr (R, θ.1) * t
    have hψ_deriv : ∀ t ∈ Set.uIcc r₁ r₂,
        HasDerivWithinAt ψ (pr (t, θ.1) - pr (R, θ.1)) (Set.uIcc r₁ r₂) t := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (R - δ) (R + δ) := Set.uIcc_subset_Icc hr₁_mem hr₂_mem ht
      have ht_U : (t, θ.1) ∈ Set.Ioo (R / 2) (3 * R / 2) ×ˢ Set.Ioo 0 Real.pi :=
        radialBox_prod_accLatSet_subset hδ0 le_rfl ⟨ht_icc, θ.2⟩
      have hd := ((hhasDeriv (t, θ.1) ht_U).sub
        ((hasDerivAt_id t).const_mul (pr (R, θ.1)))).hasDerivWithinAt (s := Set.uIcc r₁ r₂)
      simpa [ψ, p, pr, Pi.sub_def] using hd
    have hψ_bound : ∀ t ∈ Set.uIcc r₁ r₂,
        ‖pr (t, θ.1) - pr (R, θ.1)‖ ≤ L * (R * max ‖h₁‖ ‖h₂‖) := by
      intro t ht
      rw [Real.norm_eq_abs]
      have ht_icc : t ∈ Set.Icc (R - δ) (R + δ) := Set.uIcc_subset_Icc hr₁_mem hr₂_mem ht
      have ht_dist : |t - R| ≤ R * max ‖h₁‖ ‖h₂‖ := by
        rw [Set.mem_uIcc] at ht
        rw [abs_le]
        have h1' := abs_le.mp
          (hr₁_dist.trans (mul_le_mul_of_nonneg_right (le_max_left ‖h₁‖ ‖h₂‖) hR.le))
        have h2' := abs_le.mp
          (hr₂_dist.trans (mul_le_mul_of_nonneg_right (le_max_right ‖h₁‖ ‖h₂‖) hR.le))
        rcases ht with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> constructor <;> linarith
      exact (hLip t ht_icc θ.1 θ.2).trans (mul_le_mul_of_nonneg_left ht_dist hL0)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hψ_deriv hψ_bound (convex_uIcc r₁ r₂) Set.right_mem_uIcc Set.left_mem_uIcc
    have hmult := radialDeriv_at_R_eq Ω g ρ ρθ Hr F H a b R hR hPa hp_smooth hp_deriv θ.2
    have hdiff_id : (nondimSurfacePressureMap g ρ ρθ Hr F H a b R hP h₁ -
        nondimSurfacePressureMap g ρ ρθ Hr F H a b R hP h₂ -
        freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm (h₁ - h₂)) θ =
        Pa⁻¹ * (ψ r₁ - ψ r₂) := by
      simp only [ContinuousMap.coe_sub, Pi.sub_apply, nondimSurfacePressureMap_of_mem hh₁_ball,
        nondimSurfacePressureMap_of_mem hh₂_ball, freeSurfaceLinDeriv_apply]
      rw [← hmult]
      dsimp [ψ, r₁, r₂, p, pr, Pa]
      ring
    rw [hdiff_id, abs_mul, abs_inv]
    have hr_sub : ‖r₁ - r₂‖ ≤ R * ‖h₁ - h₂‖ := by
      rw [Real.norm_eq_abs]
      have : r₁ - r₂ = (h₁ - h₂) θ * R := by
        rw [ContinuousMap.sub_apply]
        dsimp [r₁, r₂]
        ring
      rw [this, abs_mul, abs_of_pos hR]
      exact (mul_le_mul_of_nonneg_right
        (ContinuousMap.norm_coe_le_norm (h₁ - h₂) θ) hR.le).trans_eq (mul_comm _ _)
    calc |Pa|⁻¹ * |ψ r₁ - ψ r₂|
      _ ≤ |Pa|⁻¹ * ((L * (R * max ‖h₁‖ ‖h₂‖)) * ‖r₁ - r₂‖) := by
        rw [← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg _))
      _ ≤ |Pa|⁻¹ * ((L * (R * max ‖h₁‖ ‖h₂‖)) * (R * ‖h₁ - h₂‖)) := by
        have : 0 ≤ L * (R * max ‖h₁‖ ‖h₂‖) := by
          have : 0 ≤ max ‖h₁‖ ‖h₂‖ := le_max_of_le_left (norm_nonneg h₁)
          positivity
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr_sub this) (inv_nonneg.mpr (abs_nonneg _))
      _ = (|Pa|⁻¹ * L * R ^ 2 * max ‖h₁‖ ‖h₂‖) * ‖h₁ - h₂‖ := by ring
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let K : ℝ := |Pa|⁻¹ * L * R ^ 2 + 1
  have hK0 : 0 < K := by dsimp [K]; positivity
  let η : ℝ := min ((10 : ℝ) ^ (-5 : ℤ)) (c / K)
  have hη0 : 0 < η := lt_min (by positivity) (div_pos hc hK0)
  have hball : Metric.ball (0 : C(ACCLat, ℝ) × C(ACCLat, ℝ)) η ∈
      nhds (0 : C(ACCLat, ℝ) × C(ACCLat, ℝ)) :=
    Metric.ball_mem_nhds 0 hη0
  filter_upwards [hball] with q hq
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hq
  have hq₁ : q.1 ∈ freeSurfaceBall := by
    rw [freeSurfaceBall_def, Metric.mem_ball, dist_zero_right]
    exact hq.1.trans_le (min_le_left _ _)
  have hq₂ : q.2 ∈ freeSurfaceBall := by
    rw [freeSurfaceBall_def, Metric.mem_ball, dist_zero_right]
    exact hq.2.trans_le (min_le_left _ _)
  have hmax : max ‖q.1‖ ‖q.2‖ ≤ c / K :=
    max_le (hq.1.le.trans (min_le_right _ _)) (hq.2.le.trans (min_le_right _ _))
  calc ‖nondimSurfacePressureMap g ρ ρθ Hr F H a b R hP q.1 -
        nondimSurfacePressureMap g ρ ρθ Hr F H a b R hP q.2 -
        freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm (q.1 - q.2)‖
    _ ≤ (|Pa|⁻¹ * L * R ^ 2 * max ‖q.1‖ ‖q.2‖) * ‖q.1 - q.2‖ :=
      hpoint_bound q.1 q.2 hq₁ hq₂
    _ ≤ (K * (c / K)) * ‖q.1 - q.2‖ := by
      have h1 : |Pa|⁻¹ * L * R ^ 2 ≤ K := by dsimp [K]; linarith
      have h2 : |Pa|⁻¹ * L * R ^ 2 * max ‖q.1‖ ‖q.2‖ ≤ K * (c / K) :=
        mul_le_mul h1 hmax (le_max_of_le_left (norm_nonneg _)) hK0.le
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = c * ‖q.1 - q.2‖ := by
      rw [mul_div_cancel₀ _ hK0.ne']

/-- Strict Fréchet differentiability of any extension of `(P, h) ↦ F(h, P)` agreeing with
`freeSurfaceOp` on `C(ACCLat, ℝ) × freeSurfaceBall` at `(P₀, 0)`. -/
theorem hasStrictFDerivAt_freeSurfaceOp (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ) (hR : 0 < R) (hPa : atmPressureRef g ρ ρθ Hr F H a b R ≠ 0)
    (hP0 : ContinuousOn (surfacePressure0 g ρ ρθ Hr F H a b R) accLatSet)
    (hP : ∀ h ∈ freeSurfaceBall,
      Continuous fun θ : ACCLat ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + h θ) * R) θ.1)
    (hm : ContinuousOn (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R) accLatSet)
    (hp_smooth : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ explicitPressure g ρ ρθ Hr F H a b q.1 q.2)
      (Set.Ioo (R / 2) (3 * R / 2) ×ˢ Set.Ioo 0 Real.pi))
    (hp_deriv : ∀ θ ∈ accLatSet, HasDerivAt (fun r ↦ explicitPressure g ρ ρθ Hr F H a b r θ)
      (ρ R θ * (-g + (explicitAzimuthalVel Ω g ρ ρθ Hr F R θ + Ω * R * Real.sin θ) ^ 2 / R)) R)
    {F_ext : C(ACCLat, ℝ) × C(ACCLat, ℝ) → C(ACCLat, ℝ)}
    (hF_ext : ∀ P : C(ACCLat, ℝ), ∀ h : freeSurfaceBall,
      F_ext (P, h.1) = freeSurfaceOp g ρ ρθ Hr F H a b R hP h P) :
    HasStrictFDerivAt F_ext
      (-ContinuousLinearMap.fst ℝ C(ACCLat, ℝ) C(ACCLat, ℝ) +
        (freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm).comp
          (ContinuousLinearMap.snd ℝ C(ACCLat, ℝ) C(ACCLat, ℝ)))
      (nondimSurfacePressure0 g ρ ρθ Hr F H a b R hP0, (0 : C(ACCLat, ℝ))) := by
  let q₀ : C(ACCLat, ℝ) × C(ACCLat, ℝ) :=
    (nondimSurfacePressure0 g ρ ρθ Hr F H a b R hP0, (0 : C(ACCLat, ℝ)))
  have h1 : HasStrictFDerivAt (fun q : C(ACCLat, ℝ) × C(ACCLat, ℝ) ↦ -q.1)
      (-ContinuousLinearMap.fst ℝ C(ACCLat, ℝ) C(ACCLat, ℝ)) q₀ :=
    (-ContinuousLinearMap.fst ℝ C(ACCLat, ℝ) C(ACCLat, ℝ)).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt
      (fun q : C(ACCLat, ℝ) × C(ACCLat, ℝ) ↦
        nondimSurfacePressureMap g ρ ρθ Hr F H a b R hP q.2)
      ((freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm).comp
        (ContinuousLinearMap.snd ℝ C(ACCLat, ℝ) C(ACCLat, ℝ))) q₀ :=
    (hasStrictFDerivAt_nondimSurfacePressureMap Ω g ρ ρθ Hr F H a b R hR hPa hP hm hp_smooth
      hp_deriv).comp q₀ (ContinuousLinearMap.snd ℝ C(ACCLat, ℝ) C(ACCLat, ℝ)).hasStrictFDerivAt
  have hsum := h1.add h2
  have hnhds : Set.univ ×ˢ freeSurfaceBall ∈ nhds q₀ := by
    rw [nhds_prod_eq]
    refine Filter.prod_mem_prod Filter.univ_mem ?_
    rw [freeSurfaceBall_def]
    exact Metric.ball_mem_nhds 0 (by positivity)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with q hq
  rw [hF_ext q.1 ⟨q.2, hq.2⟩]
  ext θ
  simp [nondimSurfacePressureMap_of_mem hq.2]

end StrictDifferentiability

section ImplicitFreeSurface

/-- Banach-space implicit function theorem for the dimensionless free-surface equation
`F(h, P) = 0`: around the undisturbed flat-surface state `(P₀, 0)`, there exist neighborhoods
`U` of `P₀` and `V ⊆ freeSurfaceBall` of `0` and a strictly differentiable map
`Φ : C(ACCLat, ℝ) → C(ACCLat, ℝ)` resolving `h = Φ(P)` uniquely and nontrivially for every
perturbation `P ∈ U`. -/
theorem exists_unique_implicit_freeSurface (Ω g : ℝ) (ρ ρθ Hr : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (H : ℝ → ℝ → ℝ) (a b R : ℝ) (hR : 0 < R) (hPa : atmPressureRef g ρ ρθ Hr F H a b R ≠ 0)
    (hP0 : ContinuousOn (surfacePressure0 g ρ ρθ Hr F H a b R) accLatSet)
    (hP : ∀ h ∈ freeSurfaceBall,
      Continuous fun θ : ACCLat ↦ explicitPressure g ρ ρθ Hr F H a b ((1 + h θ) * R) θ.1)
    (hm : ContinuousOn (freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R) accLatSet)
    (hm_ne : ∀ θ ∈ accLatSet, freeSurfaceMultiplier Ω g ρ ρθ Hr F H a b R θ ≠ 0)
    (hp_smooth : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ explicitPressure g ρ ρθ Hr F H a b q.1 q.2)
      (Set.Ioo (R / 2) (3 * R / 2) ×ˢ Set.Ioo 0 Real.pi))
    (hp_deriv : ∀ θ ∈ accLatSet, HasDerivAt (fun r ↦ explicitPressure g ρ ρθ Hr F H a b r θ)
      (ρ R θ * (-g + (explicitAzimuthalVel Ω g ρ ρθ Hr F R θ + Ω * R * Real.sin θ) ^ 2 / R)) R) :
    let P₀ := nondimSurfacePressure0 g ρ ρθ Hr F H a b R hP0
    ∃ (Φ : C(ACCLat, ℝ) → C(ACCLat, ℝ)) (U V : Set C(ACCLat, ℝ)),
      U ∈ nhds P₀ ∧
      V ∈ nhds (0 : C(ACCLat, ℝ)) ∧
      V ⊆ freeSurfaceBall ∧
      Φ P₀ = 0 ∧
      HasStrictFDerivAt Φ ((freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm).inverse) P₀ ∧
      ContinuousAt Φ P₀ ∧
      (∀ P ∈ U, Φ P ∈ V ∧
        ∀ hΦ : Φ P ∈ freeSurfaceBall,
          freeSurfaceOp g ρ ρθ Hr F H a b R hP ⟨Φ P, hΦ⟩ P = 0) ∧
      (∀ P ∈ U, ∀ h ∈ V, ∀ hh : h ∈ freeSurfaceBall,
        freeSurfaceOp g ρ ρθ Hr F H a b R hP ⟨h, hh⟩ P = 0 ↔ h = Φ P) ∧
      (∀ P ∈ U, P ≠ P₀ → Φ P ≠ 0) := by
  intro P₀
  classical
  let f : C(ACCLat, ℝ) × C(ACCLat, ℝ) → C(ACCLat, ℝ) := fun q ↦
    if hh : q.2 ∈ freeSurfaceBall then freeSurfaceOp g ρ ρθ Hr F H a b R hP ⟨q.2, hh⟩ q.1 else 0
  have hf_mem : ∀ (P : C(ACCLat, ℝ)) (h : freeSurfaceBall),
      f (P, h.1) = freeSurfaceOp g ρ ρθ Hr F H a b R hP h P := by
    intro P h
    dsimp only [f]
    simp [h.2]
  let f'u : C(ACCLat, ℝ) × C(ACCLat, ℝ) →L[ℝ] C(ACCLat, ℝ) :=
    -ContinuousLinearMap.fst ℝ C(ACCLat, ℝ) C(ACCLat, ℝ) +
      (freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm).comp
        (ContinuousLinearMap.snd ℝ C(ACCLat, ℝ) C(ACCLat, ℝ))
  have dfu : HasStrictFDerivAt f f'u (P₀, (0 : C(ACCLat, ℝ))) :=
    hasStrictFDerivAt_freeSurfaceOp Ω g ρ ρθ Hr F H a b R hR hPa hP0 hP hm hp_smooth hp_deriv
      hf_mem
  have hcomp_inr : f'u ∘L ContinuousLinearMap.inr ℝ C(ACCLat, ℝ) C(ACCLat, ℝ) =
      freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm := by
    ext φ θ
    simp [f'u]
  have if₂u : (f'u ∘L ContinuousLinearMap.inr ℝ C(ACCLat, ℝ) C(ACCLat, ℝ)).IsInvertible := by
    rw [hcomp_inr]
    exact freeSurfaceLinDeriv_isInvertible Ω g ρ ρθ Hr F H a b R hm hm_ne
  let Φ : C(ACCLat, ℝ) → C(ACCLat, ℝ) := dfu.implicitFunctionOfProdDomain if₂u
  have hf0 : f (P₀, (0 : C(ACCLat, ℝ))) = 0 := by
    rw [hf_mem P₀ ⟨0, zero_mem_freeSurfaceBall⟩]
    exact freeSurfaceOp_zero_self g ρ ρθ Hr F H a b R hP0 hP
  have hΦ0 : Φ P₀ = 0 := by
    have h := (dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u).self_of_nhds
    simpa [Φ] using h.mp rfl
  have hderiv_eq :
      -(f'u ∘L ContinuousLinearMap.inr ℝ C(ACCLat, ℝ) C(ACCLat, ℝ)).inverse ∘L
        (f'u ∘L ContinuousLinearMap.inl ℝ C(ACCLat, ℝ) C(ACCLat, ℝ)) =
        (freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm).inverse := by
    have hcomp_inl : f'u ∘L ContinuousLinearMap.inl ℝ C(ACCLat, ℝ) C(ACCLat, ℝ) =
        -ContinuousLinearMap.id ℝ C(ACCLat, ℝ) := by
      ext φ θ
      simp [f'u]
    rw [hcomp_inr, hcomp_inl]
    ext ψ θ
    simp
  have hΦ_strict :
      HasStrictFDerivAt Φ ((freeSurfaceLinDeriv Ω g ρ ρθ Hr F H a b R hm).inverse) P₀ := by
    simpa [Φ, hderiv_eq] using dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u
  have hΦ_cont : ContinuousAt Φ P₀ := hΦ_strict.continuousAt
  have hev : ∀ᶠ q in nhds P₀ ×ˢ nhds (0 : C(ACCLat, ℝ)),
      f q = 0 ↔ q.2 = Φ q.1 := by
    rw [← nhds_prod_eq]
    filter_upwards [dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u] with q hq
    simpa [hf0, Φ, eq_comm] using hq
  rw [Filter.eventually_prod_iff] at hev
  obtain ⟨pU, hpU, pV, hpV, hpUV⟩ := hev
  let U₁ : Set C(ACCLat, ℝ) := {P | pU P}
  let V₁ : Set C(ACCLat, ℝ) := {h | pV h}
  have hball0 : freeSurfaceBall ∈ nhds (0 : C(ACCLat, ℝ)) := by
    rw [freeSurfaceBall_def]
    exact Metric.ball_mem_nhds 0 (by positivity)
  let V : Set C(ACCLat, ℝ) := V₁ ∩ freeSurfaceBall
  have hV : V ∈ nhds (0 : C(ACCLat, ℝ)) := Filter.inter_mem hpV hball0
  let U : Set C(ACCLat, ℝ) := U₁ ∩ (Φ ⁻¹' V)
  have hU : U ∈ nhds P₀ :=
    Filter.inter_mem hpU (hΦ_cont.preimage_mem_nhds (by rwa [hΦ0]))
  refine ⟨Φ, U, V, hU, hV, Set.inter_subset_right, hΦ0, hΦ_strict, hΦ_cont, ?_, ?_, ?_⟩
  · intro P hP_mem
    have hΦV : Φ P ∈ V := hP_mem.2
    refine ⟨hΦV, fun hΦ ↦ ?_⟩
    have hfeq : f (P, Φ P) = 0 := (hpUV hP_mem.1 hΦV.1).mpr rfl
    rwa [hf_mem P ⟨Φ P, hΦ⟩] at hfeq
  · intro P hP_mem h hhV hh
    have hiff := hpUV hP_mem.1 hhV.1
    rwa [hf_mem P ⟨h, hh⟩] at hiff
  · intro P hP_mem hne hΦP0
    have heq0 : f (P, Φ P) = 0 := (hpUV hP_mem.1 hP_mem.2.1).mpr rfl
    rw [hΦP0, hf_mem P ⟨0, zero_mem_freeSurfaceBall⟩,
      freeSurfaceOp_zero_eq_zero_iff g ρ ρθ Hr F H a b R hP0 hP] at heq0
    exact hne heq0

end ImplicitFreeSurface

end Papers.arxiv_2010_09396
