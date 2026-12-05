module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achilles D. Speliotopoulos, "Constrained
   Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian
   Mechanics", arXiv:2006.02614 (v1), https://arxiv.org/abs/2006.02614, DOI:
   https://doi.org/10.1088/2399-6528/ab923c. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import Papers.arxiv_2006_02614.LegendreBracketCalculus

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Adapted Legendre Charts, Smooth Sections, and Local Primary Constraints

Differential-geometric chart construction for the Legendre map `linearLegendreMap L` of an almost
regular autonomous Lagrangian `L : E × E → ℝ`, constructing local constant-rank adapted Legendre
charts and smooth local primary Hamiltonian constraints `γ₀`, under standard Lean axioms.

## Main declarations

- **Adapted Legendre chart and local primary constraints**: `cotangentRestrictCLM`,
  `adaptedLegendreMap`, `bijective_fderiv_adaptedLegendreMap`, `adaptedLegendreDerivEquiv`,
  `exists_adaptedLegendreChart`, `exists_local_chart_pkg`, `localPrimaryConstraintFun`,
  `exists_local_primaryConstraints`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`):
- Adapted Legendre coordinates, constant-rank section `σ`, and local primary constraints `γ₀`
  (`\label{image}`, lines 1834–1886, 2195–2207): `exists_adaptedLegendreChart`,
  `exists_local_chart_pkg`, `exists_local_primaryConstraints`.

## Formalization notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff

/-! ### Adapted local Legendre chart and local primary constraints -/

section AdaptedLegendreMapDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous linear restriction `(q, p) ↦ (q, p|_W)` on cotangent space. -/
noncomputable def cotangentRestrictCLM (W : Submodule ℝ E) :
    (E × StrongDual ℝ E) →L[ℝ] E × StrongDual ℝ W :=
  (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).prod
    (((ContinuousLinearMap.compL ℝ W E ℝ).flip W.subtypeL).comp
      (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E)))
theorem cotangentRestrictCLM_def (W : Submodule ℝ E) :
    cotangentRestrictCLM W =
      (ContinuousLinearMap.fst ℝ E (StrongDual ℝ E)).prod
        (((ContinuousLinearMap.compL ℝ W E ℝ).flip W.subtypeL).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E))) := by rfl
@[simp, grind =] theorem cotangentRestrictCLM_apply (W : Submodule ℝ E) (s : E × StrongDual ℝ E) :
    cotangentRestrictCLM W s = (s.1, s.2.comp W.subtypeL) := by rfl

/-- Adapted Legendre coordinate map `u = (q, v) ↦ ((q, (∂_v L(q, v))|_W), projK₀ v)`. -/
noncomputable def adaptedLegendreMap (L : E × E → ℝ) {u₀ : E × E} (W : Submodule ℝ E)
    (projK₀ : E →L[ℝ] hessianKer L u₀) (u : E × E) :
    (E × StrongDual ℝ W) × hessianKer L u₀ :=
  ((u.1, (linearLegendreMap L u).2.comp W.subtypeL), projK₀ u.2)
theorem adaptedLegendreMap_def (L : E × E → ℝ) {u₀ : E × E} (W : Submodule ℝ E)
    (projK₀ : E →L[ℝ] hessianKer L u₀) (u : E × E) :
    adaptedLegendreMap L W projK₀ u =
      ((u.1, (linearLegendreMap L u).2.comp W.subtypeL), projK₀ u.2) := by rfl
@[simp, grind =] theorem adaptedLegendreMap_apply (L : E × E → ℝ) {u₀ : E × E}
    (W : Submodule ℝ E) (projK₀ : E →L[ℝ] hessianKer L u₀) (u : E × E) :
    adaptedLegendreMap L W projK₀ u =
      (cotangentRestrictCLM W (linearLegendreMap L u), projK₀ u.2) := by
  rw [adaptedLegendreMap_def, cotangentRestrictCLM_apply, linearLegendreMap_fst]

/-- Pointwise `C^m` smoothness of `adaptedLegendreMap` when `L` is `C^n` at `u` (`m + 1 ≤ n`). -/
theorem contDiffAt_adaptedLegendreMap {L : E × E → ℝ} {u₀ u : E × E} (W : Submodule ℝ E)
    (projK₀ : E →L[ℝ] hessianKer L u₀) {m n : ℕ∞ω} (hL : ContDiffAt ℝ n L u) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (adaptedLegendreMap L W projK₀) u := by
  rw [show adaptedLegendreMap L W projK₀ = fun x : E × E ↦
      (cotangentRestrictCLM W (linearLegendreMap L x), projK₀ x.2) from
    funext (adaptedLegendreMap_apply L W projK₀)]
  exact ((cotangentRestrictCLM W).contDiff.contDiffAt.comp u
    (contDiffAt_linearLegendreMap hL hmn)).prodMk
    ((projK₀.comp (ContinuousLinearMap.snd ℝ E E)).contDiff.contDiffAt)

/-- Domain `C^m` smoothness of `adaptedLegendreMap` on an open set `U` (`m + 1 ≤ n`). -/
theorem contDiffOn_adaptedLegendreMap {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {u₀ : E × E} (W : Submodule ℝ E) (projK₀ : E →L[ℝ] hessianKer L u₀) {m n : ℕ∞ω}
    (hL : ContDiffOn ℝ n L U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (adaptedLegendreMap L W projK₀) U :=
  fun _ hu ↦
    (contDiffAt_adaptedLegendreMap W projK₀ (hL.contDiffAt (hU.mem_nhds hu)) hmn).contDiffWithinAt

/-- Joint `HasFDerivAt` of `adaptedLegendreMap` when `L` is `C^2` at `u`. -/
theorem hasFDerivAt_adaptedLegendreMap {L : E × E → ℝ} {u₀ u : E × E} (W : Submodule ℝ E)
    (projK₀ : E →L[ℝ] hessianKer L u₀) (hL : ContDiffAt ℝ 2 L u) :
    HasFDerivAt (adaptedLegendreMap L W projK₀)
      (((cotangentRestrictCLM W).comp (fderiv ℝ (linearLegendreMap L) u)).prod
        (projK₀.comp (ContinuousLinearMap.snd ℝ E E))) u := by
  have hFL :=
    (hasFDerivAt_linearLegendreMap hL).congr_fderiv (hasFDerivAt_linearLegendreMap hL).fderiv.symm
  rw [show adaptedLegendreMap L W projK₀ = fun x : E × E ↦
      (cotangentRestrictCLM W (linearLegendreMap L x), projK₀ x.2) from
    funext (adaptedLegendreMap_apply L W projK₀)]
  exact ((cotangentRestrictCLM W).hasFDerivAt.comp u hFL).prodMk
    (projK₀.comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt

/-- Evaluation formula for `fderiv ℝ (adaptedLegendreMap L W projK₀) u (δq, δv)`. -/
theorem fderiv_adaptedLegendreMap_apply {L : E × E → ℝ} {u₀ u : E × E} (W : Submodule ℝ E)
    (projK₀ : E →L[ℝ] hessianKer L u₀) (hL : ContDiffAt ℝ 2 L u) (δq δv : E) :
    fderiv ℝ (adaptedLegendreMap L W projK₀) u (δq, δv) =
      ((δq, (lagrangianMixedDeriv L u δq + lagrangianHessian L u δv).comp W.subtypeL),
        projK₀ δv) := by
  rw [(hasFDerivAt_adaptedLegendreMap W projK₀ hL).fderiv]
  simp [fderiv_linearLegendreMap_apply hL]

/-- Local primary constraint functional `(s.2 - ψ (cotangentRestrictCLM W s)) z`. -/
noncomputable def localPrimaryConstraintFun {W : Submodule ℝ E}
    (ψ : E × StrongDual ℝ W → StrongDual ℝ E) (z : E) (s : E × StrongDual ℝ E) : ℝ :=
  (s.2 - ψ (cotangentRestrictCLM W s)) z
theorem localPrimaryConstraintFun_def {W : Submodule ℝ E}
    (ψ : E × StrongDual ℝ W → StrongDual ℝ E) (z : E) (s : E × StrongDual ℝ E) :
    localPrimaryConstraintFun ψ z s = (s.2 - ψ (cotangentRestrictCLM W s)) z := by rfl
@[simp, grind =] theorem localPrimaryConstraintFun_apply {W : Submodule ℝ E}
    (ψ : E × StrongDual ℝ W → StrongDual ℝ E) (z : E) (s : E × StrongDual ℝ E) :
    localPrimaryConstraintFun ψ z s = s.2 z - ψ (s.1, s.2.comp W.subtypeL) z := by rfl

end AdaptedLegendreMapDefs

section AdaptedLegendreChartIFT
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Dimension equality for the adapted Legendre target `(E × StrongDual ℝ W) × hessianKer L u₀`.
-/
theorem finrank_adaptedLegendreTarget {L : E × E → ℝ} {u₀ : E × E} {W : Submodule ℝ E}
    (hW : IsCompl (hessianKer L u₀) W) :
    Module.finrank ℝ ((E × StrongDual ℝ W) × hessianKer L u₀) = Module.finrank ℝ (E × E) := by
  have hc := Submodule.finrank_add_eq_of_isCompl hW
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    ContinuousLinearMap.dual_finrank_eq]
  omega

/-- Bijectivity of `fderiv ℝ (adaptedLegendreMap L W projK₀) u₀` at `u₀`. -/
theorem bijective_fderiv_adaptedLegendreMap {L : E × E → ℝ} {u₀ : E × E}
    (hL : ContDiffAt ℝ 2 L u₀) {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u₀) W)
    (projK₀ : E →L[ℝ] hessianKer L u₀) (hker : LinearMap.ker projK₀.toLinearMap = W) :
    Function.Bijective (fderiv ℝ (adaptedLegendreMap L W projK₀) u₀) := by
  have hinj : Function.Injective (fderiv ℝ (adaptedLegendreMap L W projK₀) u₀).toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨δq, δv⟩ h0
    change fderiv ℝ (adaptedLegendreMap L W projK₀) u₀ (δq, δv) = 0 at h0
    rw [fderiv_adaptedLegendreMap_apply W projK₀ hL] at h0
    rcases Prod.mk_eq_zero.mp h0 with ⟨h1, hproj⟩
    rcases Prod.mk_eq_zero.mp h1 with ⟨rfl, hW0⟩
    simp only [map_zero, zero_add] at hW0
    have hδvW : δv ∈ W := hker ▸ LinearMap.mem_ker.mpr hproj
    have hδvK : δv ∈ hessianKer L u₀ := mem_hessianKer_iff.mpr <|
      ContinuousLinearMap.ext fun x ↦ by
        rcases Submodule.mem_sup.mp (hW.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ _) with
          ⟨z, hz, w, hw, rfl⟩
        have hw0 : lagrangianHessian L u₀ δv w = 0 := by
          simpa using congr_arg (fun α : StrongDual ℝ W ↦ α ⟨w, hw⟩) hW0
        rw [map_add, lagrangianHessian_symm hL δv z, mem_hessianKer_iff.mp hz, zero_apply, hw0,
          add_zero, zero_apply]
    exact Prod.ext rfl ((Submodule.mem_bot ℝ).mp (hW.inf_eq_bot ▸ ⟨hδvK, hδvW⟩))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_adaptedLegendreTarget hW).symm).mp hinj⟩

/-- Continuous linear equivalence realizing `fderiv ℝ (adaptedLegendreMap L W projK₀) u₀`. -/
noncomputable def adaptedLegendreDerivEquiv {L : E × E → ℝ} {u₀ : E × E}
    (hL : ContDiffAt ℝ 2 L u₀) {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u₀) W)
    (projK₀ : E →L[ℝ] hessianKer L u₀) (hker : LinearMap.ker projK₀.toLinearMap = W) :
    (E × E) ≃L[ℝ] ((E × StrongDual ℝ W) × hessianKer L u₀) :=
  (LinearEquiv.ofBijective (fderiv ℝ (adaptedLegendreMap L W projK₀) u₀).toLinearMap
    (bijective_fderiv_adaptedLegendreMap hL hW projK₀ hker)).toContinuousLinearEquiv
@[simp] theorem coe_adaptedLegendreDerivEquiv {L : E × E → ℝ} {u₀ : E × E}
    (hL : ContDiffAt ℝ 2 L u₀) {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u₀) W)
    (projK₀ : E →L[ℝ] hessianKer L u₀) (hker : LinearMap.ker projK₀.toLinearMap = W) :
    (adaptedLegendreDerivEquiv hL hW projK₀ hker :
      (E × E) →L[ℝ] ((E × StrongDual ℝ W) × hessianKer L u₀)) =
      fderiv ℝ (adaptedLegendreMap L W projK₀) u₀ :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- Injectivity of `cotangentRestrictCLM W` on the range of `fderiv ℝ (linearLegendreMap L) u`. -/
theorem cotangentRestrict_injOn_range_fderiv_linearLegendreMap {L : E × E → ℝ}
    {u₀ u : E × E} (hL2 : ContDiffAt ℝ 2 L u) {W : Submodule ℝ E}
    (hW : IsCompl (hessianKer L u₀) W)
    (hrank_eq : Module.finrank ℝ (hessianKer L u) = Module.finrank ℝ (hessianKer L u₀))
    {projK₀ : E →L[ℝ] hessianKer L u₀}
    (hsurj_Φ : Function.Surjective (fderiv ℝ (adaptedLegendreMap L W projK₀) u)) {Y : E × E}
    (h0 : cotangentRestrictCLM W (fderiv ℝ (linearLegendreMap L) u Y) = 0) :
    fderiv ℝ (linearLegendreMap L) u Y = 0 := by
  let R := LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap
  let πR : R →ₗ[ℝ] E × StrongDual ℝ W := (cotangentRestrictCLM W).toLinearMap.comp R.subtype
  have hπR_surj : Function.Surjective πR := fun b ↦ by
    obtain ⟨Z, hZ⟩ := hsurj_Φ (b, 0)
    rw [(hasFDerivAt_adaptedLegendreMap W projK₀ hL2).fderiv] at hZ
    exact ⟨⟨fderiv ℝ (linearLegendreMap L) u Z, LinearMap.mem_range_self _ Z⟩,
      (Prod.ext_iff.mp hZ).1⟩
  have hfin_R : Module.finrank ℝ R = Module.finrank ℝ (E × StrongDual ℝ W) := by
    have hc := Submodule.finrank_add_eq_of_isCompl hW
    rw [finrank_range_fderiv_linearLegendreMap hL2, hrank_eq, Module.finrank_prod,
      ContinuousLinearMap.dual_finrank_eq]; omega
  have hπR_inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_R).mpr hπR_surj
  exact congr_arg Subtype.val (hπR_inj (a₁ := ⟨_, LinearMap.mem_range_self _ Y⟩) (a₂ := 0)
    (by simpa [πR] using h0))

/-- Constant-rank inverse-function-theorem chart for `adaptedLegendreMap`: constructs `r > 0` and
an `OpenPartialHomeomorph` `e` agreeing with `adaptedLegendreMap L W projK₀` that maps an open
neighborhood `e.source ⊆ U` of `u₀` `C^∞`-diffeomorphically onto `V_base ×ˢ V_fiber`,
straightening `vertNullSubspace L` and local Legendre fibers. -/
theorem exists_adaptedLegendreChart {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ} (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀)
    {u₀ : E × E} (hu₀ : u₀ ∈ U) {W : Submodule ℝ E} (hW : IsCompl (hessianKer L u₀) W)
    (projK₀ : E →L[ℝ] hessianKer L u₀) (hker : LinearMap.ker projK₀.toLinearMap = W) :
    let Φ := adaptedLegendreMap L W projK₀
    ∃ (r : ℝ) (e : OpenPartialHomeomorph (E × E) ((E × StrongDual ℝ W) × hessianKer L u₀)),
      let V_base := Metric.ball (Φ u₀).1 r
      let V_fiber := Metric.ball (Φ u₀).2 r
      0 < r ∧ IsConnected V_fiber ∧ Convex ℝ V_base ∧ Convex ℝ V_fiber ∧
      (e : E × E → ((E × StrongDual ℝ W) × hessianKer L u₀)) = Φ ∧
      u₀ ∈ e.source ∧ e.source ⊆ U ∧ e.target = V_base ×ˢ V_fiber ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ u ∈ e.source,
        (fderiv ℝ Φ u).comp (fderiv ℝ e.symm (Φ u)) = ContinuousLinearMap.id ℝ _ ∧
        (fderiv ℝ e.symm (Φ u)).comp (fderiv ℝ Φ u) = ContinuousLinearMap.id ℝ _) ∧
      (∀ b ∈ V_base, ∀ ξ ∈ V_fiber, ∀ δξ : hessianKer L u₀,
        fderiv ℝ e.symm (b, ξ) (0, δξ) ∈ vertNullSubspace L (e.symm (b, ξ)) ∧
        fderiv ℝ (fun z ↦ linearLegendreMap L (e.symm (b, z))) ξ δξ = 0) ∧
      (∀ u ∈ e.source, vertNullSubspace L u =
        Submodule.map (fderiv ℝ e.symm (Φ u)).toLinearMap
          ((⊥ : Submodule ℝ (E × StrongDual ℝ W)).prod ⊤)) ∧
      (∀ x ∈ e.source, ∀ y ∈ e.source,
        linearLegendreMap L x = linearLegendreMap L y ↔ (Φ x).1 = (Φ y).1) := by
  intro Φ
  let Tgt := (E × StrongDual ℝ W) × hessianKer L u₀
  have hnhds₀ : U ∈ 𝓝 u₀ := hU.mem_nhds hu₀
  have hL2₀ : ContDiffAt ℝ 2 L u₀ := (hL.contDiffAt hnhds₀).of_le (by simp)
  have hΦ_inf : ContDiffOn ℝ ∞ Φ U := contDiffOn_adaptedLegendreMap hU W projK₀ hL (by simp)
  have hΦ_inf₀ : ContDiffAt ℝ ∞ Φ u₀ := hΦ_inf.contDiffAt hnhds₀
  let e₀' := adaptedLegendreDerivEquiv hL2₀ hW projK₀ hker
  have hf'₀ : HasFDerivAt Φ (e₀' : (E × E) →L[ℝ] Tgt) u₀ := by
    rw [coe_adaptedLegendreDerivEquiv]; exact (hΦ_inf₀.differentiableAt (by simp)).hasFDerivAt
  let φ₀ := hΦ_inf₀.toOpenPartialHomeomorph Φ hf'₀ (by simp)
  have he₀'_nhds : Set.range (ContinuousLinearEquiv.toContinuousLinearMap :
      ((E × E) ≃L[ℝ] Tgt) → ((E × E) →L[ℝ] Tgt)) ∈ 𝓝 (fderiv ℝ Φ u₀) := by
    rw [← coe_adaptedLegendreDerivEquiv hL2₀ hW projK₀ hker]; exact e₀'.nhds
  have heq_nhds := (((hΦ_inf.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn).continuousAt
    hnhds₀).preimage_mem_nhds he₀'_nhds
  obtain ⟨O₁, hO₁_sub, hO₁_open, hu₀_O₁⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hnhds₀ (φ₀.open_source.mem_nhds
      (hΦ_inf₀.mem_toOpenPartialHomeomorph_source hf'₀ (by simp)))) heq_nhds)
  have hO₁_src : O₁ ⊆ φ₀.source := fun x hx ↦ (hO₁_sub hx).1.2
  have hO₁_U : O₁ ⊆ U := fun x hx ↦ (hO₁_sub hx).1.1
  have hO₁_eq : ∀ x ∈ O₁, ∃ A : (E × E) ≃L[ℝ] Tgt, (A : (E × E) →L[ℝ] Tgt) = fderiv ℝ Φ x :=
    fun x hx ↦ (hO₁_sub hx).2
  have hΦu₀_mem : Φ u₀ ∈ φ₀.target ∩ φ₀.symm ⁻¹' O₁ :=
    ⟨hΦ_inf₀.image_mem_toOpenPartialHomeomorph_target hf'₀ (by simp), by
      change φ₀.symm (φ₀ u₀) ∈ O₁; rwa [φ₀.left_inv (hO₁_src hu₀_O₁)]⟩
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp (φ₀.isOpen_inter_preimage_symm hO₁_open)
    (Φ u₀) hΦu₀_mem
  let V_base := Metric.ball (Φ u₀).1 r
  let V_fiber := Metric.ball (Φ u₀).2 r
  let V := V_base ×ˢ V_fiber
  have hprod_ball : V = Metric.ball (Φ u₀) r := ball_prod_same (Φ u₀).1 (Φ u₀).2 r
  have hV_sub : V ⊆ φ₀.target ∩ φ₀.symm ⁻¹' O₁ := hprod_ball ▸ hr_ball
  have hV_tgt : V ⊆ φ₀.target := fun y hy ↦ (hV_sub hy).1
  have himg : φ₀.IsImage (φ₀ ⁻¹' V) V := OpenPartialHomeomorph.IsImage.iff_preimage_eq.mpr rfl
  let e := himg.restr (φ₀.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball))
  have he_coe : (e : E × E → Tgt) = Φ := rfl
  have he_app (x : E × E) : e x = Φ x := rfl
  have he_symm_coe : (e.symm : Tgt → E × E) = φ₀.symm := rfl
  have he_target : e.target = V := inter_eq_right.mpr hV_tgt
  have he_src_O₁ : e.source ⊆ O₁ := fun x hx ↦ by
    have h2 : φ₀.symm (φ₀ x) ∈ O₁ := (hV_sub hx.2).2; rwa [φ₀.left_inv hx.1] at h2
  have he_src_U : e.source ⊆ U := he_src_O₁.trans hO₁_U
  have hu₀_src : u₀ ∈ e.source := ⟨hO₁_src hu₀_O₁, by
    change Φ u₀ ∈ V; rw [hprod_ball]; exact Metric.mem_ball_self hr⟩
  have he_symm_smooth : ContDiffOn ℝ ∞ e.symm e.target := fun y hy ↦ by
    have hyV : y ∈ V := he_target ▸ hy
    obtain ⟨A, hA⟩ := hO₁_eq (φ₀.symm y) (hV_sub hyV).2
    have hΦ_at : ContDiffAt ℝ ∞ φ₀ (φ₀.symm y) :=
      hΦ_inf.contDiffAt (hU.mem_nhds (hO₁_U (hV_sub hyV).2))
    have hf'_at : HasFDerivAt φ₀ (A : (E × E) →L[ℝ] Tgt) (φ₀.symm y) := by
      rw [hA]; exact (hΦ_at.differentiableAt (by simp)).hasFDerivAt
    rw [he_symm_coe]; exact (φ₀.contDiffAt_symm (hV_tgt hyV) hf'_at hΦ_at).contDiffWithinAt
  have hderiv_inv : ∀ u ∈ e.source,
      (fderiv ℝ Φ u).comp (fderiv ℝ e.symm (Φ u)) = ContinuousLinearMap.id ℝ Tgt ∧
      (fderiv ℝ e.symm (Φ u)).comp (fderiv ℝ Φ u) = ContinuousLinearMap.id ℝ (E × E) := by
    intro u hu
    obtain ⟨A, hA⟩ := hO₁_eq u (he_src_O₁ hu)
    have hy_tgt : Φ u ∈ φ₀.target := hV_tgt (he_target ▸ e.map_source hu)
    have hf'_u : HasFDerivAt φ₀ (A : (E × E) →L[ℝ] Tgt) (φ₀.symm (Φ u)) := by
      change HasFDerivAt φ₀ (A : (E × E) →L[ℝ] Tgt) (φ₀.symm (φ₀ u))
      rw [φ₀.left_inv hu.1, hA]
      exact ((hΦ_inf.contDiffAt (hU.mem_nhds (he_src_U hu))).differentiableAt
        (by simp)).hasFDerivAt
    rw [← hA, he_symm_coe, (φ₀.hasFDerivAt_symm hy_tgt hf'_u).fderiv]
    exact ⟨ContinuousLinearMap.ext A.apply_symm_apply,
      ContinuousLinearMap.ext A.symm_apply_apply⟩
  have hfiber_null : ∀ b ∈ V_base, ∀ ξ ∈ V_fiber, ∀ δξ : hessianKer L u₀,
      fderiv ℝ e.symm (b, ξ) (0, δξ) ∈ vertNullSubspace L (e.symm (b, ξ)) ∧
      fderiv ℝ (fun z ↦ linearLegendreMap L (e.symm (b, z))) ξ δξ = 0 := by
    intro b hb ξ hξ δξ
    have hy_tgt : (b, ξ) ∈ e.target := by rw [he_target]; exact ⟨hb, hξ⟩
    let u := e.symm (b, ξ)
    have hu_src : u ∈ e.source := e.map_target hy_tgt
    have hu_U : u ∈ U := he_src_U hu_src
    have hΦu : Φ u = (b, ξ) := by rw [← he_app]; exact e.right_inv hy_tgt
    have hL2u : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds hu_U)).of_le (by simp)
    have hsurj_u : Function.Surjective (fderiv ℝ Φ u) := fun z ↦
      ⟨fderiv ℝ e.symm (Φ u) z, congr_arg (· z) (hderiv_inv u hu_src).1⟩
    let Y := fderiv ℝ e.symm (b, ξ) (0, δξ)
    have hdΦY : fderiv ℝ Φ u Y = (0, δξ) := by
      have h1 := congr_arg (· (0, δξ)) (hderiv_inv u hu_src).1
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hΦu] at h1; exact h1
    have hπ0 : cotangentRestrictCLM W (fderiv ℝ (linearLegendreMap L) u Y) = 0 := by
      rw [(hasFDerivAt_adaptedLegendreMap W projK₀ hL2u).fderiv] at hdΦY
      exact (Prod.ext_iff.mp hdΦY).1
    have hdLY : fderiv ℝ (linearLegendreMap L) u Y = 0 :=
      cotangentRestrict_injOn_range_fderiv_linearLegendreMap hL2u hW
        ((hrank u hu_U).trans (hrank u₀ hu₀).symm) hsurj_u hπ0
    refine ⟨by rw [← ker_fderiv_linearLegendreMap hL2u]; exact LinearMap.mem_ker.mpr hdLY, ?_⟩
    rw [fderiv_comp_symm_slice he_symm_smooth hy_tgt
      (hasFDerivAt_linearLegendreMap hL2u).differentiableAt δξ]; exact hdLY
  have hvert_eq : ∀ u ∈ e.source, vertNullSubspace L u =
      Submodule.map (fderiv ℝ e.symm (Φ u)).toLinearMap
        ((⊥ : Submodule ℝ (E × StrongDual ℝ W)).prod ⊤) := by
    intro u hu
    have hΦu_V : Φ u ∈ V := he_target ▸ e.map_source hu
    have hsymm_u : e.symm (Φ u) = u := by rw [← he_app]; exact e.left_inv hu
    have hle : Submodule.map (fderiv ℝ e.symm (Φ u)).toLinearMap
        ((⊥ : Submodule ℝ (E × StrongDual ℝ W)).prod ⊤) ≤ vertNullSubspace L u := by
      rintro _ ⟨⟨b₀, δξ⟩, hmem, rfl⟩
      rcases (Submodule.mem_bot ℝ).mp (Submodule.mem_prod.mp hmem).1 with rfl
      have h1 := (hfiber_null (Φ u).1 hΦu_V.1 (Φ u).2 hΦu_V.2 δξ).1
      rwa [Prod.eta (Φ u), hsymm_u] at h1
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hinj_symm : Function.Injective (fderiv ℝ e.symm (Φ u)).toLinearMap :=
      Function.LeftInverse.injective fun z ↦ congr_arg (· z) (hderiv_inv u hu).1
    let e_bot_top : hessianKer L u₀ ≃ₗ[ℝ]
        ↥((⊥ : Submodule ℝ (E × StrongDual ℝ W)).prod (⊤ : Submodule ℝ (hessianKer L u₀))) :=
      LinearEquiv.ofBijective
        ((LinearMap.inr ℝ (E × StrongDual ℝ W) (hessianKer L u₀)).codRestrict _ fun _ ↦ by simp)
        ⟨fun _ _ h ↦ (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2,
          fun ⟨⟨_, ξ⟩, hX⟩ ↦ ⟨ξ, Subtype.ext (Prod.ext
            ((Submodule.mem_bot ℝ).mp (Submodule.mem_prod.mp hX).1).symm rfl)⟩⟩
    rw [(Submodule.equivMapOfInjective _ hinj_symm _).finrank_eq.symm, ← e_bot_top.finrank_eq,
      finrank_vertNullSubspace, hrank u (he_src_U hu), hrank u₀ hu₀]
  have hfiber_iff : ∀ x ∈ e.source, ∀ y ∈ e.source,
      linearLegendreMap L x = linearLegendreMap L y ↔ (Φ x).1 = (Φ y).1 := by
    intro x hx y hy
    refine ⟨fun hxy ↦ by simp only [Φ, adaptedLegendreMap_apply, hxy], fun hfst ↦ ?_⟩
    have hxV : Φ x ∈ V := he_target ▸ e.map_source hx
    have hyV : Φ y ∈ V := he_target ▸ e.map_source hy
    have hsub_t : ∀ ξ ∈ V_fiber, ((Φ x).1, ξ) ∈ e.target := fun ξ hξ ↦ by
      rw [he_target]; exact ⟨hxV.1, hξ⟩
    have hconst := eq_on_ball_of_fderiv_symm_slice_eq_zero he_symm_smooth hsub_t
      (fun ξ hξ ↦ (hasFDerivAt_linearLegendreMap
        ((hL.contDiffAt (hU.mem_nhds (he_src_U (e.map_target (hsub_t ξ hξ))))).of_le
          (by simp))).differentiableAt)
      (fun ξ hξ δξ ↦ by
        rw [← fderiv_comp_symm_slice he_symm_smooth (hsub_t ξ hξ)
          (hasFDerivAt_linearLegendreMap ((hL.contDiffAt (hU.mem_nhds (he_src_U
            (e.map_target (hsub_t ξ hξ))))).of_le (by simp))).differentiableAt δξ]
        exact (hfiber_null (Φ x).1 hxV.1 ξ hξ δξ).2) hxV.2 hyV.2
    have hx_eq : e.symm ((Φ x).1, (Φ x).2) = x := by
      rw [Prod.eta (Φ x), ← he_app]; exact e.left_inv hx
    have hy_eq : e.symm ((Φ x).1, (Φ y).2) = y := by
      rw [hfst, Prod.eta (Φ y), ← he_app]; exact e.left_inv hy
    rwa [hx_eq, hy_eq] at hconst
  exact ⟨r, e, hr, Metric.isConnected_ball hr, convex_ball _ _, convex_ball _ _, he_coe, hu₀_src,
    he_src_U, he_target, he_coe ▸ hΦ_inf.mono he_src_U, he_symm_smooth, hderiv_inv, hfiber_null,
    hvert_eq, hfiber_iff⟩

/-- Bundled local adapted Legendre chart, smooth section `σ`, cotangent graph `ψ`, basis `bK`, and
primary constraint functions `γ₀` around `u₀ ∈ U`. -/
theorem exists_local_chart_pkg {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ} (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀)
    {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (W : Submodule ℝ E) (_ : IsCompl (hessianKer L u₀) W)
      (projK₀ : E →L[ℝ] hessianKer L u₀) (r : ℝ)
      (e : OpenPartialHomeomorph (E × E) ((E × StrongDual ℝ W) × hessianKer L u₀))
      (_ : Module.Basis (Fin N₀) ℝ (hessianKer L u₀))
      (σ : E × StrongDual ℝ W → E × E) (ψ : E × StrongDual ℝ W → StrongDual ℝ E)
      (γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ),
      let Φ := adaptedLegendreMap L W projK₀
      let V_base := Metric.ball (Φ u₀).1 r
      let V_fiber := Metric.ball (Φ u₀).2 r
      let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
      LinearMap.ker projK₀.toLinearMap = W ∧ 0 < r ∧
      (e : E × E → ((E × StrongDual ℝ W) × hessianKer L u₀)) = Φ ∧
      u₀ ∈ e.source ∧ e.source ⊆ U ∧ e.target = V_base ×ˢ V_fiber ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ u ∈ e.source,
        (fderiv ℝ Φ u).comp (fderiv ℝ e.symm (Φ u)) = ContinuousLinearMap.id ℝ _ ∧
        (fderiv ℝ e.symm (Φ u)).comp (fderiv ℝ Φ u) = ContinuousLinearMap.id ℝ _) ∧
      (∀ b ∈ V_base, ∀ ξ ∈ V_fiber, ∀ δξ : hessianKer L u₀,
        fderiv ℝ e.symm (b, ξ) (0, δξ) ∈ vertNullSubspace L (e.symm (b, ξ))) ∧
      (∀ u ∈ e.source, vertNullSubspace L u =
        Submodule.map (fderiv ℝ e.symm (Φ u)).toLinearMap
          ((⊥ : Submodule ℝ (E × StrongDual ℝ W)).prod ⊤)) ∧
      (∀ x ∈ e.source, ∀ y ∈ e.source,
        linearLegendreMap L x = linearLegendreMap L y ↔ (Φ x).1 = (Φ y).1) ∧
      IsOpen V_base ∧ IsOpen V_cot ∧ ContDiffOn ℝ ∞ σ V_base ∧ MapsTo σ V_base e.source ∧
      (∀ u ∈ e.source,
        linearLegendreMap L (σ (cotangentRestrictCLM W (linearLegendreMap L u))) =
          linearLegendreMap L u) ∧
      ContDiffOn ℝ ∞ ψ V_base ∧ (∀ b ∈ V_base, (ψ b).comp W.subtypeL = b.2) ∧
      (∀ p ∈ e.target, linearLegendreMap L (e.symm p) = (p.1.1, ψ p.1)) ∧
      linearLegendreMap L '' e.source = {s ∈ V_cot | s.2 = ψ (cotangentRestrictCLM W s)} ∧
      (∀ i, ContDiffOn ℝ ∞ (γ₀ i) V_cot) ∧
      linearLegendreMap L '' e.source = {s ∈ V_cot | ∀ i, γ₀ i s = 0} ∧
      (∀ s ∈ V_cot, LinearIndependent ℝ (fun i ↦ fderiv ℝ (γ₀ i) s)) ∧
      (∀ u ∈ e.source, LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap =
        ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (hessianKer L u₀)
  let projK₀ : E →L[ℝ] hessianKer L u₀ :=
    ((hessianKer L u₀).projectionOnto W hW).toContinuousLinearMap
  have hker : LinearMap.ker projK₀.toLinearMap = W := Submodule.ker_projectionOnto hW
  obtain ⟨r, e, hr, -, -, -, he_coe, hu₀_src, he_src_U, he_target, -, he_symm_smooth,
      hderiv_inv, hfiber_null, hvert_eq, hfiber_iff⟩ :=
    exists_adaptedLegendreChart hU hL hrank hu₀ hW projK₀ hker
  have he_app (x : E × E) : e x = adaptedLegendreMap L W projK₀ x := congr_fun he_coe x
  let V_base := Metric.ball (adaptedLegendreMap L W projK₀ u₀).1 r
  let V_fiber := Metric.ball (adaptedLegendreMap L W projK₀ u₀).2 r
  let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
  have hV_base_open : IsOpen V_base := Metric.isOpen_ball
  have hV_cot_open : IsOpen V_cot := hV_base_open.preimage (cotangentRestrictCLM W).continuous
  let ξ₀ : hessianKer L u₀ := (adaptedLegendreMap L W projK₀ u₀).2
  have hslice_maps : MapsTo (fun b : E × StrongDual ℝ W ↦ (b, ξ₀)) V_base e.target :=
    fun b hb ↦ by rw [he_target]; exact ⟨hb, Metric.mem_ball_self hr⟩
  let σ : E × StrongDual ℝ W → E × E := fun b ↦ e.symm (b, ξ₀)
  have hσ_smooth : ContDiffOn ℝ ∞ σ V_base :=
    he_symm_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn hslice_maps
  have hσ_maps : MapsTo σ V_base e.source := fun _ hb ↦ e.map_target (hslice_maps hb)
  let ψ : E × StrongDual ℝ W → StrongDual ℝ E := fun b ↦ (linearLegendreMap L (σ b)).2
  have hψ_smooth : ContDiffOn ℝ ∞ ψ V_base :=
    (contDiff_snd.comp_contDiffOn (contDiffOn_linearLegendreMap hU hL (by simp))).comp
      hσ_smooth (hσ_maps.mono_right he_src_U)
  have hψ_slice : ∀ b ∈ V_base, linearLegendreMap L (σ b) = (b.1, ψ b) ∧
      (ψ b).comp W.subtypeL = b.2 := fun b hb ↦ by
    have hrt : adaptedLegendreMap L W projK₀ (σ b) = (b, ξ₀) := by
      rw [← he_app]; exact e.right_inv (hslice_maps hb)
    rcases Prod.ext_iff.mp (Prod.ext_iff.mp hrt).1 with ⟨hq, hpW⟩
    exact ⟨Prod.ext ((linearLegendreMap_fst L _).trans hq) rfl, hpW⟩
  have hψ_target : ∀ p ∈ e.target, linearLegendreMap L (e.symm p) = (p.1.1, ψ p.1) := by
    rintro ⟨b, ξ⟩ hp
    rcases (he_target ▸ hp : (b, ξ) ∈ V_base ×ˢ V_fiber) with ⟨hb, _⟩
    have heq_FL : linearLegendreMap L (e.symm (b, ξ)) = linearLegendreMap L (σ b) := by
      refine (hfiber_iff _ (e.map_target hp) _ (hσ_maps hb)).mpr ?_
      have hr₁ : adaptedLegendreMap L W projK₀ (e.symm (b, ξ)) = (b, ξ) := by
        rw [← he_app]; exact e.right_inv hp
      have hr₂ : adaptedLegendreMap L W projK₀ (σ b) = (b, ξ₀) := by
        rw [← he_app]; exact e.right_inv (hslice_maps hb)
      rw [hr₁, hr₂]
    rw [heq_FL, (hψ_slice b hb).1]
  have hFL_u_eq : ∀ u ∈ e.source, cotangentRestrictCLM W (linearLegendreMap L u) ∈ V_base ∧
      (linearLegendreMap L u).2 = ψ (cotangentRestrictCLM W (linearLegendreMap L u)) := by
    intro u hu
    have hmem_t : e u ∈ e.target := e.map_source hu
    have h1 : cotangentRestrictCLM W (linearLegendreMap L u) = (e u).1 := by
      rw [he_app, adaptedLegendreMap_apply]
    have h2 := congr_arg Prod.snd (hψ_target (e u) hmem_t)
    rw [e.left_inv hu, ← h1] at h2
    exact ⟨by rw [h1]; exact (he_target ▸ hmem_t).1, h2⟩
  have hσ_sec : ∀ u ∈ e.source,
      linearLegendreMap L (σ (cotangentRestrictCLM W (linearLegendreMap L u))) =
        linearLegendreMap L u := fun u hu ↦ by
    rw [(hψ_slice _ (hFL_u_eq u hu).1).1, ← (hFL_u_eq u hu).2, cotangentRestrictCLM_apply]
  have himg_graph : linearLegendreMap L '' e.source =
      {s ∈ V_cot | s.2 = ψ (cotangentRestrictCLM W s)} := by
    ext s; refine ⟨fun ⟨u, hu, hsu⟩ ↦ hsu ▸ hFL_u_eq u hu, fun ⟨hs_cot, hs_eq⟩ ↦
      ⟨σ (cotangentRestrictCLM W s), hσ_maps hs_cot, by
        rw [(hψ_slice _ hs_cot).1]; exact Prod.ext rfl hs_eq.symm⟩⟩
  let bK : Module.Basis (Fin N₀) ℝ (hessianKer L u₀) :=
    Module.finBasisOfFinrankEq ℝ (hessianKer L u₀) (hrank u₀ hu₀)
  let γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ := fun i ↦ localPrimaryConstraintFun ψ (bK i : E)
  have hγ₀_eq (i : Fin N₀) : γ₀ i = fun x ↦ (x.2 - ψ (cotangentRestrictCLM W x)) (bK i : E) :=
    funext (localPrimaryConstraintFun_def ψ (bK i : E))
  have hγ₀_smooth : ∀ i, ContDiffOn ℝ ∞ (γ₀ i) V_cot := fun i ↦ by
    rw [hγ₀_eq i]
    exact (ContinuousLinearMap.apply ℝ ℝ (bK i : E)).contDiff.comp_contDiffOn
      (contDiff_snd.contDiffOn.sub (hψ_smooth.comp (cotangentRestrictCLM W).contDiff.contDiffOn
        fun _ hs ↦ hs))
  have himg_zero : linearLegendreMap L '' e.source = {s ∈ V_cot | ∀ i, γ₀ i s = 0} := by
    rw [himg_graph]; ext s
    refine ⟨fun ⟨hs, hseq⟩ ↦ ⟨hs, fun i ↦ ?_⟩, fun ⟨hs, hzero⟩ ↦ ⟨hs, ?_⟩⟩
    · rw [hγ₀_eq i]; dsimp only; rw [hseq, sub_self, zero_apply]
    · refine sub_eq_zero.mp (ContinuousLinearMap.ext fun x ↦ ?_)
      let α := s.2 - ψ (cotangentRestrictCLM W s)
      have hαK : ∀ z ∈ hessianKer L u₀, α z = 0 := fun z hz ↦ by
        have hrepr := congr_arg (hessianKer L u₀).subtype (bK.sum_repr ⟨z, hz⟩).symm
        simp only [map_sum, map_smul, Submodule.coe_subtype] at hrepr
        rw [hrepr, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_eq_zero]
        exact Or.inr (by simpa [α, hγ₀_eq i] using hzero i)
      rcases Submodule.mem_sup.mp (hW.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ _) with
        ⟨z, hz, w, hw, rfl⟩
      have hw0 : α w = 0 := by
        change s.2 w - (ψ (cotangentRestrictCLM W s)).comp W.subtypeL ⟨w, hw⟩ = 0
        rw [(hψ_slice _ hs).2]; exact sub_self _
      change α (z + w) = 0; rw [map_add, hαK z hz, hw0, add_zero]
  have hfderiv_γ₀_vert : ∀ s ∈ V_cot, ∀ (i : Fin N₀) (η : StrongDual ℝ E),
      η.comp W.subtypeL = 0 → fderiv ℝ (γ₀ i) s (0, η) = η (bK i : E) := by
    intro s hs i η hηW
    have hψ_at : DifferentiableAt ℝ ψ (cotangentRestrictCLM W s) :=
      (hψ_smooth.contDiffAt (hV_base_open.mem_nhds hs)).differentiableAt (by simp)
    have hγ_hd : HasFDerivAt (fun x ↦ (x.2 - ψ (cotangentRestrictCLM W x)) (bK i : E))
        ((ContinuousLinearMap.apply ℝ ℝ (bK i : E)).comp
          (ContinuousLinearMap.snd ℝ E (StrongDual ℝ E) -
            (fderiv ℝ ψ (cotangentRestrictCLM W s)).comp (cotangentRestrictCLM W))) s :=
      (ContinuousLinearMap.apply ℝ ℝ (bK i : E)).hasFDerivAt.comp s
        (hasFDerivAt_snd.sub (hψ_at.hasFDerivAt.comp s (cotangentRestrictCLM W).hasFDerivAt))
    rw [hγ₀_eq i, hγ_hd.fderiv]
    simp [show cotangentRestrictCLM W (0, η) = 0 from Prod.ext rfl hηW]
  let η_dual : Fin N₀ → StrongDual ℝ E := fun j ↦ (bK.coord j).toContinuousLinearMap.comp projK₀
  have hdual : ∀ s ∈ V_cot, ∀ i j : Fin N₀,
      fderiv ℝ (γ₀ i) s (0, η_dual j) = if i = j then 1 else 0 := fun s hs i j ↦ by
    have hηW : (η_dual j).comp W.subtypeL = 0 := by
      ext ⟨w, hw⟩; simp [η_dual, show projK₀ w = 0 from LinearMap.mem_ker.mp (hker ▸ hw)]
    rw [hfderiv_γ₀_vert s hs i (η_dual j) hηW]
    change bK.coord j ((hessianKer L u₀).projectionOnto W hW (bK i)) = _
    rw [Submodule.projectionOnto_apply_left hW (bK i), Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  have hγ₀_li : ∀ s ∈ V_cot, LinearIndependent ℝ (fun i ↦ fderiv ℝ (γ₀ i) s) := fun s hs ↦
    Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
      have hev := congr_arg (ContinuousLinearMap.apply ℝ ℝ (0, η_dual j)) hc
      simpa [map_sum, smul_eq_mul, hdual s hs] using hev
  have hrange_ker : ∀ u ∈ e.source,
      LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap =
        ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap := by
    intro u hu
    have hs_mem : linearLegendreMap L u ∈ {s ∈ V_cot | ∀ i, γ₀ i s = 0} :=
      himg_zero ▸ ⟨u, hu, rfl⟩
    have hL2u : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds (he_src_U hu))).of_le (by simp)
    have hle : LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap ≤
        ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap := by
      rintro _ ⟨Y, rfl⟩
      refine (Submodule.mem_iInf _).mpr fun i ↦ LinearMap.mem_ker.mpr ?_
      have hev0 : γ₀ i ∘ linearLegendreMap L =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
        filter_upwards [e.open_source.mem_nhds hu] with x hx
        exact (himg_zero ▸ ⟨x, hx, rfl⟩ :
          linearLegendreMap L x ∈ {s ∈ V_cot | ∀ j, γ₀ j s = 0}).2 i
      have hγ_d : DifferentiableAt ℝ (γ₀ i) (linearLegendreMap L u) :=
        ((hγ₀_smooth i).contDiffAt (hV_cot_open.mem_nhds hs_mem.1)).differentiableAt (by simp)
      have hcomp := (hγ_d.hasFDerivAt.comp u (hasFDerivAt_linearLegendreMap hL2u)).fderiv
      rw [← (hasFDerivAt_linearLegendreMap hL2u).fderiv] at hcomp
      have h0 := hev0.fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv
      simpa using congr_arg (fun α : StrongDual ℝ (E × E) ↦ α Y) (hcomp.symm.trans h0)
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    let evMap : (E × StrongDual ℝ E) →ₗ[ℝ] (Fin N₀ → ℝ) :=
      LinearMap.pi fun i ↦ (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap
    have hsurj_ev : Function.Surjective evMap := fun y ↦ ⟨(0, ∑ j, y j • η_dual j),
      funext fun i ↦ by
        let L_i : StrongDual ℝ E →ₗ[ℝ] ℝ :=
          (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap.comp
            (LinearMap.inr ℝ E (StrongDual ℝ E))
        change L_i (∑ j, y j • η_dual j) = y i
        simp [L_i, map_sum, hdual _ hs_mem.1 i]⟩
    have hker_ev : LinearMap.ker evMap =
        ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap := by
      ext v; simp [evMap, funext_iff]
    have hrn := LinearMap.finrank_range_add_finrank_ker evMap
    rw [LinearMap.range_eq_top.mpr hsurj_ev, finrank_top, Module.finrank_pi, Fintype.card_fin,
      hker_ev, Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq] at hrn
    have hrn_dL := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (linearLegendreMap L) u).toLinearMap
    rw [ker_fderiv_linearLegendreMap hL2u, finrank_vertNullSubspace, hrank u (he_src_U hu),
      Module.finrank_prod] at hrn_dL
    omega
  exact ⟨W, hW, projK₀, r, e, bK, σ, ψ, γ₀, hker, hr, he_coe, hu₀_src, he_src_U, he_target,
    he_symm_smooth, hderiv_inv, fun b hb ξ hξ δξ ↦ (hfiber_null b hb ξ hξ δξ).1, hvert_eq,
    hfiber_iff, hV_base_open, hV_cot_open, hσ_smooth, hσ_maps, hσ_sec, hψ_smooth,
    fun b hb ↦ (hψ_slice b hb).2, hψ_target, himg_graph, hγ₀_smooth, himg_zero, hγ₀_li,
    hrange_ker⟩

/-- Local graph, smooth section `σ`, and `N₀` smooth primary constraints `γ₀` around `u₀ ∈ U`. -/
theorem exists_local_primaryConstraints {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    (hL : ContDiffOn ℝ ∞ L U) {N₀ : ℕ} (hrank : ∀ u ∈ U, Module.finrank ℝ (hessianKer L u) = N₀)
    {u₀ : E × E} (hu₀ : u₀ ∈ U) :
    ∃ (U₀ : Set (E × E)) (W : Submodule ℝ E) (V_base : Set (E × StrongDual ℝ W))
      (σ : E × StrongDual ℝ W → E × E) (ψ : E × StrongDual ℝ W → StrongDual ℝ E)
      (γ₀ : Fin N₀ → E × StrongDual ℝ E → ℝ),
      let V_cot := {s : E × StrongDual ℝ E | cotangentRestrictCLM W s ∈ V_base}
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ U₀ ⊆ U ∧ IsCompl (hessianKer L u₀) W ∧
      IsOpen V_base ∧ IsOpen V_cot ∧ ContDiffOn ℝ ∞ σ V_base ∧ MapsTo σ V_base U₀ ∧
      (∀ u ∈ U₀,
        linearLegendreMap L (σ (cotangentRestrictCLM W (linearLegendreMap L u))) =
          linearLegendreMap L u) ∧
      ContDiffOn ℝ ∞ ψ V_base ∧ (∀ b ∈ V_base, (ψ b).comp W.subtypeL = b.2) ∧
      linearLegendreMap L '' U₀ = {s ∈ V_cot | s.2 = ψ (cotangentRestrictCLM W s)} ∧
      (∀ i, ContDiffOn ℝ ∞ (γ₀ i) V_cot) ∧
      linearLegendreMap L '' U₀ = {s ∈ V_cot | ∀ i, γ₀ i s = 0} ∧
      (∀ s ∈ V_cot, LinearIndependent ℝ (fun i ↦ fderiv ℝ (γ₀ i) s)) ∧
      (∀ u ∈ U₀, LinearMap.range (fderiv ℝ (linearLegendreMap L) u).toLinearMap =
        ⨅ i, LinearMap.ker (fderiv ℝ (γ₀ i) (linearLegendreMap L u)).toLinearMap) := by
  obtain ⟨W, hW, projK₀, r, e, -, σ, ψ, γ₀, -, -, -, hu₀_src, he_src_U, -, -, -, -, -, -,
      hV_base_open, hV_cot_open, hσ_smooth, hσ_maps, hσ_sec, hψ_smooth, hψ_comp, -, himg_graph,
      hγ₀_smooth, himg_zero, hγ₀_li, hrange_ker⟩ := exists_local_chart_pkg hU hL hrank hu₀
  exact ⟨e.source, W, Metric.ball (adaptedLegendreMap L W projK₀ u₀).1 r, σ, ψ, γ₀,
    e.open_source, hu₀_src, he_src_U, hW, hV_base_open, hV_cot_open, hσ_smooth, hσ_maps, hσ_sec,
    hψ_smooth, hψ_comp, himg_graph, hγ₀_smooth, himg_zero, hγ₀_li, hrange_ker⟩

end AdaptedLegendreChartIFT

end Papers.arxiv_2006_02614
