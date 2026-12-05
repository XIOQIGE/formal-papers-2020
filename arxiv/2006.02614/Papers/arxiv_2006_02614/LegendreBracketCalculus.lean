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

public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import Papers.arxiv_2006_02614.PhaseSpaceDefs

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fundamental Legendre Lie-Bracket Calculus and Cutoff Restrictions

Differential-geometric calculus for the Legendre map `linearLegendreMap L`, Lie-bracket
pushforward criteria, congruence modulo `vertNullSubspace L`, and finite-dimensional open
restrictions for `IsVertNullNormalizerOn` and `IsOmegaLBarKerSectionOn`, under standard Lean
axioms.

## Main declarations

- **Fundamental Legendre Lie-bracket calculus**: `contDiffAt_linearLegendreMap`,
  `contDiffOn_linearLegendreMap`, `fderiv_fderiv_linearLegendreMap_vertNull_eq_lieBracket`,
  `lieBracket_mem_vertNullSubspace_iff_fderiv_pushforward_eq_zero`,
  `isVertNullInvariantFunOn_lagrangianLinearEnergy`,
  `isVertNullNormalizerOn_of_isVertNullSectionOn`, `isVertNullNormalizerOn_congr`,
  `fderiv_linearLegendreMap_eq_of_vertNullEquivOn`, `isLegendreProjectableVecOn_congr`,
  `lieBracket_vertNullNormalizer_of_contDiffOn`, `lieBracket_vertNull_mem_of_pushforward_comp`,
  `finrank_vertNullSubspace`, `fderiv_comp_symm_slice`,
  `eq_on_ball_of_fderiv_symm_slice_eq_zero`.
- **Cutoff restrictions**: `exists_smooth_cutoff`, `IsVertNullNormalizerOn.mono_open`,
  `IsOmegaLBarKerSectionOn.mono_open`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`):
- Function invariance (`Gf = 0`) and energy projectability (`\label{Gf}`, line 2002):
  `isVertNullInvariantFunOn_lagrangianLinearEnergy`.

## Formalization notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff

/-! ### 1. Fundamental Legendre calculus and Lie-bracket identity -/

section FundamentalLegendreCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise `C^m` smoothness of `linearLegendreMap L` when `L` is `C^n` at `u` (`m + 1 ≤ n`). -/
theorem contDiffAt_linearLegendreMap {L : E × E → ℝ} {u : E × E} {m n : ℕ∞ω}
    (hL : ContDiffAt ℝ n L u) (hmn : m + 1 ≤ n) :
    ContDiffAt ℝ m (linearLegendreMap L) u := by
  have hsnd : ContDiffAt ℝ m (fun x : E × E ↦ (linearLegendreMap L x).2) u := by
    rw [show (fun x : E × E ↦ (linearLegendreMap L x).2) =
        fun x : E × E ↦ fderiv ℝ (fun v ↦ L (x.1, v)) x.2 from funext (linearLegendreMap_snd L)]
    exact ContDiffAt.fderiv
      (hL.comp (u, u.2) ((contDiffAt_fst.comp (u, u.2) contDiffAt_fst).prodMk contDiffAt_snd))
      contDiffAt_snd hmn
  rw [show linearLegendreMap L = fun x : E × E ↦ (x.1, (linearLegendreMap L x).2) from
    funext fun x ↦ Prod.ext (linearLegendreMap_fst L x) rfl]
  exact contDiffAt_fst.prodMk hsnd

/-- Domain `C^m` smoothness of `linearLegendreMap L` on an open set `U` (`m + 1 ≤ n`). -/
theorem contDiffOn_linearLegendreMap {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U)
    {m n : ℕ∞ω} (hL : ContDiffOn ℝ n L U) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (linearLegendreMap L) U :=
  fun _ hu ↦ (contDiffAt_linearLegendreMap (hL.contDiffAt (hU.mem_nhds hu)) hmn).contDiffWithinAt

/-- Fundamental Legendre Lie-bracket identity: along any differentiable vertical-null section `G`,
the directional derivative of `x ↦ d(FL)_x (X x)` equals `d(FL)_u ([G, X] u)`. -/
theorem fderiv_fderiv_linearLegendreMap_vertNull_eq_lieBracket {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {X G : E × E → E × E}
    (hX : DifferentiableOn ℝ X U) (hG : DifferentiableOn ℝ G U)
    (hG_null : IsVertNullSectionOn L U G) {u : E × E} (hu : u ∈ U) :
    fderiv ℝ (fun x ↦ fderiv ℝ (linearLegendreMap L) x (X x)) u (G u) =
      fderiv ℝ (linearLegendreMap L) u (VectorField.lieBracket ℝ G X u) := by
  have hnhds : U ∈ 𝓝 u := hU.mem_nhds hu
  have hFL2 : ContDiffAt ℝ 2 (linearLegendreMap L) u :=
    contDiffAt_linearLegendreMap (hL.contDiffAt hnhds) (by norm_num)
  have hcomm := VectorField.fderiv_apply_lieBracket hFL2 (by simp)
    (hG.differentiableAt hnhds) (hX.differentiableAt hnhds)
  have hzero_ev : (fun x ↦ fderiv ℝ (linearLegendreMap L) x (G x)) =ᶠ[𝓝 u]
      fun _ ↦ (0 : E × StrongDual ℝ E) := by
    filter_upwards [hnhds] with x hx
    exact LinearMap.mem_ker.mp (by
      rw [ker_fderiv_linearLegendreMap ((hL.contDiffAt (hU.mem_nhds hx)).of_le (by norm_num))]
      exact isVertNullSectionOn_iff.mp hG_null x hx)
  rw [hcomm, hzero_ev.fderiv_eq, (hasFDerivAt_const (𝕜 := ℝ) (0 : E × StrongDual ℝ E) u).fderiv,
    zero_apply, sub_zero]

/-- Criterion `[G, X](u) ∈ vertNullSubspace L u ↔ d_G (d(FL)(X))(u) = 0`. -/
theorem lieBracket_mem_vertNullSubspace_iff_fderiv_pushforward_eq_zero {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {X G : E × E → E × E}
    (hX : DifferentiableOn ℝ X U) (hG : DifferentiableOn ℝ G U)
    (hG_null : IsVertNullSectionOn L U G) {u : E × E} (hu : u ∈ U) :
    VectorField.lieBracket ℝ G X u ∈ vertNullSubspace L u ↔
      fderiv ℝ (fun x ↦ fderiv ℝ (linearLegendreMap L) x (X x)) u (G u) = 0 := by
  have hL2 : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hU.mem_nhds hu)).of_le (by norm_num)
  rw [fderiv_fderiv_linearLegendreMap_vertNull_eq_lieBracket hU hL hX hG hG_null hu,
    ← ker_fderiv_linearLegendreMap hL2, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- `lagrangianLinearEnergy L` is invariant along `vertNullSubspace L` (`G E = 0`). -/
theorem isVertNullInvariantFunOn_lagrangianLinearEnergy {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 2 L U) :
    IsVertNullInvariantFunOn L U (lagrangianLinearEnergy L) := by
  have hE_diff : DifferentiableOn ℝ (lagrangianLinearEnergy L) U := fun u hu ↦ by
    have hL2 : ContDiffAt ℝ 2 L u := hL.contDiffAt (hU.mem_nhds hu)
    have hraw : DifferentiableAt ℝ (lagrangianLinearEnergy L) u := by
      rw [show lagrangianLinearEnergy L = fun x ↦ (linearLegendreMap L x).2 x.2 - L x from
        funext (lagrangianLinearEnergy_def L)]
      exact (((hasFDerivAt_linearLegendreMap hL2).differentiableAt.snd).clm_apply
        differentiableAt_snd).sub (hL2.differentiableAt two_ne_zero)
    exact hraw.differentiableWithinAt
  refine isVertNullInvariantFunOn_iff.mpr ⟨hU, hE_diff, fun u hu v hv ↦ ?_⟩
  rcases mem_vertNullSubspace_iff.mp hv with ⟨hv1, hv2⟩
  rw [show v = (0, v.2) from Prod.ext hv1 rfl]
  exact fderiv_lagrangianLinearEnergy_vertNull (hL.contDiffAt (hU.mem_nhds hu))
    (by rwa [← hessianKer_def])

/-- Every differentiable vertical-null section `G` normalizes `vertNullSubspace L`. -/
theorem isVertNullNormalizerOn_of_isVertNullSectionOn {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {G : E × E → E × E}
    (hG_diff : DifferentiableOn ℝ G U) (hG : IsVertNullSectionOn L U G) :
    IsVertNullNormalizerOn L U G :=
  isVertNullNormalizerOn_iff.mpr ⟨hU, hG_diff, fun _ hG'_diff hG' u hu ↦
    lieBracket_mem_vertNullSubspace hU hL hG_diff hG'_diff
      (isVertNullSectionOn_iff.mp hG) (isVertNullSectionOn_iff.mp hG') u hu⟩

/-- Equivalence modulo `vertNullSubspace L` preserves `IsVertNullNormalizerOn` (`T̄P_L / G`). -/
theorem isVertNullNormalizerOn_congr {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) {X Y : E × E → E × E}
    (hX_diff : DifferentiableOn ℝ X U) (hY_diff : DifferentiableOn ℝ Y U)
    (hXY : VertNullEquivOn L U X Y) :
    IsVertNullNormalizerOn L U X ↔ IsVertNullNormalizerOn L U Y := by
  have haux {A B : E × E → E × E} (hA : DifferentiableOn ℝ A U) (hB : DifferentiableOn ℝ B U)
      (hAB : VertNullEquivOn L U A B) (hn : IsVertNullNormalizerOn L U B) :
      IsVertNullNormalizerOn L U A :=
    isVertNullNormalizerOn_iff.mpr ⟨hU, hA, fun G hG_diff hG u hu ↦ by
      have hd : VectorField.lieBracket ℝ A G u = VectorField.lieBracket ℝ B G u +
          VectorField.lieBracket ℝ (fun x ↦ A x - B x) G u := by
        have hsub : HasFDerivAt (fun x ↦ A x - B x) (fderiv ℝ A u - fderiv ℝ B u) u :=
          (hA.differentiableAt (hU.mem_nhds hu)).hasFDerivAt.sub
            (hB.differentiableAt (hU.mem_nhds hu)).hasFDerivAt
        simp only [VectorField.lieBracket, hsub.fderiv, map_sub, sub_apply]; abel
      rw [hd]
      exact Submodule.add_mem _ ((isVertNullNormalizerOn_iff.mp hn).2.2 G hG_diff hG u hu)
        (lieBracket_mem_vertNullSubspace hU hL (hA.sub hB) hG_diff
          (vertNullEquivOn_iff.mp hAB) (isVertNullSectionOn_iff.mp hG) u hu)⟩
  exact ⟨haux hY_diff hX_diff (vertNullEquivOn_symm hXY), haux hX_diff hY_diff hXY⟩

/-- Vector fields equivalent modulo `vertNullSubspace L` have equal Legendre pushforwards. -/
theorem fderiv_linearLegendreMap_eq_of_vertNullEquivOn {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 2 L U) {X Y : E × E → E × E}
    (hXY : VertNullEquivOn L U X Y) {u : E × E} (hu : u ∈ U) :
    fderiv ℝ (linearLegendreMap L) u (X u) = fderiv ℝ (linearLegendreMap L) u (Y u) := by
  have hmem : X u - Y u ∈ LinearMap.ker (fderiv ℝ (linearLegendreMap L) u).toLinearMap := by
    rw [ker_fderiv_linearLegendreMap (hL.contDiffAt (hU.mem_nhds hu))]
    exact vertNullEquivOn_iff.mp hXY u hu
  exact sub_eq_zero.mp (by rw [← map_sub]; exact LinearMap.mem_ker.mp hmem)

/-- `IsLegendreProjectableVecOn` is invariant under equivalence modulo `vertNullSubspace L`. -/
theorem isLegendreProjectableVecOn_congr {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 2 L U) {X Y : E × E → E × E}
    (hXY : VertNullEquivOn L U X Y) :
    IsLegendreProjectableVecOn L U X ↔ IsLegendreProjectableVecOn L U Y := by
  simp only [isLegendreProjectableVecOn_iff]
  refine ⟨fun h u₁ hu₁ u₂ hu₂ hFL ↦ ?_, fun h u₁ hu₁ u₂ hu₂ hFL ↦ ?_⟩
  · rw [← fderiv_linearLegendreMap_eq_of_vertNullEquivOn hU hL hXY hu₁,
      ← fderiv_linearLegendreMap_eq_of_vertNullEquivOn hU hL hXY hu₂]; exact h u₁ hu₁ u₂ hu₂ hFL
  · rw [fderiv_linearLegendreMap_eq_of_vertNullEquivOn hU hL hXY hu₁,
      fderiv_linearLegendreMap_eq_of_vertNullEquivOn hU hL hXY hu₂]; exact h u₁ hu₁ u₂ hu₂ hFL

/-- Jacobi identity consequence: for `C^2` vector fields `X, Y, G` on `U` with `G` vertical-null
and normalized by `X` and `Y`, `[[X, Y], G](u) ∈ vertNullSubspace L u`. -/
theorem lieBracket_vertNullNormalizer_of_contDiffOn {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) {X Y G : E × E → E × E}
    (hX_diff : ContDiffOn ℝ 2 X U) (hY_diff : ContDiffOn ℝ 2 Y U)
    (hG_diff : ContDiffOn ℝ 2 G U) (hG : IsVertNullSectionOn L U G)
    (hX : IsVertNullNormalizerOn L U X) (hY : IsVertNullNormalizerOn L U Y)
    {u : E × E} (hu : u ∈ U) :
    VectorField.lieBracket ℝ (VectorField.lieBracket ℝ X Y) G u ∈ vertNullSubspace L u := by
  have hbr_diff {A : E × E → E × E} (hA : ContDiffOn ℝ 2 A U) :
      DifferentiableOn ℝ (VectorField.lieBracket ℝ A G) U := fun x hx ↦
    (((hA.contDiffAt (hU.mem_nhds hx)).lieBracket_vectorField
      (hG_diff.contDiffAt (hU.mem_nhds hx)) (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).differentiableWithinAt
  have hG1 : DifferentiableOn ℝ G U := hG_diff.differentiableOn (by norm_num)
  have h1 := (isVertNullNormalizerOn_iff.mp hX).2.2 _ (hbr_diff hY_diff)
    (isVertNullSectionOn_iff.mpr ((isVertNullNormalizerOn_iff.mp hY).2.2 G hG1 hG)) u hu
  have h2 := (isVertNullNormalizerOn_iff.mp hY).2.2 _ (hbr_diff hX_diff)
    (isVertNullSectionOn_iff.mpr ((isVertNullNormalizerOn_iff.mp hX).2.2 G hG1 hG)) u hu
  have hleib := VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) (n := 2) (by simp)
    (hX_diff.contDiffAt (hU.mem_nhds hu)) (hY_diff.contDiffAt (hU.mem_nhds hu))
    (hG_diff.contDiffAt (hU.mem_nhds hu))
  have heq : VectorField.lieBracket ℝ (VectorField.lieBracket ℝ X Y) G u =
      VectorField.lieBracket ℝ X (VectorField.lieBracket ℝ Y G) u -
        VectorField.lieBracket ℝ Y (VectorField.lieBracket ℝ X G) u := by
    rw [hleib, add_sub_cancel_right]
  rw [heq]; exact Submodule.sub_mem _ h1 h2

/-- Pushforward characterization for `[G, X] ∈ vertNullSubspace L` along a section `F`. -/
theorem lieBracket_vertNull_mem_of_pushforward_comp {L : E × E → ℝ} {O : Set (E × E)}
    (hO : IsOpen O) (hL : ContDiffOn ℝ 3 L O) {X G : E × E → E × E}
    (hX : DifferentiableOn ℝ X O) (hG_diff : DifferentiableOn ℝ G O)
    (hG : IsVertNullSectionOn L O G) {F : E × StrongDual ℝ E → E × StrongDual ℝ E}
    (hpush : ∀ x ∈ O, fderiv ℝ (linearLegendreMap L) x (X x) = F (linearLegendreMap L x))
    {u : E × E} (hu : u ∈ O) (hF_d : DifferentiableAt ℝ F (linearLegendreMap L u)) :
    VectorField.lieBracket ℝ G X u ∈ vertNullSubspace L u := by
  have hL2u : ContDiffAt ℝ 2 L u := (hL.contDiffAt (hO.mem_nhds hu)).of_le (by norm_num)
  have hev : (fun x ↦ fderiv ℝ (linearLegendreMap L) x (X x)) =ᶠ[𝓝 u]
      F ∘ linearLegendreMap L := by filter_upwards [hO.mem_nhds hu] with x hx; exact hpush x hx
  have hd := (hF_d.hasFDerivAt.comp u (hasFDerivAt_linearLegendreMap hL2u)).fderiv
  rw [← (hasFDerivAt_linearLegendreMap hL2u).fderiv] at hd
  have hGu_ker : fderiv ℝ (linearLegendreMap L) u (G u) = 0 := LinearMap.mem_ker.mp
    (by rw [ker_fderiv_linearLegendreMap hL2u]; exact isVertNullSectionOn_iff.mp hG u hu)
  have h0 : fderiv ℝ (fun x ↦ fderiv ℝ (linearLegendreMap L) x (X x)) u (G u) = 0 := by
    rw [hev.fderiv_eq, hd, ContinuousLinearMap.comp_apply, hGu_ker, map_zero]
  exact (lieBracket_mem_vertNullSubspace_iff_fderiv_pushforward_eq_zero hO hL hX hG_diff hG
    hu).mpr h0

/-- The finite dimension of `vertNullSubspace L u` equals that of `hessianKer L u`. -/
theorem finrank_vertNullSubspace (L : E × E → ℝ) (u : E × E) :
    Module.finrank ℝ (vertNullSubspace L u) = Module.finrank ℝ (hessianKer L u) :=
  (LinearEquiv.ofBijective
    (((LinearMap.inr ℝ E E).comp (hessianKer L u).subtype).codRestrict (vertNullSubspace L u)
      fun _ ↦ by simp)
    ⟨fun _ _ h ↦ Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp h)).2,
      fun ⟨⟨_, v⟩, hX⟩ ↦ ⟨⟨v, (mem_vertNullSubspace_iff.mp hX).2⟩,
        Subtype.ext (Prod.ext (mem_vertNullSubspace_iff.mp hX).1.symm rfl)⟩⟩).finrank_eq.symm

/-- Fiberwise directional derivative of `φ ∘ e.symm` along `K` at `(b, ξ) ∈ e.target`. -/
theorem fderiv_comp_symm_slice {B K F : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph (E × E) (B × K)} (hsymm : ContDiffOn ℝ ∞ e.symm e.target)
    {b : B} {ξ : K} (hmem : (b, ξ) ∈ e.target) {φ : E × E → F}
    (hφ : DifferentiableAt ℝ φ (e.symm (b, ξ))) (δξ : K) :
    fderiv ℝ (fun z ↦ φ (e.symm (b, z))) ξ δξ =
      fderiv ℝ φ (e.symm (b, ξ)) (fderiv ℝ e.symm (b, ξ) (0, δξ)) := by
  have hsymm_d : DifferentiableAt ℝ e.symm (b, ξ) :=
    (hsymm.contDiffAt (e.open_target.mem_nhds hmem)).differentiableAt (by simp)
  have hslice := (hφ.hasFDerivAt.comp ξ
    (hsymm_d.hasFDerivAt.comp ξ ((hasFDerivAt_const b ξ).prodMk (hasFDerivAt_id ξ)))).fderiv
  change fderiv ℝ (φ ∘ e.symm ∘ Prod.mk b) ξ δξ = _; rw [hslice]; rfl

/-- Constancy of `φ ∘ e.symm` along fiber balls `Metric.ball ξ₀ r` when fiber derivatives vanish. -/
theorem eq_on_ball_of_fderiv_symm_slice_eq_zero {B K F : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : OpenPartialHomeomorph (E × E) (B × K)}
    (hsymm : ContDiffOn ℝ ∞ e.symm e.target) {b : B} {ξ₀ : K} {r : ℝ}
    (hsub : ∀ ξ ∈ Metric.ball ξ₀ r, (b, ξ) ∈ e.target) {φ : E × E → F}
    (hφ : ∀ ξ ∈ Metric.ball ξ₀ r, DifferentiableAt ℝ φ (e.symm (b, ξ)))
    (h0 : ∀ ξ ∈ Metric.ball ξ₀ r, ∀ δξ : K,
      fderiv ℝ φ (e.symm (b, ξ)) (fderiv ℝ e.symm (b, ξ) (0, δξ)) = 0)
    {ξ₁ ξ₂ : K} (hξ₁ : ξ₁ ∈ Metric.ball ξ₀ r) (hξ₂ : ξ₂ ∈ Metric.ball ξ₀ r) :
    φ (e.symm (b, ξ₁)) = φ (e.symm (b, ξ₂)) := by
  let g : K → F := fun ξ ↦ φ (e.symm (b, ξ))
  have hg_diff : DifferentiableOn ℝ g (Metric.ball ξ₀ r) := fun ξ hξ ↦
    ((hφ ξ hξ).comp ξ (((hsymm.contDiffAt (e.open_target.mem_nhds (hsub ξ hξ))).differentiableAt
      (by simp)).comp ξ ((differentiableAt_const b).prodMk differentiableAt_id)))
        |>.differentiableWithinAt
  have hg_deriv : ∀ ξ ∈ Metric.ball ξ₀ r, fderivWithin ℝ g (Metric.ball ξ₀ r) ξ = 0 :=
    fun ξ hξ ↦ by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hξ]
      exact ContinuousLinearMap.ext fun δξ ↦
        (fderiv_comp_symm_slice hsymm (hsub ξ hξ) (hφ ξ hξ) δξ).trans (h0 ξ hξ δξ)
  change g ξ₁ = g ξ₂
  exact Convex.is_const_of_fderivWithin_eq_zero (convex_ball ξ₀ r) hg_diff hg_deriv hξ₁ hξ₂

end FundamentalLegendreCalculus

section FiniteDimensionalCutoff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth bump cutoff function `c` equal to `1` near `u` and vanishing outside a closed `K ⊆ U₀`.
-/
theorem exists_smooth_cutoff {U₀ : Set (E × E)} (hU₀ : IsOpen U₀) {u : E × E}
    (hu : u ∈ U₀) :
    ∃ (c : E × E → ℝ) (K : Set (E × E)),
      ContDiff ℝ ∞ c ∧ c =ᶠ[𝓝 u] 1 ∧ IsClosed K ∧ K ⊆ U₀ ∧ ∀ x ∉ K, c x = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₀ u hu
  let χ : ContDiffBump u := ⟨r / 4, r / 2, by linarith, by linarith⟩
  refine ⟨χ, Metric.closedBall u χ.rOut, χ.contDiff, χ.eventuallyEq_one,
    Metric.isClosed_closedBall,
    (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hball,
    fun x hx ↦ χ.zero_of_le_dist (le_of_lt (by simpa [Metric.mem_closedBall] using hx))⟩

private theorem exists_bump_extension_differentiable {U₀ : Set (E × E)} (hU₀ : IsOpen U₀)
    {u : E × E} (hu : u ∈ U₀) {G : E × E → E × E} (hG : DifferentiableOn ℝ G U₀) :
    ∃ (G' : E × E → E × E) (c : E × E → ℝ), Differentiable ℝ G' ∧ G' =ᶠ[𝓝 u] G ∧
      (∀ x, G' x = c x • G x) ∧ (∀ x ∉ U₀, G' x = 0) := by
  classical
  obtain ⟨c, K, hc_smooth, hc1, hK_closed, hK_sub, hc0⟩ := exists_smooth_cutoff hU₀ hu
  let f : E × E → ℝ := fun x ↦ if x ∈ U₀ then c x else 0
  let G' : E × E → E × E := fun x ↦ f x • G x
  refine ⟨G', f, fun x ↦ ?_, ?_, fun _ ↦ rfl, fun x hx ↦ by simp [G', f, hx]⟩
  · by_cases hx : x ∈ U₀
    · have hev : G' =ᶠ[𝓝 x] fun y ↦ c y • G y := by
        filter_upwards [hU₀.mem_nhds hx] with y hy; simp [G', f, hy]
      exact hev.differentiableAt_iff.mpr
        ((hc_smooth.contDiffAt.differentiableAt (by simp)).smul
          (hG.differentiableAt (hU₀.mem_nhds hx)))
    · have hev : G' =ᶠ[𝓝 x] fun _ ↦ (0 : E × E) := by
        filter_upwards [hK_closed.isOpen_compl.mem_nhds (fun hm ↦ hx (hK_sub hm))] with y hy
        simp [G', f, hc0 y hy]
      exact hev.differentiableAt_iff.mpr (differentiableAt_const 0)
  · filter_upwards [hU₀.mem_nhds hu, hc1] with y hy hcy; simp [G', f, hy, hcy]

/-- Restriction of `IsVertNullNormalizerOn` to an open subset `U₀ ⊆ U` in finite dimensions. -/
theorem IsVertNullNormalizerOn.mono_open {L : E × E → ℝ} {U U₀ : Set (E × E)}
    {X : E × E → E × E} (hX : IsVertNullNormalizerOn L U X) (hU₀ : IsOpen U₀) (hsub : U₀ ⊆ U) :
    IsVertNullNormalizerOn L U₀ X := by
  obtain ⟨_, hX_diff, hX_norm⟩ := isVertNullNormalizerOn_iff.mp hX
  refine isVertNullNormalizerOn_iff.mpr ⟨hU₀, hX_diff.mono hsub, fun G hG_diff hG u hu ↦ ?_⟩
  obtain ⟨G', c, hG'_diff, hev, hsmul, hzero⟩ :=
    exists_bump_extension_differentiable hU₀ hu hG_diff
  have hG'_null : IsVertNullSectionOn L U G' := isVertNullSectionOn_iff.mpr fun x _ ↦ by
    by_cases hx : x ∈ U₀
    · rw [hsmul x]; exact Submodule.smul_mem _ _ (isVertNullSectionOn_iff.mp hG x hx)
    · rw [hzero x hx]; exact Submodule.zero_mem _
  rw [(Filter.EventuallyEq.refl (𝓝 u) X).lieBracket_vectorField_eq hev.symm]
  exact hX_norm G' hG'_diff.differentiableOn hG'_null u (hsub hu)

/-- Restriction of `IsOmegaLBarKerSectionOn` to an open subset `U₀ ⊆ U` in finite dimensions. -/
theorem IsOmegaLBarKerSectionOn.mono_open {L : E × E → ℝ} {U U₀ : Set (E × E)}
    {P : E × E → E × E} (hP : IsOmegaLBarKerSectionOn L U P) (hU₀ : IsOpen U₀) (hsub : U₀ ⊆ U) :
    IsOmegaLBarKerSectionOn L U₀ P := by
  obtain ⟨_, hP_diff, hP_ker, hP_vert⟩ := isOmegaLBarKerSectionOn_iff.mp hP
  refine isOmegaLBarKerSectionOn_iff.mpr
    ⟨hU₀, hP_diff.mono hsub, fun u hu ↦ hP_ker u (hsub hu), fun G hG_diff hG u hu ↦ ?_⟩
  obtain ⟨G', c, hG'_diff, hev, hsmul, hzero⟩ :=
    exists_bump_extension_differentiable hU₀ hu hG_diff
  have hG'_null : IsVertNullSectionOn L U G' := isVertNullSectionOn_iff.mpr fun x _ ↦ by
    by_cases hx : x ∈ U₀
    · rw [hsmul x]; exact Submodule.smul_mem _ _ (isVertNullSectionOn_iff.mp hG x hx)
    · rw [hzero x hx]; exact Submodule.zero_mem _
  rw [hev.symm.lieBracket_vectorField_eq (Filter.EventuallyEq.refl (𝓝 u) P)]
  exact hP_vert G' hG'_diff.differentiableOn hG'_null u (hsub hu)

end FiniteDimensionalCutoff

end Papers.arxiv_2006_02614
