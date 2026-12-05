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

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import Papers.arxiv_2006_02614.SymmetryKernelFrames

/-!
# Legendre Fiber Projectability

Global connected-fiber projectability of functions and vector fields (Theorem 8 and converse), and
integral-curve pushforward under `linearLegendreMap`, under standard Lean axioms.

## Main declarations

- `isLegendreProjectableFunOn_iff_isVertNullInvariantFunOn`,
  `isLegendreProjectableFunOn_lagrangianLinearEnergy`,
  `isLegendreProjectableVecOn_iff_isVertNullNormalizerOn`, `legendreProjectedFun`,
  `legendreProjectedVec`, `legendreProjectedVec_congr_of_vertNullEquivOn`,
  `exists_legendreProjectedFun`, `exists_legendreProjectedVec`,
  `hasDerivAt_linearLegendreMap_comp_of_isLegendreProjectableVecOn`,
  `hasDerivAt_linearLegendreMap_comp_legendreProjectedVec`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`):
- Function and vector-field projectability (`\label{image}`, `\label{Proj-f}`, `\label{Gf}`,
  `\label{Proj-V}`, lines 1886–1937): `isLegendreProjectableFunOn_iff_isVertNullInvariantFunOn`,
  `isLegendreProjectableFunOn_lagrangianLinearEnergy`.
- Theorem 8, converse, and integral-curve pushforward (`\label{u-X}`, `\label{IVector}`,
  `\label{T-P}`, lines 1938–1993, 2195–2242):
  `isLegendreProjectableVecOn_iff_isVertNullNormalizerOn`, `exists_legendreProjectedVec`,
  `hasDerivAt_linearLegendreMap_comp_of_isLegendreProjectableVecOn`.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff

/-! ### Global fiber projectability, Theorem 8, and integral-curve pushforward -/

section GlobalFiberProjectability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem forall_fiber_eq_iff_fderiv_vertNull_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {L : E × E → ℝ} {U : Set (E × E)} {N₀ : ℕ}
    (hL_ar : IsAlmostRegularLagrangianOn L U N₀) {φ : E × E → F} (hφ : DifferentiableOn ℝ φ U) :
    (∀ u₁ ∈ U, ∀ u₂ ∈ U, linearLegendreMap L u₁ = linearLegendreMap L u₂ → φ u₁ = φ u₂) ↔
      (∀ u ∈ U, ∀ v ∈ vertNullSubspace L u, fderiv ℝ φ u v = 0) := by
  rcases isAlmostRegularLagrangianOn_iff.mp hL_ar with ⟨hU, -, hL, hrank, -, hconn, -⟩
  refine ⟨fun hfib u₀ hu₀ v hv ↦ ?_, fun hderiv u₁ hu₁ u₂ hu₂ hFL ↦ ?_⟩
  · obtain ⟨W, _, projK₀, r, e, -, -, -, -, -, hr, he_coe, hu₀_src, he_src_U, he_target,
        he_symm_smooth, -, -, hvert_eq, hfiber_iff, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      exists_local_chart_pkg hU hL hrank hu₀
    have he_app (x : E × E) : e x = adaptedLegendreMap L W projK₀ x := congr_fun he_coe x
    rcases (hvert_eq u₀ hu₀_src ▸ hv : v ∈ _) with ⟨⟨b₀, δξ⟩, hb₀_mem, rfl⟩
    rcases (Submodule.mem_bot ℝ).mp (Submodule.mem_prod.mp hb₀_mem).1 with rfl
    let b := (adaptedLegendreMap L W projK₀ u₀).1
    let ξ₀ := (adaptedLegendreMap L W projK₀ u₀).2
    have hb : b ∈ Metric.ball b r := Metric.mem_ball_self hr
    have hξ₀ : ξ₀ ∈ Metric.ball ξ₀ r := Metric.mem_ball_self hr
    have hsymm_u₀ : e.symm (b, ξ₀) = u₀ := by
      change e.symm ((adaptedLegendreMap L W projK₀ u₀).1,
        (adaptedLegendreMap L W projK₀ u₀).2) = u₀
      rw [Prod.eta, ← he_app]; exact e.left_inv hu₀_src
    have hev_const : (fun ξ ↦ φ (e.symm (b, ξ))) =ᶠ[𝓝 ξ₀] fun _ ↦ φ u₀ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hξ₀] with ξ hξ
      have hy_t : (b, ξ) ∈ e.target := by rw [he_target]; exact ⟨hb, hξ⟩
      have hy_src : e.symm (b, ξ) ∈ e.source := e.map_target hy_t
      refine hfib _ (he_src_U hy_src) u₀ hu₀ ((hfiber_iff _ hy_src u₀ hu₀_src).mpr ?_)
      have hrt : adaptedLegendreMap L W projK₀ (e.symm (b, ξ)) = (b, ξ) := by
        rw [← he_app]; exact e.right_inv hy_t
      rw [hrt]
    have h0 := hev_const.fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℝ) (φ u₀) ξ₀).fderiv
    have hy₀_t : (b, ξ₀) ∈ e.target := by rw [he_target]; exact ⟨hb, hξ₀⟩
    have hφ_d : DifferentiableAt ℝ φ (e.symm (b, ξ₀)) := by
      rw [hsymm_u₀]; exact hφ.differentiableAt (hU.mem_nhds hu₀)
    have hslice := fderiv_comp_symm_slice he_symm_smooth hy₀_t hφ_d δξ
    rw [hsymm_u₀] at hslice
    have h0_app : fderiv ℝ (fun ξ ↦ φ (e.symm (b, ξ))) ξ₀ δξ = 0 := by rw [h0]; rfl
    simpa [b, ξ₀] using hslice.symm.trans h0_app
  · let s := linearLegendreMap L u₁
    let Fib := {u ∈ U | linearLegendreMap L u = s}
    have hFib_conn : IsConnected Fib := hconn s ⟨u₁, hu₁, rfl⟩
    have hloc_const : ∀ u : Fib, ∃ O : Set (E × E), IsOpen O ∧ u.1 ∈ O ∧
        ∀ y ∈ Fib ∩ O, φ y = φ u.1 := by
      rintro ⟨u, hu_U, hu_s⟩
      obtain ⟨W, _, projK, r, e, -, -, -, -, -, -, he_coe, hu_src, he_src_U, he_target,
          he_symm_smooth, -, hfiber_null, -, hfiber_iff, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
        exists_local_chart_pkg hU hL hrank hu_U
      have he_app (x : E × E) : e x = adaptedLegendreMap L W projK x := congr_fun he_coe x
      refine ⟨e.source, e.open_source, hu_src, fun y ⟨⟨_, hy_s⟩, hy_src⟩ ↦ ?_⟩
      have hfst_eq : (adaptedLegendreMap L W projK y).1 = (adaptedLegendreMap L W projK u).1 :=
        (hfiber_iff y hy_src u hu_src).mp (hy_s.trans hu_s.symm)
      let b := (adaptedLegendreMap L W projK u).1
      let V_fiber := Metric.ball (adaptedLegendreMap L W projK u).2 r
      have hu_V : adaptedLegendreMap L W projK u ∈ Metric.ball b r ×ˢ V_fiber := by
        rw [← he_app, ← he_target]; exact e.map_source hu_src
      have hy_V : adaptedLegendreMap L W projK y ∈ Metric.ball b r ×ˢ V_fiber := by
        rw [← he_app, ← he_target]; exact e.map_source hy_src
      have hsub_t : ∀ ξ ∈ V_fiber, (b, ξ) ∈ e.target := fun ξ hξ ↦ by
        rw [he_target]; exact ⟨hu_V.1, hξ⟩
      have hconst := eq_on_ball_of_fderiv_symm_slice_eq_zero he_symm_smooth hsub_t
        (fun ξ hξ ↦ hφ.differentiableAt (hU.mem_nhds (he_src_U (e.map_target (hsub_t ξ hξ)))))
        (fun ξ hξ δξ ↦ hderiv _ (he_src_U (e.map_target (hsub_t ξ hξ))) _
          (hfiber_null b hu_V.1 ξ hξ δξ)) hy_V.2 hu_V.2
      have hu_eq : e.symm (b, (adaptedLegendreMap L W projK u).2) = u := by
        change e.symm ((adaptedLegendreMap L W projK u).1,
          (adaptedLegendreMap L W projK u).2) = u
        rw [Prod.eta, ← he_app]; exact e.left_inv hu_src
      have hy_eq : e.symm (b, (adaptedLegendreMap L W projK y).2) = y := by
        change e.symm ((adaptedLegendreMap L W projK u).1,
          (adaptedLegendreMap L W projK y).2) = y
        rw [← hfst_eq, Prod.eta, ← he_app]; exact e.left_inv hy_src
      rwa [hy_eq, hu_eq] at hconst
    classical
    choose O hO_open hu_O hO_eq using hloc_const
    let U_eq := ⋃ (u : Fib) (_ : φ u.1 = φ u₁), O u
    let U_ne := ⋃ (u : Fib) (_ : φ u.1 ≠ φ u₁), O u
    have hU_eq_open : IsOpen U_eq := isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ hO_open u
    have hU_ne_open : IsOpen U_ne := isOpen_iUnion fun u ↦ isOpen_iUnion fun _ ↦ hO_open u
    have hcov : Fib ⊆ U_eq ∪ U_ne := fun u hu ↦ by
      by_cases hφu : φ u = φ u₁
      · exact Or.inl (mem_iUnion₂.mpr ⟨⟨u, hu⟩, hφu, hu_O ⟨u, hu⟩⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨⟨u, hu⟩, hφu, hu_O ⟨u, hu⟩⟩)
    have hne_eq : (Fib ∩ U_eq).Nonempty :=
      ⟨u₁, ⟨hu₁, rfl⟩, mem_iUnion₂.mpr ⟨⟨u₁, hu₁, rfl⟩, rfl, hu_O ⟨u₁, hu₁, rfl⟩⟩⟩
    by_contra hne_val
    have hne_ne : (Fib ∩ U_ne).Nonempty :=
      ⟨u₂, ⟨hu₂, hFL.symm⟩,
        mem_iUnion₂.mpr ⟨⟨u₂, hu₂, hFL.symm⟩, Ne.symm hne_val, hu_O ⟨u₂, hu₂, hFL.symm⟩⟩⟩
    rcases hFib_conn.isPreconnected U_eq U_ne hU_eq_open hU_ne_open hcov hne_eq hne_ne with
      ⟨z, hz_Fib, hz_eq, hz_ne⟩
    rcases mem_iUnion₂.mp hz_eq with ⟨w₁, hw₁, hzw₁⟩
    rcases mem_iUnion₂.mp hz_ne with ⟨w₂, hw₂, hzw₂⟩
    exact hw₂ ((hO_eq w₂ z ⟨hz_Fib, hzw₂⟩).symm.trans ((hO_eq w₁ z ⟨hz_Fib, hzw₁⟩).trans hw₁))

/-- Function projectability theorem: for an almost regular Lagrangian `L` on `U`, a differentiable
function `f` is constant on Legendre fibers iff `Gf = 0` along `vertNullSubspace L`. -/
theorem isLegendreProjectableFunOn_iff_isVertNullInvariantFunOn {L : E × E → ℝ} {U : Set (E × E)}
    {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀) {f : E × E → ℝ}
    (hf : DifferentiableOn ℝ f U) :
    IsLegendreProjectableFunOn L U f ↔ IsVertNullInvariantFunOn L U f := by
  have hU : IsOpen U := (isAlmostRegularLagrangianOn_iff.mp hL).1
  rw [isLegendreProjectableFunOn_iff, isVertNullInvariantFunOn_iff,
    forall_fiber_eq_iff_fderiv_vertNull_eq_zero hL hf]
  exact ⟨fun h ↦ ⟨hU, hf, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- `lagrangianLinearEnergy L` is Legendre-projectable on `U` for any almost regular `L`. -/
theorem isLegendreProjectableFunOn_lagrangianLinearEnergy {L : E × E → ℝ} {U : Set (E × E)}
    {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀) :
    IsLegendreProjectableFunOn L U (lagrangianLinearEnergy L) := by
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨hU, -, hL_inf, -, -, -, -⟩
  have hE_diff : DifferentiableOn ℝ (lagrangianLinearEnergy L) U := fun u hu ↦ by
    have hL2 : ContDiffAt ℝ 2 L u := (hL_inf.contDiffAt (hU.mem_nhds hu)).of_le (by simp)
    have hraw : DifferentiableAt ℝ (lagrangianLinearEnergy L) u := by
      rw [show lagrangianLinearEnergy L = fun x ↦ (linearLegendreMap L x).2 x.2 - L x from
        funext (lagrangianLinearEnergy_def L)]
      exact (((hasFDerivAt_linearLegendreMap hL2).differentiableAt.snd).clm_apply
        differentiableAt_snd).sub (hL2.differentiableAt two_ne_zero)
    exact hraw.differentiableWithinAt
  exact (isLegendreProjectableFunOn_iff_isVertNullInvariantFunOn hL hE_diff).mpr
    (isVertNullInvariantFunOn_lagrangianLinearEnergy hU (hL_inf.of_le (by simp)))

/-- Vector-field projectability theorem (Theorem 8 and converse): for an almost regular Lagrangian
`L` on `U`, a differentiable vector field `X` is Legendre-projectable iff `X` normalizes
`vertNullSubspace L` (`IsVertNullNormalizerOn`). -/
theorem isLegendreProjectableVecOn_iff_isVertNullNormalizerOn {L : E × E → ℝ} {U : Set (E × E)}
    {N₀ : ℕ} (hL : IsAlmostRegularLagrangianOn L U N₀) {X : E × E → E × E}
    (hX : DifferentiableOn ℝ X U) :
    IsLegendreProjectableVecOn L U X ↔ IsVertNullNormalizerOn L U X := by
  rcases isAlmostRegularLagrangianOn_iff.mp hL with ⟨hU, -, hL_inf, hrank, -, -, -⟩
  have hdFL_smooth : ContDiffOn ℝ ∞ (fderiv ℝ (linearLegendreMap L)) U :=
    (contDiffOn_linearLegendreMap hU hL_inf (m := ∞) (by simp)).fderiv_of_isOpen hU
      (m := ∞) (by simp)
  have hpush_diff : DifferentiableOn ℝ (fun x ↦ fderiv ℝ (linearLegendreMap L) x (X x)) U :=
    (hdFL_smooth.differentiableOn (by simp)).clm_apply hX
  rw [isLegendreProjectableVecOn_iff,
    forall_fiber_eq_iff_fderiv_vertNull_eq_zero hL hpush_diff,
    isVertNullNormalizerOn_iff_fderiv_pushforward_vertNull hU hL_inf hrank hX]

end GlobalFiberProjectability

section ProjectedObjectsAndCurves
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical cotangent function `f_C` induced by `f` on `linearLegendreMap L '' U` (extended by
`0` outside the Legendre image). -/
noncomputable def legendreProjectedFun (L : E × E → ℝ) (U : Set (E × E)) (f : E × E → ℝ)
    (s : E × StrongDual ℝ E) : ℝ := by
  classical
  exact if hs : s ∈ linearLegendreMap L '' U then f (Classical.choose hs) else 0
theorem legendreProjectedFun_def (L : E × E → ℝ) (U : Set (E × E)) (f : E × E → ℝ)
    (s : E × StrongDual ℝ E) :
    legendreProjectedFun L U f s =
      have := Classical.propDecidable (s ∈ linearLegendreMap L '' U)
      if hs : s ∈ linearLegendreMap L '' U then f (Classical.choose hs) else 0 := by rfl
theorem legendreProjectedFun_comp_linearLegendreMap {L : E × E → ℝ} {U : Set (E × E)}
    {f : E × E → ℝ} (hf : IsLegendreProjectableFunOn L U f) {u : E × E} (hu : u ∈ U) :
    legendreProjectedFun L U f (linearLegendreMap L u) = f u := by
  classical
  have hs : linearLegendreMap L u ∈ linearLegendreMap L '' U := ⟨u, hu, rfl⟩
  rw [legendreProjectedFun_def]; simp only [hs, ↓reduceDIte]
  rcases Classical.choose_spec hs with ⟨hu', hFL⟩
  exact isLegendreProjectableFunOn_iff.mp hf _ hu' u hu hFL

/-- Existence of a single-valued cotangent function `f_C` factoring a Legendre-projectable `f`. -/
theorem exists_legendreProjectedFun {L : E × E → ℝ} {U : Set (E × E)} {f : E × E → ℝ}
    (hf : IsLegendreProjectableFunOn L U f) :
    ∃ f_C : E × StrongDual ℝ E → ℝ, ∀ u ∈ U, f_C (linearLegendreMap L u) = f u :=
  ⟨legendreProjectedFun L U f, fun _ hu ↦ legendreProjectedFun_comp_linearLegendreMap hf hu⟩

/-- Canonical cotangent vector field `X_C` induced by the pushforward of `X` on
`linearLegendreMap L '' U` (extended by `0` outside the Legendre image). -/
noncomputable def legendreProjectedVec (L : E × E → ℝ) (U : Set (E × E))
    (X : E × E → E × E) (s : E × StrongDual ℝ E) : E × StrongDual ℝ E := by
  classical
  exact if hs : s ∈ linearLegendreMap L '' U then
    fderiv ℝ (linearLegendreMap L) (Classical.choose hs) (X (Classical.choose hs))
  else 0
theorem legendreProjectedVec_def (L : E × E → ℝ) (U : Set (E × E))
    (X : E × E → E × E) (s : E × StrongDual ℝ E) :
    legendreProjectedVec L U X s =
      have := Classical.propDecidable (s ∈ linearLegendreMap L '' U)
      if hs : s ∈ linearLegendreMap L '' U then
        fderiv ℝ (linearLegendreMap L) (Classical.choose hs) (X (Classical.choose hs))
      else 0 := by rfl
theorem legendreProjectedVec_comp_linearLegendreMap {L : E × E → ℝ} {U : Set (E × E)}
    {X : E × E → E × E} (hX : IsLegendreProjectableVecOn L U X) {u : E × E} (hu : u ∈ U) :
    legendreProjectedVec L U X (linearLegendreMap L u) =
      fderiv ℝ (linearLegendreMap L) u (X u) := by
  classical
  have hs : linearLegendreMap L u ∈ linearLegendreMap L '' U := ⟨u, hu, rfl⟩
  rw [legendreProjectedVec_def]; simp only [hs, ↓reduceDIte]
  rcases Classical.choose_spec hs with ⟨hu', hFL⟩
  exact isLegendreProjectableVecOn_iff.mp hX _ hu' u hu hFL

/-- `VertNullEquivOn` vector fields induce the same `legendreProjectedVec` everywhere. -/
theorem legendreProjectedVec_congr_of_vertNullEquivOn {L : E × E → ℝ} {U : Set (E × E)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 2 L U) {X Y : E × E → E × E}
    (hXY : VertNullEquivOn L U X Y) :
    legendreProjectedVec L U X = legendreProjectedVec L U Y := by
  classical
  funext s; rw [legendreProjectedVec_def, legendreProjectedVec_def]
  split_ifs with hs
  · exact fderiv_linearLegendreMap_eq_of_vertNullEquivOn hU hL hXY (Classical.choose_spec hs).1
  · rfl

/-- Existence of a single-valued cotangent vector field `X_C` realizing the Legendre pushforward
of any `IsLegendreProjectableVecOn` vector field `X` on `U`. -/
theorem exists_legendreProjectedVec {L : E × E → ℝ} {U : Set (E × E)} {X : E × E → E × E}
    (hX : IsLegendreProjectableVecOn L U X) :
    ∃ X_C : E × StrongDual ℝ E → E × StrongDual ℝ E,
      ∀ u ∈ U, X_C (linearLegendreMap L u) = fderiv ℝ (linearLegendreMap L) u (X u) :=
  ⟨legendreProjectedVec L U X, fun _ hu ↦ legendreProjectedVec_comp_linearLegendreMap hX hu⟩

/-- Integral-curve pushforward: if `X_C` realizes the Legendre pushforward of `X` on `U`, then
every integral curve `γ` of `X` in `U` projects under `linearLegendreMap L` to an integral curve
of `X_C`. -/
theorem hasDerivAt_linearLegendreMap_comp_of_isLegendreProjectableVecOn {L : E × E → ℝ}
    {U : Set (E × E)} {X : E × E → E × E}
    {X_C : E × StrongDual ℝ E → E × StrongDual ℝ E}
    (hXC : ∀ u ∈ U, X_C (linearLegendreMap L u) = fderiv ℝ (linearLegendreMap L) u (X u))
    {γ : ℝ → E × E} {t : ℝ} (hγt : γ t ∈ U) (hL : ContDiffAt ℝ 2 L (γ t))
    (hγ : HasDerivAt γ (X (γ t)) t) :
    HasDerivAt (linearLegendreMap L ∘ γ) (X_C (linearLegendreMap L (γ t))) t := by
  rw [hXC (γ t) hγt]
  exact (hasFDerivAt_linearLegendreMap hL).differentiableAt.hasFDerivAt.comp_hasDerivAt t hγ

/-- Specialization of `hasDerivAt_linearLegendreMap_comp_of_isLegendreProjectableVecOn` to
`legendreProjectedVec L U X`. -/
theorem hasDerivAt_linearLegendreMap_comp_legendreProjectedVec {L : E × E → ℝ}
    {U : Set (E × E)} {X : E × E → E × E} (hX : IsLegendreProjectableVecOn L U X)
    {γ : ℝ → E × E} {t : ℝ} (hγt : γ t ∈ U) (hL : ContDiffAt ℝ 2 L (γ t))
    (hγ : HasDerivAt γ (X (γ t)) t) :
    HasDerivAt (linearLegendreMap L ∘ γ)
      (legendreProjectedVec L U X (linearLegendreMap L (γ t))) t :=
  hasDerivAt_linearLegendreMap_comp_of_isLegendreProjectableVecOn
    (fun _ hu ↦ legendreProjectedVec_comp_linearLegendreMap hX hu) hγt hL hγ

end ProjectedObjectsAndCurves

end Papers.arxiv_2006_02614
