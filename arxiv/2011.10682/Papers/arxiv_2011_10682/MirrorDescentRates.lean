module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Gao, Lacra Pavel, "Continuous-Time
   Convergence Rates in Potential and Monotone Games", arXiv:2011.10682v3,
   https://arxiv.org/abs/2011.10682, DOI: https://doi.org/10.1137/20m1381873. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10682.MirrorRegularizerExamples
public import Papers.arxiv_2011_10682.ProductMirrorMap
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Mirror Descent Dynamics, Lyapunov Conservation, and Convergence Rates

Continuous-time Mirror Descent (MD) on `GameTheory.piLpStrategySet Ω` in `PiLp 2 E` from
Section 4.1 of Gao and Pavel (`arXiv:2011.10682v3`), with Remark 4.6 Euclidean/softmax rates,
Remark 4.7 merely/null-monotone conservation and non-expansion laws, and Note 2 counterexample.

## Main declarations

- `IsMDSolution`, `mdSolution`, `IsMDRestPoint`,
  `exists_isMDRestPoint_of_isInteriorNashEquilibriumOn`: MD ODE and equilibrium rest points.
- `mdDualLyapunov`, `hasDerivAt_mdDualLyapunov`, `deriv_mdDualLyapunov_nonpos`: dual Lyapunov.
- `md_rate_bregman_of_mem_intrinsicInterior`, `md_rate_norm_sq_of_mem_intrinsicInterior`,
  `md_rate_euclidean`, `md_rate_bregman_of_isSteepRegularizerOn`,
  `md_rate_norm_sq_of_isSteepRegularizerOn`, `md_rate_softmax_kl`,
  `md_tendsto_of_mem_intrinsicInterior`, `md_tendsto_of_isSteepRegularizerOn`: MD rates & limits.
- `mdDualLyapunov_antitone_of_isMerelyMonotoneGameOn`, `md_bregman_le_of_isMerelyMonotoneGameOn`,
  `mdDualLyapunov_eq_const_of_isNullMonotoneGameOn`,
  `md_bregman_eq_const_of_isNullMonotoneGameOn`,
  `norm_sub_mirrorMap_euclidean_le_of_isMerelyMonotoneGameOn`: Remark 4.7 conservation & bounds.
- `erratum_md_nonsteep_boundary_counterexample`: Formalization Note 2 counterexample.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:
Equations (3.1), (MD), and (4.1), Theorem 4.4, and Remark 4.5.

## Formalization notes

- **Formalization Note 2 (non-steep MD Lyapunov identification)**: Identifying
  `D_{ψ_ε^⋆}(z, z^⋆)` with
  `(ε / γ) D_h(x^⋆, x)` fails on `∂Ω` (`erratum_md_nonsteep_boundary_counterexample` on
  `[-1, 1]`). Rate theorems require relative interiority or finite-dimensional steep regularizers.
-/

@[expose] public section

namespace Papers.arxiv_2011_10682

open Filter GameTheory Set
open scoped Topology NNReal

/-! ### Section 4.1a: Mirror Descent Dynamics, Global ODE Solution, and Rest Points -/

section MirrorDescentDefs

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]
  (Ω : ∀ p, Set (E p)) (ε γ : ℝ) (ϑ : ∀ p, E p → ℝ) (U : PiLp 2 E → PiLp 2 E)

/-- Continuous-time Mirror Descent (MD) ODE in stacked dual coordinates:
`z'(t) = γ • U (productMirrorMap Ω ε ϑ (z t))`. -/
def IsMDSolution (z : ℝ → PiLp 2 E) : Prop :=
  ∀ t, HasDerivAt z (γ • U (productMirrorMap Ω ε ϑ (z t))) t

/-- Definitional equality for `Papers.arxiv_2011_10682.IsMDSolution`. -/
theorem isMDSolution_def (z : ℝ → PiLp 2 E) :
    IsMDSolution Ω ε γ ϑ U z = (∀ t, HasDerivAt z (γ • U (productMirrorMap Ω ε ϑ (z t))) t) :=
  rfl

/-- Logical characterization of `Papers.arxiv_2011_10682.IsMDSolution`. -/
@[simp, grind =]
theorem isMDSolution_iff {z : ℝ → PiLp 2 E} :
    IsMDSolution Ω ε γ ϑ U z ↔ ∀ t, HasDerivAt z (γ • U (productMirrorMap Ω ε ϑ (z t))) t :=
  Iff.rfl

/-- Coordinatewise player characterization of `Papers.arxiv_2011_10682.IsMDSolution`. -/
theorem isMDSolution_iff_forall {z : ℝ → PiLp 2 E} : IsMDSolution Ω ε γ ϑ U z ↔
    ∀ t p, HasDerivAt (fun s ↦ z s p) (γ • (U (productMirrorMap Ω ε ϑ (z t)) p)) t := by
  rw [isMDSolution_iff]; refine forall_congr' fun t ↦ ⟨fun hz p ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, PiLp.proj_apply, PiLp.smul_apply] using
      (PiLp.proj 2 E p).hasFDerivAt.comp_hasDerivAt t hz
  · let L : (∀ p, E p) →L[ℝ] PiLp 2 E :=
      (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap
    convert L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr h) using 1
    · ext x p; rfl
    · ext p; rfl

/-- Rest-point condition for continuous-time Mirror Descent: `U xStar ∈ N_Ω(xStar)` and
`xStar = productMirrorMap Ω ε ϑ zStar`. -/
def IsMDRestPoint (xStar zStar : PiLp 2 E) : Prop :=
  (∀ y ∈ piLpStrategySet Ω, inner ℝ (U xStar) (y - xStar) ≤ 0) ∧
    xStar = productMirrorMap Ω ε ϑ zStar

/-- Definitional equality for `Papers.arxiv_2011_10682.IsMDRestPoint`. -/
theorem isMDRestPoint_def (xStar zStar : PiLp 2 E) : IsMDRestPoint Ω ε ϑ U xStar zStar =
    ((∀ y ∈ piLpStrategySet Ω, inner ℝ (U xStar) (y - xStar) ≤ 0) ∧
      xStar = productMirrorMap Ω ε ϑ zStar) := rfl

/-- Logical characterization of `Papers.arxiv_2011_10682.IsMDRestPoint`. -/
@[simp, grind =]
theorem isMDRestPoint_iff {xStar zStar : PiLp 2 E} :
    IsMDRestPoint Ω ε ϑ U xStar zStar ↔
      (∀ y ∈ piLpStrategySet Ω, inner ℝ (U xStar) (y - xStar) ≤ 0) ∧
        xStar = productMirrorMap Ω ε ϑ zStar := Iff.rfl

/-- Lipschitz bound for the Mirror Descent vector field. -/
theorem lipschitzWith_mdField {Ω : ∀ p, Set (E p)} {ρ ε γ : ℝ} {ϑ : ∀ p, E p → ℝ}
    {U : PiLp 2 E → PiLp 2 E} {K : ℝ≥0} (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hρ : 0 < ρ) (hε : 0 < ε) (hU : LipschitzWith K U) :
    LipschitzWith (‖γ‖₊ * (K * Real.toNNReal (ε * ρ)⁻¹))
      (fun z ↦ γ • U (productMirrorMap Ω ε ϑ z)) := by
  have hcomp : LipschitzWith (K * Real.toNNReal (ε * ρ)⁻¹)
      (fun z ↦ U (productMirrorMap Ω ε ϑ z)) := hU.comp (lipschitzWith_productMirrorMap hϑ hρ hε)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
  have hc := hcomp.dist_le_mul x y; rw [dist_eq_norm, dist_eq_norm] at hc
  simpa only [NNReal.coe_mul, coe_nnNorm, mul_assoc] using
    mul_le_mul_of_nonneg_left hc (norm_nonneg γ)

end MirrorDescentDefs

section MirrorDescentGlobalODE

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)] [∀ p, CompleteSpace (E p)]
  {Ω : ∀ p, Set (E p)} {ε γ : ℝ} {ϑ : ∀ p, E p → ℝ} {U : PiLp 2 E → PiLp 2 E} {ρ : ℝ} {K : ℝ≥0}

/-- Global unique solution of Mirror Descent starting at `z₀ : PiLp 2 E`. -/
noncomputable def mdSolution (Ω : ∀ p, Set (E p)) (ε γ : ℝ) (ϑ : ∀ p, E p → ℝ)
    (U : PiLp 2 E → PiLp 2 E) {ρ : ℝ} {K : ℝ≥0}
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε)
    (hU : LipschitzWith K U) (z₀ : PiLp 2 E) : ℝ → PiLp 2 E :=
  ODE.globalSolution (fun z ↦ γ • U (productMirrorMap Ω ε ϑ z))
    (lipschitzWith_mdField hϑ hρ hε hU) z₀

/-- Definitional equality for `Papers.arxiv_2011_10682.mdSolution`. -/
theorem mdSolution_def (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hε : 0 < ε) (hU : LipschitzWith K U) (z₀ : PiLp 2 E) :
    mdSolution Ω ε γ ϑ U hϑ hρ hε hU z₀ = ODE.globalSolution
      (fun z ↦ γ • U (productMirrorMap Ω ε ϑ z)) (lipschitzWith_mdField hϑ hρ hε hU) z₀ := rfl

/-- Initial value of `Papers.arxiv_2011_10682.mdSolution` at `t = 0`. -/
@[simp]
theorem mdSolution_zero (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hε : 0 < ε) (hU : LipschitzWith K U) (z₀ : PiLp 2 E) :
    mdSolution Ω ε γ ϑ U hϑ hρ hε hU z₀ 0 = z₀ := by rw [mdSolution_def, ODE.globalSolution_zero]

/-- `Papers.arxiv_2011_10682.mdSolution` solves the Mirror Descent ODE for all `t : ℝ`. -/
theorem isMDSolution_mdSolution (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hε : 0 < ε) (hU : LipschitzWith K U) (z₀ : PiLp 2 E) :
    IsMDSolution Ω ε γ ϑ U (mdSolution Ω ε γ ϑ U hϑ hρ hε hU z₀) := by
  rw [mdSolution_def, isMDSolution_iff]; exact ODE.hasDerivAt_globalSolution _ _ z₀

/-- Global ODE uniqueness: any `IsMDSolution` agrees everywhere with `mdSolution` from `z 0`. -/
theorem eq_mdSolution (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hε : 0 < ε) (hU : LipschitzWith K U) {z : ℝ → PiLp 2 E} (hz : IsMDSolution Ω ε γ ϑ U z) :
    z = mdSolution Ω ε γ ϑ U hϑ hρ hε hU (z 0) := by
  rw [mdSolution_def]; exact ODE.eq_globalSolution _ (lipschitzWith_mdField hϑ hρ hε hU) hz

/-- Integral formulation of `Papers.arxiv_2011_10682.mdSolution`. -/
theorem mdSolution_eq_integral (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hε : 0 < ε) (hU : LipschitzWith K U) (z₀ : PiLp 2 E) (t : ℝ) :
    mdSolution Ω ε γ ϑ U hϑ hρ hε hU z₀ t = z₀ + ∫ s in (0 : ℝ)..t,
        γ • U (productMirrorMap Ω ε ϑ (mdSolution Ω ε γ ϑ U hϑ hρ hε hU z₀ s)) := by
  rw [mdSolution_def]
  exact ODE.globalSolution_eq_integral _ (lipschitzWith_mdField hϑ hρ hε hU) z₀ t

/-- Every MD rest point of `gamePseudogradient u` is a constrained pure Nash equilibrium. -/
theorem IsMDRestPoint.isNashEquilibriumOn [DecidableEq ι] {u : ι → (∀ j, E j) → ℝ}
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε)
    (hconc : ∀ i, ∀ x ∈ piLpStrategySet Ω,
      ConcaveOn ℝ (Ω i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)))
    (hdiff : ∀ i, ∀ x ∈ piLpStrategySet Ω,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))
    {xStar zStar : PiLp 2 E} (hrest : IsMDRestPoint Ω ε ϑ (gamePseudogradient u) xStar zStar) :
    IsNashEquilibriumOn Ω u (WithLp.ofLp xStar) := by
  rw [isNashEquilibriumOn_iff_inner_gamePseudogradient_nonpos_of_concaveOn hconc hdiff]
  refine ⟨hrest.2 ▸ productMirrorMap_mem hϑ hε zStar, fun y hy ↦ ?_⟩
  rw [real_inner_comm]; exact hrest.1 y hy

/-- Every constrained pure Nash equilibrium with differentiable `ϑ` yields an MD rest point. -/
theorem exists_isMDRestPoint_of_isNashEquilibriumOn [DecidableEq ι] {u : ι → (∀ j, E j) → ℝ}
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε)
    (hconc : ∀ i, ∀ x ∈ piLpStrategySet Ω,
      ConcaveOn ℝ (Ω i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)))
    (hdiff : ∀ i, ∀ x ∈ piLpStrategySet Ω,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))
    {xStar : PiLp 2 E} (hxStar : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar))
    (hϑ_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xStar p)) :
    ∃ zStar : PiLp 2 E, IsMDRestPoint Ω ε ϑ (gamePseudogradient u) xStar zStar := by
  have hne :=
    (isNashEquilibriumOn_iff_inner_gamePseudogradient_nonpos_of_concaveOn hconc hdiff).mp hxStar
  obtain ⟨zStar, hzStar⟩ := exists_productMirrorMap_eq_of_differentiableAt hϑ hε hne.1 hϑ_diff
  exact ⟨zStar, fun y hy ↦ by rw [real_inner_comm]; exact hne.2 y hy, hzStar⟩

/-- Every interior Nash equilibrium (`IsInteriorNashEquilibriumOn`) yields an MD rest point
whenever each `ϑ p` is Fréchet differentiable on `intrinsicInterior ℝ (Ω p)`. -/
theorem exists_isMDRestPoint_of_isInteriorNashEquilibriumOn [DecidableEq ι]
    {u : ι → (∀ j, E j) → ℝ} (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε)
    (hconc : ∀ i, ∀ x ∈ piLpStrategySet Ω,
      ConcaveOn ℝ (Ω i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)))
    (hdiff : ∀ i, ∀ x ∈ piLpStrategySet Ω,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))
    {xStar : PiLp 2 E} (hxStar : IsInteriorNashEquilibriumOn Ω u xStar)
    (hϑ_diff : ∀ p, ∀ x ∈ intrinsicInterior ℝ (Ω p), DifferentiableAt ℝ (ϑ p) x) :
    ∃ zStar : PiLp 2 E, IsMDRestPoint Ω ε ϑ (gamePseudogradient u) xStar zStar := by
  have hx_int : ∀ p, xStar p ∈ intrinsicInterior ℝ (Ω p) := fun p ↦
    mem_piLpStrategySet_iff.mp (intrinsicInterior_piLpStrategySet Ω ▸ hxStar.1) p
  exact exists_isMDRestPoint_of_isNashEquilibriumOn hϑ hε hconc hdiff hxStar.2
    fun p ↦ hϑ_diff p (xStar p) (hx_int p)

end MirrorDescentGlobalODE

/-! ### Section 4.1b: Dual Lyapunov Function, Shared Rate Helpers, and MD Convergence Rates -/

section MirrorDescentLyapunovAndRates

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]
  {Ω : ∀ p, Set (E p)} {ρ ε γ η : ℝ} {ϑ : ∀ p, E p → ℝ}
  {D : Set (PiLp 2 E)} {U : PiLp 2 E → PiLp 2 E}

/-- Dual Lyapunov function for MD and DMD in stacked dual coordinates. -/
noncomputable def mdDualLyapunov (Ω : ∀ p, Set (E p)) (ε γ : ℝ) (ϑ : ∀ p, E p → ℝ)
    (z zStar : PiLp 2 E) : ℝ :=
  γ⁻¹ * ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z p) (zStar p)

/-- Definitional equality for `Papers.arxiv_2011_10682.mdDualLyapunov`. -/
theorem mdDualLyapunov_def (z zStar : PiLp 2 E) : mdDualLyapunov Ω ε γ ϑ z zStar =
    γ⁻¹ * ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z p) (zStar p) := rfl

/-- Evaluation lemma for `Papers.arxiv_2011_10682.mdDualLyapunov`. -/
@[simp, grind =]
theorem mdDualLyapunov_apply (z zStar : PiLp 2 E) :
    mdDualLyapunov Ω ε γ ϑ z zStar =
      γ⁻¹ * ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z p) (zStar p) := rfl

/-- Unconditional nonpositivity of the MD dual Lyapunov derivative in any merely monotone game. -/
theorem deriv_mdDualLyapunov_nonpos (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε)
    {xStar zStar : PiLp 2 E} (hrest : IsMDRestPoint Ω ε ϑ U xStar zStar)
    (hmono : IsMerelyMonotoneGameOn D U) (hxStar_D : xStar ∈ D) {z : ℝ → PiLp 2 E} {t : ℝ}
    (hxt_D : productMirrorMap Ω ε ϑ (z t) ∈ D) :
    inner ℝ (productMirrorMap Ω ε ϑ (z t) - xStar) (U (productMirrorMap Ω ε ϑ (z t))) ≤ 0 := by
  set x := productMirrorMap Ω ε ϑ (z t)
  have hnc : inner ℝ (x - xStar) (U xStar) ≤ 0 := by
    rw [real_inner_comm]; exact hrest.1 x (productMirrorMap_mem hϑ hε (z t))
  have hm := hmono x hxt_D xStar hxStar_D; rw [real_inner_comm] at hm
  rw [show inner ℝ (x - xStar) (U x) =
      inner ℝ (x - xStar) (U x - U xStar) + inner ℝ (x - xStar) (U xStar) by
    rw [inner_sub_right]; ring]
  linarith

/-- Nonnegativity of `bregmanDivergence (productRegularizer ϑ) x y` on `piLpStrategySet Ω` when
`ϑ` is Fréchet differentiable at `y`. -/
theorem bregmanDivergence_productRegularizer_nonneg_of_differentiableAt
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    {x y : PiLp 2 E} (hx : x ∈ piLpStrategySet Ω) (hy : y ∈ piLpStrategySet Ω)
    (hy_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (y p)) :
    0 ≤ bregmanDivergence (productRegularizer ϑ) x y :=
  bregmanDivergence_nonneg_of_convexOn (isMirrorRegularizerOn_productRegularizer hϑ hρ).convexOn
    hx hy (differentiableAt_productRegularizer hy_diff)

/-- Squared-norm bound deduced from a Bregman divergence bound via `ρ`-strong convexity of
`productRegularizer ϑ`. -/
theorem norm_sq_rate_of_bregman_rate
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε)
    {rate : ℝ} {xRef x₀ z_t : PiLp 2 E} (hxRef_mem : xRef ∈ piLpStrategySet Ω)
    (hdiff_t : ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ z_t p))
    (hb : bregmanDivergence (productRegularizer ϑ) xRef (productMirrorMap Ω ε ϑ z_t) ≤
      rate * bregmanDivergence (productRegularizer ϑ) xRef x₀) :
    ‖xRef - productMirrorMap Ω ε ϑ z_t‖ ^ 2 ≤
      2 * ρ⁻¹ * rate * bregmanDivergence (productRegularizer ϑ) xRef x₀ := by
  have hsc := half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn
    (isMirrorRegularizerOn_productRegularizer hϑ hρ).strongConvexOn
    hxRef_mem (productMirrorMap_mem hϑ hε z_t) (differentiableAt_productRegularizer hdiff_t)
  have hm := mul_le_mul_of_nonneg_left (hsc.trans hb)
    (mul_nonneg zero_le_two (inv_nonneg.mpr hρ.le))
  rw [show 2 * ρ⁻¹ * (ρ / 2 * ‖xRef - productMirrorMap Ω ε ϑ z_t‖ ^ 2) =
      ‖xRef - productMirrorMap Ω ε ϑ z_t‖ ^ 2 by field_simp [hρ.ne']] at hm
  simpa only [mul_assoc] using hm

/-- Convergence `x t → xRef` along `atTop` from an eventual exponential bound
`‖xRef - x t‖ ^ 2 ≤ C * Real.exp (-(α * t))` with `0 < α`. -/
theorem tendsto_of_norm_sub_sq_le_exp {F : Type*} [NormedAddCommGroup F]
    {x : ℝ → F} {xRef : F} {C α : ℝ} (hα : 0 < α)
    (hle : ∀ᶠ t in atTop, ‖xRef - x t‖ ^ 2 ≤ C * Real.exp (-(α * t))) :
    Tendsto x atTop (𝓝 xRef) := by
  have hexp : Tendsto (fun t : ℝ ↦ C * Real.exp (-(α * t))) atTop (𝓝 0) := by
    have hbot : Tendsto (fun t : ℝ ↦ -(α * t)) atTop atBot :=
      tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hα)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hbot).const_mul C
  have hsq : Tendsto (fun t : ℝ ↦ ‖xRef - x t‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hle
  have hnorm : Tendsto (fun t : ℝ ↦ ‖x t - xRef‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (‖xRef - x t‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ by rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

section Complete

variable [∀ p, CompleteSpace (E p)]

/-- Product Bregman divergence of `euclideanRegularizer` equals `(1 / 2) * ‖x - y‖ ^ 2`. -/
theorem bregmanDivergence_productRegularizer_euclideanRegularizer (x y : PiLp 2 E) :
    bregmanDivergence (productRegularizer (fun p ↦ (euclideanRegularizer : E p → ℝ))) x y =
      (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [bregmanDivergence_productRegularizer_eq_sum fun _ ↦ differentiableAt_euclideanRegularizer _]
  simp_rw [bregmanDivergence_euclideanRegularizer, ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2,
    PiLp.sub_apply]

/-- Nonnegativity of `Papers.arxiv_2011_10682.mdDualLyapunov` whenever `0 ≤ γ` and `0 < ε`. -/
theorem mdDualLyapunov_nonneg (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hε : 0 < ε) (hγ : 0 ≤ γ) (z zStar : PiLp 2 E) : 0 ≤ mdDualLyapunov Ω ε γ ϑ z zStar :=
  mul_nonneg (inv_nonneg.mpr hγ)
    (Finset.sum_nonneg fun p _ ↦ bregmanDivergence_mirrorConj_nonneg (hϑ p) hε (z p) (zStar p))

/-- Joint conjugate Bregman expression for `Papers.arxiv_2011_10682.mdDualLyapunov`. -/
theorem mdDualLyapunov_eq_bregmanDivergence_mirrorConj
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε)
    (z zStar : PiLp 2 E) : mdDualLyapunov Ω ε γ ϑ z zStar = γ⁻¹ *
      bregmanDivergence (mirrorConj (piLpStrategySet Ω) ε (productRegularizer ϑ)) z zStar := by
  rw [mdDualLyapunov_apply, bregmanDivergence_mirrorConj_productRegularizer_eq_sum hϑ hρ hε]

/-- General chain-rule derivative of `s ↦ mdDualLyapunov Ω ε γ ϑ (z s) zStar` along any curve
satisfying `HasDerivAt z (γ • v) t`. -/
theorem hasDerivAt_mdDualLyapunov_of_hasDerivAt
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε) (hγ : γ ≠ 0)
    {z : ℝ → PiLp 2 E} {v : PiLp 2 E} {t : ℝ} (hz : HasDerivAt z (γ • v) t) (zStar : PiLp 2 E) :
    HasDerivAt (fun s ↦ mdDualLyapunov Ω ε γ ϑ (z s) zStar)
      (inner ℝ (productMirrorMap Ω ε ϑ (z t) - productMirrorMap Ω ε ϑ zStar) v) t := by
  have hz_coord : ∀ p, HasDerivAt (fun s ↦ z s p) ((γ • v) p) t := fun p ↦ by
    simpa only [Function.comp_def, PiLp.proj_apply] using
      (PiLp.proj 2 E p).hasFDerivAt.comp_hasDerivAt t hz
  have hterm : ∀ p ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s ↦ bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z s p) (zStar p))
        (inner ℝ (mirrorMap (Ω p) ε (ϑ p) (z t p) - mirrorMap (Ω p) ε (ϑ p) (zStar p))
          ((γ • v) p)) t := fun p _ ↦ by
    have hgrad :=
      (hasGradientAt_bregmanDivergence_mirrorConj (hϑ p) hε (z t p) (zStar p)).hasFDerivAt
    refine (hgrad.comp_hasDerivAt t (hz_coord p)).congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply]
  have hsum := (HasDerivAt.fun_sum hterm).const_mul γ⁻¹
  have hval : γ⁻¹ * ∑ p : ι,
      inner ℝ (mirrorMap (Ω p) ε (ϑ p) (z t p) - mirrorMap (Ω p) ε (ϑ p) (zStar p))
        ((γ • v) p) =
      inner ℝ (productMirrorMap Ω ε ϑ (z t) - productMirrorMap Ω ε ϑ zStar) v := by
    simp only [PiLp.smul_apply, real_inner_smul_right, ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ hγ, one_mul, PiLp.inner_apply]; rfl
  rw [hval] at hsum; simpa only [mdDualLyapunov_apply] using hsum

/-- Unconditional dual Lyapunov derivative identity along Mirror Descent (`IsMDSolution`). -/
theorem hasDerivAt_mdDualLyapunov (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hε : 0 < ε) (hγ : 0 < γ) {z : ℝ → PiLp 2 E} (hz : IsMDSolution Ω ε γ ϑ U z)
    {xStar zStar : PiLp 2 E} (hxStar : xStar = productMirrorMap Ω ε ϑ zStar) (t : ℝ) :
    HasDerivAt (fun s ↦ mdDualLyapunov Ω ε γ ϑ (z s) zStar)
      (inner ℝ (productMirrorMap Ω ε ϑ (z t) - xStar) (U (productMirrorMap Ω ε ϑ (z t)))) t := by
  simpa only [hxStar] using hasDerivAt_mdDualLyapunov_of_hasDerivAt hϑ hε hγ.ne' (hz t) zStar

/-- Closed-interval Grönwall exponential decay from `g' s ≤ -lam * g s` on `Icc t₀ t`. -/
theorem le_mul_exp_of_hasDerivAt_le_neg_mul_Icc {g g' : ℝ → ℝ} {t₀ t lam : ℝ}
    (hg : ∀ s ∈ Icc t₀ t, HasDerivAt g (g' s) s)
    (hle : ∀ s ∈ Icc t₀ t, g' s ≤ -lam * g s) (ht : t₀ ≤ t) :
    g t ≤ g t₀ * Real.exp (-(lam * (t - t₀))) := by
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := g) (f' := g') (δ := g t₀) (K := -lam)
    (ε := 0) (a := t₀) (b := t) (fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs r hr ↦ (hg s (Ico_subset_Icc_self hs)).hasDerivWithinAt.liminf_right_slope_le hr)
    le_rfl (fun s hs ↦ by linarith [hle s (Ico_subset_Icc_self hs)]) t ⟨ht, le_rfl⟩
  simpa only [gronwallBound_ε0, neg_mul] using h

/-- Dual-primal Bregman comparison for `productMirrorMap`, valid unconditionally even on the
boundary whenever `ϑ` is Fréchet differentiable at `productMirrorMap Ω ε ϑ z`. -/
theorem mul_bregman_productMirrorMap_le_dual
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε)
    {z zStar : PiLp 2 E} (hdiff : ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ z p)) :
    ε * bregmanDivergence (productRegularizer ϑ)
        (productMirrorMap Ω ε ϑ zStar) (productMirrorMap Ω ε ϑ z) ≤
      bregmanDivergence (mirrorConj (piLpStrategySet Ω) ε (productRegularizer ϑ)) z zStar := by
  have hm := mul_bregmanDivergence_mirrorMap_le_bregmanDivergence_mirrorConj
    (isMirrorRegularizerOn_productRegularizer hϑ hρ) hε (z := z)
    (by rw [← productMirrorMap_eq_mirrorMap hϑ hρ hε z]
        exact differentiableAt_productRegularizer hdiff) zStar
  rwa [← productMirrorMap_eq_mirrorMap hϑ hρ hε z,
    ← productMirrorMap_eq_mirrorMap hϑ hρ hε zStar] at hm

/-- Exact dual-primal Lyapunov identification `mdDualLyapunov Ω ε γ ϑ z zStar =
γ⁻¹ * ε * D_h(C_ε(zStar), C_ε(z))` when `C_ε(z) ∈ intrinsicInterior ℝ (piLpStrategySet Ω)` and
`ϑ` is Fréchet differentiable at `C_ε(z)`. -/
theorem mdDualLyapunov_eq_div_mul_bregmanDivergence
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε)
    {z zStar : PiLp 2 E}
    (hint : productMirrorMap Ω ε ϑ z ∈ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hdiff : ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ z p)) :
    mdDualLyapunov Ω ε γ ϑ z zStar = γ⁻¹ * ε * bregmanDivergence (productRegularizer ϑ)
      (productMirrorMap Ω ε ϑ zStar) (productMirrorMap Ω ε ϑ z) := by
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ hρ
  have hz_eq := productMirrorMap_eq_mirrorMap hϑ hρ hε z
  rw [mdDualLyapunov_eq_bregmanDivergence_mirrorConj hϑ hρ hε,
    bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence hreg hε (hz_eq ▸ hint)
      (hz_eq ▸ differentiableAt_productRegularizer hdiff) zStar,
    ← hz_eq, ← productMirrorMap_eq_mirrorMap hϑ hρ hε zStar, mul_assoc]

section MDRateSection

variable (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
include hϑ hρ hε hγ

/-- Exponential Bregman divergence convergence rate along any dual curve whose Lyapunov derivative
satisfies `V' s ≤ -α * D_h(xRef, C_ε(z s))` on an interior differentiable segment `[t₀, t]`. -/
theorem bregman_rate_of_lyapunov_deriv_le {α : ℝ} {z : ℝ → PiLp 2 E} {zRef xRef : PiLp 2 E}
    (hxRef : xRef = productMirrorMap Ω ε ϑ zRef) {V' : ℝ → ℝ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hV_deriv : ∀ s ∈ Icc t₀ t, HasDerivAt (fun r ↦ mdDualLyapunov Ω ε γ ϑ (z r) zRef) (V' s) s)
    (hx_int : ∀ s ∈ Icc t₀ t,
      productMirrorMap Ω ε ϑ (z s) ∈ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff : ∀ s ∈ Icc t₀ t, ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p))
    (hbound : ∀ s ∈ Icc t₀ t,
      V' s ≤ -α * bregmanDivergence (productRegularizer ϑ) xRef (productMirrorMap Ω ε ϑ (z s))) :
    bregmanDivergence (productRegularizer ϑ) xRef (productMirrorMap Ω ε ϑ (z t)) ≤
      Real.exp (-(γ * α * ε⁻¹ * (t - t₀))) *
        bregmanDivergence (productRegularizer ϑ) xRef (productMirrorMap Ω ε ϑ (z t₀)) := by
  have hV_eq : ∀ s ∈ Icc t₀ t, mdDualLyapunov Ω ε γ ϑ (z s) zRef =
      γ⁻¹ * ε * bregmanDivergence (productRegularizer ϑ) xRef (productMirrorMap Ω ε ϑ (z s)) :=
    fun s hs ↦ hxRef ▸ mdDualLyapunov_eq_div_mul_bregmanDivergence hϑ hρ hε (hx_int s hs)
      (hx_diff s hs)
  have hgron := le_mul_exp_of_hasDerivAt_le_neg_mul_Icc hV_deriv (fun s hs ↦ by
    rw [hV_eq s hs, ← mul_assoc,
      show -(γ * α * ε⁻¹) * (γ⁻¹ * ε) = -α by field_simp [hγ.ne', hε.ne']]; exact hbound s hs) ht
  rw [hV_eq t ⟨ht, le_rfl⟩, hV_eq t₀ ⟨le_rfl, ht⟩] at hgron
  exact le_of_mul_le_mul_left (by linarith :
    γ⁻¹ * ε * bregmanDivergence (productRegularizer ϑ) xRef (productMirrorMap Ω ε ϑ (z t)) ≤
      (γ⁻¹ * ε) * (Real.exp (-(γ * α * ε⁻¹ * (t - t₀))) *
        bregmanDivergence (productRegularizer ϑ) xRef (productMirrorMap Ω ε ϑ (z t₀))))
    (mul_pos (inv_pos.mpr hγ) hε)

/-- Exponential Bregman divergence convergence rate along Mirror Descent on guarded interior
trajectories in `η`-relatively strongly monotone games. -/
theorem md_rate_bregman_of_mem_intrinsicInterior
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsMDSolution Ω ε γ ϑ U z) {xStar zStar : PiLp 2 E}
    (hrest : IsMDRestPoint Ω ε ϑ U xStar zStar) (hxStar_D : xStar ∈ D)
    (hxStar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xStar p)) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_mem : ∀ s ∈ Icc t₀ t,
      productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff : ∀ s ∈ Icc t₀ t, ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z t)) ≤
      Real.exp (-(γ * η * ε⁻¹ * (t - t₀))) *
        bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z t₀)) := by
  refine bregman_rate_of_lyapunov_deriv_le hϑ hρ hε hγ hrest.2 ht
    (fun s _ ↦ hasDerivAt_mdDualLyapunov hϑ hε hγ hz hrest.2 s)
    (fun s hs ↦ (hx_mem s hs).2) hx_diff fun s hs ↦ ?_
  set xs := productMirrorMap Ω ε ϑ (z s)
  have hnc : inner ℝ (xs - xStar) (U xStar) ≤ 0 := by
    rw [real_inner_comm]; exact hrest.1 xs (productMirrorMap_mem hϑ hε (z s))
  have hsplit : inner ℝ (xs - xStar) (U xs) =
      inner ℝ (U xs - U xStar) (xs - xStar) + inner ℝ (xs - xStar) (U xStar) := by
    rw [real_inner_comm (xs - xStar) (U xs - U xStar), inner_sub_right, sub_add_cancel]
  have hmon := hrel.2 xs (hx_mem s hs).1 xStar hxStar_D
  have hb_nn := bregmanDivergence_productRegularizer_nonneg_of_differentiableAt hϑ hρ
    (productMirrorMap_mem hϑ hε (z s)) (hrest.2 ▸ productMirrorMap_mem hϑ hε zStar) hxStar_diff
  nlinarith [hrel.1]

/-- Exponential squared-norm convergence rate along Mirror Descent on guarded interior
trajectories in `η`-relatively strongly monotone games. -/
theorem md_rate_norm_sq_of_mem_intrinsicInterior
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsMDSolution Ω ε γ ϑ U z) {xStar zStar : PiLp 2 E}
    (hrest : IsMDRestPoint Ω ε ϑ U xStar zStar) (hxStar_D : xStar ∈ D)
    (hxStar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xStar p)) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_mem : ∀ s ∈ Icc t₀ t,
      productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff : ∀ s ∈ Icc t₀ t, ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    ‖xStar - productMirrorMap Ω ε ϑ (z t)‖ ^ 2 ≤
      2 * ρ⁻¹ * Real.exp (-(γ * η * ε⁻¹ * (t - t₀))) *
        bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z t₀)) :=
  norm_sq_rate_of_bregman_rate hϑ hρ hε (hrest.2 ▸ productMirrorMap_mem hϑ hε zStar)
    (hx_diff t ⟨ht, le_rfl⟩)
    (md_rate_bregman_of_mem_intrinsicInterior hϑ hρ hε hγ hrel hz hrest hxStar_D hxStar_diff
      ht hx_mem hx_diff)

/-- Explicit convergence `productMirrorMap Ω ε ϑ (z t) → xStar` as `t → ∞` along Mirror
Descent on guarded interior trajectories in `η`-relatively strongly monotone games. -/
theorem md_tendsto_of_mem_intrinsicInterior
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsMDSolution Ω ε γ ϑ U z) {xStar zStar : PiLp 2 E}
    (hrest : IsMDRestPoint Ω ε ϑ U xStar zStar) (hxStar_D : xStar ∈ D)
    (hxStar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xStar p))
    (hx_mem : ∀ s ∈ Ici (0 : ℝ),
      productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff : ∀ s ∈ Ici (0 : ℝ), ∀ p,
      DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    Tendsto (fun t ↦ productMirrorMap Ω ε ϑ (z t)) atTop (𝓝 xStar) := by
  have hα : 0 < γ * η * ε⁻¹ := mul_pos (mul_pos hγ hrel.1) (inv_pos.mpr hε)
  refine tendsto_of_norm_sub_sq_le_exp
    (C := 2 * ρ⁻¹ * bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z 0)))
    hα ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hbd := md_rate_norm_sq_of_mem_intrinsicInterior hϑ hρ hε hγ hrel hz hrest hxStar_D
    hxStar_diff ht (fun s hs ↦ hx_mem s hs.1) (fun s hs ↦ hx_diff s hs.1)
  rw [sub_zero] at hbd; exact hbd.trans_eq (by ring)

end MDRateSection

/-- Euclidean distance convergence rate along Mirror Descent with quadratic regularizer
`ϑ p x = (1 / 2) * ‖x‖ ^ 2` on guarded interior trajectories. -/
theorem md_rate_euclidean
    (hne : ∀ p, (Ω p).Nonempty) (hcomp : ∀ p, IsCompact (Ω p)) (hconv : ∀ p, Convex ℝ (Ω p))
    (hε : 0 < ε) (hγ : 0 < γ)
    (hrel : IsRelStronglyMonotoneGameOn D η
      (productRegularizer (fun p ↦ (euclideanRegularizer : E p → ℝ))) U)
    {z : ℝ → PiLp 2 E} (hz : IsMDSolution Ω ε γ (fun p ↦ (euclideanRegularizer : E p → ℝ)) U z)
    {xStar zStar : PiLp 2 E}
    (hrest : IsMDRestPoint Ω ε (fun p ↦ (euclideanRegularizer : E p → ℝ)) U xStar zStar)
    (hxStar_D : xStar ∈ D) {t : ℝ} (ht : 0 ≤ t)
    (hx_mem : ∀ s ∈ Icc 0 t,
      productMirrorMap Ω ε (fun p ↦ (euclideanRegularizer : E p → ℝ)) (z s) ∈
        D ∩ intrinsicInterior ℝ (piLpStrategySet Ω)) :
    ‖xStar - productMirrorMap Ω ε (fun p ↦ (euclideanRegularizer : E p → ℝ)) (z t)‖ ≤
      Real.sqrt (Real.exp (-(γ * η * ε⁻¹ * t)) * ∑ p, ‖xStar p -
        productMirrorMap Ω ε (fun p ↦ (euclideanRegularizer : E p → ℝ)) (z 0) p‖ ^ 2) := by
  have hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) 1 (euclideanRegularizer : E p → ℝ) :=
    fun p ↦ isMirrorRegularizerOn_euclideanRegularizer (hne p) (hcomp p) (hconv p)
  have hnsq := md_rate_norm_sq_of_mem_intrinsicInterior hϑ one_pos hε hγ hrel hz hrest hxStar_D
    (fun p ↦ differentiableAt_euclideanRegularizer (xStar p)) ht hx_mem
    (fun s _ p ↦ differentiableAt_euclideanRegularizer _)
  rw [bregmanDivergence_productRegularizer_eq_sum
    (fun p ↦ differentiableAt_euclideanRegularizer _)] at hnsq
  simp_rw [bregmanDivergence_euclideanRegularizer, ← Finset.mul_sum, sub_zero] at hnsq
  exact Real.le_sqrt_of_sq_le (by linarith)

section MerelyAndNullMonotone

/-- Non-increasing dual Lyapunov function `mdDualLyapunov` along Mirror Descent in any merely
monotone game (`η = 0`). -/
theorem mdDualLyapunov_antitone_of_isMerelyMonotoneGameOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε) (hγ : 0 < γ)
    (hmono : IsMerelyMonotoneGameOn D U) {z : ℝ → PiLp 2 E} (hz : IsMDSolution Ω ε γ ϑ U z)
    {xStar zStar : PiLp 2 E} (hrest : IsMDRestPoint Ω ε ϑ U xStar zStar)
    (hxStar_D : xStar ∈ D) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_D : ∀ s ∈ Icc t₀ t, productMirrorMap Ω ε ϑ (z s) ∈ D) :
    mdDualLyapunov Ω ε γ ϑ (z t) zStar ≤ mdDualLyapunov Ω ε γ ϑ (z t₀) zStar := by
  let V : ℝ → ℝ := fun r ↦ mdDualLyapunov Ω ε γ ϑ (z r) zStar
  have hderiv : ∀ s ∈ Icc t₀ t,
      HasDerivAt V (inner ℝ (productMirrorMap Ω ε ϑ (z s) - xStar)
        (U (productMirrorMap Ω ε ϑ (z s)))) s :=
    fun s _ ↦ hasDerivAt_mdDualLyapunov hϑ hε hγ hz hrest.2 s
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ deriv_mdDualLyapunov_nonpos hϑ hε hrest hmono hxStar_D
      (hx_D s (interior_subset hs)))
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

/-- Non-expansion of the primal Bregman divergence `D_h(xStar, x(t)) ≤ D_h(xStar, x(t₀))` along
Mirror Descent in a merely monotone game (`η = 0`), requiring relative interiority at `t₀` and
differentiability of `ϑ` at `x(t₀)` and `x(t)`. -/
theorem md_bregman_le_of_isMerelyMonotoneGameOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hmono : IsMerelyMonotoneGameOn D U) {z : ℝ → PiLp 2 E} (hz : IsMDSolution Ω ε γ ϑ U z)
    {xStar zStar : PiLp 2 E} (hrest : IsMDRestPoint Ω ε ϑ U xStar zStar)
    (hxStar_D : xStar ∈ D) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_D : ∀ s ∈ Icc t₀ t, productMirrorMap Ω ε ϑ (z s) ∈ D)
    (hx₀_int : productMirrorMap Ω ε ϑ (z t₀) ∈ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx₀_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z t₀) p))
    (hx_diff_t : ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z t) p)) :
    bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z t)) ≤
      bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z t₀)) := by
  have hanti := mdDualLyapunov_antitone_of_isMerelyMonotoneGameOn hϑ hε hγ hmono hz hrest
    hxStar_D ht hx_D
  have hle_dual :
      bregmanDivergence (mirrorConj (piLpStrategySet Ω) ε (productRegularizer ϑ)) (z t) zStar ≤
        bregmanDivergence (mirrorConj (piLpStrategySet Ω) ε (productRegularizer ϑ))
          (z t₀) zStar := by
    rw [mdDualLyapunov_eq_bregmanDivergence_mirrorConj hϑ hρ hε,
      mdDualLyapunov_eq_bregmanDivergence_mirrorConj hϑ hρ hε] at hanti
    exact le_of_mul_le_mul_left hanti (inv_pos.mpr hγ)
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ hρ
  have hcmp := mul_bregman_productMirrorMap_le_dual hϑ hρ hε hx_diff_t (zStar := zStar)
  have heq₀ := bregmanDivergence_mirrorConj_eq_mul_bregmanDivergence hreg hε
    (productMirrorMap_eq_mirrorMap hϑ hρ hε (z t₀) ▸ hx₀_int)
    (productMirrorMap_eq_mirrorMap hϑ hρ hε (z t₀) ▸ differentiableAt_productRegularizer hx₀_diff)
    zStar
  rw [← productMirrorMap_eq_mirrorMap hϑ hρ hε (z t₀),
    ← productMirrorMap_eq_mirrorMap hϑ hρ hε zStar] at heq₀
  rw [← hrest.2] at hcmp heq₀
  exact le_of_mul_le_mul_left ((hcmp.trans hle_dual).trans_eq heq₀) hε

/-- Conservation of `mdDualLyapunov` along Mirror Descent in a null-monotone game with an
interior rest point `xStar ∈ intrinsicInterior ℝ (piLpStrategySet Ω)`. -/
theorem mdDualLyapunov_eq_const_of_isNullMonotoneGameOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε) (hγ : 0 < γ)
    (hnull : IsNullMonotoneGameOn D U) {z : ℝ → PiLp 2 E} (hz : IsMDSolution Ω ε γ ϑ U z)
    {xStar zStar : PiLp 2 E} (hrest : IsMDRestPoint Ω ε ϑ U xStar zStar)
    (hxStar_D : xStar ∈ D) (hxStar_int : xStar ∈ intrinsicInterior ℝ (piLpStrategySet Ω))
    {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_D : ∀ s ∈ Icc t₀ t, productMirrorMap Ω ε ϑ (z s) ∈ D) :
    mdDualLyapunov Ω ε γ ϑ (z t) zStar = mdDualLyapunov Ω ε γ ϑ (z t₀) zStar := by
  let l : PiLp 2 E →ₗ[ℝ] ℝ := (innerSL ℝ (U xStar)).toLinearMap
  let g : PiLp 2 E →ᵃ[ℝ] ℝ := AffineMap.const ℝ (PiLp 2 E) (l xStar) - l.toAffineMap
  have hg_apply : ∀ y : PiLp 2 E, g y = -inner ℝ (U xStar) (y - xStar) := fun y ↦ by
    simp only [g, l, FunLike.coe_sub, Pi.sub_apply, AffineMap.const_apply,
      LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    rw [inner_sub_right]; ring
  have hg_nn : ∀ y ∈ piLpStrategySet Ω, 0 ≤ g y := fun y hy ↦ by
    rw [hg_apply, neg_nonneg]; exact hrest.1 y hy
  have hnc_zero : ∀ y ∈ piLpStrategySet Ω, inner ℝ (U xStar) (y - xStar) = 0 := fun y hy ↦
    neg_eq_zero.mp (hg_apply y ▸
      TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hxStar_int (by simp [hg_apply]) hy)
  let V : ℝ → ℝ := fun r ↦ mdDualLyapunov Ω ε γ ϑ (z r) zStar
  have hderiv : ∀ s ∈ Icc t₀ t, HasDerivAt V 0 s := fun s hs ↦ by
    have hd := hasDerivAt_mdDualLyapunov hϑ hε hγ hz hrest.2 s
    set xs := productMirrorMap Ω ε ϑ (z s)
    have hval : inner ℝ (xs - xStar) (U xs) = 0 := by
      have hsplit : inner ℝ (xs - xStar) (U xs) =
          inner ℝ (U xs - U xStar) (xs - xStar) + inner ℝ (U xStar) (xs - xStar) := by
        rw [real_inner_comm (xs - xStar) (U xs - U xStar),
          real_inner_comm (xs - xStar) (U xStar), inner_sub_right, sub_add_cancel]
      rw [hsplit, hnull xs (hx_D s hs) xStar hxStar_D,
        hnc_zero xs (productMirrorMap_mem hϑ hε (z s)), add_zero]
    exact hval ▸ hd
  have hle : V t ≤ V t₀ := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t)
    (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs)).hasDerivWithinAt)
    (fun _ _ ↦ le_rfl) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hge : -V t ≤ -V t₀ := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t)
    (fun s hs ↦ (hderiv s hs).neg.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hderiv s (interior_subset hs)).neg.hasDerivWithinAt)
    (fun _ _ ↦ by norm_num) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  exact le_antisymm hle (by linarith)

/-- Conservation of the primal Bregman divergence `D_h(xStar, x(t)) = D_h(xStar, x(t₀))` along
Mirror Descent in a null-monotone game when `xStar`, `x(t₀)`, and `x(t)` lie in the relative
interior and `ϑ` is differentiable at `x(t₀)` and `x(t)`. -/
theorem md_bregman_eq_const_of_isNullMonotoneGameOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hnull : IsNullMonotoneGameOn D U) {z : ℝ → PiLp 2 E} (hz : IsMDSolution Ω ε γ ϑ U z)
    {xStar zStar : PiLp 2 E} (hrest : IsMDRestPoint Ω ε ϑ U xStar zStar)
    (hxStar_D : xStar ∈ D) (hxStar_int : xStar ∈ intrinsicInterior ℝ (piLpStrategySet Ω))
    {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_D : ∀ s ∈ Icc t₀ t, productMirrorMap Ω ε ϑ (z s) ∈ D)
    (hx₀_int : productMirrorMap Ω ε ϑ (z t₀) ∈ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx₀_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z t₀) p))
    (hx_int_t : productMirrorMap Ω ε ϑ (z t) ∈ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff_t : ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z t) p)) :
    bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z t)) =
      bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z t₀)) := by
  have hV := mdDualLyapunov_eq_const_of_isNullMonotoneGameOn hϑ hε hγ hnull hz hrest hxStar_D
    hxStar_int ht hx_D
  rw [mdDualLyapunov_eq_div_mul_bregmanDivergence hϑ hρ hε hx_int_t hx_diff_t,
    mdDualLyapunov_eq_div_mul_bregmanDivergence hϑ hρ hε hx₀_int hx₀_diff, ← hrest.2] at hV
  exact mul_left_cancel₀ (mul_pos (inv_pos.mpr hγ) hε).ne' hV

/-- Unconditional Euclidean distance non-expansion along Mirror Descent in a merely monotone game:
if `x(t₀)` lies in `intrinsicInterior ℝ (piLpStrategySet Ω)`, then
`‖xStar - x(t)‖ ≤ ‖xStar - x(t₀)‖` for all `t₀ ≤ t`, with no interiority assumption on
`(t₀, t]`. -/
theorem norm_sub_mirrorMap_euclidean_le_of_isMerelyMonotoneGameOn
    (hne : ∀ p, (Ω p).Nonempty) (hcomp : ∀ p, IsCompact (Ω p)) (hconv : ∀ p, Convex ℝ (Ω p))
    (hε : 0 < ε) (hγ : 0 < γ) (hmono : IsMerelyMonotoneGameOn D U)
    {z : ℝ → PiLp 2 E}
    (hz : IsMDSolution Ω ε γ (fun p ↦ (euclideanRegularizer : E p → ℝ)) U z)
    {xStar zStar : PiLp 2 E}
    (hrest : IsMDRestPoint Ω ε (fun p ↦ (euclideanRegularizer : E p → ℝ)) U xStar zStar)
    (hxStar_D : xStar ∈ D) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_D : ∀ s ∈ Icc t₀ t,
      productMirrorMap Ω ε (fun p ↦ (euclideanRegularizer : E p → ℝ)) (z s) ∈ D)
    (hx₀_int : productMirrorMap Ω ε (fun p ↦ (euclideanRegularizer : E p → ℝ)) (z t₀) ∈
      intrinsicInterior ℝ (piLpStrategySet Ω)) :
    ‖xStar - productMirrorMap Ω ε (fun p ↦ (euclideanRegularizer : E p → ℝ)) (z t)‖ ≤
      ‖xStar - productMirrorMap Ω ε (fun p ↦ (euclideanRegularizer : E p → ℝ)) (z t₀)‖ := by
  have hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) 1 (euclideanRegularizer : E p → ℝ) :=
    fun p ↦ isMirrorRegularizerOn_euclideanRegularizer (hne p) (hcomp p) (hconv p)
  have hbd := md_bregman_le_of_isMerelyMonotoneGameOn hϑ one_pos hε hγ hmono hz hrest hxStar_D ht
    hx_D hx₀_int (fun _ ↦ differentiableAt_euclideanRegularizer _)
    (fun _ ↦ differentiableAt_euclideanRegularizer _)
  rw [bregmanDivergence_productRegularizer_euclideanRegularizer,
    bregmanDivergence_productRegularizer_euclideanRegularizer] at hbd
  have hsq : ‖xStar - productMirrorMap Ω ε (fun p ↦ (euclideanRegularizer : E p → ℝ)) (z t)‖ ^ 2 ≤
      ‖xStar - productMirrorMap Ω ε (fun p ↦ (euclideanRegularizer : E p → ℝ)) (z t₀)‖ ^ 2 := by
    linarith
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

end MerelyAndNullMonotone

end Complete

section SteepRates

variable [∀ p, FiniteDimensional ℝ (E p)]

/-- Unconditional exponential Bregman divergence rate along Mirror Descent for steep regularizers
in finite dimensions. -/
theorem md_rate_bregman_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : intrinsicInterior ℝ (piLpStrategySet Ω) ⊆ D)
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsMDSolution Ω ε γ ϑ U z) {xStar : PiLp 2 E}
    (hxStar_int : xStar ∈ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hxStar_nc : ∀ y ∈ piLpStrategySet Ω, inner ℝ (U xStar) (y - xStar) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z t)) ≤
      Real.exp (-(γ * η * ε⁻¹ * t)) *
        bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z 0)) := by
  have hxStar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xStar p) := fun p ↦ (hsteep p).1 _ (by
    rw [intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff] at hxStar_int
    exact hxStar_int p)
  obtain ⟨zStar, hzStar⟩ := exists_productMirrorMap_eq_of_differentiableAt hϑ hε
    (intrinsicInterior_subset hxStar_int) hxStar_diff
  simpa only [sub_zero] using md_rate_bregman_of_mem_intrinsicInterior hϑ hρ hε hγ hrel hz
    ⟨hxStar_nc, hzStar⟩ (hD hxStar_int) hxStar_diff ht
    (fun s _ ↦ ⟨hD (productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ hε hsteep
      (z s)), productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ hε hsteep (z s)⟩)
    (fun s _ ↦ differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ hε hsteep
      (z s))

/-- Unconditional exponential squared-norm rate along Mirror Descent for steep regularizers in
finite dimensions. -/
theorem md_rate_norm_sq_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : intrinsicInterior ℝ (piLpStrategySet Ω) ⊆ D)
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsMDSolution Ω ε γ ϑ U z) {xStar : PiLp 2 E}
    (hxStar_int : xStar ∈ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hxStar_nc : ∀ y ∈ piLpStrategySet Ω, inner ℝ (U xStar) (y - xStar) ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖xStar - productMirrorMap Ω ε ϑ (z t)‖ ^ 2 ≤ 2 * ρ⁻¹ * Real.exp (-(γ * η * ε⁻¹ * t)) *
        bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z 0)) :=
  norm_sq_rate_of_bregman_rate hϑ hρ hε (intrinsicInterior_subset hxStar_int)
    (differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ hε hsteep (z t))
    (md_rate_bregman_of_isSteepRegularizerOn hϑ hρ hε hγ hsteep hD hrel hz hxStar_int
      hxStar_nc ht)

/-- Unconditional convergence `productMirrorMap Ω ε ϑ (z t) → xStar` as `t → ∞` along Mirror
Descent for steep regularizers in finite dimensions. -/
theorem md_tendsto_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : intrinsicInterior ℝ (piLpStrategySet Ω) ⊆ D)
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsMDSolution Ω ε γ ϑ U z) {xStar : PiLp 2 E}
    (hxStar_int : xStar ∈ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hxStar_nc : ∀ y ∈ piLpStrategySet Ω, inner ℝ (U xStar) (y - xStar) ≤ 0) :
    Tendsto (fun t ↦ productMirrorMap Ω ε ϑ (z t)) atTop (𝓝 xStar) := by
  have hα : 0 < γ * η * ε⁻¹ := mul_pos (mul_pos hγ hrel.1) (inv_pos.mpr hε)
  refine tendsto_of_norm_sub_sq_le_exp
    (C := 2 * ρ⁻¹ * bregmanDivergence (productRegularizer ϑ) xStar (productMirrorMap Ω ε ϑ (z 0)))
    hα ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hbd := md_rate_norm_sq_of_isSteepRegularizerOn hϑ hρ hε hγ hsteep hD hrel hz
    hxStar_int hxStar_nc ht
  exact hbd.trans_eq (by ring)

end SteepRates

/-- Entropic-softmax KL convergence rate along Mirror Descent on products of probability
simplices. -/
theorem md_rate_softmax_kl {A : ι → Type*} [∀ p, Fintype (A p)] [∀ p, Nonempty (A p)]
    {ε γ η : ℝ} {D : Set (PiLp 2 (fun p ↦ EuclideanSpace ℝ (A p)))}
    {U : PiLp 2 (fun p ↦ EuclideanSpace ℝ (A p)) → PiLp 2 (fun p ↦ EuclideanSpace ℝ (A p))}
    (hε : 0 < ε) (hγ : 0 < γ)
    (hD : intrinsicInterior ℝ (piLpStrategySet (fun p ↦ euclideanSimplex (A p))) ⊆ D)
    (hrel : IsRelStronglyMonotoneGameOn D η
      (productRegularizer (fun p ↦ (negEntropyRegularizer : EuclideanSpace ℝ (A p) → ℝ))) U)
    {z : ℝ → PiLp 2 (fun p ↦ EuclideanSpace ℝ (A p))}
    (hz : IsMDSolution (fun p ↦ euclideanSimplex (A p)) ε γ
      (fun p ↦ (negEntropyRegularizer : EuclideanSpace ℝ (A p) → ℝ)) U z)
    {xStar : PiLp 2 (fun p ↦ EuclideanSpace ℝ (A p))}
    (hxStar_int : xStar ∈ intrinsicInterior ℝ (piLpStrategySet (fun p ↦ euclideanSimplex (A p))))
    (hxStar_nc : ∀ y ∈ piLpStrategySet (fun p ↦ euclideanSimplex (A p)),
      inner ℝ (U xStar) (y - xStar) ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖xStar - WithLp.toLp 2 (fun p ↦ softmaxMap ε (z t p))‖ ≤
      Real.sqrt (2 * Real.exp (-(γ * η * ε⁻¹ * t)) *
        ∑ p, ∑ a : A p, xStar p a * Real.log (xStar p a / softmaxMap ε (z 0 p) a)) := by
  let Ω : ∀ p, Set (EuclideanSpace ℝ (A p)) := fun p ↦ euclideanSimplex (A p)
  let ϑ : ∀ p, EuclideanSpace ℝ (A p) → ℝ := fun p ↦ negEntropyRegularizer
  have hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) 1 (ϑ p) := fun _ ↦
    isMirrorRegularizerOn_negEntropyRegularizer
  have hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p) := fun _ ↦
    isSteepRegularizerOn_negEntropyRegularizer
  have hnsq := md_rate_norm_sq_of_isSteepRegularizerOn hϑ one_pos hε hγ hsteep hD hrel hz
    hxStar_int hxStar_nc ht
  have hx0_int :=
    productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ hε hsteep (z 0)
  rw [intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff] at hx0_int
  have hpm : productMirrorMap Ω ε ϑ (z t) = WithLp.toLp 2 (fun p ↦ softmaxMap ε (z t p)) := by
    ext p a; rw [productMirrorMap_apply, mirrorMap_negEntropyRegularizer_eq_softmaxMap hε (z t p),
      PiLp.toLp_apply]
  rw [hpm, bregmanDivergence_productRegularizer_eq_sum
    (differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ hε hsteep (z 0))]
    at hnsq
  have hb_eq : ∑ p, bregmanDivergence (ϑ p) (xStar p) (productMirrorMap Ω ε ϑ (z 0) p) =
      ∑ p, ∑ a : A p, xStar p a * Real.log (xStar p a / softmaxMap ε (z 0 p) a) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [bregmanDivergence_negEntropyRegularizer_eq_kl
        (mem_piLpStrategySet_iff.mp (intrinsicInterior_subset hxStar_int) p) (hx0_int p),
        productMirrorMap_apply, mirrorMap_negEntropyRegularizer_eq_softmaxMap hε (z 0 p)]
  rw [hb_eq] at hnsq; simp only [inv_one, mul_one] at hnsq; exact Real.le_sqrt_of_sq_le hnsq

end MirrorDescentLyapunovAndRates

/-! ### Section 4.1c: Note 2 1D Helpers and MD Boundary Counterexample -/

section ErratumBCounterexamples

/-- The quadratic regularizer `euclideanRegularizer` is a `1`-strongly convex mirror regularizer
on `Set.Icc (-1 : ℝ) 1`. -/
theorem isMirrorRegularizerOn_Icc_neg_one_one :
    IsMirrorRegularizerOn (Set.Icc (-1 : ℝ) 1) 1 (euclideanRegularizer : ℝ → ℝ) :=
  isMirrorRegularizerOn_euclideanRegularizer (Set.nonempty_Icc.mpr (by norm_num))
    isCompact_Icc (convex_Icc (-1) 1)

/-- On `[-1, 1]` with `ε = 1`, `mirrorMap` of `euclideanRegularizer` saturates to `1` for
`1 ≤ r`. -/
theorem mirrorMap_Icc_one_euclideanRegularizer_of_one_le {r : ℝ} (hr : 1 ≤ r) :
    mirrorMap (Set.Icc (-1 : ℝ) 1) 1 (euclideanRegularizer : ℝ → ℝ) r = 1 := by
  refine (mirrorMap_eq_iff isMirrorRegularizerOn_Icc_neg_one_one one_pos).mpr
    ⟨⟨by norm_num, le_rfl⟩, fun y hy ↦ ?_⟩
  change inner ℝ y r - 1 * euclideanRegularizer y ≤ inner ℝ 1 r - 1 * euclideanRegularizer 1
  have hy1 : y ≤ 1 := hy.2
  rw [Real.inner_apply, Real.inner_apply, one_mul, one_mul, euclideanRegularizer_apply,
    euclideanRegularizer_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith [sq_nonneg (y - 1), mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hy1)]

/-- On `[-1, 1]` with `ε = 1`, `mirrorMap` of `euclideanRegularizer` is the identity on
`[-1, 1]`. -/
theorem mirrorMap_Icc_one_euclideanRegularizer_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    mirrorMap (Set.Icc (-1 : ℝ) 1) 1 (euclideanRegularizer : ℝ → ℝ) r = r := by
  simpa only [one_smul, gradient_euclideanRegularizer] using mirrorMap_smul_gradient
    isMirrorRegularizerOn_Icc_neg_one_one one_pos hr (differentiableAt_euclideanRegularizer r)

/-- Exact 1-player Bregman divergence `(1 / 2) * (x 0 - y 0) ^ 2` for the quadratic product
regularizer on `PiLp 2 (fun _ : Fin 1 ↦ ℝ)`. -/
theorem bregmanDivergence_fin1_euclidean (x y : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) :
    bregmanDivergence (productRegularizer (fun _ ↦ (euclideanRegularizer : ℝ → ℝ))) x y =
      (1 / 2 : ℝ) * (x 0 - y 0) ^ 2 := by
  rw [bregmanDivergence_productRegularizer_eq_sum
    (fun _ ↦ differentiableAt_euclideanRegularizer _)]
  simp [bregmanDivergence_euclideanRegularizer]

/-- The origin `0` lies in the relative interior of
`piLpStrategySet (fun _ : Fin 1 ↦ [-1, 1])`. -/
theorem zero_mem_intrinsicInterior_fin1_Icc : (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) ∈
    intrinsicInterior ℝ (piLpStrategySet (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1)) := by
  rw [intrinsicInterior_piLpStrategySet, mem_piLpStrategySet_iff]; intro _
  have hint : (interior (Set.Icc (-1 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]; exact ⟨0, by norm_num, zero_lt_one⟩
  rw [(intrinsicInterior_of_interior_nonempty hint).1, interior_Icc]
  exact ⟨by norm_num, zero_lt_one⟩

/-- Counterexample showing exponential MD convergence fails on the boundary of non-steep
regularizers (`Ω = [-1, 1]`, quadratic regularizer) at `t = 1`. -/
theorem erratum_md_nonsteep_boundary_counterexample :
    let Ω : Fin 1 → Set ℝ := fun _ ↦ Set.Icc (-1 : ℝ) 1
    let ϑ : Fin 1 → ℝ → ℝ := fun _ ↦ euclideanRegularizer
    let U : PiLp 2 (fun _ : Fin 1 ↦ ℝ) → PiLp 2 (fun _ : Fin 1 ↦ ℝ) := fun x ↦ -x
    let z : ℝ → PiLp 2 (fun _ : Fin 1 ↦ ℝ) :=
      fun t ↦ WithLp.toLp 2 fun _ ↦ if t ≤ 9 then 10 - t else Real.exp (9 - t)
    (∀ p, IsMirrorRegularizerOn (Ω p) 1 (ϑ p)) ∧
      IsRelStronglyMonotoneGameOn (piLpStrategySet Ω) 1 (productRegularizer ϑ) U ∧
      IsMDRestPoint Ω 1 ϑ U 0 0 ∧
      (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) ∈ intrinsicInterior ℝ (piLpStrategySet Ω) ∧
      IsMDSolution Ω 1 1 ϑ U z ∧ Real.exp (-(1 * 1 * 1⁻¹ * 1)) *
          bregmanDivergence (productRegularizer ϑ) 0 (productMirrorMap Ω 1 ϑ (z 0)) <
        bregmanDivergence (productRegularizer ϑ) 0 (productMirrorMap Ω 1 ϑ (z 1)) := by
  intro Ω ϑ U z
  refine ⟨fun _ ↦ isMirrorRegularizerOn_Icc_neg_one_one, ⟨one_pos, fun x _ y _ ↦ ?_⟩, ?_,
    zero_mem_intrinsicInterior_fin1_Icc, ?_, ?_⟩
  · have hbr : ∀ u v : PiLp 2 (fun _ : Fin 1 ↦ ℝ),
        bregmanDivergence (productRegularizer ϑ) u v = (1 / 2 : ℝ) * ‖u - v‖ ^ 2 := fun u v ↦ by
      rw [bregmanDivergence_fin1_euclidean, PiLp.norm_sq_eq_of_L2]; simp
    rw [hbr, hbr, norm_sub_rev y x, show U x - U y = -(x - y) by simp only [U]; abel,
      inner_neg_left, real_inner_self_eq_norm_sq]; linarith
  · refine ⟨fun y _ ↦ by simp [U], ?_⟩; ext p
    rw [PiLp.zero_apply, productMirrorMap_apply, PiLp.zero_apply,
      mirrorMap_Icc_one_euclideanRegularizer_of_mem_Icc ⟨by norm_num, zero_le_one⟩]
  · rw [isMDSolution_iff_forall]; intro t _
    let f : ℝ → ℝ := fun s ↦ if s ≤ 9 then 10 - s else Real.exp (9 - s)
    have hf1 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ 10 - r) (-1) s := fun s ↦ by
      have h : (fun r : ℝ ↦ 10 - r) = (fun _ ↦ (10 : ℝ)) - fun r ↦ r := rfl
      rw [h]; convert (hasDerivAt_const s (10 : ℝ)).sub (hasDerivAt_id' s) using 1; norm_num
    have hf2 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ Real.exp (9 - r)) (-Real.exp (9 - s)) s :=
      fun s ↦ by
        have h9 : HasDerivAt (fun r : ℝ ↦ 9 - r) (-1) s := by
          have h : (fun r : ℝ ↦ 9 - r) = (fun _ ↦ (9 : ℝ)) - fun r ↦ r := rfl
          rw [h]; convert (hasDerivAt_const s (9 : ℝ)).sub (hasDerivAt_id' s) using 1; norm_num
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (9 - s)).comp s h9
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (-(productMirrorMap Ω 1 ϑ (z s) 0)) s := by
      intro s; rcases lt_trichotomy s 9 with hlt | rfl | hgt
      · rw [show productMirrorMap Ω 1 ϑ (z s) 0 = 1 from
          mirrorMap_Icc_one_euclideanRegularizer_of_one_le
            (by change 1 ≤ f s; dsimp only [f]
                rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]; linarith)]
        exact (hf1 s).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun r hr ↦
            ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp hr).le h)
      · rw [show productMirrorMap Ω 1 ϑ (z 9) 0 = 1 from
          mirrorMap_Icc_one_euclideanRegularizer_of_one_le (by change 1 ≤ f 9; norm_num [f])]
        have hleft : HasDerivWithinAt f (-1) (Iic 9) 9 :=
          (hf1 9).hasDerivWithinAt.congr
            (fun r hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iic.mp hr) h) (by norm_num [f])
        have hright : HasDerivWithinAt f (-1) (Ici 9) 9 := by
          have hr' : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (9 - r)) (-1) (Ici 9) 9 := by
            simpa [sub_self, Real.exp_zero] using (hf2 9).hasDerivWithinAt
          refine hr'.congr (fun r (hr : 9 ≤ r) ↦ ?_) (by norm_num [f])
          rcases eq_or_lt_of_le hr with rfl | hlt
          · norm_num [f]
          · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)
        exact (hleft.union hright).hasDerivAt (by simp [Iic_union_Ici])
      · rw [show productMirrorMap Ω 1 ϑ (z s) 0 = Real.exp (9 - s) from by
          rw [productMirrorMap_apply,
            show z s 0 = Real.exp (9 - s) from ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge]
          exact mirrorMap_Icc_one_euclideanRegularizer_of_mem_Icc
            ⟨by linarith [Real.exp_pos (9 - s)], Real.exp_le_one_iff.mpr (by linarith)⟩]
        exact (hf2 s).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun r hr ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (mem_Ioi.mp hr)))
    simpa [z, U] using hf_deriv t
  · have hx0 : productMirrorMap Ω 1 ϑ (z 0) 0 = 1 :=
      mirrorMap_Icc_one_euclideanRegularizer_of_one_le
        (by change 1 ≤ if (0 : ℝ) ≤ 9 then 10 - 0 else Real.exp (9 - 0); norm_num)
    have hx1 : productMirrorMap Ω 1 ϑ (z 1) 0 = 1 :=
      mirrorMap_Icc_one_euclideanRegularizer_of_one_le
        (by change 1 ≤ if (1 : ℝ) ≤ 9 then 10 - 1 else Real.exp (9 - 1); norm_num)
    rw [bregmanDivergence_fin1_euclidean, bregmanDivergence_fin1_euclidean, hx0, hx1]
    simp only [PiLp.zero_apply, zero_sub, neg_sq, one_pow, mul_one, inv_one]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end ErratumBCounterexamples

end Papers.arxiv_2011_10682

end
