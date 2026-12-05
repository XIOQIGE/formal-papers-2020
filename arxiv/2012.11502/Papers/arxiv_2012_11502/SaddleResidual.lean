module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Jiani Wang, Liwei Zhang,
   "Majorized Semi-proximal Alternating Coordinate Method for Nonsmooth Convex-Concave Minimax
   Optimization", arXiv:2012.11502 (v1), https://arxiv.org/abs/2012.11502. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.QuasiFejer.MetricSubregularity
public import Papers.arxiv_2012_11502.ProblemFormulation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2012_11502.ProximalQuadratic
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# KKT Optimality, Proximal Saddle Residual, Metric Subregularity, and Benchmark Formulations

First-order subdifferential optimality, proximal saddle residual characterization, topological and
convex structure of the saddle-point set, local metric subregularity, and smooth and nonsmooth
benchmark saddle-point formulations on `WithLp 2 (X × Y)` for `arXiv:2012.11502v1`.

## Main declarations

* KKT generalized equation and proximal saddle residual: `IsSaddleKKT`,
  `mem_saddlePointSet_iff_isSaddleKKT`, `saddleResidual`, `norm_saddleResidual_sq`,
  `saddleResidual_eq_zero_iff_isSaddleKKT`, `mem_saddlePointSet_iff_saddleResidual_eq_zero`,
  `saddlePointSet_eq_preimage_saddleResidual_zero`, `proximalMap_zero`,
  `not_exists_isMinOn_sub_half_norm_sq`, `convex_saddlePointSet`, `continuousAt_saddleResidual`,
  `isClosed_saddlePointSet`.
* Local metric subregularity and bilinear witness: `IsLocallyMetricallySubregularAt`,
  `isLocallyMetricallySubregularAt_iff_closedBall`,
  `isLocallyMetricallySubregularAt_iff_metricallySubregularAt`,
  `saddleResidual_zero_bilinearCoupling_id`, `norm_saddleResidual_zero_bilinearCoupling_id`,
  `saddlePointSet_zero_bilinearCoupling_id`,
  `isLocallyMetricallySubregularAt_zero_bilinearCoupling_id`.
* Quadratic-bilinear couplings and linear regression: `quadBilinearCoupling`,
  `pderivX_quadBilinearCoupling`, `pderivY_quadBilinearCoupling`, `pgradX_quadBilinearCoupling`,
  `pgradY_quadBilinearCoupling`, `quadBilinearCoupling_slice_left`,
  `neg_quadBilinearCoupling_slice_right`, `isMajorizedConvexConcaveOn_quadBilinearCoupling`,
  `hasLipschitzFDerivOn_quadBilinearCoupling`, `linearRegressionCoupling`,
  `linearRegressionSaddlePoint`, `saddlePointSet_linearRegressionCoupling_eq_singleton`,
  `isLocallyMetricallySubregularAt_linearRegressionCoupling`.
* Nonsmooth $\ell_\infty$ minimax and constraint sets: `linfNormVec`, `linfConstrainedPotential`,
  `inGamma0_linfConstrainedPotential`, `linearEqConstraintSet`, `isClosed_linearEqConstraintSet`,
  `convex_linearEqConstraintSet`, `linearIneqConstraintSet`, `isClosed_linearIneqConstraintSet`,
  `convex_linearIneqConstraintSet`, `quadIneqConstraintSet`, `isClosed_quadIneqConstraintSet`,
  `convex_quadIneqConstraintSet`.

## Source correspondence

Anchored to `Majorized-spADM-minmax-Dec22.tex`
(`arXiv:2012.11502v1`):

* `\label{eq:KKT}`, `\label{eq:ST}`: `IsSaddleKKT`, `mem_saddlePointSet_iff_isSaddleKKT`,
  `saddleResidual`, `saddleResidual_eq_zero_iff_isSaddleKKT`,
  `mem_saddlePointSet_iff_saddleResidual_eq_zero`,
  `saddlePointSet_eq_preimage_saddleResidual_zero`, `not_exists_isMinOn_sub_half_norm_sq`,
  `convex_saddlePointSet`, `isClosed_saddlePointSet`.
* `\label{ass-MSR}`, `\label{eq:MSR}`: `IsLocallyMetricallySubregularAt`,
  `isLocallyMetricallySubregularAt_iff_closedBall`, `saddlePointSet_zero_bilinearCoupling_id`,
  `norm_saddleResidual_zero_bilinearCoupling_id`,
  `isLocallyMetricallySubregularAt_zero_bilinearCoupling_id`.
* `\label{Sec6}`, `\label{sspp}`, `\label{lr}`: `quadBilinearCoupling`,
  `isMajorizedConvexConcaveOn_quadBilinearCoupling`, `hasLipschitzFDerivOn_quadBilinearCoupling`,
  `linearRegressionCoupling`, `isMajorizedConvexConcaveOn_linearRegressionCoupling`,
  `hasLipschitzFDerivOn_linearRegressionCoupling`, `linearRegressionSaddlePoint`,
  `saddlePointSet_linearRegressionCoupling_eq_singleton`,
  `infDist_saddlePointSet_linearRegressionCoupling_le`,
  `isLocallyMetricallySubregularAt_linearRegressionCoupling`.
* `\label{cmm}`, `\label{example-alt}`: `linfNormVec`, `linfConstrainedPotential`,
  `inGamma0_linfConstrainedPotential`, `effDomProd_linfConstrainedPotential`,
  `minimaxLagrangian_linfConstrainedPotential_of_mem`, `linearEqConstraintSet`,
  `linearIneqConstraintSet`, `quadIneqConstraintSet`.

## Formalization notes

* Statement notes in Section 4 and `\label{Sec6}`: the displayed proximal-mapping formula following
  `\label{eq:ST}` writes `\psi(w') - \frac{1}{2}\|w' - w\|^2` with a minus sign where
  `\psi(w') + \frac{1}{2}\|w' - w\|^2` is intended (`not_exists_isMinOn_sub_half_norm_sq`); and the
  unconstrained indicator rewrite `\label{example-alt}` writes `+\delta_Y(y)` inside
  `\max_{y \in \mathbb{R}^m}` where `-\delta_Y(y)` (matching `L(x, y) = f(x) + K(x, y) - g(y)` for
  `g(y) = \delta_Y(y) + \mu_y \|y\|_\infty`) is intended.
-/

public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2012_11502

/-! ### Preliminary Bridges for $\Gamma_0$ and Zero Potentials -/

section Preliminaries
private lemma isProper_of_inGamma0 {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]
    {φ : E → EReal} (hφ : VariationalAnalysis.InGamma0 φ) : TauCeti.IsProper φ :=
  TauCeti.isProper_iff.mpr ⟨hφ.ne_bot, hφ.exists_ne_top⟩

private lemma norm_fst_le_of_L2 {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (w : WithLp 2 (X × Y)) : ‖w.fst‖ ≤ ‖w‖ :=
  (abs_le_of_sq_le_sq' (by nlinarith [WithLp.prod_norm_sq_eq_of_L2 w, sq_nonneg ‖w.snd‖])
    (norm_nonneg w)).2

private lemma norm_snd_le_of_L2 {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (w : WithLp 2 (X × Y)) : ‖w.snd‖ ≤ ‖w‖ :=
  (abs_le_of_sq_le_sq' (by nlinarith [WithLp.prod_norm_sq_eq_of_L2 w, sq_nonneg ‖w.fst‖])
    (norm_nonneg w)).2

/-- The identically zero extended-real potential belongs to `VariationalAnalysis.InGamma0`. -/
theorem inGamma0_zero {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E] :
    VariationalAnalysis.InGamma0 (0 : E → EReal) :=
  VariationalAnalysis.charIndicator_univ (E := E) ▸
    VariationalAnalysis.inGamma0_charIndicator_iff.mpr ⟨⟨0, trivial⟩, isClosed_univ, convex_univ⟩

/-- On any real Hilbert space, the proximal operator of `0` with `0 < τ` is the identity map. -/
theorem proximalMap_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {τ : ℝ≥0} (hτ : 0 < τ) (w : H) :
    TauCeti.proximalMap (0 : H → EReal) τ w = w := by
  have hz : VariationalAnalysis.InGamma0 (0 : H → EReal) := inGamma0_zero
  have hp : TauCeti.IsProper (0 : H → EReal) := isProper_of_inGamma0 hz
  rw [eq_comm, TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hp hz.convex_epigraph
    hz.lowerSemicontinuous hτ, TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hp
    hz.convex_epigraph hτ, sub_self, smul_zero,
    TauCeti.zero_mem_subdifferential_iff_forall_le (innerₗ H) hp]
  exact fun _ ↦ le_rfl

/-- Counterexample to the minus-sign typo in the quadratic penalty of the proximal objective: for
every `w : ℝ`, `w' ↦ 0 - (1 / 2) * ‖w' - w‖ ^ 2` admits no global minimizer on `Set.univ`. -/
theorem not_exists_isMinOn_sub_half_norm_sq (w : ℝ) :
    ¬ ∃ w' : ℝ, IsMinOn (fun w' : ℝ ↦ (0 : ℝ) - (1 / 2 : ℝ) * ‖w' - w‖ ^ 2) Set.univ w' := by
  rintro ⟨w', hw'⟩
  set u : ℝ := w + (‖w' - w‖ + 1)
  have hu_le : (0 : ℝ) - (1 / 2 : ℝ) * ‖w' - w‖ ^ 2 ≤ (0 : ℝ) - (1 / 2 : ℝ) * ‖u - w‖ ^ 2 :=
    hw' (mem_univ u)
  have hu_norm : ‖u - w‖ = ‖w' - w‖ + 1 := by
    rw [show u - w = ‖w' - w‖ + 1 by simp [u], Real.norm_of_nonneg (by positivity)]
  rw [hu_norm] at hu_le; nlinarith [norm_nonneg (w' - w)]

/-- At unit step size on `ℝ`, the proximal operator of `0` fixes every `w : ℝ`. -/
theorem proximalMap_zero_real_one (w : ℝ) : TauCeti.proximalMap (0 : ℝ → EReal) 1 w = w :=
  proximalMap_zero zero_lt_one w
end Preliminaries

/-! ### KKT Generalized Equation and Proximal Saddle Residual -/

section SaddleKKTAndResidual
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma mem_subdifferential_of_quad_upper {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → EReal} (hφ : VariationalAnalysis.InGamma0 φ)
    {x₀ u : E} (hx₀ : φ x₀ ≠ ⊤) {C : E → ℝ} (hC : ∀ d, 0 ≤ C d)
    (hineq : ∀ x', φ x' ≠ ⊤ → ∀ t : ℝ, 0 < t → t < 1 →
      t * ((φ x₀).toReal - (φ x').toReal) ≤
        -t * ⟪x' - x₀, u⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * C (x' - x₀)) :
    u ∈ TauCeti.subdifferential (innerₗ E) φ x₀ := by
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hφ.ne_bot hx₀).mpr
    fun x' hx' ↦ ?_
  rw [innerₗ_apply_apply]; by_contra! hgt
  set δ : ℝ := (φ x₀).toReal + ⟪x' - x₀, u⟫_ℝ - (φ x').toReal
  have hδ : 0 < δ := sub_pos.mpr hgt
  set c : ℝ := C (x' - x₀); have hc : 0 ≤ c := hC (x' - x₀)
  set t : ℝ := min (1 / 2 : ℝ) (δ / (c + 1))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_step := hineq x' hx' t ht_pos ((min_le_left _ _).trans_lt (by norm_num))
  have hδ_le : t * δ ≤ (1 / 2 : ℝ) * t ^ 2 * c := by
    have hδ_eq : t * δ = t * ((φ x₀).toReal - (φ x').toReal) + t * ⟪x' - x₀, u⟫_ℝ := by
      simp only [δ]; ring
    simp only [c] at ht_step ⊢; linarith
  have ht_c : t * (c + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hδ_div : δ ≤ (1 / 2 : ℝ) * (t * c) := le_of_mul_le_mul_left (by linarith) ht_pos
  nlinarith [mul_nonneg ht_pos.le hc]

section HilbertKKT
variable [CompleteSpace X] [CompleteSpace Y]

/-- First-order KKT subdifferential optimality condition for `minimaxLagrangian f g K` at `z`:
`-∇_x K(z) ∈ ∂f(z_1)` and `∇_y K(z) ∈ ∂g(z_2)`. -/
@[expose] def IsSaddleKKT (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) : Prop :=
  -pgradX K z ∈ TauCeti.subdifferential (innerₗ X) f z.ofLp.1 ∧
    pgradY K z ∈ TauCeti.subdifferential (innerₗ Y) g z.ofLp.2
theorem isSaddleKKT_def (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) : IsSaddleKKT f g K z =
      (-pgradX K z ∈ TauCeti.subdifferential (innerₗ X) f z.ofLp.1 ∧
        pgradY K z ∈ TauCeti.subdifferential (innerₗ Y) g z.ofLp.2) := rfl
@[grind =] theorem isSaddleKKT_iff {f : X → EReal} {g : Y → EReal}
    {K : WithLp 2 (X × Y) → ℝ} {z : WithLp 2 (X × Y)} : IsSaddleKKT f g K z ↔
      -pgradX K z ∈ TauCeti.subdifferential (innerₗ X) f z.ofLp.1 ∧
        pgradY K z ∈ TauCeti.subdifferential (innerₗ Y) g z.ofLp.2 := Iff.rfl

/-- Every point satisfying `IsSaddleKKT f g K` belongs to `effDomProd f g`. -/
theorem mem_effDomProd_of_isSaddleKKT {f : X → EReal} {g : Y → EReal} {K : WithLp 2 (X × Y) → ℝ}
    {z : WithLp 2 (X × Y)} (hz : IsSaddleKKT f g K z) : z ∈ effDomProd f g :=
  ⟨TauCeti.ne_top_of_mem_subdifferential (innerₗ X) hz.1,
    TauCeti.ne_top_of_mem_subdifferential (innerₗ Y) hz.2⟩

/-- On product real Hilbert spaces, under `InGamma0 f`, `InGamma0 g`, and
`IsMajorizedConvexConcaveOn f g O K Sf Sg`, saddle points of `minimaxLagrangian f g K` coincide with
solutions of `IsSaddleKKT f g K`. -/
theorem mem_saddlePointSet_iff_isSaddleKKT {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (z : WithLp 2 (X × Y)) :
    z ∈ saddlePointSet f g K ↔ IsSaddleKKT f g K z := by
  rw [mem_saddlePointSet_iff_toReal (isProper_of_inGamma0 hf) (isProper_of_inGamma0 hg),
    isSaddleKKT_iff]
  have hzz : WithLp.toLp 2 (z.ofLp.1, z.ofLp.2) = z := rfl
  constructor
  · rintro ⟨hz, hopt⟩
    refine ⟨mem_subdifferential_of_quad_upper hf hz.1
        (fun d ↦ hK.isPositive_left.inner_nonneg_left d) (fun x' hx' t ht0 ht1 ↦ ?_),
      mem_subdifferential_of_quad_upper hg hz.2
        (fun d ↦ hK.isPositive_right.inner_nonneg_left d) (fun y' hy' t ht0 ht1 ↦ ?_)⟩
    · set wt : X := (1 - t) • z.ofLp.1 + t • x'
      have hwt_epi := TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph hz.1 hx'
        (sub_nonneg.mpr ht1.le) ht0.le (by ring)
      have hwt_top : f wt ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hwt_epi
      have hwt_real : (f wt).toReal ≤ (1 - t) * (f z.ofLp.1).toReal + t * (f x').toReal := by
        rwa [← EReal.coe_toReal hwt_top (hf.ne_bot wt), EReal.coe_le_coe_iff] at hwt_epi
      have hsp := (hopt (WithLp.toLp 2 (wt, z.ofLp.2)) ⟨hwt_top, hz.2⟩).2
      dsimp only [WithLp.ofLp_toLp] at hsp
      have hmaj := hK.majorized_left (x := wt) (x' := z.ofLp.1) (y := z.ofLp.2)
        (hK.effDomProd_subset ⟨hwt_top, hz.2⟩) (by rw [hzz]; exact hK.effDomProd_subset hz)
      have hdiff : wt - z.ofLp.1 = t • (x' - z.ofLp.1) := by simp only [wt]; module
      rw [hzz, hdiff, map_smul, smul_eq_mul, map_smul, real_inner_smul_left,
        real_inner_smul_right] at hmaj
      rw [inner_neg_right, real_inner_comm (pgradX K z) (x' - z.ofLp.1), inner_pgradX]; nlinarith
    · set vt : Y := (1 - t) • z.ofLp.2 + t • y'
      have hvt_epi := TauCeti.le_coe_of_convex_epigraph hg.convex_epigraph hz.2 hy'
        (sub_nonneg.mpr ht1.le) ht0.le (by ring)
      have hvt_top : g vt ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hvt_epi
      have hvt_real : (g vt).toReal ≤ (1 - t) * (g z.ofLp.2).toReal + t * (g y').toReal := by
        rwa [← EReal.coe_toReal hvt_top (hg.ne_bot vt), EReal.coe_le_coe_iff] at hvt_epi
      have hsp := (hopt (WithLp.toLp 2 (z.ofLp.1, vt)) ⟨hz.1, hvt_top⟩).1
      dsimp only [WithLp.ofLp_toLp] at hsp
      have hmaj := hK.majorized_right (x := z.ofLp.1) (y := vt) (y' := z.ofLp.2)
        (hK.effDomProd_subset ⟨hz.1, hvt_top⟩) (by rw [hzz]; exact hK.effDomProd_subset hz)
      have hdiff : vt - z.ofLp.2 = t • (y' - z.ofLp.2) := by simp only [vt]; module
      rw [hzz, hdiff, map_smul, smul_eq_mul, map_smul, real_inner_smul_left,
        real_inner_smul_right] at hmaj
      rw [real_inner_comm (pgradY K z) (y' - z.ofLp.2), inner_pgradY]; nlinarith
  · rintro ⟨hx_sub, hy_sub⟩
    have hz : z ∈ effDomProd f g := mem_effDomProd_of_isSaddleKKT ⟨hx_sub, hy_sub⟩
    refine ⟨hz, fun z' hz' ↦ ⟨?_, ?_⟩⟩
    · have hg_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ Y) hy_sub hz'.2
      rw [innerₗ_apply_apply, real_inner_comm, inner_pgradY] at hg_sub
      have hKy := hK.neg_sub_pderivY_le hg.convex_epigraph
        (x := z.ofLp.1) (y := z'.ofLp.2) (y' := z.ofLp.2) ⟨hz.1, hz'.2⟩ hz
      rw [hzz] at hKy; linarith
    · have hf_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ X) hx_sub hz'.1
      rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm, inner_pgradX] at hf_sub
      have hKx := hK.add_pderivX_le hf.convex_epigraph
        (x := z'.ofLp.1) (x' := z.ofLp.1) (y := z.ofLp.2) ⟨hz'.1, hz.2⟩ hz
      rw [hzz] at hKx; linarith

/-- Unit-step proximal saddle residual operator
`R(z) = (z_1 - prox_f(z_1 - ∇_x K(z)), z_2 - prox_g(z_2 + ∇_y K(z)))` on `WithLp 2 (X × Y)`. -/
@[expose] def saddleResidual (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) : WithLp 2 (X × Y) :=
  WithLp.toLp 2 (z.ofLp.1 - TauCeti.proximalMap f 1 (z.ofLp.1 - pgradX K z),
    z.ofLp.2 - TauCeti.proximalMap g 1 (z.ofLp.2 + pgradY K z))
theorem saddleResidual_def (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) : saddleResidual f g K z =
      WithLp.toLp 2 (z.ofLp.1 - TauCeti.proximalMap f 1 (z.ofLp.1 - pgradX K z),
        z.ofLp.2 - TauCeti.proximalMap g 1 (z.ofLp.2 + pgradY K z)) := rfl
@[simp, grind =] theorem saddleResidual_fst (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    (saddleResidual f g K z).fst = z.fst - TauCeti.proximalMap f 1 (z.fst - pgradX K z) := rfl
@[simp, grind =] theorem saddleResidual_snd (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    (saddleResidual f g K z).snd = z.snd - TauCeti.proximalMap g 1 (z.snd + pgradY K z) := rfl

/-- Pythagorean expansion of the squared `L²` norm of `saddleResidual f g K z`. -/
theorem norm_saddleResidual_sq (f : X → EReal) (g : Y → EReal) (K : WithLp 2 (X × Y) → ℝ)
    (z : WithLp 2 (X × Y)) : ‖saddleResidual f g K z‖ ^ 2 =
      ‖z.ofLp.1 - TauCeti.proximalMap f 1 (z.ofLp.1 - pgradX K z)‖ ^ 2 +
        ‖z.ofLp.2 - TauCeti.proximalMap g 1 (z.ofLp.2 + pgradY K z)‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (saddleResidual f g K z)

/-- For unconstrained zero potentials, `saddleResidual 0 0 K` equals `saddleGrad K`. -/
@[simp] theorem saddleResidual_zero_zero (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    saddleResidual 0 0 K z = saddleGrad K z := by
  apply WithLp.ofLp_injective 2; ext <;> simp [proximalMap_zero zero_lt_one]

/-- On product real Hilbert spaces, under `InGamma0 f` and `InGamma0 g`,
`saddleResidual f g K z = 0` holds if and only if `IsSaddleKKT f g K z` holds. -/
theorem saddleResidual_eq_zero_iff_isSaddleKKT {f : X → EReal} {g : Y → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (K : WithLp 2 (X × Y) → ℝ) (z : WithLp 2 (X × Y)) :
    saddleResidual f g K z = 0 ↔ IsSaddleKKT f g K z := by
  have hfp := isProper_of_inGamma0 hf; have hgp := isProper_of_inGamma0 hg
  have h0 : saddleResidual f g K z = 0 ↔
      z.ofLp.1 = TauCeti.proximalMap f 1 (z.ofLp.1 - pgradX K z) ∧
        z.ofLp.2 = TauCeti.proximalMap g 1 (z.ofLp.2 + pgradY K z) :=
    ⟨fun h ↦ ⟨sub_eq_zero.mp (congrArg (fun p : WithLp 2 (X × Y) ↦ p.fst) h),
        sub_eq_zero.mp (congrArg (fun p : WithLp 2 (X × Y) ↦ p.snd) h)⟩,
      fun ⟨hx, hy⟩ ↦ WithLp.ofLp_injective 2 (Prod.ext (sub_eq_zero.mpr hx) (sub_eq_zero.mpr hy))⟩
  rw [h0, isSaddleKKT_iff,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hfp hf.convex_epigraph
      hf.lowerSemicontinuous zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hfp hf.convex_epigraph zero_lt_one,
    TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hgp hg.convex_epigraph
      hg.lowerSemicontinuous zero_lt_one,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hgp hg.convex_epigraph zero_lt_one]
  simp only [NNReal.coe_one, inv_one, one_smul, sub_sub_cancel_left, add_sub_cancel_left]

/-- Under `InGamma0 f`, `InGamma0 g`, and `IsMajorizedConvexConcaveOn f g O K Sf Sg`, `z` belongs to
`saddlePointSet f g K` if and only if `saddleResidual f g K z = 0`. -/
theorem mem_saddlePointSet_iff_saddleResidual_eq_zero {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (z : WithLp 2 (X × Y)) :
    z ∈ saddlePointSet f g K ↔ saddleResidual f g K z = 0 :=
  (mem_saddlePointSet_iff_isSaddleKKT hf hg hK z).trans
    (saddleResidual_eq_zero_iff_isSaddleKKT hf hg K z).symm

/-- Zero-preimage characterization `saddlePointSet f g K = saddleResidual f g K ⁻¹' {0}`. -/
theorem saddlePointSet_eq_preimage_saddleResidual_zero {f : X → EReal} {g : Y → EReal}
    {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) :
    saddlePointSet f g K = saddleResidual f g K ⁻¹' {0} := by
  ext z; simpa using mem_saddlePointSet_iff_saddleResidual_eq_zero hf hg hK z
end HilbertKKT

/-! ### Convexity and Closedness of the Saddle-Point Set -/

/-- Under `InGamma0 f`, `InGamma0 g`, and `IsMajorizedConvexConcaveOn f g O K Sf Sg`, the saddle
set `saddlePointSet f g K` is convex. -/
theorem convex_saddlePointSet {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))}
    {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) : Convex ℝ (saddlePointSet f g K) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_saddlePointSet_iff_couplingDiffL_nonneg (isProper_of_inGamma0 hf)
    (isProper_of_inGamma0 hg)] at hz₁ hz₂ ⊢
  set z := a • z₁ + b • z₂
  have hz_dom : z ∈ effDomProd f g :=
    convex_effDomProd hf.convex_epigraph hg.convex_epigraph hz₁.1 hz₂.1 ha hb hab
  refine ⟨hz_dom, fun z' hz' ↦ ?_⟩
  have hf_epi := TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph hz₁.1.1 hz₂.1.1 ha hb hab
  change f z.ofLp.1 ≤ _ at hf_epi
  have hf_le : (f z.ofLp.1).toReal ≤ a * (f z₁.ofLp.1).toReal + b * (f z₂.ofLp.1).toReal := by
    rwa [← EReal.coe_toReal hz_dom.1 (hf.ne_bot z.ofLp.1), EReal.coe_le_coe_iff] at hf_epi
  have hg_epi := TauCeti.le_coe_of_convex_epigraph hg.convex_epigraph hz₁.1.2 hz₂.1.2 ha hb hab
  change g z.ofLp.2 ≤ _ at hg_epi
  have hg_le : (g z.ofLp.2).toReal ≤ a * (g z₁.ofLp.2).toReal + b * (g z₂.ofLp.2).toReal := by
    rwa [← EReal.coe_toReal hz_dom.2 (hg.ne_bot z.ofLp.2), EReal.coe_le_coe_iff] at hg_epi
  have hKx : K (WithLp.toLp 2 (z.ofLp.1, z'.ofLp.2)) ≤
      a * K (WithLp.toLp 2 (z₁.ofLp.1, z'.ofLp.2)) +
        b * K (WithLp.toLp 2 (z₂.ofLp.1, z'.ofLp.2)) :=
    (hK.convexOn_left z'.ofLp.2 {x | f x ≠ ⊤} (TauCeti.convex_setOf_ne_top hf.convex_epigraph)
      (fun x hx ↦ hK.effDomProd_subset ⟨hx, hz'.2⟩)).2 hz₁.1.1 hz₂.1.1 ha hb hab
  have hKy : -K (WithLp.toLp 2 (z'.ofLp.1, z.ofLp.2)) ≤
      a * (-K (WithLp.toLp 2 (z'.ofLp.1, z₁.ofLp.2))) +
        b * (-K (WithLp.toLp 2 (z'.ofLp.1, z₂.ofLp.2))) :=
    (hK.convexOn_neg_right z'.ofLp.1 {y | g y ≠ ⊤} (TauCeti.convex_setOf_ne_top hg.convex_epigraph)
      (fun y hy ↦ hK.effDomProd_subset ⟨hz'.1, hy⟩)).2 hz₁.1.2 hz₂.1.2 ha hb hab
  have h1 := hz₁.2 z' hz'; have h2 := hz₂.2 z' hz'
  simp only [couplingDiffL_def] at h1 h2 ⊢
  have hc : (f z'.ofLp.1).toReal + (g z'.ofLp.2).toReal =
      a * ((f z'.ofLp.1).toReal + (g z'.ofLp.2).toReal) +
        b * ((f z'.ofLp.1).toReal + (g z'.ofLp.2).toReal) := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_nonneg ha h1, mul_nonneg hb h2]

section ClosedSaddlePointSet
variable [CompleteSpace X] [CompleteSpace Y]

/-- Continuity of `saddleResidual f g K` at any point `z ∈ O` under `InGamma0 f`, `InGamma0 g`, and
`HasLipschitzFDerivOn f g O K η₀`. -/
theorem continuousAt_saddleResidual {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))}
    {K : WithLp 2 (X × Y) → ℝ} {η₀ : ℝ} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (hLip : HasLipschitzFDerivOn f g O K η₀)
    {z : WithLp 2 (X × Y)} (hz : z ∈ O) : ContinuousAt (saddleResidual f g K) z := by
  have hgrad : ContinuousAt (saddleGrad K) z := by
    rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hLip.isOpen z hz
    refine ⟨min r (ε / η₀), lt_min hr_pos (div_pos hε hLip.pos), fun w hw ↦ ?_⟩
    rw [dist_eq_norm, norm_saddleGrad_sub_eq]
    exact (hLip.norm_fderiv_sub_le (hr_sub (lt_of_lt_of_le hw (min_le_left _ _))) hz).trans_lt <| by
      rw [← dist_eq_norm]; exact (lt_div_iff₀' hLip.pos).mp (lt_of_lt_of_le hw (min_le_right _ _))
  have hpgradX : ContinuousAt (pgradX K) z :=
    (WithLp.fstL 2 ℝ X Y).continuous.continuousAt.comp hgrad
  have hpgradY : ContinuousAt (pgradY K) z := by
    have hsnd : ContinuousAt (fun w ↦ (saddleGrad K w).snd) z :=
      (WithLp.sndL 2 ℝ X Y).continuous.continuousAt.comp hgrad
    have hfn : (-fun w ↦ (saddleGrad K w).snd) = pgradY K := funext fun w ↦ by simp
    exact hfn ▸ hsnd.neg
  have hprox_f := (TauCeti.lipschitzWith_proximalMap (isProper_of_inGamma0 hf) hf.convex_epigraph
    hf.lowerSemicontinuous zero_lt_one).continuous
  have hprox_g := (TauCeti.lipschitzWith_proximalMap (isProper_of_inGamma0 hg) hg.convex_epigraph
    hg.lowerSemicontinuous zero_lt_one).continuous
  have hfst : ContinuousAt (WithLp.fstL 2 ℝ X Y) z := (WithLp.fstL 2 ℝ X Y).continuous.continuousAt
  have hsnd : ContinuousAt (WithLp.sndL 2 ℝ X Y) z := (WithLp.sndL 2 ℝ X Y).continuous.continuousAt
  have hsum : saddleResidual f g K = fun w : WithLp 2 (X × Y) ↦
      inlL2 X Y (w.ofLp.1 - TauCeti.proximalMap f 1 (w.ofLp.1 - pgradX K w)) +
        inrL2 X Y (w.ofLp.2 - TauCeti.proximalMap g 1 (w.ofLp.2 + pgradY K w)) :=
    funext fun w ↦ by rw [saddleResidual_def, toLp_eq_inlL2_add_inrL2]
  rw [hsum]
  exact ((inlL2 X Y).continuous.continuousAt.comp
    (hfst.sub (hprox_f.continuousAt.comp (hfst.sub hpgradX)))).add
    ((inrL2 X Y).continuous.continuousAt.comp
      (hsnd.sub (hprox_g.continuousAt.comp (hsnd.add hpgradY))))

/-- On product real Hilbert spaces, under `InGamma0 f`, `InGamma0 g`,
`IsMajorizedConvexConcaveOn f g O K Sf Sg`, and `HasLipschitzFDerivOn f g O K η₀`, the saddle-point
set `saddlePointSet f g K` is closed. -/
theorem isClosed_saddlePointSet {f : X → EReal} {g : Y → EReal} {O : Set (WithLp 2 (X × Y))}
    {K : WithLp 2 (X × Y) → ℝ} {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y} {η₀ : ℝ}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) (hLip : HasLipschitzFDerivOn f g O K η₀) :
    IsClosed (saddlePointSet f g K) := by
  have hfp := isProper_of_inGamma0 hf; have hgp := isProper_of_inGamma0 hg
  refine IsSeqClosed.isClosed fun u z hu hz_lim ↦ ?_
  set z₀ := u 0
  have hz₀ : z₀ ∈ effDomProd f g := mem_effDomProd_of_mem_saddlePointSet hfp hgp (hu 0)
  have hz₀_O : z₀ ∈ O := hLip.effDomProd_subset hz₀
  set R : ℝ := ‖z - z₀‖ + 1
  have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg _) zero_le_one
  have hC_nn : 0 ≤ ‖fderiv ℝ K z₀‖ + η₀ * R :=
    add_nonneg (norm_nonneg (fderiv ℝ K z₀)) (mul_nonneg hLip.pos.le hR_nn)
  have hR_ev : ∀ᶠ n in atTop, ‖u n - z₀‖ ≤ R := by
    filter_upwards [hz_lim.eventually (Metric.ball_mem_nhds z zero_lt_one)] with n hn
    rw [dist_eq_norm] at hn
    calc ‖u n - z₀‖ = ‖(u n - z) + (z - z₀)‖ := by abel_nf
      _ ≤ ‖u n - z‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ R := by simp only [R]; linarith
  have hfderiv_le {w : WithLp 2 (X × Y)} (hw : w ∈ effDomProd f g) (hwR : ‖w - z₀‖ ≤ R) :
      ‖fderiv ℝ K w‖ ≤ ‖fderiv ℝ K z₀‖ + η₀ * R :=
    (norm_le_insert' _ _).trans <| add_le_add_right
      ((hLip.norm_fderiv_sub_le (hLip.effDomProd_subset hw) hz₀_O).trans
        (mul_le_mul_of_nonneg_left hwR hLip.pos.le)) _
  set Mx : ℝ := (f z₀.ofLp.1).toReal + (‖fderiv ℝ K z₀‖ + η₀ * R) * R
  have hfx_ev : ∀ᶠ n in atTop, f (u n).ofLp.1 ≤ (Mx : EReal) := by
    filter_upwards [hR_ev] with n hn_R
    obtain ⟨hun_dom, hun_opt⟩ := (mem_saddlePointSet_iff_toReal hfp hgp).mp (hu n)
    have hopt_x := (hun_opt z₀ hz₀).2
    set w := WithLp.toLp 2 (z₀.ofLp.1, (u n).ofLp.2)
    have hw_dom : w ∈ effDomProd f g := ⟨hz₀.1, hun_dom.2⟩
    have htan := hK.add_pderivX_le hf.convex_epigraph
      (x := (u n).ofLp.1) (x' := z₀.ofLp.1) (y := (u n).ofLp.2) hun_dom hw_dom
    have hww : WithLp.toLp 2 ((u n).ofLp.1, (u n).ofLp.2) = u n := rfl; rw [hww] at htan
    have hw_norm : ‖w - z₀‖ ≤ R := by
      have hw_sub : w - z₀ = inrL2 X Y ((u n - z₀).snd) :=
        WithLp.ofLp_injective 2 (Prod.ext (sub_self _) rfl)
      rw [hw_sub, norm_inrL2_apply]; exact (norm_snd_le_of_L2 _).trans hn_R
    have hpd : |pderivX K w ((u n).ofLp.1 - z₀.ofLp.1)| ≤ (‖fderiv ℝ K z₀‖ + η₀ * R) * R := by
      rw [pderivX_apply, ← Real.norm_eq_abs]
      exact (((fderiv ℝ K w).le_opNorm (inlL2 X Y _)).trans_eq
        (by rw [norm_inlL2_apply]; rfl)).trans
        (mul_le_mul (hfderiv_le hw_dom hw_norm) ((norm_fst_le_of_L2 _).trans hn_R)
          (norm_nonneg _) hC_nn)
    rw [← EReal.coe_toReal hun_dom.1 (hf.ne_bot _), EReal.coe_le_coe_iff]
    simp only [Mx]; linarith [neg_le_of_abs_le hpd]
  have hzx_top : f z.ofLp.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top Mx) <|
    ((lowerSemicontinuous_iff_isClosed_preimage.mp hf.lowerSemicontinuous)
      (Mx : EReal)).mem_of_tendsto
      ((WithLp.fstL 2 ℝ X Y).continuous.continuousAt.tendsto.comp hz_lim) hfx_ev
  set My : ℝ := (g z₀.ofLp.2).toReal + (‖fderiv ℝ K z₀‖ + η₀ * R) * R
  have hgy_ev : ∀ᶠ n in atTop, g (u n).ofLp.2 ≤ (My : EReal) := by
    filter_upwards [hR_ev] with n hn_R
    obtain ⟨hun_dom, hun_opt⟩ := (mem_saddlePointSet_iff_toReal hfp hgp).mp (hu n)
    have hopt_y := (hun_opt z₀ hz₀).1
    set w := WithLp.toLp 2 ((u n).ofLp.1, z₀.ofLp.2)
    have hw_dom : w ∈ effDomProd f g := ⟨hun_dom.1, hz₀.2⟩
    have htan := hK.neg_sub_pderivY_le hg.convex_epigraph
      (x := (u n).ofLp.1) (y := (u n).ofLp.2) (y' := z₀.ofLp.2) hun_dom hw_dom
    have hww : WithLp.toLp 2 ((u n).ofLp.1, (u n).ofLp.2) = u n := rfl; rw [hww] at htan
    have hw_norm : ‖w - z₀‖ ≤ R := by
      have hw_sub : w - z₀ = inlL2 X Y ((u n - z₀).fst) :=
        WithLp.ofLp_injective 2 (Prod.ext rfl (sub_self _))
      rw [hw_sub, norm_inlL2_apply]; exact (norm_fst_le_of_L2 _).trans hn_R
    have hpd : |pderivY K w ((u n).ofLp.2 - z₀.ofLp.2)| ≤ (‖fderiv ℝ K z₀‖ + η₀ * R) * R := by
      rw [pderivY_apply, ← Real.norm_eq_abs]
      exact (((fderiv ℝ K w).le_opNorm (inrL2 X Y _)).trans_eq
        (by rw [norm_inrL2_apply]; rfl)).trans
        (mul_le_mul (hfderiv_le hw_dom hw_norm) ((norm_snd_le_of_L2 _).trans hn_R)
          (norm_nonneg _) hC_nn)
    rw [← EReal.coe_toReal hun_dom.2 (hg.ne_bot _), EReal.coe_le_coe_iff]
    simp only [My]; linarith [le_abs_self (pderivY K w ((u n).ofLp.2 - z₀.ofLp.2))]
  have hzy_top : g z.ofLp.2 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top My) <|
    ((lowerSemicontinuous_iff_isClosed_preimage.mp hg.lowerSemicontinuous)
      (My : EReal)).mem_of_tendsto
      ((WithLp.sndL 2 ℝ X Y).continuous.continuousAt.tendsto.comp hz_lim) hgy_ev
  have hres_lim := (continuousAt_saddleResidual hf hg hLip
    (hLip.effDomProd_subset ⟨hzx_top, hzy_top⟩)).tendsto.comp hz_lim
  have hres_zero : (fun n ↦ saddleResidual f g K (u n)) = fun _ ↦ 0 :=
    funext fun n ↦ (mem_saddlePointSet_iff_saddleResidual_eq_zero hf hg hK (u n)).mp (hu n)
  rw [Function.comp_def, hres_zero] at hres_lim
  exact (mem_saddlePointSet_iff_saddleResidual_eq_zero hf hg hK z).mpr
    (tendsto_nhds_unique hres_lim tendsto_const_nhds)
end ClosedSaddlePointSet
end SaddleKKTAndResidual

/-! ### Local Metric Subregularity of the Proximal Saddle Residual -/

section MetricSubregularity
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Local metric subregularity of `saddleResidual f g K` at `(zStar, 0)`: there exist `ε₀ > 0` and
`κ₀ > 0` such that `Metric.infDist z (saddlePointSet f g K) ≤ κ₀ * ‖saddleResidual f g K z‖` for
every `z ∈ Metric.ball zStar ε₀`. -/
@[expose] def IsLocallyMetricallySubregularAt (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (zStar : WithLp 2 (X × Y)) : Prop :=
  ∃ ε₀ > 0, ∃ κ₀ > 0, ∀ z ∈ Metric.ball zStar ε₀,
    Metric.infDist z (saddlePointSet f g K) ≤ κ₀ * ‖saddleResidual f g K z‖
theorem isLocallyMetricallySubregularAt_def (f : X → EReal) (g : Y → EReal)
    (K : WithLp 2 (X × Y) → ℝ) (zStar : WithLp 2 (X × Y)) :
    IsLocallyMetricallySubregularAt f g K zStar =
      (∃ ε₀ > 0, ∃ κ₀ > 0, ∀ z ∈ Metric.ball zStar ε₀,
        Metric.infDist z (saddlePointSet f g K) ≤ κ₀ * ‖saddleResidual f g K z‖) := rfl
@[grind =] theorem isLocallyMetricallySubregularAt_iff {f : X → EReal} {g : Y → EReal}
    {K : WithLp 2 (X × Y) → ℝ} {zStar : WithLp 2 (X × Y)} :
    IsLocallyMetricallySubregularAt f g K zStar ↔
      ∃ ε₀ > 0, ∃ κ₀ > 0, ∀ z ∈ Metric.ball zStar ε₀,
        Metric.infDist z (saddlePointSet f g K) ≤ κ₀ * ‖saddleResidual f g K z‖ := Iff.rfl

/-- Equivalence between open-ball and closed-ball formulations of
`IsLocallyMetricallySubregularAt`. -/
theorem isLocallyMetricallySubregularAt_iff_closedBall {f : X → EReal} {g : Y → EReal}
    {K : WithLp 2 (X × Y) → ℝ} {zStar : WithLp 2 (X × Y)} :
    IsLocallyMetricallySubregularAt f g K zStar ↔
      ∃ ε₀ > 0, ∃ κ₀ > 0, ∀ z ∈ Metric.closedBall zStar ε₀,
        Metric.infDist z (saddlePointSet f g K) ≤ κ₀ * ‖saddleResidual f g K z‖ := by
  rw [isLocallyMetricallySubregularAt_iff]
  exact ⟨fun ⟨ε₀, hε₀, κ₀, hκ₀, h⟩ ↦ ⟨ε₀ / 2, half_pos hε₀, κ₀, hκ₀, fun z hz ↦
      h z (Metric.closedBall_subset_ball (half_lt_self hε₀) hz)⟩,
    fun ⟨ε₀, hε₀, κ₀, hκ₀, h⟩ ↦ ⟨ε₀, hε₀, κ₀, hκ₀, fun z hz ↦
      h z (Metric.ball_subset_closedBall hz)⟩⟩

/-- Equivalence between `IsLocallyMetricallySubregularAt f g K zStar` and the canonical
set-valued `VariationalAnalysis.IsMetricallySubregularAt` of `z ↦ {saddleResidual f g K z}` at
`(zStar, 0)` whenever `zStar ∈ saddlePointSet f g K`. -/
theorem isLocallyMetricallySubregularAt_iff_metricallySubregularAt {f : X → EReal}
    {g : Y → EReal} {O : Set (WithLp 2 (X × Y))} {K : WithLp 2 (X × Y) → ℝ}
    {Sf : X →L[ℝ] X} {Sg : Y →L[ℝ] Y}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hK : IsMajorizedConvexConcaveOn f g O K Sf Sg) {zStar : WithLp 2 (X × Y)}
    (hzStar : zStar ∈ saddlePointSet f g K) :
    IsLocallyMetricallySubregularAt f g K zStar ↔
      VariationalAnalysis.IsMetricallySubregularAt (fun z ↦ {saddleResidual f g K z}) zStar 0 := by
  have hmem : (0 : WithLp 2 (X × Y)) ∈ ({saddleResidual f g K zStar} : Set _) := by
    rw [mem_singleton_iff, eq_comm, ← mem_saddlePointSet_iff_saddleResidual_eq_zero hf hg hK]
    exact hzStar
  have hinv : SetValuedMap.inv (fun z ↦ ({saddleResidual f g K z} : Set _)) 0 =
      saddlePointSet f g K := by
    ext z
    simp only [SetValuedMap.inv_def, mem_ofPred_eq, mem_singleton_iff]
    rw [eq_comm, ← mem_saddlePointSet_iff_saddleResidual_eq_zero hf hg hK z]
  rw [isLocallyMetricallySubregularAt_iff_closedBall,
    VariationalAnalysis.isMetricallySubregularAt_iff_exists_pos_closedBall, hinv]
  constructor
  · rintro ⟨δ, hδ, κ, hκ, hreg⟩
    refine ⟨hmem, κ, hκ, δ, hδ, fun z hz _ ↦ ?_⟩
    simpa only [Metric.infDist_singleton, dist_zero_left] using hreg z hz
  · rintro ⟨_, κ, hκ, δ, hδ, hreg⟩
    refine ⟨δ, hδ, κ, hκ, fun z hz ↦ ?_⟩
    simpa only [Metric.infDist_singleton, dist_zero_left] using hreg z hz (Set.singleton_nonempty _)
end MetricSubregularity

/-! ### General Quadratic-Bilinear Saddle Couplings and Bilinear Subregularity -/

section QuadBilinearCoupling
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- General quadratic-bilinear coupling on `WithLp 2 (X × Y)`:
`K(x, y) = (1 / 2) ⟪Q_x x, x⟫ + ⟪b_x, x⟫ + ⟪A x, y⟫ - ⟪b_y, y⟫ - (1 / 2) ⟪Q_y y, y⟫`. -/
@[expose] def quadBilinearCoupling (Qx : X →L[ℝ] X) (Qy : Y →L[ℝ] Y) (A : X →L[ℝ] Y)
    (bx : X) (by_ : Y) (z : WithLp 2 (X × Y)) : ℝ :=
  (1 / 2 : ℝ) * ⟪Qx z.ofLp.1, z.ofLp.1⟫_ℝ + ⟪bx, z.ofLp.1⟫_ℝ + ⟪A z.ofLp.1, z.ofLp.2⟫_ℝ -
    ⟪by_, z.ofLp.2⟫_ℝ - (1 / 2 : ℝ) * ⟪Qy z.ofLp.2, z.ofLp.2⟫_ℝ
theorem quadBilinearCoupling_def (Qx : X →L[ℝ] X) (Qy : Y →L[ℝ] Y) (A : X →L[ℝ] Y)
    (bx : X) (by_ : Y) (z : WithLp 2 (X × Y)) : quadBilinearCoupling Qx Qy A bx by_ z =
      (1 / 2 : ℝ) * ⟪Qx z.ofLp.1, z.ofLp.1⟫_ℝ + ⟪bx, z.ofLp.1⟫_ℝ + ⟪A z.ofLp.1, z.ofLp.2⟫_ℝ -
        ⟪by_, z.ofLp.2⟫_ℝ - (1 / 2 : ℝ) * ⟪Qy z.ofLp.2, z.ofLp.2⟫_ℝ := rfl
@[grind =] theorem quadBilinearCoupling_apply (Qx : X →L[ℝ] X) (Qy : Y →L[ℝ] Y)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) (z : WithLp 2 (X × Y)) :
    quadBilinearCoupling Qx Qy A bx by_ z =
      (1 / 2 : ℝ) * ⟪Qx z.fst, z.fst⟫_ℝ + ⟪bx, z.fst⟫_ℝ + ⟪A z.fst, z.snd⟫_ℝ -
        ⟪by_, z.snd⟫_ℝ - (1 / 2 : ℝ) * ⟪Qy z.snd, z.snd⟫_ℝ := rfl

private lemma hasFDerivAt_quadBilinearCoupling {Qx : X →L[ℝ] X} {Qy : Y →L[ℝ] Y}
    (hQx : Qx.toLinearMap.IsSymmetric) (hQy : Qy.toLinearMap.IsSymmetric)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) (z : WithLp 2 (X × Y)) :
    HasFDerivAt (quadBilinearCoupling Qx Qy A bx by_)
      ((innerSL ℝ (Qx z.fst + bx) + (innerSL ℝ z.snd).comp A).comp (WithLp.fstL 2 ℝ X Y) +
        (innerSL ℝ (A z.fst - by_ - Qy z.snd)).comp (WithLp.sndL 2 ℝ X Y)) z := by
  let p1 := WithLp.fstL 2 ℝ X Y; let p2 := WithLp.sndL 2 ℝ X Y
  have h1 : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ w.fst) p1 z := p1.hasFDerivAt
  have h2 : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ w.snd) p2 z := p2.hasFDerivAt
  have hQx1 : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ Qx w.fst) (Qx.comp p1) z :=
    (Qx.comp p1).hasFDerivAt
  have hQy2 : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ Qy w.snd) (Qy.comp p2) z :=
    (Qy.comp p2).hasFDerivAt
  have hA1 : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ A w.fst) (A.comp p1) z :=
    (A.comp p1).hasFDerivAt
  have hd_qx : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ (1 / 2 : ℝ) * ⟪Qx w.fst, w.fst⟫_ℝ)
      ((innerSL ℝ (Qx z.fst)).comp p1) z :=
    ((hQx1.inner ℝ h1).const_mul (1 / 2 : ℝ)).congr_fderiv <| by
      ext h; simp only [p1, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, WithLp.fstL_apply, smul_eq_mul,
        innerSL_apply_apply]
      have hsym : ⟪Qx h.fst, z.fst⟫_ℝ = ⟪Qx z.fst, h.fst⟫_ℝ :=
        (hQx h.fst z.fst).trans (real_inner_comm (Qx z.fst) h.fst)
      linarith
  have hd_bx : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ ⟪bx, w.fst⟫_ℝ)
      ((innerSL ℝ bx).comp p1) z := ((innerSL ℝ bx).comp p1).hasFDerivAt
  have hd_bil : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ ⟪A w.fst, w.snd⟫_ℝ)
      (((innerSL ℝ z.snd).comp A).comp p1 + (innerSL ℝ (A z.fst)).comp p2) z :=
    (hA1.inner ℝ h2).congr_fderiv <| by
      ext h; simp only [p1, p2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, WithLp.fstL_apply, WithLp.sndL_apply, add_apply,
        innerSL_apply_apply, real_inner_comm z.snd]; ring
  have hd_by : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ ⟪by_, w.snd⟫_ℝ)
      ((innerSL ℝ by_).comp p2) z := ((innerSL ℝ by_).comp p2).hasFDerivAt
  have hd_qy : HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ (1 / 2 : ℝ) * ⟪Qy w.snd, w.snd⟫_ℝ)
      ((innerSL ℝ (Qy z.snd)).comp p2) z :=
    ((hQy2.inner ℝ h2).const_mul (1 / 2 : ℝ)).congr_fderiv <| by
      ext h; simp only [p2, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, WithLp.sndL_apply, smul_eq_mul,
        innerSL_apply_apply]
      have hsym : ⟪Qy h.snd, z.snd⟫_ℝ = ⟪Qy z.snd, h.snd⟫_ℝ :=
        (hQy h.snd z.snd).trans (real_inner_comm (Qy z.snd) h.snd)
      linarith
  refine ((((hd_qx.add hd_bx).add hd_bil).sub hd_by).sub hd_qy).congr_fderiv ?_
  ext h; simp only [p1, p2, add_apply, sub_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
    WithLp.sndL_apply, innerSL_apply_apply, inner_add_left, inner_sub_left]; ring

/-- Partial Fréchet derivative `pderivX` of `quadBilinearCoupling` for symmetric `Qx` and `Qy`. -/
theorem pderivX_quadBilinearCoupling {Qx : X →L[ℝ] X} {Qy : Y →L[ℝ] Y}
    (hQx : Qx.toLinearMap.IsSymmetric) (hQy : Qy.toLinearMap.IsSymmetric)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) (z : WithLp 2 (X × Y)) :
    pderivX (quadBilinearCoupling Qx Qy A bx by_) z =
      innerSL ℝ (Qx z.ofLp.1 + bx) + (innerSL ℝ z.ofLp.2).comp A := by
  ext dx; rw [pderivX_apply, (hasFDerivAt_quadBilinearCoupling hQx hQy A bx by_ z).fderiv]; simp

/-- Pointwise evaluation of `pderivX (quadBilinearCoupling Qx Qy A bx by_) z`. -/
theorem pderivX_quadBilinearCoupling_apply {Qx : X →L[ℝ] X} {Qy : Y →L[ℝ] Y}
    (hQx : Qx.toLinearMap.IsSymmetric) (hQy : Qy.toLinearMap.IsSymmetric)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) (z : WithLp 2 (X × Y)) (dx : X) :
    pderivX (quadBilinearCoupling Qx Qy A bx by_) z dx =
      ⟪Qx z.ofLp.1 + bx, dx⟫_ℝ + ⟪A dx, z.ofLp.2⟫_ℝ := by
  rw [pderivX_quadBilinearCoupling hQx hQy]; simp [inner_add_left, real_inner_comm z.snd]

/-- Partial Fréchet derivative `pderivY` of `quadBilinearCoupling` for symmetric `Qx` and `Qy`. -/
theorem pderivY_quadBilinearCoupling {Qx : X →L[ℝ] X} {Qy : Y →L[ℝ] Y}
    (hQx : Qx.toLinearMap.IsSymmetric) (hQy : Qy.toLinearMap.IsSymmetric)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) (z : WithLp 2 (X × Y)) :
    pderivY (quadBilinearCoupling Qx Qy A bx by_) z =
      innerSL ℝ (A z.ofLp.1 - by_ - Qy z.ofLp.2) := by
  ext dy; rw [pderivY_apply, (hasFDerivAt_quadBilinearCoupling hQx hQy A bx by_ z).fderiv]; simp

/-- Pointwise evaluation of `pderivY (quadBilinearCoupling Qx Qy A bx by_) z`. -/
theorem pderivY_quadBilinearCoupling_apply {Qx : X →L[ℝ] X} {Qy : Y →L[ℝ] Y}
    (hQx : Qx.toLinearMap.IsSymmetric) (hQy : Qy.toLinearMap.IsSymmetric)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) (z : WithLp 2 (X × Y)) (dy : Y) :
    pderivY (quadBilinearCoupling Qx Qy A bx by_) z dy =
      ⟪A z.ofLp.1 - by_ - Qy z.ofLp.2, dy⟫_ℝ := by
  rw [pderivY_quadBilinearCoupling hQx hQy]; rfl

/-- Riesz partial gradient `pgradX` of `quadBilinearCoupling` on real Hilbert spaces:
`∇_x K(x, y) = Q_x x + b_x + A^* y`. -/
theorem pgradX_quadBilinearCoupling [CompleteSpace X] [CompleteSpace Y]
    {Qx : X →L[ℝ] X} {Qy : Y →L[ℝ] Y} (hQx : Qx.toLinearMap.IsSymmetric)
    (hQy : Qy.toLinearMap.IsSymmetric) (A : X →L[ℝ] Y) (bx : X) (by_ : Y)
    (z : WithLp 2 (X × Y)) :
    pgradX (quadBilinearCoupling Qx Qy A bx by_) z = Qx z.ofLp.1 + bx + A.adjoint z.ofLp.2 := by
  apply (InnerProductSpace.toDual ℝ X).injective; ext dx
  change ⟪pgradX (quadBilinearCoupling Qx Qy A bx by_) z, dx⟫_ℝ =
    ⟪Qx z.ofLp.1 + bx + A.adjoint z.ofLp.2, dx⟫_ℝ
  rw [inner_pgradX, pderivX_quadBilinearCoupling_apply hQx hQy]
  simp only [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm z.ofLp.2 (A dx)]

/-- Riesz partial gradient `pgradY` of `quadBilinearCoupling` when `Y` is complete:
`∇_y K(x, y) = A x - b_y - Q_y y`. -/
theorem pgradY_quadBilinearCoupling [CompleteSpace Y] {Qx : X →L[ℝ] X} {Qy : Y →L[ℝ] Y}
    (hQx : Qx.toLinearMap.IsSymmetric) (hQy : Qy.toLinearMap.IsSymmetric)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) (z : WithLp 2 (X × Y)) :
    pgradY (quadBilinearCoupling Qx Qy A bx by_) z = A z.ofLp.1 - by_ - Qy z.ofLp.2 := by
  apply (InnerProductSpace.toDual ℝ Y).injective; ext dy
  change ⟪pgradY (quadBilinearCoupling Qx Qy A bx by_) z, dy⟫_ℝ =
    ⟪A z.ofLp.1 - by_ - Qy z.ofLp.2, dy⟫_ℝ
  rw [inner_pgradY, pderivY_quadBilinearCoupling_apply hQx hQy]

/-- Exact second-order Taylor identity in `x` for `quadBilinearCoupling` when `Qx` and `Qy` are
symmetric. -/
theorem quadBilinearCoupling_slice_left {Qx : X →L[ℝ] X} {Qy : Y →L[ℝ] Y}
    (hQx : Qx.toLinearMap.IsSymmetric) (hQy : Qy.toLinearMap.IsSymmetric)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) (x x' : X) (y : Y) :
    quadBilinearCoupling Qx Qy A bx by_ (WithLp.toLp 2 (x, y)) =
      quadBilinearCoupling Qx Qy A bx by_ (WithLp.toLp 2 (x', y)) +
        pderivX (quadBilinearCoupling Qx Qy A bx by_) (WithLp.toLp 2 (x', y)) (x - x') +
        (1 / 2 : ℝ) * ⟪Qx (x - x'), x - x'⟫_ℝ := by
  have hpol := opQuadForm_add_of_isSymmetric hQx x' (x - x')
  rw [add_sub_cancel, opQuadForm_apply, opQuadForm_apply, opQuadForm_apply] at hpol
  rw [pderivX_quadBilinearCoupling_apply hQx hQy, quadBilinearCoupling_apply,
    quadBilinearCoupling_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have h1 : ⟪Qx x' + bx, x - x'⟫_ℝ = ⟪Qx x', x - x'⟫_ℝ + ⟪bx, x⟫_ℝ - ⟪bx, x'⟫_ℝ := by
    rw [inner_add_left, inner_sub_right bx x x']; ring
  have h2 : ⟪A (x - x'), y⟫_ℝ = ⟪A x, y⟫_ℝ - ⟪A x', y⟫_ℝ := by rw [map_sub, inner_sub_left]
  change (1 / 2 : ℝ) * ⟪Qx x, x⟫_ℝ + ⟪bx, x⟫_ℝ + ⟪A x, y⟫_ℝ - ⟪by_, y⟫_ℝ -
      (1 / 2 : ℝ) * ⟪Qy y, y⟫_ℝ =
    (1 / 2 : ℝ) * ⟪Qx x', x'⟫_ℝ + ⟪bx, x'⟫_ℝ + ⟪A x', y⟫_ℝ - ⟪by_, y⟫_ℝ -
      (1 / 2 : ℝ) * ⟪Qy y, y⟫_ℝ + (⟪Qx x' + bx, x - x'⟫_ℝ + ⟪A (x - x'), y⟫_ℝ) +
      (1 / 2 : ℝ) * ⟪Qx (x - x'), x - x'⟫_ℝ
  linarith

/-- Exact second-order Taylor identity in `y` for `-quadBilinearCoupling` when `Qx` and `Qy` are
symmetric. -/
theorem neg_quadBilinearCoupling_slice_right {Qx : X →L[ℝ] X} {Qy : Y →L[ℝ] Y}
    (hQx : Qx.toLinearMap.IsSymmetric) (hQy : Qy.toLinearMap.IsSymmetric)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) (x : X) (y y' : Y) :
    -quadBilinearCoupling Qx Qy A bx by_ (WithLp.toLp 2 (x, y)) =
      -quadBilinearCoupling Qx Qy A bx by_ (WithLp.toLp 2 (x, y')) -
        pderivY (quadBilinearCoupling Qx Qy A bx by_) (WithLp.toLp 2 (x, y')) (y - y') +
        (1 / 2 : ℝ) * ⟪Qy (y - y'), y - y'⟫_ℝ := by
  have hpol := opQuadForm_add_of_isSymmetric hQy y' (y - y')
  rw [add_sub_cancel, opQuadForm_apply, opQuadForm_apply, opQuadForm_apply] at hpol
  rw [pderivY_quadBilinearCoupling_apply hQx hQy, quadBilinearCoupling_apply,
    quadBilinearCoupling_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have h1 : ⟪A x - by_ - Qy y', y - y'⟫_ℝ =
      (⟪A x, y⟫_ℝ - ⟪A x, y'⟫_ℝ) - (⟪by_, y⟫_ℝ - ⟪by_, y'⟫_ℝ) - ⟪Qy y', y - y'⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left, inner_sub_right (A x) y y', inner_sub_right by_ y y']
  change -((1 / 2 : ℝ) * ⟪Qx x, x⟫_ℝ + ⟪bx, x⟫_ℝ + ⟪A x, y⟫_ℝ - ⟪by_, y⟫_ℝ -
      (1 / 2 : ℝ) * ⟪Qy y, y⟫_ℝ) =
    -((1 / 2 : ℝ) * ⟪Qx x, x⟫_ℝ + ⟪bx, x⟫_ℝ + ⟪A x, y'⟫_ℝ - ⟪by_, y'⟫_ℝ -
      (1 / 2 : ℝ) * ⟪Qy y', y'⟫_ℝ) - ⟪A x - by_ - Qy y', y - y'⟫_ℝ +
      (1 / 2 : ℝ) * ⟪Qy (y - y'), y - y'⟫_ℝ
  linarith

private lemma convexOn_of_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hC : Convex ℝ C) {φ : E → ℝ} (ℓ : E → E →L[ℝ] ℝ)
    (htan : ∀ u u', φ u' + ℓ u' (u - u') ≤ φ u) : ConvexOn ℝ C φ := by
  refine ⟨hC, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; set um := a • u₁ + b • u₂
  have hcomb : a • (u₁ - um) + b • (u₂ - um) = 0 := by
    simp only [um]
    calc a • (u₁ - (a • u₁ + b • u₂)) + b • (u₂ - (a • u₁ + b • u₂))
        = (a • u₁ + b • u₂) - (a + b) • (a • u₁ + b • u₂) := by module
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hlin : a * ℓ um (u₁ - um) + b * ℓ um (u₂ - um) = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add, hcomb, map_zero]
  have hsum : a * φ um + b * φ um = φ um := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left (htan u₁ um) ha, mul_le_mul_of_nonneg_left (htan u₂ um) hb]

/-- Whenever `Qx` and `Qy` are positive semidefinite, `quadBilinearCoupling Qx Qy A bx by_`
satisfies `IsMajorizedConvexConcaveOn` on `Set.univ` with exact majorizers `(Qx, Qy)`. -/
theorem isMajorizedConvexConcaveOn_quadBilinearCoupling (f : X → EReal) (g : Y → EReal)
    {Qx : X →L[ℝ] X} {Qy : Y →L[ℝ] Y} (hQx : Qx.IsPositive) (hQy : Qy.IsPositive)
    (A : X →L[ℝ] Y) (bx : X) (by_ : Y) :
    IsMajorizedConvexConcaveOn f g Set.univ (quadBilinearCoupling Qx Qy A bx by_) Qx Qy := by
  have hsx := hQx.isSymmetric; have hsy := hQy.isSymmetric
  refine ⟨isOpen_univ, subset_univ _,
    fun z _ ↦ (hasFDerivAt_quadBilinearCoupling hsx hsy A bx by_ z).differentiableAt,
    fun y Cx hCx _ ↦ convexOn_of_tangent hCx
      (fun x' ↦ pderivX (quadBilinearCoupling Qx Qy A bx by_) (WithLp.toLp 2 (x', y)))
      (fun x x' ↦ by
        have ht := quadBilinearCoupling_slice_left hsx hsy A bx by_ x x' y
        linarith [hQx.inner_nonneg_left (x - x')]),
    fun x Cy hCy _ ↦ convexOn_of_tangent hCy
      (fun y' ↦ -pderivY (quadBilinearCoupling Qx Qy A bx by_) (WithLp.toLp 2 (x, y')))
      (fun y y' ↦ by
        have ht := neg_quadBilinearCoupling_slice_right hsx hsy A bx by_ x y y'
        rw [neg_apply]; linarith [hQy.inner_nonneg_left (y - y')]),
    hQx, hQy,
    fun x x' y _ _ ↦ (quadBilinearCoupling_slice_left hsx hsy A bx by_ x x' y).le,
    fun x y y' _ _ ↦ (neg_quadBilinearCoupling_slice_right hsx hsy A bx by_ x y y').le⟩

private lemma norm_inner_clm_le {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (L : U →L[ℝ] V) {u : U} {v : V} {ru rv : ℝ}
    (hu : ‖u‖ ≤ ru) (hv : ‖v‖ ≤ rv) : ‖⟪L u, v⟫_ℝ‖ ≤ ‖L‖ * ru * rv :=
  (norm_inner_le_norm _ _).trans <|
    (mul_le_mul ((L.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg L))) hv
      (norm_nonneg v) (mul_nonneg (norm_nonneg L) ((norm_nonneg u).trans hu)))

/-- For symmetric `Qx`, `Qy` and any `η₀ > 0` satisfying `‖Qx‖ + ‖Qy‖ + 2 * ‖A‖ ≤ η₀`,
`quadBilinearCoupling Qx Qy A bx by_` satisfies `HasLipschitzFDerivOn` on `Set.univ`. -/
theorem hasLipschitzFDerivOn_quadBilinearCoupling (f : X → EReal) (g : Y → EReal)
    {Qx : X →L[ℝ] X} {Qy : Y →L[ℝ] Y} (hQx : Qx.toLinearMap.IsSymmetric)
    (hQy : Qy.toLinearMap.IsSymmetric) (A : X →L[ℝ] Y) (bx : X) (by_ : Y)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hbound : ‖Qx‖ + ‖Qy‖ + 2 * ‖A‖ ≤ η₀) :
    HasLipschitzFDerivOn f g Set.univ (quadBilinearCoupling Qx Qy A bx by_) η₀ := by
  refine ⟨isOpen_univ, subset_univ _,
    fun z _ ↦ (hasFDerivAt_quadBilinearCoupling hQx hQy A bx by_ z).differentiableAt,
    hη₀, fun z _ z' _ ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hη₀.le (norm_nonneg _)) fun h ↦ ?_⟩
  rw [sub_apply, (hasFDerivAt_quadBilinearCoupling hQx hQy A bx by_ z).fderiv,
    (hasFDerivAt_quadBilinearCoupling hQx hQy A bx by_ z').fderiv]
  set d := z - z'
  have hval : (((innerSL ℝ (Qx z.fst + bx) + (innerSL ℝ z.snd).comp A).comp
        (WithLp.fstL 2 ℝ X Y) +
        (innerSL ℝ (A z.fst - by_ - Qy z.snd)).comp (WithLp.sndL 2 ℝ X Y)) h -
      ((innerSL ℝ (Qx z'.fst + bx) + (innerSL ℝ z'.snd).comp A).comp
        (WithLp.fstL 2 ℝ X Y) +
        (innerSL ℝ (A z'.fst - by_ - Qy z'.snd)).comp (WithLp.sndL 2 ℝ X Y)) h) =
      (⟪Qx d.fst, h.fst⟫_ℝ - ⟪Qy d.snd, h.snd⟫_ℝ) +
        (⟪A h.fst, d.snd⟫_ℝ + ⟪A d.fst, h.snd⟫_ℝ) := by
    simp only [d, add_apply, sub_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
      WithLp.sndL_apply, innerSL_apply_apply, WithLp.sub_fst, WithLp.sub_snd, map_sub,
      inner_add_left, inner_sub_left, real_inner_comm _ (A h.fst)]; ring
  rw [hval]
  have h1 := norm_inner_clm_le Qx (norm_fst_le_of_L2 d) (norm_fst_le_of_L2 h)
  have h2 := norm_inner_clm_le Qy (norm_snd_le_of_L2 d) (norm_snd_le_of_L2 h)
  have h3 := norm_inner_clm_le A (norm_fst_le_of_L2 h) (norm_snd_le_of_L2 d)
  have h4 := norm_inner_clm_le A (norm_fst_le_of_L2 d) (norm_snd_le_of_L2 h)
  calc ‖(⟪Qx d.fst, h.fst⟫_ℝ - ⟪Qy d.snd, h.snd⟫_ℝ) +
        (⟪A h.fst, d.snd⟫_ℝ + ⟪A d.fst, h.snd⟫_ℝ)‖
      ≤ (‖⟪Qx d.fst, h.fst⟫_ℝ‖ + ‖⟪Qy d.snd, h.snd⟫_ℝ‖) +
          (‖⟪A h.fst, d.snd⟫_ℝ‖ + ‖⟪A d.fst, h.snd⟫_ℝ‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
    _ ≤ (‖Qx‖ + ‖Qy‖ + 2 * ‖A‖) * (‖d‖ * ‖h‖) := by linarith
    _ ≤ η₀ * (‖d‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_right hbound (mul_nonneg (norm_nonneg d) (norm_nonneg h))
    _ = η₀ * ‖d‖ * ‖h‖ := by ring
end QuadBilinearCoupling

section BilinearIdSubregularity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Explicit formula `saddleResidual 0 0 (bilinearCoupling (.id ℝ H)) (x, y) = (y, -x)`. -/
theorem saddleResidual_zero_bilinearCoupling_id (z : WithLp 2 (H × H)) :
    saddleResidual 0 0 (bilinearCoupling (.id ℝ H)) z = WithLp.toLp 2 (z.ofLp.2, -z.ofLp.1) := by
  have hz0 : (0 : H →L[ℝ] H).toLinearMap.IsSymmetric := ContinuousLinearMap.isPositive_zero.1
  have hbil : bilinearCoupling (.id ℝ H) = quadBilinearCoupling 0 0 (.id ℝ H) 0 0 :=
    funext fun _ ↦ by simp [bilinearCoupling_apply, quadBilinearCoupling_apply]
  rw [saddleResidual_zero_zero, saddleGrad_def, hbil,
    pgradX_quadBilinearCoupling hz0 hz0, pgradY_quadBilinearCoupling hz0 hz0]
  simp [ContinuousLinearMap.adjoint_id]

/-- Isometric residual identity `‖saddleResidual 0 0 (bilinearCoupling (.id ℝ H)) z‖ = ‖z‖`. -/
theorem norm_saddleResidual_zero_bilinearCoupling_id (z : WithLp 2 (H × H)) :
    ‖saddleResidual 0 0 (bilinearCoupling (.id ℝ H)) z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), saddleResidual_zero_bilinearCoupling_id,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp [add_comm]

/-- For unconstrained `f = 0`, `g = 0` and canonical bilinear coupling `⟪x, y⟫_ℝ` on a real Hilbert
space `H`, the unique saddle point is `{0}`. -/
theorem saddlePointSet_zero_bilinearCoupling_id :
    saddlePointSet (0 : H → EReal) (0 : H → EReal) (bilinearCoupling (.id ℝ H)) = {0} := by
  rw [saddlePointSet_eq_preimage_saddleResidual_zero inGamma0_zero inGamma0_zero
    (isMajorizedConvexConcaveOn_bilinearCoupling 0 0 (.id ℝ H))]
  ext z; rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, ← norm_eq_zero,
    norm_saddleResidual_zero_bilinearCoupling_id, norm_eq_zero]

/-- Global metric subregularity with modulus `κ₀ = 1` for `bilinearCoupling (.id ℝ H)` with
`f = 0` and `g = 0` on any real Hilbert space `H`. -/
theorem isLocallyMetricallySubregularAt_zero_bilinearCoupling_id :
    IsLocallyMetricallySubregularAt (0 : H → EReal) (0 : H → EReal)
      (bilinearCoupling (.id ℝ H)) 0 := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun z _ ↦ ?_⟩
  rw [saddlePointSet_zero_bilinearCoupling_id, Metric.infDist_singleton, dist_zero_right, one_mul,
    norm_saddleResidual_zero_bilinearCoupling_id]
end BilinearIdSubregularity

/-! ### Linear Regression Saddle-Point Formulation -/

section LinearRegression
/-- Saddle-point coupling for regularized linear regression on
`EuclideanSpace ℝ (Fin n) ×_2 EuclideanSpace ℝ (Fin m)`:
`K(x, y) = (1 / m) (-(1 / 2) ‖y‖^2 - ⟪b, y⟫ + ⟪y, A x⟫) + (lam / 2) ‖x‖^2`. -/
@[expose] def linearRegressionCoupling {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ :=
  quadBilinearCoupling (lam • .id ℝ (EuclideanSpace ℝ (Fin n)))
    ((m : ℝ)⁻¹ • .id ℝ (EuclideanSpace ℝ (Fin m))) ((m : ℝ)⁻¹ • A) 0 ((m : ℝ)⁻¹ • b)
theorem linearRegressionCoupling_def {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : linearRegressionCoupling m lam A b =
      quadBilinearCoupling (lam • .id ℝ (EuclideanSpace ℝ (Fin n)))
        ((m : ℝ)⁻¹ • .id ℝ (EuclideanSpace ℝ (Fin m))) ((m : ℝ)⁻¹ • A) 0 ((m : ℝ)⁻¹ • b) := rfl
@[simp, grind =] theorem linearRegressionCoupling_apply {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    linearRegressionCoupling m lam A b z =
      (1 / (m : ℝ)) * (-(1 / 2 : ℝ) * ‖z.snd‖ ^ 2 - ⟪b, z.snd⟫_ℝ + ⟪z.snd, A z.fst⟫_ℝ) +
        (lam / 2) * ‖z.fst‖ ^ 2 := by
  rw [linearRegressionCoupling_def, quadBilinearCoupling_apply]
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, inner_zero_left, real_inner_comm z.snd (A z.fst), one_div]; ring

/-- Literal formula for `linearRegressionCoupling` written in terms of `z.ofLp.1` and `z.ofLp.2`. -/
theorem linearRegressionCoupling_eq_formula {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    linearRegressionCoupling m lam A b z =
      (1 / (m : ℝ)) * (-(1 / 2 : ℝ) * ‖z.ofLp.2‖ ^ 2 - ⟪b, z.ofLp.2⟫_ℝ +
        ⟪z.ofLp.2, A z.ofLp.1⟫_ℝ) + (lam / 2) * ‖z.ofLp.1‖ ^ 2 :=
  linearRegressionCoupling_apply m lam A b z

/-- For `0 ≤ lam`, `linearRegressionCoupling m lam A b` satisfies `IsMajorizedConvexConcaveOn` on
`Set.univ`. -/
theorem isMajorizedConvexConcaveOn_linearRegressionCoupling {n : ℕ} (m : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → EReal) (g : EuclideanSpace ℝ (Fin m) → EReal) :
    IsMajorizedConvexConcaveOn f g Set.univ (linearRegressionCoupling m lam A b)
      (lam • .id ℝ (EuclideanSpace ℝ (Fin n)))
      ((m : ℝ)⁻¹ • .id ℝ (EuclideanSpace ℝ (Fin m))) :=
  isMajorizedConvexConcaveOn_quadBilinearCoupling f g
    (isPosDefOp_id.isPositive.smul_of_nonneg hlam)
    (isPosDefOp_id.isPositive.smul_of_nonneg (by positivity)) ((m : ℝ)⁻¹ • A) 0 ((m : ℝ)⁻¹ • b)

/-- `linearRegressionCoupling m lam A b` satisfies `HasLipschitzFDerivOn` on `Set.univ` whenever
`0 < η₀` and `|lam| + (m : ℝ)⁻¹ + 2 * ((m : ℝ)⁻¹ * ‖A‖) ≤ η₀`. -/
theorem hasLipschitzFDerivOn_linearRegressionCoupling {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin n) → EReal) (g : EuclideanSpace ℝ (Fin m) → EReal)
    {η₀ : ℝ} (hη₀ : 0 < η₀) (hbound : |lam| + (m : ℝ)⁻¹ + 2 * ((m : ℝ)⁻¹ * ‖A‖) ≤ η₀) :
    HasLipschitzFDerivOn f g Set.univ (linearRegressionCoupling m lam A b) η₀ := by
  have hsx : (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap.IsSymmetric :=
    fun x y ↦ by simp [real_inner_smul_left, real_inner_smul_right]
  have hsy : ((m : ℝ)⁻¹ •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).toLinearMap.IsSymmetric :=
    fun x y ↦ by simp [real_inner_smul_left, real_inner_smul_right]
  refine hasLipschitzFDerivOn_quadBilinearCoupling f g hsx hsy ((m : ℝ)⁻¹ • A) 0 ((m : ℝ)⁻¹ • b)
    hη₀ ?_
  have h1 : ‖lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ |lam| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have h2 : ‖(m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))‖ ≤ (m : ℝ)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have h3 : ‖(m : ℝ)⁻¹ • A‖ = (m : ℝ)⁻¹ * ‖A‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  linarith

private def linearRegressionOp {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  (inlL2 _ _).comp
      ((lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).comp (WithLp.fstL 2 ℝ _ _) +
        ((m : ℝ)⁻¹ • A.adjoint).comp (WithLp.sndL 2 ℝ _ _)) +
    (inrL2 _ _).comp
      (((m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).comp
          (WithLp.sndL 2 ℝ _ _) - ((m : ℝ)⁻¹ • A).comp (WithLp.fstL 2 ℝ _ _))

private lemma linearRegressionOp_apply {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    linearRegressionOp m lam A z =
      WithLp.toLp 2 (lam • z.ofLp.1 + (m : ℝ)⁻¹ • A.adjoint z.ofLp.2,
        (m : ℝ)⁻¹ • z.ofLp.2 - (m : ℝ)⁻¹ • A z.ofLp.1) := by
  apply WithLp.ofLp_injective 2; ext <;> simp [linearRegressionOp, inlL2_apply, inrL2_apply]

private lemma saddleResidual_linearRegressionCoupling {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    saddleResidual 0 0 (linearRegressionCoupling m lam A b) z =
      linearRegressionOp m lam A z + WithLp.toLp 2 (0, (m : ℝ)⁻¹ • b) := by
  have hsx : (lam • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap.IsSymmetric :=
    fun x y ↦ by simp [real_inner_smul_left, real_inner_smul_right]
  have hsy : ((m : ℝ)⁻¹ •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).toLinearMap.IsSymmetric :=
    fun x y ↦ by simp [real_inner_smul_left, real_inner_smul_right]
  rw [saddleResidual_zero_zero, saddleGrad_def, linearRegressionCoupling_def,
    pgradX_quadBilinearCoupling hsx hsy, pgradY_quadBilinearCoupling hsx hsy,
    linearRegressionOp_apply]
  apply WithLp.ofLp_injective 2; refine Prod.ext (by simp [map_smul]) ?_
  change -(((m : ℝ)⁻¹ • A) z.ofLp.1 - (m : ℝ)⁻¹ • b -
      ((m : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))) z.ofLp.2) =
    ((m : ℝ)⁻¹ • z.ofLp.2 - (m : ℝ)⁻¹ • A z.ofLp.1) + (m : ℝ)⁻¹ • b
  simp only [smul_apply, ContinuousLinearMap.id_apply]; abel

private lemma norm_mul_le_linearRegressionOp {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    min lam (m : ℝ)⁻¹ * ‖w‖ ≤ ‖linearRegressionOp m lam A w‖ := by
  rcases eq_or_ne w 0 with rfl | hw; · simp
  have hinner : ⟪linearRegressionOp m lam A w, w⟫_ℝ = lam * ‖w.fst‖ ^ 2 + (m : ℝ)⁻¹ * ‖w.snd‖ ^ 2 :=
    by
    rw [linearRegressionOp_apply, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_add_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm w.snd (A w.fst)]; ring
  have hsq : min lam (m : ℝ)⁻¹ * ‖w‖ ^ 2 ≤ ⟪linearRegressionOp m lam A w, w⟫_ℝ := by
    rw [WithLp.prod_norm_sq_eq_of_L2, hinner]
    nlinarith [min_le_left lam (m : ℝ)⁻¹, min_le_right lam (m : ℝ)⁻¹,
      sq_nonneg ‖w.fst‖, sq_nonneg ‖w.snd‖]
  nlinarith [(le_abs_self _).trans (abs_real_inner_le_norm (linearRegressionOp m lam A w) w),
    norm_pos_iff.mpr hw]

private def linearRegressionEquiv {n : ℕ} {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := by
  have hμ : 0 < min lam (m : ℝ)⁻¹ := lt_min hlam (inv_pos.mpr (Nat.cast_pos.mpr hm))
  have hker : LinearMap.ker (linearRegressionOp m lam A).toLinearMap = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun w hw ↦ by
      have hle := norm_mul_le_linearRegressionOp m lam A w
      change linearRegressionOp m lam A w = 0 at hw; rw [hw, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hμ) (norm_nonneg w))
  exact ContinuousLinearEquiv.ofBijective (linearRegressionOp m lam A) hker
    (LinearMap.ker_eq_bot_iff_range_eq_top.mp hker)

/-- Unique saddle point of `linearRegressionCoupling m lam A b` when `0 < m` and `0 < lam`,
selecting a zero of `saddleResidual 0 0` when one exists and returning `0` otherwise. -/
@[expose] def linearRegressionSaddlePoint {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) := by
  classical
  exact if h : ∃ zStar, saddleResidual 0 0 (linearRegressionCoupling m lam A b) zStar = 0 then
    Classical.choose h else 0
theorem linearRegressionSaddlePoint_def {n : ℕ} (m : ℕ) (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) : linearRegressionSaddlePoint m lam A b =
      (by
        classical
        exact if h : ∃ zStar, saddleResidual 0 0 (linearRegressionCoupling m lam A b) zStar = 0 then
          Classical.choose h else 0) := rfl

private lemma saddleResidual_linearRegressionSaddlePoint {n : ℕ} {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    saddleResidual 0 0 (linearRegressionCoupling m lam A b)
      (linearRegressionSaddlePoint m lam A b) = 0 := by
  classical
  have hex : ∃ zStar, saddleResidual 0 0 (linearRegressionCoupling m lam A b) zStar = 0 := by
    refine ⟨(linearRegressionEquiv hm hlam A).symm (-WithLp.toLp 2 (0, (m : ℝ)⁻¹ • b)), ?_⟩
    rw [saddleResidual_linearRegressionCoupling]
    change linearRegressionEquiv hm hlam A
        ((linearRegressionEquiv hm hlam A).symm (-WithLp.toLp 2 (0, (m : ℝ)⁻¹ • b))) +
      WithLp.toLp 2 (0, (m : ℝ)⁻¹ • b) = 0
    rw [(linearRegressionEquiv hm hlam A).apply_symm_apply, neg_add_cancel]
  rw [linearRegressionSaddlePoint_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

private lemma saddleResidual_linearRegression_eq_op_sub {n : ℕ} {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    saddleResidual 0 0 (linearRegressionCoupling m lam A b) z =
      linearRegressionOp m lam A (z - linearRegressionSaddlePoint m lam A b) := by
  have hsub : saddleResidual 0 0 (linearRegressionCoupling m lam A b) z -
      saddleResidual 0 0 (linearRegressionCoupling m lam A b)
        (linearRegressionSaddlePoint m lam A b) =
      linearRegressionOp m lam A (z - linearRegressionSaddlePoint m lam A b) := by
    rw [saddleResidual_linearRegressionCoupling, saddleResidual_linearRegressionCoupling, map_sub]
    abel
  rwa [saddleResidual_linearRegressionSaddlePoint hm hlam A b, sub_zero] at hsub

/-- For `0 < m` and `0 < lam`, the saddle-point set of `linearRegressionCoupling m lam A b` with
`f = 0` and `g = 0` is the singleton `{linearRegressionSaddlePoint m lam A b}`. -/
theorem saddlePointSet_linearRegressionCoupling_eq_singleton {n : ℕ} {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    saddlePointSet 0 0 (linearRegressionCoupling m lam A b) =
      {linearRegressionSaddlePoint m lam A b} := by
  rw [saddlePointSet_eq_preimage_saddleResidual_zero inGamma0_zero inGamma0_zero
    (isMajorizedConvexConcaveOn_linearRegressionCoupling m hlam.le A b 0 0)]
  have hμ : 0 < min lam (m : ℝ)⁻¹ := lt_min hlam (inv_pos.mpr (Nat.cast_pos.mpr hm))
  ext z; simp only [mem_preimage, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ saddleResidual_linearRegressionSaddlePoint hm hlam A b⟩
  have hle := norm_mul_le_linearRegressionOp m lam A (z - linearRegressionSaddlePoint m lam A b)
  rw [← saddleResidual_linearRegression_eq_op_sub hm hlam A b z, hz, norm_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle hμ) (norm_nonneg _)))

/-- Global metric error bound for `linearRegressionCoupling m lam A b` when `0 < m` and `0 < lam`:
`Metric.infDist z (saddlePointSet 0 0 K) ≤ (min lam (m : ℝ)⁻¹)⁻¹ * ‖saddleResidual 0 0 K z‖`. -/
theorem infDist_saddlePointSet_linearRegressionCoupling_le {n : ℕ} {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    Metric.infDist z (saddlePointSet 0 0 (linearRegressionCoupling m lam A b)) ≤
      (min lam (m : ℝ)⁻¹)⁻¹ * ‖saddleResidual 0 0 (linearRegressionCoupling m lam A b) z‖ := by
  have hμ : 0 < min lam (m : ℝ)⁻¹ := lt_min hlam (inv_pos.mpr (Nat.cast_pos.mpr hm))
  rw [saddlePointSet_linearRegressionCoupling_eq_singleton hm hlam A b, Metric.infDist_singleton,
    dist_eq_norm, saddleResidual_linearRegression_eq_op_sub hm hlam A b z, inv_mul_eq_div,
    le_div_iff₀' hμ]
  exact norm_mul_le_linearRegressionOp m lam A _

/-- For `0 < m` and `0 < lam`, `linearRegressionCoupling m lam A b` with `f = 0` and `g = 0` is
locally metrically subregular at `linearRegressionSaddlePoint m lam A b`. -/
theorem isLocallyMetricallySubregularAt_linearRegressionCoupling {n : ℕ} {m : ℕ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    IsLocallyMetricallySubregularAt 0 0 (linearRegressionCoupling m lam A b)
      (linearRegressionSaddlePoint m lam A b) :=
  ⟨1, zero_lt_one, (min lam (m : ℝ)⁻¹)⁻¹,
    inv_pos.mpr (lt_min hlam (inv_pos.mpr (Nat.cast_pos.mpr hm))), fun z _ ↦
      infDist_saddlePointSet_linearRegressionCoupling_le hm hlam A b z⟩
end LinearRegression

/-! ### Nonsmooth $\ell_\infty$-Regularized Constrained Minimax and Convex Constraint Sets -/

section LinfConstrainedMinimax
/-- The $\ell_\infty$ vector norm `‖x‖_∞` on `EuclideanSpace ℝ (Fin n)` defined via the supremum
norm on the underlying function type `Fin n → ℝ`. -/
@[expose] def linfNormVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖(WithLp.ofLp x : Fin n → ℝ)‖
theorem linfNormVec_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    linfNormVec x = ‖(WithLp.ofLp x : Fin n → ℝ)‖ := rfl
@[grind =] theorem linfNormVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    linfNormVec x = ‖(WithLp.ofLp x : Fin n → ℝ)‖ := rfl

/-- Continuity of `linfNormVec` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_linfNormVec {n : ℕ} : Continuous (linfNormVec (n := n)) :=
  continuous_norm.comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

/-- Convexity of `linfNormVec` on `Set.univ`. -/
theorem convexOn_linfNormVec {n : ℕ} : ConvexOn ℝ Set.univ (linfNormVec (n := n)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [linfNormVec_apply, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
  exact (norm_add_le _ _).trans_eq <| by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Nonsmooth constrained $\ell_\infty$ potential `δ_S(x) + μ ‖x‖_∞` on
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def linfConstrainedPotential {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  VariationalAnalysis.charIndicator S x + ((μ * linfNormVec x : ℝ) : EReal)
theorem linfConstrainedPotential_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : linfConstrainedPotential S μ x =
      VariationalAnalysis.charIndicator S x + ((μ * linfNormVec x : ℝ) : EReal) := rfl
@[grind =] theorem linfConstrainedPotential_apply {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linfConstrainedPotential S μ x =
      VariationalAnalysis.charIndicator S x + ((μ * linfNormVec x : ℝ) : EReal) := rfl

/-- Whenever `S` is nonempty, closed, and convex and `0 ≤ μ`, `linfConstrainedPotential S μ`
belongs to `VariationalAnalysis.InGamma0`. -/
theorem inGamma0_linfConstrainedPotential {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} {μ : ℝ}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) (hS_conv : Convex ℝ S) (hμ : 0 ≤ μ) :
    VariationalAnalysis.InGamma0 (linfConstrainedPotential S μ) := by
  have hchar := VariationalAnalysis.inGamma0_charIndicator_iff.mpr ⟨hS_ne, hS_cl, hS_conv⟩
  have hlinf : VariationalAnalysis.InGamma0
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ((μ * linfNormVec x : ℝ) : EReal)) := by
    rw [VariationalAnalysis.inGamma0_iff]
    refine ⟨VariationalAnalysis.isProperPotential_iff.mpr
        ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp
        (continuous_const.mul continuous_linfNormVec)).lowerSemicontinuous, ?_⟩
    convert (convexOn_linfNormVec (n := n).smul hμ).convex_epigraph using 1
    ext ⟨x, r⟩; simp only [mem_ofPred_eq, smul_eq_mul, EReal.coe_le_coe_iff, mem_univ, true_and]
  obtain ⟨x₀, hx₀⟩ := hS_ne
  exact hchar.add_of_exists_ne_top hlinf ⟨x₀, by simp [hx₀], EReal.coe_ne_top _⟩

private lemma linfConstrainedPotential_eq_top_iff {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} {μ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    linfConstrainedPotential S μ x = ⊤ ↔ x ∉ S := by
  by_cases hx : x ∈ S
  · rw [linfConstrainedPotential_apply, VariationalAnalysis.charIndicator_of_mem hx, zero_add]
    exact ⟨fun h ↦ (EReal.coe_ne_top _ h).elim, fun h ↦ absurd hx h⟩
  · rw [linfConstrainedPotential_apply, VariationalAnalysis.charIndicator_of_notMem hx,
      EReal.top_add_coe]
    exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩

/-- The product effective domain of a pair of `linfConstrainedPotential`s equals `SX × SY`. -/
@[simp] theorem effDomProd_linfConstrainedPotential {n m : ℕ}
    (SX : Set (EuclideanSpace ℝ (Fin n))) (μx : ℝ)
    (SY : Set (EuclideanSpace ℝ (Fin m))) (μy : ℝ) :
    effDomProd (linfConstrainedPotential SX μx) (linfConstrainedPotential SY μy) =
      {z | z.ofLp.1 ∈ SX ∧ z.ofLp.2 ∈ SY} := by
  ext z
  rw [mem_effDomProd_iff, mem_ofPred_eq, ne_eq, ne_eq, linfConstrainedPotential_eq_top_iff,
    linfConstrainedPotential_eq_top_iff, not_not, not_not]

/-- On `SX × SY`, the minimax Lagrangian with `linfConstrainedPotential`s evaluates to
`μx * ‖x‖_∞ + K(x, y) - μy * ‖y‖_∞`. -/
theorem minimaxLagrangian_linfConstrainedPotential_of_mem {n m : ℕ}
    {SX : Set (EuclideanSpace ℝ (Fin n))} {SY : Set (EuclideanSpace ℝ (Fin m))}
    (μx μy : ℝ) (K : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → ℝ)
    {z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hx : z.ofLp.1 ∈ SX) (hy : z.ofLp.2 ∈ SY) :
    minimaxLagrangian (linfConstrainedPotential SX μx) (linfConstrainedPotential SY μy) K z =
      ((μx * linfNormVec z.ofLp.1 + K z - μy * linfNormVec z.ofLp.2 : ℝ) : EReal) := by
  rw [minimaxLagrangian_def, linfConstrainedPotential_apply, linfConstrainedPotential_apply,
    VariationalAnalysis.charIndicator_of_mem hx, VariationalAnalysis.charIndicator_of_mem hy,
    zero_add, zero_add, ← EReal.coe_add, ← EReal.coe_sub]
end LinfConstrainedMinimax

/-! ### Benchmark Convex Constraint Sets -/

section BenchmarkConstraints
/-- Linear equality constraint set `{x : E | B x = b}` defined by a continuous linear map
`B : E →L[ℝ] F` and right-hand side `b : F`. -/
@[expose] def linearEqConstraintSet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F) (b : F) : Set E := {x | B x = b}
theorem linearEqConstraintSet_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F) (b : F) :
    linearEqConstraintSet B b = {x | B x = b} := rfl
@[simp, grind =] theorem mem_linearEqConstraintSet_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {B : E →L[ℝ] F} {b : F} {x : E} :
    x ∈ linearEqConstraintSet B b ↔ B x = b := Iff.rfl

/-- Every linear equality constraint set `linearEqConstraintSet B b` is closed. -/
theorem isClosed_linearEqConstraintSet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F) (b : F) :
    IsClosed (linearEqConstraintSet B b) := isClosed_eq B.continuous continuous_const

/-- Every linear equality constraint set `linearEqConstraintSet B b` is convex. -/
theorem convex_linearEqConstraintSet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F) (b : F) :
    Convex ℝ (linearEqConstraintSet B b) := fun _ hx₁ _ hx₂ _ _ _ _ hac ↦ by
  simp only [mem_linearEqConstraintSet_iff] at hx₁ hx₂ ⊢
  rw [map_add, map_smul, map_smul, hx₁, hx₂, ← add_smul, hac, one_smul]

/-- Componentwise linear inequality constraint set `{x | ∀ i, M x i ≤ b i}` in
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def linearIneqConstraintSet {n p : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin p → ℝ)) (b : Fin p → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, M x i ≤ b i}
theorem linearIneqConstraintSet_def {n p : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin p → ℝ)) (b : Fin p → ℝ) :
    linearIneqConstraintSet M b = {x | ∀ i, M x i ≤ b i} := rfl
@[grind =] theorem mem_linearIneqConstraintSet_iff {n p : ℕ}
    {M : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin p → ℝ)} {b : Fin p → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ linearIneqConstraintSet M b ↔ ∀ i, M x i ≤ b i := Iff.rfl

/-- Every componentwise linear inequality constraint set `linearIneqConstraintSet M b` is closed. -/
theorem isClosed_linearIneqConstraintSet {n p : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin p → ℝ)) (b : Fin p → ℝ) :
    IsClosed (linearIneqConstraintSet M b) := by
  have hset : linearIneqConstraintSet M b = ⋂ i, {x | M x i ≤ b i} := by
    ext x; simp [mem_linearIneqConstraintSet_iff]
  rw [hset]
  exact isClosed_iInter fun i ↦ isClosed_le ((continuous_apply i).comp M.continuous)
    continuous_const

/-- Every componentwise linear inequality constraint set `linearIneqConstraintSet M b` is convex. -/
theorem convex_linearIneqConstraintSet {n p : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin p → ℝ)) (b : Fin p → ℝ) :
    Convex ℝ (linearIneqConstraintSet M b) := fun x₁ hx₁ x₂ hx₂ a c ha hc hac i ↦ by
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc a * M x₁ i + c * M x₂ i ≤ a * b i + c * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx₁ i) ha) (mul_le_mul_of_nonneg_left (hx₂ i) hc)
    _ = b i := by linear_combination b i * hac

/-- Quadratic inequality constraint set `{x : E | ⟪Q x, x⟫_ℝ + ⟪c, x⟫_ℝ + bq ≤ 0}` on a real inner
product space `E`. -/
@[expose] def quadIneqConstraintSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →L[ℝ] E) (c : E) (bq : ℝ) : Set E := {x | ⟪Q x, x⟫_ℝ + ⟪c, x⟫_ℝ + bq ≤ 0}
theorem quadIneqConstraintSet_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →L[ℝ] E) (c : E) (bq : ℝ) :
    quadIneqConstraintSet Q c bq = {x | ⟪Q x, x⟫_ℝ + ⟪c, x⟫_ℝ + bq ≤ 0} := rfl
@[simp, grind =] theorem mem_quadIneqConstraintSet_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Q : E →L[ℝ] E} {c : E} {bq : ℝ} {x : E} :
    x ∈ quadIneqConstraintSet Q c bq ↔ ⟪Q x, x⟫_ℝ + ⟪c, x⟫_ℝ + bq ≤ 0 := Iff.rfl

/-- Every quadratic inequality constraint set `quadIneqConstraintSet Q c bq` for a continuous linear
operator `Q : E →L[ℝ] E` is closed. -/
theorem isClosed_quadIneqConstraintSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →L[ℝ] E) (c : E) (bq : ℝ) : IsClosed (quadIneqConstraintSet Q c bq) :=
  isClosed_le (((Q.continuous.inner continuous_id).add
    (continuous_const.inner continuous_id)).add continuous_const) continuous_const

/-- Whenever `Q : E →L[ℝ] E` is positive semidefinite (`Q.IsPositive`), the quadratic sublevel set
`quadIneqConstraintSet Q c bq` is convex. -/
theorem convex_quadIneqConstraintSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : E →L[ℝ] E} (hQ : Q.IsPositive) (c : E) (bq : ℝ) :
    Convex ℝ (quadIneqConstraintSet Q c bq) := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
  simp only [mem_quadIneqConstraintSet_iff] at hx₁ hx₂ ⊢
  have hsym : ⟪Q x₂, x₁⟫_ℝ = ⟪Q x₁, x₂⟫_ℝ :=
    (hQ.isSymmetric x₂ x₁).trans (real_inner_comm (Q x₁) x₂)
  have hpol := opQuadForm_sub_of_isSymmetric hQ.isSymmetric x₁ x₂
  rw [opQuadForm_apply, opQuadForm_apply, opQuadForm_apply] at hpol
  have hexp : ⟪Q (a • x₁ + b • x₂), a • x₁ + b • x₂⟫_ℝ =
      (a + b) * (a * ⟪Q x₁, x₁⟫_ℝ + b * ⟪Q x₂, x₂⟫_ℝ) -
        a * b * ⟪Q (x₁ - x₂), x₁ - x₂⟫_ℝ := by
    rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hsym, hpol]; ring
  rw [hab, one_mul] at hexp
  have hlin : ⟪c, a • x₁ + b • x₂⟫_ℝ + bq = a * (⟪c, x₁⟫_ℝ + bq) + b * (⟪c, x₂⟫_ℝ + bq) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination -bq * hab
  linarith [mul_nonneg (mul_nonneg ha hb) (hQ.inner_nonneg_left (x₁ - x₂)),
    mul_nonpos_of_nonneg_of_nonpos ha hx₁, mul_nonpos_of_nonneg_of_nonpos hb hx₂]
end BenchmarkConstraints

end Papers.arxiv_2012_11502

end
