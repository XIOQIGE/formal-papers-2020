module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amar Deep Sarkar, "Boundary behaviour of
   the Span metric and its higher-order curvatures", arXiv:2011.15022 (v1),
   https://arxiv.org/abs/2011.15022v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2011_15022.HigherCurvature
public import Papers.arxiv_2011_15022.JordanDomains
public import Papers.arxiv_2011_15022.ScalingBasic
public import Papers.arxiv_2011_15022.SpanMetric
public import Papers.arxiv_2011_15022.SpanMetricModels

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2011_15022.KernelConvergence
import Papers.arxiv_2011_15022.Localization
import Papers.arxiv_2011_15022.ScalingHausdorff
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Convergence of Scaled Reduced Bergman Kernels and Boundary Limit of Higher-Order Curvatures

This module formalizes under standard Lean axioms the scaling limit of reduced Bergman kernels,
span metrics, their partial and Fréchet derivatives, and higher-order curvatures on finitely
connected bounded planar Jordan domains near $C^2$-smooth boundary points from Amar Deep Sarkar,
*Boundary behaviour of the Span metric and its higher-order curvatures* (`arXiv:2011.15022v1`):

1. **Limiting half-space formulas and pointwise span-metric convergence**: closed-form formulas for
   the reduced Bergman kernel and higher-order curvatures on `limitHalfSpace ψ p`, and pointwise
   convergence $s_{D_j}(z) \to s_{\mathcal{H}}(z)$ on $\mathcal{H}$ via boundary localization and
   Carathéodory kernel convergence of scaled local domains.
2. **Locally uniform convergence of scaled reduced Bergman kernels**: normal-family compactness via
   Arzelà–Ascoli and anti-diagonal identity uniqueness for `reducedBergmanPolar` on
   $\mathcal{H} \times \overline{\mathcal{H}}$, yielding uniform convergence of
   $\tilde{K}_{D_j}(z, \zeta) \to \tilde{K}_{\mathcal{H}}(z, \zeta)$ on compact subsets of
   $\mathcal{H} \times \mathcal{H}$.
3. **Convergence of partial and Fréchet derivatives**: uniform convergence on compact subsets of
   $\mathcal{H} \times \mathcal{H}$ of all bivariate holomorphic partials `iteratedBivarPartial m n`
   and all real Fréchet derivatives `iteratedFDeriv ℝ k` of the reduced Bergman kernels, together
   with uniform convergence on compact subsets of $\mathcal{H}$ of the scaled span metrics, their
   mixed Wirtinger derivatives, and their real Fréchet derivatives.
4. **Scaled curvature convergence and boundary limit of higher-order curvatures**: uniform
   convergence $\kappa_n(z : s_{D_j}) \to \kappa_n(z : s_{\mathcal{H}}) =
   -\bigl(\prod_{k=1}^{n+1} k!\bigr)^2$ on compact subsets of $\mathcal{H}$, and the boundary limit
   $\lim_{D \ni z \to p} \kappa_n(z : s_D) = -\bigl(\prod_{k=1}^{n+1} k!\bigr)^2$ (with Gaussian
   curvature specialization $\kappa(z : s_D) \to -4$) at any $C^2$-smooth boundary point $p$ of a
   finitely connected bounded Jordan domain $D$.

## Main declarations

All declarations below are in `namespace Papers.arxiv_2011_15022`:

* `reducedBergmanKernel_limitHalfSpace`, `spanMetric_limitHalfSpace_pos`,
  `spanHigherCurvature_limitHalfSpace`, `spanGaussianCurvature_limitHalfSpace`.
* `tendsto_spanMetric_scaledDomain`, `IsLConnectedJordanDomain.tendsto_spanMetric_scaledDomain`.
* `tendstoLocallyUniformlyOn_reducedBergmanPolar_scaledDomain`,
  `tendstoLocallyUniformlyOn_reducedBergmanKernel_scaledDomain`,
  `tendstoUniformlyOn_reducedBergmanKernel_scaledDomain`.
* `tendstoLocallyUniformlyOn_iteratedBivarPartial_reducedBergmanPolar_scaledDomain`,
  `tendstoUniformlyOn_iteratedBivarPartial_reducedBergmanKernel_scaledDomain`,
  `tendstoLocallyUniformlyOn_iteratedFDeriv_reducedBergmanKernel_scaledDomain`,
  `tendstoUniformlyOn_iteratedFDeriv_reducedBergmanKernel_scaledDomain`.
* `tendstoLocallyUniformlyOn_spanMetric_scaledDomain`, `tendstoUniformlyOn_spanMetric_scaledDomain`,
  `tendstoLocallyUniformlyOn_iteratedWirtinger_spanMetric_scaledDomain`,
  `tendstoUniformlyOn_iteratedWirtinger_spanMetric_scaledDomain`,
  `tendstoLocallyUniformlyOn_iteratedFDeriv_spanMetric_scaledDomain`,
  `tendstoUniformlyOn_iteratedFDeriv_spanMetric_scaledDomain`.
* `tendstoLocallyUniformlyOn_spanHigherCurvature_scaledDomain`,
  `tendstoUniformlyOn_spanHigherCurvature_scaledDomain`, `tendsto_spanHigherCurvature_scaledDomain`,
  `tendsto_spanGaussianCurvature_scaledDomain`, `tendsto_spanHigherCurvature_nhdsWithin`,
  `tendsto_spanGaussianCurvature_nhdsWithin`.

## Source correspondence

* Pointwise convergence of scaled span metrics (,
  `main.tex`, lines 526–545): `IsLConnectedJordanDomain.tendsto_spanMetric_scaledDomain`,
  `tendsto_spanMetric_scaledDomain`.
* Theorem 3.4 (, `main.tex`, lines 522–595):
  `tendstoLocallyUniformlyOn_reducedBergmanPolar_scaledDomain`,
  `tendstoLocallyUniformlyOn_reducedBergmanKernel_scaledDomain`,
  `tendstoUniformlyOn_reducedBergmanKernel_scaledDomain`.
* Proposition 3.5 (, `main.tex`,
  lines 623–641): `tendstoLocallyUniformlyOn_iteratedBivarPartial_reducedBergmanPolar_scaledDomain`,
  `tendstoUniformlyOn_iteratedBivarPartial_reducedBergmanKernel_scaledDomain`,
  `tendstoLocallyUniformlyOn_iteratedFDeriv_reducedBergmanKernel_scaledDomain`,
  `tendstoUniformlyOn_iteratedFDeriv_reducedBergmanKernel_scaledDomain`.
* Corollary 3.6 (, `main.tex`, lines 642–647):
  `tendstoUniformlyOn_spanMetric_scaledDomain`,
  `tendstoUniformlyOn_iteratedWirtinger_spanMetric_scaledDomain`,
  `tendstoUniformlyOn_iteratedFDeriv_spanMetric_scaledDomain`.
* Corollary 3.7 (, `main.tex`,
  lines 649–666): `tendstoUniformlyOn_spanHigherCurvature_scaledDomain`,
  `tendsto_spanHigherCurvature_scaledDomain`, `tendsto_spanGaussianCurvature_scaledDomain`.
* Theorem 1.2 (, `main.tex`, lines 297–303 and 667–669):
  `tendsto_spanHigherCurvature_nhdsWithin`, `tendsto_spanGaussianCurvature_nhdsWithin`.

## Formalization Notes

In `main.tex` lines 526, 530, 534, and 555 (`arXiv:2011.15022v1`),
the proof of Theorem 3.4 writes $f_j'(0)$ in place of $f_j'(z)$ at a general basepoint
$z \in \mathcal{H}$, writes linear reciprocal conformal-radius factors in place of squared
reciprocals for the quadratic span-metric density, writes $(-\psi(p_j))$ in place of
$(-\psi(p_j))^2$ in the conformal pullback ratio (cancelling identically in the quotient), and
omits the center shifts $z_0, \zeta_0$ in the ball span-metric displays; the repaired proof uses the
exact basepoint $z$, squared conformal-radius identity, and centered ball formula `spanMetric_ball`.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2011_15022

/-! ### 1. Limiting Half-Space Formulas and Pointwise Convergence of Scaled Span Metrics -/

private lemma limitHalfSpace_eq_openHalfSpace (ψ : ℂ → ℝ) (p : ℂ) :
    limitHalfSpace ψ p = openHalfSpace (limitNormalVec ψ p) := by
  ext z
  rw [mem_limitHalfSpace_iff, limitDefiningFun_def, mem_openHalfSpace_iff]
  constructor <;> intro h <;> linarith

/-- Explicit closed-form formula for the reduced Bergman kernel of `limitHalfSpace ψ p` when
`limitNormalVec ψ p ≠ 0`. -/
theorem reducedBergmanKernel_limitHalfSpace {ψ : ℂ → ℝ} {p z ζ : ℂ}
    (hω : limitNormalVec ψ p ≠ 0) (hz : z ∈ limitHalfSpace ψ p) (hζ : ζ ∈ limitHalfSpace ψ p) :
    reducedBergmanKernel (limitHalfSpace ψ p) z ζ =
      ((‖limitNormalVec ψ p‖ ^ 2 : ℝ) : ℂ) /
        ((Real.pi : ℂ) *
          (2 - starRingEnd ℂ (limitNormalVec ψ p) * z -
            limitNormalVec ψ p * starRingEnd ℂ ζ) ^ 2) := by
  rw [limitHalfSpace_eq_openHalfSpace] at hz hζ ⊢
  exact reducedBergmanKernel_openHalfSpace hω hz hζ

private lemma spanMetric_limitHalfSpace {ψ : ℂ → ℝ} {p z : ℂ}
    (hω : limitNormalVec ψ p ≠ 0) (hz : z ∈ limitHalfSpace ψ p) :
    spanMetric (limitHalfSpace ψ p) z =
      ‖limitNormalVec ψ p‖ ^ 2 /
        (2 - 2 * (starRingEnd ℂ (limitNormalVec ψ p) * z).re) ^ 2 := by
  rw [limitHalfSpace_eq_openHalfSpace] at hz ⊢
  exact spanMetric_openHalfSpace hω hz

/-- Strict positivity of `spanMetric (limitHalfSpace ψ p) z` at every `z ∈ limitHalfSpace ψ p` when
`limitNormalVec ψ p ≠ 0`. -/
theorem spanMetric_limitHalfSpace_pos {ψ : ℂ → ℝ} {p z : ℂ}
    (hω : limitNormalVec ψ p ≠ 0) (hz : z ∈ limitHalfSpace ψ p) :
    0 < spanMetric (limitHalfSpace ψ p) z := by
  rw [spanMetric_limitHalfSpace hω hz]
  have hω_pos : 0 < ‖limitNormalVec ψ p‖ := norm_pos_iff.mpr hω
  have hz_re : (starRingEnd ℂ (limitNormalVec ψ p) * z).re < 1 := by
    rwa [limitHalfSpace_eq_openHalfSpace, mem_openHalfSpace_iff] at hz
  have hden_pos : 0 < 2 - 2 * (starRingEnd ℂ (limitNormalVec ψ p) * z).re := by linarith
  positivity

/-- Exact $n$-th order curvature of `limitHalfSpace ψ p` when `limitNormalVec ψ p ≠ 0`. -/
theorem spanHigherCurvature_limitHalfSpace {ψ : ℂ → ℝ} {p : ℂ}
    (hω : limitNormalVec ψ p ≠ 0) (n : ℕ) {z : ℂ} (hz : z ∈ limitHalfSpace ψ p) :
    spanHigherCurvature n (limitHalfSpace ψ p) z =
      -(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2 := by
  rw [limitHalfSpace_eq_openHalfSpace] at hz ⊢
  exact spanHigherCurvature_openHalfSpace hω n hz

/-- Exact Gaussian curvature `-4` of `limitHalfSpace ψ p` when `limitNormalVec ψ p ≠ 0`. -/
theorem spanGaussianCurvature_limitHalfSpace {ψ : ℂ → ℝ} {p : ℂ}
    (hω : limitNormalVec ψ p ≠ 0) {z : ℂ} (hz : z ∈ limitHalfSpace ψ p) :
    spanGaussianCurvature (limitHalfSpace ψ p) z = -4 := by
  rw [limitHalfSpace_eq_openHalfSpace] at hz ⊢
  exact spanGaussianCurvature_openHalfSpace hω hz

private lemma interior_closure_limitHalfSpace {ψ : ℂ → ℝ} {p : ℂ}
    (hω : limitNormalVec ψ p ≠ 0) :
    interior (closure (limitHalfSpace ψ p)) = limitHalfSpace ψ p := by
  refine Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal subset_closure (isOpen_limitHalfSpace ψ p))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  set ω := limitNormalVec ψ p
  have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
  set t : ℝ := r / (2 * ‖ω‖)
  have ht_pos : 0 < t := by positivity
  have hw_mem : z + t • ω ∈ closure (limitHalfSpace ψ p) := interior_subset (hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have : t * ‖ω‖ = r / 2 := by dsimp only [t]; field_simp [hω_pos.ne']
    linarith))
  rw [closure_limitHalfSpace, mem_ofPred_eq, limitDefiningFun_eq_fderiv,
    map_add, map_smul, smul_eq_mul] at hw_mem
  have hω_sq : fderiv ℝ ψ p ω = ‖ω‖ ^ 2 := by
    rw [← re_conj_limitNormalVec_mul,
      show starRingEnd ℂ (limitNormalVec ψ p) * ω = starRingEnd ℂ ω * ω from rfl,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hω_sq] at hw_mem
  rw [mem_limitHalfSpace_iff, limitDefiningFun_eq_fderiv]
  have hprod : 0 < t * ‖ω‖ ^ 2 := by positivity
  linarith

private lemma isBounded_image_scalingMap {S : Set ℂ} (hS : Bornology.IsBounded S)
    (ψ : ℂ → ℝ) (w : ℂ) : Bornology.IsBounded (scalingMap ψ w '' S) := by
  obtain ⟨M, hM⟩ := hS.subset_closedBall 0
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := (M + ‖w‖) * ‖(-(ψ w) : ℂ)⁻¹‖)).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [mem_closedBall_zero_iff, scalingMap_apply, div_eq_mul_inv, norm_mul]
  exact mul_le_mul_of_nonneg_right
    ((norm_sub_le u w).trans (add_le_add (mem_closedBall_zero_iff.mp (hM hu)) le_rfl))
    (norm_nonneg _)

/-- **Pointwise convergence of scaled span metrics** on an $l$-connected bounded Jordan domain: for
any sequence $p_j \in D$ converging to a $C^2$-smooth boundary point $p$ with local defining
function $\psi$ and any $z \in \mathcal{H}$, $s_{D_j}(z) \to s_{\mathcal{H}}(z)$. -/
theorem IsLConnectedJordanDomain.tendsto_spanMetric_scaledDomain {l : ℕ} {D U : Set ℂ} {p : ℂ}
    {ψ : ℂ → ℝ} (hD : IsLConnectedJordanDomain l D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p))
    {z : ℂ} (hz : z ∈ limitHalfSpace ψ p) :
    Tendsto (fun j ↦ spanMetric (scaledDomain D ψ (p_seq j)) z)
      atTop (𝓝 (spanMetric (limitHalfSpace ψ p) z)) := by
  have hUo : IsOpen U := (isLocalC2DefiningFunction_iff.mp hψ).1
  have hpU : p ∈ U := (isLocalC2DefiningFunction_iff.mp hψ).2.1
  have hpF : p ∈ frontier D := (isLocalC2DefiningFunction_iff.mp hψ).2.2.1
  obtain ⟨V, hVo, hpV, hVU, _, hVD_sc, hloc_div⟩ :=
    hD.exists_isOpen_subset_isSimplyConnected_tendsto_spanMetric_div hpF hUo hpU
  have hψV : IsLocalC2DefiningFunction D V p ψ := hψ.mono hVo hpV hVU
  have hev_neg : ∀ᶠ j in atTop, p_seq j ∈ V ∩ D ∧ ψ (p_seq j) < 0 :=
    hψV.eventually_mem_inter_and_neg hpD hpt
  have hseq_open : ∀ᶠ j in atTop, IsOpen (scaledLocalDomain D V ψ (p_seq j)) :=
    hev_neg.mono fun j ⟨_, hψj⟩ ↦ hψV.isOpen_scaledLocalDomain hψj.ne
  have hseq_sc : ∀ᶠ j in atTop, IsSimplyConnected (scaledLocalDomain D V ψ (p_seq j)) :=
    hev_neg.mono fun j ⟨_, hψj⟩ ↦ by
      rw [scaledLocalDomain_def]
      exact (scalingHomeomorph hψj.ne).isSimplyConnected_image.mpr hVD_sc
  have hseq_ne : ∀ᶠ j in atTop, scaledLocalDomain D V ψ (p_seq j) ≠ Set.univ :=
    Eventually.of_forall fun j huniv ↦ NormedSpace.unbounded_univ ℝ ℂ <| by
      rw [← huniv, scaledLocalDomain_def]
      exact isBounded_image_scalingMap (hD.isBounded.subset inter_subset_right) ψ (p_seq j)
  have hker : TendstoCaratheodoryKernel (fun j ↦ scaledLocalDomain D V ψ (p_seq j))
      (limitHalfSpace ψ p) z :=
    tendstoCaratheodoryKernel_of_tendstoOpenLocalHausdorff (isOpen_limitHalfSpace ψ p)
      (isConnected_limitHalfSpace ψ p)
      (interior_closure_limitHalfSpace hψ.limitNormalVec_ne_zero) hz hseq_open
      (hψV.tendstoOpenLocalHausdorff_scaledLocalDomain hpD hpt)
  have hcr_tend :=
    (tendsto_conformalRadius_of_tendstoCaratheodoryKernel hker hψ.limitHalfSpace_ne_univ
      hseq_open hseq_sc hseq_ne).2
  have hs_H_eq : spanMetric (limitHalfSpace ψ p) z =
      (Complex.conformalRadius z (limitHalfSpace ψ p))⁻¹ ^ 2 :=
    spanMetric_eq_inv_conformalRadius_sq (isOpen_limitHalfSpace ψ p)
      (isSimplyConnected_limitHalfSpace ψ p) hψ.limitHalfSpace_ne_univ hz
  have hs_H_pos : 0 < spanMetric (limitHalfSpace ψ p) z :=
    spanMetric_limitHalfSpace_pos hψ.limitNormalVec_ne_zero hz
  have hcr_ne : Complex.conformalRadius z (limitHalfSpace ψ p) ≠ 0 := fun h0 ↦ by
    rw [h0, inv_zero, zero_pow two_ne_zero] at hs_H_eq
    exact hs_H_pos.ne' hs_H_eq
  have hev_z_mem : ∀ᶠ j in atTop, z ∈ scaledLocalDomain D V ψ (p_seq j) := by
    filter_upwards [(tendstoCaratheodoryKernel_iff.mp hker).2.2.2.1 {z} isCompact_singleton
      (singleton_subset_iff.mpr hz)] with j hj using hj (mem_singleton z)
  have hs_loc_tend : Tendsto (fun j ↦ spanMetric (scaledLocalDomain D V ψ (p_seq j)) z)
      atTop (𝓝 (spanMetric (limitHalfSpace ψ p) z)) := by
    rw [hs_H_eq]
    refine ((hcr_tend.inv₀ hcr_ne).pow 2).congr' ?_
    filter_upwards [hseq_open, hseq_sc, hseq_ne, hev_z_mem] with j hjo hjsc hjne hjz
    exact (spanMetric_eq_inv_conformalRadius_sq hjo hjsc hjne hjz).symm
  have hψ_tend0 : Tendsto (fun j ↦ ψ (p_seq j)) atTop (𝓝 0) := by
    have hc : Tendsto (ψ ∘ p_seq) atTop (𝓝 (ψ p)) :=
      (hψ.differentiableAt hpU).continuousAt.tendsto.comp hpt
    rwa [hψ.apply_self] at hc
  have hw_tend_p : Tendsto (fun j ↦ scalingMapInv ψ (p_seq j) z) atTop (𝓝 p) := by
    have h1 : Tendsto (fun j ↦ (-(ψ (p_seq j)) : ℂ) * z + p_seq j) atTop
        (𝓝 ((-(0 : ℝ) : ℂ) * z + p)) :=
      (((Complex.continuous_ofReal.tendsto 0).comp hψ_tend0).neg.mul tendsto_const_nhds).add hpt
    simpa [scalingMapInv_apply] using h1
  have hw_ev_VD : ∀ᶠ j in atTop, scalingMapInv ψ (p_seq j) z ∈ V ∩ D := by
    filter_upwards [hev_neg, hev_z_mem] with j ⟨_, hψj⟩ hjz
    rw [scaledLocalDomain_def] at hjz
    exact (bijOn_scalingMapInv hψj.ne (V ∩ D)).mapsTo hjz
  have hw_nhdsD : Tendsto (fun j ↦ scalingMapInv ψ (p_seq j) z) atTop (𝓝[D] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw_tend_p, hw_ev_VD.mono fun _ hw ↦ hw.2⟩
  have hratio_tend : Tendsto
      (fun j ↦ spanMetric (V ∩ D) (scalingMapInv ψ (p_seq j) z) /
        spanMetric D (scalingMapInv ψ (p_seq j) z)) atTop (𝓝 1) :=
    hloc_div.comp hw_nhdsD
  have hquot_tend := hs_loc_tend.div hratio_tend one_ne_zero
  rw [div_one] at hquot_tend
  refine hquot_tend.congr' ?_
  filter_upwards [hev_neg, hev_z_mem, hw_ev_VD] with j ⟨_, hψj⟩ hjz hwVD
  have hjz_glob : z ∈ scaledDomain D ψ (p_seq j) := by
    rw [scaledLocalDomain_def] at hjz
    rw [scaledDomain_def]
    exact image_mono inter_subset_right hjz
  have hpull_loc := spanMetric_pullback (hψV.isOpen_scaledLocalDomain hψj.ne)
    (hVo.inter hD.isOpen) (differentiable_scalingMapInv ψ (p_seq j)).differentiableOn
    (scaledLocalDomain_def D V ψ (p_seq j) ▸ bijOn_scalingMapInv hψj.ne (V ∩ D)) hjz
  have hpull_glob := spanMetric_pullback (isOpen_scaledDomain hD.isOpen hψj.ne) hD.isOpen
    (differentiable_scalingMapInv ψ (p_seq j)).differentiableOn
    (scaledDomain_def D ψ (p_seq j) ▸ bijOn_scalingMapInv hψj.ne D) hjz_glob
  have hsD_pos : 0 < spanMetric D (scalingMapInv ψ (p_seq j) z) :=
    spanMetric_pos_of_isBounded hD.isOpen hD.isBounded hwVD.2
  have hsVD_pos : 0 < spanMetric (V ∩ D) (scalingMapInv ψ (p_seq j) z) :=
    hsD_pos.trans_le (spanMetric_anti (hVo.inter hD.isOpen) inter_subset_right hwVD)
  change spanMetric (scaledLocalDomain D V ψ (p_seq j)) z /
      (spanMetric (V ∩ D) (scalingMapInv ψ (p_seq j) z) /
        spanMetric D (scalingMapInv ψ (p_seq j) z)) =
    spanMetric (scaledDomain D ψ (p_seq j)) z
  rw [← hpull_loc, ← hpull_glob]
  field_simp [hsD_pos.ne', hsVD_pos.ne']

/-- **Pointwise convergence of scaled span metrics** on a finitely connected bounded Jordan domain:
for any sequence $p_j \in D$ converging to a $C^2$-smooth boundary point $p$ with local defining
function $\psi$ and any $z \in \mathcal{H}$, $s_{D_j}(z) \to s_{\mathcal{H}}(z)$. -/
theorem tendsto_spanMetric_scaledDomain {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p))
    {z : ℂ} (hz : z ∈ limitHalfSpace ψ p) :
    Tendsto (fun j ↦ spanMetric (scaledDomain D ψ (p_seq j)) z)
      atTop (𝓝 (spanMetric (limitHalfSpace ψ p) z)) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.tendsto_spanMetric_scaledDomain hψ hpD hpt hz

/-! ### 2. Locally Uniform Convergence of Scaled Reduced Bergman Kernels -/

private lemma isOpen_conj_image' {S : Set ℂ} (hS : IsOpen S) :
    IsOpen ((starRingEnd ℂ) '' S) := by
  have heq : (starRingEnd ℂ) '' S = (starRingEnd ℂ) ⁻¹' S := by
    ext w
    exact ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸ by simpa using hz,
      fun hw ↦ ⟨starRingEnd ℂ w, hw, Complex.conj_conj w⟩⟩
  rw [heq]
  exact Complex.continuous_conj.isOpen_preimage _ hS

private lemma continuous_limitDefiningFun' (ψ : ℂ → ℝ) (p : ℂ) :
    Continuous (limitDefiningFun ψ p) := by
  have heq : limitDefiningFun ψ p = fun z ↦ -1 + fderiv ℝ ψ p z :=
    funext (limitDefiningFun_eq_fderiv ψ p)
  rw [heq]
  exact continuous_const.add (fderiv ℝ ψ p).continuous

private lemma exists_convex_open_enclosing_compact {ψ : ℂ → ℝ} {p : ℂ}
    {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hK_sub : K ⊆ limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) :
    ∃ W : Set ℂ, IsOpen W ∧ Convex ℝ W ∧ IsConnected W ∧ Bornology.IsBounded W ∧
      0 ∈ W ∧ K ⊆ W ×ˢ ((starRingEnd ℂ) '' W) ∧ closure W ⊆ limitHalfSpace ψ p := by
  let S : Set ℂ :=
    (Prod.fst '' K) ∪ ((starRingEnd ℂ) '' (Prod.snd '' K)) ∪ ({0} : Set ℂ)
  have hS_cpt : IsCompact S :=
    ((hK.image continuous_fst).union
      ((hK.image continuous_snd).image Complex.continuous_conj)).union isCompact_singleton
  have h0S : (0 : ℂ) ∈ S := Or.inr (mem_singleton 0)
  have hS_sub : S ⊆ limitHalfSpace ψ p := by
    rintro u ((⟨q, hqK, rfl⟩ | ⟨w, ⟨q, hqK, rfl⟩, rfl⟩) | rfl)
    · exact (hK_sub hqK).1
    · obtain ⟨ζ, hζ, hq2⟩ := (hK_sub hqK).2
      rw [← hq2, Complex.conj_conj]
      exact hζ
    · exact zero_mem_limitHalfSpace ψ p
  obtain ⟨u_max, hu_max_S, hu_max_ge⟩ :=
    hS_cpt.exists_isMaxOn ⟨0, h0S⟩ (continuous_limitDefiningFun' ψ p).continuousOn
  have hu_neg : limitDefiningFun ψ p u_max < 0 := mem_limitHalfSpace_iff.mp (hS_sub hu_max_S)
  set η : ℝ := -limitDefiningFun ψ p u_max / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  obtain ⟨R₀, hSR₀⟩ := hS_cpt.isBounded.subset_closedBall 0
  set R : ℝ := max R₀ 1 + 1
  let W : Set ℂ := ball (0 : ℂ) R ∩ {z : ℂ | limitDefiningFun ψ p z < -η}
  have hWo : IsOpen W :=
    isOpen_ball.inter (isOpen_lt (continuous_limitDefiningFun' ψ p) continuous_const)
  have hW_conv : Convex ℝ W := by
    refine (convex_ball 0 R).inter fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_
    rw [mem_ofPred_eq, limitDefiningFun_eq_fderiv] at hz₁ hz₂ ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hz₂
    · have h1 : a * fderiv ℝ ψ p z₁ < a * (1 - η) := mul_lt_mul_of_pos_left (by linarith) ha_pos
      have h2 : b * fderiv ℝ ψ p z₂ ≤ b * (1 - η) := mul_le_mul_of_nonneg_left (by linarith) hb
      have hsum : a * (1 - η) + b * (1 - η) = 1 - η := by rw [← add_mul, hab, one_mul]
      linarith
  have hS_sub_W : S ⊆ W := fun u huS ↦ by
    refine ⟨?_, ?_⟩
    · have hu_le : ‖u‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hSR₀ huS)
      rw [mem_ball_zero_iff]
      linarith [le_max_left R₀ 1]
    · have hle : limitDefiningFun ψ p u ≤ limitDefiningFun ψ p u_max := hu_max_ge huS
      rw [mem_ofPred_eq]
      dsimp only [η]
      linarith
  have h0W : (0 : ℂ) ∈ W := hS_sub_W h0S
  refine ⟨W, hWo, hW_conv, hW_conv.isConnected ⟨0, h0W⟩,
    isBounded_ball.subset inter_subset_left, h0W, ?_, ?_⟩
  · rintro ⟨z, w⟩ hqK
    refine ⟨hS_sub_W (Or.inl (Or.inl ⟨(z, w), hqK, rfl⟩)), starRingEnd ℂ w,
      hS_sub_W (Or.inl (Or.inr ⟨w, ⟨(z, w), hqK, rfl⟩, rfl⟩)), Complex.conj_conj w⟩
  · have hcl_sub : closure W ⊆ {z : ℂ | limitDefiningFun ψ p z ≤ -η} :=
      closure_minimal (fun _ hz ↦ mem_ofPred_eq.mpr (le_of_lt (mem_ofPred_eq.mp hz.2)))
        (isClosed_le (continuous_limitDefiningFun' ψ p) continuous_const)
    intro z hz
    rw [mem_limitHalfSpace_iff]
    exact lt_of_le_of_lt (hcl_sub hz) (neg_lt_zero.mpr hη_pos)

private lemma norm_reducedBergmanPolar_le_of_ball_subset {S : Set ℂ} (hSo : IsOpen S)
    {δ : ℝ} (hδ : 0 < δ) {z w : ℂ} (hbz : ball z δ ⊆ S) (hbw : ball (starRingEnd ℂ w) δ ⊆ S) :
    ‖reducedBergmanPolar S (z, w)‖ ≤ Real.pi⁻¹ * (1 / δ) ^ 2 := by
  have hs_bound : ∀ u : ℂ, ball u δ ⊆ S →
      (reducedBergmanKernel S u u).re ≤ Real.pi⁻¹ * (1 / δ) ^ 2 := fun u hbu ↦ by
    have huS : u ∈ S := hbu (mem_ball_self hδ)
    have hmono := spanMetric_anti isOpen_ball hbu (mem_ball_self hδ)
    rw [spanMetric_eq_pi_mul_reducedBergmanKernel hSo huS,
      spanMetric_ball hδ (mem_ball_self hδ)] at hmono
    have hball_val : (δ / (δ ^ 2 - ‖u - u‖ ^ 2)) ^ 2 = (1 / δ) ^ 2 := by
      rw [sub_self, norm_zero, zero_pow two_ne_zero, sub_zero]
      congr 1
      field_simp [hδ.ne']
    rw [hball_val] at hmono
    have hpi_le : Real.pi * (reducedBergmanKernel S u u).re ≤
        Real.pi * (Real.pi⁻¹ * (1 / δ) ^ 2) := by
      rwa [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    exact le_of_mul_le_mul_left hpi_le Real.pi_pos
  have hC_nn : 0 ≤ Real.pi⁻¹ * (1 / δ) ^ 2 := by positivity
  have hcs := norm_reducedBergmanKernel_sq_le_re S z (starRingEnd ℂ w)
  have hprod : (reducedBergmanKernel S z z).re *
      (reducedBergmanKernel S (starRingEnd ℂ w) (starRingEnd ℂ w)).re ≤
      (Real.pi⁻¹ * (1 / δ) ^ 2) ^ 2 := by
    rw [sq]
    exact mul_le_mul (hs_bound z hbz) (hs_bound (starRingEnd ℂ w) hbw)
      (reducedBergmanKernel_diag_re_nonneg _ _) hC_nn
  rw [reducedBergmanPolar_apply]
  exact (abs_le_of_sq_le_sq' (hcs.trans hprod) hC_nn).2

/-- **Locally uniform convergence of holomorphic polarizations `reducedBergmanPolar`** of scaled
domains `D_j = T_j(D)` to `reducedBergmanPolar (limitHalfSpace ψ p)` on
`limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)`. -/
theorem tendstoLocallyUniformlyOn_reducedBergmanPolar_scaledDomain {D U : Set ℂ} {p : ℂ}
    {ψ : ℂ → ℝ} (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) :
    TendstoLocallyUniformlyOn (fun j ↦ reducedBergmanPolar (scaledDomain D ψ (p_seq j)))
      (reducedBergmanPolar (limitHalfSpace ψ p)) atTop
      (limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) := by
  set H := limitHalfSpace ψ p
  have hHo : IsOpen H := isOpen_limitHalfSpace ψ p
  have hΩH_open : IsOpen (H ×ˢ ((starRingEnd ℂ) '' H)) := hHo.prod (isOpen_conj_image' hHo)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩH_open]
  intro K hK_sub hK
  obtain ⟨W, hWo, hW_conv, hW_conn, hW_bdd, _, hK_sub_W, hclW_sub_H⟩ :=
    exists_convex_open_enclosing_compact hK hK_sub
  obtain ⟨δ₀, hδ₀, hcthick₀⟩ :=
    hW_bdd.isCompact_closure.exists_cthickening_subset_open hHo hclW_sub_H
  set δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := half_pos hδ₀
  have h2δ : 2 * δ = δ₀ := by dsimp only [δ]; ring
  let L : Set ℂ := cthickening (2 * δ) (closure W)
  have hL_cpt : IsCompact L := hW_bdd.isCompact_closure.cthickening
  have hL_sub_H : L ⊆ H := by dsimp only [L]; rwa [h2δ]
  have hev_open : ∀ᶠ j in atTop, IsOpen (scaledDomain D ψ (p_seq j)) := by
    filter_upwards [hψ.eventually_mem_inter_and_neg hpD hpt] with j ⟨_, hψj⟩
    exact isOpen_scaledDomain hD.isOpen hψj.ne
  have hev_L : ∀ᶠ j in atTop, L ⊆ scaledDomain D ψ (p_seq j) :=
    (hψ.tendstoOpenLocalHausdorff_scaledDomain hpD hpt).eventually_subset_of_isCompact_subset
      hHo hev_open hL_cpt hL_sub_H
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_open.and hev_L)
  let U_δ : Set ℂ := thickening δ W
  have hball_in_L : ∀ u ∈ U_δ, ball u δ ⊆ L := fun u hu y hy ↦ by
    obtain ⟨x, hxW, hux⟩ := mem_thickening_iff.mp hu
    have hyx : y ∈ closedBall x (2 * δ) := by
      rw [mem_closedBall]
      calc dist y x ≤ dist y u + dist u x := dist_triangle y u x
        _ ≤ δ + δ := add_le_add (mem_ball.mp hy).le hux.le
        _ = 2 * δ := (two_mul δ).symm
    exact closedBall_subset_cthickening (subset_closure hxW) (2 * δ) hyx
  let Ω_W : Set (ℂ × ℂ) := W ×ˢ ((starRingEnd ℂ) '' W)
  let Ω_δ : Set (ℂ × ℂ) := U_δ ×ˢ ((starRingEnd ℂ) '' U_δ)
  have hΩW_open : IsOpen Ω_W := hWo.prod (isOpen_conj_image' hWo)
  have hΩW_conv : Convex ℝ Ω_W := by
    have hconj_W : (starRingEnd ℂ) '' W = Complex.conjCLE.toLinearMap '' W := rfl
    exact hW_conv.prod (hconj_W ▸ hW_conv.linear_image Complex.conjCLE.toLinearMap)
  have hball_Ωδ : ∀ q₀ ∈ Ω_W, ball q₀ δ ⊆ Ω_δ := by
    rintro ⟨z₀, w₀⟩ ⟨hz₀, ζ₀, hζ₀, rfl⟩ ⟨z, w⟩ hq
    have hmax : max (dist z z₀) (dist w (starRingEnd ℂ ζ₀)) < δ := by
      simpa only [mem_ball, Prod.dist_eq] using hq
    refine ⟨mem_thickening_iff.mpr ⟨z₀, hz₀, (le_max_left _ _).trans_lt hmax⟩,
      starRingEnd ℂ w, mem_thickening_iff.mpr ⟨ζ₀, hζ₀, ?_⟩, Complex.conj_conj w⟩
    have hd : dist w (starRingEnd ℂ ζ₀) < δ := (le_max_right _ _).trans_lt hmax
    rwa [dist_eq_norm, ← Complex.norm_conj, map_sub, Complex.conj_conj, ← dist_eq_norm] at hd
  let P_shift : ℕ → ℂ × ℂ → ℂ := fun k ↦
    reducedBergmanPolar (scaledDomain D ψ (p_seq (k + N₀)))
  set M : ℝ := Real.pi⁻¹ * (1 / δ) ^ 2
  have hP_an_δ : ∀ k : ℕ, AnalyticOnNhd ℂ (P_shift k) Ω_δ := fun k ↦ by
    obtain ⟨hjo, hjL⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    refine (analyticOnNhd_reducedBergmanPolar hjo).mono ?_
    rintro ⟨z, w⟩ ⟨hz, ζ, hζ, rfl⟩
    exact ⟨hjL (hball_in_L z hz (mem_ball_self hδ)),
      ζ, hjL (hball_in_L ζ hζ (mem_ball_self hδ)), rfl⟩
  have hP_bound_δ : ∀ (k : ℕ), ∀ q ∈ Ω_δ, ‖P_shift k q‖ ≤ M := by
    rintro k ⟨z, w⟩ ⟨hz, ζ, hζ, rfl⟩
    obtain ⟨hjo, hjL⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    exact norm_reducedBergmanPolar_le_of_ball_subset hjo hδ
      ((hball_in_L z hz).trans hjL)
      (by rw [Complex.conj_conj]; exact (hball_in_L ζ hζ).trans hjL)
  have hΩW_sub_Ωδ : Ω_W ⊆ Ω_δ := fun q hq ↦ hball_Ωδ q hq (mem_ball_self hδ)
  have hP_lip : ∀ (k : ℕ), ∀ q₁ ∈ Ω_W, ∀ q₂ ∈ Ω_W,
      ‖P_shift k q₁ - P_shift k q₂‖ ≤ (2 * M / δ) * ‖q₁ - q₂‖ := by
    intro k q₁ hq₁ q₂ hq₂
    have hdiff_R : ∀ q ∈ Ω_W, DifferentiableAt ℝ (P_shift k) q := fun q hq ↦
      ((hP_an_δ k q (hΩW_sub_Ωδ hq)).differentiableAt).restrictScalars ℝ
    have hfderiv_le : ∀ q ∈ Ω_W, ‖fderiv ℝ (P_shift k) q‖ ≤ 2 * M / δ := fun q hq ↦ by
      have hdC : DifferentiableAt ℂ (P_shift k) q :=
        (hP_an_δ k q (hΩW_sub_Ωδ hq)).differentiableAt
      have heq : fderiv ℝ (P_shift k) q = (fderiv ℂ (P_shift k) q).restrictScalars ℝ :=
        (hdC.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [heq, ContinuousLinearMap.norm_restrictScalars]
      exact TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
        ((hP_an_δ k).differentiableOn.mono (hball_Ωδ q hq)) hδ
        (fun y hy ↦ hP_bound_δ k y (hball_Ωδ q hq hy))
    exact hΩW_conv.norm_image_sub_le_of_norm_fderiv_le hdiff_R hfderiv_le hq₂ hq₁
  by_contra hnot_unif
  rw [Metric.tendstoUniformlyOn_iff] at hnot_unif
  push Not at hnot_unif
  obtain ⟨ε, hε, hfreq⟩ := hnot_unif
  have hfreq_shift : ∃ᶠ k in atTop, ∃ q ∈ K,
      ε ≤ dist (reducedBergmanPolar H q) (P_shift k q) := by
    rw [Filter.Frequently] at hfreq ⊢
    intro hev_lt
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev_lt
    exact hfreq (eventually_atTop.mpr ⟨M₀ + N₀, fun m hm ↦ by
      simpa [P_shift, Nat.sub_add_cancel (by omega : N₀ ≤ m)] using hM₀ (m - N₀) (by omega)⟩)
  obtain ⟨ψ₁, hψ₁_mono, hψ₁_bad⟩ := extraction_of_frequently_atTop hfreq_shift
  have : LocallyCompactSpace Ω_W := hΩW_open.locallyCompactSpace
  let f_sub : ℕ → C(Ω_W, ℂ) := fun m ↦
    ⟨Ω_W.domRestrict (P_shift (ψ₁ m)),
      ((hP_an_δ (ψ₁ m)).continuousOn.mono hΩW_sub_Ωδ).domRestrict⟩
  have hf_equi : Equicontinuous fun m ↦ ⇑(f_sub m) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ (2 * M / δ) * t) ?_ _ ?_
    · have hcont : Continuous (fun t : ℝ ↦ (2 * M / δ) * t) := by fun_prop
      have ht := hcont.tendsto 0
      rwa [mul_zero] at ht
    · intro x y m
      simpa only [f_sub, ContinuousMap.coe_mk, domRestrict_apply, dist_eq_norm,
        Subtype.dist_eq] using hP_lip (ψ₁ m) x.1 x.2 y.1 y.2
  have hcpt_cl : IsCompact (closure (range f_sub)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hf_equi fun x ↦
      ⟨closedBall 0 M, isCompact_closedBall 0 M, fun m ↦
        mem_closedBall_zero_iff.mpr (hP_bound_δ (ψ₁ m) x.1 (hΩW_sub_Ωδ x.2))⟩
  obtain ⟨a_lim, -, ψ₂, hψ₂_mono, ha_conv⟩ :=
    hcpt_cl.tendsto_subseq fun m ↦ subset_closure (mem_range_self m)
  classical
  let P_lim : ℂ × ℂ → ℂ := fun q ↦ if hq : q ∈ Ω_W then a_lim ⟨q, hq⟩ else 0
  have hPlim_coe : P_lim ∘ (Subtype.val : Ω_W → ℂ × ℂ) = ⇑a_lim := by ext x; simp [P_lim, x.2]
  have hconvOn : TendstoLocallyUniformlyOn (fun m ↦ P_shift (ψ₁ (ψ₂ m))) P_lim atTop Ω_W := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hPlim_coe]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ha_conv
  have hPlim_diff : DifferentiableOn ℂ P_lim Ω_W := by
    intro q₀ hq₀
    obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hΩW_open q₀ hq₀
    have hcb_sub : closedBall q₀ (r / 2) ⊆ Ω_W :=
      (closedBall_subset_ball (half_lt_self hr)).trans hr_sub
    have hunif_ball : TendstoUniformlyOn (fun m ↦ P_shift (ψ₁ (ψ₂ m))) P_lim
        atTop (ball q₀ (r / 2)) :=
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩW_open).mp hconvOn
        (closedBall q₀ (r / 2)) hcb_sub (isCompact_closedBall _ _)).mono ball_subset_closedBall
    have hdiff_ball : DifferentiableOn ℂ P_lim (ball q₀ (r / 2)) :=
      hunif_ball.differentiableOn
        (Eventually.of_forall fun m ↦
          (hP_an_δ (ψ₁ (ψ₂ m))).differentiableOn.mono
            ((ball_subset_closedBall.trans hcb_sub).trans hΩW_sub_Ωδ))
        isOpen_ball
    exact (hdiff_ball.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))).differentiableWithinAt
  have hPlim_an : AnalyticOnNhd ℂ P_lim Ω_W :=
    hPlim_diff.analyticOnNhd_of_finiteDimensional hΩW_open
  have hPH_an : AnalyticOnNhd ℂ (reducedBergmanPolar H) Ω_W :=
    (analyticOnNhd_reducedBergmanPolar hHo).mono
      (prod_mono (subset_closure.trans hclW_sub_H)
        (image_mono (subset_closure.trans hclW_sub_H)))
  have hψ12_mono : StrictMono (fun m ↦ ψ₁ (ψ₂ m) + N₀) :=
    fun i j hij ↦ Nat.add_lt_add_right (hψ₁_mono (hψ₂_mono hij)) N₀
  have hdiag : ∀ z ∈ W, P_lim (z, starRingEnd ℂ z) =
      reducedBergmanPolar H (z, starRingEnd ℂ z) := by
    intro z hzW
    have hzH : z ∈ H := hclW_sub_H (subset_closure hzW)
    have hpt_lim : Tendsto (fun m ↦ P_shift (ψ₁ (ψ₂ m)) (z, starRingEnd ℂ z))
        atTop (𝓝 (P_lim (z, starRingEnd ℂ z))) :=
      hconvOn.tendsto_at ⟨hzW, z, hzW, rfl⟩
    have hs_tend : Tendsto
        (fun m ↦ (Real.pi : ℂ)⁻¹ *
          (spanMetric (scaledDomain D ψ (p_seq (ψ₁ (ψ₂ m) + N₀))) z : ℂ))
        atTop (𝓝 ((Real.pi : ℂ)⁻¹ * (spanMetric H z : ℂ))) :=
      tendsto_const_nhds.mul
        ((Complex.continuous_ofReal.tendsto _).comp
          ((tendsto_spanMetric_scaledDomain hD hψ hpD hpt hzH).comp hψ12_mono.tendsto_atTop))
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have heq_seq : (fun m ↦ P_shift (ψ₁ (ψ₂ m)) (z, starRingEnd ℂ z)) =
        fun m ↦ (Real.pi : ℂ)⁻¹ *
          (spanMetric (scaledDomain D ψ (p_seq (ψ₁ (ψ₂ m) + N₀))) z : ℂ) := by
      ext m
      obtain ⟨hjo, hjL⟩ := hN₀ (ψ₁ (ψ₂ m) + N₀) (Nat.le_add_left N₀ _)
      have hzD : z ∈ scaledDomain D ψ (p_seq (ψ₁ (ψ₂ m) + N₀)) :=
        hjL (self_subset_cthickening _ (subset_closure hzW))
      rw [ofReal_spanMetric_eq_pi_mul_reducedBergmanKernel hjo hzD,
        ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]
      dsimp only [P_shift]
      rw [reducedBergmanPolar_apply, Complex.conj_conj]
    have hPH_val : (Real.pi : ℂ)⁻¹ * (spanMetric H z : ℂ) =
        reducedBergmanPolar H (z, starRingEnd ℂ z) := by
      rw [ofReal_spanMetric_eq_pi_mul_reducedBergmanKernel hHo hzH,
        ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul,
        reducedBergmanPolar_apply, Complex.conj_conj]
    rw [heq_seq] at hpt_lim
    rw [hPH_val] at hs_tend
    exact tendsto_nhds_unique hpt_lim hs_tend
  have heq_ΩW : EqOn P_lim (reducedBergmanPolar H) Ω_W :=
    eqOn_of_analyticOnNhd_prod_conj_of_diag_eq hWo hW_conn hPlim_an hPH_an hdiag
  have hunif_K : TendstoUniformlyOn (fun m ↦ P_shift (ψ₁ (ψ₂ m)))
      (reducedBergmanPolar H) atTop K :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩW_open).mp hconvOn K hK_sub_W hK).congr_right
      (heq_ΩW.mono hK_sub_W)
  obtain ⟨m₀, hm₀⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif_K ε hε).exists
  obtain ⟨q_bad, hq_bad_K, hdist_ge⟩ := hψ₁_bad (ψ₂ m₀)
  exact not_lt_of_ge hdist_ge (hm₀ q_bad hq_bad_K)

/-- **Locally uniform convergence of scaled reduced Bergman kernels** on
`limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p`. -/
theorem tendstoLocallyUniformlyOn_reducedBergmanKernel_scaledDomain {D U : Set ℂ} {p : ℂ}
    {ψ : ℂ → ℝ} (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) :
    TendstoLocallyUniformlyOn
      (fun j (q : ℂ × ℂ) ↦ reducedBergmanKernel (scaledDomain D ψ (p_seq j)) q.1 q.2)
      (fun q ↦ reducedBergmanKernel (limitHalfSpace ψ p) q.1 q.2)
      atTop (limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p) := by
  let conjSnd : ℂ × ℂ → ℂ × ℂ := fun q ↦ (q.1, starRingEnd ℂ q.2)
  have hcont : ContinuousOn conjSnd (limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p) :=
    (continuous_fst.prodMk (Complex.continuous_conj.comp continuous_snd)).continuousOn
  have hmaps : MapsTo conjSnd (limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p)
      (limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) :=
    fun ⟨_, ζ⟩ ⟨hz, hζ⟩ ↦ ⟨hz, ζ, hζ, rfl⟩
  have hcomp := (tendstoLocallyUniformlyOn_reducedBergmanPolar_scaledDomain hD hψ hpD hpt).comp
    conjSnd hmaps hcont
  simpa only [Function.comp_def, conjSnd, reducedBergmanPolar_apply, Complex.conj_conj] using hcomp

/-- **Uniform convergence of scaled reduced Bergman kernels on compact subsets** of
`limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p`: for every compact
`K ⊆ limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p`,
`\tilde{K}_{D_j}(z, \zeta) \to \tilde{K}_{\mathcal{H}}(z, \zeta)` uniformly on `K`. -/
theorem tendstoUniformlyOn_reducedBergmanKernel_scaledDomain {D U : Set ℂ} {p : ℂ}
    {ψ : ℂ → ℝ} (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p))
    {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKH : K ⊆ limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p) :
    TendstoUniformlyOn
      (fun j (q : ℂ × ℂ) ↦ reducedBergmanKernel (scaledDomain D ψ (p_seq j)) q.1 q.2)
      (fun q ↦ reducedBergmanKernel (limitHalfSpace ψ p) q.1 q.2)
      atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact
    ((isOpen_limitHalfSpace ψ p).prod (isOpen_limitHalfSpace ψ p))).mp
    (tendstoLocallyUniformlyOn_reducedBergmanKernel_scaledDomain hD hψ hpD hpt) K hKH hK

/-- $l$-connected companion to `tendstoUniformlyOn_reducedBergmanKernel_scaledDomain`. -/
theorem IsLConnectedJordanDomain.tendstoUniformlyOn_reducedBergmanKernel_scaledDomain
    {l : ℕ} {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsLConnectedJordanDomain l D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p))
    {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKH : K ⊆ limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p) :
    TendstoUniformlyOn
      (fun j (q : ℂ × ℂ) ↦ reducedBergmanKernel (scaledDomain D ψ (p_seq j)) q.1 q.2)
      (fun q ↦ reducedBergmanKernel (limitHalfSpace ψ p) q.1 q.2)
      atTop K :=
  Papers.arxiv_2011_15022.tendstoUniformlyOn_reducedBergmanKernel_scaledDomain
    hD.isFinitelyConnectedJordanDomain hψ hpD hpt hK hKH

/-! ### 3. Locally Uniform Convergence of Partial and Fréchet Derivatives -/

private lemma tendstoLocallyUniformlyOn_fderiv_complex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : Set (ℂ × ℂ)} (hV : IsOpen V) {F : ℕ → ℂ × ℂ → E} {f : ℂ × ℂ → E}
    (hf : DifferentiableOn ℂ f V) (hF : ∀ᶠ j in atTop, DifferentiableOn ℂ (F j) V)
    (hconv : TendstoLocallyUniformlyOn F f atTop V) :
    TendstoLocallyUniformlyOn (fun j ↦ fderiv ℂ (F j)) (fderiv ℂ f) atTop V := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hV]
  intro K hKV hK
  obtain ⟨δ, hδ, hcthick⟩ := hK.exists_cthickening_subset_open hV hKV
  have hunif : TendstoUniformlyOn F f atTop (cthickening δ K) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp hconv _ hcthick hK.cthickening
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hη : 0 < ε * δ / 4 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε * δ / 4) hη, hF] with j hj hFj q hq
  have hball_cthick : ball q δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening hq δ)
  have hball_V : ball q δ ⊆ V := hball_cthick.trans hcthick
  have hdf : DifferentiableAt ℂ f q := hf.differentiableAt (hV.mem_nhds (hKV hq))
  have hdFj : DifferentiableAt ℂ (F j) q := hFj.differentiableAt (hV.mem_nhds (hKV hq))
  have hest := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
    ((hf.sub hFj).mono hball_V) hδ fun y hy ↦ by
      simpa only [Pi.sub_apply, ← dist_eq_norm] using (hj y (hball_cthick hy)).le
  rw [dist_eq_norm, ← fderiv_sub hdf hdFj]
  calc ‖fderiv ℂ (f - F j) q‖ ≤ 2 * (ε * δ / 4) / δ := hest
    _ = ε / 2 := by field_simp [hδ.ne']; ring
    _ < ε := half_lt_self hε

private lemma tendstoLocallyUniformlyOn_bivarPartialLeft
    {V : Set (ℂ × ℂ)} (hV : IsOpen V) {F : ℕ → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f V) (hF : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (F j) V)
    (hconv : TendstoLocallyUniformlyOn F f atTop V) :
    TendstoLocallyUniformlyOn (fun j ↦ bivarPartialLeft (F j)) (bivarPartialLeft f) atTop V := by
  have hfd := tendstoLocallyUniformlyOn_fderiv_complex hV hf.differentiableOn
    (hF.mono fun _ h ↦ h.differentiableOn) hconv
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hV] at hfd ⊢
  intro K hKV hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hfd K hKV hK) ε hε, hF] with j hj hFj q hq
  rw [bivarPartialLeft_eq_fderiv (hf q (hKV hq)).differentiableAt,
    bivarPartialLeft_eq_fderiv (hFj q (hKV hq)).differentiableAt, dist_eq_norm]
  have hle := (fderiv ℂ f q - fderiv ℂ (F j) q).le_opNorm (1, 0)
  have hnorm10 : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  rw [hnorm10, mul_one] at hle
  exact lt_of_le_of_lt hle (by simpa only [dist_eq_norm] using hj q hq)

private lemma tendstoLocallyUniformlyOn_bivarPartialRight
    {V : Set (ℂ × ℂ)} (hV : IsOpen V) {F : ℕ → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f V) (hF : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (F j) V)
    (hconv : TendstoLocallyUniformlyOn F f atTop V) :
    TendstoLocallyUniformlyOn (fun j ↦ bivarPartialRight (F j)) (bivarPartialRight f) atTop V := by
  have hfd := tendstoLocallyUniformlyOn_fderiv_complex hV hf.differentiableOn
    (hF.mono fun _ h ↦ h.differentiableOn) hconv
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hV] at hfd ⊢
  intro K hKV hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hfd K hKV hK) ε hε, hF] with j hj hFj q hq
  rw [bivarPartialRight_eq_fderiv (hf q (hKV hq)).differentiableAt,
    bivarPartialRight_eq_fderiv (hFj q (hKV hq)).differentiableAt, dist_eq_norm]
  have hle := (fderiv ℂ f q - fderiv ℂ (F j) q).le_opNorm (0, 1)
  have hnorm01 : ‖((0 : ℂ), (1 : ℂ))‖ = 1 := by simp [Prod.norm_def]
  rw [hnorm01, mul_one] at hle
  exact lt_of_le_of_lt hle (by simpa only [dist_eq_norm] using hj q hq)

private lemma tendstoLocallyUniformlyOn_iteratedBivarPartial_of_analyticOnNhd (m n : ℕ)
    {V : Set (ℂ × ℂ)} (hV : IsOpen V) {F : ℕ → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f V) (hF : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (F j) V)
    (hconv : TendstoLocallyUniformlyOn F f atTop V) :
    TendstoLocallyUniformlyOn (fun j ↦ iteratedBivarPartial m n (F j))
      (iteratedBivarPartial m n f) atTop V := by
  have hright : ∀ k : ℕ,
      AnalyticOnNhd ℂ ((bivarPartialRight)^[k] f) V ∧
      (∀ᶠ j in atTop, AnalyticOnNhd ℂ ((bivarPartialRight)^[k] (F j)) V) ∧
      TendstoLocallyUniformlyOn (fun j ↦ (bivarPartialRight)^[k] (F j))
        ((bivarPartialRight)^[k] f) atTop V := by
    intro k
    induction k with
    | zero => exact ⟨hf, hF, hconv⟩
    | succ k ih =>
      simp only [Function.iterate_succ']
      exact ⟨analyticOnNhd_bivarPartialRight ih.1,
        ih.2.1.mono fun _ h ↦ analyticOnNhd_bivarPartialRight h,
        tendstoLocallyUniformlyOn_bivarPartialRight hV ih.1 ih.2.1 ih.2.2⟩
  obtain ⟨hfR, hFR, hconvR⟩ := hright n
  have hleft : ∀ k : ℕ,
      AnalyticOnNhd ℂ ((bivarPartialLeft)^[k] ((bivarPartialRight)^[n] f)) V ∧
      (∀ᶠ j in atTop,
        AnalyticOnNhd ℂ ((bivarPartialLeft)^[k] ((bivarPartialRight)^[n] (F j))) V) ∧
      TendstoLocallyUniformlyOn
        (fun j ↦ (bivarPartialLeft)^[k] ((bivarPartialRight)^[n] (F j)))
        ((bivarPartialLeft)^[k] ((bivarPartialRight)^[n] f)) atTop V := by
    intro k
    induction k with
    | zero => exact ⟨hfR, hFR, hconvR⟩
    | succ k ih =>
      simp only [Function.iterate_succ']
      exact ⟨analyticOnNhd_bivarPartialLeft ih.1,
        ih.2.1.mono fun _ h ↦ analyticOnNhd_bivarPartialLeft h,
        tendstoLocallyUniformlyOn_bivarPartialLeft hV ih.1 ih.2.1 ih.2.2⟩
  simpa only [iteratedBivarPartial_def] using (hleft m).2.2

private lemma tendstoLocallyUniformlyOn_iteratedFDeriv_complex_of_analyticOnNhd (k : ℕ)
    {V : Set (ℂ × ℂ)} (hV : IsOpen V) {F : ℕ → ℂ × ℂ → ℂ} {f : ℂ × ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f V) (hF : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (F j) V)
    (hconv : TendstoLocallyUniformlyOn F f atTop V) :
    TendstoLocallyUniformlyOn (fun j ↦ iteratedFDeriv ℂ k (F j))
      (iteratedFDeriv ℂ k f) atTop V := by
  induction k with
  | zero =>
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hV] at hconv ⊢
    intro K hKV hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hconv K hKV hK) ε hε] with j hj q hq
    rw [dist_eq_norm, iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
      Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map,
      ← dist_eq_norm]
    exact hj q hq
  | succ k ih =>
    have hf_k : AnalyticOnNhd ℂ (iteratedFDeriv ℂ k f) V := hf.iteratedFDeriv k
    have hF_k : ∀ᶠ j in atTop, AnalyticOnNhd ℂ (iteratedFDeriv ℂ k (F j)) V :=
      hF.mono fun _ h ↦ h.iteratedFDeriv k
    have hfd := tendstoLocallyUniformlyOn_fderiv_complex hV hf_k.differentiableOn
      (hF_k.mono fun _ h ↦ h.differentiableOn) ih
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hV] at hfd ⊢
    intro K hKV hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hfd K hKV hK) ε hε] with j hj q hq
    rw [dist_eq_norm, iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
      Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map,
      ← dist_eq_norm]
    exact hj q hq

private lemma eventually_analyticOnNhd_reducedBergmanPolar_of_isCompact
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p))
    {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKH : K ⊆ limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) :
    ∃ V : Set (ℂ × ℂ), IsOpen V ∧ K ⊆ V ∧
      V ⊆ limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p) ∧
      ∀ᶠ j in atTop, AnalyticOnNhd ℂ (reducedBergmanPolar (scaledDomain D ψ (p_seq j))) V := by
  have hHo : IsOpen (limitHalfSpace ψ p) := isOpen_limitHalfSpace ψ p
  have hΩH_open : IsOpen (limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) :=
    hHo.prod (isOpen_conj_image' hHo)
  obtain ⟨δ, hδ, hcthick⟩ := hK.exists_cthickening_subset_open hΩH_open hKH
  let L_prod : Set (ℂ × ℂ) := cthickening δ K
  have hL_prod_cpt : IsCompact L_prod := hK.cthickening
  let L₁ : Set ℂ := (Prod.fst '' L_prod) ∪ ((starRingEnd ℂ) '' (Prod.snd '' L_prod))
  have hL₁_cpt : IsCompact L₁ :=
    (hL_prod_cpt.image continuous_fst).union
      ((hL_prod_cpt.image continuous_snd).image Complex.continuous_conj)
  have hL₁_sub : L₁ ⊆ limitHalfSpace ψ p := by
    rintro u (⟨q, hq, rfl⟩ | ⟨w, ⟨q, hq, rfl⟩, rfl⟩)
    · exact (hcthick hq).1
    · obtain ⟨ζ, hζ, hq2⟩ := (hcthick hq).2
      rw [← hq2, Complex.conj_conj]
      exact hζ
  have hev_open : ∀ᶠ j in atTop, IsOpen (scaledDomain D ψ (p_seq j)) := by
    filter_upwards [hψ.eventually_mem_inter_and_neg hpD hpt] with j ⟨_, hψj⟩
    exact isOpen_scaledDomain hD.isOpen hψj.ne
  have hev_L₁ : ∀ᶠ j in atTop, L₁ ⊆ scaledDomain D ψ (p_seq j) :=
    (hψ.tendstoOpenLocalHausdorff_scaledDomain hpD hpt).eventually_subset_of_isCompact_subset
      hHo hev_open hL₁_cpt hL₁_sub
  refine ⟨thickening δ K, isOpen_thickening, self_subset_thickening hδ K,
    (thickening_subset_cthickening δ K).trans hcthick, ?_⟩
  filter_upwards [hev_open, hev_L₁] with j hjo hjL₁
  refine (analyticOnNhd_reducedBergmanPolar hjo).mono ?_
  intro q hq
  have hqL : q ∈ L_prod := thickening_subset_cthickening δ K hq
  exact ⟨hjL₁ (Or.inl ⟨q, hqL, rfl⟩), starRingEnd ℂ q.2,
    hjL₁ (Or.inr ⟨q.2, ⟨q, hqL, rfl⟩, rfl⟩), Complex.conj_conj q.2⟩

/-- **Locally uniform convergence of all bivariate holomorphic partial derivatives**
`iteratedBivarPartial m n` of `reducedBergmanPolar (scaledDomain D ψ (p_seq j))` on
`limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)`. -/
theorem tendstoLocallyUniformlyOn_iteratedBivarPartial_reducedBergmanPolar_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (m n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun j ↦ iteratedBivarPartial m n (reducedBergmanPolar (scaledDomain D ψ (p_seq j))))
      (iteratedBivarPartial m n (reducedBergmanPolar (limitHalfSpace ψ p))) atTop
      (limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) := by
  have hHo : IsOpen (limitHalfSpace ψ p) := isOpen_limitHalfSpace ψ p
  have hΩH_open : IsOpen (limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) :=
    hHo.prod (isOpen_conj_image' hHo)
  have hconv_base := tendstoLocallyUniformlyOn_reducedBergmanPolar_scaledDomain hD hψ hpD hpt
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩH_open]
  intro K hKH hK
  obtain ⟨V, hVo, hKV, hV_sub, hev_an⟩ :=
    eventually_analyticOnNhd_reducedBergmanPolar_of_isCompact hD hψ hpD hpt hK hKH
  have hloc_V := tendstoLocallyUniformlyOn_iteratedBivarPartial_of_analyticOnNhd m n hVo
    ((analyticOnNhd_reducedBergmanPolar hHo).mono hV_sub) hev_an (hconv_base.mono hV_sub)
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hVo).mp hloc_V K hKV hK

/-- **Uniform convergence on compact subsets** `K ⊆ limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p` of
all holomorphic/anti-holomorphic partial derivatives
`∂^{m+n} \tilde{K}_{D_j}(z, \zeta) / ∂z^m ∂\bar{\zeta}^n`. -/
theorem tendstoUniformlyOn_iteratedBivarPartial_reducedBergmanKernel_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (m n : ℕ)
    {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKH : K ⊆ limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p) :
    TendstoUniformlyOn
      (fun j (q : ℂ × ℂ) ↦
        iteratedBivarPartial m n (reducedBergmanPolar (scaledDomain D ψ (p_seq j)))
          (q.1, starRingEnd ℂ q.2))
      (fun q ↦
        iteratedBivarPartial m n (reducedBergmanPolar (limitHalfSpace ψ p))
          (q.1, starRingEnd ℂ q.2))
      atTop K := by
  let conjSnd : ℂ × ℂ → ℂ × ℂ := fun q ↦ (q.1, starRingEnd ℂ q.2)
  have hcont : ContinuousOn conjSnd (limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p) :=
    (continuous_fst.prodMk (Complex.continuous_conj.comp continuous_snd)).continuousOn
  have hmaps : MapsTo conjSnd (limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p)
      (limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) :=
    fun ⟨_, ζ⟩ ⟨hz, hζ⟩ ↦ ⟨hz, ζ, hζ, rfl⟩
  have hloc :=
    (tendstoLocallyUniformlyOn_iteratedBivarPartial_reducedBergmanPolar_scaledDomain
      hD hψ hpD hpt m n).comp conjSnd hmaps hcont
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact
    ((isOpen_limitHalfSpace ψ p).prod (isOpen_limitHalfSpace ψ p))).mp hloc K hKH hK

private lemma tendstoLocallyUniformlyOn_iteratedFDeriv_real_reducedBergmanPolar_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (reducedBergmanPolar (scaledDomain D ψ (p_seq j))))
      (iteratedFDeriv ℝ k (reducedBergmanPolar (limitHalfSpace ψ p))) atTop
      (limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) := by
  have hHo : IsOpen (limitHalfSpace ψ p) := isOpen_limitHalfSpace ψ p
  have hΩH_open : IsOpen (limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) :=
    hHo.prod (isOpen_conj_image' hHo)
  have hconv_base := tendstoLocallyUniformlyOn_reducedBergmanPolar_scaledDomain hD hψ hpD hpt
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩH_open]
  intro K hKH hK
  obtain ⟨V, hVo, hKV, hV_sub, hev_an⟩ :=
    eventually_analyticOnNhd_reducedBergmanPolar_of_isCompact hD hψ hpD hpt hK hKH
  have hPH_an : AnalyticOnNhd ℂ (reducedBergmanPolar (limitHalfSpace ψ p)) V :=
    (analyticOnNhd_reducedBergmanPolar hHo).mono hV_sub
  have hloc_C := tendstoLocallyUniformlyOn_iteratedFDeriv_complex_of_analyticOnNhd k hVo
    hPH_an hev_an (hconv_base.mono hV_sub)
  have hunif_C :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hVo).mp hloc_C K hKV hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_C ε hε, hev_an] with j hj hPj_an q hq
  have h1 : iteratedFDeriv ℝ k (reducedBergmanPolar (limitHalfSpace ψ p)) q =
      (iteratedFDeriv ℂ k (reducedBergmanPolar (limitHalfSpace ψ p)) q).restrictScalars ℝ :=
    ((hPH_an q (hKV hq)).contDiffAt.of_le le_top).restrictScalars_iteratedFDeriv.symm
  have h2 : iteratedFDeriv ℝ k (reducedBergmanPolar (scaledDomain D ψ (p_seq j))) q =
      (iteratedFDeriv ℂ k (reducedBergmanPolar (scaledDomain D ψ (p_seq j))) q).restrictScalars
        ℝ :=
    ((hPj_an q (hKV hq)).contDiffAt.of_le le_top).restrictScalars_iteratedFDeriv.symm
  rw [dist_eq_norm, h1, h2]
  change ‖((iteratedFDeriv ℂ k (reducedBergmanPolar (limitHalfSpace ψ p)) q -
      iteratedFDeriv ℂ k (reducedBergmanPolar (scaledDomain D ψ (p_seq j))) q).restrictScalars
        ℝ)‖ < ε
  rw [ContinuousMultilinearMap.norm_restrictScalars, ← dist_eq_norm]
  exact hj q hq

/-- **Locally uniform convergence of all real Fréchet derivatives** `iteratedFDeriv ℝ k` of the
uncurried reduced Bergman kernels of `scaledDomain D ψ (p_seq j)` on
`limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p`. -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_reducedBergmanKernel_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (Function.uncurry
        (reducedBergmanKernel (scaledDomain D ψ (p_seq j)))))
      (iteratedFDeriv ℝ k (Function.uncurry
        (reducedBergmanKernel (limitHalfSpace ψ p))))
      atTop (limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p) := by
  let conjSndCLE : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) :=
    (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE
  have huncurry_eq : ∀ S : Set ℂ,
      Function.uncurry (reducedBergmanKernel S) = reducedBergmanPolar S ∘ conjSndCLE := by
    intro S
    ext ⟨z, ζ⟩
    change reducedBergmanKernel S z ζ = reducedBergmanPolar S (z, starRingEnd ℂ ζ)
    rw [reducedBergmanPolar_apply, Complex.conj_conj]
  have hfderiv_eq : ∀ (S : Set ℂ) (q : ℂ × ℂ),
      iteratedFDeriv ℝ k (Function.uncurry (reducedBergmanKernel S)) q =
        (iteratedFDeriv ℝ k (reducedBergmanPolar S) (conjSndCLE q)).compContinuousLinearMap
          fun _ ↦ conjSndCLE.toContinuousLinearMap := by
    intro S q
    rw [huncurry_eq S, ← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    have hpre : conjSndCLE ⁻¹' (Set.univ : Set (ℂ × ℂ)) = Set.univ := rfl
    exact hpre ▸ conjSndCLE.iteratedFDerivWithin_comp_right (reducedBergmanPolar S)
      uniqueDiffOn_univ (mem_univ (conjSndCLE q)) k
  have hmaps : MapsTo conjSndCLE (limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p)
      (limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) :=
    fun ⟨_, ζ⟩ ⟨hz, hζ⟩ ↦ ⟨hz, ζ, hζ, rfl⟩
  have hloc_pull :=
    (tendstoLocallyUniformlyOn_iteratedFDeriv_real_reducedBergmanPolar_scaledDomain
      hD hψ hpD hpt k).comp conjSndCLE hmaps conjSndCLE.continuous.continuousOn
  have hHH_open : IsOpen (limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p) :=
    (isOpen_limitHalfSpace ψ p).prod (isOpen_limitHalfSpace ψ p)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hHH_open] at hloc_pull ⊢
  intro K hKH hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set C : ℝ := ∏ _ : Fin k, ‖conjSndCLE.toContinuousLinearMap‖
  have hC_nn : 0 ≤ C := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  have hη : 0 < ε / (2 * (C + 1)) := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hloc_pull K hKH hK)
    (ε / (2 * (C + 1))) hη] with j hj q hq
  rw [dist_eq_norm, hfderiv_eq, hfderiv_eq]
  set ΔP := iteratedFDeriv ℝ k (reducedBergmanPolar (limitHalfSpace ψ p)) (conjSndCLE q) -
    iteratedFDeriv ℝ k (reducedBergmanPolar (scaledDomain D ψ (p_seq j))) (conjSndCLE q)
  have hsub_comp :
      (iteratedFDeriv ℝ k (reducedBergmanPolar (limitHalfSpace ψ p))
          (conjSndCLE q)).compContinuousLinearMap (fun _ ↦ conjSndCLE.toContinuousLinearMap) -
        (iteratedFDeriv ℝ k (reducedBergmanPolar (scaledDomain D ψ (p_seq j)))
          (conjSndCLE q)).compContinuousLinearMap (fun _ ↦ conjSndCLE.toContinuousLinearMap) =
        ΔP.compContinuousLinearMap (fun _ ↦ conjSndCLE.toContinuousLinearMap) := by
    ext v; simp [ΔP]
  rw [hsub_comp]
  have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le ΔP
    (fun _ ↦ conjSndCLE.toContinuousLinearMap)
  have hd_lt : ‖ΔP‖ < ε / (2 * (C + 1)) := by
    simpa only [Function.comp_apply, dist_eq_norm, ΔP] using hj q hq
  calc ‖ΔP.compContinuousLinearMap (fun _ ↦ conjSndCLE.toContinuousLinearMap)‖
      ≤ ‖ΔP‖ * C := hle
    _ ≤ (ε / (2 * (C + 1))) * (C + 1) :=
        mul_le_mul hd_lt.le (by linarith) hC_nn (by positivity)
    _ = ε / 2 := by field_simp [(by positivity : C + 1 ≠ 0)]
    _ < ε := half_lt_self hε

/-- **Uniform convergence on compact subsets** `K ⊆ limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p` of
all real Fréchet derivatives `iteratedFDeriv ℝ k` of the uncurried reduced Bergman kernels of
`scaledDomain D ψ (p_seq j)`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_reducedBergmanKernel_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (k : ℕ)
    {K : Set (ℂ × ℂ)} (hK : IsCompact K)
    (hKH : K ⊆ limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p) :
    TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (Function.uncurry
        (reducedBergmanKernel (scaledDomain D ψ (p_seq j)))))
      (iteratedFDeriv ℝ k (Function.uncurry
        (reducedBergmanKernel (limitHalfSpace ψ p))))
      atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact
    ((isOpen_limitHalfSpace ψ p).prod (isOpen_limitHalfSpace ψ p))).mp
    (tendstoLocallyUniformlyOn_iteratedFDeriv_reducedBergmanKernel_scaledDomain
      hD hψ hpD hpt k) K hKH hK

/-! ### 4. Uniform Convergence of Scaled Span Metrics and Their Derivatives -/

private lemma eventually_isOpen_and_subset_scaledDomain {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p))
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ limitHalfSpace ψ p) :
    ∀ᶠ j in atTop, IsOpen (scaledDomain D ψ (p_seq j)) ∧ K ⊆ scaledDomain D ψ (p_seq j) := by
  have hev_open : ∀ᶠ j in atTop, IsOpen (scaledDomain D ψ (p_seq j)) :=
    (hψ.eventually_mem_inter_and_neg hpD hpt).mono fun j ⟨_, hψj⟩ ↦
      isOpen_scaledDomain hD.isOpen hψj.ne
  exact hev_open.and ((hψ.tendstoOpenLocalHausdorff_scaledDomain hpD hpt)
    |>.eventually_subset_of_isCompact_subset (isOpen_limitHalfSpace ψ p) hev_open hK hKH)

/-- **Locally uniform convergence of all iterated Wirtinger derivatives** of
`spanMetric (scaledDomain D ψ (p_seq j))` on `limitHalfSpace ψ p`. -/
theorem tendstoLocallyUniformlyOn_iteratedWirtinger_spanMetric_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (m n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun j ↦ Complex.iteratedWirtinger m n
        (fun w ↦ (spanMetric (scaledDomain D ψ (p_seq j)) w : ℂ)))
      (Complex.iteratedWirtinger m n (fun w ↦ (spanMetric (limitHalfSpace ψ p) w : ℂ)))
      atTop (limitHalfSpace ψ p) := by
  have hHo : IsOpen (limitHalfSpace ψ p) := isOpen_limitHalfSpace ψ p
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hHo]
  intro K hKH hK
  let diag : ℂ → ℂ × ℂ := fun z ↦ (z, z)
  have hdiag_cpt : IsCompact (diag '' K) := hK.image (continuous_id.prodMk continuous_id)
  have hdiag_sub : diag '' K ⊆ limitHalfSpace ψ p ×ˢ limitHalfSpace ψ p := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨hKH hz, hKH hz⟩
  have hunif_P := tendstoUniformlyOn_iteratedBivarPartial_reducedBergmanKernel_scaledDomain
    hD hψ hpD hpt m n hdiag_cpt hdiag_sub
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_P (ε / Real.pi)
    (div_pos hε Real.pi_pos),
    eventually_isOpen_and_subset_scaledDomain hD hψ hpD hpt hK hKH] with j hj ⟨hjo, hjK⟩ z hz
  rw [iteratedWirtinger_spanMetric m n hHo (hKH hz),
    iteratedWirtinger_spanMetric m n hjo (hjK hz),
    dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hd_lt : ‖iteratedBivarPartial m n (reducedBergmanPolar (limitHalfSpace ψ p))
        (z, starRingEnd ℂ z) -
      iteratedBivarPartial m n (reducedBergmanPolar (scaledDomain D ψ (p_seq j)))
        (z, starRingEnd ℂ z)‖ < ε / Real.pi := by
    simpa only [dist_eq_norm] using hj (z, z) ⟨z, hz, rfl⟩
  exact (mul_lt_mul_of_pos_left hd_lt Real.pi_pos).trans_eq (mul_div_cancel₀ ε Real.pi_ne_zero)

/-- **Uniform convergence on compact subsets** `K ⊆ limitHalfSpace ψ p` of all iterated Wirtinger
derivatives of `spanMetric (scaledDomain D ψ (p_seq j))`. -/
theorem tendstoUniformlyOn_iteratedWirtinger_spanMetric_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (m n : ℕ)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ limitHalfSpace ψ p) :
    TendstoUniformlyOn
      (fun j ↦ Complex.iteratedWirtinger m n
        (fun w ↦ (spanMetric (scaledDomain D ψ (p_seq j)) w : ℂ)))
      (Complex.iteratedWirtinger m n (fun w ↦ (spanMetric (limitHalfSpace ψ p) w : ℂ)))
      atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_limitHalfSpace ψ p)).mp
    (tendstoLocallyUniformlyOn_iteratedWirtinger_spanMetric_scaledDomain
      hD hψ hpD hpt m n) K hKH hK

/-- **Locally uniform convergence of scaled span metrics** `spanMetric (scaledDomain D ψ (p_seq j))`
to `spanMetric (limitHalfSpace ψ p)` on `limitHalfSpace ψ p`. -/
theorem tendstoLocallyUniformlyOn_spanMetric_scaledDomain {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) :
    TendstoLocallyUniformlyOn (fun j ↦ spanMetric (scaledDomain D ψ (p_seq j)))
      (spanMetric (limitHalfSpace ψ p)) atTop (limitHalfSpace ψ p) := by
  have hre := Complex.reCLM.uniformContinuous.comp_tendstoLocallyUniformlyOn
    (tendstoLocallyUniformlyOn_iteratedWirtinger_spanMetric_scaledDomain hD hψ hpD hpt 0 0)
  simpa only [Function.comp_def, Complex.iteratedWirtinger_zero_zero, Complex.reCLM_apply,
    Complex.ofReal_re] using hre

/-- **Uniform convergence of scaled span metrics on compact subsets** of `limitHalfSpace ψ p`. -/
theorem tendstoUniformlyOn_spanMetric_scaledDomain {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p))
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ limitHalfSpace ψ p) :
    TendstoUniformlyOn (fun j ↦ spanMetric (scaledDomain D ψ (p_seq j)))
      (spanMetric (limitHalfSpace ψ p)) atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_limitHalfSpace ψ p)).mp
    (tendstoLocallyUniformlyOn_spanMetric_scaledDomain hD hψ hpD hpt) K hKH hK

/-- $l$-connected companion to `tendstoUniformlyOn_spanMetric_scaledDomain`. -/
theorem IsLConnectedJordanDomain.tendstoUniformlyOn_spanMetric_scaledDomain
    {l : ℕ} {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsLConnectedJordanDomain l D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p))
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ limitHalfSpace ψ p) :
    TendstoUniformlyOn (fun j ↦ spanMetric (scaledDomain D ψ (p_seq j)))
      (spanMetric (limitHalfSpace ψ p)) atTop K :=
  Papers.arxiv_2011_15022.tendstoUniformlyOn_spanMetric_scaledDomain
    hD.isFinitelyConnectedJordanDomain hψ hpD hpt hK hKH

private lemma iteratedFDeriv_spanMetric_eq {S : Set ℂ} (hSo : IsOpen S) (k : ℕ)
    {z : ℂ} (hz : z ∈ S) :
    iteratedFDeriv ℝ k (spanMetric S) z =
      (Real.pi • Complex.reCLM).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ k (reducedBergmanPolar S) (z, starRingEnd ℂ z)).compContinuousLinearMap
          fun _ ↦ (ContinuousLinearMap.id ℝ ℂ).prod Complex.conjCLE.toContinuousLinearMap) := by
  let diagCLM : ℂ →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℝ ℂ).prod Complex.conjCLE.toContinuousLinearMap
  let piReCLM : ℂ →L[ℝ] ℝ := Real.pi • Complex.reCLM
  let Ω_S : Set (ℂ × ℂ) := S ×ˢ ((starRingEnd ℂ) '' S)
  have hΩS_open : IsOpen Ω_S := hSo.prod (isOpen_conj_image' hSo)
  have hpre : diagCLM ⁻¹' Ω_S = S := by
    ext w
    simp only [diagCLM, Ω_S, mem_preimage, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      mem_prod, mem_image]
    exact ⟨fun ⟨hw, _⟩ ↦ hw, fun hw ↦ ⟨hw, w, hw, rfl⟩⟩
  have hev : spanMetric S =ᶠ[𝓝 z] piReCLM ∘ (reducedBergmanPolar S ∘ diagCLM) := by
    filter_upwards [hSo.mem_nhds hz] with w hw
    change spanMetric S w = Real.pi * (reducedBergmanPolar S (w, starRingEnd ℂ w)).re
    rw [spanMetric_eq_pi_mul_reducedBergmanKernel hSo hw, reducedBergmanPolar_apply,
      Complex.conj_conj]
  have hP_cd : ContDiffOn ℝ k (reducedBergmanPolar S) Ω_S :=
    ((analyticOnNhd_reducedBergmanPolar hSo).restrictScalars.contDiffOn
      hΩS_open.uniqueDiffOn).of_le le_top
  have hg_cd : ContDiffAt ℝ k (reducedBergmanPolar S ∘ diagCLM) z :=
    (hP_cd.comp_continuousLinearMap diagCLM).contDiffAt (hpre ▸ hSo.mem_nhds hz)
  have hdz_mem : diagCLM z ∈ Ω_S := ⟨hz, z, hz, rfl⟩
  have hdom_eq : iteratedFDerivWithin ℝ k (reducedBergmanPolar S ∘ diagCLM) S z =
      iteratedFDerivWithin ℝ k (reducedBergmanPolar S ∘ diagCLM) (diagCLM ⁻¹' Ω_S) z := by
    rw [hpre]
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, piReCLM.iteratedFDeriv_comp_left hg_cd le_rfl]
  congr 1
  rw [← iteratedFDerivWithin_of_isOpen k hSo hz, hdom_eq,
    diagCLM.iteratedFDerivWithin_comp_right hP_cd hΩS_open.uniqueDiffOn
      (hpre ▸ hSo.uniqueDiffOn) hdz_mem le_rfl,
    iteratedFDerivWithin_of_isOpen k hΩS_open hdz_mem]
  rfl

/-- **Locally uniform convergence of all real Fréchet derivatives** `iteratedFDeriv ℝ k` of
`spanMetric (scaledDomain D ψ (p_seq j))` on `limitHalfSpace ψ p`. -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_spanMetric_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (spanMetric (scaledDomain D ψ (p_seq j))))
      (iteratedFDeriv ℝ k (spanMetric (limitHalfSpace ψ p)))
      atTop (limitHalfSpace ψ p) := by
  have hHo : IsOpen (limitHalfSpace ψ p) := isOpen_limitHalfSpace ψ p
  let diagCLM : ℂ →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℝ ℂ).prod Complex.conjCLE.toContinuousLinearMap
  let piReCLM : ℂ →L[ℝ] ℝ := Real.pi • Complex.reCLM
  have hmaps : MapsTo diagCLM (limitHalfSpace ψ p)
      (limitHalfSpace ψ p ×ˢ ((starRingEnd ℂ) '' limitHalfSpace ψ p)) :=
    fun z hz ↦ ⟨hz, z, hz, rfl⟩
  have hloc_P :=
    (tendstoLocallyUniformlyOn_iteratedFDeriv_real_reducedBergmanPolar_scaledDomain
      hD hψ hpD hpt k).comp diagCLM hmaps diagCLM.continuous.continuousOn
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hHo] at hloc_P ⊢
  intro K hKH hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set C : ℝ := ‖piReCLM‖ * ∏ _ : Fin k, ‖diagCLM‖
  have hC_nn : 0 ≤ C := mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have hη : 0 < ε / (2 * (C + 1)) := div_pos hε (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hloc_P K hKH hK) (ε / (2 * (C + 1))) hη,
    eventually_isOpen_and_subset_scaledDomain hD hψ hpD hpt hK hKH] with j hj ⟨hjo, hjK⟩ z hz
  rw [dist_eq_norm, iteratedFDeriv_spanMetric_eq hHo k (hKH hz),
    iteratedFDeriv_spanMetric_eq hjo k (hjK hz)]
  set ΔM := iteratedFDeriv ℝ k (reducedBergmanPolar (limitHalfSpace ψ p)) (z, starRingEnd ℂ z) -
    iteratedFDeriv ℝ k (reducedBergmanPolar (scaledDomain D ψ (p_seq j))) (z, starRingEnd ℂ z)
  have hsub_eq :
      piReCLM.compContinuousMultilinearMap
          ((iteratedFDeriv ℝ k (reducedBergmanPolar (limitHalfSpace ψ p))
            (z, starRingEnd ℂ z)).compContinuousLinearMap fun _ ↦ diagCLM) -
        piReCLM.compContinuousMultilinearMap
          ((iteratedFDeriv ℝ k (reducedBergmanPolar (scaledDomain D ψ (p_seq j)))
            (z, starRingEnd ℂ z)).compContinuousLinearMap fun _ ↦ diagCLM) =
      piReCLM.compContinuousMultilinearMap (ΔM.compContinuousLinearMap fun _ ↦ diagCLM) := by
    ext v; simp [ΔM]
  rw [hsub_eq]
  have hle1 := piReCLM.norm_compContinuousMultilinearMap_le
    (ΔM.compContinuousLinearMap fun _ ↦ diagCLM)
  have hle2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le ΔM (fun _ ↦ diagCLM)
  have hd_lt : ‖ΔM‖ < ε / (2 * (C + 1)) := by
    have h1 := hj z hz
    dsimp only [Function.comp_apply, diagCLM] at h1
    simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, dist_eq_norm, ΔM] using h1
  calc ‖piReCLM.compContinuousMultilinearMap (ΔM.compContinuousLinearMap fun _ ↦ diagCLM)‖
      ≤ ‖piReCLM‖ * ‖ΔM.compContinuousLinearMap fun _ ↦ diagCLM‖ := hle1
    _ ≤ ‖piReCLM‖ * (‖ΔM‖ * ∏ _ : Fin k, ‖diagCLM‖) :=
        mul_le_mul_of_nonneg_left hle2 (norm_nonneg _)
    _ = ‖ΔM‖ * C := by dsimp only [C]; ring
    _ ≤ (ε / (2 * (C + 1))) * (C + 1) :=
        mul_le_mul hd_lt.le (by linarith) hC_nn (by positivity)
    _ = ε / 2 := by field_simp [(by positivity : C + 1 ≠ 0)]
    _ < ε := half_lt_self hε

/-- **Uniform convergence on compact subsets** `K ⊆ limitHalfSpace ψ p` of all real Fréchet
derivatives `iteratedFDeriv ℝ k` of `spanMetric (scaledDomain D ψ (p_seq j))`. -/
theorem tendstoUniformlyOn_iteratedFDeriv_spanMetric_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (k : ℕ)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ limitHalfSpace ψ p) :
    TendstoUniformlyOn
      (fun j ↦ iteratedFDeriv ℝ k (spanMetric (scaledDomain D ψ (p_seq j))))
      (iteratedFDeriv ℝ k (spanMetric (limitHalfSpace ψ p)))
      atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_limitHalfSpace ψ p)).mp
    (tendstoLocallyUniformlyOn_iteratedFDeriv_spanMetric_scaledDomain
      hD hψ hpD hpt k) K hKH hK

/-! ### 5. Convergence of Scaled Higher-Order Curvatures and Boundary Curvature Limit -/

/-- **Locally uniform convergence of $n$-th order curvatures** of scaled domains
`scaledDomain D ψ (p_seq j)` to `spanHigherCurvature n (limitHalfSpace ψ p)` on
`limitHalfSpace ψ p`. -/
theorem tendstoLocallyUniformlyOn_spanHigherCurvature_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun j ↦ spanHigherCurvature n (scaledDomain D ψ (p_seq j)))
      (spanHigherCurvature n (limitHalfSpace ψ p))
      atTop (limitHalfSpace ψ p) := by
  set H := limitHalfSpace ψ p
  have hHo : IsOpen H := isOpen_limitHalfSpace ψ p
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hHo]
  intro K hKH hK
  let E_mat := Fin (n + 1) → Fin (n + 1) → ℂ
  let jetFn : Set ℂ → ℂ → E_mat := fun S z r c ↦ spanJetEntry S r.1 c.1 z
  let N : ℕ := (n + 1) * (n + 2) / 2
  let Φ : E_mat → ℝ := fun A ↦
    -((n + 1).factorial : ℝ) * (Matrix.det (Matrix.of A)).re / ((A 0 0).re) ^ N
  have hΦ_eq : ∀ (S : Set ℂ) (z : ℂ), spanHigherCurvature n S z = Φ (jetFn S z) := by
    intro S z
    rw [spanHigherCurvature_eq_div, spanJetMatrix_def]
    dsimp only [Φ, jetFn, N]
    rw [Fin.val_zero, spanJetEntry_zero_zero, Complex.ofReal_re]
  let U_pos : Set E_mat := {A : E_mat | 0 < (A 0 0).re}
  have heval00_cont : Continuous (fun A : E_mat ↦ (A 0 0).re) :=
    Complex.continuous_re.comp ((continuous_apply 0).comp (continuous_apply 0))
  have hU_pos_open : IsOpen U_pos := isOpen_lt continuous_const heval00_cont
  have hmat_of_cont : Continuous (fun A : E_mat ↦ Matrix.of A) :=
    continuous_matrix fun r c ↦ (continuous_apply c).comp (continuous_apply r)
  have hΦ_cont : ContinuousOn Φ U_pos := by
    refine ContinuousOn.div ?_ (heval00_cont.pow N).continuousOn
      fun A (hA : 0 < (A 0 0).re) ↦ pow_ne_zero N hA.ne'
    exact (continuous_const.mul (Complex.continuous_re.comp hmat_of_cont.matrix_det)).continuousOn
  have hA_H_cont : ContinuousOn (jetFn H) H := by
    refine continuousOn_pi.mpr fun r ↦ continuousOn_pi.mpr fun c ↦ ?_
    have hentry_eq : EqOn (fun z ↦ jetFn H z r c)
        (fun z ↦ (Real.pi : ℂ) *
          iteratedBivarPartial r.1 c.1 (reducedBergmanPolar H) (z, starRingEnd ℂ z)) H :=
      fun z hz ↦ spanJetEntry_eq_pi_mul_iteratedBivarPartial hHo r.1 c.1 hz
    refine ContinuousOn.congr ?_ hentry_eq
    have hP_an := analyticOnNhd_iteratedBivarPartial r.1 c.1 (analyticOnNhd_reducedBergmanPolar hHo)
    exact continuousOn_const.mul (hP_an.continuousOn.comp
      (continuous_id.prodMk Complex.continuous_conj).continuousOn
      fun z hz ↦ ⟨hz, z, hz, rfl⟩)
  have hA_img_cpt : IsCompact (jetFn H '' K) := hK.image_of_continuousOn (hA_H_cont.mono hKH)
  have hA_img_sub : jetFn H '' K ⊆ U_pos := by
    rintro _ ⟨z, hzK, rfl⟩
    change 0 < (spanJetEntry H 0 0 z).re
    rw [spanJetEntry_zero_zero, Complex.ofReal_re]
    exact spanMetric_limitHalfSpace_pos hψ.limitNormalVec_ne_zero (hKH hzK)
  obtain ⟨η, hη, hT_sub⟩ := hA_img_cpt.exists_cthickening_subset_open hU_pos_open hA_img_sub
  let T : Set E_mat := cthickening η (jetFn H '' K)
  have hΦ_uc : UniformContinuousOn Φ T :=
    hA_img_cpt.cthickening.uniformContinuousOn_of_continuous (hΦ_cont.mono hT_sub)
  have hA_unif : TendstoUniformlyOn (fun j ↦ jetFn (scaledDomain D ψ (p_seq j)))
      (jetFn H) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hall : ∀ᶠ j in atTop, ∀ p_rc : Fin (n + 1) × Fin (n + 1), ∀ z ∈ K,
        dist (spanJetEntry H p_rc.1.1 p_rc.2.1 z)
          (spanJetEntry (scaledDomain D ψ (p_seq j)) p_rc.1.1 p_rc.2.1 z) < δ :=
      eventually_all.mpr fun ⟨r, c⟩ ↦ by
        simpa only [spanJetEntry_def] using
          Metric.tendstoUniformlyOn_iff.mp
            (tendstoUniformlyOn_iteratedWirtinger_spanMetric_scaledDomain
              hD hψ hpD hpt r.1 c.1 hK hKH) δ hδ
    filter_upwards [hall] with j hj z hzK
    exact (dist_pi_lt_iff hδ).mpr fun r ↦ (dist_pi_lt_iff hδ).mpr fun c ↦ hj (r, c) z hzK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hΦ_mod⟩ := Metric.uniformContinuousOn_iff.mp hΦ_uc ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hA_unif (min η δ) (lt_min hη hδ)] with
    j hj z hzK
  rw [hΦ_eq, hΦ_eq]
  have hz_T : jetFn H z ∈ T := self_subset_cthickening _ (mem_image_of_mem (jetFn H) hzK)
  have hj_dist : dist (jetFn H z) (jetFn (scaledDomain D ψ (p_seq j)) z) < min η δ := hj z hzK
  have hj_T : jetFn (scaledDomain D ψ (p_seq j)) z ∈ T := by
    refine closedBall_subset_cthickening (mem_image_of_mem (jetFn H) hzK) η ?_
    rw [mem_closedBall, dist_comm]
    exact (hj_dist.trans_le (min_le_left _ _)).le
  exact hΦ_mod _ hz_T _ hj_T (hj_dist.trans_le (min_le_right _ _))

/-- **Uniform convergence on compact subsets** `K ⊆ limitHalfSpace ψ p` of the $n$-th order
curvatures `spanHigherCurvature n (scaledDomain D ψ (p_seq j))` to the constant curvature of
`limitHalfSpace ψ p`. -/
theorem tendstoUniformlyOn_spanHigherCurvature_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (n : ℕ)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ limitHalfSpace ψ p) :
    TendstoUniformlyOn
      (fun j ↦ spanHigherCurvature n (scaledDomain D ψ (p_seq j)))
      (spanHigherCurvature n (limitHalfSpace ψ p))
      atTop K :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_limitHalfSpace ψ p)).mp
    (tendstoLocallyUniformlyOn_spanHigherCurvature_scaledDomain hD hψ hpD hpt n) K hKH hK

/-- $l$-connected companion to `tendstoUniformlyOn_spanHigherCurvature_scaledDomain`. -/
theorem IsLConnectedJordanDomain.tendstoUniformlyOn_spanHigherCurvature_scaledDomain
    {l : ℕ} {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsLConnectedJordanDomain l D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (n : ℕ)
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ limitHalfSpace ψ p) :
    TendstoUniformlyOn
      (fun j ↦ spanHigherCurvature n (scaledDomain D ψ (p_seq j)))
      (spanHigherCurvature n (limitHalfSpace ψ p))
      atTop K :=
  Papers.arxiv_2011_15022.tendstoUniformlyOn_spanHigherCurvature_scaledDomain
    hD.isFinitelyConnectedJordanDomain hψ hpD hpt n hK hKH

/-- **Pointwise convergence of $n$-th order curvatures of scaled domains** to
$-\bigl(\prod_{k=1}^{n+1} k!\bigr)^2$ at every $z \in \mathcal{H}$. -/
theorem tendsto_spanHigherCurvature_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (n : ℕ)
    {z : ℂ} (hz : z ∈ limitHalfSpace ψ p) :
    Tendsto (fun j ↦ spanHigherCurvature n (scaledDomain D ψ (p_seq j)) z)
      atTop (𝓝 (-(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2)) := by
  rw [← spanHigherCurvature_limitHalfSpace hψ.limitNormalVec_ne_zero n hz]
  exact (tendstoLocallyUniformlyOn_spanHigherCurvature_scaledDomain hD hψ hpD hpt n).tendsto_at hz

/-- $l$-connected companion to `tendsto_spanHigherCurvature_scaledDomain`. -/
theorem IsLConnectedJordanDomain.tendsto_spanHigherCurvature_scaledDomain
    {l : ℕ} {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsLConnectedJordanDomain l D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) (n : ℕ)
    {z : ℂ} (hz : z ∈ limitHalfSpace ψ p) :
    Tendsto (fun j ↦ spanHigherCurvature n (scaledDomain D ψ (p_seq j)) z)
      atTop (𝓝 (-(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2)) :=
  Papers.arxiv_2011_15022.tendsto_spanHigherCurvature_scaledDomain
    hD.isFinitelyConnectedJordanDomain hψ hpD hpt n hz

/-- **Uniform convergence on compact subsets** `K ⊆ limitHalfSpace ψ p` of the Gaussian curvatures
`spanGaussianCurvature (scaledDomain D ψ (p_seq j))` to
`spanGaussianCurvature (limitHalfSpace ψ p)`. -/
theorem tendstoUniformlyOn_spanGaussianCurvature_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p))
    {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ limitHalfSpace ψ p) :
    TendstoUniformlyOn
      (fun j ↦ spanGaussianCurvature (scaledDomain D ψ (p_seq j)))
      (spanGaussianCurvature (limitHalfSpace ψ p))
      atTop K :=
  tendstoUniformlyOn_spanHigherCurvature_scaledDomain hD hψ hpD hpt 1 hK hKH

/-- **Pointwise convergence of Gaussian curvatures of scaled domains** to `-4` at every
`z ∈ limitHalfSpace ψ p`. -/
theorem tendsto_spanGaussianCurvature_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ)
    {p_seq : ℕ → ℂ} (hpD : ∀ j, p_seq j ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p))
    {z : ℂ} (hz : z ∈ limitHalfSpace ψ p) :
    Tendsto (fun j ↦ spanGaussianCurvature (scaledDomain D ψ (p_seq j)) z)
      atTop (𝓝 (-4)) := by
  have h1 := tendsto_spanHigherCurvature_scaledDomain hD hψ hpD hpt 1 hz
  rw [← spanCurvatureLimitConst_def, spanCurvatureLimitConst_one] at h1
  exact h1.congr fun j ↦ (spanGaussianCurvature_def _ z).symm

/-- **Boundary limit of higher-order curvatures of the span metric**: for any finitely connected
bounded planar Jordan domain $D$ and any $C^2$-smooth boundary point $p \in \partial D$,
$\kappa_n(z : s_D) \to -\bigl(\prod_{k=1}^{n+1} k!\bigr)^2$ as $z \to p$ within $D$. -/
theorem tendsto_spanHigherCurvature_nhdsWithin {D : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) {p : ℂ} (hp : IsC2BoundaryPoint D p) (n : ℕ) :
    Tendsto (spanHigherCurvature n D) (𝓝[D] p)
      (𝓝 (-(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2)) := by
  obtain ⟨U, ψ, hψ⟩ := isC2BoundaryPoint_iff.mp hp
  refine Filter.tendsto_iff_seq_tendsto.mpr fun p_seq hp_nhds ↦ ?_
  obtain ⟨hpt, hevD⟩ := tendsto_nhdsWithin_iff.mp hp_nhds
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hevD
  let q_seq : ℕ → ℂ := fun m ↦ p_seq (m + N₀)
  have hqD : ∀ m, q_seq m ∈ D := fun m ↦ hN₀ (m + N₀) (Nat.le_add_left N₀ m)
  have hqt : Tendsto q_seq atTop (𝓝 p) := (tendsto_add_atTop_iff_nat N₀).mpr hpt
  suffices hshift : Tendsto (fun m ↦ spanHigherCurvature n D (q_seq m)) atTop
      (𝓝 (-(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2)) from
    (tendsto_add_atTop_iff_nat N₀).mp hshift
  have h0_tend := tendsto_spanHigherCurvature_scaledDomain hD hψ hqD hqt n
    (zero_mem_limitHalfSpace ψ p)
  refine h0_tend.congr' ?_
  filter_upwards [hψ.eventually_mem_inter_and_neg hqD hqt] with m ⟨_, hψm⟩
  have hinv := spanHigherCurvature_conformal_invariant n hD.isOpen
    (isOpen_scaledDomain hD.isOpen hψm.ne)
    (differentiable_scalingMap ψ (q_seq m)).differentiableOn
    (scaledDomain_def D ψ (q_seq m) ▸ bijOn_scalingMap hψm.ne D) (hqD m)
  rw [scalingMap_self] at hinv
  exact hinv.symm

/-- $l$-connected companion to `tendsto_spanHigherCurvature_nhdsWithin`. -/
theorem IsLConnectedJordanDomain.tendsto_spanHigherCurvature_nhdsWithin {l : ℕ} {D : Set ℂ}
    (hD : IsLConnectedJordanDomain l D) {p : ℂ} (hp : IsC2BoundaryPoint D p) (n : ℕ) :
    Tendsto (spanHigherCurvature n D) (𝓝[D] p)
      (𝓝 (-(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2)) :=
  Papers.arxiv_2011_15022.tendsto_spanHigherCurvature_nhdsWithin
    hD.isFinitelyConnectedJordanDomain hp n

/-- **Boundary limit of the Gaussian curvature of the span metric**: for any finitely connected
bounded planar Jordan domain $D$ and any $C^2$-smooth boundary point $p \in \partial D$,
$\kappa(z : s_D) \to -4$ as $z \to p$ within $D$. -/
theorem tendsto_spanGaussianCurvature_nhdsWithin {D : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) {p : ℂ} (hp : IsC2BoundaryPoint D p) :
    Tendsto (spanGaussianCurvature D) (𝓝[D] p) (𝓝 (-4)) := by
  have h1 := tendsto_spanHigherCurvature_nhdsWithin hD hp 1
  rw [← spanCurvatureLimitConst_def, spanCurvatureLimitConst_one] at h1
  have hfun : spanGaussianCurvature D = spanHigherCurvature 1 D :=
    funext (spanGaussianCurvature_def D)
  rwa [hfun]

/-- $l$-connected companion to `tendsto_spanGaussianCurvature_nhdsWithin`. -/
theorem IsLConnectedJordanDomain.tendsto_spanGaussianCurvature_nhdsWithin {l : ℕ} {D : Set ℂ}
    (hD : IsLConnectedJordanDomain l D) {p : ℂ} (hp : IsC2BoundaryPoint D p) :
    Tendsto (spanGaussianCurvature D) (𝓝[D] p) (𝓝 (-4)) :=
  Papers.arxiv_2011_15022.tendsto_spanGaussianCurvature_nhdsWithin
    hD.isFinitelyConnectedJordanDomain hp

/-- Concrete instantiation of the boundary curvature limit on the open unit disk `ball 0 1` at
`p = 1 ∈ ∂(ball 0 1)` for every curvature order `n : ℕ`. -/
theorem tendsto_spanHigherCurvature_unitDisk_one (n : ℕ) :
    Tendsto (spanHigherCurvature n (Metric.ball (0 : ℂ) 1)) (𝓝[Metric.ball (0 : ℂ) 1] 1)
      (𝓝 (-(∏ k ∈ Finset.Icc 1 (n + 1), (k.factorial : ℝ)) ^ 2)) :=
  (isLConnectedJordanDomain_ball 0 zero_lt_one).tendsto_spanHigherCurvature_nhdsWithin
    (isC2BoundaryPoint_ball zero_lt_one (by simp)) n

end Papers.arxiv_2011_15022
