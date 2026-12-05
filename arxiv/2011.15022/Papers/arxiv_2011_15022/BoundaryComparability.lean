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

public import Papers.arxiv_2011_15022.JordanDomains
public import Papers.arxiv_2011_15022.ScalingBasic
public import Papers.arxiv_2011_15022.SpanMetricModels

import Mathlib.Analysis.Calculus.Deriv.Inv
import Papers.arxiv_2011_15022.BoundaryDistance
import Papers.arxiv_2011_15022.KernelConvergence
import Papers.arxiv_2011_15022.Localization
import Papers.arxiv_2011_15022.ScalingHausdorff

/-!
# Boundary Asymptotics, Repaired Comparability, and Global Metric Equivalence

This module formalizes under standard Lean axioms the exact boundary asymptotics of the span
metric near $C^2$-smooth boundary points of finitely connected planar Jordan domains, the unit-disk
counterexample to the literal exponent-$1$ boundary estimate, the repaired local boundary
comparability, and the global uniform comparability of the span metric with the quasi-hyperbolic,
Carathéodory, and Kobayashi metrics on bounded $C^2$-smooth Jordan domains from Amar Deep Sarkar,
*Boundary behaviour of the Span metric and its higher-order curvatures* (`arXiv:2011.15022v1`):

1. **Unit-disk counterexample to the literal exponent-$1$ estimate**: verification that the open
   unit disk $\mathbb{D} = B(0, 1)$ is a finitely connected Jordan domain with $1 \in \partial
   \mathbb{D}$ a $C^2$-smooth boundary point, radial evaluation $\mathrm{dist}(r, \partial
   \mathbb{D}) = 1 - r$ and $s_{\mathbb{D}}(r) = 1 / (1 - r^2)^2$ for $r \in (0, 1)$, divergence
   $s_{\mathbb{D}}(r) / (1 / \mathrm{dist}(r, \partial \mathbb{D})) \to +\infty$ as $r \to 1^-$,
   and refutation of uniform comparability between $s_{\mathbb{D}}(z)$ and
   $1 / \mathrm{dist}(z, \partial \mathbb{D})$ on $U \cap \mathbb{D}$ for every open neighborhood
   $U \ni 1$.
2. **Repaired exact boundary asymptotic limits**: identification
   `limitHalfSpace ψ p = openHalfSpace (limitNormalVec ψ p)` and
   $s_{\mathcal{H}}(0) = \|\nabla \psi(p)\|^2 / 4$, proof via boundary localization, domain
   scaling, and Carathéodory kernel convergence that
   $\lim_{D \ni z \to p} s_D(z)(-\psi(z))^2 = s_{\mathcal{H}}(0) = \|\nabla \psi(p)\|^2 / 4$, and
   deduction of the defining-function-independent exact limits
   $\lim_{D \ni z \to p} s_D(z)\,\mathrm{dist}(z, \partial D)^2 = 1 / 4$ and
   $\lim_{D \ni z \to p} \sqrt{s_D(z)}\,\mathrm{dist}(z, \partial D) = 1 / 2$.
3. **Repaired local uniform comparability near $C^2$-smooth boundary points**: existence of an open
   neighborhood $U \ni p$ on which $s_D(z) \approx 1 / \mathrm{dist}(z, \partial D)^2$ and
   $\sqrt{s_D(z)} \approx 1 / \mathrm{dist}(z, \partial D)$ on $U \cap D$.
4. **Global uniform comparability on bounded $C^2$-smooth domains**: exterior-ball lower bound for
   `Complex.caratheodoryReiffenOn D · 1` on arbitrary bounded $C^2$-smooth domains yielding global
   comparability of the Carathéodory, Kobayashi, and quasi-hyperbolic
   ($1 / \mathrm{dist}(\cdot, \partial D)$) densities, and finite-subcover globalization on
   finitely connected $C^2$-smooth Jordan domains establishing
   $s_D \approx 1 / \mathrm{dist}(\cdot, \partial D)^2 \approx c_D^2 \approx K_D^2$ and
   $\sqrt{s_D} \approx 1 / \mathrm{dist}(\cdot, \partial D) \approx c_D \approx K_D$ on $D$.

## Main declarations

* `Papers.arxiv_2011_15022.isFinitelyConnectedJordanDomain_unitDisk`,
  `Papers.arxiv_2011_15022.isC2BoundaryPoint_unitDisk_one`,
  `Papers.arxiv_2011_15022.infDist_frontier_unitDisk_ofReal`,
  `Papers.arxiv_2011_15022.spanMetric_unitDisk_ofReal`,
  `Papers.arxiv_2011_15022.tendsto_spanMetric_div_inv_infDist_unitDisk_atTop`,
  `Papers.arxiv_2011_15022.not_exists_nhds_uniformlyComparableOn_spanMetric_inv_infDist_unitDisk`,
  `Papers.arxiv_2011_15022.counterexample_mainThm1_unrepaired`.
* `Papers.arxiv_2011_15022.limitHalfSpace_eq_openHalfSpace`,
  `Papers.arxiv_2011_15022.spanMetric_limitHalfSpace_zero`,
  `Papers.arxiv_2011_15022.tendsto_spanMetric_mul_neg_definingFun_sq`,
  `Papers.arxiv_2011_15022.tendsto_spanMetric_mul_infDist_frontier_sq`,
  `Papers.arxiv_2011_15022.tendsto_spanMetric_div_inv_infDist_frontier_sq`,
  `Papers.arxiv_2011_15022.tendsto_sqrt_spanMetric_mul_infDist_frontier`.
* `Papers.arxiv_2011_15022.exists_isOpen_uniformlyComparableOn_spanMetric_inv_infDist_sq`,
  `Papers.arxiv_2011_15022.exists_isOpen_uniformlyComparableOn_sqrt_spanMetric_inv_infDist`.
* `Papers.arxiv_2011_15022.uniformlyComparableOn_caratheodoryReiffenOn_inv_infDist`,
  `Papers.arxiv_2011_15022.uniformlyComparableOn_kobayashiMetric_inv_infDist`,
  `Papers.arxiv_2011_15022.uniformlyComparableOn_caratheodoryReiffenOn_kobayashiMetric`,
  `Papers.arxiv_2011_15022.uniformlyComparableOn_spanMetric_inv_infDist_sq`,
  `Papers.arxiv_2011_15022.uniformlyComparableOn_sqrt_spanMetric_inv_infDist`,
  `Papers.arxiv_2011_15022.uniformlyComparableOn_spanMetric_caratheodoryReiffenOn_sq`,
  `Papers.arxiv_2011_15022.uniformlyComparableOn_sqrt_spanMetric_caratheodoryReiffenOn`,
  `Papers.arxiv_2011_15022.uniformlyComparableOn_spanMetric_kobayashiMetric_sq`,
  `Papers.arxiv_2011_15022.uniformlyComparableOn_sqrt_spanMetric_kobayashiMetric`.

## Source correspondence

* Theorem 1.1 (, `main.tex`, lines 283–290 and
  598–620) and Abstract (line 178).

## Formalization Notes

In `main.tex` lines 283–289 and line 605
(`arXiv:2011.15022v1`), the conformal pullback formula for the quadratic metric density
$s_D(z)\,|dz|^2$ under the inverse scaling map $T_j^{-1}(w) = (-\psi(p_j))w + p_j$ is written at
$w = 0$ as $s_D(p_j)(-\psi(p_j)) = s_{D_j}(0)$ rather than $s_D(p_j)(-\psi(p_j))^2 = s_{D_j}(0)$,
which leads the statement of Theorem 1.1 to write $s_D(z) \approx 1 / \mathrm{dist}(z, \partial D)$
instead of $s_D(z) \approx 1 / \mathrm{dist}(z, \partial D)^2$ (equivalently
$\sqrt{s_D(z)} \approx 1 / \mathrm{dist}(z, \partial D)$ for the length element). On the open unit
disk $\mathbb{D} = B(0, 1)$ at $p = 1$, $s_{\mathbb{D}}(r) = 1 / (1 - r^2)^2$ and
$\mathrm{dist}(r, \partial \mathbb{D}) = 1 - r$ for $r \in (0, 1)$, so the literal exponent-$1$
ratio $(1 - r) / (1 - r^2)^2$ diverges to $+\infty$ as $r \to 1^-$
(`counterexample_mainThm1_unrepaired`). Both the repaired quadratic density comparability
$s_D(z) \approx 1 / \mathrm{dist}(z, \partial D)^2$ and the repaired length-element comparability
$\sqrt{s_D(z)} \approx 1 / \mathrm{dist}(z, \partial D)$ are established below.
-/

public section

open Filter Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2011_15022

/-! ### 1. Unit-Disk Counterexample to the Literal Exponent-1 Boundary Estimate -/

/-- The open unit disk `Metric.ball (0 : ℂ) 1` is a finitely connected planar Jordan domain. -/
theorem isFinitelyConnectedJordanDomain_unitDisk :
    IsFinitelyConnectedJordanDomain (Metric.ball (0 : ℂ) 1) :=
  (isLConnectedJordanDomain_ball 0 zero_lt_one).isFinitelyConnectedJordanDomain

/-- The point `1 : ℂ` is a $C^2$-smooth boundary point of the open unit disk
`Metric.ball (0 : ℂ) 1`. -/
theorem isC2BoundaryPoint_unitDisk_one :
    IsC2BoundaryPoint (Metric.ball (0 : ℂ) 1) 1 :=
  isC2BoundaryPoint_ball zero_lt_one (by simp)

/-- Radial boundary distance on the open unit disk: for `r ∈ (0, 1)`,
`Metric.infDist (r : ℂ) (frontier (Metric.ball (0 : ℂ) 1)) = 1 - r`. -/
theorem infDist_frontier_unitDisk_ofReal {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Metric.infDist (r : ℂ) (frontier (Metric.ball (0 : ℂ) 1)) = 1 - r := by
  rw [frontier_ball (0 : ℂ) one_ne_zero]
  have h1_mem : (1 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by simp
  have hdist_one : dist (r : ℂ) (1 : ℂ) = 1 - r := by
    rw [dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
  refine le_antisymm ?_ ?_
  · exact (Metric.infDist_le_dist_of_mem h1_mem).trans_eq hdist_one
  · refine (Metric.le_infDist ⟨1, h1_mem⟩).mpr fun w hw ↦ ?_
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hr_norm : ‖(r : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    calc 1 - r = ‖w‖ - ‖(r : ℂ)‖ := by rw [hw_norm, hr_norm]
      _ ≤ ‖w - (r : ℂ)‖ := norm_sub_norm_le w (r : ℂ)
      _ = dist (r : ℂ) w := by rw [dist_comm, dist_eq_norm]

/-- Radial evaluation of `spanMetric` on the open unit disk: for `r ∈ (0, 1)`,
`spanMetric (Metric.ball (0 : ℂ) 1) (r : ℂ) = 1 / (1 - r ^ 2) ^ 2`. -/
theorem spanMetric_unitDisk_ofReal {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    spanMetric (Metric.ball (0 : ℂ) 1) (r : ℂ) = 1 / (1 - r ^ 2) ^ 2 := by
  have hr_norm : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hr_norm]
    exact hr.2
  rw [spanMetric_unitDisk hr_mem, hr_norm]

/-- Along the radial segment `r → 1⁻` in the open unit disk, the ratio of `spanMetric` to the
first-power reciprocal boundary distance `1 / dist(r, ∂𝔻)` diverges to `+∞`. -/
theorem tendsto_spanMetric_div_inv_infDist_unitDisk_atTop :
    Tendsto
      (fun r : ℝ ↦
        spanMetric (Metric.ball (0 : ℂ) 1) (r : ℂ) /
          (1 / Metric.infDist (r : ℂ) (frontier (Metric.ball (0 : ℂ) 1))))
      (𝓝[<] 1) atTop := by
  let h : ℝ → ℝ := fun r ↦ (1 - r) * (1 + r) ^ 2
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  have hh1 : h 1 = 0 := by simp [h]
  have hh_nhds0 : Tendsto h (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hh1 ▸ hh_cont.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [mem_Ioi]
    dsimp only [h]
    have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
    have h1pr : 0 < 1 + r := by linarith [hr.1]
    positivity
  have hinv_top : Tendsto (fun r : ℝ ↦ (h r)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hh_nhds0
  refine hinv_top.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [spanMetric_unitDisk_ofReal hr, infDist_frontier_unitDisk_ofReal hr]
  dsimp only [h]
  have h1mr : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have h1pr : 1 + r ≠ 0 := by linarith [hr.1]
  have h1mr2 : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
  rw [h1mr2]
  field_simp [h1mr, h1pr]

/-- On the open unit disk `Metric.ball (0 : ℂ) 1`, no open neighborhood `U` of `1` satisfies
`UniformlyComparableOn (spanMetric (ball 0 1)) (fun z ↦ 1 / infDist z (frontier (ball 0 1)))` on
`U ∩ ball 0 1`. -/
theorem not_exists_nhds_uniformlyComparableOn_spanMetric_inv_infDist_unitDisk :
    ¬ ∃ U : Set ℂ, IsOpen U ∧ (1 : ℂ) ∈ U ∧
      UniformlyComparableOn (spanMetric (Metric.ball (0 : ℂ) 1))
        (fun z ↦ 1 / Metric.infDist z (frontier (Metric.ball (0 : ℂ) 1)))
        (U ∩ Metric.ball (0 : ℂ) 1) := by
  rintro ⟨U, hUo, h1U, hcomp⟩
  obtain ⟨C, _, hC⟩ := uniformlyComparableOn_iff_div_le.mp hcomp
  have hpre_U : {r : ℝ | (r : ℂ) ∈ U} ∈ 𝓝[<] (1 : ℝ) := by
    have hnhds : {r : ℝ | (r : ℂ) ∈ U} ∈ 𝓝 (1 : ℝ) :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (by simpa using hUo.mem_nhds h1U)
    exact nhdsWithin_le_nhds hnhds
  have hgt_C : ∀ᶠ r : ℝ in 𝓝[<] 1,
      C < spanMetric (Metric.ball (0 : ℂ) 1) (r : ℂ) /
        (1 / Metric.infDist (r : ℂ) (frontier (Metric.ball (0 : ℂ) 1))) :=
    tendsto_spanMetric_div_inv_infDist_unitDisk_atTop.eventually (eventually_gt_atTop C)
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (0 : ℝ) 1 ∧ (r : ℂ) ∈ U ∧
      C < spanMetric (Metric.ball (0 : ℂ) 1) (r : ℂ) /
        (1 / Metric.infDist (r : ℂ) (frontier (Metric.ball (0 : ℂ) 1))) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hpre_U, hgt_C] with r hr1 hr2 hr3
    exact ⟨hr1, hr2, hr3⟩
  obtain ⟨r, hr, hrU, hr_gt⟩ := hev.exists
  have hrB : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hr_le : spanMetric (Metric.ball (0 : ℂ) 1) (r : ℂ) /
      (1 / Metric.infDist (r : ℂ) (frontier (Metric.ball (0 : ℂ) 1))) ≤ C :=
    (hC (r : ℂ) ⟨hrU, hrB⟩).2.2.1
  linarith

/-- Intended-domain counterexample showing that for a finitely connected planar Jordan domain `D`
and a $C^2$-smooth boundary point `p ∈ ∂D`, the quadratic span-metric density `spanMetric D` is not
in general uniformly comparable near `p` to the first-power reciprocal boundary distance
`z ↦ 1 / Metric.infDist z (frontier D)`. -/
theorem counterexample_mainThm1_unrepaired :
    ∃ (D : Set ℂ) (p : ℂ), IsFinitelyConnectedJordanDomain D ∧ IsC2BoundaryPoint D p ∧
      ¬ ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
        UniformlyComparableOn (spanMetric D)
          (fun z ↦ 1 / Metric.infDist z (frontier D)) (U ∩ D) :=
  ⟨Metric.ball 0 1, 1, isFinitelyConnectedJordanDomain_unitDisk, isC2BoundaryPoint_unitDisk_one,
    not_exists_nhds_uniformlyComparableOn_spanMetric_inv_infDist_unitDisk⟩

/-! ### 2. Repaired Exact Boundary Asymptotic Limits -/

/-- Exact equality between the scaling limit half-space `limitHalfSpace ψ p` and the model
half-space `openHalfSpace (limitNormalVec ψ p)`. -/
theorem limitHalfSpace_eq_openHalfSpace (ψ : ℂ → ℝ) (p : ℂ) :
    limitHalfSpace ψ p = openHalfSpace (limitNormalVec ψ p) := by
  ext z
  rw [mem_limitHalfSpace_iff, limitDefiningFun_def, mem_openHalfSpace_iff]
  constructor <;> intro h <;> linarith

/-- Explicit formula for the span metric on `limitHalfSpace ψ p` when `limitNormalVec ψ p ≠ 0`. -/
theorem spanMetric_limitHalfSpace {ψ : ℂ → ℝ} {p z : ℂ}
    (hω : limitNormalVec ψ p ≠ 0) (hz : z ∈ limitHalfSpace ψ p) :
    spanMetric (limitHalfSpace ψ p) z =
      ‖limitNormalVec ψ p‖ ^ 2 /
        (2 - 2 * (starRingEnd ℂ (limitNormalVec ψ p) * z).re) ^ 2 := by
  rw [limitHalfSpace_eq_openHalfSpace] at hz ⊢
  exact spanMetric_openHalfSpace hω hz

/-- Exact value of `spanMetric (limitHalfSpace ψ p) 0` when `limitNormalVec ψ p ≠ 0`:
`spanMetric (limitHalfSpace ψ p) 0 = ‖limitNormalVec ψ p‖ ^ 2 / 4`. -/
@[simp]
theorem spanMetric_limitHalfSpace_zero {ψ : ℂ → ℝ} {p : ℂ} (hω : limitNormalVec ψ p ≠ 0) :
    spanMetric (limitHalfSpace ψ p) 0 = ‖limitNormalVec ψ p‖ ^ 2 / 4 := by
  rw [limitHalfSpace_eq_openHalfSpace]
  exact spanMetric_openHalfSpace_zero hω

/-- For any local $C^2$ defining function `ψ` of `D` at `p`,
`spanMetric (limitHalfSpace ψ p) 0 = ‖limitNormalVec ψ p‖ ^ 2 / 4`. -/
theorem IsLocalC2DefiningFunction.spanMetric_limitHalfSpace_zero {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hψ : IsLocalC2DefiningFunction D U p ψ) :
    spanMetric (limitHalfSpace ψ p) 0 = ‖limitNormalVec ψ p‖ ^ 2 / 4 :=
  Papers.arxiv_2011_15022.spanMetric_limitHalfSpace_zero hψ.limitNormalVec_ne_zero

private lemma interior_closure_limitHalfSpace {ψ : ℂ → ℝ} {p : ℂ}
    (hω : limitNormalVec ψ p ≠ 0) :
    interior (closure (limitHalfSpace ψ p)) = limitHalfSpace ψ p := by
  refine Subset.antisymm (fun z hz ↦ ?_)
    (interior_maximal subset_closure (isOpen_limitHalfSpace ψ p))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  set ω := limitNormalVec ψ p
  have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
  let t : ℝ := r / (2 * ‖ω‖)
  have ht_pos : 0 < t := by positivity
  let w : ℂ := z + t • ω
  have hw_ball : w ∈ Metric.ball z r := by
    rw [Metric.mem_ball, dist_eq_norm, show w - z = t • ω by dsimp only [w]; module,
      norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖ω‖ = r / 2 := by dsimp only [t]; field_simp [hω_pos.ne']
    linarith
  have hw_cl : w ∈ closure (limitHalfSpace ψ p) := interior_subset (hball hw_ball)
  rw [closure_limitHalfSpace, Set.mem_ofPred_eq, limitDefiningFun_eq_fderiv] at hw_cl
  have hω_sq : fderiv ℝ ψ p ω = ‖ω‖ ^ 2 := by
    rw [← re_conj_limitNormalVec_mul,
      show starRingEnd ℂ (limitNormalVec ψ p) * ω = starRingEnd ℂ ω * ω from rfl,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hfw : fderiv ℝ ψ p w = fderiv ℝ ψ p z + t * ‖ω‖ ^ 2 := by
    dsimp only [w]
    rw [map_add, map_smul, smul_eq_mul, hω_sq]
  rw [mem_limitHalfSpace_iff, limitDefiningFun_eq_fderiv]
  have hpos_step : 0 < t * ‖ω‖ ^ 2 := by positivity
  linarith

private lemma infDist_frontier_pos_of_mem_open {D : Set ℂ} (hDo : IsOpen D)
    (hfr : (frontier D).Nonempty) {z : ℂ} (hz : z ∈ D) :
    0 < Metric.infDist z (frontier D) :=
  (isClosed_frontier.notMem_iff_infDist_pos hfr).mp fun hz_fr ↦
    hz_fr.2 (hDo.interior_eq.symm ▸ hz)

/-- Exact defining-function boundary asymptotic limit on an $l$-connected planar Jordan domain `D`:
for any local $C^2$ defining function `ψ` at `p ∈ ∂D`,
`spanMetric D z * (-ψ z) ^ 2 → spanMetric (limitHalfSpace ψ p) 0` as `z → p` within `D`. -/
theorem IsLConnectedJordanDomain.tendsto_spanMetric_mul_neg_definingFun_sq
    {l : ℕ} {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsLConnectedJordanDomain l D) (hψ : IsLocalC2DefiningFunction D U p ψ) :
    Tendsto (fun z ↦ spanMetric D z * (-ψ z) ^ 2) (𝓝[D] p)
      (𝓝 (spanMetric (limitHalfSpace ψ p) 0)) := by
  obtain ⟨hUo, hpU, hp_fr, _, _, _, _⟩ := isLocalC2DefiningFunction_iff.mp hψ
  obtain ⟨V, hVo, hpV, hVU, _, hVD_sc, htend_loc⟩ :=
    hD.exists_isOpen_subset_isSimplyConnected_tendsto_spanMetric_div hp_fr hUo hpU
  have hψV : IsLocalC2DefiningFunction D V p ψ := hψ.mono hVo hpV hVU
  have htend_VD : Tendsto (fun z ↦ spanMetric (V ∩ D) z * (-ψ z) ^ 2) (𝓝[D] p)
      (𝓝 (spanMetric (limitHalfSpace ψ p) 0)) := by
    refine Filter.tendsto_iff_seq_tendsto.mpr fun p_seq hp_tend ↦ ?_
    obtain ⟨hpt, hpD_ev⟩ := tendsto_nhdsWithin_iff.mp hp_tend
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hpD_ev
    let q_seq : ℕ → ℂ := fun k ↦ p_seq (k + N₀)
    have hqD : ∀ k, q_seq k ∈ D := fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have hqt : Tendsto q_seq atTop (𝓝 p) := hpt.comp (tendsto_add_atTop_nat N₀)
    suffices hq_lim : Tendsto (fun k ↦ spanMetric (V ∩ D) (q_seq k) * (-ψ (q_seq k)) ^ 2)
        atTop (𝓝 (spanMetric (limitHalfSpace ψ p) 0)) by
      exact (tendsto_add_atTop_iff_nat N₀).mp hq_lim
    let Ω_seq : ℕ → Set ℂ := fun k ↦ scaledLocalDomain D V ψ (q_seq k)
    have hev_VD : ∀ᶠ k in atTop, q_seq k ∈ V ∩ D ∧ ψ (q_seq k) < 0 :=
      hψV.eventually_mem_inter_and_neg hqD hqt
    have hev_open : ∀ᶠ k in atTop, IsOpen (Ω_seq k) :=
      hev_VD.mono fun k ⟨_, hψk⟩ ↦ hψV.isOpen_scaledLocalDomain hψk.ne
    have hev_sc : ∀ᶠ k in atTop, IsSimplyConnected (Ω_seq k) := by
      filter_upwards [hev_VD] with k ⟨_, hψk⟩
      dsimp only [Ω_seq]
      rw [scaledLocalDomain_def]
      exact (scalingHomeomorph hψk.ne).isEmbedding.isSimplyConnected_image.mpr hVD_sc
    have hp_notD : p ∉ D := fun hpD ↦ hp_fr.2 (hD.isOpen.interior_eq.symm ▸ hpD)
    have hev_ne : ∀ᶠ k in atTop, Ω_seq k ≠ Set.univ := by
      filter_upwards [hev_VD] with k ⟨_, hψk⟩ huniv
      have hmem : scalingMap ψ (q_seq k) p ∈ Ω_seq k := huniv ▸ Set.mem_univ _
      dsimp only [Ω_seq] at hmem
      rw [scaledLocalDomain_def] at hmem
      obtain ⟨u, ⟨_, huD⟩, hu_eq⟩ := hmem
      have hup : u = p := by
        rw [← scalingMapInv_scalingMap hψk.ne u, hu_eq, scalingMapInv_scalingMap hψk.ne p]
      exact hp_notD (hup ▸ huD)
    have hker : TendstoCaratheodoryKernel Ω_seq (limitHalfSpace ψ p) 0 :=
      tendstoCaratheodoryKernel_of_tendstoOpenLocalHausdorff
        (isOpen_limitHalfSpace ψ p) (isConnected_limitHalfSpace ψ p)
        (interior_closure_limitHalfSpace hψV.limitNormalVec_ne_zero)
        (zero_mem_limitHalfSpace ψ p) hev_open
        (hψV.tendstoOpenLocalHausdorff_scaledLocalDomain hqD hqt)
    have hcr_tend : Tendsto (fun k ↦ Complex.conformalRadius 0 (Ω_seq k)) atTop
        (𝓝 (Complex.conformalRadius 0 (limitHalfSpace ψ p))) :=
      (tendsto_conformalRadius_of_tendstoCaratheodoryKernel hker hψV.limitHalfSpace_ne_univ
        hev_open hev_sc hev_ne).2
    have hs_H_eq : spanMetric (limitHalfSpace ψ p) 0 =
        (Complex.conformalRadius 0 (limitHalfSpace ψ p))⁻¹ ^ 2 :=
      spanMetric_eq_inv_conformalRadius_sq (isOpen_limitHalfSpace ψ p)
        (isSimplyConnected_limitHalfSpace ψ p) hψV.limitHalfSpace_ne_univ
        (zero_mem_limitHalfSpace ψ p)
    have hs_H_pos : 0 < spanMetric (limitHalfSpace ψ p) 0 := by
      rw [hψV.spanMetric_limitHalfSpace_zero]
      have hω_pos : 0 < ‖limitNormalVec ψ p‖ := norm_pos_iff.mpr hψV.limitNormalVec_ne_zero
      positivity
    have hcr_H_ne : Complex.conformalRadius 0 (limitHalfSpace ψ p) ≠ 0 := by
      intro h0
      rw [h0, inv_zero, zero_pow two_ne_zero] at hs_H_eq
      exact hs_H_pos.ne' hs_H_eq
    have hs_seq_tend : Tendsto (fun k ↦ (Complex.conformalRadius 0 (Ω_seq k))⁻¹ ^ 2) atTop
        (𝓝 (spanMetric (limitHalfSpace ψ p) 0)) := by
      rw [hs_H_eq]
      exact (hcr_tend.inv₀ hcr_H_ne).pow 2
    refine hs_seq_tend.congr' ?_
    filter_upwards [hev_VD, hev_open, hev_sc, hev_ne] with k ⟨hqVD, hψk⟩ hok hsck hnek
    have h0_mem : (0 : ℂ) ∈ Ω_seq k := by
      dsimp only [Ω_seq]
      rw [scaledLocalDomain_def]
      exact ⟨q_seq k, hqVD, scalingMap_self ψ (q_seq k)⟩
    have hs_Ωk : spanMetric (Ω_seq k) 0 = (Complex.conformalRadius 0 (Ω_seq k))⁻¹ ^ 2 :=
      spanMetric_eq_inv_conformalRadius_sq hok hsck hnek h0_mem
    have hbij_inv : BijOn (scalingMapInv ψ (q_seq k)) (Ω_seq k) (V ∩ D) := by
      dsimp only [Ω_seq]
      rw [scaledLocalDomain_def]
      exact bijOn_scalingMapInv hψk.ne (V ∩ D)
    have hpull := spanMetric_pullback hok (hVo.inter hD.isOpen)
      (differentiable_scalingMapInv ψ (q_seq k)).differentiableOn hbij_inv h0_mem
    rw [scalingMapInv_zero, deriv_scalingMapInv, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, ← neg_sq] at hpull
    rw [← hs_Ωk, ← hpull]
  have hdiv := htend_VD.div htend_loc one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hpV), self_mem_nhdsWithin] with z hzV hzD
  have hsD_pos : 0 < spanMetric D z := spanMetric_pos_of_isBounded hD.isOpen hD.isBounded hzD
  have hsVD_pos : 0 < spanMetric (V ∩ D) z :=
    hsD_pos.trans_le (spanMetric_anti (hVo.inter hD.isOpen) inter_subset_right ⟨hzV, hzD⟩)
  change (spanMetric (V ∩ D) z * (-ψ z) ^ 2) / (spanMetric (V ∩ D) z / spanMetric D z) =
    spanMetric D z * (-ψ z) ^ 2
  field_simp [hsD_pos.ne', hsVD_pos.ne']

/-- Exact defining-function boundary asymptotic limit on a finitely connected planar Jordan domain
`D`: for any local $C^2$ defining function `ψ` at `p ∈ ∂D`,
`spanMetric D z * (-ψ z) ^ 2 → spanMetric (limitHalfSpace ψ p) 0` as `z → p` within `D`. -/
theorem tendsto_spanMetric_mul_neg_definingFun_sq
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ) :
    Tendsto (fun z ↦ spanMetric D z * (-ψ z) ^ 2) (𝓝[D] p)
      (𝓝 (spanMetric (limitHalfSpace ψ p) 0)) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.tendsto_spanMetric_mul_neg_definingFun_sq hψ

/-- Explicit gradient-norm form of `tendsto_spanMetric_mul_neg_definingFun_sq` on an $l$-connected
planar Jordan domain: `spanMetric D z * (-ψ z) ^ 2 → ‖limitNormalVec ψ p‖ ^ 2 / 4`. -/
theorem IsLConnectedJordanDomain.tendsto_spanMetric_mul_neg_definingFun_sq_norm
    {l : ℕ} {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsLConnectedJordanDomain l D) (hψ : IsLocalC2DefiningFunction D U p ψ) :
    Tendsto (fun z ↦ spanMetric D z * (-ψ z) ^ 2) (𝓝[D] p)
      (𝓝 (‖limitNormalVec ψ p‖ ^ 2 / 4)) := by
  rw [← hψ.spanMetric_limitHalfSpace_zero]
  exact hD.tendsto_spanMetric_mul_neg_definingFun_sq hψ

/-- Explicit gradient-norm form of `tendsto_spanMetric_mul_neg_definingFun_sq` on a finitely
connected planar Jordan domain: `spanMetric D z * (-ψ z) ^ 2 → ‖limitNormalVec ψ p‖ ^ 2 / 4`. -/
theorem tendsto_spanMetric_mul_neg_definingFun_sq_norm
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ}
    (hD : IsFinitelyConnectedJordanDomain D) (hψ : IsLocalC2DefiningFunction D U p ψ) :
    Tendsto (fun z ↦ spanMetric D z * (-ψ z) ^ 2) (𝓝[D] p)
      (𝓝 (‖limitNormalVec ψ p‖ ^ 2 / 4)) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.tendsto_spanMetric_mul_neg_definingFun_sq_norm hψ

/-- Defining-function-independent exact boundary limit on an $l$-connected planar Jordan domain `D`
at a $C^2$-smooth boundary point `p`:
`spanMetric D z * (Metric.infDist z (frontier D)) ^ 2 → 1 / 4` as `z → p` within `D`. -/
theorem IsLConnectedJordanDomain.tendsto_spanMetric_mul_infDist_frontier_sq
    {l : ℕ} {D : Set ℂ} {p : ℂ}
    (hD : IsLConnectedJordanDomain l D) (hp : IsC2BoundaryPoint D p) :
    Tendsto (fun z ↦ spanMetric D z * (Metric.infDist z (frontier D)) ^ 2) (𝓝[D] p)
      (𝓝 (1 / 4)) := by
  obtain ⟨U, ψ, hψ⟩ := isC2BoundaryPoint_iff.mp hp
  obtain ⟨hUo, hpU, hp_fr, _, _, _, _⟩ := isLocalC2DefiningFunction_iff.mp hψ
  have htend_ψ := hD.tendsto_spanMetric_mul_neg_definingFun_sq_norm hψ
  have htend_ratio_sq : Tendsto
      (fun z ↦ ((-ψ z) / Metric.infDist z (frontier D)) ^ 2) (𝓝[D] p)
      (𝓝 (‖limitNormalVec ψ p‖ ^ 2)) :=
    (hψ.tendsto_neg_div_infDist_frontier hD.isOpen).pow 2
  have hω_ne : ‖limitNormalVec ψ p‖ ≠ 0 := norm_ne_zero_iff.mpr hψ.limitNormalVec_ne_zero
  have hω_sq_ne : ‖limitNormalVec ψ p‖ ^ 2 ≠ 0 := pow_ne_zero 2 hω_ne
  have hdiv := htend_ψ.div htend_ratio_sq hω_sq_ne
  have hlim_eq : (‖limitNormalVec ψ p‖ ^ 2 / 4) / ‖limitNormalVec ψ p‖ ^ 2 = (1 / 4 : ℝ) := by
    field_simp [hω_ne]
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hpU), self_mem_nhdsWithin] with z hzU hzD
  have hψz_neg : ψ z < 0 := (hψ.mem_inter_iff.mp ⟨hzU, hzD⟩).2
  have hψz_ne : ψ z ≠ 0 := hψz_neg.ne
  have hd_ne : Metric.infDist z (frontier D) ≠ 0 :=
    (infDist_frontier_pos_of_mem_open hD.isOpen ⟨p, hp_fr⟩ hzD).ne'
  change (spanMetric D z * (-ψ z) ^ 2) / ((-ψ z) / Metric.infDist z (frontier D)) ^ 2 =
    spanMetric D z * (Metric.infDist z (frontier D)) ^ 2
  field_simp [hψz_ne, hd_ne]

/-- Defining-function-independent exact boundary limit on a finitely connected planar Jordan domain
`D` at a $C^2$-smooth boundary point `p`:
`spanMetric D z * (Metric.infDist z (frontier D)) ^ 2 → 1 / 4` as `z → p` within `D`. -/
theorem tendsto_spanMetric_mul_infDist_frontier_sq
    {D : Set ℂ} {p : ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hp : IsC2BoundaryPoint D p) :
    Tendsto (fun z ↦ spanMetric D z * (Metric.infDist z (frontier D)) ^ 2) (𝓝[D] p)
      (𝓝 (1 / 4)) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.tendsto_spanMetric_mul_infDist_frontier_sq hp

/-- Quotient form of `IsLConnectedJordanDomain.tendsto_spanMetric_mul_infDist_frontier_sq`: the
ratio of `spanMetric D z` to `1 / (Metric.infDist z (frontier D)) ^ 2` tends to `1 / 4` along
`𝓝[D] p`. -/
theorem IsLConnectedJordanDomain.tendsto_spanMetric_div_inv_infDist_frontier_sq
    {l : ℕ} {D : Set ℂ} {p : ℂ}
    (hD : IsLConnectedJordanDomain l D) (hp : IsC2BoundaryPoint D p) :
    Tendsto (fun z ↦ spanMetric D z / (1 / (Metric.infDist z (frontier D)) ^ 2)) (𝓝[D] p)
      (𝓝 (1 / 4)) :=
  (hD.tendsto_spanMetric_mul_infDist_frontier_sq hp).congr fun z ↦ by
    rw [one_div, div_inv_eq_mul]

/-- Quotient form of `tendsto_spanMetric_mul_infDist_frontier_sq`: the ratio of `spanMetric D z` to
`1 / (Metric.infDist z (frontier D)) ^ 2` tends to `1 / 4` along `𝓝[D] p`. -/
theorem tendsto_spanMetric_div_inv_infDist_frontier_sq
    {D : Set ℂ} {p : ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hp : IsC2BoundaryPoint D p) :
    Tendsto (fun z ↦ spanMetric D z / (1 / (Metric.infDist z (frontier D)) ^ 2)) (𝓝[D] p)
      (𝓝 (1 / 4)) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.tendsto_spanMetric_div_inv_infDist_frontier_sq hp

/-- Exact boundary limit for the span length density on an $l$-connected planar Jordan domain `D`
at a $C^2$-smooth boundary point `p`:
`Real.sqrt (spanMetric D z) * Metric.infDist z (frontier D) → 1 / 2` as `z → p` within `D`. -/
theorem IsLConnectedJordanDomain.tendsto_sqrt_spanMetric_mul_infDist_frontier
    {l : ℕ} {D : Set ℂ} {p : ℂ}
    (hD : IsLConnectedJordanDomain l D) (hp : IsC2BoundaryPoint D p) :
    Tendsto (fun z ↦ Real.sqrt (spanMetric D z) * Metric.infDist z (frontier D)) (𝓝[D] p)
      (𝓝 (1 / 2)) := by
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp
    (hD.tendsto_spanMetric_mul_infDist_frontier_sq hp)
  have hquarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hquarter] at hsqrt
  refine hsqrt.congr fun z ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_mul (spanMetric_nonneg D z), Real.sqrt_sq Metric.infDist_nonneg]

/-- Exact boundary limit for the span length density on a finitely connected planar Jordan domain
`D` at a $C^2$-smooth boundary point `p`:
`Real.sqrt (spanMetric D z) * Metric.infDist z (frontier D) → 1 / 2` as `z → p` within `D`. -/
theorem tendsto_sqrt_spanMetric_mul_infDist_frontier
    {D : Set ℂ} {p : ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hp : IsC2BoundaryPoint D p) :
    Tendsto (fun z ↦ Real.sqrt (spanMetric D z) * Metric.infDist z (frontier D)) (𝓝[D] p)
      (𝓝 (1 / 2)) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.tendsto_sqrt_spanMetric_mul_infDist_frontier hp

/-- Quotient form of `IsLConnectedJordanDomain.tendsto_sqrt_spanMetric_mul_infDist_frontier`: the
ratio of `Real.sqrt (spanMetric D z)` to the quasi-hyperbolic density
`1 / Metric.infDist z (frontier D)` tends to `1 / 2` along `𝓝[D] p`. -/
theorem IsLConnectedJordanDomain.tendsto_sqrt_spanMetric_div_inv_infDist_frontier
    {l : ℕ} {D : Set ℂ} {p : ℂ}
    (hD : IsLConnectedJordanDomain l D) (hp : IsC2BoundaryPoint D p) :
    Tendsto (fun z ↦ Real.sqrt (spanMetric D z) / (1 / Metric.infDist z (frontier D)))
      (𝓝[D] p) (𝓝 (1 / 2)) :=
  (hD.tendsto_sqrt_spanMetric_mul_infDist_frontier hp).congr fun z ↦ by
    rw [one_div, div_inv_eq_mul]

/-- Quotient form of `tendsto_sqrt_spanMetric_mul_infDist_frontier`: the ratio of
`Real.sqrt (spanMetric D z)` to the quasi-hyperbolic density `1 / Metric.infDist z (frontier D)`
tends to `1 / 2` along `𝓝[D] p`. -/
theorem tendsto_sqrt_spanMetric_div_inv_infDist_frontier
    {D : Set ℂ} {p : ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hp : IsC2BoundaryPoint D p) :
    Tendsto (fun z ↦ Real.sqrt (spanMetric D z) / (1 / Metric.infDist z (frontier D)))
      (𝓝[D] p) (𝓝 (1 / 2)) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.tendsto_sqrt_spanMetric_div_inv_infDist_frontier hp

/-! ### 3. Repaired Local Uniform Comparability near $C^2$-Smooth Boundary Points -/

/-- Local uniform comparability of the quadratic span-metric density `spanMetric D` and
`1 / (Metric.infDist z (frontier D)) ^ 2` near a $C^2$-smooth boundary point `p` of an
$l$-connected planar Jordan domain `D`. -/
theorem IsLConnectedJordanDomain.exists_isOpen_uniformlyComparableOn_spanMetric_inv_infDist_sq
    {l : ℕ} {D : Set ℂ} {p : ℂ}
    (hD : IsLConnectedJordanDomain l D) (hp : IsC2BoundaryPoint D p) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
      UniformlyComparableOn (spanMetric D)
        (fun z ↦ 1 / (Metric.infDist z (frontier D)) ^ 2) (U ∩ D) := by
  refine exists_nhds_uniformlyComparableOn_of_tendsto_div (by norm_num : (0 : ℝ) < 1 / 4) ?_
    (hD.tendsto_spanMetric_div_inv_infDist_frontier_sq hp)
  filter_upwards [self_mem_nhdsWithin] with z hzD
  have hd_pos : 0 < Metric.infDist z (frontier D) :=
    infDist_frontier_pos_of_mem_open hD.isOpen ⟨p, hp.mem_frontier⟩ hzD
  positivity

/-- Local uniform comparability of the quadratic span-metric density `spanMetric D` and
`1 / (Metric.infDist z (frontier D)) ^ 2` near a $C^2$-smooth boundary point `p` of a finitely
connected planar Jordan domain `D`. -/
theorem exists_isOpen_uniformlyComparableOn_spanMetric_inv_infDist_sq
    {D : Set ℂ} {p : ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hp : IsC2BoundaryPoint D p) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
      UniformlyComparableOn (spanMetric D)
        (fun z ↦ 1 / (Metric.infDist z (frontier D)) ^ 2) (U ∩ D) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.exists_isOpen_uniformlyComparableOn_spanMetric_inv_infDist_sq hp

/-- Local uniform comparability of the span length density `Real.sqrt (spanMetric D ·)` and the
quasi-hyperbolic density `1 / Metric.infDist · (frontier D)` near a $C^2$-smooth boundary point `p`
of an $l$-connected planar Jordan domain `D`. -/
theorem IsLConnectedJordanDomain.exists_isOpen_uniformlyComparableOn_sqrt_spanMetric_inv_infDist
    {l : ℕ} {D : Set ℂ} {p : ℂ}
    (hD : IsLConnectedJordanDomain l D) (hp : IsC2BoundaryPoint D p) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
      UniformlyComparableOn (fun z ↦ Real.sqrt (spanMetric D z))
        (fun z ↦ 1 / Metric.infDist z (frontier D)) (U ∩ D) := by
  refine exists_nhds_uniformlyComparableOn_of_tendsto_div (by norm_num : (0 : ℝ) < 1 / 2) ?_
    (hD.tendsto_sqrt_spanMetric_div_inv_infDist_frontier hp)
  filter_upwards [self_mem_nhdsWithin] with z hzD
  have hd_pos : 0 < Metric.infDist z (frontier D) :=
    infDist_frontier_pos_of_mem_open hD.isOpen ⟨p, hp.mem_frontier⟩ hzD
  positivity

/-- Local uniform comparability of the span length density `Real.sqrt (spanMetric D ·)` and the
quasi-hyperbolic density `1 / Metric.infDist · (frontier D)` near a $C^2$-smooth boundary point `p`
of a finitely connected planar Jordan domain `D`. -/
theorem exists_isOpen_uniformlyComparableOn_sqrt_spanMetric_inv_infDist
    {D : Set ℂ} {p : ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hp : IsC2BoundaryPoint D p) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
      UniformlyComparableOn (fun z ↦ Real.sqrt (spanMetric D z))
        (fun z ↦ 1 / Metric.infDist z (frontier D)) (U ∩ D) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.exists_isOpen_uniformlyComparableOn_sqrt_spanMetric_inv_infDist hp

/-! ### 4. Global Uniform Comparability on Bounded $C^2$-Smooth Domains -/

private lemma uniformlyComparableOn_trans {f g h : ℂ → ℝ} {S : Set ℂ}
    (hfg : UniformlyComparableOn f g S) (hgh : UniformlyComparableOn g h S) :
    UniformlyComparableOn f h S := by
  obtain ⟨C₁, hC₁, hS₁⟩ := uniformlyComparableOn_def f g S |>.mp hfg
  obtain ⟨C₂, hC₂, hS₂⟩ := uniformlyComparableOn_def g h S |>.mp hgh
  have h12 : 1 < C₁ * C₂ := by nlinarith
  refine (uniformlyComparableOn_def f h S).mpr ⟨C₁ * C₂, h12, ?_⟩
  intro z hz
  obtain ⟨hf_pos, _, hfg_le, hgf_le⟩ := hS₁ z hz
  obtain ⟨_, hh_pos, hgh_le, hhg_le⟩ := hS₂ z hz
  refine ⟨hf_pos, hh_pos, ?_, ?_⟩
  · calc f z ≤ C₁ * g z := hfg_le
      _ ≤ C₁ * (C₂ * h z) := mul_le_mul_of_nonneg_left hgh_le (zero_lt_one.trans hC₁).le
      _ = (C₁ * C₂) * h z := (mul_assoc _ _ _).symm
  · calc h z ≤ C₂ * g z := hhg_le
      _ ≤ C₂ * (C₁ * f z) := mul_le_mul_of_nonneg_left hgf_le (zero_lt_one.trans hC₂).le
      _ = (C₁ * C₂) * f z := by ring

private lemma uniformlyComparableOn_sq {f g : ℂ → ℝ} {S : Set ℂ}
    (hfg : UniformlyComparableOn f g S) :
    UniformlyComparableOn (fun z ↦ (f z) ^ 2) (fun z ↦ (g z) ^ 2) S := by
  obtain ⟨C, hC, hS⟩ := uniformlyComparableOn_def f g S |>.mp hfg
  have hC2 : 1 < C ^ 2 := by nlinarith
  refine (uniformlyComparableOn_def _ _ S).mpr ⟨C ^ 2, hC2, fun z hz ↦ ?_⟩
  obtain ⟨hf_pos, hg_pos, hfg_le, hgf_le⟩ := hS z hz
  refine ⟨sq_pos_of_pos hf_pos, sq_pos_of_pos hg_pos, ?_, ?_⟩
  · calc (f z) ^ 2 ≤ (C * g z) ^ 2 := pow_le_pow_left₀ hf_pos.le hfg_le 2
      _ = C ^ 2 * (g z) ^ 2 := mul_pow C (g z) 2
  · calc (g z) ^ 2 ≤ (C * f z) ^ 2 := pow_le_pow_left₀ hg_pos.le hgf_le 2
      _ = C ^ 2 * (f z) ^ 2 := mul_pow C (f z) 2

private lemma uniformlyComparableOn_sqrt {f g : ℂ → ℝ} {S : Set ℂ}
    (hfg : UniformlyComparableOn f g S) :
    UniformlyComparableOn (fun z ↦ Real.sqrt (f z)) (fun z ↦ Real.sqrt (g z)) S := by
  obtain ⟨C, hC, hS⟩ := uniformlyComparableOn_def f g S |>.mp hfg
  have hsqrtC : 1 < Real.sqrt C := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hC
  refine (uniformlyComparableOn_def _ _ S).mpr ⟨Real.sqrt C, hsqrtC, fun z hz ↦ ?_⟩
  obtain ⟨hf_pos, hg_pos, hfg_le, hgf_le⟩ := hS z hz
  refine ⟨Real.sqrt_pos.mpr hf_pos, Real.sqrt_pos.mpr hg_pos, ?_, ?_⟩
  · calc Real.sqrt (f z) ≤ Real.sqrt (C * g z) := Real.sqrt_le_sqrt hfg_le
      _ = Real.sqrt C * Real.sqrt (g z) := Real.sqrt_mul (zero_lt_one.trans hC).le (g z)
  · calc Real.sqrt (g z) ≤ Real.sqrt (C * f z) := Real.sqrt_le_sqrt hgf_le
      _ = Real.sqrt C * Real.sqrt (f z) := Real.sqrt_mul (zero_lt_one.trans hC).le (f z)

private lemma uniformlyComparableOn_congr {f₁ f₂ g₁ g₂ : ℂ → ℝ} {S : Set ℂ}
    (hf : EqOn f₁ f₂ S) (hg : EqOn g₁ g₂ S) (h : UniformlyComparableOn f₁ g₁ S) :
    UniformlyComparableOn f₂ g₂ S := by
  obtain ⟨C, hC, hS⟩ := uniformlyComparableOn_def f₁ g₁ S |>.mp h
  refine (uniformlyComparableOn_def f₂ g₂ S).mpr ⟨C, hC, fun z hz ↦ ?_⟩
  rw [← hf hz, ← hg hz]
  exact hS z hz

private lemma uniformlyComparableOn_union {f g : ℂ → ℝ} {S₁ S₂ : Set ℂ}
    (h₁ : UniformlyComparableOn f g S₁) (h₂ : UniformlyComparableOn f g S₂) :
    UniformlyComparableOn f g (S₁ ∪ S₂) := by
  obtain ⟨C₁, hC₁, hS₁⟩ := uniformlyComparableOn_def f g S₁ |>.mp h₁
  obtain ⟨C₂, hC₂, hS₂⟩ := uniformlyComparableOn_def f g S₂ |>.mp h₂
  refine (uniformlyComparableOn_def f g (S₁ ∪ S₂)).mpr
    ⟨max C₁ C₂, hC₁.trans_le (le_max_left C₁ C₂), ?_⟩
  rintro z (hz₁ | hz₂)
  · obtain ⟨hf, hg, hle₁, hle₂⟩ := hS₁ z hz₁
    exact ⟨hf, hg, hle₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg.le),
      hle₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hf.le)⟩
  · obtain ⟨hf, hg, hle₁, hle₂⟩ := hS₂ z hz₂
    exact ⟨hf, hg, hle₁.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg.le),
      hle₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hf.le)⟩

private lemma uniformlyComparableOn_biUnion_finset {ι : Type*}
    {f g : ℂ → ℝ} (s : Finset ι) (T : ι → Set ℂ)
    (h : ∀ i ∈ s, UniformlyComparableOn f g (T i)) :
    UniformlyComparableOn f g (⋃ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact (uniformlyComparableOn_def f g ∅).mpr ⟨2, one_lt_two, fun _ hz ↦ False.elim hz⟩
  | @insert a s' _ ih =>
      rw [Finset.set_biUnion_insert]
      exact uniformlyComparableOn_union (h a (Finset.mem_insert_self a s'))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma uniformlyComparableOn_of_isCompact {f g : ℂ → ℝ} {K : Set ℂ}
    (hK : IsCompact K) (hf_cont : ContinuousOn f K) (hg_cont : ContinuousOn g K)
    (hf_pos : ∀ z ∈ K, 0 < f z) (hg_pos : ∀ z ∈ K, 0 < g z) :
    UniformlyComparableOn f g K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact (uniformlyComparableOn_def f g ∅).mpr ⟨2, one_lt_two, fun _ hz ↦ False.elim hz⟩
  have hdiv₁ : ContinuousOn (fun z ↦ f z / g z) K :=
    hf_cont.div hg_cont fun z hz ↦ (hg_pos z hz).ne'
  have hdiv₂ : ContinuousOn (fun z ↦ g z / f z) K :=
    hg_cont.div hf_cont fun z hz ↦ (hf_pos z hz).ne'
  obtain ⟨z₁, hz₁, hmax₁⟩ := hK.exists_isMaxOn hKne hdiv₁
  obtain ⟨z₂, hz₂, hmax₂⟩ := hK.exists_isMaxOn hKne hdiv₂
  let C : ℝ := max 2 (max (f z₁ / g z₁) (g z₂ / f z₂))
  refine uniformlyComparableOn_iff_div_le.mpr
    ⟨C, one_lt_two.trans_le (le_max_left _ _), fun z hz ↦ ?_⟩
  exact ⟨hf_pos z hz, hg_pos z hz,
    (hmax₁ hz).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hmax₂ hz).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

private lemma isC2SmoothDomain_proper_and_frontier_nonempty {D : Set ℂ} (hD : IsC2SmoothDomain D) :
    D ≠ Set.univ ∧ Dᶜ.Nonempty ∧ (frontier D).Nonempty := by
  obtain ⟨hDo, hDc, hDb, _⟩ := isC2SmoothDomain_iff.mp hD
  obtain ⟨z₀, hz₀⟩ := hDc.nonempty
  obtain ⟨R, hDR⟩ := hDb.subset_closedBall z₀
  have h0R : 0 ≤ R := (norm_nonneg (z₀ - z₀)).trans (mem_closedBall_iff_norm.mp (hDR hz₀))
  have hnot : z₀ + ((R + 1 : ℝ) : ℂ) ∉ D := fun hmem ↦ by
    have hle := mem_closedBall_iff_norm.mp (hDR hmem)
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hle
    linarith
  have hD_ne : D ≠ Set.univ := fun huniv ↦ hnot (huniv ▸ Set.mem_univ _)
  have hDc_ne : Dᶜ.Nonempty := Set.nonempty_compl.mpr hD_ne
  refine ⟨hD_ne, hDc_ne, ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, frontier_eq_empty_iff] at hemp
  exact hD_ne (hemp.resolve_left hDc.nonempty.ne_empty)

private lemma exists_caratheodory_kobayashi_sandwich {D : Set ℂ} (hD : IsC2SmoothDomain D) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ z ∈ D,
      0 < Metric.infDist z (frontier D) ∧
        c₀ * (1 / Metric.infDist z (frontier D)) ≤ Complex.caratheodoryReiffenOn D z 1 ∧
        Complex.caratheodoryReiffenOn D z 1 ≤ Complex.kobayashiMetric D z 1 ∧
        Complex.kobayashiMetric D z 1 ≤ 1 / Metric.infDist z (frontier D) := by
  obtain ⟨hDo, _, hDb, _⟩ := isC2SmoothDomain_iff.mp hD
  obtain ⟨hD_ne, hDc_ne, hfr_ne⟩ := isC2SmoothDomain_proper_and_frontier_nonempty hD
  obtain ⟨ρ₀, hρ₀, hext⟩ := hD.exists_uniform_exterior_ball
  let c₀ : ℝ := ρ₀ / (Metric.diam (closure D) + 2 * ρ₀)
  have hdiam_nn : 0 ≤ Metric.diam (closure D) := Metric.diam_nonneg
  have hc₀_pos : 0 < c₀ := div_pos hρ₀ (by positivity)
  refine ⟨c₀, hc₀_pos, fun z hz ↦ ?_⟩
  set d : ℝ := Metric.infDist z (frontier D)
  have hd_pos : 0 < d := infDist_frontier_pos_of_mem_open hDo hfr_ne hz
  have hck : Complex.caratheodoryReiffenOn D z 1 ≤ Complex.kobayashiMetric D z 1 :=
    caratheodoryReiffenOn_le_kobayashiMetric hDo hz
  have hkd : Complex.kobayashiMetric D z 1 ≤ 1 / d := by
    have hk := kobayashiMetric_le_inv_infDist hDo hDc_ne hz
    rwa [← infDist_frontier_eq_infDist_compl hDo hD_ne hz, ← one_div] at hk
  refine ⟨hd_pos, ?_, hck, hkd⟩
  obtain ⟨c, hdisj, hzc_norm⟩ := hext z hz
  have hwc_gt : ∀ w ∈ D, ρ₀ < ‖w - c‖ := by
    intro w hw
    have hw_not_ball : w ∉ Metric.ball c ρ₀ := Set.disjoint_left.mp hdisj hw
    have hw_ge : ρ₀ ≤ ‖w - c‖ := not_lt.mp (mem_ball_iff_norm.not.mp hw_not_ball)
    refine lt_of_le_of_ne hw_ge fun heq ↦ ?_
    obtain ⟨ε, hε, hball_w⟩ := Metric.isOpen_iff.mp hDo w hw
    let t : ℝ := min (ε / (2 * ρ₀)) (1 / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
    have ht_lt1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    let y : ℂ := c + (1 - t) • (w - c)
    have hyD : y ∈ D := hball_w (Metric.mem_ball.mpr (by
      rw [dist_eq_norm, show y - w = (-t) • (w - c) by dsimp only [y]; module,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, ← heq]
      have htle : t * ρ₀ ≤ ε / (2 * ρ₀) * ρ₀ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hρ₀.le
      have hsimp : ε / (2 * ρ₀) * ρ₀ = ε / 2 := by field_simp [hρ₀.ne']
      linarith))
    have hyB : y ∈ Metric.ball c ρ₀ := Metric.mem_ball.mpr (by
      rw [dist_eq_norm, show y - c = (1 - t) • (w - c) by dsimp only [y]; module,
        norm_smul, Real.norm_of_nonneg (by linarith), ← heq]
      nlinarith)
    exact Set.disjoint_left.mp hdisj hyD hyB
  let g : ℂ → ℂ := fun w ↦ (ρ₀ : ℂ) * (w - c)⁻¹
  have hg_diff : DifferentiableOn ℂ g D := fun w hw ↦ by
    have hwc_ne : w - c ≠ 0 := norm_ne_zero_iff.mp (hρ₀.trans (hwc_gt w hw)).ne'
    exact ((differentiableAt_const (ρ₀ : ℂ)).mul
      ((differentiableAt_id.sub (differentiableAt_const c)).inv hwc_ne)).differentiableWithinAt
  have hg_maps : MapsTo g D (Metric.ball (0 : ℂ) 1) := fun w hw ↦ by
    have hgt := hwc_gt w hw
    rw [mem_ball_zero_iff]
    dsimp only [g]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ₀.le, ← div_eq_mul_inv]
    exact (div_lt_one (hρ₀.trans hgt)).mpr hgt
  have hzc_ne : z - c ≠ 0 := norm_ne_zero_iff.mp (hρ₀.trans (hwc_gt z hz)).ne'
  have hdg_z : deriv g z = (ρ₀ : ℂ) * (-1 / (z - c) ^ 2) := by
    have hd_inv : HasDerivAt (fun w : ℂ ↦ (w - c)⁻¹) (-1 / (z - c) ^ 2) z :=
      ((hasDerivAt_id z).sub_const c).inv hzc_ne
    exact (hd_inv.const_mul (ρ₀ : ℂ)).deriv
  have hnorm_dg : ‖deriv g z‖ = ρ₀ / (d + ρ₀) ^ 2 := by
    rw [hdg_z, norm_mul, norm_div, norm_neg, norm_one, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hρ₀.le, hzc_norm, mul_one_div]
  have hnorm_gz : ‖g z‖ = ρ₀ / (d + ρ₀) := by
    dsimp only [g]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ₀.le, hzc_norm,
      div_eq_mul_inv]
  have hdρ_pos : 0 < d + ρ₀ := by positivity
  have hval : ‖fderiv ℂ g z 1‖ / (1 - ‖g z‖ ^ 2) = ρ₀ / (d * (d + 2 * ρ₀)) := by
    change ‖deriv g z‖ / (1 - ‖g z‖ ^ 2) = ρ₀ / (d * (d + 2 * ρ₀))
    rw [hnorm_dg, hnorm_gz]
    have h1 : 1 - (ρ₀ / (d + ρ₀)) ^ 2 = d * (d + 2 * ρ₀) / (d + ρ₀) ^ 2 := by
      field_simp [hdρ_pos.ne']
      ring
    rw [h1, div_div_div_cancel_right₀ (pow_ne_zero 2 hdρ_pos.ne')]
  have hd_le_diam : d ≤ Metric.diam (closure D) := by
    obtain ⟨q, hq⟩ := hfr_ne
    exact (Metric.infDist_le_dist_of_mem hq).trans
      (Metric.dist_le_diam_of_mem hDb.closure (subset_closure hz) (frontier_subset_closure hq))
  have hlow : c₀ * (1 / d) ≤ ρ₀ / (d * (d + 2 * ρ₀)) := by
    dsimp only [c₀]
    rw [mul_one_div, div_div]
    refine div_le_div_of_nonneg_left hρ₀.le (by positivity) ?_
    nlinarith
  exact hlow.trans (hval ▸
    Complex.norm_fderiv_div_one_sub_norm_sq_le_caratheodoryReiffenOn hDo hz 1 hg_diff hg_maps)

/-- Global uniform comparability between the infinitesimal Carathéodory–Reiffen metric
`Complex.caratheodoryReiffenOn D · 1` and the quasi-hyperbolic density
`1 / Metric.infDist · (frontier D)` on any bounded $C^2$-smooth planar domain `D`. -/
theorem uniformlyComparableOn_caratheodoryReiffenOn_inv_infDist {D : Set ℂ}
    (hD : IsC2SmoothDomain D) :
    UniformlyComparableOn (fun z ↦ Complex.caratheodoryReiffenOn D z 1)
      (fun z ↦ 1 / Metric.infDist z (frontier D)) D := by
  obtain ⟨c₀, hc₀, hsand⟩ := exists_caratheodory_kobayashi_sandwich hD
  let C : ℝ := max 2 (1 / c₀)
  refine (uniformlyComparableOn_def _ _ D).mpr
    ⟨C, one_lt_two.trans_le (le_max_left _ _), fun z hz ↦ ?_⟩
  obtain ⟨hd_pos, hlow, hck, hkd⟩ := hsand z hz
  have hinv_pos : 0 < 1 / Metric.infDist z (frontier D) := one_div_pos.mpr hd_pos
  have hc_pos : 0 < Complex.caratheodoryReiffenOn D z 1 := (mul_pos hc₀ hinv_pos).trans_le hlow
  have h1C : 1 ≤ C := (one_lt_two.trans_le (le_max_left _ _)).le
  refine ⟨hc_pos, hinv_pos, ?_, ?_⟩
  · calc Complex.caratheodoryReiffenOn D z 1 ≤ 1 / Metric.infDist z (frontier D) := hck.trans hkd
      _ = 1 * (1 / Metric.infDist z (frontier D)) := (one_mul _).symm
      _ ≤ C * (1 / Metric.infDist z (frontier D)) :=
          mul_le_mul_of_nonneg_right h1C hinv_pos.le
  · have hdiv : 1 / Metric.infDist z (frontier D) ≤
        (1 / c₀) * Complex.caratheodoryReiffenOn D z 1 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
      exact hlow
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hc_pos.le)

/-- Global uniform comparability between the infinitesimal Kobayashi–Royden metric
`Complex.kobayashiMetric D · 1` and the quasi-hyperbolic density
`1 / Metric.infDist · (frontier D)` on any bounded $C^2$-smooth planar domain `D`. -/
theorem uniformlyComparableOn_kobayashiMetric_inv_infDist {D : Set ℂ}
    (hD : IsC2SmoothDomain D) :
    UniformlyComparableOn (fun z ↦ Complex.kobayashiMetric D z 1)
      (fun z ↦ 1 / Metric.infDist z (frontier D)) D := by
  obtain ⟨c₀, hc₀, hsand⟩ := exists_caratheodory_kobayashi_sandwich hD
  let C : ℝ := max 2 (1 / c₀)
  refine (uniformlyComparableOn_def _ _ D).mpr
    ⟨C, one_lt_two.trans_le (le_max_left _ _), fun z hz ↦ ?_⟩
  obtain ⟨hd_pos, hlow, hck, hkd⟩ := hsand z hz
  have hinv_pos : 0 < 1 / Metric.infDist z (frontier D) := one_div_pos.mpr hd_pos
  have hk_pos : 0 < Complex.kobayashiMetric D z 1 :=
    ((mul_pos hc₀ hinv_pos).trans_le hlow).trans_le hck
  have h1C : 1 ≤ C := (one_lt_two.trans_le (le_max_left _ _)).le
  refine ⟨hk_pos, hinv_pos, ?_, ?_⟩
  · calc Complex.kobayashiMetric D z 1 ≤ 1 / Metric.infDist z (frontier D) := hkd
      _ = 1 * (1 / Metric.infDist z (frontier D)) := (one_mul _).symm
      _ ≤ C * (1 / Metric.infDist z (frontier D)) :=
          mul_le_mul_of_nonneg_right h1C hinv_pos.le
  · have hdiv : 1 / Metric.infDist z (frontier D) ≤
        (1 / c₀) * Complex.kobayashiMetric D z 1 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hc₀, mul_comm]
      exact hlow.trans hck
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hk_pos.le)

/-- Global uniform comparability between `Complex.caratheodoryReiffenOn D · 1` and
`Complex.kobayashiMetric D · 1` on any bounded $C^2$-smooth planar domain `D`. -/
theorem uniformlyComparableOn_caratheodoryReiffenOn_kobayashiMetric {D : Set ℂ}
    (hD : IsC2SmoothDomain D) :
    UniformlyComparableOn (fun z ↦ Complex.caratheodoryReiffenOn D z 1)
      (fun z ↦ Complex.kobayashiMetric D z 1) D :=
  uniformlyComparableOn_trans (uniformlyComparableOn_caratheodoryReiffenOn_inv_infDist hD)
    (uniformlyComparableOn_kobayashiMetric_inv_infDist hD).symm

/-- Global uniform comparability of `spanMetric D` and `1 / (Metric.infDist · (frontier D)) ^ 2`
everywhere on a finitely connected bounded $C^2$-smooth Jordan domain `D`. -/
theorem uniformlyComparableOn_spanMetric_inv_infDist_sq {D : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hsmooth : IsC2SmoothDomain D) :
    UniformlyComparableOn (spanMetric D)
      (fun z ↦ 1 / (Metric.infDist z (frontier D)) ^ 2) D := by
  classical
  have hDo : IsOpen D := hD.isOpen
  have hDb : Bornology.IsBounded D := hD.isBounded
  have hfr_ne : (frontier D).Nonempty := hD.frontier_nonempty
  have hC2 : ∀ p ∈ frontier D, IsC2BoundaryPoint D p := (isC2SmoothDomain_iff.mp hsmooth).2.2.2
  have hloc : ∀ p ∈ frontier D, ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
      UniformlyComparableOn (spanMetric D)
        (fun z ↦ 1 / (Metric.infDist z (frontier D)) ^ 2) (U ∩ D) :=
    fun p hp ↦ exists_isOpen_uniformlyComparableOn_spanMetric_inv_infDist_sq hD (hC2 p hp)
  choose U_p hUo hpU hU_comp using hloc
  have hfr_cpt : IsCompact (frontier D) :=
    hDb.isCompact_closure.inter_right isOpen_interior.isClosed_compl
  obtain ⟨s, hs_cov⟩ := hfr_cpt.elim_nhds_subcover' (fun p hp ↦ U_p p hp)
    fun p hp ↦ (hUo p hp).mem_nhds (hpU p hp)
  let W : Set ℂ := ⋃ p ∈ s, U_p p.1 p.2
  have hWo : IsOpen W := isOpen_biUnion fun p _ ↦ hUo p.1 p.2
  have hcomp_WD : UniformlyComparableOn (spanMetric D)
      (fun z ↦ 1 / (Metric.infDist z (frontier D)) ^ 2) (W ∩ D) := by
    have heq : W ∩ D = ⋃ p ∈ s, (U_p p.1 p.2 ∩ D) := by
      ext z
      simp only [W, mem_inter_iff, mem_iUnion]
      exact ⟨fun ⟨⟨p, hp, hzU⟩, hzD⟩ ↦ ⟨p, hp, hzU, hzD⟩,
        fun ⟨p, hp, hzU, hzD⟩ ↦ ⟨⟨p, hp, hzU⟩, hzD⟩⟩
    rw [heq]
    exact uniformlyComparableOn_biUnion_finset s (fun p ↦ U_p p.1 p.2 ∩ D)
      fun p _ ↦ hU_comp p.1 p.2
  let K : Set ℂ := closure D \ W
  have hK_cpt : IsCompact K := hDb.isCompact_closure.inter_right hWo.isClosed_compl
  have hK_sub_D : K ⊆ D := by
    intro z ⟨hz_cl, hz_notW⟩
    rcases (closure_eq_interior_union_frontier D ▸ hz_cl) with hz_int | hz_fr
    · exact interior_subset hz_int
    · exact False.elim (hz_notW (hs_cov hz_fr))
  have hs_cont : ContinuousOn (spanMetric D) K :=
    (contDiffOn_spanMetric hDo (n := 1)).continuousOn.mono hK_sub_D
  have hs_pos : ∀ z ∈ K, 0 < spanMetric D z :=
    fun z hz ↦ spanMetric_pos_of_isBounded hDo hDb (hK_sub_D hz)
  have hd_pos_K : ∀ z ∈ K, 0 < Metric.infDist z (frontier D) :=
    fun z hz ↦ infDist_frontier_pos_of_mem_open hDo hfr_ne (hK_sub_D hz)
  have hg_cont : ContinuousOn (fun z ↦ 1 / (Metric.infDist z (frontier D)) ^ 2) K :=
    continuousOn_const.div (((Metric.continuous_infDist_pt (frontier D)).pow 2).continuousOn)
      fun z hz ↦ pow_ne_zero 2 (hd_pos_K z hz).ne'
  have hg_pos : ∀ z ∈ K, 0 < 1 / (Metric.infDist z (frontier D)) ^ 2 := fun z hz ↦ by
    have := hd_pos_K z hz
    positivity
  have hcomp_K : UniformlyComparableOn (spanMetric D)
      (fun z ↦ 1 / (Metric.infDist z (frontier D)) ^ 2) K :=
    uniformlyComparableOn_of_isCompact hK_cpt hs_cont hg_cont hs_pos hg_pos
  have hD_sub : D ⊆ (W ∩ D) ∪ K := fun z hz ↦ by
    by_cases hzW : z ∈ W
    · exact Or.inl ⟨hzW, hz⟩
    · exact Or.inr ⟨subset_closure hz, hzW⟩
  exact (uniformlyComparableOn_union hcomp_WD hcomp_K).mono hD_sub

/-- Global uniform comparability of the span length density `Real.sqrt (spanMetric D ·)` and the
quasi-hyperbolic density `1 / Metric.infDist · (frontier D)` everywhere on a finitely connected
bounded $C^2$-smooth Jordan domain `D`. -/
theorem uniformlyComparableOn_sqrt_spanMetric_inv_infDist {D : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hsmooth : IsC2SmoothDomain D) :
    UniformlyComparableOn (fun z ↦ Real.sqrt (spanMetric D z))
      (fun z ↦ 1 / Metric.infDist z (frontier D)) D := by
  refine uniformlyComparableOn_congr (fun _ _ ↦ rfl) (fun z hz ↦ ?_)
    (uniformlyComparableOn_sqrt (uniformlyComparableOn_spanMetric_inv_infDist_sq hD hsmooth))
  have hd_pos : 0 < Metric.infDist z (frontier D) :=
    infDist_frontier_pos_of_mem_open hD.isOpen hD.frontier_nonempty hz
  change Real.sqrt (1 / (Metric.infDist z (frontier D)) ^ 2) =
    1 / Metric.infDist z (frontier D)
  rw [← one_div_pow, Real.sqrt_sq (one_div_pos.mpr hd_pos).le]

/-- Global uniform comparability of the span length density `Real.sqrt (spanMetric D ·)` and the
infinitesimal Carathéodory–Reiffen metric `Complex.caratheodoryReiffenOn D · 1` on a finitely
connected bounded $C^2$-smooth Jordan domain `D`. -/
theorem uniformlyComparableOn_sqrt_spanMetric_caratheodoryReiffenOn {D : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hsmooth : IsC2SmoothDomain D) :
    UniformlyComparableOn (fun z ↦ Real.sqrt (spanMetric D z))
      (fun z ↦ Complex.caratheodoryReiffenOn D z 1) D :=
  uniformlyComparableOn_trans (uniformlyComparableOn_sqrt_spanMetric_inv_infDist hD hsmooth)
    (uniformlyComparableOn_caratheodoryReiffenOn_inv_infDist hsmooth).symm

/-- Global uniform comparability of the quadratic span-metric density `spanMetric D` and the
squared Carathéodory–Reiffen metric `(Complex.caratheodoryReiffenOn D · 1) ^ 2` on a finitely
connected bounded $C^2$-smooth Jordan domain `D`. -/
theorem uniformlyComparableOn_spanMetric_caratheodoryReiffenOn_sq {D : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hsmooth : IsC2SmoothDomain D) :
    UniformlyComparableOn (spanMetric D)
      (fun z ↦ (Complex.caratheodoryReiffenOn D z 1) ^ 2) D :=
  uniformlyComparableOn_congr
    (fun z _ ↦ Real.sq_sqrt (spanMetric_nonneg D z))
    (fun _ _ ↦ rfl)
    (uniformlyComparableOn_sq
      (uniformlyComparableOn_sqrt_spanMetric_caratheodoryReiffenOn hD hsmooth))

/-- Global uniform comparability of the span length density `Real.sqrt (spanMetric D ·)` and the
infinitesimal Kobayashi–Royden metric `Complex.kobayashiMetric D · 1` on a finitely connected
bounded $C^2$-smooth Jordan domain `D`. -/
theorem uniformlyComparableOn_sqrt_spanMetric_kobayashiMetric {D : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hsmooth : IsC2SmoothDomain D) :
    UniformlyComparableOn (fun z ↦ Real.sqrt (spanMetric D z))
      (fun z ↦ Complex.kobayashiMetric D z 1) D :=
  uniformlyComparableOn_trans (uniformlyComparableOn_sqrt_spanMetric_inv_infDist hD hsmooth)
    (uniformlyComparableOn_kobayashiMetric_inv_infDist hsmooth).symm

/-- Global uniform comparability of the quadratic span-metric density `spanMetric D` and the
squared Kobayashi–Royden metric `(Complex.kobayashiMetric D · 1) ^ 2` on a finitely connected
bounded $C^2$-smooth Jordan domain `D`. -/
theorem uniformlyComparableOn_spanMetric_kobayashiMetric_sq {D : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) (hsmooth : IsC2SmoothDomain D) :
    UniformlyComparableOn (spanMetric D) (fun z ↦ (Complex.kobayashiMetric D z 1) ^ 2) D :=
  uniformlyComparableOn_congr
    (fun z _ ↦ Real.sq_sqrt (spanMetric_nonneg D z))
    (fun _ _ ↦ rfl)
    (uniformlyComparableOn_sq
      (uniformlyComparableOn_sqrt_spanMetric_kobayashiMetric hD hsmooth))

end Papers.arxiv_2011_15022
