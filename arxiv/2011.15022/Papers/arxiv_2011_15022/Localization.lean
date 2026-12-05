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

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Papers.arxiv_2011_15022.JordanDomains
public import Papers.arxiv_2011_15022.SpanMetric

import Mathlib.Topology.Order.Basic
import Papers.arxiv_2011_15022.SpanMetricModels
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Localization of the Span Metric near Boundary Points of Jordan Domains

This module formalizes under standard Lean axioms the boundary localization principle for the
span metric on $l$-connected and finitely connected bounded planar Jordan domains from Amar Deep
Sarkar, *Boundary behaviour of the Span metric and its higher-order curvatures*
(`arXiv:2011.15022v1`):

1. **Exact span metric on upper half-disks**: closed-form evaluation of `spanMetric` on
   $B(0, r) \cap \mathbb{H}$ via conformal pullback along `halfDiskToUpperHalfPlane`, explicit
   ratio identities against $s_{\mathbb{H}}$, and convergence of the half-disk-to-half-plane span
   metric ratio to $1$ as $z \to 0$ in $\mathbb{H}$.
2. **Upper half-plane $l$-connected localization**: monotonicity squeezing of
   $s_{B(0, r) \cap H}(z) / s_H(z)$ for open domains $H \subseteq \mathbb{H}$ agreeing with
   $\mathbb{H}$ near $0$, and existence of a local simply connected half-disk neighborhood on any
   `IsUpperHalfPlaneLConnectedDomain` along which the span metric ratio tends to $1$ at $0$.
3. **Boundary localization on planar Jordan domains**: transfer via
   `exists_localizationHomeomorphism` to arbitrary boundary points $p \in \partial D$ of an
   $l$-connected or finitely connected bounded Jordan domain $D$, yielding arbitrarily small open
   neighborhoods $U \ni p$ with $U \cap D$ connected and simply connected and
   $\lim_{D \ni z \to p} s_{U \cap D}(z) / s_D(z) = 1$, together with the monotonicity corollary
   for every open neighborhood $V \ni p$.

## Main declarations

* `spanMetric_upperHalfPlane_pos`, `spanMetric_ball_inter_upperHalfPlaneSet`,
  `spanMetric_upperHalfPlane_div_ball_inter_upperHalfPlaneSet`,
  `spanMetric_ball_inter_upperHalfPlaneSet_div_upperHalfPlane`,
  `tendsto_spanMetric_halfDisk_div_upperHalfPlane`,
  `tendsto_spanMetric_upperHalfPlane_div_halfDisk`.
* `tendsto_spanMetric_ball_inter_div_of_upperHalfPlane`,
  `IsUpperHalfPlaneLConnectedDomain.exists_ball_isSimplyConnected_tendsto_spanMetric_div`.
* `IsLConnectedJordanDomain.exists_isOpen_subset_isSimplyConnected_tendsto_spanMetric_div`,
  `IsLConnectedJordanDomain.exists_isSimplyConnected_tendsto_spanMetric_div`,
  `IsLConnectedJordanDomain.tendsto_spanMetric_inter_div_of_isOpen`,
  `IsLConnectedJordanDomain.tendsto_spanMetric_div_inter_of_isOpen`.
* `IsFinitelyConnectedJordanDomain.exists_isOpen_subset_isSimplyConnected_tendsto_spanMetric_div`,
  `IsFinitelyConnectedJordanDomain.exists_isSimplyConnected_tendsto_spanMetric_div`,
  `IsFinitelyConnectedJordanDomain.tendsto_spanMetric_inter_div_of_isOpen`,
  `IsFinitelyConnectedJordanDomain.tendsto_spanMetric_div_inter_of_isOpen`.

## Source correspondence

* Proposition 3.2 (,
  `main.tex`, lines 432–437 and 492–516):
  `IsLConnectedJordanDomain.exists_isOpen_subset_isSimplyConnected_tendsto_spanMetric_div`,
  `IsLConnectedJordanDomain.exists_isSimplyConnected_tendsto_spanMetric_div`,
  `IsFinitelyConnectedJordanDomain.exists_isOpen_subset_isSimplyConnected_tendsto_spanMetric_div`,
  `IsFinitelyConnectedJordanDomain.exists_isSimplyConnected_tendsto_spanMetric_div`,
  `IsFinitelyConnectedJordanDomain.tendsto_spanMetric_inter_div_of_isOpen`.
* Lemma 3.3 (,
  `main.tex`, lines 440–490):
  `spanMetric_ball_inter_upperHalfPlaneSet`,
  `spanMetric_upperHalfPlane_div_ball_inter_upperHalfPlaneSet`,
  `tendsto_spanMetric_halfDisk_div_upperHalfPlane`,
  `tendsto_spanMetric_ball_inter_div_of_upperHalfPlane`,
  `IsUpperHalfPlaneLConnectedDomain.exists_ball_isSimplyConnected_tendsto_spanMetric_div`.

## Formalization Notes

In `main.tex` lines 452, 469, 473, 478, and 510
(`arXiv:2011.15022v1`), the display formulas write linear hyperbolic length densities
$\lambda_{\mathbb{H}}(z) = 1 / \mathrm{Im}(z)$ and
$\lambda_{U \cap D}(z) = |r + z||r - z| / (\mathrm{Im}(z)(r^2 - |z|^2))$ directly equated to the
quadratic span-metric densities $s_{\mathbb{H}}(z)$ and $s_{U \cap D}(z)$, and write $|f'(z)|$ in
place of $|f'(z)|^2$ in the conformal pullback ratio. Under the paper's definition
$s_D(z) = \pi \tilde{K}_D(z, z)$ (for which $s_{\mathbb{D}}(z) = 1 / (1 - |z|^2)^2$), the exact
quadratic densities are $s_{\mathbb{H}}(z) = 1 / (4 (\mathrm{Im}\, z)^2)$ and
$s_{B(0, r) \cap \mathbb{H}}(z) = (|r + z||r - z| / (2\,\mathrm{Im}(z)(r^2 - |z|^2)))^2$, and the
conformal pullback factor is $|f'(z)|^2$; all boundary ratio limits remain equal to $1$.
-/

public section

open Filter Metric Set Topology
open scoped OnePoint

namespace Papers.arxiv_2011_15022

/-! ### 1. Exact Span Metric and Asymptotic Ratio on Upper Half-Disks -/

private lemma add_ne_zero_of_mem_ball {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    (r : ℂ) + z ≠ 0 := fun heq ↦ lt_irrefl r (by
  have hz_eq : z = -(r : ℂ) := eq_neg_of_add_eq_zero_right heq
  rwa [hz_eq, mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le] at hz)

private lemma sub_ne_zero_of_mem_ball' {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    (r : ℂ) - z ≠ 0 := fun heq ↦ lt_irrefl r (by
  rwa [(sub_eq_zero.mp heq).symm, mem_ball_zero_iff, Complex.norm_real,
    Real.norm_of_nonneg hr.le] at hz)

private lemma sq_sub_norm_sq_pos_of_mem_ball {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) : 0 < r ^ 2 - ‖z‖ ^ 2 := by
  have hlt : ‖z‖ ^ 2 < r ^ 2 := (sq_lt_sq₀ (norm_nonneg z) hr.le).mpr (mem_ball_zero_iff.mp hz)
  linarith

/-- Strict positivity of the span metric on the open upper half-plane $\mathbb{H}$. -/
theorem spanMetric_upperHalfPlane_pos {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 < spanMetric UpperHalfPlane.upperHalfPlaneSet z := by
  have hzim : 0 < z.im := hz
  rw [spanMetric_upperHalfPlane hz]
  positivity

/-- Closed-form formula for the span metric of the upper half-disk $B(0, r) \cap \mathbb{H}$
($r > 0$):
$$s_{B(0, r) \cap \mathbb{H}}(z) =
  \left(\frac{|r + z| \, |r - z|}{2 \, \mathrm{Im}(z) \, (r^2 - |z|^2)}\right)^2.$$ -/
theorem spanMetric_ball_inter_upperHalfPlaneSet {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :
    spanMetric (ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) z =
      (‖(r : ℂ) + z‖ * ‖(r : ℂ) - z‖ / (2 * z.im * (r ^ 2 - ‖z‖ ^ 2))) ^ 2 := by
  have hpull := spanMetric_pullback (isOpen_ball_inter_upperHalfPlaneSet r)
    UpperHalfPlane.isOpen_upperHalfPlaneSet (differentiableOn_halfDiskToUpperHalfPlane hr)
    (bijOn_halfDiskToUpperHalfPlane hr) hz
  rw [← hpull, spanMetric_upperHalfPlane ((bijOn_halfDiskToUpperHalfPlane hr).mapsTo hz),
    im_halfDiskToUpperHalfPlane hr hz, deriv_halfDiskToUpperHalfPlane hr hz]
  have hzim : 0 < z.im := hz.2
  have hsq : 0 < r ^ 2 - ‖z‖ ^ 2 := sq_sub_norm_sq_pos_of_mem_ball hr hz.1
  have hsub_ne : ‖(r : ℂ) - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero_of_mem_ball' hr hz.1)
  have hnorm_deriv : ‖(4 : ℂ) * (r : ℂ) * ((r : ℂ) + z) / ((r : ℂ) - z) ^ 3‖ =
      4 * r * ‖(r : ℂ) + z‖ / ‖(r : ℂ) - z‖ ^ 3 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  rw [hnorm_deriv]
  field_simp [hr.ne', hzim.ne', hsq.ne', hsub_ne]
  ring

/-- Pointwise ratio of $s_{\mathbb{H}}(z)$ to $s_{B(0, r) \cap \mathbb{H}}(z)$ on the upper
half-disk $B(0, r) \cap \mathbb{H}$ ($r > 0$). -/
theorem spanMetric_upperHalfPlane_div_ball_inter_upperHalfPlaneSet {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :
    spanMetric UpperHalfPlane.upperHalfPlaneSet z /
        spanMetric (ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) z =
      ((r ^ 2 - ‖z‖ ^ 2) / (‖(r : ℂ) + z‖ * ‖(r : ℂ) - z‖)) ^ 2 := by
  rw [spanMetric_upperHalfPlane hz.2, spanMetric_ball_inter_upperHalfPlaneSet hr hz]
  have hzim : 0 < z.im := hz.2
  have hsq : 0 < r ^ 2 - ‖z‖ ^ 2 := sq_sub_norm_sq_pos_of_mem_ball hr hz.1
  have hadd_ne : ‖(r : ℂ) + z‖ ≠ 0 := norm_ne_zero_iff.mpr (add_ne_zero_of_mem_ball hr hz.1)
  have hsub_ne : ‖(r : ℂ) - z‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero_of_mem_ball' hr hz.1)
  field_simp [hzim.ne', hsq.ne', hadd_ne, hsub_ne]
  ring

/-- Pointwise ratio of $s_{B(0, r) \cap \mathbb{H}}(z)$ to $s_{\mathbb{H}}(z)$ on the upper
half-disk $B(0, r) \cap \mathbb{H}$ ($r > 0$). -/
theorem spanMetric_ball_inter_upperHalfPlaneSet_div_upperHalfPlane {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :
    spanMetric (ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) z /
        spanMetric UpperHalfPlane.upperHalfPlaneSet z =
      (‖(r : ℂ) + z‖ * ‖(r : ℂ) - z‖ / (r ^ 2 - ‖z‖ ^ 2)) ^ 2 := by
  rw [spanMetric_ball_inter_upperHalfPlaneSet hr hz, spanMetric_upperHalfPlane hz.2]
  have hzim : 0 < z.im := hz.2
  have hsq : 0 < r ^ 2 - ‖z‖ ^ 2 := sq_sub_norm_sq_pos_of_mem_ball hr hz.1
  field_simp [hzim.ne', hsq.ne']
  ring

/-- The ratio $s_{B(0, r) \cap \mathbb{H}}(z) / s_{\mathbb{H}}(z)$ converges to $1$ as $z \to 0$
within the upper half-plane $\mathbb{H}$ ($r > 0$). -/
theorem tendsto_spanMetric_halfDisk_div_upperHalfPlane {r : ℝ} (hr : 0 < r) :
    Tendsto
      (fun z ↦ spanMetric (ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) z /
        spanMetric UpperHalfPlane.upperHalfPlaneSet z)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] 0) (𝓝 1) := by
  let g : ℂ → ℝ := fun z ↦ (‖(r : ℂ) + z‖ * ‖(r : ℂ) - z‖ / (r ^ 2 - ‖z‖ ^ 2)) ^ 2
  have hg_cont : ContinuousAt g 0 := by
    dsimp only [g]
    refine ContinuousAt.pow (ContinuousAt.div ?_ ?_ ?_) 2
    · exact ((continuous_const.add continuous_id).norm.mul
        (continuous_const.sub continuous_id).norm).continuousAt
    · exact (continuous_const.sub (continuous_norm.pow 2)).continuousAt
    · simp [pow_ne_zero 2 hr.ne']
  have hg0 : g 0 = 1 := by
    dsimp only [g]
    rw [add_zero, sub_zero, norm_zero, zero_pow two_ne_zero, sub_zero, Complex.norm_real,
      Real.norm_of_nonneg hr.le, ← sq, div_self (pow_ne_zero 2 hr.ne'), one_pow]
  have htend_g : Tendsto g (𝓝[UpperHalfPlane.upperHalfPlaneSet] 0) (𝓝 1) :=
    hg0 ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend_g.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin] with z hzb hzH
  exact (spanMetric_ball_inter_upperHalfPlaneSet_div_upperHalfPlane hr ⟨hzb, hzH⟩).symm

/-- The reciprocal ratio $s_{\mathbb{H}}(z) / s_{B(0, r) \cap \mathbb{H}}(z)$ converges to $1$ as
$z \to 0$ within the upper half-plane $\mathbb{H}$ ($r > 0$). -/
theorem tendsto_spanMetric_upperHalfPlane_div_halfDisk {r : ℝ} (hr : 0 < r) :
    Tendsto
      (fun z ↦ spanMetric UpperHalfPlane.upperHalfPlaneSet z /
        spanMetric (ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) z)
      (𝓝[UpperHalfPlane.upperHalfPlaneSet] 0) (𝓝 1) := by
  have hinv := (tendsto_spanMetric_halfDisk_div_upperHalfPlane hr).inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr fun z ↦ inv_div _ _

/-! ### 2. Localization on $l$-Connected Domains in the Upper Half-Plane -/

/-- For any open set $H \subseteq \mathbb{H}$ and $r > 0$ such that
$B(0, r) \cap H = B(0, r) \cap \mathbb{H}$, the span metric ratio
$s_{B(0, r) \cap H}(z) / s_H(z)$ converges to $1$ along $\mathcal{N}_H(0)$. -/
theorem tendsto_spanMetric_ball_inter_div_of_upperHalfPlane {H : Set ℂ} {r : ℝ}
    (hHo : IsOpen H) (hH_sub : H ⊆ UpperHalfPlane.upperHalfPlaneSet) (hr : 0 < r)
    (hball : ball (0 : ℂ) r ∩ H = ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) :
    Tendsto (fun z ↦ spanMetric (ball (0 : ℂ) r ∩ H) z / spanMetric H z)
      (𝓝[H] 0) (𝓝 1) := by
  have htend_upper : Tendsto
      (fun z ↦ spanMetric (ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) z /
        spanMetric UpperHalfPlane.upperHalfPlaneSet z)
      (𝓝[H] 0) (𝓝 1) :=
    (tendsto_spanMetric_halfDisk_div_upperHalfPlane hr).mono_left (nhdsWithin_mono 0 hH_sub)
  have hmem : ball (0 : ℂ) r ∩ H ∈ 𝓝[H] 0 :=
    Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds 0 hr)) self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper ?_ ?_
  · filter_upwards [hmem] with z hz
    have hs_uhp_pos : 0 < spanMetric UpperHalfPlane.upperHalfPlaneSet z :=
      spanMetric_upperHalfPlane_pos (hH_sub hz.2)
    have hs_uhp_le : spanMetric UpperHalfPlane.upperHalfPlaneSet z ≤ spanMetric H z :=
      spanMetric_anti hHo hH_sub hz.2
    have hs_H_le : spanMetric H z ≤ spanMetric (ball (0 : ℂ) r ∩ H) z :=
      spanMetric_anti (isOpen_ball.inter hHo) inter_subset_right hz
    exact (one_le_div (hs_uhp_pos.trans_le hs_uhp_le)).mpr hs_H_le
  · filter_upwards [hmem] with z hz
    have hs_uhp_pos : 0 < spanMetric UpperHalfPlane.upperHalfPlaneSet z :=
      spanMetric_upperHalfPlane_pos (hH_sub hz.2)
    have hs_uhp_le : spanMetric UpperHalfPlane.upperHalfPlaneSet z ≤ spanMetric H z :=
      spanMetric_anti hHo hH_sub hz.2
    rw [hball]
    exact div_le_div_of_nonneg_left (spanMetric_nonneg _ _) hs_uhp_pos hs_uhp_le

/-- Localization of the span metric at $0$ for an $l$-connected domain $D \subseteq \mathbb{H}$
with outer boundary $\mathbb{R}$: there exists $r > 0$ such that $B(0, r) \cap D$ is simply
connected and $s_{B(0, r) \cap D}(z) / s_D(z) \to 1$ as $z \to 0$ in $D$. -/
theorem IsUpperHalfPlaneLConnectedDomain.exists_ball_isSimplyConnected_tendsto_spanMetric_div
    {l : ℕ} {D : Set ℂ} (hD : IsUpperHalfPlaneLConnectedDomain l D) :
    ∃ r : ℝ, 0 < r ∧ IsSimplyConnected (ball (0 : ℂ) r ∩ D) ∧
      Tendsto (fun z ↦ spanMetric (ball (0 : ℂ) r ∩ D) z / spanMetric D z) (𝓝[D] 0) (𝓝 1) := by
  obtain ⟨r, hr, hball⟩ := hD.exists_ball_inter_eq_upperHalfPlane
  exact ⟨r, hr, hball.symm ▸ isSimplyConnected_ball_inter_upperHalfPlaneSet hr,
    tendsto_spanMetric_ball_inter_div_of_upperHalfPlane hD.isOpen hD.subset_upperHalfPlaneSet
      hr hball⟩

/-! ### 3. Boundary Localization of the Span Metric on Planar Jordan Domains -/

private lemma tendsto_nhds_zero_of_localizationHomeomorphism {D H : Set ℂ} {f : ℂ → ℂ}
    (F : closure D ≃ₜ upperHalfClosureInfty H) {p : ℂ} (hp : p ∈ frontier D)
    (hFp : (F ⟨p, frontier_subset_closure hp⟩ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (hF_D : ∀ z (hz : z ∈ D), (F ⟨z, subset_closure hz⟩ : OnePoint ℂ) = (f z : OnePoint ℂ)) :
    Tendsto f (𝓝[D] p) (𝓝 (0 : ℂ)) := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff]
  let φ : closure D → OnePoint ℂ := fun x ↦ (F x : OnePoint ℂ)
  have hφ_cont : Continuous φ := continuous_subtype_val.comp F.continuous
  let p_cl : closure D := ⟨p, frontier_subset_closure hp⟩
  have hφ_tend : Tendsto φ (𝓝 p_cl) (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
    hFp ▸ hφ_cont.tendsto p_cl
  intro V hV
  rw [Filter.mem_map]
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp (hφ_tend hV)
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p hε), self_mem_nhdsWithin] with z hzε hzD
  change (f z : OnePoint ℂ) ∈ V
  rw [← hF_D z hzD]
  exact hε_sub (mem_ball.mpr hzε)

private lemma exists_halfDisk_subset_image_of_localizationHomeomorphism {D H U : Set ℂ}
    {f : ℂ → ℂ} (F : closure D ≃ₜ upperHalfClosureInfty H) {p : ℂ} (hp : p ∈ frontier D)
    (hf_bij : BijOn f D H)
    (hFp : (F ⟨p, frontier_subset_closure hp⟩ : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (hF_D : ∀ z (hz : z ∈ D), (F ⟨z, subset_closure hz⟩ : OnePoint ℂ) = (f z : OnePoint ℂ))
    (hUo : IsOpen U) (hpU : p ∈ U) {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ r₁ ∧ ball (0 : ℂ) r₂ ∩ H ⊆ f '' (U ∩ D) := by
  let U_cl : Set (closure D) := {x : closure D | x.1 ∈ U}
  have hU_cl_open : IsOpen U_cl := hUo.preimage continuous_subtype_val
  have hpre_open : IsOpen (F.symm ⁻¹' U_cl) := F.symm.continuous.isOpen_preimage _ hU_cl_open
  obtain ⟨V_op, hV_open, hV_eq⟩ := isOpen_induced_iff.mp hpre_open
  let p_cl : closure D := ⟨p, frontier_subset_closure hp⟩
  have hp_mem : F p_cl ∈ F.symm ⁻¹' U_cl := by
    change (F.symm (F p_cl)).1 ∈ U
    rw [F.symm_apply_apply]
    exact hpU
  have h0_mem : ((0 : ℂ) : OnePoint ℂ) ∈ V_op := by
    have hFp_pre : F p_cl ∈ Subtype.val ⁻¹' V_op := hV_eq.symm ▸ hp_mem
    have hFp_V : (F p_cl : OnePoint ℂ) ∈ V_op := hFp_pre
    rwa [hFp] at hFp_V
  have hV_pre_open : IsOpen (((↑) : ℂ → OnePoint ℂ) ⁻¹' V_op) :=
    OnePoint.continuous_coe.isOpen_preimage _ hV_open
  obtain ⟨r₂', hr₂', hr₂'_sub⟩ := Metric.isOpen_iff.mp hV_pre_open 0 h0_mem
  refine ⟨min r₂' r₁, lt_min hr₂' hr₁, min_le_right r₂' r₁, fun w ⟨hwb, hwH⟩ ↦ ?_⟩
  obtain ⟨z, hzD, rfl⟩ := hf_bij.surjOn hwH
  have hfz_V : ((f z : ℂ) : OnePoint ℂ) ∈ V_op :=
    hr₂'_sub (ball_subset_ball (min_le_left r₂' r₁) hwb)
  let z_cl : closure D := ⟨z, subset_closure hzD⟩
  have hFz_V : F z_cl ∈ Subtype.val ⁻¹' V_op := by
    change (F z_cl : OnePoint ℂ) ∈ V_op
    rwa [hF_D z hzD]
  have hzU : z ∈ U := by
    have hz_pre : F z_cl ∈ F.symm ⁻¹' U_cl := hV_eq ▸ hFz_V
    change (z_cl : ℂ) ∈ U
    rw [← F.symm_apply_apply z_cl]
    exact hz_pre
  exact ⟨z, ⟨hzU, hzD⟩, rfl⟩

namespace IsLConnectedJordanDomain

/-- Refined boundary localization of the span metric inside any given open neighborhood $W \ni p$
of a boundary point $p \in \partial D$ of an $l$-connected planar Jordan domain $D$: there exists an
open neighborhood $U \subseteq W$ of $p$ such that $U \cap D$ is connected and simply connected and
$s_{U \cap D}(z) / s_D(z) \to 1$ as $z \to p$ within $D$. -/
theorem exists_isOpen_subset_isSimplyConnected_tendsto_spanMetric_div {l : ℕ} {D W : Set ℂ}
    (hD : IsLConnectedJordanDomain l D) {p : ℂ} (hp : p ∈ frontier D)
    (hWo : IsOpen W) (hpW : p ∈ W) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      IsConnected (U ∩ D) ∧ IsSimplyConnected (U ∩ D) ∧
      Tendsto (fun z ↦ spanMetric (U ∩ D) z / spanMetric D z) (𝓝[D] p) (𝓝 1) := by
  obtain ⟨H, f, F, hH, hf_diff, hf_bij, -, hFp, hF_D, -⟩ := exists_localizationHomeomorphism hD hp
  obtain ⟨r₁, hr₁, hball₁⟩ := hH.exists_ball_inter_eq_upperHalfPlane
  have htend_f0 : Tendsto f (𝓝[D] p) (𝓝 (0 : ℂ)) :=
    tendsto_nhds_zero_of_localizationHomeomorphism F hp hFp hF_D
  have htend_fH : Tendsto f (𝓝[D] p) (𝓝[H] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨htend_f0, eventually_mem_nhdsWithin.mono fun _ hz ↦ hf_bij.mapsTo hz⟩
  obtain ⟨W₁, hW₁o, hpW₁, hW₁_sub⟩ := mem_nhdsWithin.mp (htend_f0 (ball_mem_nhds 0 hr₁))
  obtain ⟨U, hUo, hpU, hU_sub, hU_conn, hU_sc⟩ :=
    hD.exists_isOpen_mem_isSimplyConnected_inter hp (hWo.inter hW₁o) ⟨hpW, hpW₁⟩
  have hUW : U ⊆ W := hU_sub.trans inter_subset_left
  have hUW₁ : U ⊆ W₁ := hU_sub.trans inter_subset_right
  have hfUD_sub : f '' (U ∩ D) ⊆ ball (0 : ℂ) r₁ ∩ H := by
    rintro _ ⟨z, ⟨hzU, hzD⟩, rfl⟩
    exact ⟨hW₁_sub ⟨hUW₁ hzU, hzD⟩, hf_bij.mapsTo hzD⟩
  obtain ⟨r₂, hr₂, hr₂_le, hr₂_sub⟩ :=
    exists_halfDisk_subset_image_of_localizationHomeomorphism F hp hf_bij hFp hF_D hUo hpU hr₁
  have hball₂ : ball (0 : ℂ) r₂ ∩ H = ball (0 : ℂ) r₂ ∩ UpperHalfPlane.upperHalfPlaneSet := by
    have h_eq : ball (0 : ℂ) r₂ ∩ ball (0 : ℂ) r₁ = ball (0 : ℂ) r₂ :=
      inter_eq_left.mpr (ball_subset_ball hr₂_le)
    calc ball (0 : ℂ) r₂ ∩ H
        = (ball (0 : ℂ) r₂ ∩ ball (0 : ℂ) r₁) ∩ H := by rw [h_eq]
      _ = ball (0 : ℂ) r₂ ∩ (ball (0 : ℂ) r₁ ∩ H) := inter_assoc _ _ _
      _ = ball (0 : ℂ) r₂ ∩ (ball (0 : ℂ) r₁ ∩ UpperHalfPlane.upperHalfPlaneSet) := by rw [hball₁]
      _ = (ball (0 : ℂ) r₂ ∩ ball (0 : ℂ) r₁) ∩ UpperHalfPlane.upperHalfPlaneSet :=
            (inter_assoc _ _ _).symm
      _ = ball (0 : ℂ) r₂ ∩ UpperHalfPlane.upperHalfPlaneSet := by rw [h_eq]
  have hfUD_open : IsOpen (f '' (U ∩ D)) :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn (hUo.inter hD.isOpen)
      (hf_diff.mono inter_subset_right) (hf_bij.injOn.mono inter_subset_right)
  have htend₁ : Tendsto (fun w ↦ spanMetric (ball (0 : ℂ) r₁ ∩ H) w / spanMetric H w)
      (𝓝[H] 0) (𝓝 1) :=
    tendsto_spanMetric_ball_inter_div_of_upperHalfPlane hH.isOpen hH.subset_upperHalfPlaneSet
      hr₁ hball₁
  have htend₂ : Tendsto (fun w ↦ spanMetric (ball (0 : ℂ) r₂ ∩ H) w / spanMetric H w)
      (𝓝[H] 0) (𝓝 1) :=
    tendsto_spanMetric_ball_inter_div_of_upperHalfPlane hH.isOpen hH.subset_upperHalfPlaneSet
      hr₂ hball₂
  have hmem_H : ball (0 : ℂ) r₂ ∩ H ∈ 𝓝[H] 0 :=
    Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds 0 hr₂)) self_mem_nhdsWithin
  have htend_img : Tendsto (fun w ↦ spanMetric (f '' (U ∩ D)) w / spanMetric H w)
      (𝓝[H] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend₁ htend₂ ?_ ?_
    · filter_upwards [hmem_H] with w hw
      have hsH_nn : 0 ≤ spanMetric H w := spanMetric_nonneg H w
      exact div_le_div_of_nonneg_right (spanMetric_anti hfUD_open hfUD_sub (hr₂_sub hw)) hsH_nn
    · filter_upwards [hmem_H] with w hw
      have hsH_nn : 0 ≤ spanMetric H w := spanMetric_nonneg H w
      exact div_le_div_of_nonneg_right
        (spanMetric_anti (isOpen_ball.inter hH.isOpen) hr₂_sub hw) hsH_nn
  refine ⟨U, hUo, hpU, hUW, hU_conn, hU_sc, (htend_img.comp htend_fH).congr' ?_⟩
  filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hpU), self_mem_nhdsWithin] with z hzU hzD
  have hpull_D := spanMetric_pullback hD.isOpen hH.isOpen hf_diff hf_bij hzD
  have hpull_U := spanMetric_pullback (hUo.inter hD.isOpen) hfUD_open
    (hf_diff.mono inter_subset_right) (hf_bij.injOn.mono inter_subset_right).bijOn_image ⟨hzU, hzD⟩
  have hsD_pos : 0 < spanMetric D z := spanMetric_pos_of_isBounded hD.isOpen hD.isBounded hzD
  have hder_ne : ‖deriv f z‖ ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hpull_D
    exact hsD_pos.ne hpull_D
  dsimp only [Function.comp_apply]
  rw [← hpull_U, ← hpull_D, mul_div_mul_right _ _ hder_ne]

/-- Boundary localization of the span metric at a boundary point $p \in \partial D$ of an
$l$-connected planar Jordan domain $D$: there exists an open neighborhood $U$ of $p$ such that
$U \cap D$ is simply connected and $s_{U \cap D}(z) / s_D(z) \to 1$ as $z \to p$ within $D$. -/
theorem exists_isSimplyConnected_tendsto_spanMetric_div {l : ℕ} {D : Set ℂ}
    (hD : IsLConnectedJordanDomain l D) {p : ℂ} (hp : p ∈ frontier D) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ IsSimplyConnected (U ∩ D) ∧
      Tendsto (fun z ↦ spanMetric (U ∩ D) z / spanMetric D z) (𝓝[D] p) (𝓝 1) := by
  obtain ⟨U, hUo, hpU, -, -, hU_sc, htend⟩ :=
    hD.exists_isOpen_subset_isSimplyConnected_tendsto_spanMetric_div hp isOpen_univ (mem_univ p)
  exact ⟨U, hUo, hpU, hU_sc, htend⟩

/-- Arbitrary-neighborhood localization of the span metric for an $l$-connected planar Jordan
domain $D$: for every open set $V$ containing $p \in \partial D$,
$s_{V \cap D}(z) / s_D(z) \to 1$ as $z \to p$ within $D$. -/
theorem tendsto_spanMetric_inter_div_of_isOpen {l : ℕ} {D V : Set ℂ}
    (hD : IsLConnectedJordanDomain l D) {p : ℂ} (hp : p ∈ frontier D)
    (hVo : IsOpen V) (hpV : p ∈ V) :
    Tendsto (fun z ↦ spanMetric (V ∩ D) z / spanMetric D z) (𝓝[D] p) (𝓝 1) := by
  obtain ⟨U, hUo, hpU, hUV, -, -, htendU⟩ :=
    hD.exists_isOpen_subset_isSimplyConnected_tendsto_spanMetric_div hp hVo hpV
  have hmem : U ∩ D ∈ 𝓝[D] p :=
    Filter.inter_mem (nhdsWithin_le_nhds (hUo.mem_nhds hpU)) self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htendU ?_ ?_
  · filter_upwards [hmem] with z hz
    have hsD_pos : 0 < spanMetric D z := spanMetric_pos_of_isBounded hD.isOpen hD.isBounded hz.2
    have hs_le : spanMetric D z ≤ spanMetric (V ∩ D) z :=
      spanMetric_anti (hVo.inter hD.isOpen) inter_subset_right ⟨hUV hz.1, hz.2⟩
    exact (one_le_div hsD_pos).mpr hs_le
  · filter_upwards [hmem] with z hz
    have hsD_nn : 0 ≤ spanMetric D z := spanMetric_nonneg D z
    have hs_le : spanMetric (V ∩ D) z ≤ spanMetric (U ∩ D) z :=
      spanMetric_anti (hUo.inter hD.isOpen) (inter_subset_inter_left D hUV) hz
    exact div_le_div_of_nonneg_right hs_le hsD_nn

/-- Reciprocal form of `IsLConnectedJordanDomain.tendsto_spanMetric_inter_div_of_isOpen`: for every
open set $V$ containing $p \in \partial D$, $s_D(z) / s_{V \cap D}(z) \to 1$ as $z \to p$ in $D$. -/
theorem tendsto_spanMetric_div_inter_of_isOpen {l : ℕ} {D V : Set ℂ}
    (hD : IsLConnectedJordanDomain l D) {p : ℂ} (hp : p ∈ frontier D)
    (hVo : IsOpen V) (hpV : p ∈ V) :
    Tendsto (fun z ↦ spanMetric D z / spanMetric (V ∩ D) z) (𝓝[D] p) (𝓝 1) := by
  have hinv := (hD.tendsto_spanMetric_inter_div_of_isOpen hp hVo hpV).inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr fun z ↦ inv_div _ _

end IsLConnectedJordanDomain

namespace IsFinitelyConnectedJordanDomain

/-- Refined boundary localization of the span metric inside any open neighborhood $W \ni p$ of a
boundary point $p \in \partial D$ of a finitely connected planar Jordan domain $D$. -/
theorem exists_isOpen_subset_isSimplyConnected_tendsto_spanMetric_div {D W : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) {p : ℂ} (hp : p ∈ frontier D)
    (hWo : IsOpen W) (hpW : p ∈ W) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
      IsConnected (U ∩ D) ∧ IsSimplyConnected (U ∩ D) ∧
      Tendsto (fun z ↦ spanMetric (U ∩ D) z / spanMetric D z) (𝓝[D] p) (𝓝 1) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.exists_isOpen_subset_isSimplyConnected_tendsto_spanMetric_div hp hWo hpW

/-- Boundary localization of the span metric at a boundary point $p \in \partial D$ of a finitely
connected planar Jordan domain $D$. -/
theorem exists_isSimplyConnected_tendsto_spanMetric_div {D : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) {p : ℂ} (hp : p ∈ frontier D) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ IsSimplyConnected (U ∩ D) ∧
      Tendsto (fun z ↦ spanMetric (U ∩ D) z / spanMetric D z) (𝓝[D] p) (𝓝 1) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.exists_isSimplyConnected_tendsto_spanMetric_div hp

/-- Arbitrary-neighborhood localization of the span metric for a finitely connected planar Jordan
domain $D$: for every open set $V$ containing $p \in \partial D$,
$s_{V \cap D}(z) / s_D(z) \to 1$ as $z \to p$ within $D$. -/
theorem tendsto_spanMetric_inter_div_of_isOpen {D V : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) {p : ℂ} (hp : p ∈ frontier D)
    (hVo : IsOpen V) (hpV : p ∈ V) :
    Tendsto (fun z ↦ spanMetric (V ∩ D) z / spanMetric D z) (𝓝[D] p) (𝓝 1) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.tendsto_spanMetric_inter_div_of_isOpen hp hVo hpV

/-- Reciprocal form of `IsFinitelyConnectedJordanDomain.tendsto_spanMetric_inter_div_of_isOpen`:
for every open set $V$ containing $p \in \partial D$, $s_D(z) / s_{V \cap D}(z) \to 1$ as
$z \to p$ within $D$. -/
theorem tendsto_spanMetric_div_inter_of_isOpen {D V : Set ℂ}
    (hD : IsFinitelyConnectedJordanDomain D) {p : ℂ} (hp : p ∈ frontier D)
    (hVo : IsOpen V) (hpV : p ∈ V) :
    Tendsto (fun z ↦ spanMetric D z / spanMetric (V ∩ D) z) (𝓝[D] p) (𝓝 1) := by
  obtain ⟨l, hl⟩ := isFinitelyConnectedJordanDomain_iff.mp hD
  exact hl.tendsto_spanMetric_div_inter_of_isOpen hp hVo hpV

end IsFinitelyConnectedJordanDomain

end Papers.arxiv_2011_15022
