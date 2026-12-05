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


public import PaperLib.Analysis.Complex.ConformalRadius
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2011_15022.ScalingBasic
public import Papers.arxiv_2011_15022.ScalingHausdorff
public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Carathéodory Kernel Convergence and Convergence of Normalized Riemann Maps

This module formalizes Carathéodory kernel convergence `TendstoCaratheodoryKernel`, the bridge
from `TendstoOpenLocalHausdorff` to `TendstoCaratheodoryKernel` on domains with
`interior (closure Ω) = Ω` (including `limitHalfSpace ψ p`), convergence of conformal radii, and
locally uniform convergence of normalized Riemann maps (`TauCeti.IsNormalizedRiemannMapOn`) and
their basepoint derivatives under Carathéodory kernel convergence, under standard Lean axioms, for
Amar Deep Sarkar, *Boundary behaviour of the Span metric and its higher-order curvatures*
(`arXiv:2011.15022v1`).

## Main declarations

* `Papers.arxiv_2011_15022.TendstoCaratheodoryKernel`,
  `Papers.arxiv_2011_15022.tendstoCaratheodoryKernel_of_tendstoOpenLocalHausdorff`,
  `Papers.arxiv_2011_15022.IsLocalC2DefiningFunction.tendstoCaratheodoryKernel_scaledDomain`.
* `Papers.arxiv_2011_15022.hasConformalMap_invFunOn_of_isNormalizedRiemannMapOn`,
  `Papers.arxiv_2011_15022.tendsto_conformalRadius_of_tendstoCaratheodoryKernel`,
  `Papers.arxiv_2011_15022.tendstoLocallyUniformlyOn_of_tendstoCaratheodoryKernel`.

## Source correspondence

* `main.tex`, Section 2 (line 400) and Section 3 (proof of
  Theorem 3.4, line 526): Carathéodory kernel convergence and convergence of Riemann maps.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2011_15022

/-! ### Carathéodory kernel convergence and convergence of Riemann maps -/

/-- **Carathéodory kernel convergence** of pointed domains `(Ω_seq n, z₀)` to `(Ω, z₀)` (`z₀ ∈ Ω`
with `Ω` open and connected):
(1) every compact `K ⊆ Ω` is eventually contained in `Ω_seq n`, and
(2) for every open connected `W` containing `z₀`, if `W` is contained in infinitely many
`Ω_seq n` (`∃ᶠ n in atTop, W ⊆ Ω_seq n`), then `W ⊆ Ω`. -/
def TendstoCaratheodoryKernel (Ω_seq : ℕ → Set ℂ) (Ω : Set ℂ) (z₀ : ℂ) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ z₀ ∈ Ω ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ᶠ n in atTop, K ⊆ Ω_seq n) ∧
    (∀ W : Set ℂ, IsOpen W → IsConnected W → z₀ ∈ W → (∃ᶠ n in atTop, W ⊆ Ω_seq n) → W ⊆ Ω)

/-- Definitional characterization of `TendstoCaratheodoryKernel`. -/
theorem tendstoCaratheodoryKernel_def (Ω_seq : ℕ → Set ℂ) (Ω : Set ℂ) (z₀ : ℂ) :
    TendstoCaratheodoryKernel Ω_seq Ω z₀ ↔
      IsOpen Ω ∧ IsConnected Ω ∧ z₀ ∈ Ω ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ᶠ n in atTop, K ⊆ Ω_seq n) ∧
        (∀ W : Set ℂ, IsOpen W → IsConnected W → z₀ ∈ W →
          (∃ᶠ n in atTop, W ⊆ Ω_seq n) → W ⊆ Ω) := Iff.rfl

/-- Simp characterization of `TendstoCaratheodoryKernel`. -/
@[simp, grind =]
theorem tendstoCaratheodoryKernel_iff {Ω_seq : ℕ → Set ℂ} {Ω : Set ℂ} {z₀ : ℂ} :
    TendstoCaratheodoryKernel Ω_seq Ω z₀ ↔
      IsOpen Ω ∧ IsConnected Ω ∧ z₀ ∈ Ω ∧
        (∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ᶠ n in atTop, K ⊆ Ω_seq n) ∧
        (∀ W : Set ℂ, IsOpen W → IsConnected W → z₀ ∈ W →
          (∃ᶠ n in atTop, W ⊆ Ω_seq n) → W ⊆ Ω) := Iff.rfl

/-- Carathéodory kernel convergence passes to any strictly monotone subsequence `φ : ℕ → ℕ`. -/
theorem TendstoCaratheodoryKernel.subseq {Ω_seq : ℕ → Set ℂ} {Ω : Set ℂ} {z₀ : ℂ}
    (h : TendstoCaratheodoryKernel Ω_seq Ω z₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendstoCaratheodoryKernel (Ω_seq ∘ φ) Ω z₀ := by
  rcases h with ⟨hΩo, hΩc, hz₀, hK, hW⟩
  refine ⟨hΩo, hΩc, hz₀, fun K hc hsub ↦ (hK K hc hsub).filter_mono hφ.tendsto_atTop,
    fun W hWo hWc hzW hfreq ↦ hW W hWo hWc hzW ?_⟩
  rw [Filter.Frequently] at hfreq ⊢
  intro hev
  exact hfreq (hev.filter_mono hφ.tendsto_atTop)

/-- **Local Hausdorff convergence implies Carathéodory kernel convergence:** if `Ω` is open,
connected, and satisfies `interior (closure Ω) = Ω` (automatic for convex domains such as
`limitHalfSpace ψ p`), `z₀ ∈ Ω`, `Ω_seq n` are eventually open, and
`TendstoOpenLocalHausdorff Ω_seq Ω`, then `TendstoCaratheodoryKernel Ω_seq Ω z₀`. -/
theorem tendstoCaratheodoryKernel_of_tendstoOpenLocalHausdorff
    {Ω_seq : ℕ → Set ℂ} {Ω : Set ℂ} {z₀ : ℂ} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    (hreg : interior (closure Ω) = Ω) (hz₀ : z₀ ∈ Ω) (hΩ_seq : ∀ᶠ n in atTop, IsOpen (Ω_seq n))
    (hconv : TendstoOpenLocalHausdorff Ω_seq Ω) :
    TendstoCaratheodoryKernel Ω_seq Ω z₀ := by
  refine ⟨hΩo, hΩc, hz₀,
    fun K hK hKΩ ↦ hconv.eventually_subset_of_isCompact_subset hΩo hΩ_seq hK hKΩ,
    fun W hWo _ _ hfreq ↦ ?_⟩
  suffices hsub_cl : W ⊆ closure Ω by
    rw [← hreg]
    exact interior_maximal hsub_cl hWo
  intro w hwW
  by_contra hw_not_cl
  have hdisj : Disjoint ({w} : Set ℂ) (closure Ω) := Set.disjoint_singleton_left.mpr hw_not_cl
  have hev_disj := hconv.eventually_disjoint_closure_of_isCompact_disjoint isCompact_singleton hdisj
  have hnot_ev : ∀ᶠ n in atTop, ¬ W ⊆ Ω_seq n := by
    filter_upwards [hev_disj] with n hn hsub
    exact Set.disjoint_singleton_left.mp hn (subset_closure (hsub hwW))
  exact hfreq hnot_ev

private lemma interior_closure_eq_of_convex_isOpen {Ω : Set ℂ} (hconv : Convex ℝ Ω)
    (hΩo : IsOpen Ω) : interior (closure Ω) = Ω := by
  rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (interior_maximal subset_closure hΩo)
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  by_cases hxw : x = w₀
  · exact hxw ▸ hw₀
  · set t : ℝ := r / (2 * ‖x - w₀‖)
    have hx_ne : 0 < ‖x - w₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxw)
    have ht_pos : 0 < t := by positivity
    set y : ℂ := x + t • (x - w₀)
    have hy_cl : y ∈ closure Ω := interior_subset (hball (Metric.mem_ball.mpr (by
      rw [dist_eq_norm, show y - x = t • (x - w₀) by dsimp only [y]; module, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have : t * ‖x - w₀‖ = r / 2 := by dsimp only [t]; field_simp [hx_ne.ne']
      linarith)))
    obtain ⟨δ, hδ_pos, hball_w₀⟩ := Metric.isOpen_iff.mp hΩo w₀ hw₀
    obtain ⟨y', hy'Ω, hyy'⟩ := Metric.mem_closure_iff.mp hy_cl (t * δ) (mul_pos ht_pos hδ_pos)
    set w' : ℂ := w₀ - t⁻¹ • (y' - y)
    have hw'Ω : w' ∈ Ω := hball_w₀ (Metric.mem_ball.mpr (by
      rw [dist_eq_norm, show w' - w₀ = -(t⁻¹ • (y' - y)) by dsimp only [w']; module,
        norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht_pos).le, ← dist_eq_norm,
        dist_comm]
      exact (inv_mul_lt_iff₀ ht_pos).mpr hyy'))
    have hx_comb : (1 / (1 + t)) • y' + (t / (1 + t)) • w' = x := by
      have h1t : (1 : ℝ) + t ≠ 0 := by positivity
      have htw : (t / (1 + t)) • w' = (t / (1 + t)) • w₀ - (1 / (1 + t)) • (y' - y) := by
        dsimp only [w']
        rw [smul_sub, smul_smul,
          show t / (1 + t) * t⁻¹ = 1 / (1 + t) by field_simp [ht_pos.ne', h1t]]
      rw [htw]
      dsimp only [y]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [h1t]; ring
      · simp only [Complex.add_im, Complex.sub_im, Complex.real_smul, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        field_simp [h1t]; ring
    rw [← hx_comb]
    exact hconv hy'Ω hw'Ω (by positivity) (by positivity)
      (by field_simp [(by positivity : (1 : ℝ) + t ≠ 0)])

/-- **Carathéodory kernel convergence of scaled domains `D_j = T_j(D)` to**
`(limitHalfSpace ψ p, 0)`. -/
theorem IsLocalC2DefiningFunction.tendstoCaratheodoryKernel_scaledDomain
    {D U : Set ℂ} {p : ℂ} {ψ : ℂ → ℝ} (h : IsLocalC2DefiningFunction D U p ψ) (hDo : IsOpen D)
    {p_seq : ℕ → ℂ} (hpD : ∀ n, p_seq n ∈ D) (hpt : Tendsto p_seq atTop (𝓝 p)) :
    TendstoCaratheodoryKernel (fun j ↦ scaledDomain D ψ (p_seq j)) (limitHalfSpace ψ p) 0 := by
  refine tendstoCaratheodoryKernel_of_tendstoOpenLocalHausdorff
    (isOpen_limitHalfSpace ψ p) (isConnected_limitHalfSpace ψ p)
    (interior_closure_eq_of_convex_isOpen (convex_limitHalfSpace ψ p) (isOpen_limitHalfSpace ψ p))
    (zero_mem_limitHalfSpace ψ p) ?_ (h.tendstoOpenLocalHausdorff_scaledDomain hpD hpt)
  filter_upwards [h.eventually_mem_inter_and_neg hpD hpt] with j ⟨_, hψj⟩
  exact isOpen_scaledDomain hDo hψj.ne

/-- If `TauCeti.IsNormalizedRiemannMapOn f Ω z₀` holds on an open domain `Ω`, its inverse
`Function.invFunOn f Ω` satisfies `Complex.HasConformalMap (Function.invFunOn f Ω) Ω z₀` and
`deriv f z₀ = ((Complex.conformalRadius z₀ Ω)⁻¹ : ℝ)`. -/
theorem hasConformalMap_invFunOn_of_isNormalizedRiemannMapOn {f : ℂ → ℂ} {Ω : Set ℂ} {z₀ : ℂ}
    (hf : TauCeti.IsNormalizedRiemannMapOn f Ω z₀) (hΩo : IsOpen Ω) :
    Complex.HasConformalMap (Function.invFunOn f Ω) Ω z₀ ∧
      deriv f z₀ = ((Complex.conformalRadius z₀ Ω)⁻¹ : ℝ) := by
  have hinv_diff : DifferentiableOn ℂ (Function.invFunOn f Ω) (Metric.ball 0 1) := by
    have h1 := DifferentiableOn.invFunOn hf.differentiableOn hΩo hf.injOn
    rwa [hf.image_eq] at h1
  have hinv_bij : Set.BijOn (Function.invFunOn f Ω) (Metric.ball 0 1) Ω :=
    ⟨hf.surjOn.mapsTo_invFunOn,
      hf.image_eq ▸ Function.invFunOn_injOn_image f Ω,
      fun w hw ↦ ⟨f w, hf.mapsTo hw, hf.injOn.leftInvOn_invFunOn hw⟩⟩
  have hinv0 : Function.invFunOn f Ω 0 = z₀ := by
    rw [← hf.map_base]
    exact hf.injOn.leftInvOn_invFunOn hf.base_mem
  have hconf : Complex.HasConformalMap (Function.invFunOn f Ω) Ω z₀ :=
    ⟨hinv0, hinv_diff, hinv_bij⟩
  refine ⟨hconf, ?_⟩
  have hd_inv : HasDerivAt (Function.invFunOn f Ω) (deriv f z₀)⁻¹ 0 := by
    rw [← hf.map_base]
    exact TauCeti.hasDerivAt_invFunOn hf.differentiableOn hΩo hf.injOn hf.base_mem
  have hcr : Complex.conformalRadius z₀ Ω = ‖deriv f z₀‖⁻¹ := by
    rw [hconf.conformalRadius_eq_norm_deriv, hd_inv.deriv, norm_inv]
  rw [hcr, inv_inv, hf.coe_norm_deriv]

private lemma isSchlicht_renorm_hasConformalMap {g : ℂ → ℂ} {Ω : Set ℂ} {z₀ : ℂ}
    (hg : Complex.HasConformalMap g Ω z₀) :
    Complex.IsSchlicht (fun w ↦ (g w - z₀) / deriv g 0) := by
  have hd_ne : deriv g 0 ≠ 0 := hg.deriv_ne_zero
  refine Complex.isSchlicht_iff.mpr ⟨(hg.differentiableOn.sub_const z₀).div_const _, ?_,
    by simp [hg.apply_zero], ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    exact hg.injOn hw₁ hw₂ (sub_left_inj.mp (div_left_inj₀ hd_ne |>.mp heq))
  · have hd := ((hg.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).hasDerivAt.sub_const z₀).div_const
      (deriv g 0)
    rw [hd.deriv, div_self hd_ne]

private lemma subsequential_limit_conformalMap_of_kernel {Ω_seq : ℕ → Set ℂ} {Ω : Set ℂ} {z₀ : ℂ}
    {g_seq : ℕ → ℂ → ℂ} (hker : TendstoCaratheodoryKernel Ω_seq Ω z₀) (hΩ_ne : Ω ≠ Set.univ)
    (hg : ∀ n, Complex.HasConformalMap (g_seq n) (Ω_seq n) z₀)
    (hreal : ∀ n, 0 < (deriv (g_seq n) 0).re ∧ (deriv (g_seq n) 0).im = 0) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ Complex.HasConformalMap g Ω z₀ ∧
      0 < (deriv g 0).re ∧ (deriv g 0).im = 0 ∧
      TendstoLocallyUniformlyOn (fun n ↦ g_seq (φ n)) g atTop (Metric.ball 0 1) := by
  rcases hker with ⟨hΩo, hΩc, hz₀, hK_abs, hW_ker⟩
  obtain ⟨p_out, hp_out⟩ := Set.nonempty_compl.mpr hΩ_ne
  set R_out : ℝ := dist z₀ p_out + 1
  have hR_out_pos : 0 < R_out := by positivity
  have hev_deriv_le : ∀ᶠ n in atTop, ‖deriv (g_seq n) 0‖ ≤ 4 * R_out := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq_ball : ∃ᶠ n in atTop, Metric.ball z₀ R_out ⊆ Ω_seq n := by
      refine hnot.mono fun n hn w hw ↦ ?_
      push Not at hn
      have hd_ne : deriv (g_seq n) 0 ≠ 0 := (hg n).deriv_ne_zero
      have hsch := isSchlicht_renorm_hasConformalMap (hg n)
      have hw_norm : ‖(w - z₀) / deriv (g_seq n) 0‖ < 1 / 4 := by
        rw [norm_div]
        have hlt : ‖w - z₀‖ < R_out := mem_ball_iff_norm.mp hw
        have hd_pos : 0 < ‖deriv (g_seq n) 0‖ := norm_pos_iff.mpr hd_ne
        rw [div_lt_iff₀ hd_pos]
        linarith
      obtain ⟨ζ, hζ, hζ_eq⟩ := Complex.ball_one_fourth_subset_image_of_isSchlicht hsch
        (mem_ball_zero_iff.mpr hw_norm)
      dsimp only at hζ_eq
      have hw_eq : g_seq n ζ = w := by
        have := congrArg (fun u ↦ u * deriv (g_seq n) 0 + z₀) hζ_eq
        rwa [div_mul_cancel₀ _ hd_ne, sub_add_cancel, div_mul_cancel₀ _ hd_ne,
          sub_add_cancel] at this
      rw [← hw_eq]
      exact (hg n).mapsTo hζ
    have hsub_Ω := hW_ker (Metric.ball z₀ R_out) isOpen_ball
      ((convex_ball z₀ R_out).isConnected ⟨z₀, Metric.mem_ball_self hR_out_pos⟩)
      (Metric.mem_ball_self hR_out_pos) hfreq_ball
    exact hp_out (hsub_Ω (Metric.mem_ball.mpr (by rw [dist_comm]; dsimp only [R_out]; linarith)))
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩo z₀ hz₀
  set r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := half_pos hr₀_pos
  have hr₁_sub : Metric.closedBall z₀ r₁ ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  have hev_deriv_ge : ∀ᶠ n in atTop, r₁ ≤ ‖deriv (g_seq n) 0‖ := by
    filter_upwards [hK_abs _ (isCompact_closedBall z₀ r₁) hr₁_sub] with n hn_sub
    have hball_sub : Metric.ball z₀ r₁ ⊆ Ω_seq n := Metric.ball_subset_closedBall.trans hn_sub
    let fn : ℂ → ℂ := Function.invFunOn (g_seq n) (Metric.ball 0 1)
    have hfn_diff : DifferentiableOn ℂ fn (Metric.ball z₀ r₁) := by
      have h1 := DifferentiableOn.invFunOn (hg n).differentiableOn isOpen_ball (hg n).injOn
      rw [(hg n).image_eq] at h1
      exact h1.mono hball_sub
    have hfn_maps : Set.MapsTo fn (Metric.ball z₀ r₁) (Metric.closedBall (fn z₀) 1) := fun w hw ↦ by
      have hfz : fn z₀ = 0 := by
        dsimp only [fn]; rw [← (hg n).apply_zero]
        exact (hg n).injOn.leftInvOn_invFunOn (Metric.mem_ball_self one_pos)
      rw [hfz]
      exact Metric.ball_subset_closedBall ((hg n).bijOn.surjOn.mapsTo_invFunOn (hball_sub hw))
    have hdf_n : HasDerivAt fn (deriv (g_seq n) 0)⁻¹ z₀ := by
      dsimp only [fn]; rw [← (hg n).apply_zero]
      exact TauCeti.hasDerivAt_invFunOn (hg n).differentiableOn isOpen_ball (hg n).injOn
        (Metric.mem_ball_self one_pos)
    have hschwarz := Complex.norm_deriv_le_div_of_mapsTo_ball hfn_diff hfn_maps hr₁_pos
    rw [hdf_n.deriv, norm_inv, one_div] at hschwarz
    have hd_pos : 0 < ‖deriv (g_seq n) 0‖ := norm_pos_iff.mpr (hg n).deriv_ne_zero
    exact (inv_le_inv₀ hd_pos hr₁_pos).mp hschwarz
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_deriv_le.and hev_deriv_ge)
  let G_shift : ℕ → ℂ → ℂ := fun k ↦ g_seq (k + N₀)
  have hG_loc_bdd : TauCeti.IsLocallyBoundedOn G_shift (Metric.ball 0 1) := by
    rw [TauCeti.isLocallyBoundedOn_def]
    intro K hK_sub hK_cpt
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ hz ↦ False.elim hz⟩
    obtain ⟨w_max, hw_max, hw_le⟩ := hK_cpt.exists_isMaxOn hKne continuous_norm.continuousOn
    set ρ : ℝ := ‖w_max‖
    have hρ_lt1 : ρ < 1 := mem_ball_zero_iff.mp (hK_sub hw_max)
    have h1mρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
    refine ⟨‖z₀‖ + 4 * R_out * (1 / (1 - ρ) ^ 2), fun k z hzK ↦ ?_⟩
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := hK_sub hzK
    have hz_le_ρ : ‖z‖ ≤ ρ := hw_le hzK
    have hsch := isSchlicht_renorm_hasConformalMap (hg (k + N₀))
    have hgrowth := (Complex.norm_bounds_of_isSchlicht hsch hz_ball).2
    rw [norm_div] at hgrowth
    have hd_pos : 0 < ‖deriv (g_seq (k + N₀)) 0‖ := norm_pos_iff.mpr (hg (k + N₀)).deriv_ne_zero
    have h1 := (div_le_iff₀ hd_pos).mp hgrowth
    have hfrac_le : ‖z‖ / (1 - ‖z‖) ^ 2 ≤ 1 / (1 - ρ) ^ 2 := by
      have h1mz_ge : 1 - ρ ≤ 1 - ‖z‖ := by linarith
      have hsq_ge : (1 - ρ) ^ 2 ≤ (1 - ‖z‖) ^ 2 := sq_le_sq' (by linarith) h1mz_ge
      calc ‖z‖ / (1 - ‖z‖) ^ 2 ≤ 1 / (1 - ‖z‖) ^ 2 :=
            div_le_div_of_nonneg_right (hz_le_ρ.trans hρ_lt1.le) (sq_nonneg _)
        _ ≤ 1 / (1 - ρ) ^ 2 :=
            div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos h1mρ_pos) hsq_ge
    have h2 : ‖G_shift k z - z₀‖ ≤ 4 * R_out * (1 / (1 - ρ) ^ 2) := by
      dsimp only [G_shift]
      calc ‖g_seq (k + N₀) z - z₀‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 * ‖deriv (g_seq (k + N₀)) 0‖ := h1
        _ ≤ (1 / (1 - ρ) ^ 2) * (4 * R_out) :=
            mul_le_mul hfrac_le (hN₀ (k + N₀) (Nat.le_add_left N₀ k)).1 hd_pos.le (by positivity)
        _ = 4 * R_out * (1 / (1 - ρ) ^ 2) := mul_comm _ _
    have htri := norm_le_insert' (G_shift k z) z₀
    linarith
  obtain ⟨ψ_sub, g, hψ_mono, hg_diff, hg_conv⟩ := TauCeti.montel isOpen_ball
    (fun k ↦ (hg (k + N₀)).differentiableOn) hG_loc_bdd
  let φ : ℕ → ℕ := fun k ↦ ψ_sub k + N₀
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) N₀
  have hg0 : g 0 = z₀ := by
    have ht := hg_conv.tendsto_at (Metric.mem_ball_self one_pos)
    have heq : (fun k ↦ G_shift (ψ_sub k) 0) = fun _ ↦ z₀ := by
      ext k; exact (hg (φ k)).apply_zero
    rw [heq] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hderiv_conv : Tendsto (fun k ↦ deriv (g_seq (φ k)) 0) atTop (𝓝 (deriv g 0)) :=
    (hg_conv.deriv (Eventually.of_forall fun k ↦ (hg (φ k)).differentiableOn)
      isOpen_ball).tendsto_at (Metric.mem_ball_self one_pos)
  have hre_conv : Tendsto (fun k ↦ (deriv (g_seq (φ k)) 0).re) atTop (𝓝 (deriv g 0).re) :=
    (Complex.continuous_re.tendsto _).comp hderiv_conv
  have him_conv : Tendsto (fun k ↦ (deriv (g_seq (φ k)) 0).im) atTop (𝓝 (deriv g 0).im) :=
    (Complex.continuous_im.tendsto _).comp hderiv_conv
  have hg_im0 : (deriv g 0).im = 0 := by
    have heq : (fun k ↦ (deriv (g_seq (φ k)) 0).im) = fun _ ↦ 0 := by
      ext k; exact (hreal (φ k)).2
    rw [heq] at him_conv
    exact tendsto_nhds_unique him_conv tendsto_const_nhds
  have hg_re_ge : r₁ ≤ (deriv g 0).re := by
    refine ge_of_tendsto hre_conv (Eventually.of_forall fun k ↦ ?_)
    have hge := (hN₀ (φ k) (Nat.le_add_left N₀ (ψ_sub k))).2
    have hre_eq : ‖deriv (g_seq (φ k)) 0‖ = (deriv (g_seq (φ k)) 0).re := by
      have hc : deriv (g_seq (φ k)) 0 = ((deriv (g_seq (φ k)) 0).re : ℂ) := by
        apply Complex.ext <;> simp [(hreal (φ k)).2]
      conv_lhs => rw [hc]
      rw [Complex.norm_real, Real.norm_of_nonneg (hreal (φ k)).1.le]
    rwa [← hre_eq]
  have hg_re_pos : 0 < (deriv g 0).re := lt_of_lt_of_le hr₁_pos hg_re_ge
  have hg_inj : Set.InjOn g (Metric.ball 0 1) := by
    rcases TauCeti.hurwitz_injOn isOpen_ball (convex_ball 0 1).isPreconnected
      (Eventually.of_forall fun k ↦ (hg (φ k)).differentiableOn) hg_conv
      (Eventually.of_forall fun k ↦ (hg (φ k)).injOn).frequently with hinj | ⟨v, hconst⟩
    · exact hinj
    · have hev : g =ᶠ[𝓝 0] fun _ ↦ v :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball 0 1, isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos), hconst⟩
      have hd0 : deriv g 0 = 0 := by rw [hev.deriv_eq, deriv_const]
      rw [hd0, Complex.zero_re] at hg_re_pos
      exact False.elim (lt_irrefl 0 hg_re_pos)
  have himg_sub_Ω : g '' Metric.ball 0 1 ⊆ Ω := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨r, hr_pos, hr_lt1⟩ : ∃ r : ℝ, 0 < r ∧ ‖w‖ < r ∧ r < 1 :=
      ⟨(‖w‖ + 1) / 2, by positivity, by linarith [mem_ball_zero_iff.mp hw],
        by linarith [mem_ball_zero_iff.mp hw]⟩
    have hw_in_r : w ∈ Metric.ball (0 : ℂ) r := mem_ball_zero_iff.mpr hr_lt1.1
    set U_r : Set ℂ := g '' Metric.ball 0 r
    have hUr_open : IsOpen U_r := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      (hg_diff.mono (Metric.ball_subset_ball hr_lt1.2.le))
      (hg_inj.mono (Metric.ball_subset_ball hr_lt1.2.le))
    have hUr_conn : IsConnected U_r :=
      ((convex_ball (0 : ℂ) r).isConnected ⟨0, Metric.mem_ball_self hr_pos⟩).image g
        (hg_diff.continuousOn.mono (Metric.ball_subset_ball hr_lt1.2.le))
    have hz₀_Ur : z₀ ∈ U_r := ⟨0, Metric.mem_ball_self hr_pos, hg0⟩
    have hUr_cpt_sub : closure U_r ⊆ g '' Metric.closedBall 0 r := by
      have hcpt : IsCompact (g '' Metric.closedBall 0 r) :=
        (isCompact_closedBall 0 r).image_of_continuousOn
          (hg_diff.continuousOn.mono (Metric.closedBall_subset_ball hr_lt1.2))
      exact closure_minimal (Set.image_mono Metric.ball_subset_closedBall) hcpt.isClosed
    set s : ℝ := (r + 1) / 2
    have hs_gt_r : r < s := by dsimp only [s]; linarith [hr_lt1.2]
    have hs_lt1 : s < 1 := by dsimp only [s]; linarith [hr_lt1.2]
    have hs_pos : 0 < s := hr_pos.trans hs_gt_r
    set S_sph : Set ℂ := g '' Metric.sphere 0 s
    have hS_cpt : IsCompact S_sph := (isCompact_sphere 0 s).image_of_continuousOn
      (hg_diff.continuousOn.mono (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_ball hs_lt1)))
    have hS_ne : S_sph.Nonempty := (NormedSpace.sphere_nonempty.mpr hs_pos.le).image g
    have hcl_cpt : IsCompact (closure U_r) :=
      ((isCompact_closedBall 0 r).image_of_continuousOn
        (hg_diff.continuousOn.mono (Metric.closedBall_subset_ball hr_lt1.2))).of_isClosed_subset
        isClosed_closure hUr_cpt_sub
    have hdisj_US : Disjoint (closure U_r) S_sph := by
      refine Set.disjoint_left.mpr fun u hu_cl ⟨ζ, hζ_sph, hζ_eq⟩ ↦ ?_
      obtain ⟨ξ, hξ_cb, hξ_eq⟩ := hUr_cpt_sub hu_cl
      have hξ_ball : ξ ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hr_lt1.2 hξ_cb
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 :=
        Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hs_lt1) hζ_sph
      have hξζ : ξ = ζ := hg_inj hξ_ball hζ_ball (hξ_eq.trans hζ_eq.symm)
      have h1 : ‖ξ‖ ≤ r := mem_closedBall_zero_iff.mp hξ_cb
      have h2 : ‖ζ‖ = s := mem_sphere_zero_iff_norm.mp hζ_sph
      rw [hξζ, h2] at h1
      linarith
    obtain ⟨u_min, hu_min, hu_le⟩ := hcl_cpt.exists_isMinOn ⟨z₀, subset_closure hz₀_Ur⟩
      (Metric.continuous_infDist_pt S_sph).continuousOn
    have hδ_pos : 0 < Metric.infDist u_min S_sph :=
      (hS_cpt.isClosed.notMem_iff_infDist_pos hS_ne).mp
        (Set.disjoint_left.mp hdisj_US hu_min)
    have hunif_sph : TendstoUniformlyOn (fun k ↦ g_seq (φ k)) g atTop (Metric.sphere 0 s) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere 0 s)).mp
        (hg_conv.mono
          (Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_ball hs_lt1)))
    have hev_Ur : ∀ᶠ k in atTop, U_r ⊆ Ω_seq (φ k) := by
      filter_upwards
        [Metric.tendstoUniformlyOn_iff.mp hunif_sph (Metric.infDist u_min S_sph) hδ_pos]
        with k hk_unif y ⟨ξ, hξ_r, hy_eq⟩
      have hξ_s : ξ ∈ Metric.ball (0 : ℂ) s := Metric.ball_subset_ball hs_gt_r.le hξ_r
      have hgA : AnalyticOnNhd ℂ (fun z ↦ g z - g ξ) (Metric.closedBall 0 s) :=
        ((hg_diff.sub_const (g ξ)).analyticOnNhd isOpen_ball).mono
          (Metric.closedBall_subset_ball hs_lt1)
      have hFA : AnalyticOnNhd ℂ (fun z ↦ g_seq (φ k) z - g ξ) (Metric.closedBall 0 s) :=
        (((hg (φ k)).differentiableOn.sub_const (g ξ)).analyticOnNhd isOpen_ball).mono
          (Metric.closedBall_subset_ball hs_lt1)
      have hrouche : ∀ ζ ∈ Metric.sphere (0 : ℂ) s,
          ‖(g ζ - g ξ) - (g_seq (φ k) ζ - g ξ)‖ < ‖g ζ - g ξ‖ := by
        intro ζ hζ
        have hd_ζ := hk_unif ζ hζ
        rw [dist_eq_norm] at hd_ζ
        rw [show (g ζ - g ξ) - (g_seq (φ k) ζ - g ξ) = g ζ - g_seq (φ k) ζ by ring]
        have hmin_ξ : Metric.infDist u_min S_sph ≤ Metric.infDist (g ξ) S_sph :=
          hu_le (subset_closure ⟨ξ, hξ_r, rfl⟩)
        have hle_ζ : Metric.infDist (g ξ) S_sph ≤ ‖g ζ - g ξ‖ := by
          rw [← dist_eq_norm, dist_comm]
          exact Metric.infDist_le_dist_of_mem ⟨ζ, hζ, rfl⟩
        linarith
      obtain ⟨ζ_k, hζ_k_s, hζ_k_zero⟩ :=
        (TauCeti.rouche_exists_eq_zero_iff hgA hFA hrouche).mp ⟨ξ, hξ_s, sub_self _⟩
      rw [← hy_eq, ← sub_eq_zero.mp hζ_k_zero]
      exact (hg (φ k)).mapsTo (Metric.ball_subset_ball hs_lt1.le hζ_k_s)
    have hfreq_φ : ∃ᶠ n in atTop, U_r ⊆ Ω_seq n := by
      rw [Filter.Frequently]
      intro hnot_ev
      obtain ⟨k, hk⟩ := (hev_Ur.and (hnot_ev.filter_mono hφ_mono.tendsto_atTop)).exists
      exact hk.2 hk.1
    exact hW_ker U_r hUr_open hUr_conn hz₀_Ur hfreq_φ ⟨w, hw_in_r, rfl⟩
  have hΩ_sub_img : Ω ⊆ g '' Metric.ball 0 1 := by
    intro w₀ hw₀
    let S : Set ℂ := {w ∈ Ω | ∃ V : Set ℂ, IsOpen V ∧ IsConnected V ∧
      Bornology.IsBounded V ∧ closure V ⊆ Ω ∧ z₀ ∈ V ∧ w ∈ V}
    have hz₀_S : z₀ ∈ S := by
      refine ⟨hz₀, Metric.ball z₀ r₁, isOpen_ball,
        (convex_ball z₀ r₁).isConnected ⟨z₀, Metric.mem_ball_self hr₁_pos⟩,
        Metric.isBounded_ball, closure_ball_subset_closedBall.trans hr₁_sub,
        Metric.mem_ball_self hr₁_pos, Metric.mem_ball_self hr₁_pos⟩
    have hS_open : IsOpen S := by
      rw [Metric.isOpen_iff]
      intro w ⟨hwΩ, V, hVo, hVc, hVb, hVcl, hz₀V, hwV⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩo w hwΩ
      refine ⟨δ / 2, half_pos hδ_pos, fun y hy ↦ ?_⟩
      have hball_cl : closure (Metric.ball w (δ / 2)) ⊆ Ω :=
        closure_ball_subset_closedBall.trans
          ((Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub)
      refine ⟨hball_cl (subset_closure hy), V ∪ Metric.ball w (δ / 2), hVo.union isOpen_ball,
        hVc.union ⟨w, hwV, Metric.mem_ball_self (half_pos hδ_pos)⟩
          ((convex_ball w (δ / 2)).isConnected ⟨w, Metric.mem_ball_self (half_pos hδ_pos)⟩),
        hVb.union Metric.isBounded_ball, ?_, Or.inl hz₀V, Or.inr hy⟩
      rw [closure_union]
      exact Set.union_subset hVcl hball_cl
    have hS_compl_open : IsOpen (Ω \ S) := by
      rw [Metric.isOpen_iff]
      intro w ⟨hwΩ, hw_notS⟩
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩo w hwΩ
      refine ⟨δ / 2, half_pos hδ_pos, fun y hy ↦ ?_⟩
      have hball_cl : closure (Metric.ball w (δ / 2)) ⊆ Ω :=
        closure_ball_subset_closedBall.trans
          ((Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub)
      refine ⟨hball_cl (subset_closure hy), fun ⟨_, V, hVo, hVc, hVb, hVcl, hz₀V, hyV⟩ ↦ hw_notS ?_⟩
      refine ⟨hwΩ, V ∪ Metric.ball w (δ / 2), hVo.union isOpen_ball,
        hVc.union ⟨y, hyV, hy⟩ ((convex_ball w (δ / 2)).isConnected ⟨y, hy⟩),
        hVb.union Metric.isBounded_ball, ?_, Or.inl hz₀V,
        Or.inr (Metric.mem_ball_self (half_pos hδ_pos))⟩
      rw [closure_union]
      exact Set.union_subset hVcl hball_cl
    have hw₀_S : w₀ ∈ S := by
      by_contra hnot
      obtain ⟨x, _, hxS, hx_diff⟩ := hΩc.isPreconnected S (Ω \ S) hS_open hS_compl_open
        (fun x hx ↦ by
          by_cases hxS : x ∈ S
          · exact Or.inl hxS
          · exact Or.inr ⟨hx, hxS⟩)
        ⟨z₀, hz₀, hz₀_S⟩ ⟨w₀, hw₀, hw₀, hnot⟩
      exact hx_diff.2 hxS
    obtain ⟨_, V, hVo, hVc, hVb, hVcl, hz₀V, hw₀V⟩ := hw₀_S
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      ((hK_abs (closure V) hVb.isCompact_closure hVcl).filter_mono hφ_mono.tendsto_atTop)
    let f_inv : ℕ → ℂ → ℂ := fun m ↦ Function.invFunOn (g_seq (φ (m + K₀))) (Metric.ball 0 1)
    have hf_maps : ∀ m, Set.MapsTo (f_inv m) V (Metric.ball 0 1) := fun m z hzV ↦
      (hg (φ (m + K₀))).bijOn.surjOn.mapsTo_invFunOn
        (hK₀ (m + K₀) (Nat.le_add_left K₀ m) (subset_closure hzV))
    have hf_diff : ∀ m, DifferentiableOn ℂ (f_inv m) V := fun m ↦ by
      have h1 := DifferentiableOn.invFunOn (hg (φ (m + K₀))).differentiableOn isOpen_ball
        (hg (φ (m + K₀))).injOn
      rw [(hg (φ (m + K₀))).image_eq] at h1
      exact h1.mono ((subset_closure).trans (hK₀ (m + K₀) (Nat.le_add_left K₀ m)))
    have hf_bdd : TauCeti.IsLocallyBoundedOn f_inv V :=
      TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := 1) fun m z hzV ↦
        (mem_ball_zero_iff.mp (hf_maps m hzV)).le
    obtain ⟨σ, h_lim, hσ_mono, hh_diff, hh_conv⟩ := TauCeti.montel hVo hf_diff hf_bdd
    have hh_z₀ : h_lim z₀ = 0 := by
      have ht := hh_conv.tendsto_at hz₀V
      have heq : (fun j ↦ f_inv (σ j) z₀) = fun _ ↦ 0 := by
        ext j
        dsimp only [f_inv]
        rw [← (hg (φ (σ j + K₀))).apply_zero]
        exact (hg (φ (σ j + K₀))).injOn.leftInvOn_invFunOn (Metric.mem_ball_self one_pos)
      rw [heq] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hh_le1 : ∀ z ∈ V, ‖h_lim z‖ ≤ 1 := fun z hzV ↦
      le_of_tendsto (continuous_norm.tendsto _ |>.comp (hh_conv.tendsto_at hzV))
        (Eventually.of_forall fun j ↦ (mem_ball_zero_iff.mp (hf_maps (σ j) hzV)).le)
    have hh_w₀_lt1 : ‖h_lim w₀‖ < 1 := by
      refine lt_of_le_of_ne (hh_le1 w₀ hw₀V) fun heq1 ↦ ?_
      have hmax : IsMaxOn (norm ∘ h_lim) V w₀ := fun z hzV ↦ by
        simp only [Function.comp_apply, heq1]
        exact hh_le1 z hzV
      have hcst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hVc.isPreconnected hVo
        hh_diff hw₀V hmax hz₀V
      simp only [Function.comp_apply, Function.const_apply, hh_z₀, norm_zero, heq1] at hcst
      exact zero_ne_one hcst
    have hζ_ball : h_lim w₀ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hh_w₀_lt1
    obtain ⟨r_ζ, hr_ζ_pos, hr_ζ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball (h_lim w₀) hζ_ball
    have hcb_sub : Metric.closedBall (h_lim w₀) (r_ζ / 2) ⊆ Metric.ball 0 1 :=
      (Metric.closedBall_subset_ball (half_lt_self hr_ζ_pos)).trans hr_ζ_sub
    have hunif_ζ : TendstoUniformlyOn (fun k ↦ g_seq (φ k)) g atTop
        (Metric.closedBall (h_lim w₀) (r_ζ / 2)) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall _ _)).mp (hg_conv.mono hcb_sub)
    have hgw₀ : Tendsto (fun j ↦ g_seq (φ (σ j + K₀)) (f_inv (σ j) w₀)) atTop
        (𝓝 (g (h_lim w₀))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hg_cont : ContinuousAt g (h_lim w₀) :=
        hg_diff.differentiableAt (isOpen_ball.mem_nhds hζ_ball) |>.continuousAt
      obtain ⟨δ_g, hδ_g, hg_lip⟩ := Metric.continuousAt_iff.mp hg_cont (ε / 2) (half_pos hε)
      have hev_ζ := Metric.tendsto_nhds.mp (hh_conv.tendsto_at hw₀V)
        (min (r_ζ / 2) δ_g) (lt_min (half_pos hr_ζ_pos) hδ_g)
      have hσK_mono : StrictMono (fun j ↦ σ j + K₀) :=
        fun a b hab ↦ Nat.add_lt_add_right (hσ_mono hab) K₀
      have hev_u := (Metric.tendstoUniformlyOn_iff.mp hunif_ζ (ε / 2) (half_pos hε)).filter_mono
        hσK_mono.tendsto_atTop
      filter_upwards [hev_ζ, hev_u] with j hj_ζ hj_u
      have hmem_cb : f_inv (σ j) w₀ ∈ Metric.closedBall (h_lim w₀) (r_ζ / 2) :=
        Metric.mem_closedBall.mpr (hj_ζ.trans_le (min_le_left _ _)).le
      have hd1 : dist (g (h_lim w₀)) (g (f_inv (σ j) w₀)) < ε / 2 := by
        rw [dist_comm]
        exact hg_lip (hj_ζ.trans_le (min_le_right _ _))
      have hd2 : dist (g (f_inv (σ j) w₀)) (g_seq (φ (σ j + K₀)) (f_inv (σ j) w₀)) < ε / 2 :=
        hj_u _ hmem_cb
      calc dist (g_seq (φ (σ j + K₀)) (f_inv (σ j) w₀)) (g (h_lim w₀))
          = dist (g (h_lim w₀)) (g_seq (φ (σ j + K₀)) (f_inv (σ j) w₀)) := dist_comm _ _
        _ ≤ dist (g (h_lim w₀)) (g (f_inv (σ j) w₀)) +
            dist (g (f_inv (σ j) w₀)) (g_seq (φ (σ j + K₀)) (f_inv (σ j) w₀)) :=
            dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add hd1 hd2
        _ = ε := add_halves ε
    have hev_id : (fun j ↦ g_seq (φ (σ j + K₀)) (f_inv (σ j) w₀)) = fun _ ↦ w₀ := by
      ext j
      dsimp only [f_inv]
      refine Function.invFunOn_eq ?_
      have hwimg : w₀ ∈ g_seq (φ (σ j + K₀)) '' Metric.ball (0 : ℂ) 1 := by
        rw [(hg (φ (σ j + K₀))).image_eq]
        exact hK₀ (σ j + K₀) (Nat.le_add_left K₀ (σ j)) (subset_closure hw₀V)
      exact hwimg
    rw [hev_id] at hgw₀
    exact ⟨h_lim w₀, hζ_ball, (tendsto_nhds_unique tendsto_const_nhds hgw₀).symm⟩
  have himg_eq : g '' Metric.ball 0 1 = Ω := Set.Subset.antisymm himg_sub_Ω hΩ_sub_img
  refine ⟨φ, g, hφ_mono, ⟨hg0, hg_diff, fun w hw ↦ himg_eq ▸ Set.mem_image_of_mem g hw, hg_inj,
    fun z hz ↦ himg_eq.symm ▸ hz⟩, hg_re_pos, hg_im0, hg_conv⟩

/-- **Convergence of conformal radii under Carathéodory kernel convergence:** if `(Ω_seq n, z₀)` are
eventually open, simply connected, and `≠ Set.univ` and converge in the Carathéodory kernel sense
to `(Ω, z₀)` with `Ω ≠ Set.univ`, then `(Ω, z₀)` is also simply connected and
`Complex.conformalRadius z₀ (Ω_seq n) → Complex.conformalRadius z₀ Ω`. -/
theorem tendsto_conformalRadius_of_tendstoCaratheodoryKernel
    {Ω_seq : ℕ → Set ℂ} {Ω : Set ℂ} {z₀ : ℂ}
    (hker : TendstoCaratheodoryKernel Ω_seq Ω z₀) (hΩ_ne : Ω ≠ Set.univ)
    (hseq_open : ∀ᶠ n in atTop, IsOpen (Ω_seq n))
    (hseq_sc : ∀ᶠ n in atTop, IsSimplyConnected (Ω_seq n))
    (hseq_ne : ∀ᶠ n in atTop, Ω_seq n ≠ Set.univ) :
    IsSimplyConnected Ω ∧
      Tendsto (fun n ↦ Complex.conformalRadius z₀ (Ω_seq n)) atTop
        (𝓝 (Complex.conformalRadius z₀ Ω)) := by
  have hev_z₀ : ∀ᶠ n in atTop, z₀ ∈ Ω_seq n := by
    filter_upwards [hker.2.2.2.1 {z₀} isCompact_singleton (Set.singleton_subset_iff.mpr hker.2.2.1)]
      with n hn using hn (Set.mem_singleton z₀)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (hseq_open.and (hseq_sc.and (hseq_ne.and hev_z₀)))
  have hex_f : ∀ k : ℕ, ∃ f : ℂ → ℂ, TauCeti.IsNormalizedRiemannMapOn f (Ω_seq (k + N₀)) z₀ :=
      fun k ↦ by
    obtain ⟨ho, hsc, hne, hz⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    exact TauCeti.exists_isNormalizedRiemannMapOn ho hsc hne hz
  choose f_shift hf_shift using hex_f
  let g_shift : ℕ → ℂ → ℂ := fun k ↦ Function.invFunOn (f_shift k) (Ω_seq (k + N₀))
  have hg_shift : ∀ k, Complex.HasConformalMap (g_shift k) (Ω_seq (k + N₀)) z₀ ∧
      0 < (deriv (g_shift k) 0).re ∧ (deriv (g_shift k) 0).im = 0 ∧
      (deriv (g_shift k) 0).re = Complex.conformalRadius z₀ (Ω_seq (k + N₀)) := fun k ↦ by
    obtain ⟨ho, _, _, _⟩ := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    obtain ⟨hconf, hdf_eq⟩ := hasConformalMap_invFunOn_of_isNormalizedRiemannMapOn (hf_shift k) ho
    have hd_inv : HasDerivAt (g_shift k) (deriv (f_shift k) z₀)⁻¹ 0 := by
      dsimp only [g_shift]
      rw [← (hf_shift k).map_base]
      exact TauCeti.hasDerivAt_invFunOn (hf_shift k).differentiableOn ho (hf_shift k).injOn
        (hf_shift k).base_mem
    have hdg0 : deriv (g_shift k) 0 = (Complex.conformalRadius z₀ (Ω_seq (k + N₀)) : ℂ) := by
      rw [hd_inv.deriv, hdf_eq, ← Complex.ofReal_inv, inv_inv]
    have hcr_pos : 0 < Complex.conformalRadius z₀ (Ω_seq (k + N₀)) := hconf.conformalRadius_pos
    exact ⟨hconf, by rw [hdg0, Complex.ofReal_re]; exact hcr_pos,
      by rw [hdg0, Complex.ofReal_im], by rw [hdg0, Complex.ofReal_re]⟩
  have hker_shift : TendstoCaratheodoryKernel (fun k ↦ Ω_seq (k + N₀)) Ω z₀ :=
    hker.subseq (fun a b hab ↦ Nat.add_lt_add_right hab N₀)
  obtain ⟨_, g₀, _, hg₀_conf, _, _, _⟩ := subsequential_limit_conformalMap_of_kernel hker_shift
    hΩ_ne (fun k ↦ (hg_shift k).1) (fun k ↦ ⟨(hg_shift k).2.1, (hg_shift k).2.2.1⟩)
  have hΩ_sc : IsSimplyConnected Ω := by
    rw [← hg₀_conf.image_eq]
    have hctr : ContractibleSpace (Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_ball_self one_pos⟩
    have hsc_ball : SimplyConnectedSpace (Metric.ball (0 : ℂ) 1) := inferInstance
    exact TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn isOpen_ball
      hsc_ball hg₀_conf.differentiableOn hg₀_conf.injOn
  refine ⟨hΩ_sc, ?_⟩
  suffices hshift_conv : Tendsto (fun k ↦ Complex.conformalRadius z₀ (Ω_seq (k + N₀))) atTop
      (𝓝 (Complex.conformalRadius z₀ Ω)) by
    exact (tendsto_add_atTop_iff_nat N₀).mp hshift_conv
  by_contra hnot_tendsto
  obtain ⟨U_nhds, hU_nhds, hfreq_out⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.mp
    hnot_tendsto
  obtain ⟨ψ₁, hψ₁_mono, hψ₁_out⟩ := extraction_of_frequently_atTop hfreq_out
  obtain ⟨ψ₂, g_lim, hψ₂_mono, hg_lim_conf, hre_lim_pos, him_lim_0, hconv_lim⟩ :=
    subsequential_limit_conformalMap_of_kernel (hker_shift.subseq hψ₁_mono) hΩ_ne
      (fun k ↦ (hg_shift (ψ₁ k)).1) (fun k ↦ ⟨(hg_shift (ψ₁ k)).2.1, (hg_shift (ψ₁ k)).2.2.1⟩)
  have hcr_lim : Complex.conformalRadius z₀ Ω = (deriv g_lim 0).re := by
    rw [hg_lim_conf.conformalRadius_eq_norm_deriv]
    have hc : deriv g_lim 0 = ((deriv g_lim 0).re : ℂ) := by
      apply Complex.ext <;> simp [him_lim_0]
    conv_lhs => rw [hc]
    rw [Complex.norm_real, Real.norm_of_nonneg hre_lim_pos.le]
  have hd_conv : Tendsto (fun j ↦ (deriv (g_shift (ψ₁ (ψ₂ j))) 0).re) atTop
      (𝓝 (deriv g_lim 0).re) :=
    (Complex.continuous_re.tendsto _).comp
      (((hconv_lim.deriv (Eventually.of_forall fun j ↦ (hg_shift (ψ₁ (ψ₂ j))).1.differentiableOn)
        isOpen_ball).tendsto_at (Metric.mem_ball_self one_pos)))
  have hcr_sub : Tendsto (fun j ↦ Complex.conformalRadius z₀ (Ω_seq (ψ₁ (ψ₂ j) + N₀))) atTop
      (𝓝 (Complex.conformalRadius z₀ Ω)) := by
    rw [hcr_lim]
    exact hd_conv.congr fun j ↦ (hg_shift (ψ₁ (ψ₂ j))).2.2.2
  obtain ⟨j₀, hj₀⟩ := (hcr_sub.eventually hU_nhds).exists
  exact hψ₁_out (ψ₂ j₀) hj₀

/-- **Carathéodory's Kernel Convergence Theorem for Normalized Riemann Maps:** if `(Ω_seq n, z₀)`
converge in the Carathéodory kernel sense to `(Ω, z₀)` with `Ω ≠ Set.univ`, `f` is the normalized
Riemann map of `(Ω, z₀)`, and eventually `Ω_seq n` is open and `f_seq n` is the normalized Riemann
map of `(Ω_seq n, z₀)`, then `f_seq n → f` locally uniformly on `Ω` and
`deriv (f_seq n) z₀ → deriv f z₀`. -/
theorem tendstoLocallyUniformlyOn_of_tendstoCaratheodoryKernel
    {Ω_seq : ℕ → Set ℂ} {Ω : Set ℂ} {z₀ : ℂ} {f_seq : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hker : TendstoCaratheodoryKernel Ω_seq Ω z₀) (hΩ_ne : Ω ≠ Set.univ)
    (hseq_open : ∀ᶠ n in atTop, IsOpen (Ω_seq n))
    (hf_seq : ∀ᶠ n in atTop, TauCeti.IsNormalizedRiemannMapOn (f_seq n) (Ω_seq n) z₀)
    (hf : TauCeti.IsNormalizedRiemannMapOn f Ω z₀) :
    TendstoLocallyUniformlyOn f_seq f atTop Ω ∧
      Tendsto (fun n ↦ deriv (f_seq n) z₀) atTop (𝓝 (deriv f z₀)) := by
  have hΩo : IsOpen Ω := hker.1
  have hloc : TendstoLocallyUniformlyOn f_seq f atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩo]
    intro K hKΩ hK
    by_contra hnot_unif
    rw [Metric.tendstoUniformlyOn_iff] at hnot_unif
    push Not at hnot_unif
    obtain ⟨ε, hε_pos, hfreq_ε⟩ := hnot_unif
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (hseq_open.and (hf_seq.and (hker.2.2.2.1 K hK hKΩ)))
    have hfreq_shift : ∃ᶠ k in atTop, ∃ x ∈ K, ε ≤ dist (f x) (f_seq (k + N₀) x) := by
      rw [Filter.Frequently] at hfreq_ε ⊢
      intro hev_lt
      obtain ⟨M, hM⟩ := eventually_atTop.mp hev_lt
      exact hfreq_ε (eventually_atTop.mpr ⟨M + N₀, fun m hm ↦ by
        simpa [Nat.sub_add_cancel (by omega : N₀ ≤ m)] using hM (m - N₀) (by omega)⟩)
    obtain ⟨ψ₁, hψ₁_mono, hψ₁_bad⟩ := extraction_of_frequently_atTop hfreq_shift
    let g_sub : ℕ → ℂ → ℂ := fun k ↦
      Function.invFunOn (f_seq (ψ₁ k + N₀)) (Ω_seq (ψ₁ k + N₀))
    have hg_sub : ∀ k, Complex.HasConformalMap (g_sub k) (Ω_seq (ψ₁ k + N₀)) z₀ ∧
        0 < (deriv (g_sub k) 0).re ∧ (deriv (g_sub k) 0).im = 0 := fun k ↦ by
      obtain ⟨ho, hfn, _⟩ := hN₀ (ψ₁ k + N₀) (Nat.le_add_left N₀ (ψ₁ k))
      obtain ⟨hconf, hdf_eq⟩ := hasConformalMap_invFunOn_of_isNormalizedRiemannMapOn hfn ho
      have hd_inv : HasDerivAt (g_sub k) (deriv (f_seq (ψ₁ k + N₀)) z₀)⁻¹ 0 := by
        dsimp only [g_sub]; rw [← hfn.map_base]
        exact TauCeti.hasDerivAt_invFunOn hfn.differentiableOn ho hfn.injOn hfn.base_mem
      have hdg0 : deriv (g_sub k) 0 = (Complex.conformalRadius z₀ (Ω_seq (ψ₁ k + N₀)) : ℂ) := by
        rw [hd_inv.deriv, hdf_eq, ← Complex.ofReal_inv, inv_inv]
      exact ⟨hconf, by rw [hdg0, Complex.ofReal_re]; exact hconf.conformalRadius_pos,
        by rw [hdg0, Complex.ofReal_im]⟩
    have hker_sub : TendstoCaratheodoryKernel (fun k ↦ Ω_seq (ψ₁ k + N₀)) Ω z₀ :=
      hker.subseq (fun a b hab ↦ Nat.add_lt_add_right (hψ₁_mono hab) N₀)
    obtain ⟨ψ₂, g_lim, hψ₂_mono, hg_lim_conf, hre_lim_pos, him_lim_0, hconv_g⟩ :=
      subsequential_limit_conformalMap_of_kernel hker_sub hΩ_ne
        (fun k ↦ (hg_sub k).1) (fun k ↦ ⟨(hg_sub k).2.1, (hg_sub k).2.2⟩)
    obtain ⟨δ_K, hδ_K_pos, hcthick_sub⟩ := hK.exists_cthickening_subset_open hΩo hKΩ
    set W_K : Set ℂ := Metric.thickening δ_K K
    have hK_sub_WK : K ⊆ W_K := Metric.self_subset_thickening hδ_K_pos K
    have hf_lim_norm :
        TauCeti.IsNormalizedRiemannMapOn (Function.invFunOn g_lim (Metric.ball 0 1)) Ω z₀ := by
      have hd_inv : HasDerivAt (Function.invFunOn g_lim (Metric.ball 0 1))
          (deriv g_lim 0)⁻¹ z₀ := by
        rw [← hg_lim_conf.apply_zero]
        exact TauCeti.hasDerivAt_invFunOn hg_lim_conf.differentiableOn isOpen_ball
          hg_lim_conf.injOn (Metric.mem_ball_self one_pos)
      have hc : deriv g_lim 0 = ((deriv g_lim 0).re : ℂ) := by
        apply Complex.ext <;> simp [him_lim_0]
      have hd_eq : deriv (Function.invFunOn g_lim (Metric.ball 0 1)) z₀ =
          (((deriv g_lim 0).re)⁻¹ : ℝ) := by
        rw [hd_inv.deriv, hc, ← Complex.ofReal_inv]
        rfl
      refine ⟨hker.2.2.1,
        by have h1 := DifferentiableOn.invFunOn hg_lim_conf.differentiableOn isOpen_ball
             hg_lim_conf.injOn
           rwa [hg_lim_conf.image_eq] at h1,
        ⟨hg_lim_conf.bijOn.surjOn.mapsTo_invFunOn,
          hg_lim_conf.image_eq ▸ Function.invFunOn_injOn_image g_lim (Metric.ball 0 1),
          fun w hw ↦ ⟨g_lim w, hg_lim_conf.mapsTo hw, hg_lim_conf.injOn.leftInvOn_invFunOn hw⟩⟩,
        by rw [← hg_lim_conf.apply_zero]
           exact hg_lim_conf.injOn.leftInvOn_invFunOn (Metric.mem_ball_self one_pos),
        Complex.lt_def.mpr ⟨by rw [hd_eq, Complex.ofReal_re]; exact inv_pos.mpr hre_lim_pos,
          by rw [hd_eq, Complex.ofReal_im]; simp⟩⟩
    have hfeq_lim : Set.EqOn (Function.invFunOn g_lim (Metric.ball 0 1)) f Ω :=
      hf_lim_norm.eqOn hf hΩo
    have hψ12_mono : StrictMono (fun j ↦ ψ₁ (ψ₂ j) + N₀) :=
      fun a b hab ↦ Nat.add_lt_add_right (hψ₁_mono (hψ₂_mono hab)) N₀
    obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp
      ((hker.2.2.2.1 _ hK.cthickening hcthick_sub).filter_mono hψ12_mono.tendsto_atTop)
    let F_sub : ℕ → ℂ → ℂ := fun m ↦ f_seq (ψ₁ (ψ₂ (m + J₀)) + N₀)
    have hF_diff : ∀ m, DifferentiableOn ℂ (F_sub m) W_K := fun m ↦ by
      obtain ⟨_, hfn, _⟩ := hN₀ (ψ₁ (ψ₂ (m + J₀)) + N₀) (Nat.le_add_left N₀ _)
      exact hfn.differentiableOn.mono
        (Set.Subset.trans (Metric.thickening_subset_cthickening δ_K K)
          (hJ₀ (m + J₀) (Nat.le_add_left J₀ m)))
    have hF_maps : ∀ m, Set.MapsTo (F_sub m) W_K (Metric.ball 0 1) := fun m z hz ↦ by
      obtain ⟨_, hfn, _⟩ := hN₀ (ψ₁ (ψ₂ (m + J₀)) + N₀) (Nat.le_add_left N₀ _)
      exact hfn.mapsTo
        (hJ₀ (m + J₀) (Nat.le_add_left J₀ m) (Metric.thickening_subset_cthickening δ_K K hz))
    have hF_bdd : TauCeti.IsLocallyBoundedOn F_sub W_K :=
      TauCeti.isLocallyBoundedOn_of_forall_norm_le (C := 1) fun m z hz ↦
        (mem_ball_zero_iff.mp (hF_maps m hz)).le
    obtain ⟨σ, f_lim, hσ_mono, _, hf_lim_conv⟩ :=
      TauCeti.montel Metric.isOpen_thickening hF_diff hF_bdd
    have hpt_K : ∀ x ∈ K, Tendsto (fun m ↦ F_sub (σ m) x) atTop (𝓝 (f x)) := by
      intro x hxK
      have hxΩ : x ∈ Ω := hKΩ hxK
      set ζ_x : ℂ := Function.invFunOn g_lim (Metric.ball 0 1) x
      have hζ_eq_fx : ζ_x = f x := hfeq_lim hxΩ
      have hζ_mem : ζ_x ∈ Metric.ball (0 : ℂ) 1 :=
        hg_lim_conf.bijOn.surjOn.mapsTo_invFunOn hxΩ
      have hg_ζ : g_lim ζ_x = x := by
        dsimp only [ζ_x]
        refine Function.invFunOn_eq ?_
        have hximg : x ∈ g_lim '' Metric.ball (0 : ℂ) 1 := by
          rw [hg_lim_conf.image_eq]; exact hxΩ
        exact hximg
      have hnc : ¬ ∀ w ∈ Metric.ball (0 : ℂ) 1, g_lim w = x := by
        intro hall
        have h0 := hall 0 (Metric.mem_ball_self one_pos)
        have hhalf := hall (1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
        have heq := hg_lim_conf.injOn (Metric.mem_ball_self one_pos)
          (by rw [mem_ball_zero_iff]; norm_num) (h0.trans hhalf.symm)
        norm_num at heq
      rw [Metric.tendsto_nhds]
      intro η hη
      have hhurw := TauCeti.hurwitz_eventually_exists_eq isOpen_ball
        (convex_ball 0 1).isPreconnected
        (Eventually.of_forall fun k ↦ (hg_sub (ψ₂ k)).1.differentiableOn)
        hconv_g hζ_mem hg_ζ hnc hη
      have hσJ_mono : StrictMono (fun m ↦ σ m + J₀) :=
        fun a b hab ↦ Nat.add_lt_add_right (hσ_mono hab) J₀
      filter_upwards [hhurw.filter_mono hσJ_mono.tendsto_atTop]
        with m ⟨ζ_m, ⟨hζm_ball, hζm_dist⟩, hgm_eq⟩
      obtain ⟨_, hfn, _⟩ := hN₀ (ψ₁ (ψ₂ (σ m + J₀)) + N₀) (Nat.le_add_left N₀ _)
      have hfm_eq : F_sub (σ m) x = ζ_m := by
        rw [← hgm_eq]
        dsimp only [F_sub, g_sub]
        refine Function.invFunOn_eq ?_
        have hζimg : ζ_m ∈ f_seq (ψ₁ (ψ₂ (σ m + J₀)) + N₀) '' Ω_seq (ψ₁ (ψ₂ (σ m + J₀)) + N₀) := by
          rw [hfn.image_eq]; exact hζm_ball
        exact hζimg
      rwa [hfm_eq, ← hζ_eq_fx]
    have hflim_eq : Set.EqOn f_lim f K := fun x hxK ↦
      tendsto_nhds_unique (hf_lim_conv.tendsto_at (hK_sub_WK hxK)) (hpt_K x hxK)
    have hunif_K : TendstoUniformlyOn (fun m ↦ F_sub (σ m)) f atTop K :=
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
        (hf_lim_conv.mono hK_sub_WK)).congr_right hflim_eq
    obtain ⟨m₀, hm₀⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif_K ε hε_pos).exists
    obtain ⟨x_bad, hx_bad_K, hdist_ge⟩ := hψ₁_bad (ψ₂ (σ m₀ + J₀))
    exact not_lt_of_ge hdist_ge (hm₀ x_bad hx_bad_K)
  refine ⟨hloc, ?_⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩo z₀ hker.2.2.1
  have hcb : Metric.closedBall z₀ (r₀ / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  have hev_d : ∀ᶠ n in atTop, DifferentiableOn ℂ (f_seq n) (Metric.ball z₀ (r₀ / 2)) := by
    filter_upwards [hf_seq, hker.2.2.2.1 _ (isCompact_closedBall z₀ (r₀ / 2)) hcb] with n hfn hsub
    exact hfn.differentiableOn.mono (Metric.ball_subset_closedBall.trans hsub)
  exact ((hloc.mono (Metric.ball_subset_closedBall.trans hcb)).deriv hev_d isOpen_ball).tendsto_at
    (Metric.mem_ball_self (half_pos hr₀_pos))

end Papers.arxiv_2011_15022
