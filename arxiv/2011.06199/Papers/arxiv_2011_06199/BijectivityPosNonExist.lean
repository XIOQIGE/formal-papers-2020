module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideto Nakashima, Piotr Graczyk, "Analysis
   on Lambert-Tsallis functions", arXiv:2011.06199 (v1), https://arxiv.org/abs/2011.06199. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06199.BijectivityNegGamma
public import Papers.arxiv_2011_06199.OmegaFiniteHigh
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-Existence and Non-Bijectivity for Positive Coupling at Finite Deformation Parameter

Complete non-existence of the main branch $W_{\kappa,\gamma}$ and failure of bijectivity on
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ for finite $\kappa > 0$ ($\kappa \neq 1$) in both
failing positive-coupling regimes:
1. $\kappa > 1$ and $\Delta_{\kappa,\gamma} < 0$ (including $\mathcal{S} = \emptyset$,
   $\alpha_1 \in \Omega_{\kappa,\gamma} \cap \mathbb{C}^+$, and the upper-half-plane boundary
   image $(-\infty, 0)$);
2. $0 < \kappa < 1$ and $\gamma > 0$ (covering all three subcases $0 < \gamma\kappa < 1$,
   $\gamma\kappa = 1$, and $\gamma\kappa > 1$).

Formalized from Hideto Nakashima and Piotr Graczyk, *Analysis on Lambert-Tsallis functions*
(`arXiv:2011.06199v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06199.realSlice_coe_of_gt_one_disc_neg`,
  `Papers.arxiv_2011_06199.cutSetS_coe_of_gt_one_disc_neg`,
  `Papers.arxiv_2011_06199.not_hasMainBranch_coe_of_gt_one_disc_neg`: real slice
  $(-\kappa, -1/\gamma) \cup (-1/\gamma, \infty)$, empty branch cut $\mathcal{S} = \emptyset$,
  and non-existence of the main branch when $\kappa > 1$ and $\Delta_{\kappa,\gamma} < 0$.
* `Papers.arxiv_2011_06199.quadAlpha1_mem_omegaUpper_coe_of_gt_one_disc_neg`,
  `Papers.arxiv_2011_06199.not_injOn_omegaUpper_coe_of_gt_one_disc_neg`,
  `Papers.arxiv_2011_06199.not_bijOn_omegaUpper_coe_of_gt_one_disc_neg`,
  `Papers.arxiv_2011_06199.image_frontier_omegaDomain_coe_of_gt_one_disc_neg`: interior critical
  point $\alpha_1 \in \Omega_{\kappa,\gamma} \cap \mathbb{C}^+$, non-injectivity and
  non-bijectivity on the upper slice, and boundary image $(-\infty, 0)$.
* `Papers.arxiv_2011_06199.cutSetS_coe_of_lt_one_mul_ge_one`,
  `Papers.arxiv_2011_06199.mapsTo_omegaUpper_coe_of_lt_one_pos`,
  `Papers.arxiv_2011_06199.isPreconnected_omegaUpper_coe_of_lt_one_pos`,
  `Papers.arxiv_2011_06199.not_hasMainBranch_coe_of_lt_one_pos`,
  `Papers.arxiv_2011_06199.not_bijOn_omegaUpper_coe_of_lt_one_pos`: empty cut set for
  $\gamma\kappa \ge 1$, upper-half-plane mapping and connectedness, and unified non-existence and
  non-bijectivity for all $0 < \kappa < 1$ and $\gamma > 0$.

## Source correspondence

* Section 1.2, Remark 1.3 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 316–323).
* Section 4.2, Case (4), Lemma 4.4(4), and Section 4.2.4
  (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 2042–2047 and 2212–2264).
-/

public section

namespace Papers.arxiv_2011_06199

open Filter Function Set
open scoped Topology ComplexConjugate

/-! ### Shared Real-Axis and Polar Helpers -/

private noncomputable def fRealPos (k γ x : ℝ) : ℝ := x / (1 + γ * x) * (1 + x / k) ^ k

private lemma one_add_mul_ne_zero_of_im_pos {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : 0 < z.im) :
    1 + (γ : ℂ) * z ≠ 0 := fun h0 ↦ by
  have him0 := congr_arg Complex.im h0
  rw [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, zero_add, Complex.zero_im] at him0
  exact (mul_pos hγ hz).ne' him0

private lemma tsallisFun_coe_ofReal_eq {k γ x : ℝ} (hx : 0 < 1 + x / k) :
    tsallisFun (k : WithTop ℝ) γ (x : ℂ) = ((fRealPos k γ x : ℝ) : ℂ) := by
  have hpow : (1 + (x : ℂ) / (k : ℂ)) ^ (k : ℂ) = (((1 + x / k) ^ k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow hx.le]
  rw [tsallisFun_coe, hpow]; dsimp [fRealPos]; push_cast; rfl

private lemma continuousOn_fRealPos {k γ : ℝ} {s : Set ℝ}
    (hs_pos : ∀ x ∈ s, 0 < 1 + x / k) (hs_den : ∀ x ∈ s, 1 + γ * x ≠ 0) :
    ContinuousOn (fRealPos k γ) s :=
  (continuousOn_id.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    hs_den).mul fun x hx ↦
    ((Real.continuousAt_rpow_const (1 + x / k) k (Or.inl (hs_pos x hx).ne')).comp
      (f := fun t : ℝ ↦ 1 + t / k)
      (by fun_prop : Continuous fun t : ℝ ↦ 1 + t / k).continuousAt).continuousWithinAt

private lemma tendsto_fRealPos_atTop {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) :
    Tendsto (fRealPos k γ) atTop atTop := by
  have hpow : Tendsto (fun x : ℝ ↦ (1 + x / k) ^ k) atTop atTop :=
    (tendsto_rpow_atTop hk).comp
      (tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const hk))
  refine tendsto_atTop_mono' atTop ?_ (hpow.const_mul_atTop (by positivity : 0 < 1 / (2 * γ)))
  filter_upwards [eventually_ge_atTop (1 / γ)] with x hx
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos one_pos hγ) hx
  have hγx : 1 ≤ γ * x := by
    have := mul_le_mul_of_nonneg_left hx hγ.le; rwa [mul_one_div_cancel hγ.ne'] at this
  have hrat : 1 / (2 * γ) ≤ x / (1 + γ * x) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  exact mul_le_mul_of_nonneg_right hrat (Real.rpow_pos_of_pos (by positivity) k).le

private lemma tendsto_fRealPos_pole_gt {k γ : ℝ} (hk : 0 < k) (ha : 1 < γ * k) :
    Tendsto (fRealPos k γ) (𝓝[>] (-1 / γ)) atBot := by
  have hγ : 0 < γ := pos_of_mul_pos_left (by linarith) hk.le
  let p : ℝ := -1 / γ
  have hkp : 0 < 1 + p / k := by
    dsimp [p]; rw [show 1 + -1 / γ / k = (γ * k - 1) / (γ * k) by field_simp [hγ.ne', hk.ne']; ring]
    exact div_pos (by linarith) (by linarith)
  let g : ℝ → ℝ := fun x ↦ (x / γ) * (1 + x / k) ^ k
  have hg_cont : ContinuousAt g p :=
    (continuous_id.div_const γ).continuousAt.mul
      ((Real.continuousAt_rpow_const (1 + p / k) k (Or.inl hkp.ne')).comp
        (f := fun t : ℝ ↦ 1 + t / k)
        (by fun_prop : Continuous fun t : ℝ ↦ 1 + t / k).continuousAt)
  have hg_neg : g p < 0 := by
    dsimp [g, p]; rw [show -1 / γ / γ = -(1 / γ ^ 2) by ring]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos one_pos (sq_pos_of_pos hγ)))
      (Real.rpow_pos_of_pos hkp k)
  have hid (x : ℝ) : fRealPos k γ x = g x * (x - p)⁻¹ := by
    dsimp [fRealPos, g, p]
    rw [show 1 + γ * x = γ * (x - -1 / γ) by field_simp [hγ.ne']; ring]
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have hsub_gt : Tendsto (fun x : ℝ ↦ x - p) (𝓝[>] p) (𝓝[>] 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x - p) (𝓝 p) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ x - p) := by fun_prop
      simpa [sub_self] using hc.tendsto p
    exact tendsto_nhdsWithin_iff.mpr
      ⟨h1.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx⟩
  exact ((hg_cont.tendsto.mono_left nhdsWithin_le_nhds).neg_mul_atTop hg_neg
    (tendsto_inv_nhdsGT_zero.comp hsub_gt)).congr fun x ↦ (hid x).symm

private lemma tendsto_fRealPos_pole_eq_one {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hγk : γ * k = 1) : Tendsto (fRealPos k γ) (𝓝[>] (-1 / γ)) atBot := by
  have hγ : 0 < γ := pos_of_mul_pos_left (by linarith) hk0.le
  rw [show -1 / γ = -k by field_simp [hγ.ne']; linarith]
  have hlin_gt : Tendsto (fun x : ℝ ↦ 1 + x / k) (𝓝[>] (-k)) (𝓝[>] 0) := by
    have h0 : 1 + (-k) / k = 0 := by field_simp [hk0.ne']; ring
    have h1 : Tendsto (fun x : ℝ ↦ 1 + x / k) (𝓝 (-k)) (𝓝 0) := by
      have hc : Continuous (fun x : ℝ ↦ 1 + x / k) := by fun_prop
      simpa [h0] using hc.tendsto (-k)
    exact tendsto_nhdsWithin_iff.mpr
      ⟨h1.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun x hx ↦ by
          rw [show 1 + x / k = (x + k) / k by field_simp [hk0.ne']; ring]
          exact div_pos (by linarith [Set.mem_Ioi.mp hx]) hk0⟩
  have hpow0 : Tendsto (fun u : ℝ ↦ u ^ (1 - k)) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun u hu ↦ Real.rpow_pos_of_pos hu (1 - k)⟩
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (1 - k) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith : 1 - k ≠ 0)] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  refine ((tendsto_id.mono_left nhdsWithin_le_nhds).neg_mul_atTop (neg_lt_zero.mpr hk0)
    (tendsto_inv_nhdsGT_zero.comp (hpow0.comp hlin_gt))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : -k < x)
  have hkx : 0 < 1 + x / k := by
    rw [show 1 + x / k = (x + k) / k by field_simp [hk0.ne']; ring]; exact div_pos (by linarith) hk0
  have hγx : 1 + γ * x = 1 + x / k := by
    have : γ = 1 / k := by field_simp [hk0.ne']; linarith
    rw [this]; ring
  dsimp [fRealPos]
  rw [hγx, show x / (1 + x / k) * (1 + x / k) ^ k =
    x * ((1 + x / k) ^ k / (1 + x / k) ^ (1 : ℝ)) by rw [Real.rpow_one]; ring,
    ← Real.rpow_sub hkx, show k - 1 = -(1 - k) by ring, Real.rpow_neg hkx.le]

private lemma surj_fRealPos_Ioi {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (ha : 1 ≤ γ * k)
    (hbot : Tendsto (fRealPos k γ) (𝓝[>] (-1 / γ)) atBot) :
    fRealPos k γ '' Ioi (-1 / γ) = Set.univ := by
  have hsub : ∀ x ∈ Ioi (-1 / γ), 0 < 1 + x / k ∧ 1 + γ * x ≠ 0 := fun x hx ↦ by
    have hp_ge : -k ≤ -1 / γ := by
      have : 1 / γ ≤ k := (div_le_iff₀ hγ).mpr (by linarith)
      rw [neg_div]; linarith
    have hkx : 0 < 1 + x / k := by
      rw [show 1 + x / k = (x + k) / k by field_simp [hk.ne']; ring]
      exact div_pos (by linarith [Set.mem_Ioi.mp hx]) hk
    have hγx : 0 < 1 + γ * x := by
      have := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hx) hγ
      rw [mul_div_cancel₀ (-1 : ℝ) hγ.ne'] at this; linarith
    exact ⟨hkx, hγx.ne'⟩
  have hcont := continuousOn_fRealPos (fun x hx ↦ (hsub x hx).1) (fun x hx ↦ (hsub x hx).2)
  have htop := tendsto_fRealPos_atTop hk hγ
  ext y; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨a, ha_gt, hfa⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (-1 / γ), x ∈ Ioi (-1 / γ))
    (hbot.eventually_lt_atBot y)).exists
  obtain ⟨b, hb_gt, hfb⟩ := (Filter.Eventually.and (eventually_gt_atTop a)
    (htop.eventually_gt_atTop y)).exists
  obtain ⟨x, hx_Icc, hfx⟩ := intermediate_value_Icc hb_gt.le
    (hcont.mono fun t ht ↦ lt_of_lt_of_le ha_gt ht.1) ⟨hfa.le, hfb.le⟩
  exact ⟨x, lt_of_lt_of_le ha_gt hx_Icc.1, hfx⟩

private lemma arg_pos_and_lt_pi_of_im_pos {k : ℝ} (hk : 0 < k) {z : ℂ} (hz : 0 < z.im) :
    0 < ‖1 + z / (k : ℂ)‖ ∧ (1 + z / (k : ℂ)).arg ∈ Ioo 0 Real.pi := by
  have him : 0 < (1 + z / (k : ℂ)).im := (shift_re_im k z).2 ▸ div_pos hz hk
  have hr : 0 < ‖1 + z / (k : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, Complex.zero_im] at him; exact lt_irrefl _ him
  have hsin : 0 < Real.sin (1 + z / (k : ℂ)).arg := by
    rw [Complex.sin_arg]; exact div_pos him hr
  have hpos : 0 < (1 + z / (k : ℂ)).arg := by
    by_contra! hle
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le]
  have hlt : (1 + z / (k : ℂ)).arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _)
    fun heq ↦ by rw [heq, Real.sin_pi] at hsin; exact lt_irrefl _ hsin
  exact ⟨hr, hpos, hlt⟩

private lemma polar_quad_eq_mul_roots' {k a θ r : ℝ} (ha : a ≠ 0) (hD : 0 ≤ polarDisc k a θ) :
    a * r ^ 2 + polarB k a θ * r + (a - 1) =
      a * (r - polarRMinus k a θ) * (r - polarRPlus k a θ) := by
  have hsq : Real.sqrt (polarDisc k a θ) ^ 2 = polarB k a θ ^ 2 - 4 * a * (a - 1) := by
    rw [Real.sq_sqrt hD, polarDisc_def]
  rw [polarRMinus_def, polarRPlus_def]; field_simp [ha]; linear_combination hsq

private lemma frontier_val_coe_of_quad_zero {k γ : ℝ} (hk : 0 < k) {z : ℂ}
    (hz : z ∈ domainF (k : WithTop ℝ) γ) (hr : 0 < ‖1 + z / (k : ℂ)‖)
    (hθ : (1 + z / (k : ℂ)).arg ∈ Ioo 0 (min Real.pi (Real.pi / k)))
    (hQ : (γ * k) * ‖1 + z / (k : ℂ)‖ ^ 2 +
      polarB k (γ * k) (1 + z / (k : ℂ)).arg * ‖1 + z / (k : ℂ)‖ + (γ * k - 1) = 0) :
    let r := ‖1 + z / (k : ℂ)‖
    let θ := (1 + z / (k : ℂ)).arg
    let u := -(r ^ k * (k * r * Real.sin θ) / (‖1 + (γ : ℂ) * z‖ ^ 2 * Real.sin (k * θ)))
    tsallisFun (k : WithTop ℝ) γ z = (u : ℂ) ∧ u < 0 := by
  intro r θ u
  have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
  have hsin_θ : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ_pi
  have hsin_kθ : 0 < Real.sin (k * θ) := Real.sin_pos_of_mem_Ioo ⟨mul_pos hk hθ.1,
    mul_comm θ k ▸ (lt_div_iff₀ hk).mp (hθ.2.trans_le (min_le_right _ _))⟩
  have hγz : 1 + (γ : ℂ) * z ≠ 0 := (mem_domainF_coe_iff_of_shiftedPolar hk hr
    (abs_lt.mpr ⟨by linarith [Real.pi_pos, hθ.1], hθ_pi.2⟩)).mp hz
  have hden_pos : 0 < ‖1 + (γ : ℂ) * z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hγz)
  have him0 : (tsallisFun (k : WithTop ℝ) γ z).im = 0 := by
    rw [tsallisFun_coe_im_polar hk hz hr hθ, hQ, mul_zero]
  have hz_eq := z_eq_of_shift hk z
  have hz_im : z.im = k * r * Real.sin θ := by
    conv_lhs => rw [hz_eq]; exact (polar_re_im k r θ).2
  have hw_ne : 1 + ((z.re : ℂ) + (z.im : ℂ) * Complex.I) / (k : ℂ) ≠ 0 := by
    rw [Complex.re_add_im]; exact norm_pos_iff.mp hr
  have hγz' : 1 + (γ : ℂ) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) ≠ 0 := by rwa [Complex.re_add_im]
  have hnorm_w : (1 + z.re / k) ^ 2 + (z.im / k) ^ 2 = r ^ 2 := by
    dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply, (shift_re_im k z).1, (shift_re_im k z).2]
    ring
  have hnorm_den : (1 + γ * z.re) ^ 2 + γ ^ 2 * z.im ^ 2 = ‖1 + (γ : ℂ) * z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.add_im,
      Complex.one_im, zero_add, Complex.im_ofReal_mul]; ring
  have harg_eq : argShift k z.re z.im = θ := by rw [argShift_def, Complex.re_add_im]
  have hF_zero : implicitFOffAxis (k : WithTop ℝ) γ z.re z.im = 0 := by
    have hpol : implicitFOffAxis (k : WithTop ℝ) γ z.re z.im =
        k * ((γ * k) * r ^ 2 + polarB k (γ * k) θ * r + (γ * k - 1)) := by
      conv_lhs => rw [congr_arg Complex.re hz_eq, congr_arg Complex.im hz_eq]
      exact implicitFOffAxis_polar_eq (γ := γ) hk hr hθ_pi
    rw [hpol, hQ, mul_zero]
  have hquad_re : z.re + γ * z.re ^ 2 + γ * z.im ^ 2 =
      -z.im * (Real.cos (k * θ) / Real.sin (k * θ)) := by
    rw [implicitFOffAxis_coe, harg_eq] at hF_zero; linarith
  have hre : (tsallisFun (k : WithTop ℝ) γ z).re = u := by
    conv_lhs => rw [← Complex.re_add_im z, tsallisFun_re_eq hw_ne hγz', hnorm_w,
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      show ((2 : ℕ) : ℝ) * (k / 2) = k by norm_num; ring, hnorm_den, harg_eq, hquad_re]
    have htrig : (-z.im * (Real.cos (k * θ) / Real.sin (k * θ))) * Real.cos (k * θ) -
        z.im * Real.sin (k * θ) = -z.im / Real.sin (k * θ) := by
      field_simp [hsin_kθ.ne']; linear_combination -z.im * Real.cos_sq_add_sin_sq (k * θ)
    rw [htrig, hz_im]; dsimp [u, r]; ring
  exact ⟨Complex.ext (hre.trans (Complex.ofReal_re u).symm) (him0.trans (Complex.ofReal_im u).symm),
    neg_lt_zero.mpr (div_pos (mul_pos (Real.rpow_pos_of_pos hr k) (by positivity))
      (mul_pos hden_pos hsin_kθ))⟩

/-! ### Part 1: $\kappa > 1$ and $\Delta_{\kappa,\gamma} < 0$ -/

/-- Real slice $\Omega_{\kappa,\gamma} \cap \mathbb{R} = (-\kappa, -1/\gamma) \cup
(-1/\gamma, \infty)$ for $\kappa > 1$ and $\Delta_{\kappa,\gamma} < 0$. -/
theorem realSlice_coe_of_gt_one_disc_neg {k γ : ℝ} (hk : 1 < k)
    (hD : quadDisc (k : WithTop ℝ) γ < 0) :
    {x : ℝ | (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} = {x : ℝ | -k < x ∧ x ≠ -1 / γ} := by
  have hk0 : 0 < k := by linarith
  have hD0 : polarDisc k (γ * k) 0 < 0 := (polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hD
  obtain ⟨ha, hθs, _, _, _, _, _, _⟩ := omegaThetaStarPos_spec hk hD0
  have hγ : 0 < γ := pos_of_mul_pos_left (by linarith) hk0.le
  have hΘ_lt : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  ext x; rw [Set.mem_ofPred_eq, omegaDomain_coe_of_gt_one_disc_neg hk hD]
  simp only [Set.mem_ofPred_eq]
  have hw_eq : 1 + (x : ℂ) / (k : ℂ) = ((1 + x / k : ℝ) : ℂ) := by push_cast; rfl
  constructor
  · rintro ⟨hd, hr, hθ, _⟩
    have hkx : 0 < 1 + x / k := by
      by_contra! hle; rcases eq_or_lt_of_le hle with h0 | hlt
      · rw [hw_eq, h0, Complex.ofReal_zero, norm_zero] at hr; exact lt_irrefl _ hr
      · rw [hw_eq, Complex.arg_eq_pi_iff.mpr ⟨hlt, rfl⟩, abs_of_pos Real.pi_pos] at hθ; linarith
    refine ⟨by nlinarith [div_mul_cancel₀ x hk0.ne'], fun heq ↦ ?_⟩
    have h0 : 1 + (γ : ℂ) * (x : ℂ) = 0 := by
      rw [heq]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hγ.ne']; ring
    exact ((mem_domainF_coe_iff_of_shiftedPolar hk0 hr (hθ.trans hΘ_lt)).mp hd) h0
  · rintro ⟨hneg_k, hne⟩
    have hkx : 0 < 1 + x / k := by
      rw [show 1 + x / k = (x + k) / k by field_simp [hk0.ne']; ring]
      exact div_pos (by linarith) hk0
    have hnorm : ‖1 + (x : ℂ) / (k : ℂ)‖ = 1 + x / k := by
      rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg hkx.le]
    have harg : (1 + (x : ℂ) / (k : ℂ)).arg = 0 := by
      rw [hw_eq, Complex.arg_ofReal_of_nonneg hkx.le]
    have hγx : 1 + (γ : ℂ) * (x : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
      exact fun h0 ↦ hne (by field_simp [hγ.ne']; linear_combination h0)
    exact ⟨(mem_domainF_coe_iff_of_shiftedPolar hk0 (hnorm ▸ hkx)
      (by rw [harg, abs_zero]; exact Real.pi_pos)).mpr hγx,
      hnorm ▸ hkx, by rw [harg, abs_zero]; exact div_pos Real.pi_pos hk0,
      fun hge ↦ absurd (by simpa [harg] using hge) (not_le.mpr hθs.1)⟩

/-- When $\kappa > 1$ and $\Delta_{\kappa,\gamma} < 0$, the real cut set $\mathcal{S}$ is empty. -/
theorem cutSetS_coe_of_gt_one_disc_neg {k γ : ℝ} (hk : 1 < k)
    (hD : quadDisc (k : WithTop ℝ) γ < 0) :
    cutSetS (k : WithTop ℝ) γ = ∅ := by
  have hk0 : 0 < k := by linarith
  have hD0 : polarDisc k (γ * k) 0 < 0 := (polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hD
  obtain ⟨ha, _, _, _, _, _, _, _⟩ := omegaThetaStarPos_spec hk hD0
  have hγ : 0 < γ := pos_of_mul_pos_left (by linarith) hk0.le
  have hsurj := surj_fRealPos_Ioi hk0 hγ ha.le (tendsto_fRealPos_pole_gt hk0 ha)
  ext y; simp only [mem_cutSetS_iff, mem_empty_iff_false, iff_false, not_not]
  obtain ⟨x, hx, hfx⟩ : y ∈ fRealPos k γ '' Ioi (-1 / γ) := hsurj.symm ▸ trivial
  have hneg_k : -k < x := by
    have : 1 / γ < k := (div_lt_iff₀ hγ).mpr (by linarith)
    rw [neg_div] at hx; linarith [Set.mem_Ioi.mp hx]
  have hkx : 0 < 1 + x / k := by
    rw [show 1 + x / k = (x + k) / k by field_simp [hk0.ne']; ring]; exact div_pos (by linarith) hk0
  have hmem : (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ := by
    change x ∈ {t : ℝ | (t : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ}
    rw [realSlice_coe_of_gt_one_disc_neg hk hD]; exact ⟨hneg_k, (Set.mem_Ioi.mp hx).ne'⟩
  exact ⟨x, hmem, by rw [tsallisFun_coe_ofReal_eq hkx, hfx]⟩

/-- When $\kappa > 1$ and $\Delta_{\kappa,\gamma} < 0$, no main branch $W_{\kappa,\gamma}$
exists. -/
theorem not_hasMainBranch_coe_of_gt_one_disc_neg {k γ : ℝ} (hk : 1 < k)
    (hD : quadDisc (k : WithTop ℝ) γ < 0) :
    ¬ HasMainBranch (k : WithTop ℝ) γ :=
  not_hasMainBranch_of_cutSetS_empty (by simp [(by linarith : (0 : ℝ) < k).ne'])
    (cutSetS_coe_of_gt_one_disc_neg hk hD)
    ⟨-1 / (γ : ℂ), neg_inv_gamma_notMem_domainF (k : WithTop ℝ)
      (quadAlpha_conj_of_disc_neg hD).1.ne'⟩

private lemma sin_mul_lt_mul_sin {k θ : ℝ} (hk : 1 < k) (hθ0 : 0 < θ)
    (hθ_le : k * θ ≤ Real.pi / 2) : Real.sin (k * θ) < k * Real.sin θ := by
  let g : ℝ → ℝ := fun t ↦ k * Real.sin t - Real.sin (k * t)
  have hderiv (t : ℝ) : HasDerivAt g (k * (Real.cos t - Real.cos (k * t))) t :=
    (((Real.hasDerivAt_sin t).const_mul k).sub
      ((Real.hasDerivAt_sin (k * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul k))).congr_deriv (by ring)
  have hmono : StrictMonoOn g (Icc 0 θ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 θ)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hderiv t).deriv]
    have hkt_lt : k * t < Real.pi := by nlinarith [ht.2, Real.pi_pos]
    have ht_lt_kt : t < k * t := by nlinarith [ht.1]
    exact mul_pos (by linarith) (sub_pos.mpr (Real.strictAntiOn_cos
      ⟨ht.1.le, (ht_lt_kt.trans hkt_lt).le⟩ ⟨(mul_pos (by linarith) ht.1).le, hkt_lt.le⟩ ht_lt_kt))
  have hpos : 0 < g θ := (by simp [g] : g 0 = 0) ▸ hmono ⟨le_rfl, hθ0.le⟩ ⟨hθ0.le, le_rfl⟩ hθ0
  dsimp [g] at hpos; linarith

/-- When $\kappa > 1$ and $\Delta_{\kappa,\gamma} < 0$, the upper-half-plane critical point
$\alpha_1$ lies in $\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ and satisfies
$f_{\kappa,\gamma}'(\alpha_1) = 0$. -/
theorem quadAlpha1_mem_omegaUpper_coe_of_gt_one_disc_neg {k γ : ℝ} (hk : 1 < k)
    (hD : quadDisc (k : WithTop ℝ) γ < 0) :
    quadAlpha1 (k : WithTop ℝ) γ ∈ omegaUpper (k : WithTop ℝ) γ ∧
      deriv (tsallisFun (k : WithTop ℝ) γ) (quadAlpha1 (k : WithTop ℝ) γ) = 0 := by
  have hk0 : 0 < k := by linarith
  set a := γ * k
  have hD0 : polarDisc k a 0 < 0 := (polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hD
  obtain ⟨ha, hθs, hD_θs, _, hD_pos, _, _, _⟩ := omegaThetaStarPos_spec hk hD0
  obtain ⟨hγ, him1, _, _⟩ := quadAlpha_conj_of_disc_neg hD
  have h4ak : (k + 1) ^ 2 < 4 * a * k := by
    rw [quadDisc_coe] at hD
    have hmul : ((1 + 1 / k) ^ 2 - 4 * γ) * k ^ 2 < 0 :=
      mul_neg_of_neg_of_pos hD (sq_pos_of_pos hk0)
    have hid : ((1 + 1 / k) ^ 2 - 4 * γ) * k ^ 2 = (k + 1) ^ 2 - 4 * a * k := by
      dsimp [a]; field_simp [hk0.ne']
    linarith
  have hα1_eq : quadAlpha1 (k : WithTop ℝ) γ =
      ((-(1 + 1 / k) / (2 * γ) : ℝ) : ℂ) +
        ((Real.sqrt (-quadDisc (k : WithTop ℝ) γ) / (2 * γ) : ℝ) : ℂ) * Complex.I := by
    have hq := quadPoly_quadAlpha1_of_ne_zero (k : WithTop ℝ) hγ.ne'
    rw [quadPoly_coe] at hq
    set s : ℝ := Real.sqrt (-quadDisc (k : WithTop ℝ) γ)
    have hs_sq : (s : ℂ) ^ 2 = -((quadDisc (k : WithTop ℝ) γ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (neg_pos.mpr hD).le]; push_cast; rfl
    have hsq : (2 * (γ : ℂ) * quadAlpha1 (k : WithTop ℝ) γ + (1 + 1 / (k : ℂ))) ^ 2 =
        ((s : ℂ) * Complex.I) ^ 2 := by
      rw [mul_pow, Complex.I_sq, mul_neg_one, hs_sq, quadDisc_coe]
      push_cast; linear_combination 4 * (γ : ℂ) * hq
    have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · apply mul_left_cancel₀ (a := (2 : ℂ) * (γ : ℂ)) (mul_ne_zero two_ne_zero hγC)
      calc (2 * (γ : ℂ)) * quadAlpha1 (k : WithTop ℝ) γ
          = (2 * (γ : ℂ) * quadAlpha1 (k : WithTop ℝ) γ + (1 + 1 / (k : ℂ))) -
              (1 + 1 / (k : ℂ)) := by ring
        _ = (s : ℂ) * Complex.I - (1 + 1 / (k : ℂ)) := by rw [hpos]
        _ = (2 * (γ : ℂ)) * (((-(1 + 1 / k) / (2 * γ) : ℝ) : ℂ) +
              ((s / (2 * γ) : ℝ) : ℂ) * Complex.I) := by push_cast; field_simp [hγC]; ring
    · exfalso
      have himL : (2 * (γ : ℂ) * quadAlpha1 (k : WithTop ℝ) γ + (1 + 1 / (k : ℂ))).im =
          2 * γ * (quadAlpha1 (k : WithTop ℝ) γ).im := by
        rw [Complex.add_im, show (2 : ℂ) * (γ : ℂ) = ((2 * γ : ℝ) : ℂ) by push_cast; rfl,
          Complex.im_ofReal_mul, show (1 : ℂ) + 1 / (k : ℂ) = ((1 + 1 / k : ℝ) : ℂ) by
            push_cast; rfl, Complex.ofReal_im, add_zero]
      have himR : (-((s : ℂ) * Complex.I)).im = -s := by
        rw [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im]
        ring
      have him := (himL.symm.trans (congr_arg Complex.im hneg)).trans himR
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      nlinarith [mul_pos hγ him1]
  set w : ℂ := 1 + quadAlpha1 (k : WithTop ℝ) γ / (k : ℂ)
  have hw_re : w.re = 1 - (k + 1) / (2 * a * k) := by
    change (1 + quadAlpha1 (k : WithTop ℝ) γ / (k : ℂ)).re = _
    rw [(shift_re_im k _).1, hα1_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    dsimp [a]; field_simp [hk0.ne', hγ.ne']; ring
  have hnegD : -quadDisc (k : WithTop ℝ) γ = (4 * a * k - (k + 1) ^ 2) / k ^ 2 := by
    rw [quadDisc_coe]; dsimp [a]; field_simp [hk0.ne']; ring
  have hw_im : w.im = Real.sqrt (4 * a * k - (k + 1) ^ 2) / (2 * a * k) := by
    change (1 + quadAlpha1 (k : WithTop ℝ) γ / (k : ℂ)).im = _
    rw [(shift_re_im k _).2, hα1_eq]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    rw [hnegD, Real.sqrt_div (by linarith), Real.sqrt_sq hk0.le]
    dsimp [a]; field_simp [hk0.ne', hγ.ne']
  have hw_re_pos : 0 < w.re := by rw [hw_re, sub_pos, div_lt_one (by positivity)]; nlinarith
  have hw_im_pos : 0 < w.im := by
    rw [hw_im]; exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)
  set r := ‖w‖; set θ₁ := w.arg
  have hr_sq : r ^ 2 = (a - 1) / a := by
    dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im, ← pow_two, ← pow_two,
      div_pow, Real.sq_sqrt (by linarith)]
    field_simp [hk0.ne', (by linarith : a ≠ 0)]; ring
  have hr_pos : 0 < r := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, Complex.zero_im] at hw_im_pos; exact lt_irrefl _ hw_im_pos
  have hsin_pos : 0 < Real.sin θ₁ := by
    dsimp [θ₁]; rw [Complex.sin_arg]; exact div_pos hw_im_pos hr_pos
  have hcos_pos : 0 < Real.cos θ₁ := by
    dsimp [θ₁]; rw [Complex.cos_arg (norm_pos_iff.mp hr_pos)]; exact div_pos hw_re_pos hr_pos
  have hθ₁_pos : 0 < θ₁ := by
    by_contra! hle
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg w).le]
  have hθ₁_lt_pi : θ₁ < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi w) fun heq ↦ by
    rw [heq, Real.sin_pi] at hsin_pos; exact lt_irrefl _ hsin_pos
  have hθ₁_lt_half : θ₁ < Real.pi / 2 := by
    by_contra! hge
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (hθ₁_lt_pi.le.trans (by linarith [Real.pi_pos]))]
  have hrcos : r * Real.cos θ₁ = 1 - (k + 1) / (2 * a * k) := by
    rw [show r * Real.cos θ₁ = w.re from Complex.norm_mul_cos_arg w, hw_re]
  have hquad_r : (k + 1) * r ^ 2 - 2 * k * r * Real.cos θ₁ + (k - 1) = 0 := by
    have h1a : 1 / a = 1 - r ^ 2 := by rw [hr_sq]; field_simp [(by linarith : a ≠ 0)]; ring
    have hre' : 2 * k * (r * Real.cos θ₁) = 2 * k - (k + 1) * (1 / a) := by
      rw [hrcos]; field_simp [hk0.ne', (by linarith : a ≠ 0)]
    rw [h1a] at hre'; linarith
  have hksin_sq : k ^ 2 * Real.sin θ₁ ^ 2 ≤ 1 := by
    have h1 : 4 * k ^ 2 * r ^ 2 * Real.cos θ₁ ^ 2 - 4 * (k ^ 2 - 1) * r ^ 2 =
        ((k + 1) * r ^ 2 - (k - 1)) ^ 2 := by
      have h2k : 2 * k * r * Real.cos θ₁ = (k + 1) * r ^ 2 + (k - 1) := by linarith
      linear_combination (2 * k * r * Real.cos θ₁ + ((k + 1) * r ^ 2 + (k - 1))) * h2k
    have h2 : 0 ≤ (4 * k ^ 2 * Real.cos θ₁ ^ 2 - 4 * (k ^ 2 - 1)) * r ^ 2 := by
      linarith [sq_nonneg ((k + 1) * r ^ 2 - (k - 1))]
    have h3 := nonneg_of_mul_nonneg_left h2 (sq_pos_of_pos hr_pos)
    nlinarith only [h3, Real.cos_sq_add_sin_sq θ₁]
  have hksin_le : k * Real.sin θ₁ ≤ 1 := by
    nlinarith only [hksin_sq, sq_nonneg (k * Real.sin θ₁ - 1), mul_pos hk0 hsin_pos]
  have hθ₁_bound : θ₁ < Real.pi / (2 * k) := by
    have hlt : 2 / Real.pi * θ₁ < 1 / k :=
      (Real.mul_lt_sin hθ₁_pos hθ₁_lt_half).trans_le ((le_div_iff₀ hk0).mpr (by linarith))
    have h1 : 2 * θ₁ < Real.pi / k := by
      have := mul_lt_mul_of_pos_left hlt Real.pi_pos
      rwa [show Real.pi * (2 / Real.pi * θ₁) = 2 * θ₁ by field_simp [Real.pi_ne_zero],
        show Real.pi * (1 / k) = Real.pi / k by ring] at this
    rw [lt_div_iff₀ (by positivity : 0 < 2 * k)]
    linarith [(lt_div_iff₀ hk0).mp h1]
  have hθ₁_lt_pik : θ₁ < Real.pi / k :=
    hθ₁_bound.trans (div_lt_div_of_pos_left Real.pi_pos hk0 (by linarith))
  have hkθ₁_lt_half : k * θ₁ < Real.pi / 2 := by
    linarith [(lt_div_iff₀ (by positivity : 0 < 2 * k)).mp hθ₁_bound]
  have hk1θ₁_lt_pi : (k + 1) * θ₁ < Real.pi := by
    nlinarith only [hk, hkθ₁_lt_half, hθ₁_pos, Real.pi_pos,
      (lt_div_iff₀ (by positivity : 0 < 2 * k)).mp hθ₁_bound]
  have hsin_kθ : 0 < Real.sin (k * θ₁) :=
    Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hθ₁_pos, hkθ₁_lt_half.trans (by linarith [Real.pi_pos])⟩
  have hcos_kθ : 0 < Real.cos (k * θ₁) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hk0 hθ₁_pos, Real.pi_pos], hkθ₁_lt_half⟩
  have hsin_k1θ : 0 < Real.sin ((k + 1) * θ₁) :=
    Real.sin_pos_of_mem_Ioo ⟨mul_pos (by linarith) hθ₁_pos, hk1θ₁_lt_pi⟩
  have hsin_lt : Real.sin (k * θ₁) < k * Real.sin θ₁ :=
    sin_mul_lt_mul_sin hk hθ₁_pos hkθ₁_lt_half.le
  set ρ := ((k - 1) / k) * (Real.sin (k * θ₁) / Real.sin ((k + 1) * θ₁))
  have hsin_add : Real.sin ((k + 1) * θ₁) =
      Real.sin (k * θ₁) * Real.cos θ₁ + Real.cos (k * θ₁) * Real.sin θ₁ := by
    rw [show (k + 1) * θ₁ = k * θ₁ + θ₁ by ring, Real.sin_add]
  have hquad_ρ : (k + 1) * ρ ^ 2 - 2 * k * Real.cos θ₁ * ρ + (k - 1) =
      ((k - 1) / (k ^ 2 * Real.sin ((k + 1) * θ₁) ^ 2)) *
        (k ^ 2 * Real.sin θ₁ ^ 2 - Real.sin (k * θ₁) ^ 2) := by
    have hden_ne : k ^ 2 * Real.sin ((k + 1) * θ₁) ^ 2 ≠ 0 :=
      (mul_pos (sq_pos_of_pos hk0) (sq_pos_of_pos hsin_k1θ)).ne'
    have hnum : (k + 1) * ((k - 1) * Real.sin (k * θ₁)) ^ 2 -
        2 * k ^ 2 * (k - 1) * Real.cos θ₁ * Real.sin (k * θ₁) * Real.sin ((k + 1) * θ₁) +
        (k - 1) * k ^ 2 * Real.sin ((k + 1) * θ₁) ^ 2 =
        (k - 1) * (k ^ 2 * Real.sin θ₁ ^ 2 - Real.sin (k * θ₁) ^ 2) := by
      rw [hsin_add]
      linear_combination (k - 1) * k ^ 2 * Real.sin θ₁ ^ 2 * Real.cos_sq_add_sin_sq (k * θ₁) -
        (k - 1) * k ^ 2 * Real.sin (k * θ₁) ^ 2 * Real.cos_sq_add_sin_sq θ₁
    rw [div_mul_eq_mul_div, eq_div_iff hden_ne]
    calc ((k + 1) * ρ ^ 2 - 2 * k * Real.cos θ₁ * ρ + (k - 1)) *
          (k ^ 2 * Real.sin ((k + 1) * θ₁) ^ 2)
        = (k + 1) * ((k - 1) * Real.sin (k * θ₁)) ^ 2 -
          2 * k ^ 2 * (k - 1) * Real.cos θ₁ * Real.sin (k * θ₁) * Real.sin ((k + 1) * θ₁) +
          (k - 1) * k ^ 2 * Real.sin ((k + 1) * θ₁) ^ 2 := by
            dsimp [ρ]; field_simp [hk0.ne', hsin_k1θ.ne']
      _ = (k - 1) * (k ^ 2 * Real.sin θ₁ ^ 2 - Real.sin (k * θ₁) ^ 2) := hnum
  have hquad_ρ_pos : 0 < (k + 1) * ρ ^ 2 - 2 * k * Real.cos θ₁ * ρ + (k - 1) := by
    rw [hquad_ρ]
    exact mul_pos (div_pos (by linarith) (mul_pos (sq_pos_of_pos hk0) (sq_pos_of_pos hsin_k1θ)))
      (by nlinarith only [hsin_kθ, hsin_lt])
  have hρ_lt_mid : (k + 1) * ρ < k * Real.cos θ₁ := by
    have hid : k ^ 2 * Real.cos θ₁ * Real.sin ((k + 1) * θ₁) - (k ^ 2 - 1) * Real.sin (k * θ₁) =
        Real.sin (k * θ₁) * (1 - k ^ 2 * Real.sin θ₁ ^ 2) +
          k ^ 2 * Real.sin θ₁ * Real.cos θ₁ * Real.cos (k * θ₁) := by
      rw [hsin_add]; linear_combination k ^ 2 * Real.sin (k * θ₁) * Real.cos_sq_add_sin_sq θ₁
    have hnum_pos : 0 < k ^ 2 * Real.cos θ₁ * Real.sin ((k + 1) * θ₁) -
        (k ^ 2 - 1) * Real.sin (k * θ₁) :=
      hid ▸ add_pos_of_nonneg_of_pos (mul_nonneg hsin_kθ.le (by linarith)) (by positivity)
    dsimp [ρ]
    rw [show (k + 1) * ((k - 1) / k * (Real.sin (k * θ₁) / Real.sin ((k + 1) * θ₁))) =
      ((k ^ 2 - 1) * Real.sin (k * θ₁)) / (k * Real.sin ((k + 1) * θ₁)) by ring,
      div_lt_iff₀ (mul_pos hk0 hsin_k1θ)]
    linarith
  have hρ_lt_r : ρ < r := by
    have hprod_pos : 0 < (ρ - r) * ((k + 1) * (ρ + r) - 2 * k * Real.cos θ₁) := by
      linarith [show (ρ - r) * ((k + 1) * (ρ + r) - 2 * k * Real.cos θ₁) =
        ((k + 1) * ρ ^ 2 - 2 * k * Real.cos θ₁ * ρ + (k - 1)) -
        ((k + 1) * r ^ 2 - 2 * k * r * Real.cos θ₁ + (k - 1)) by ring]
    by_contra! hr_le
    have hneg : (k + 1) * (ρ + r) - 2 * k * Real.cos θ₁ < 0 := by
      nlinarith only [hk0, hρ_lt_mid, hr_le]
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ ρ - r) hneg.le]
  have hQ_pos : 0 < a * r ^ 2 + polarB k a θ₁ * r + (a - 1) := by
    rw [polarB_eq_sin_add hsin_kθ.ne']
    have h1 : a * r ^ 2 = a - 1 := by rw [hr_sq]; field_simp [(by linarith : a ≠ 0)]
    have h2 : 2 * a * r * Real.cos θ₁ = 2 * a - (k + 1) / k := by
      rw [mul_assoc, hrcos]; field_simp [hk0.ne', (by linarith : a ≠ 0)]
    have hQ_eq : a * r ^ 2 +
        (Real.sin ((k + 1) * θ₁) / Real.sin (k * θ₁) - 2 * a * Real.cos θ₁) * r + (a - 1) =
        r * (Real.sin ((k + 1) * θ₁) / Real.sin (k * θ₁)) - (k - 1) / k := by
      have hk_id : (k + 1) / k - 2 = -((k - 1) / k) := by field_simp [hk0.ne']; ring
      linear_combination h1 - h2 + hk_id
    rw [hQ_eq, sub_pos]
    have := mul_lt_mul_of_pos_right hρ_lt_r (div_pos hsin_k1θ hsin_kθ)
    dsimp [ρ] at this
    rwa [mul_assoc, div_mul_div_cancel₀ hsin_k1θ.ne', div_self hsin_kθ.ne', mul_one] at this
  have hdom : quadAlpha1 (k : WithTop ℝ) γ ∈ domainF (k : WithTop ℝ) γ := by
    have hΘ_lt : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
    exact (mem_domainF_coe_iff_of_shiftedPolar hk0 hr_pos
      (by change |θ₁| < Real.pi; rw [abs_of_pos hθ₁_pos]; exact hθ₁_lt_pik.trans hΘ_lt)).mpr
      (one_add_mul_ne_zero_of_im_pos hγ him1)
  have hmem : quadAlpha1 (k : WithTop ℝ) γ ∈ omegaUpper (k : WithTop ℝ) γ := by
    rw [mem_omegaUpper_iff, omegaDomain_coe_of_gt_one_disc_neg hk hD]
    refine ⟨⟨hdom, hr_pos, by change |θ₁| < Real.pi / k; rw [abs_of_pos hθ₁_pos]; exact hθ₁_lt_pik,
      fun hge ↦ ?_⟩, him1⟩
    change omegaThetaStarPos k a ≤ |θ₁| at hge; rw [abs_of_pos hθ₁_pos] at hge
    have hD_nn : 0 ≤ polarDisc k a θ₁ := (eq_or_lt_of_le hge).elim
      (fun e ↦ e ▸ hD_θs.ge) (fun hgt ↦ (hD_pos θ₁ ⟨hgt, hθ₁_lt_pik⟩).1.le)
    rw [polar_quad_eq_mul_roots' (by linarith) hD_nn] at hQ_pos
    change r < polarRMinus k a θ₁ ∨ polarRPlus k a θ₁ < r
    by_contra hmid; push Not at hmid
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ r - polarRMinus k a θ₁))
      (by linarith : r - polarRPlus k a θ₁ ≤ 0)]
  exact ⟨hmem, (deriv_tsallisFun_eq_zero_iff hdom him1.ne').mpr
    (quadPoly_quadAlpha1_of_ne_zero (k : WithTop ℝ) hγ.ne')⟩

/-- When $\kappa > 1$ and $\Delta_{\kappa,\gamma} < 0$, $f_{\kappa,\gamma}$ is not injective on
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$. -/
theorem not_injOn_omegaUpper_coe_of_gt_one_disc_neg {k γ : ℝ} (hk : 1 < k)
    (hD : quadDisc (k : WithTop ℝ) γ < 0) :
    ¬ Set.InjOn (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ) := by
  obtain ⟨hmem, hd0⟩ := quadAlpha1_mem_omegaUpper_coe_of_gt_one_disc_neg hk hD
  exact not_injOn_tsallisFun_of_deriv_eq_zero (omegaUpper_subset_domainF (k : WithTop ℝ) γ hmem)
    hd0 ((isOpen_omegaUpper (k : WithTop ℝ) γ).mem_nhds hmem)

/-- When $\kappa > 1$ and $\Delta_{\kappa,\gamma} < 0$, $f_{\kappa,\gamma}$ does not map
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ bijectively onto $\mathbb{C}^+$. -/
theorem not_bijOn_omegaUpper_coe_of_gt_one_disc_neg {k γ : ℝ} (hk : 1 < k)
    (hD : quadDisc (k : WithTop ℝ) γ < 0) :
    ¬ Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} :=
  fun hbij ↦ not_injOn_omegaUpper_coe_of_gt_one_disc_neg hk hD hbij.injOn

private lemma mapsTo_omegaUpper_coe_of_gt_one_disc_neg {k γ : ℝ} (hk : 1 < k)
    (hD : quadDisc (k : WithTop ℝ) γ < 0) :
    Set.MapsTo (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} := by
  have hk0 : 0 < k := by linarith
  have hΘ_lt : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hmin : min Real.pi (Real.pi / k) = Real.pi / k := min_eq_right hΘ_lt.le
  intro z hz
  have hposF : HasPositiveF (k : WithTop ℝ) γ z :=
    (interior_subset (connectedComponentIn_subset _ _ hz.1)).2
  have hz_om := hz.1; rw [omegaDomain_coe_of_gt_one_disc_neg hk hD] at hz_om
  obtain ⟨hr, hθ_pos, _⟩ := arg_pos_and_lt_pi_of_im_pos hk0 hz.2
  have hθ_lt : (1 + z / (k : ℂ)).arg < Real.pi / k := abs_of_pos hθ_pos ▸ hz_om.2.2.1
  have hQ_pos := (hasPositiveF_coe_polar_iff hk0 hr (hmin.symm ▸ hz_om.2.2.1)).mp hposF
  have hsin_kθ : 0 < Real.sin (k * (1 + z / (k : ℂ)).arg) :=
    Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hθ_pos,
      mul_comm (1 + z / (k : ℂ)).arg k ▸ (lt_div_iff₀ hk0).mp hθ_lt⟩
  have hγz : 1 + (γ : ℂ) * z ≠ 0 :=
    (mem_domainF_coe_iff_of_shiftedPolar hk0 hr (hz_om.2.2.1.trans hΘ_lt)).mp hz_om.1
  rw [Set.mem_ofPred_eq, tsallisFun_coe_im_polar hk0 hz_om.1 hr ⟨hθ_pos, hmin.symm ▸ hθ_lt⟩]
  exact mul_pos (div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hr k) hsin_kθ) hk0)
    (sq_pos_of_pos (norm_pos_iff.mpr hγz))) hQ_pos

/-- For $\kappa > 1$ and $\Delta_{\kappa,\gamma} < 0$, the upper-half-plane boundary image of
$\Omega_{\kappa,\gamma}$ under $f_{\kappa,\gamma}$ is the negative real ray $(-\infty, 0)$. -/
theorem image_frontier_omegaDomain_coe_of_gt_one_disc_neg {k γ : ℝ} (hk : 1 < k)
    (hD : quadDisc (k : WithTop ℝ) γ < 0) :
    tsallisFun (k : WithTop ℝ) γ ''
        (frontier (omegaDomain (k : WithTop ℝ) γ) ∩ {z : ℂ | 0 < z.im}) =
      ((↑) : ℝ → ℂ) '' Iio (0 : ℝ) := by
  have hk0 : 0 < k := by linarith
  set a := γ * k; set Θ := Real.pi / k; set θs := omegaThetaStarPos k a
  have hΘ_pos : 0 < Θ := div_pos Real.pi_pos hk0
  have hΘ_lt : Θ < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hmin : min Real.pi Θ = Θ := min_eq_right hΘ_lt.le
  have hD0 : polarDisc k a 0 < 0 := (polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hD
  obtain ⟨ha, hθs, hD_θs, _, hD_pos, _, _, hrM_zero⟩ := omegaThetaStarPos_spec hk hD0
  have hγ : 0 < γ := pos_of_mul_pos_left (by linarith) hk0.le
  have hrP_top : Tendsto (polarRPlus k a) (𝓝[<] Θ) atTop :=
    (tendsto_polar_asymptote_pos hk (by linarith)).1
  have hrM_θs_pos : 0 < polarRMinus k a θs := by
    have hlt_b : polarB k a θs < 0 := by
      have hsq : polarB k a θs ^ 2 = 4 * a * (a - 1) := by rw [polarDisc_def] at hD_θs; linarith
      have hne : polarB k a θs ≠ 0 := fun h0 ↦ by rw [h0] at hsq; nlinarith
      by_contra! hge
      have hcont_at : ContinuousAt (polarB k a) θs :=
        ((continuousOn_polarB_Ioo hk0).mono fun (t : ℝ) (ht : t ∈ Ioo 0 Θ) ↦
          ⟨by linarith [ht.1, hΘ_pos, hmin], hmin.symm ▸ ht.2⟩).continuousAt
          (Ioo_mem_nhds hθs.1 hθs.2)
      obtain ⟨t, ht_Ioo, ht_pos⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hθs.2)
        ((hcont_at.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (lt_mem_nhds (lt_of_le_of_ne hge hne.symm)))).exists
      linarith [(hD_pos t ht_Ioo).2.1]
    rw [polarRMinus_def, hD_θs, Real.sqrt_zero, sub_zero]
    exact div_pos (neg_pos.mpr hlt_b) (by linarith)
  have hr_eq_θs : polarRMinus k a θs = polarRPlus k a θs := by
    rw [polarRMinus_def, polarRPlus_def, hD_θs, Real.sqrt_zero, sub_zero, add_zero]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, ⟨⟨hz_cl, hz_nint⟩, him_pos⟩, rfl⟩
    rw [(isOpen_omegaDomain (k : WithTop ℝ) γ).interior_eq] at hz_nint
    obtain ⟨hr_pos, hθ_pos, hθ_lt_pi⟩ := arg_pos_and_lt_pi_of_im_pos hk0 him_pos
    set r := ‖1 + z / (k : ℂ)‖; set θ := (1 + z / (k : ℂ)).arg
    have hθ_le : θ ≤ Θ := by
      have habs := abs_arg_le_of_mem_closure hk0 hΘ_lt.le
        (fun u hu ↦ by rw [omegaDomain_coe_of_gt_one_disc_neg hk hD] at hu; exact hu.2.2.1)
        hr_pos hz_cl
      rwa [abs_of_pos hθ_pos] at habs
    have hθ_ne : θ ≠ Θ := fun hθ_eq ↦ by
      obtain ⟨t₀, ht₀_lt, ht₀_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
        (Filter.Eventually.and (Ioo_mem_nhdsLT hθs.2)
          (Filter.Eventually.and (hrM_zero.eventually (gt_mem_nhds (half_pos hr_pos)))
            (hrP_top.eventually_gt_atTop (2 * r))))
      have harg_cont : ContinuousAt (fun w : ℂ ↦ (1 + w / (k : ℂ)).arg) z :=
        (Complex.continuousAt_arg (shiftedPolar_mem_slitPlane hr_pos
          (by rw [abs_of_pos hθ_pos]; exact hθ_lt_pi))).comp (f := fun w : ℂ ↦ 1 + w / (k : ℂ))
          (by fun_prop : Continuous fun w : ℂ ↦ 1 + w / (k : ℂ)).continuousAt
      have hnorm_cont : ContinuousAt (fun w : ℂ ↦ ‖1 + w / (k : ℂ)‖) z :=
        (by fun_prop : Continuous fun w : ℂ ↦ ‖1 + w / (k : ℂ)‖).continuousAt
      obtain ⟨w, ⟨hw1, hw2, hw3⟩, hw_om⟩ := mem_closure_iff_nhds.mp hz_cl _
        (Filter.Eventually.and (hnorm_cont.eventually (lt_mem_nhds (half_lt_self hr_pos)))
          (Filter.Eventually.and (hnorm_cont.eventually (gt_mem_nhds (by linarith : r < 2 * r)))
            (harg_cont.eventually (lt_mem_nhds (show t₀ < θ from hθ_eq.symm ▸ ht₀_lt)))))
      rw [omegaDomain_coe_of_gt_one_disc_neg hk hD] at hw_om
      obtain ⟨hw_Ioo, hw_rM, hw_rP⟩ := ht₀_sub ⟨hw3, (abs_lt.mp hw_om.2.2.1).2⟩
      have hw_ge : θs ≤ |(1 + w / (k : ℂ)).arg| := by
        rw [abs_of_pos (hθs.1.trans hw_Ioo.1)]; exact hw_Ioo.1.le
      rcases hw_om.2.2.2 hw_ge with hlt | hgt <;> linarith
    have hθ_lt : θ < Θ := lt_of_le_of_ne hθ_le hθ_ne
    have hγz : 1 + (γ : ℂ) * z ≠ 0 := one_add_mul_ne_zero_of_im_pos hγ him_pos
    have hz_dom : z ∈ domainF (k : WithTop ℝ) γ :=
      (mem_domainF_coe_iff_of_shiftedPolar hk0 hr_pos
        (by rw [abs_of_pos hθ_pos]; exact hθ_lt_pi)).mpr hγz
    have him_f_nn : 0 ≤ (tsallisFun (k : WithTop ℝ) γ z).im := by
      have hcont_im := Complex.continuous_im.continuousAt.comp
        ((differentiableOn_tsallisFun (k : WithTop ℝ) γ).continuousOn.continuousAt
          ((isOpen_domainF (k : WithTop ℝ) γ).mem_nhds hz_dom))
      by_contra! hneg
      obtain ⟨w, ⟨hw_im, hw_fneg⟩, hw_om⟩ := mem_closure_iff_nhds.mp hz_cl _
        (Filter.Eventually.and ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him_pos)
          (hcont_im.eventually (gt_mem_nhds hneg)))
      exact not_lt.mpr hw_fneg.le (mapsTo_omegaUpper_coe_of_gt_one_disc_neg hk hD ⟨hw_om, hw_im⟩)
    have hθ_min : θ ∈ Ioo 0 (min Real.pi Θ) := ⟨hθ_pos, hmin.symm ▸ hθ_lt⟩
    have hsin_kθ : 0 < Real.sin (k * θ) :=
      Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hθ_pos, mul_comm θ k ▸ (lt_div_iff₀ hk0).mp hθ_lt⟩
    have hQ_nn : 0 ≤ a * r ^ 2 + polarB k a θ * r + (a - 1) := by
      rw [tsallisFun_coe_im_polar hk0 hz_dom hr_pos hθ_min] at him_f_nn
      exact nonneg_of_mul_nonneg_right him_f_nn
        (div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hr_pos k) hsin_kθ) hk0)
          (sq_pos_of_pos (norm_pos_iff.mpr hγz)))
    have hQ_np : a * r ^ 2 + polarB k a θ * r + (a - 1) ≤ 0 := by
      by_contra! hQ_pos; refine hz_nint ?_
      rw [omegaDomain_coe_of_gt_one_disc_neg hk hD]
      refine ⟨hz_dom, hr_pos, by rw [abs_of_pos hθ_pos]; exact hθ_lt, fun hge ↦ ?_⟩
      rw [abs_of_pos hθ_pos] at hge
      have hD_nn : 0 ≤ polarDisc k a θ := (eq_or_lt_of_le hge).elim
        (fun e ↦ e ▸ hD_θs.ge) (fun hgt ↦ (hD_pos θ ⟨hgt, hθ_lt⟩).1.le)
      rw [polar_quad_eq_mul_roots' (by linarith) hD_nn] at hQ_pos
      by_contra hmid; push Not at hmid
      linarith [mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ r - polarRMinus k a θ))
        (by linarith : r - polarRPlus k a θ ≤ 0)]
    obtain ⟨hf_eq, hf_neg⟩ :=
      frontier_val_coe_of_quad_zero hk0 hz_dom hr_pos hθ_min (le_antisymm hQ_np hQ_nn)
    exact ⟨_, hf_neg, hf_eq.symm⟩
  · rintro _ ⟨u, hu_neg, rfl⟩
    let cF (rF : ℝ → ℝ) (t : ℝ) : ℂ :=
      (k : ℂ) * ((rF t : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - 1)
    let φF (rF : ℝ → ℝ) (t : ℝ) : ℝ := -(rF t ^ k * (k * rF t * Real.sin t) /
      (‖1 + (γ : ℂ) * cF rF t‖ ^ 2 * Real.sin (k * t)))
    have hbranch (isP : Bool) {t : ℝ} (ht : t ∈ Ico θs Θ) :
        let rF := if isP then polarRPlus k a else polarRMinus k a
        cF rF t ∈ frontier (omegaDomain (k : WithTop ℝ) γ) ∩ {z : ℂ | 0 < z.im} ∧
          tsallisFun (k : WithTop ℝ) γ (cF rF t) = (φF rF t : ℂ) := by
      intro rF
      have ht_pos : 0 < t := hθs.1.trans_le ht.1
      have ht_pi : t ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], ht.2.trans hΘ_lt⟩
      have hD_nn : 0 ≤ polarDisc k a t := (eq_or_lt_of_le ht.1).elim
        (fun e ↦ e ▸ hD_θs.ge) (fun hgt ↦ (hD_pos t ⟨hgt, ht.2⟩).1.le)
      have hrM_pos : 0 < polarRMinus k a t := (eq_or_lt_of_le ht.1).elim
        (fun e ↦ e ▸ hrM_θs_pos) (fun hgt ↦ (hD_pos t ⟨hgt, ht.2⟩).2.2.1)
      have hrM_le_P : polarRMinus k a t ≤ polarRPlus k a t := (eq_or_lt_of_le ht.1).elim
        (fun e ↦ e ▸ hr_eq_θs.le) (fun hgt ↦ (hD_pos t ⟨hgt, ht.2⟩).2.2.2.le)
      have hr_pos : 0 < rF t := by cases isP <;> dsimp [rF] <;> linarith
      obtain ⟨_, hnr, harg⟩ := shift_of_polar hk0 hr_pos ht_pi
      have hc_im : 0 < (cF rF t).im := by
        dsimp [cF]; rw [(polar_re_im k (rF t) t).2]
        exact mul_pos (mul_pos hk0 hr_pos) (Real.sin_pos_of_mem_Ioo ⟨ht_pos, ht_pi.2⟩)
      have hc_dom : cF rF t ∈ domainF (k : WithTop ℝ) γ :=
        (mem_domainF_coe_iff_of_shiftedPolar hk0 (hnr ▸ hr_pos)
          (by rw [harg, abs_of_pos ht_pos]; exact ht_pi.2)).mpr
          (one_add_mul_ne_zero_of_im_pos hγ hc_im)
      have hQ0 : a * rF t ^ 2 + polarB k a t * rF t + (a - 1) = 0 := by
        rw [polar_quad_eq_mul_roots' (by linarith) hD_nn]; cases isP <;> dsimp [rF] <;> ring
      have hval : tsallisFun (k : WithTop ℝ) γ (cF rF t) = (φF rF t : ℂ) := by
        have h := (frontier_val_coe_of_quad_zero hk0 hc_dom (hnr ▸ hr_pos)
          (show (1 + cF rF t / (k : ℂ)).arg ∈ Ioo 0 (min Real.pi (Real.pi / k)) by
            rw [harg, hmin]; exact ⟨ht_pos, ht.2⟩)
          (by rwa [hnr, harg])).1
        rwa [hnr, harg] at h
      have hnot : cF rF t ∉ omegaDomain (k : WithTop ℝ) γ := by
        rw [omegaDomain_coe_of_gt_one_disc_neg hk hD]; rintro ⟨_, _, _, hi⟩
        have h2 := hi (by rw [harg, abs_of_pos ht_pos]; exact ht.1); rw [harg, hnr] at h2
        cases isP <;> dsimp [rF] at h2 <;> rcases h2 with hlt | hgt <;> linarith
      have hcl : cF rF t ∈ closure (omegaDomain (k : WithTop ℝ) γ) := by
        let s : ℝ := if isP then 1 else -1
        let g (ε : ℝ) : ℂ :=
          (k : ℂ) * (((rF t + s * ε : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - 1)
        have hg_tend : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (cF rF t)) := by
          have hg0 : g 0 = cF rF t := by dsimp [g, cF]; simp
          simpa [hg0] using ((by fun_prop : Continuous g).tendsto 0).mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto hg_tend ?_
        filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
        have hrε : 0 < rF t + s * ε := by cases isP <;> dsimp [s] <;> linarith [hε.1, hε.2]
        obtain ⟨_, hnrε, hargε⟩ := shift_of_polar hk0 hrε ht_pi
        have himε : 0 < (g ε).im := by
          dsimp [g]; rw [(polar_re_im k (rF t + s * ε) t).2]
          exact mul_pos (mul_pos hk0 hrε) (Real.sin_pos_of_mem_Ioo ⟨ht_pos, ht_pi.2⟩)
        rw [omegaDomain_coe_of_gt_one_disc_neg hk hD]
        refine ⟨(mem_domainF_coe_iff_of_shiftedPolar hk0 (hnrε ▸ hrε)
          (by rw [hargε, abs_of_pos ht_pos]; exact ht_pi.2)).mpr
            (one_add_mul_ne_zero_of_im_pos hγ himε),
          hnrε ▸ hrε, by rw [hargε, abs_of_pos ht_pos]; exact ht.2, fun _ ↦ ?_⟩
        rw [hargε, hnrε]
        cases isP
        · exact Or.inl (by dsimp [rF, s]; linarith [hε.1])
        · exact Or.inr (by dsimp [rF, s]; linarith [hε.1])
      rw [frontier, (isOpen_omegaDomain (k : WithTop ℝ) γ).interior_eq]
      exact ⟨⟨⟨hcl, hnot⟩, hc_im⟩, hval⟩
    have hcont_b : ContinuousOn (polarB k a) (Ico θs Θ) :=
      (continuousOn_polarB_Ioo hk0).mono fun t ht ↦
        ⟨by linarith [hθs.1, ht.1, hΘ_pos, hmin], hmin.symm ▸ ht.2⟩
    have hcont_D : ContinuousOn (polarDisc k a) (Ico θs Θ) :=
      (show polarDisc k a = fun t ↦ polarB k a t ^ 2 - 4 * a * (a - 1) from
        funext (polarDisc_def k a)) ▸ (hcont_b.pow 2).sub continuousOn_const
    have hcont_φ (rF : ℝ → ℝ) (hrF : ContinuousOn rF (Ico θs Θ))
        (hrF_pos : ∀ t ∈ Ico θs Θ, 0 < rF t) : ContinuousOn (φF rF) (Ico θs Θ) := by
      have hcF : ContinuousOn (cF rF) (Ico θs Θ) :=
        continuousOn_const.mul (((Complex.continuous_ofReal.comp_continuousOn hrF).mul
          (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)).continuousOn).sub
          continuousOn_const)
      have hrpow : ContinuousOn (fun t : ℝ ↦ rF t ^ k) (Ico θs Θ) := fun t ht ↦
        (Real.continuousAt_rpow_const (rF t) k (Or.inl (hrF_pos t ht).ne')).comp_continuousWithinAt
          (hrF t ht)
      refine ((hrpow.mul ((continuousOn_const.mul hrF).mul Real.continuous_sin.continuousOn)).div
        (((continuousOn_const.add (continuousOn_const.mul hcF)).norm.pow 2).mul
          (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (k * t)).continuousOn)
        fun t ht ↦ ?_).neg
      have ht_pos : 0 < t := hθs.1.trans_le ht.1
      have hsin_k : 0 < Real.sin (k * t) :=
        Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 ht_pos, mul_comm t k ▸ (lt_div_iff₀ hk0).mp ht.2⟩
      have him_pos : 0 < (cF rF t).im := by
        dsimp [cF]; rw [(polar_re_im k (rF t) t).2]
        exact mul_pos (mul_pos hk0 (hrF_pos t ht))
          (Real.sin_pos_of_mem_Ioo ⟨ht_pos, ht.2.trans hΘ_lt⟩)
      exact mul_ne_zero (sq_pos_of_pos (norm_pos_iff.mpr
        (one_add_mul_ne_zero_of_im_pos hγ him_pos))).ne' hsin_k.ne'
    have hφM_cont : ContinuousOn (φF (polarRMinus k a)) (Ico θs Θ) :=
      hcont_φ (polarRMinus k a)
        ((show polarRMinus k a = _ from funext (polarRMinus_def k a)) ▸
          (hcont_b.neg.sub (Real.continuous_sqrt.comp_continuousOn hcont_D)).div_const (2 * a))
        fun t ht ↦ (eq_or_lt_of_le ht.1).elim (fun e ↦ e ▸ hrM_θs_pos)
          (fun hgt ↦ (hD_pos t ⟨hgt, ht.2⟩).2.2.1)
    have hφP_cont : ContinuousOn (φF (polarRPlus k a)) (Ico θs Θ) :=
      hcont_φ (polarRPlus k a)
        ((show polarRPlus k a = _ from funext (polarRPlus_def k a)) ▸
          (hcont_b.neg.add (Real.continuous_sqrt.comp_continuousOn hcont_D)).div_const (2 * a))
        fun t ht ↦ (eq_or_lt_of_le ht.1).elim (fun e ↦ e ▸ (hr_eq_θs ▸ hrM_θs_pos))
          (fun hgt ↦ (hD_pos t ⟨hgt, ht.2⟩).2.2.1.trans (hD_pos t ⟨hgt, ht.2⟩).2.2.2)
    have hφ_eq_θs : φF (polarRMinus k a) θs = φF (polarRPlus k a) θs := by
      dsimp [φF, cF]; rw [hr_eq_θs]
    have hsinΘ : 0 < Real.sin Θ := Real.sin_pos_of_mem_Ioo ⟨hΘ_pos, hΘ_lt⟩
    rcases lt_trichotomy u (φF (polarRMinus k a) θs) with hlt | rfl | hgt_u
    · have htend_bot : Tendsto (φF (polarRPlus k a)) (𝓝[<] Θ) atBot := by
        rw [Filter.tendsto_atBot]; intro M
        have hsin_ev : ∀ᶠ t in 𝓝[<] Θ, Real.sin Θ / 2 < Real.sin t :=
          (Real.continuous_sin.tendsto Θ |>.mono_left nhdsWithin_le_nhds).eventually
            (lt_mem_nhds (half_lt_self hsinΘ))
        have hpow_top : Tendsto (fun t ↦ (k * (Real.sin Θ / 2) / (4 * a ^ 2)) *
            polarRPlus k a t ^ (k - 1)) (𝓝[<] Θ) atTop :=
          ((tendsto_rpow_atTop (sub_pos.mpr hk)).comp hrP_top).const_mul_atTop (by positivity)
        filter_upwards [Ioo_mem_nhdsLT hθs.2, hsin_ev, hrP_top.eventually_ge_atTop 1,
          hpow_top.eventually_ge_atTop (-M)] with t ht hsin_t hr1 hM
        have ht_pos : 0 < t := hθs.1.trans ht.1
        have hr_pos : 0 < polarRPlus k a t := by linarith
        have hsin_k : 0 < Real.sin (k * t) :=
          Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 ht_pos, mul_comm t k ▸ (lt_div_iff₀ hk0).mp ht.2⟩
        have hden_le : ‖1 + (γ : ℂ) * cF (polarRPlus k a) t‖ ≤ 2 * a * polarRPlus k a t := by
          have hid : 1 + (γ : ℂ) * cF (polarRPlus k a) t =
              ((a * polarRPlus k a t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) -
                ((a - 1 : ℝ) : ℂ) := by dsimp [cF, a]; push_cast; ring
          rw [hid]
          calc _ ≤ ‖((a * polarRPlus k a t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ +
                ‖((a - 1 : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ = a * polarRPlus k a t + (a - 1) := by
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
                  Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
                  Real.norm_of_nonneg (by linarith)]
            _ ≤ 2 * a * polarRPlus k a t := by nlinarith
        have hden_ub : ‖1 + (γ : ℂ) * cF (polarRPlus k a) t‖ ^ 2 * Real.sin (k * t) ≤
            4 * a ^ 2 * polarRPlus k a t ^ 2 := by
          have hsq : ‖1 + (γ : ℂ) * cF (polarRPlus k a) t‖ ^ 2 ≤
              4 * a ^ 2 * polarRPlus k a t ^ 2 := by
            calc _ ≤ (2 * a * polarRPlus k a t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hden_le 2
              _ = _ := by ring
          nlinarith [Real.sin_le_one (k * t), sq_nonneg ‖1 + (γ : ℂ) * cF (polarRPlus k a) t‖]
        have hden_pos : 0 < ‖1 + (γ : ℂ) * cF (polarRPlus k a) t‖ ^ 2 * Real.sin (k * t) := by
          have him_pos : 0 < (cF (polarRPlus k a) t).im := by
            dsimp [cF]; rw [(polar_re_im k (polarRPlus k a t) t).2]
            exact mul_pos (mul_pos hk0 hr_pos)
              (Real.sin_pos_of_mem_Ioo ⟨ht_pos, ht.2.trans hΘ_lt⟩)
          exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr
            (one_add_mul_ne_zero_of_im_pos hγ him_pos))) hsin_k
        have hr_pow : polarRPlus k a t ^ k * polarRPlus k a t / polarRPlus k a t ^ 2 =
            polarRPlus k a t ^ (k - 1) := by
          rw [show polarRPlus k a t ^ k * polarRPlus k a t = polarRPlus k a t ^ (k + 1) by
            rw [Real.rpow_add hr_pos, Real.rpow_one], ← Real.rpow_natCast (polarRPlus k a t) 2,
            ← Real.rpow_sub hr_pos]; congr 1; norm_num; ring
        have hbound : (k * (Real.sin Θ / 2) / (4 * a ^ 2)) * polarRPlus k a t ^ (k - 1) ≤
            -φF (polarRPlus k a) t := by
          rw [show -φF (polarRPlus k a) t = polarRPlus k a t ^ k *
            (k * polarRPlus k a t * Real.sin t) /
            (‖1 + (γ : ℂ) * cF (polarRPlus k a) t‖ ^ 2 * Real.sin (k * t)) by dsimp [φF]; ring]
          calc _ = polarRPlus k a t ^ k * (k * polarRPlus k a t * (Real.sin Θ / 2)) /
                  (4 * a ^ 2 * polarRPlus k a t ^ 2) := by
                  rw [← hr_pow]; field_simp [(by positivity : 4 * a ^ 2 ≠ 0), hr_pos.ne']
            _ ≤ polarRPlus k a t ^ k * (k * polarRPlus k a t * Real.sin t) /
                  (4 * a ^ 2 * polarRPlus k a t ^ 2) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsin_t.le (by positivity))
                  (Real.rpow_pos_of_pos hr_pos k).le) (by positivity)
            _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_pos_of_pos hr_pos k).le
                  (mul_nonneg (by positivity) (by linarith))) hden_pos hden_ub
        linarith
      obtain ⟨t₂, ht₂_Ioo, ht₂_lt⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hθs.2) (htend_bot.eventually_lt_atBot u)).exists
      obtain ⟨t, ht_Icc, hφ_t⟩ := intermediate_value_Icc' ht₂_Ioo.1.le
        (hφP_cont.mono (Icc_subset_Ico_right ht₂_Ioo.2)) ⟨ht₂_lt.le, hφ_eq_θs ▸ hlt.le⟩
      have hb := hbranch true ⟨ht_Icc.1, ht_Icc.2.trans_lt ht₂_Ioo.2⟩
      exact ⟨cF (polarRPlus k a) t, hb.1, hb.2.trans (by simp [hφ_t])⟩
    · have hb := hbranch false ⟨le_rfl, hθs.2⟩
      exact ⟨cF (polarRMinus k a) θs, hb.1, hb.2⟩
    · have htend_zero : Tendsto (φF (polarRMinus k a)) (𝓝[<] Θ) (𝓝 0) := by
        have hcM_tend : Tendsto (fun t ↦ ‖1 + (γ : ℂ) * cF (polarRMinus k a) t‖) (𝓝[<] Θ)
            (𝓝 (a - 1)) := by
          have hc_t : Tendsto (fun t ↦ 1 + (γ : ℂ) * cF (polarRMinus k a) t) (𝓝[<] Θ)
              (𝓝 (1 - (a : ℂ))) := by
            have h1 : Tendsto (fun t ↦ (polarRMinus k a t : ℂ) *
                Complex.exp ((t : ℂ) * Complex.I)) (𝓝[<] Θ) (𝓝 0) := by
              have h_exp : Continuous (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) := by
                fun_prop
              simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hrM_zero).mul
                ((h_exp.tendsto Θ).mono_left nhdsWithin_le_nhds)
            have h2 := (((h1.sub_const (1 : ℂ)).const_mul (k : ℂ)).const_mul
              (γ : ℂ)).const_add (1 : ℂ)
            convert h2 using 2; dsimp [a]; push_cast; ring
          have hnorm_a : ‖(1 : ℂ) - (a : ℂ)‖ = a - 1 := by
            rw [show (1 : ℂ) - (a : ℂ) = ((1 - a : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]; ring
          rw [← hnorm_a]; exact hc_t.norm
        have hb_sin : Tendsto (fun t ↦ -polarB k a t * Real.sin (k * t)) (𝓝[<] Θ)
            (𝓝 (Real.sin Θ)) := by
          have hval : -((1 - 2 * a) * Real.cos Θ * Real.sin (k * Θ) +
              Real.sin Θ * Real.cos (k * Θ)) = Real.sin Θ := by
            rw [mul_div_cancel₀ Real.pi hk0.ne', Real.sin_pi, Real.cos_pi]; ring
          have hb_aux : Tendsto (fun t : ℝ ↦ -((1 - 2 * a) * Real.cos t * Real.sin (k * t) +
              Real.sin t * Real.cos (k * t))) (𝓝[<] Θ) (𝓝 (Real.sin Θ)) := by
            have hc : Continuous (fun t : ℝ ↦ -((1 - 2 * a) * Real.cos t * Real.sin (k * t) +
                Real.sin t * Real.cos (k * t))) := by fun_prop
            simpa [hval] using (hc.tendsto Θ).mono_left nhdsWithin_le_nhds
          refine hb_aux.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hΘ_pos] with t ht
          have hsin_k : Real.sin (k * t) ≠ 0 := (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 ht.1,
            mul_comm t k ▸ (lt_div_iff₀ hk0).mp ht.2⟩).ne'
          rw [polarB_of_ne_zero ht.1.ne']; field_simp [hsin_k]
        let C₂ : ℝ := (k / ((a - 1) / 2) ^ 2) * (4 * (a - 1) / Real.sin Θ)
        have hpow_zero : Tendsto (fun t ↦ -(C₂ * polarRMinus k a t ^ k)) (𝓝[<] Θ) (𝓝 0) := by
          have hc := (Real.continuousAt_rpow_const (0 : ℝ) k (Or.inr hk0.le)).tendsto
          rw [Real.zero_rpow hk0.ne'] at hc
          simpa using ((hc.comp hrM_zero).const_mul C₂).neg
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpow_zero tendsto_const_nhds ?_ ?_
        · filter_upwards [Ioo_mem_nhdsLT hθs.2,
            hcM_tend.eventually (lt_mem_nhds (half_lt_self (sub_pos.mpr ha))),
            hb_sin.eventually (lt_mem_nhds (half_lt_self hsinΘ))] with t ht hden_gt hbs_gt
          have ht_pos : 0 < t := hθs.1.trans ht.1
          obtain ⟨hD_t, _, hrM_pos, hr_lt⟩ := hD_pos t ht
          have hrP_pos : 0 < polarRPlus k a t := hrM_pos.trans hr_lt
          have hsin_k : 0 < Real.sin (k * t) :=
            Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 ht_pos, mul_comm t k ▸ (lt_div_iff₀ hk0).mp ht.2⟩
          have hrP_sin : Real.sin Θ / (4 * a) ≤ polarRPlus k a t * Real.sin (k * t) := by
            have hrP_ge : -polarB k a t / (2 * a) ≤ polarRPlus k a t := by
              rw [polarRPlus_def]
              exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (polarDisc k a t)])
                (by linarith)
            calc Real.sin Θ / (4 * a) = (Real.sin Θ / 2) / (2 * a) := by ring
              _ ≤ (-polarB k a t * Real.sin (k * t)) / (2 * a) :=
                  div_le_div_of_nonneg_right hbs_gt.le (by linarith)
              _ = -polarB k a t / (2 * a) * Real.sin (k * t) := by ring
              _ ≤ polarRPlus k a t * Real.sin (k * t) :=
                  mul_le_mul_of_nonneg_right hrP_ge hsin_k.le
          have hprod_roots : polarRMinus k a t * polarRPlus k a t = (a - 1) / a := by
            have hsq : Real.sqrt (polarDisc k a t) ^ 2 = polarB k a t ^ 2 - 4 * a * (a - 1) := by
              rw [Real.sq_sqrt hD_t.le, polarDisc_def]
            rw [polarRMinus_def, polarRPlus_def]; field_simp [(by linarith : a ≠ 0)]
            linear_combination -hsq
          have hratio : polarRMinus k a t / Real.sin (k * t) ≤ 4 * (a - 1) / Real.sin Θ := by
            have h1 : polarRMinus k a t / Real.sin (k * t) =
                ((a - 1) / a) / (polarRPlus k a t * Real.sin (k * t)) := by
              rw [div_eq_div_iff hsin_k.ne' (mul_pos hrP_pos hsin_k).ne']
              linear_combination Real.sin (k * t) * hprod_roots
            rw [h1]
            calc _ ≤ ((a - 1) / a) / (Real.sin Θ / (4 * a)) :=
                  div_le_div_of_nonneg_left (div_nonneg (by linarith) (by linarith))
                    (by positivity) hrP_sin
              _ = 4 * (a - 1) / Real.sin Θ := by field_simp [(by linarith : a ≠ 0), hsinΘ.ne']
          have h1 : polarRMinus k a t ^ k * (k * Real.sin t) /
              ‖1 + (γ : ℂ) * cF (polarRMinus k a) t‖ ^ 2 ≤
              polarRMinus k a t ^ k * k / ((a - 1) / 2) ^ 2 :=
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (by nlinarith [Real.sin_le_one t]) (Real.rpow_pos_of_pos hrM_pos k).le)
              (sq_nonneg _)).trans (div_le_div_of_nonneg_left
                (mul_nonneg (Real.rpow_pos_of_pos hrM_pos k).le hk0.le) (by positivity)
                (pow_le_pow_left₀ (by linarith) hden_gt.le 2))
          have hneg_φ : -φF (polarRMinus k a) t ≤ C₂ * polarRMinus k a t ^ k := by
            rw [show -φF (polarRMinus k a) t = (polarRMinus k a t ^ k * (k * Real.sin t) /
                ‖1 + (γ : ℂ) * cF (polarRMinus k a) t‖ ^ 2) *
                (polarRMinus k a t / Real.sin (k * t)) by dsimp [φF]; ring]
            calc _ ≤ (polarRMinus k a t ^ k * k / ((a - 1) / 2) ^ 2) *
                    (4 * (a - 1) / Real.sin Θ) :=
                  mul_le_mul h1 hratio (div_nonneg hrM_pos.le hsin_k.le) (by positivity)
              _ = C₂ * polarRMinus k a t ^ k := by dsimp [C₂]; ring
          change -(C₂ * polarRMinus k a t ^ k) ≤ φF (polarRMinus k a) t; linarith
        · filter_upwards [Ioo_mem_nhdsLT hθs.2] with t ht
          have ht_pos : 0 < t := hθs.1.trans ht.1
          have hrM_pos : 0 < polarRMinus k a t := (hD_pos t ht).2.2.1
          have hsin_t : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ⟨ht_pos, ht.2.trans hΘ_lt⟩
          have hsin_k : 0 < Real.sin (k * t) :=
            Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 ht_pos, mul_comm t k ▸ (lt_div_iff₀ hk0).mp ht.2⟩
          exact neg_nonpos.mpr (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hrM_pos k).le
            (by positivity)) (mul_nonneg (sq_nonneg _) hsin_k.le))
      obtain ⟨t₁, ht₁_Ioo, ht₁_gt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hθs.2)
        (htend_zero.eventually (lt_mem_nhds hu_neg))).exists
      obtain ⟨t, ht_Icc, hφ_t⟩ := intermediate_value_Icc ht₁_Ioo.1.le
        (hφM_cont.mono (Icc_subset_Ico_right ht₁_Ioo.2)) ⟨hgt_u.le, ht₁_gt.le⟩
      have hb := hbranch false ⟨ht_Icc.1, ht_Icc.2.trans_lt ht₁_Ioo.2⟩
      exact ⟨cF (polarRMinus k a) t, hb.1, hb.2.trans (by simp [hφ_t])⟩

/-! ### Part 2: $0 < \kappa < 1$ and $\gamma > 0$ -/

private lemma not_int_of_lt_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : ¬ ∃ n : ℤ, k = n := by
  rintro ⟨n, rfl⟩
  have h1 : (0 : ℤ) < n := by exact_mod_cast hk0
  have h2 : n < (1 : ℤ) := by exact_mod_cast hk1
  omega

private lemma mem_domainF_of_im_pos_lt_one {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hγ : 0 < γ)
    {z : ℂ} (hz : 0 < z.im) : z ∈ domainF (k : WithTop ℝ) γ := by
  rw [domainF_of_not_int hk0.ne' (not_int_of_lt_one hk0 hk1) γ, Set.mem_ofPred_eq]
  exact ⟨one_add_mul_ne_zero_of_im_pos hγ hz,
    Complex.mem_slitPlane_iff.mpr (Or.inr ((shift_re_im k z).2 ▸ div_pos hz hk0).ne')⟩

/-- For $0 < \kappa < 1$ and $\gamma\kappa \ge 1$, the real cut set $\mathcal{S}$ is empty. -/
theorem cutSetS_coe_of_lt_one_mul_ge_one {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (ha : 1 ≤ γ * k) : cutSetS (k : WithTop ℝ) γ = ∅ := by
  have hγ : 0 < γ := pos_of_mul_pos_left (by linarith) hk0.le
  have hΩ : omegaDomain (k : WithTop ℝ) γ = domainF (k : WithTop ℝ) γ :=
    (eq_or_lt_of_le ha).elim (fun h ↦ omegaDomain_coe_of_mul_eq_one_lt_one hk0 hk1 h.symm)
      (fun h ↦ omegaDomain_coe_of_lt_one_mul_gt_one hk0 hk1 h)
  have hbot : Tendsto (fRealPos k γ) (𝓝[>] (-1 / γ)) atBot :=
    (eq_or_lt_of_le ha).elim (fun h ↦ tendsto_fRealPos_pole_eq_one hk0 hk1 h.symm)
      (fun h ↦ tendsto_fRealPos_pole_gt hk0 h)
  have hsurj := surj_fRealPos_Ioi hk0 hγ ha hbot
  ext y; simp only [mem_cutSetS_iff, mem_empty_iff_false, iff_false, not_not]
  obtain ⟨x, hx, hfx⟩ : y ∈ fRealPos k γ '' Ioi (-1 / γ) := hsurj.symm ▸ trivial
  have hkx : 0 < 1 + x / k := by
    have hp : -k ≤ -1 / γ := by
      have : 1 / γ ≤ k := (div_le_iff₀ hγ).mpr (by linarith)
      rw [neg_div]; linarith
    rw [show 1 + x / k = (x + k) / k by field_simp [hk0.ne']; ring]
    exact div_pos (by linarith [Set.mem_Ioi.mp hx]) hk0
  have hγx : 1 + (γ : ℂ) * (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    have := mul_lt_mul_of_pos_left (Set.mem_Ioi.mp hx) hγ
    rw [mul_div_cancel₀ (-1 : ℝ) hγ.ne'] at this; linarith
  have hmem : (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ := by
    rw [hΩ, domainF_of_not_int hk0.ne' (not_int_of_lt_one hk0 hk1) γ, Set.mem_ofPred_eq]
    exact ⟨hγx, by
      rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_mem_slitPlane.mpr hkx⟩
  exact ⟨x, hmem, by rw [tsallisFun_coe_ofReal_eq hkx, hfx]⟩

/-- For $0 < \kappa < 1$ and $\gamma > 0$, $f_{\kappa,\gamma}$ maps
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ into $\mathbb{C}^+$. -/
theorem mapsTo_omegaUpper_coe_of_lt_one_pos {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hγ : 0 < γ) :
    Set.MapsTo (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} := by
  have hmin : min Real.pi (Real.pi / k) = Real.pi :=
    min_eq_left ((le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos]))
  intro z hz
  have hposF : HasPositiveF (k : WithTop ℝ) γ z :=
    (interior_subset (connectedComponentIn_subset _ _ hz.1)).2
  have hz_dom : z ∈ domainF (k : WithTop ℝ) γ := mem_domainF_of_im_pos_lt_one hk0 hk1 hγ hz.2
  obtain ⟨hr, hθ_pos, hθ_pi⟩ := arg_pos_and_lt_pi_of_im_pos hk0 hz.2
  have hQ_pos := (hasPositiveF_coe_polar_iff hk0 hr
    (by rw [hmin, abs_of_pos hθ_pos]; exact hθ_pi)).mp hposF
  have hsin_kθ : 0 < Real.sin (k * (1 + z / (k : ℂ)).arg) :=
    Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hθ_pos, by nlinarith [hθ_pos, hθ_pi]⟩
  rw [Set.mem_ofPred_eq, tsallisFun_coe_im_polar hk0 hz_dom hr ⟨hθ_pos, hmin.symm ▸ hθ_pi⟩]
  exact mul_pos (div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hr k) hsin_kθ) hk0)
    (sq_pos_of_pos (norm_pos_iff.mpr (one_add_mul_ne_zero_of_im_pos hγ hz.2)))) hQ_pos

/-- For $0 < \kappa < 1$ and $\gamma > 0$, the upper-half-plane slice
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ is preconnected. -/
theorem isPreconnected_omegaUpper_coe_of_lt_one_pos {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hγ : 0 < γ) : IsPreconnected (omegaUpper (k : WithTop ℝ) γ) := by
  set a := γ * k; have ha0 : 0 < a := mul_pos hγ hk0
  have hmin : min Real.pi (Real.pi / k) = Real.pi :=
    min_eq_left ((le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos]))
  rcases lt_or_ge a 1 with ha1 | ha1
  · have hΩ := omegaDomain_coe_of_mul_mem_Ioo hk0 hk1.ne ha0 ha1
    have hb_cont : ContinuousOn (polarB k a) (Ioo 0 Real.pi) :=
      (continuousOn_polarB_Ioo hk0).mono fun θ hθ ↦
        ⟨by linarith [hθ.1, Real.pi_pos, hmin], hmin.symm ▸ hθ.2⟩
    have hrp_cont : ContinuousOn (polarRPlus k a) (Ioo 0 Real.pi) :=
      (show polarRPlus k a = _ from funext (polarRPlus_def k a)) ▸
        (hb_cont.neg.add (Real.continuous_sqrt.comp_continuousOn
          ((show polarDisc k a = fun θ ↦ polarB k a θ ^ 2 - 4 * a * (a - 1) from
            funext (polarDisc_def k a)) ▸ (hb_cont.pow 2).sub continuousOn_const))).div_const
          (2 * a)
    let Φ : ℝ × ℝ → ℂ := fun p ↦
      (k : ℂ) * (((polarRPlus k a p.1 + p.2 : ℝ) : ℂ) *
        Complex.exp ((p.1 : ℂ) * Complex.I) - 1)
    have hΦ_cont : ContinuousOn Φ (Ioo 0 Real.pi ×ˢ Ioi (0 : ℝ)) :=
      continuousOn_const.mul
        (((Complex.continuous_ofReal.comp_continuousOn
          ((hrp_cont.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1).add
            continuousOn_snd)).mul
          ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
            Complex.exp ((p.1 : ℂ) * Complex.I)).continuousOn)).sub continuousOn_const)
    have himg : Φ '' (Ioo 0 Real.pi ×ˢ Ioi (0 : ℝ)) = omegaUpper (k : WithTop ℝ) γ := by
      ext z; rw [mem_omegaUpper_iff, hΩ]
      simp only [mem_image, mem_prod, mem_Ioo, mem_Ioi, Prod.exists, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨θ, t, ⟨⟨hθ0, hθpi⟩, ht0⟩, rfl⟩
        have hrp_pos : 0 < polarRPlus k a θ :=
          (polarDisc_and_roots_of_mem_Ioo (k := k) (θ := θ) ha0 ha1).2.2
        have hr_pos : 0 < polarRPlus k a θ + t := add_pos hrp_pos ht0
        obtain ⟨_, hnr, harg⟩ := shift_of_polar hk0 hr_pos ⟨by linarith [Real.pi_pos], hθpi⟩
        have him_pos : 0 < (Φ (θ, t)).im := by
          dsimp [Φ]; rw [(polar_re_im k (polarRPlus k a θ + t) θ).2]
          exact mul_pos (mul_pos hk0 hr_pos) (Real.sin_pos_of_mem_Ioo ⟨hθ0, hθpi⟩)
        dsimp [Φ] at hnr harg ⊢
        refine ⟨⟨mem_domainF_of_im_pos_lt_one hk0 hk1 hγ him_pos,
          by rw [harg, hmin, abs_of_pos hθ0]; exact hθpi, by rw [harg, hnr]; linarith⟩, him_pos⟩
      · rintro ⟨⟨_, _, hr_gt⟩, him_pos⟩
        obtain ⟨_, hθ0, hθpi⟩ := arg_pos_and_lt_pi_of_im_pos hk0 him_pos
        refine ⟨(1 + z / (k : ℂ)).arg, ‖1 + z / (k : ℂ)‖ - polarRPlus k a (1 + z / (k : ℂ)).arg,
          ⟨⟨hθ0, hθpi⟩, sub_pos.mpr hr_gt⟩, ?_⟩
        dsimp [Φ]; rw [add_sub_cancel]; exact (z_eq_of_shift hk0 z).symm
    exact himg ▸ (isPreconnected_Ioo.prod isPreconnected_Ioi).image Φ hΦ_cont
  · have hΩ : omegaDomain (k : WithTop ℝ) γ = domainF (k : WithTop ℝ) γ :=
      (eq_or_lt_of_le ha1).elim (fun h ↦ omegaDomain_coe_of_mul_eq_one_lt_one hk0 hk1 h.symm)
        (fun h ↦ omegaDomain_coe_of_lt_one_mul_gt_one hk0 hk1 h)
    have hupper : omegaUpper (k : WithTop ℝ) γ = {z : ℂ | 0 < z.im} := by
      ext z; rw [mem_omegaUpper_iff, hΩ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_domainF_of_im_pos_lt_one hk0 hk1 hγ h, h⟩⟩
    rw [hupper]
    have hconv : Convex ℝ {z : ℂ | 0 < z.im} := fun x hx y hy c d hc hd hcd ↦ by
      simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul] at *
      rcases eq_or_lt_of_le hc with rfl | hc'
      · simp only [zero_mul, zero_add]; nlinarith
      · nlinarith [mul_pos hc' hx, mul_nonneg hd (le_of_lt hy)]
    exact hconv.isPreconnected

private lemma slit_limit_witness_lt_one {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hγ : 0 < γ) :
    let x₀ : ℝ := -1 / γ - k - 1
    let w₀ : ℂ := ((x₀ / (1 + γ * x₀) * (-(1 + x₀ / k)) ^ k : ℝ) : ℂ) *
      Complex.exp (((k * Real.pi : ℝ) : ℂ) * Complex.I)
    (x₀ : ℂ) ∉ domainF (k : WithTop ℝ) γ ∧ 0 < w₀.im ∧
      (∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), (x₀ : ℂ) + (y : ℂ) * Complex.I ∈ omegaUpper (k : WithTop ℝ) γ) ∧
      Tendsto (fun y : ℝ ↦ tsallisFun (k : WithTop ℝ) γ ((x₀ : ℂ) + (y : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 w₀) := by
  intro x₀ w₀; set a := γ * k; have ha0 : 0 < a := mul_pos hγ hk0
  have hu0 : 1 + x₀ / k = -(1 / a + 1 / k) := by dsimp [x₀, a]; field_simp [hk0.ne', hγ.ne']; ring
  have hu0_neg : 1 + x₀ / k < 0 := by rw [hu0]; linarith [div_pos one_pos ha0, div_pos one_pos hk0]
  have hden0 : 1 + γ * x₀ = -(γ * (k + 1)) := by dsimp [x₀]; field_simp [hγ.ne']; ring
  have hden0_neg : 1 + γ * x₀ < 0 := by rw [hden0]; nlinarith
  have hx0_neg : x₀ < 0 := by dsimp [x₀]; rw [neg_div]; linarith [div_pos one_pos hγ]
  have hx0_not_dom : (x₀ : ℂ) ∉ domainF (k : WithTop ℝ) γ := by
    rw [domainF_of_not_int hk0.ne' (not_int_of_lt_one hk0 hk1) γ, Set.mem_ofPred_eq]; intro h
    have hslit := h.2
    rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_mem_slitPlane] at hslit
    linarith
  have hw0_im : 0 < w₀.im := by
    dsimp [w₀]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add,
      ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im,
      zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
      mul_one, mul_zero, add_zero]
    exact mul_pos (mul_pos (div_pos_of_neg_of_neg hx0_neg hden0_neg)
      (Real.rpow_pos_of_pos (neg_pos.mpr hu0_neg) k))
      (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 Real.pi_pos, by nlinarith [Real.pi_pos]⟩)
  let s (y : ℝ) : ℂ := 1 + ((x₀ : ℂ) + (y : ℂ) * Complex.I) / (k : ℂ)
  have hs_re (y : ℝ) : (s y).re = 1 + x₀ / k := by simp [s, Complex.div_ofReal_re]
  have hs_im (y : ℝ) : (s y).im = y / k := by simp [s, Complex.div_ofReal_im]
  have hs_tend : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 ((1 + x₀ / k : ℝ) : ℂ)) := by
    have hs0 : s 0 = ((1 + x₀ / k : ℝ) : ℂ) := by dsimp [s]; push_cast; simp
    simpa [hs0] using ((by fun_prop : Continuous s).tendsto 0).mono_left nhdsWithin_le_nhds
  have hnorm_tend : Tendsto (fun y ↦ ‖s y‖) (𝓝[>] (0 : ℝ)) (𝓝 (-(1 + x₀ / k))) := by
    have hn : ‖((1 + x₀ / k : ℝ) : ℂ)‖ = -(1 + x₀ / k) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hu0_neg]
    rw [← hn]; exact hs_tend.norm
  have harg_tend : Tendsto (fun y ↦ (s y).arg) (𝓝[>] (0 : ℝ)) (𝓝 Real.pi) := by
    have hdiv : Tendsto (fun y ↦ (1 + x₀ / k) / ‖s y‖) (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
      have heq : (1 + x₀ / k) / -(1 + x₀ / k) = -1 := by rw [div_neg, div_self hu0_neg.ne]
      rw [← heq]
      exact (tendsto_const_nhds (x := 1 + x₀ / k)).div hnorm_tend (neg_pos.mpr hu0_neg).ne'
    have harccos : Tendsto (fun y ↦ Real.arccos ((1 + x₀ / k) / ‖s y‖)) (𝓝[>] (0 : ℝ))
        (𝓝 Real.pi) := by
      rw [← Real.arccos_neg_one]
      exact (Real.continuous_arccos.tendsto (-1)).comp hdiv
    refine harccos.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [Complex.arg_of_im_pos (hs_im y ▸ div_pos hy hk0), hs_re y]
  have hmem_ev : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ),
      (x₀ : ℂ) + (y : ℂ) * Complex.I ∈ omegaUpper (k : WithTop ℝ) γ := by
    rcases lt_or_ge a 1 with ha1 | ha1
    · have hΩ := omegaDomain_coe_of_mul_mem_Ioo hk0 hk1.ne ha0 ha1
      have hmin : min Real.pi (Real.pi / k) = Real.pi :=
        min_eq_left ((le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos]))
      obtain ⟨hb_pi, hb_Icc⟩ := polarB_pi_of_lt_one hk0 hk1 a
      have hrp_Icc : ContinuousOn (polarRPlus k a) (Icc 0 Real.pi) :=
        (show polarRPlus k a = _ from funext (polarRPlus_def k a)) ▸
          (hb_Icc.neg.add (Real.continuous_sqrt.comp_continuousOn
            ((show polarDisc k a = fun t ↦ polarB k a t ^ 2 - 4 * a * (a - 1) from
              funext (polarDisc_def k a)) ▸ (hb_Icc.pow 2).sub continuousOn_const))).div_const
            (2 * a)
      have hrp_pi : polarRPlus k a Real.pi = (1 - a) / a := by
        rw [polarRPlus_def, hb_pi,
          show polarDisc k a Real.pi = 1 by rw [polarDisc_def, hb_pi]; ring,
          Real.sqrt_one]; field_simp [ha0.ne']; ring
      have hrp_lt : polarRPlus k a Real.pi < -(1 + x₀ / k) := by
        rw [hrp_pi, hu0, neg_neg, show (1 - a) / a = 1 / a - 1 by field_simp [ha0.ne']]
        linarith [div_pos one_pos hk0]
      have harg_Icc : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), (s y).arg ∈ Icc 0 Real.pi := by
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        have h := (arg_pos_and_lt_pi_of_im_pos hk0 (z := (x₀ : ℂ) + (y : ℂ) * Complex.I)
          (by simp [hy])).2
        exact ⟨h.1.le, h.2.le⟩
      have hrp_tend : Tendsto (fun y ↦ polarRPlus k a (s y).arg) (𝓝[>] (0 : ℝ))
          (𝓝 (polarRPlus k a Real.pi)) :=
        (hrp_Icc.continuousWithinAt ⟨Real.pi_pos.le, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨harg_tend, harg_Icc⟩)
      have hlt_ev : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), polarRPlus k a (s y).arg < ‖s y‖ :=
        ((hnorm_tend.sub hrp_tend).eventually (lt_mem_nhds (sub_pos.mpr hrp_lt))).mono
          fun _ h ↦ sub_pos.mp h
      filter_upwards [self_mem_nhdsWithin, hlt_ev] with y (hy : 0 < y) hlt
      have him_pos : 0 < ((x₀ : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
      obtain ⟨_, hθ0, hθpi⟩ := arg_pos_and_lt_pi_of_im_pos hk0 him_pos
      rw [mem_omegaUpper_iff, hΩ]
      exact ⟨⟨mem_domainF_of_im_pos_lt_one hk0 hk1 hγ him_pos,
        by rw [hmin, abs_of_pos hθ0]; exact hθpi, hlt⟩, him_pos⟩
    · have hΩ : omegaDomain (k : WithTop ℝ) γ = domainF (k : WithTop ℝ) γ :=
        (eq_or_lt_of_le ha1).elim (fun h ↦ omegaDomain_coe_of_mul_eq_one_lt_one hk0 hk1 h.symm)
          (fun h ↦ omegaDomain_coe_of_lt_one_mul_gt_one hk0 hk1 h)
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have him_pos : 0 < ((x₀ : ℂ) + (y : ℂ) * Complex.I).im := by simp [hy]
      rw [mem_omegaUpper_iff, hΩ]
      exact ⟨mem_domainF_of_im_pos_lt_one hk0 hk1 hγ him_pos, him_pos⟩
  have hf_tend : Tendsto (fun y : ℝ ↦ tsallisFun (k : WithTop ℝ) γ ((x₀ : ℂ) + (y : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 w₀) := by
    have hrat_tend : Tendsto (fun y : ℝ ↦ ((x₀ : ℂ) + (y : ℂ) * Complex.I) /
        (1 + (γ : ℂ) * ((x₀ : ℂ) + (y : ℂ) * Complex.I))) (𝓝[>] (0 : ℝ))
        (𝓝 ((x₀ / (1 + γ * x₀) : ℝ) : ℂ)) := by
      have hden_ne : (1 : ℂ) + (γ : ℂ) * (x₀ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
          Complex.ofReal_ne_zero]; exact hden0_neg.ne
      have hc : ContinuousAt (fun y : ℝ ↦ ((x₀ : ℂ) + (y : ℂ) * Complex.I) /
          (1 + (γ : ℂ) * ((x₀ : ℂ) + (y : ℂ) * Complex.I))) 0 :=
        ((by fun_prop : Continuous fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * Complex.I).continuousAt
          (x := 0)).div ((by fun_prop : Continuous fun y : ℝ ↦
            1 + (γ : ℂ) * ((x₀ : ℂ) + (y : ℂ) * Complex.I)).continuousAt) (by simpa using hden_ne)
      have h0 : ((x₀ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) /
          (1 + (γ : ℂ) * ((x₀ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) =
          ((x₀ / (1 + γ * x₀) : ℝ) : ℂ) := by push_cast; simp
      simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlog_tend : Tendsto (fun y : ℝ ↦ Complex.log (s y) * (k : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (((Real.log (-(1 + x₀ / k)) * k : ℝ) : ℂ) +
          ((k * Real.pi : ℝ) : ℂ) * Complex.I)) := by
      have hre_t := (Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuousAt_log (neg_pos.mpr hu0_neg).ne').tendsto.comp hnorm_tend)
      have him_t := ((Complex.continuous_ofReal.tendsto _).comp harg_tend).mul
        (tendsto_const_nhds (x := Complex.I))
      have hmul := (hre_t.add him_t).mul (tendsto_const_nhds (x := (k : ℂ)))
      have heq : (((Real.log (-(1 + x₀ / k)) : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I) * (k : ℂ) =
          ((Real.log (-(1 + x₀ / k)) * k : ℝ) : ℂ) + ((k * Real.pi : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq] at hmul; exact hmul.congr fun y ↦ by simp [Complex.log]
    have hpow_tend : Tendsto (fun y : ℝ ↦ (s y) ^ (k : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 ((((-(1 + x₀ / k)) ^ k : ℝ) : ℂ) *
          Complex.exp (((k * Real.pi : ℝ) : ℂ) * Complex.I))) := by
      have hexp := (Complex.continuous_exp.tendsto _).comp hlog_tend
      have hval : Complex.exp (((Real.log (-(1 + x₀ / k)) * k : ℝ) : ℂ) +
          ((k * Real.pi : ℝ) : ℂ) * Complex.I) =
          (((-(1 + x₀ / k)) ^ k : ℝ) : ℂ) * Complex.exp (((k * Real.pi : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos (neg_pos.mpr hu0_neg)]
      rw [hval] at hexp
      refine hexp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have hs_ne : s y ≠ 0 := fun h0 ↦ by
        have := hs_im y; rw [h0, Complex.zero_im] at this; exact (div_pos hy hk0).ne' this.symm
      exact (Complex.cpow_def_of_ne_zero hs_ne (k : ℂ)).symm
    have hprod := hrat_tend.mul hpow_tend
    have hw_eq : ((x₀ / (1 + γ * x₀) : ℝ) : ℂ) *
        ((((-(1 + x₀ / k)) ^ k : ℝ) : ℂ) * Complex.exp (((k * Real.pi : ℝ) : ℂ) * Complex.I)) =
        w₀ := by dsimp [w₀]; push_cast; ring
    rw [hw_eq] at hprod
    exact hprod.congr fun y ↦ by rw [tsallisFun_coe]
  exact ⟨hx0_not_dom, hw0_im, hmem_ev, hf_tend⟩

/-- For all $0 < \kappa < 1$ and $\gamma > 0$, no main branch $W_{\kappa,\gamma}$ exists. -/
theorem not_hasMainBranch_coe_of_lt_one_pos {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hγ : 0 < γ) :
    ¬ HasMainBranch (k : WithTop ℝ) γ := by
  have hk_ne : (k : WithTop ℝ) ≠ 0 := by simp [hk0.ne']
  rw [hasMainBranch_def]; rintro ⟨W, hW, _⟩
  obtain ⟨hW_diff, hW_maps, hW_ev⟩ := (isMainBranchOn_def (k : WithTop ℝ) γ W).mp hW
  have hupper_sub : {w : ℂ | 0 < w.im} ⊆ slitComplement (k : WithTop ℝ) γ := by
    intro w hw; rw [slitComplement_def]; refine ⟨trivial, fun hcl ↦ ?_⟩
    have him0 : w.im = 0 := closure_minimal
      (by rintro _ ⟨x, _, rfl⟩; exact Complex.ofReal_im x)
      (isClosed_eq Complex.continuous_im continuous_const) hcl
    linarith [Set.mem_ofPred_eq.mp hw]
  have hf_cont0 : Tendsto (tsallisFun (k : WithTop ℝ) γ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [tsallisFun_zero] using
      (hasStrictDerivAt_tsallisFun_zero hk_ne γ).hasDerivAt.continuousAt.tendsto
  have hcomp_ev : ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), W (tsallisFun (k : WithTop ℝ) γ z) = z := by
    filter_upwards [hf_cont0.eventually hW_ev,
      eventually_left_inv_localBranchW hk_ne γ] with z h1 h2
    rw [h1, h2]
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
    (Filter.Eventually.and ((isOpen_omegaDomain (k : WithTop ℝ) γ).mem_nhds
      (zero_mem_omegaDomain hk_ne γ)) hcomp_ev)
  let z₀ : ℂ := ((δ / 2 : ℝ) : ℂ) * Complex.I
  have hz₀_dist : dist z₀ 0 < δ := by
    dsimp [z₀]; rw [dist_zero_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]; linarith
  have hz₀_mem : z₀ ∈ omegaUpper (k : WithTop ℝ) γ :=
    ⟨(hδ_ball hz₀_dist).1, by simp [z₀, half_pos hδ_pos]⟩
  have hev_z₀ : (fun z ↦ W (tsallisFun (k : WithTop ℝ) γ z)) =ᶠ[𝓝 z₀] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hz₀_dist)] with z hz
    exact (hδ_ball (Metric.mem_ball.mp hz)).2
  have hcomp_an : AnalyticOnNhd ℂ (fun z ↦ W (tsallisFun (k : WithTop ℝ) γ z))
      (omegaUpper (k : WithTop ℝ) γ) :=
    (hW_diff.comp ((differentiableOn_tsallisFun (k : WithTop ℝ) γ).mono
      (omegaUpper_subset_domainF (k : WithTop ℝ) γ))
      ((mapsTo_omegaUpper_coe_of_lt_one_pos hk0 hk1 hγ).mono_right hupper_sub)).analyticOnNhd
      (isOpen_omegaUpper (k : WithTop ℝ) γ)
  have heq_on : Set.EqOn (fun z ↦ W (tsallisFun (k : WithTop ℝ) γ z)) id
      (omegaUpper (k : WithTop ℝ) γ) :=
    hcomp_an.eqOn_of_preconnected_of_eventuallyEq
      (differentiableOn_id.analyticOnNhd (isOpen_omegaUpper (k : WithTop ℝ) γ))
      (isPreconnected_omegaUpper_coe_of_lt_one_pos hk0 hk1 hγ) hz₀_mem hev_z₀
  obtain ⟨hx0_not_dom, hw0_im, hmem_ev, hf_tend⟩ := slit_limit_witness_lt_one hk0 hk1 hγ
  set x₀ : ℝ := -1 / γ - k - 1
  set w₀ : ℂ := ((x₀ / (1 + γ * x₀) * (-(1 + x₀ / k)) ^ k : ℝ) : ℂ) *
    Complex.exp (((k * Real.pi : ℝ) : ℂ) * Complex.I)
  have hw0_slit : w₀ ∈ slitComplement (k : WithTop ℝ) γ := hupper_sub hw0_im
  have ht1 : Tendsto (fun y : ℝ ↦
      W (tsallisFun (k : WithTop ℝ) γ ((x₀ : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (W w₀)) :=
    (hW_diff.continuousOn.continuousAt
      ((isOpen_slitComplement (k : WithTop ℝ) γ).mem_nhds hw0_slit)).tendsto.comp hf_tend
  have ht2_aux : Tendsto (fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 (x₀ : ℂ)) := by
    have hc : Continuous (fun y : ℝ ↦ (x₀ : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun y : ℝ ↦
      W (tsallisFun (k : WithTop ℝ) γ ((x₀ : ℂ) + (y : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ)) (𝓝 (x₀ : ℂ)) :=
    ht2_aux.congr' (hmem_ev.mono fun y hy ↦ (heq_on hy).symm)
  exact hx0_not_dom ((tendsto_nhds_unique ht1 ht2) ▸ hW_maps hw0_slit)

/-- For all $0 < \kappa < 1$ and $\gamma > 0$, $f_{\kappa,\gamma}$ does not map
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ bijectively onto $\mathbb{C}^+$. -/
theorem not_bijOn_omegaUpper_coe_of_lt_one_pos {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hγ : 0 < γ) :
    ¬ Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} := by
  intro hbij
  rcases lt_or_ge (quadDisc (k : WithTop ℝ) γ) 0 with hD | hD
  · have ha : 1 < γ * k := by
      rw [quadDisc_coe] at hD
      have h1 : (k + 1) ^ 2 < 4 * γ * k ^ 2 := by
        have hmul : ((1 + 1 / k) ^ 2 - 4 * γ) * k ^ 2 < 0 :=
          mul_neg_of_neg_of_pos hD (sq_pos_of_pos hk0)
        have hid : ((1 + 1 / k) ^ 2 - 4 * γ) * k ^ 2 = (k + 1) ^ 2 - 4 * γ * k ^ 2 := by
          field_simp [hk0.ne']
        linarith
      nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hk1.ne)]
    obtain ⟨_, him1, _, _⟩ := quadAlpha_conj_of_disc_neg hD
    have hdom : quadAlpha1 (k : WithTop ℝ) γ ∈ domainF (k : WithTop ℝ) γ :=
      mem_domainF_of_im_pos_lt_one hk0 hk1 hγ him1
    have hmem : quadAlpha1 (k : WithTop ℝ) γ ∈ omegaUpper (k : WithTop ℝ) γ :=
      ⟨(omegaDomain_coe_of_lt_one_mul_gt_one hk0 hk1 ha).symm ▸ hdom, him1⟩
    exact not_injOn_tsallisFun_of_deriv_eq_zero hdom
      ((deriv_tsallisFun_eq_zero_iff hdom him1.ne').mpr
        (quadPoly_quadAlpha1_of_ne_zero (k : WithTop ℝ) hγ.ne'))
      ((isOpen_omegaUpper (k : WithTop ℝ) γ).mem_nhds hmem) hbij.injOn
  · obtain ⟨_, hw0_im, hmem_ev, hf_tend⟩ := slit_limit_witness_lt_one hk0 hk1 hγ
    set x₀ : ℝ := -1 / γ - k - 1
    set w₀ : ℂ := ((x₀ / (1 + γ * x₀) * (-(1 + x₀ / k)) ^ k : ℝ) : ℂ) *
      Complex.exp (((k * Real.pi : ℝ) : ℂ) * Complex.I)
    obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := hbij.surjOn hw0_im
    have hz₁_dom := omegaUpper_subset_domainF (k : WithTop ℝ) γ hz₁_mem
    have hsd := ((differentiableOn_tsallisFun (k : WithTop ℝ) γ).analyticOnNhd
      (isOpen_domainF (k : WithTop ℝ) γ) z₁ hz₁_dom).hasStrictDerivAt.hasStrictFDerivAt_equiv
      (deriv_tsallisFun_ne_zero_of_disc_nonneg hD hz₁_dom hz₁_mem.2.ne')
    let U : Set ℂ := omegaUpper (k : WithTop ℝ) γ ∩ {z : ℂ | z₁.im / 2 < z.im}
    have hU_open : IsOpen U := (isOpen_omegaUpper (k : WithTop ℝ) γ).inter
      (isOpen_lt continuous_const Complex.continuous_im)
    let e := (hsd.toOpenPartialHomeomorph (tsallisFun (k : WithTop ℝ) γ)).restrOpen U hU_open
    have hw0_tgt : w₀ ∈ e.target := hz₁_eq ▸
      e.map_source ⟨hsd.mem_toOpenPartialHomeomorph_source, hz₁_mem, half_lt_self hz₁_mem.2⟩
    obtain ⟨y, hy_Ioo, hy_mem, hy_tgt⟩ := (Filter.Eventually.and
      (Ioo_mem_nhdsGT (half_pos hz₁_mem.2))
      (Filter.Eventually.and hmem_ev
        (hf_tend.eventually (e.open_target.mem_nhds hw0_tgt)))).exists
    let u := e.symm (tsallisFun (k : WithTop ℝ) γ ((x₀ : ℂ) + (y : ℂ) * Complex.I))
    have hu_U : u ∈ U := (e.map_target hy_tgt).2
    have heq_u : u = (x₀ : ℂ) + (y : ℂ) * Complex.I :=
      hbij.injOn hu_U.1 hy_mem (e.right_inv hy_tgt)
    have him_u : z₁.im / 2 < y := by have := hu_U.2; rw [heq_u] at this; simpa using this
    linarith [hy_Ioo.2]

end Papers.arxiv_2011_06199
