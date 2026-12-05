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

public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2011_06199.AuxPolarDerivB
public import Papers.arxiv_2011_06199.OmegaPolarInfra
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Principal Domain $\Omega_{\kappa,\gamma}$ for $a > 1$ and Unboundedness

Shifted-polar characterizations, frontier and closure properties, discrepancy counterexamples for
Case (5) ($a = \gamma\kappa > 1$, $\kappa > 0$, $\kappa \neq 1$), and unboundedness of
$\Omega_{\kappa,\gamma}$ for finite $\kappa > 0$ and $\gamma \ge 0$ from Hideto Nakashima and
Piotr Graczyk, *Analysis on Lambert-Tsallis functions* (`arXiv:2011.06199v1`), formalized under
standard Lean axioms.

## Source correspondence

* Section 2, Proposition 2.2(5) (lines 1071–1095 and proof at lines 1286–1502 of
  `Analysis_of_Lambert_Tsallis_functions.tex`).

## Formalization notes

* Proposition 2.2(5)(a) (line 1080 of `arXiv:2011.06199v1`): at $D(0) = 0$, $\alpha_1 = \alpha_2
  \in \partial\Omega \subseteq \overline{\Omega}$, so $\alpha_1 \notin \overline{\Omega}$ iff
  $\Delta_{\kappa,\gamma} > 0$ (`prop_Omega_case5a_alpha1_closure_counterexample`).
* Proposition 2.2(5)(b) (line 1088 of `arXiv:2011.06199v1`): at $\kappa = 2, \gamma = 1$,
  $\alpha_1, \alpha_2 \in \Omega$ while $z_* = \kappa(r_+(\theta_*) e^{\pm i\theta_*} - 1) \in
  \partial\Omega$ (`prop_Omega_case5b_alpha_not_frontier_counterexample`).
* Proposition 2.2(5)(c) (line 1092 of `arXiv:2011.06199v1`): $D(\theta) > 0$ can occur on
  $(0, \pi)$ (e.g. $D(\pi) = 1$), though $r_\pm(\theta) < 0$ whenever $D(\theta) \ge 0$
  (`prop_Omega_case5c_disc_pos_counterexample`).
-/

public section

namespace Papers.arxiv_2011_06199

open Filter Set
open scoped Topology ComplexConjugate

/-! ### Trigonometric Discriminant Factorization and Sign of $b(\theta)$ for $a > 1$ -/

private lemma polarDisc_sin_sq_eq {k a θ : ℝ} (hsin : Real.sin (k * θ) ≠ 0) :
    Real.sin (k * θ) ^ 2 * polarDisc k a θ =
      (1 - Real.cos ((k + 1) * θ) - 2 * a * Real.sin θ * Real.sin (k * θ)) *
        (1 + Real.cos ((k + 1) * θ) + 2 * a * Real.sin θ * Real.sin (k * θ)) := by
  have hb : Real.sin (k * θ) * polarB k a θ =
      Real.sin ((k + 1) * θ) - 2 * a * Real.cos θ * Real.sin (k * θ) := by
    rw [polarB_eq_sin_add hsin, mul_sub, mul_div_cancel₀ _ hsin]; ring
  have hsub : Real.sin (k * θ) =
      Real.sin ((k + 1) * θ) * Real.cos θ - Real.cos ((k + 1) * θ) * Real.sin θ := by
    rw [← Real.sin_sub]; congr 1; ring
  rw [polarDisc_def, show Real.sin (k * θ) ^ 2 * (polarB k a θ ^ 2 - 4 * a * (a - 1)) =
    (Real.sin (k * θ) * polarB k a θ) ^ 2 - 4 * a * (a - 1) * Real.sin (k * θ) ^ 2 by ring, hb]
  linear_combination 4 * a * Real.sin (k * θ) * hsub + Real.cos_sq_add_sin_sq ((k + 1) * θ) +
    4 * a ^ 2 * Real.sin (k * θ) ^ 2 * Real.cos_sq_add_sin_sq θ

private lemma polarDisc_nonneg_pos_iff {k a θ : ℝ} (ha : 0 < a) (hs1 : 0 < Real.sin θ)
    (hsk : 0 < Real.sin (k * θ)) :
    (0 ≤ polarDisc k a θ ↔ 2 * a * Real.sin θ * Real.sin (k * θ) ≤ 1 - Real.cos ((k + 1) * θ)) ∧
      (0 < polarDisc k a θ ↔
        2 * a * Real.sin θ * Real.sin (k * θ) < 1 - Real.cos ((k + 1) * θ)) := by
  have hfac2 : 0 < 1 + Real.cos ((k + 1) * θ) + 2 * a * Real.sin θ * Real.sin (k * θ) := by
    linarith [Real.neg_one_le_cos ((k + 1) * θ),
      show 0 < 2 * a * Real.sin θ * Real.sin (k * θ) by positivity]
  have hsk2 : 0 < Real.sin (k * θ) ^ 2 := sq_pos_of_pos hsk
  have hid := polarDisc_sin_sq_eq (a := a) hsk.ne'
  exact ⟨by rw [← mul_nonneg_iff_of_pos_left hsk2, hid, mul_nonneg_iff_of_pos_right hfac2,
      sub_nonneg],
    by rw [← mul_pos_iff_of_pos_left hsk2, hid, mul_pos_iff_of_pos_right hfac2, sub_pos]⟩

private lemma polarB_affine_ident {k a θ : ℝ} (hsk : Real.sin (k * θ) ≠ 0) :
    let u := 2 * Real.sin θ * Real.sin (k * θ); let v := 1 - Real.cos ((k + 1) * θ)
    (v - u) * (Real.sin θ * Real.sin (k * θ) * polarB k a θ) =
      (v - a * u) * (Real.sin θ * Real.sin ((1 - k) * θ)) +
        (a - 1) * u * (Real.cos (k * θ) - Real.cos θ) := by
  intro u v; have hθ : θ ≠ 0 := fun h0 ↦ hsk (by simp [h0])
  have hsb : Real.sin (k * θ) * polarB k a θ =
      (1 - 2 * a) * Real.cos θ * Real.sin (k * θ) + Real.sin θ * Real.cos (k * θ) := by
    rw [polarB_of_ne_zero hθ]; field_simp [hsk]
  rw [show Real.sin θ * Real.sin (k * θ) * polarB k a θ =
    Real.sin θ * (Real.sin (k * θ) * polarB k a θ) by ring, hsb]
  dsimp only [u, v]
  rw [show (k + 1) * θ = k * θ + θ by ring, show (1 - k) * θ = θ - k * θ by ring,
    Real.cos_add, Real.sin_sub]
  linear_combination
    (a - 1) * (2 * Real.sin θ * Real.sin (k * θ)) * Real.cos (k * θ) * Real.cos_sq_add_sin_sq θ

private lemma polarB_pos_of_disc_nonneg_lt_one {k a θ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (ha : 1 < a) (hθ : θ ∈ Ioo 0 Real.pi) (hD : 0 ≤ polarDisc k a θ) : 0 < polarB k a θ := by
  have hs1 := Real.sin_pos_of_mem_Ioo hθ
  have hkθ : k * θ ∈ Ioo 0 Real.pi := ⟨mul_pos hk0 hθ.1, by nlinarith [hθ.1, hθ.2]⟩
  have hsk := Real.sin_pos_of_mem_Ioo hkθ
  have hv := (polarDisc_nonneg_pos_iff (by linarith) hs1 hsk).1.mp hD
  have h1k : (1 - k) * θ ∈ Ioo 0 Real.pi := ⟨mul_pos (by linarith) hθ.1, by nlinarith [hθ.1, hθ.2]⟩
  have hs_1k := Real.sin_pos_of_mem_Ioo h1k
  have hcos := Real.strictAntiOn_cos ⟨hkθ.1.le, hkθ.2.le⟩ ⟨hθ.1.le, hθ.2.le⟩ (by nlinarith [hθ.1])
  have hu : 0 < 2 * Real.sin θ * Real.sin (k * θ) := by positivity
  have hrhs : 0 < ((1 - Real.cos ((k + 1) * θ)) - a * (2 * Real.sin θ * Real.sin (k * θ))) *
      (Real.sin θ * Real.sin ((1 - k) * θ)) +
      (a - 1) * (2 * Real.sin θ * Real.sin (k * θ)) * (Real.cos (k * θ) - Real.cos θ) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity))
      (mul_pos (mul_pos (by linarith) hu) (by linarith))
  rw [← polarB_affine_ident (a := a) hsk.ne'] at hrhs
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hrhs (by nlinarith)) (mul_pos hs1 hsk).le

private lemma polarB_neg_of_disc_nonneg_gt_one {k a θ : ℝ} (hk : 1 < k) (ha : 1 < a)
    (hθ : θ ∈ Ioo 0 (Real.pi / k)) (hD : 0 ≤ polarDisc k a θ) : polarB k a θ < 0 := by
  have hk0 : 0 < k := by linarith
  have hkθ : k * θ ∈ Ioo 0 Real.pi :=
    ⟨mul_pos hk0 hθ.1, mul_comm θ k ▸ (lt_div_iff₀ hk0).mp hθ.2⟩
  have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, by nlinarith [hθ.1, hkθ.2]⟩
  have hs1 := Real.sin_pos_of_mem_Ioo hθ_pi; have hsk := Real.sin_pos_of_mem_Ioo hkθ
  have hv := (polarDisc_nonneg_pos_iff (by linarith) hs1 hsk).1.mp hD
  have hs_1k : Real.sin ((1 - k) * θ) < 0 := by
    rw [show (1 - k) * θ = -((k - 1) * θ) by ring, Real.sin_neg, neg_lt_zero]
    exact Real.sin_pos_of_mem_Ioo ⟨mul_pos (by linarith) hθ.1, by nlinarith [hθ.1, hkθ.2]⟩
  have hcos := Real.strictAntiOn_cos ⟨hθ_pi.1.le, hθ_pi.2.le⟩ ⟨hkθ.1.le, hkθ.2.le⟩
    (by nlinarith [hθ.1])
  have hu : 0 < 2 * Real.sin θ * Real.sin (k * θ) := by positivity
  have hrhs : ((1 - Real.cos ((k + 1) * θ)) - a * (2 * Real.sin θ * Real.sin (k * θ))) *
      (Real.sin θ * Real.sin ((1 - k) * θ)) +
      (a - 1) * (2 * Real.sin θ * Real.sin (k * θ)) * (Real.cos (k * θ) - Real.cos θ) < 0 :=
    add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (mul_nonpos_of_nonneg_of_nonpos hs1.le hs_1k.le))
      (mul_neg_of_pos_of_neg (mul_pos (by linarith) hu) (by linarith))
  rw [← polarB_affine_ident (a := a) hsk.ne'] at hrhs
  have hvu : 0 < (1 - Real.cos ((k + 1) * θ)) - 2 * Real.sin θ * Real.sin (k * θ) := by nlinarith
  exact neg_of_mul_neg_right (neg_of_mul_neg_right hrhs hvu.le) (mul_pos hs1 hsk).le

private lemma polar_quad_eq_mul_roots {k a θ r : ℝ} (ha : a ≠ 0) (hD : 0 ≤ polarDisc k a θ) :
    a * r ^ 2 + polarB k a θ * r + (a - 1) =
      a * (r - polarRMinus k a θ) * (r - polarRPlus k a θ) := by
  have hsq : Real.sqrt (polarDisc k a θ) ^ 2 = polarB k a θ ^ 2 - 4 * a * (a - 1) := by
    rw [Real.sq_sqrt hD, polarDisc_def]
  rw [polarRMinus_def, polarRPlus_def]; field_simp [ha]; linear_combination hsq

private lemma polar_roots_pos_of_b_neg {k a θ : ℝ} (ha : 1 < a) (hb : polarB k a θ < 0)
    (hD : 0 ≤ polarDisc k a θ) :
    0 < polarRMinus k a θ ∧ polarRMinus k a θ ≤ polarRPlus k a θ ∧
      (0 < polarDisc k a θ → polarRMinus k a θ < polarRPlus k a θ) := by
  have hsqrt_lt : Real.sqrt (polarDisc k a θ) < -polarB k a θ :=
    Real.sqrt_sq (by linarith : 0 ≤ -polarB k a θ) ▸
      Real.sqrt_lt_sqrt hD (by rw [polarDisc_def]; nlinarith)
  rw [polarRMinus_def, polarRPlus_def]
  exact ⟨div_pos (by linarith) (by linarith),
    div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (polarDisc k a θ)]) (by linarith),
    fun hDp ↦ div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.mpr hDp]) (by linarith)⟩

private lemma polar_quad_pos_of_disc_neg {k a θ r : ℝ} (ha : 0 < a) (hD : polarDisc k a θ < 0) :
    0 < a * r ^ 2 + polarB k a θ * r + (a - 1) := by
  have h4 : 0 < 4 * a * (a * r ^ 2 + polarB k a θ * r + (a - 1)) := by
    rw [show 4 * a * (a * r ^ 2 + polarB k a θ * r + (a - 1)) =
      (2 * a * r + polarB k a θ) ^ 2 - polarDisc k a θ by rw [polarDisc_def]; ring]
    nlinarith [sq_nonneg (2 * a * r + polarB k a θ)]
  nlinarith

/-! ### Shifted-Polar Component, Continuity, and Monotonicity Helpers -/

private lemma even_abs {f : ℝ → ℝ} (hf : ∀ θ, f (-θ) = f θ) (θ : ℝ) : f |θ| = f θ :=
  (le_or_gt 0 θ).elim (fun h ↦ by rw [abs_of_nonneg h]) (fun h ↦ by rw [abs_of_neg h, hf])

private lemma continuousOn_polarDisc_rPlus_rMinus {k a : ℝ} (hk : 0 < k) :
    let Θ := min Real.pi (Real.pi / k)
    ContinuousOn (polarDisc k a) (Ioo (-Θ) Θ) ∧
      ContinuousOn (polarRPlus k a) (Ioo (-Θ) Θ) ∧
      ContinuousOn (polarRMinus k a) (Ioo (-Θ) Θ) := by
  intro Θ; have hb := continuousOn_polarB_Ioo (a := a) hk
  have hD : ContinuousOn (polarDisc k a) (Ioo (-Θ) Θ) :=
    funext (polarDisc_def k a) ▸ (hb.pow 2).sub continuousOn_const
  exact ⟨hD, funext (polarRPlus_def k a) ▸
      (hb.neg.add (Real.continuous_sqrt.comp_continuousOn hD)).div_const (2 * a),
    funext (polarRMinus_def k a) ▸
      (hb.neg.sub (Real.continuous_sqrt.comp_continuousOn hD)).div_const (2 * a)⟩

private lemma continuousAt_shift_arg_norm {k : ℝ} {z : ℂ} (hr : 0 < ‖1 + z / (k : ℂ)‖)
    (hθ : |(1 + z / (k : ℂ)).arg| < Real.pi) :
    ContinuousAt (fun u : ℂ ↦ (1 + u / (k : ℂ)).arg) z ∧
      ContinuousAt (fun u : ℂ ↦ ‖1 + u / (k : ℂ)‖) z :=
  ⟨ContinuousAt.comp (f := fun u : ℂ ↦ 1 + u / (k : ℂ))
      (Complex.continuousAt_arg (shiftedPolar_mem_slitPlane hr hθ))
      (by fun_prop : Continuous fun u : ℂ ↦ 1 + u / (k : ℂ)).continuousAt,
    (by fun_prop : Continuous fun u : ℂ ↦ ‖1 + u / (k : ℂ)‖).continuousAt⟩

private lemma real_shift_norm_arg {k x : ℝ} (hwx : 0 < 1 + x / k) :
    ‖1 + (x : ℂ) / (k : ℂ)‖ = 1 + x / k ∧ (1 + (x : ℂ) / (k : ℂ)).arg = 0 := by
  have hwC : 1 + (x : ℂ) / (k : ℂ) = ((1 + x / k : ℝ) : ℂ) := by push_cast; rfl
  rw [hwC, Complex.norm_real, Real.norm_of_nonneg hwx.le, Complex.arg_ofReal_of_nonneg hwx.le]
  exact ⟨rfl, rfl⟩

private lemma ofReal_mem_domainF_of_pos {k γ x : ℝ} (hk : 0 < k) (hwx : 0 < 1 + x / k)
    (hγx : 1 + γ * x ≠ 0) : (x : ℂ) ∈ domainF (k : WithTop ℝ) γ := by
  obtain ⟨hn, ha⟩ := real_shift_norm_arg hwx
  exact (mem_domainF_coe_iff_of_shiftedPolar hk (hn ▸ hwx)
    (by rw [ha, abs_zero]; exact Real.pi_pos)).mpr fun h0 ↦
      hγx (by simpa using congr_arg Complex.re h0)

private lemma polar_tail_props {k a u : ℝ} (hk : 1 < k) (ha : 1 < a)
    (hu : u ∈ Ico 0 (Real.pi / k)) (hDu : 0 ≤ polarDisc k a u) (hbu : polarB k a u < 0)
    (hbp : ∀ θ ∈ Ioo u (Real.pi / k), deriv (polarB k a) θ < 0) :
    (∀ θ ∈ Ioo u (Real.pi / k),
      polarB k a θ < 0 ∧ 0 < polarDisc k a θ ∧ 0 < polarRMinus k a θ ∧
        polarRMinus k a θ < polarRPlus k a θ) ∧
      StrictMonoOn (polarRPlus k a) (Ico u (Real.pi / k)) ∧
      StrictAntiOn (polarRMinus k a) (Ico u (Real.pi / k)) ∧
      Tendsto (polarRMinus k a) (𝓝[<] (Real.pi / k)) (𝓝 0) := by
  have hk0 : 0 < k := by linarith
  have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hmin : min Real.pi (Real.pi / k) = Real.pi / k := min_eq_right hpi.le
  obtain ⟨hD_c, hrP_c, hrM_c⟩ := continuousOn_polarDisc_rPlus_rMinus (k := k) (a := a) hk0
  have hsub : Ico u (Real.pi / k) ⊆ Ioo (-min Real.pi (Real.pi / k))
      (min Real.pi (Real.pi / k)) := by
    rw [hmin]; exact fun θ hθ ↦ ⟨by linarith [div_pos Real.pi_pos hk0, hu.1, hθ.1], hθ.2⟩
  have h_int : interior (Ico u (Real.pi / k)) = Ioo u (Real.pi / k) := interior_Ico
  have hmono : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ioo (-min Real.pi (Real.pi / k))
      (min Real.pi (Real.pi / k))) → (∀ θ ∈ Ioo u (Real.pi / k), 0 < deriv f θ) →
      StrictMonoOn f (Ico u (Real.pi / k)) := fun hc hd ↦
    strictMonoOn_of_deriv_pos (convex_Ico u _) (hc.mono hsub) fun θ hθ ↦ hd θ (h_int ▸ hθ)
  have hanti : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ioo (-min Real.pi (Real.pi / k))
      (min Real.pi (Real.pi / k))) → (∀ θ ∈ Ioo u (Real.pi / k), deriv f θ < 0) →
      StrictAntiOn f (Ico u (Real.pi / k)) := fun hc hd ↦
    strictAntiOn_of_deriv_neg (convex_Ico u _) (hc.mono hsub) fun θ hθ ↦ hd θ (h_int ▸ hθ)
  have hb_neg : ∀ θ ∈ Ioo u (Real.pi / k), polarB k a θ < 0 := fun θ hθ ↦
    (hanti (continuousOn_polarB_Ioo hk0) hbp ⟨le_rfl, hu.2⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1).trans hbu
  have hsk_ne : ∀ θ ∈ Ioo u (Real.pi / k), Real.sin (k * θ) ≠ 0 := fun θ hθ ↦
    (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 (hu.1.trans_lt hθ.1),
      mul_comm θ k ▸ (lt_div_iff₀ hk0).mp hθ.2⟩).ne'
  have hD_pos : ∀ θ ∈ Ioo u (Real.pi / k), 0 < polarDisc k a θ := fun θ hθ ↦
    hDu.trans_lt ((hmono hD_c fun t ht ↦ by
      rw [deriv_polarDisc (hsk_ne t ht)]
      exact mul_pos_of_neg_of_neg (by linarith [hb_neg t ht]) (hbp t ht))
      ⟨le_rfl, hu.2⟩ ⟨hθ.1.le, hθ.2⟩ hθ.1)
  have hroots : ∀ θ ∈ Ioo u (Real.pi / k),
      0 < polarRMinus k a θ ∧ polarRMinus k a θ < polarRPlus k a θ := fun θ hθ ↦
    ⟨(polar_roots_pos_of_b_neg ha (hb_neg θ hθ) (hD_pos θ hθ).le).1,
      (polar_roots_pos_of_b_neg ha (hb_neg θ hθ) (hD_pos θ hθ).le).2.2 (hD_pos θ hθ)⟩
  have hrP_mono := hmono hrP_c fun θ hθ ↦ by
    rw [deriv_polarRPlus (by linarith) (hsk_ne θ hθ) (hD_pos θ hθ)]
    exact div_pos (mul_pos (neg_pos.mpr (hbp θ hθ)) ((hroots θ hθ).1.trans (hroots θ hθ).2))
      (Real.sqrt_pos.mpr (hD_pos θ hθ))
  have hrM_anti := hanti hrM_c fun θ hθ ↦ by
    rw [deriv_polarRMinus (by linarith) (hsk_ne θ hθ) (hD_pos θ hθ)]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hbp θ hθ) (hroots θ hθ).1)
      (Real.sqrt_pos.mpr (hD_pos θ hθ))
  have hrM_lim : Tendsto (polarRMinus k a) (𝓝[<] (Real.pi / k)) (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := (a - 1) / a)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_polar_asymptote_pos hk (by linarith : 0 < a)).1)
    rw [mul_zero] at h0; refine h0.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hu.2] with θ hθ
    have hrP_pos := (hroots θ hθ).1.trans (hroots θ hθ).2
    have hsq : Real.sqrt (polarDisc k a θ) ^ 2 = polarB k a θ ^ 2 - 4 * a * (a - 1) := by
      rw [Real.sq_sqrt (hD_pos θ hθ).le, polarDisc_def]
    have hprod : polarRPlus k a θ * polarRMinus k a θ = (a - 1) / a := by
      rw [polarRPlus_def, polarRMinus_def]; field_simp [(by linarith : a ≠ 0)]
      linear_combination -hsq
    dsimp [Function.comp_apply]
    rw [← hprod, mul_comm (polarRPlus k a θ), mul_assoc, mul_inv_cancel₀ hrP_pos.ne', mul_one]
  exact ⟨fun θ hθ ↦ ⟨hb_neg θ hθ, hD_pos θ hθ, (hroots θ hθ).1, (hroots θ hθ).2⟩,
    hrP_mono, hrM_anti, hrM_lim⟩

private lemma neg_coe_notMem_omegaPosSet {k : ℝ} (hk : 1 < k) (γ : ℝ) :
    (-(k : ℂ)) ∉ omegaPosSet (k : WithTop ℝ) γ := by
  intro hmem; rw [omegaPosSet_def, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hmem
  obtain ⟨ε, hε, hball⟩ := hmem; have hk0 : 0 < k := by linarith
  set r : ℝ := ε / (2 * k); have hr : 0 < r := div_pos hε (by positivity)
  set θ₀ : ℝ := Real.pi / k
  have hθ₀ : θ₀ ∈ Ioo 0 Real.pi :=
    ⟨div_pos Real.pi_pos hk0, (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])⟩
  set u : ℂ := (k : ℂ) * ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) - 1)
  have hu_ball : u ∈ Metric.ball (-(k : ℂ)) ε := by
    rw [Metric.mem_ball, dist_eq_norm,
      show u - -(k : ℂ) = (k : ℂ) * (r : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) by dsimp [u]; ring,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk0.le,
      Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one,
      show k * r = ε / 2 by dsimp [r]; field_simp [hk0.ne']]
    linarith
  have him : 0 < u.im := (polar_re_im k r θ₀).2 ▸
    mul_pos (mul_pos hk0 hr) (Real.sin_pos_of_mem_Ioo hθ₀)
  have harg : argShift k u.re u.im = θ₀ := by
    rw [argShift_def, Complex.re_add_im,
      (shift_of_polar hk0 hr ⟨by linarith [hθ₀.1, Real.pi_pos], hθ₀.2⟩).2.2]
  rcases (hasPositiveF_def _ _ _).mp (hball hu_ball).2 with ⟨_, hval, _⟩ | ⟨him0, _⟩
  · rw [implicitFAngleValid_coe, harg, mul_div_cancel₀ _ hk0.ne', Real.sin_pi] at hval
    exact hval rfl
  · exact absurd him0 him.ne'

private lemma closure_inter_omegaPosSet_polar {k γ : ℝ} (hk : 1 < k) {S : Set ℂ}
    (hS : ∀ u ∈ S, |(1 + u / (k : ℂ)).arg| < Real.pi / k) {z : ℂ} (hcl : z ∈ closure S)
    (hpos : z ∈ omegaPosSet (k : WithTop ℝ) γ) :
    0 < ‖1 + z / (k : ℂ)‖ ∧ |(1 + z / (k : ℂ)).arg| < Real.pi / k ∧
      z ∈ domainF (k : WithTop ℝ) γ ∧ HasPositiveF (k : WithTop ℝ) γ z := by
  have hk0 : 0 < k := by linarith
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have hΘ_lt : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hz_df := interior_subset (omegaPosSet_def (k : WithTop ℝ) γ ▸ hpos)
  have hr : 0 < ‖1 + z / (k : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦
    neg_coe_notMem_omegaPosSet hk γ <| by
      have : z = -(k : ℂ) := (div_eq_iff hkC).mp (eq_neg_of_add_eq_zero_right h0) ▸ by ring
      rwa [← this]
  refine ⟨hr, lt_of_le_of_ne (abs_arg_le_of_mem_closure hk0 hΘ_lt.le hS hr hcl) fun heq ↦ ?_,
    hz_df.1, hz_df.2⟩
  have hsk0 : Real.sin (k * argShift k z.re z.im) = 0 := by
    rw [argShift_def, Complex.re_add_im]
    rcases abs_eq (div_pos Real.pi_pos hk0).le |>.mp heq with h1 | h2
    · rw [h1, mul_div_cancel₀ _ hk0.ne', Real.sin_pi]
    · rw [h2, mul_neg, mul_div_cancel₀ _ hk0.ne', Real.sin_neg, Real.sin_pi, neg_zero]
  rcases (hasPositiveF_def _ _ _).mp hz_df.2 with ⟨_, hval, _⟩ | ⟨him0, _⟩
  · exact (implicitFAngleValid_coe _ _ _).mp hval hsk0
  · have hw_im : (1 + z / (k : ℂ)).im = 0 := by rw [(shift_re_im k z).2, him0, zero_div]
    have hsin0 : Real.sin (1 + z / (k : ℂ)).arg = 0 := by
      rw [Complex.sin_arg, hw_im, zero_div]
    have hp : 0 < Real.sin |(1 + z / (k : ℂ)).arg| :=
      heq ▸ Real.sin_pos_of_mem_Ioo ⟨div_pos Real.pi_pos hk0, hΘ_lt⟩
    rcases le_or_gt 0 (1 + z / (k : ℂ)).arg with hnn | hng
    · rw [abs_of_nonneg hnn, hsin0] at hp; exact lt_irrefl _ hp
    · rw [abs_of_neg hng, Real.sin_neg, hsin0, neg_zero] at hp; exact lt_irrefl _ hp

/-! ### Case (5a): $\kappa > 1$, $\gamma\kappa > 1$, and $\Delta_{\kappa,\gamma} \ge 0$ -/

/-- Polar monotonicity, positivity, and boundary limit properties in Case (5a) ($\kappa > 1$,
$a > 1$, and $D(0) \ge 0$). -/
theorem polar_case5a_props {k a : ℝ} (hk : 1 < k) (ha : 1 < a) (hD0 : 0 ≤ polarDisc k a 0) :
    a < funcG k ∧
      (∀ θ ∈ Ioo 0 (Real.pi / k),
        deriv (polarB k a) θ < 0 ∧ polarB k a θ < 0 ∧ 0 < polarDisc k a θ ∧
          0 < polarRMinus k a θ ∧ polarRMinus k a θ < polarRPlus k a θ) ∧
      StrictMonoOn (polarRPlus k a) (Ico 0 (Real.pi / k)) ∧
      StrictAntiOn (polarRMinus k a) (Ico 0 (Real.pi / k)) ∧
      Tendsto (polarRMinus k a) (𝓝[<] (Real.pi / k)) (𝓝 0) := by
  have hk0 : 0 < k := by linarith
  have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have ha_lt_G : a < funcG k := by
    have h4a : 4 * a * k ≤ (k + 1) ^ 2 := by
      have hD0_eq : polarDisc k a 0 = ((k + 1) / k) ^ 2 - 4 * a / k := by
        rw [polarDisc_def, polarB_zero]; field_simp [hk0.ne']; ring
      rw [hD0_eq] at hD0; field_simp [hk0.ne'] at hD0; nlinarith
    rw [funcG_def, lt_div_iff₀ (by positivity : 0 < 6 * k)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hk)]
  have hbp : ∀ θ ∈ Ioo 0 (Real.pi / k), deriv (polarB k a) θ < 0 := fun θ hθ ↦
    lemma_func_b_prime_neg (Or.inr hk) ha_lt_G.le θ (by rwa [min_eq_right hpi.le])
  have hb0 : polarB k a 0 < 0 := by rw [polarB_zero, sub_lt_zero, div_lt_iff₀ hk0]; nlinarith
  obtain ⟨htail, hrP, hrM, hlim⟩ :=
    polar_tail_props hk ha ⟨le_rfl, div_pos Real.pi_pos hk0⟩ hD0 hb0 hbp
  exact ⟨ha_lt_G, fun θ hθ ↦ ⟨hbp θ hθ, (htail θ hθ).1, (htail θ hθ).2.1, (htail θ hθ).2.2.1,
    (htail θ hθ).2.2.2⟩, hrP, hrM, hlim⟩

private lemma quadAlpha_shift_case5a {k γ : ℝ} (hk : 1 < k) (ha : 1 < γ * k)
    (hD : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    let a := γ * k
    0 < γ ∧ (quadAlpha1 (k : WithTop ℝ) γ).im = 0 ∧ (quadAlpha2 (k : WithTop ℝ) γ).im = 0 ∧
      1 + (quadAlpha1 (k : WithTop ℝ) γ).re / k = polarRMinus k a 0 ∧
      1 + (quadAlpha2 (k : WithTop ℝ) γ).re / k = polarRPlus k a 0 ∧
      -1 / γ < (quadAlpha1 (k : WithTop ℝ) γ).re ∧ 0 < polarRMinus k a 0 ∧
      polarRPlus k a 0 < 1 := by
  intro a; have hk0 : 0 < k := by linarith
  have hγ : 0 < γ := pos_of_mul_pos_left (by linarith : 0 < γ * k) hk0.le
  obtain ⟨him1, him2⟩ := quadAlpha_im_eq_zero_of_disc_nonneg hD
  have hD0 : 0 ≤ polarDisc k a 0 := (polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hD
  have hb0 : polarB k a 0 < 0 := by rw [polarB_zero, sub_lt_zero, div_lt_iff₀ hk0]; nlinarith
  obtain ⟨hrM_pos, hrM_le_P, _⟩ := polar_roots_pos_of_b_neg ha hb0 hD0
  have hΔ : polarDisc k a 0 = quadDisc (k : WithTop ℝ) γ := polarDisc_zero_eq_quadDisc hk0.ne' γ
  have hfac : ∀ z : ℂ, quadPoly (k : WithTop ℝ) γ z =
      (γ : ℂ) * (z - ((k * (polarRMinus k a 0 - 1) : ℝ) : ℂ)) *
        (z - ((k * (polarRPlus k a 0 - 1) : ℝ) : ℂ)) := fun z ↦ by
    have hsum : γ * k ^ 2 * (polarRMinus k a 0 + polarRPlus k a 0) =
        2 * γ * k ^ 2 - k - 1 := by
      rw [polarRMinus_def, polarRPlus_def, polarB_zero]; dsimp [a]
      field_simp [hk0.ne', hγ.ne']; ring
    have hprod : γ * k * (polarRMinus k a 0 * polarRPlus k a 0) = γ * k - 1 := by
      have hsq : Real.sqrt (polarDisc k a 0) ^ 2 = polarB k a 0 ^ 2 - 4 * a * (a - 1) := by
        rw [Real.sq_sqrt hD0, polarDisc_def]
      rw [polarRMinus_def, polarRPlus_def]; dsimp [a]; field_simp [hk0.ne', hγ.ne']
      linear_combination -hsq
    have hsC : (γ : ℂ) * (k : ℂ) ^ 2 *
        ((polarRMinus k a 0 : ℂ) + (polarRPlus k a 0 : ℂ)) =
        2 * (γ : ℂ) * (k : ℂ) ^ 2 - (k : ℂ) - 1 := by exact_mod_cast hsum
    have hpC : (γ : ℂ) * (k : ℂ) * ((polarRMinus k a 0 : ℂ) * (polarRPlus k a 0 : ℂ)) =
        (γ : ℂ) * (k : ℂ) - 1 := by exact_mod_cast hprod
    rw [quadPoly_coe]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk0.ne']
    linear_combination (z + (k : ℂ)) * hsC - (k : ℂ) ^ 2 * hpC
  have ha1_eq : quadAlpha1 (k : WithTop ℝ) γ = ((quadAlpha1 (k : WithTop ℝ) γ).re : ℂ) :=
    Complex.ext rfl (by simpa using him1)
  have ha2_eq : quadAlpha2 (k : WithTop ℝ) γ = ((quadAlpha2 (k : WithTop ℝ) γ).re : ℂ) :=
    Complex.ext rfl (by simpa using him2)
  set x₁ := k * (polarRMinus k a 0 - 1); set x₂ := k * (polarRPlus k a 0 - 1)
  set y₁ := (quadAlpha1 (k : WithTop ℝ) γ).re; set y₂ := (quadAlpha2 (k : WithTop ℝ) γ).re
  have hreal : ∀ t : ℝ, (t - x₁) * (t - x₂) = (t - y₁) * (t - y₂) := fun t ↦ by
    have heq := (hfac t).symm.trans (quadPoly_eq_mul_roots (k : WithTop ℝ) hγ.ne' t)
    rw [ha1_eq, ha2_eq] at heq
    exact mul_left_cancel₀ hγ.ne' (by simpa [mul_assoc] using congrArg Complex.re heq)
  have hle_x : x₁ ≤ x₂ := by dsimp [x₁, x₂]; nlinarith
  have hle_y : y₁ ≤ y₂ := quadAlpha1_re_le_quadAlpha2_re (k : WithTop ℝ) γ
  have hsum_xy : x₁ + x₂ = y₁ + y₂ := by linarith [hreal 0, hreal 1]
  have hroot : (x₁ - y₁) * (x₁ - y₂) = 0 := by simpa using (hreal x₁).symm
  have hx1_eq : y₁ = x₁ := (mul_eq_zero.mp hroot).elim (fun h ↦ by linarith) fun h ↦ by linarith
  have hx2_eq : y₂ = x₂ := by linarith
  have hr1 : 1 + y₁ / k = polarRMinus k a 0 := by
    rw [hx1_eq]; dsimp [x₁]; field_simp [hk0.ne']; ring
  have hr2 : 1 + y₂ / k = polarRPlus k a 0 := by
    rw [hx2_eq]; dsimp [x₂]; field_simp [hk0.ne']; ring
  have hsum_r : polarRMinus k a 0 + polarRPlus k a 0 = -polarB k a 0 / a := by
    rw [polarRMinus_def, polarRPlus_def]; field_simp [(by linarith : a ≠ 0)]; ring
  have hrP_lt_one : polarRPlus k a 0 < 1 := by
    have hq1 : 0 < a * (1 : ℝ) ^ 2 + polarB k a 0 * 1 + (a - 1) := by
      rw [polarB_zero, show a * 1 ^ 2 + ((k + 1) / k - 2 * a) * 1 + (a - 1) = 1 / k by
        field_simp [hk0.ne']; ring]; positivity
    rw [polar_quad_eq_mul_roots (by linarith : a ≠ 0) hD0] at hq1
    have hmid : polarRMinus k a 0 + polarRPlus k a 0 < 2 := by
      rw [hsum_r, polarB_zero, div_lt_iff₀ (by linarith), show -((k + 1) / k - 2 * a) =
        2 * a - (k + 1) / k by ring]
      linarith [div_pos (by linarith : 0 < k + 1) hk0]
    by_contra hge; push Not at hge
    nlinarith [mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ 1 - polarRMinus k a 0))
      (by linarith : 1 - polarRPlus k a 0 ≤ 0)]
  have hinv_lt_x1 : -1 / γ < y₁ := by
    have hq2 : 0 < a * (1 - 1 / a) ^ 2 + polarB k a 0 * (1 - 1 / a) + (a - 1) := by
      rw [polarB_zero, show a * (1 - 1 / a) ^ 2 + ((k + 1) / k - 2 * a) * (1 - 1 / a) +
        (a - 1) = (a - 1) / (a * k) by field_simp [(by linarith : a ≠ 0), hk0.ne']; ring]
      positivity
    rw [polar_quad_eq_mul_roots (by linarith : a ≠ 0) hD0] at hq2
    have hmid : 2 * (1 - 1 / a) < polarRMinus k a 0 + polarRPlus k a 0 := by
      rw [hsum_r, polarB_zero, lt_div_iff₀ (by linarith), show -((k + 1) / k - 2 * a) =
        2 * a - (k + 1) / k by ring, show 2 * (1 - 1 / a) * a = 2 * a - 2 by
        field_simp [(by linarith : a ≠ 0)], sub_lt_sub_iff_left, div_lt_iff₀ hk0]
      linarith
    have hlt_r : 1 - 1 / a < polarRMinus k a 0 := by
      by_contra hle; push Not at hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ (1 - 1 / a) - polarRMinus k a 0))
        (by linarith : (1 - 1 / a) - polarRPlus k a 0 ≤ 0)]
    have h3 : 1 + (-1 / γ) / k = 1 - 1 / a := by dsimp [a]; field_simp [hk0.ne', hγ.ne']; ring
    exact (div_lt_div_iff_of_pos_right hk0).mp (by linarith [hr1])
  exact ⟨hγ, him1, him2, hr1, hr2, hinv_lt_x1, hrM_pos, hrP_lt_one⟩

/-- Shifted-polar epigraph formula for $\Omega_{\kappa,\gamma}$ in Case (5a) ($\kappa > 1$,
$\gamma\kappa > 1$, and $\Delta_{\kappa,\gamma} \ge 0$). -/
theorem omegaDomain_coe_of_gt_one_disc_nonneg {k γ : ℝ} (hk : 1 < k) (ha : 1 < γ * k)
    (hD : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    omegaDomain (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        |(1 + z / (k : ℂ)).arg| < Real.pi / k ∧
        polarRPlus k (γ * k) (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖} := by
  set a := γ * k; have hk0 : 0 < k := by linarith
  have hΘ_lt : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hmin : min Real.pi (Real.pi / k) = Real.pi / k := min_eq_right hΘ_lt.le
  have hD0 : 0 ≤ polarDisc k a 0 := (polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hD
  obtain ⟨_, hprops, hrP_mono, _, _⟩ := polar_case5a_props hk ha hD0
  obtain ⟨_, _, _, _, _, _, hrM0_pos, hrP0_lt_one⟩ := quadAlpha_shift_case5a hk ha hD
  have hb0 : polarB k a 0 < 0 := by rw [polarB_zero, sub_lt_zero, div_lt_iff₀ hk0]; nlinarith
  have hrP0_pos := hrM0_pos.trans_le (polar_roots_pos_of_b_neg ha hb0 hD0).2.1
  have hrP_cont : ContinuousOn (polarRPlus k a) (Ioo (-(Real.pi / k)) (Real.pi / k)) :=
    hmin ▸ (continuousOn_polarDisc_rPlus_rMinus (k := k) (a := a) hk0).2.1
  have hrP_ge0 : ∀ θ, |θ| < Real.pi / k → polarRPlus k a 0 ≤ polarRPlus k a θ := fun θ hθ ↦ by
    rw [← even_abs (polarRPlus_neg k a) θ]
    rcases eq_or_lt_of_le (abs_nonneg θ) with h0 | hp; · rw [← h0]
    exact (hrP_mono ⟨le_rfl, div_pos Real.pi_pos hk0⟩ ⟨hp.le, hθ⟩ hp).le
  have hDb_even : ∀ θ, |θ| < Real.pi / k → 0 ≤ polarDisc k a θ ∧ polarB k a θ < 0 := fun θ hθ ↦ by
    rw [← even_abs (polarDisc_neg k a) θ, ← even_abs (polarB_neg k a) θ]
    rcases eq_or_lt_of_le (abs_nonneg θ) with h0 | hp; · exact h0 ▸ ⟨hD0, hb0⟩
    exact ⟨(hprops |θ| ⟨hp, hθ⟩).2.2.1.le, (hprops |θ| ⟨hp, hθ⟩).2.1⟩
  let S := {z ∈ domainF (k : WithTop ℝ) γ |
    |(1 + z / (k : ℂ)).arg| < Real.pi / k ∧
    polarRPlus k a (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖}
  have hopen := isOpen_polar_epigraph (γ := γ) hk0 hΘ_lt.le hrP_cont fun θ hθ ↦
    hrP0_pos.le.trans (hrP_ge0 θ (abs_lt.mpr hθ))
  have hpre := isPreconnected_polar_epigraph (γ := γ) hk0 hΘ_lt.le hrP_cont fun θ hθ ↦
    hrP0_pos.le.trans (hrP_ge0 θ (abs_lt.mpr hθ))
  have hsub : S ⊆ omegaPosSet (k : WithTop ℝ) γ := omegaPosSet_def (k : WithTop ℝ) γ ▸
    hopen.subset_interior_iff.mpr fun z ⟨hz_dom, hθ, hr⟩ ↦ by
      obtain ⟨hDθ, hbθ⟩ := hDb_even _ hθ
      have hr_pos := lt_trans (lt_of_lt_of_le hrP0_pos (hrP_ge0 _ hθ)) hr
      refine ⟨hz_dom, (hasPositiveF_coe_polar_iff hk0 hr_pos (by rwa [hmin])).mpr ?_⟩
      rw [polar_quad_eq_mul_roots (by linarith : a ≠ 0) hDθ]
      exact mul_pos (mul_pos (by linarith)
        (sub_pos.mpr ((polar_roots_pos_of_b_neg ha hbθ hDθ).2.1.trans_lt hr))) (sub_pos.mpr hr)
  refine omegaDomain_eq_of_isPreconnected_clopen
    ⟨zero_mem_domainF (by simp [hk0.ne']) γ, by simp [div_pos Real.pi_pos hk0],
      by simpa using hrP0_lt_one⟩
    hpre hopen hsub fun z ⟨hcl, hpos⟩ ↦ ?_
  obtain ⟨hr, hθ, hz_dom, hz_pos⟩ := closure_inter_omegaPosSet_polar hk (S := S)
    (fun _ hu ↦ hu.2.1) hcl hpos
  obtain ⟨hc_arg, hc_norm⟩ := continuousAt_shift_arg_norm hr (hθ.trans hΘ_lt)
  have hc_diff := hc_norm.sub (ContinuousAt.comp (g := polarRPlus k a)
    (hrP_cont.continuousAt (Ioo_mem_nhds (abs_lt.mp hθ).1 (abs_lt.mp hθ).2)) hc_arg)
  have hge : polarRPlus k a (1 + z / (k : ℂ)).arg ≤ ‖1 + z / (k : ℂ)‖ := by
    by_contra hlt; push Not at hlt
    obtain ⟨u, hu_neg, hu_S⟩ := mem_closure_iff_nhds.mp hcl _
      (hc_diff.eventually (gt_mem_nhds (sub_neg.mpr hlt)))
    exact lt_asymm (sub_neg.mp hu_neg) hu_S.2.2
  have hq_pos := (hasPositiveF_coe_polar_iff hk0 hr (by rwa [hmin])).mp hz_pos
  refine ⟨hz_dom, hθ, lt_of_le_of_ne hge fun heq ↦ ?_⟩
  rw [polar_quad_eq_mul_roots (by linarith : a ≠ 0) (hDb_even _ hθ).1, ← heq, sub_self,
    mul_zero] at hq_pos
  exact lt_irrefl _ hq_pos

/-- Frontier and closure classification for Case (5a) ($\kappa > 1$, $\gamma\kappa > 1$, and
$\Delta_{\kappa,\gamma} \ge 0$), showing $\alpha_2 \in \partial\Omega_{\kappa,\gamma}$,
$-\kappa, -1/\gamma \notin \overline{\Omega_{\kappa,\gamma}}$, and
$\alpha_1 \notin \overline{\Omega_{\kappa,\gamma}} \iff \Delta_{\kappa,\gamma} > 0$. -/
theorem omegaDomain_coe_of_gt_one_disc_nonneg_frontier {k γ : ℝ} (hk : 1 < k) (ha : 1 < γ * k)
    (hD : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    quadAlpha2 (k : WithTop ℝ) γ ∈ frontier (omegaDomain (k : WithTop ℝ) γ) ∧
      (-(k : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) ∧
      (-1 / (γ : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) ∧
      (quadAlpha1 (k : WithTop ℝ) γ ∉ closure (omegaDomain (k : WithTop ℝ) γ) ↔
        0 < quadDisc (k : WithTop ℝ) γ) := by
  set a := γ * k; have hk0 : 0 < k := by linarith
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have hD0 : 0 ≤ polarDisc k a 0 := (polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hD
  have hb0 : polarB k a 0 < 0 := by rw [polarB_zero, sub_lt_zero, div_lt_iff₀ hk0]; nlinarith
  obtain ⟨_, _, hrP_mono, _, _⟩ := polar_case5a_props hk ha hD0
  obtain ⟨hγ, him1, him2, hr1, hr2, hinv, hrM_pos, _⟩ := quadAlpha_shift_case5a hk ha hD
  have ha1_eq : quadAlpha1 (k : WithTop ℝ) γ = ((quadAlpha1 (k : WithTop ℝ) γ).re : ℂ) :=
    Complex.ext rfl (by simpa using him1)
  have ha2_eq : quadAlpha2 (k : WithTop ℝ) γ = ((quadAlpha2 (k : WithTop ℝ) γ).re : ℂ) :=
    Complex.ext rfl (by simpa using him2)
  have hrP0_pos := hrM_pos.trans_le (polar_roots_pos_of_b_neg ha hb0 hD0).2.1
  have hdom_eq := omegaDomain_coe_of_gt_one_disc_nonneg hk ha hD
  have hcl_rad : ∀ z ∈ closure (omegaDomain (k : WithTop ℝ) γ),
      polarRPlus k a 0 ≤ ‖1 + z / (k : ℂ)‖ := by
    refine closure_minimal (fun z hz ↦ ?_)
      (isClosed_le continuous_const (by fun_prop : Continuous fun z : ℂ ↦ ‖1 + z / (k : ℂ)‖))
    rw [hdom_eq] at hz
    have hge : polarRPlus k a 0 ≤ polarRPlus k a |(1 + z / (k : ℂ)).arg| := by
      rcases eq_or_lt_of_le (abs_nonneg (1 + z / (k : ℂ)).arg) with h0 | hp; · rw [← h0]
      exact (hrP_mono ⟨le_rfl, div_pos Real.pi_pos hk0⟩ ⟨hp.le, hz.2.1⟩ hp).le
    exact (even_abs (polarRPlus_neg k a) _ ▸ hge).trans hz.2.2.le
  have ha2_fr : quadAlpha2 (k : WithTop ℝ) γ ∈ frontier (omegaDomain (k : WithTop ℝ) γ) := by
    rw [(isOpen_omegaDomain _ _).frontier_eq]
    obtain ⟨hn2, harg2⟩ := real_shift_norm_arg (k := k) (x := (quadAlpha2 (k : WithTop ℝ) γ).re)
      (hr2.symm ▸ hrP0_pos)
    have hlim : Tendsto (fun t : ℝ ↦ (((quadAlpha2 (k : WithTop ℝ) γ).re + t : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (quadAlpha2 (k : WithTop ℝ) γ)) := by
      have h0 := ((by fun_prop : Continuous fun t : ℝ ↦
        (((quadAlpha2 (k : WithTop ℝ) γ).re + t : ℝ) : ℂ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [add_zero, ← ha2_eq] at h0
    refine ⟨mem_closure_of_tendsto hlim ?_, fun hmem ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hrδ : 0 < 1 + ((quadAlpha2 (k : WithTop ℝ) γ).re + t) / k := by
        rw [add_div, ← add_assoc, hr2]; exact add_pos hrP0_pos (div_pos ht hk0)
      obtain ⟨hnδ, hargδ⟩ := real_shift_norm_arg hrδ
      rw [hdom_eq]
      refine ⟨ofReal_mem_domainF_of_pos hk0 hrδ fun h0 ↦ ?_,
        by rw [hargδ, abs_zero]; exact div_pos Real.pi_pos hk0,
        by rw [hargδ, hnδ, add_div, ← add_assoc, hr2]; linarith [div_pos ht hk0]⟩
      have hx2_gt := hinv.trans_le (quadAlpha1_re_le_quadAlpha2_re (k : WithTop ℝ) γ)
      nlinarith [mul_lt_mul_of_pos_left hx2_gt hγ, div_mul_cancel₀ (-1 : ℝ) hγ.ne', mul_pos hγ ht]
    · rw [hdom_eq, ha2_eq] at hmem; have h2 := hmem.2.2; rw [harg2, hn2, hr2] at h2
      exact lt_irrefl _ h2
  have hnk_cl : (-(k : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) := fun hc ↦ by
    have := hcl_rad _ hc; rw [neg_div, div_self hkC, add_neg_cancel, norm_zero] at this; linarith
  have hinv_cl : (-1 / (γ : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) := fun hc ↦ by
    have h1 : 1 + (-1 / γ) / k = 1 - 1 / a := by dsimp [a]; field_simp [hk0.ne', hγ.ne']; ring
    obtain ⟨hni, _⟩ := real_shift_norm_arg (h1 ▸ sub_pos.mpr ((div_lt_one (by linarith)).mpr ha))
    have hrad := hcl_rad _ hc
    rw [show (-1 / (γ : ℂ)) = ((-1 / γ : ℝ) : ℂ) by push_cast; rfl, hni] at hrad
    have h2 : (-1 / γ) / k < (quadAlpha2 (k : WithTop ℝ) γ).re / k :=
      (div_lt_div_iff_of_pos_right hk0).mpr
        (hinv.trans_le (quadAlpha1_re_le_quadAlpha2_re (k : WithTop ℝ) γ))
    linarith [hr2]
  refine ⟨ha2_fr, hnk_cl, hinv_cl, ⟨fun hnot ↦ lt_of_le_of_ne hD fun h0 ↦ hnot ?_,
      fun hDp hc ↦ ?_⟩⟩
  · have heq_r : polarRMinus k a 0 = polarRPlus k a 0 := by
      rw [polarRMinus_def, polarRPlus_def, polarDisc_zero_eq_quadDisc hk0.ne', ← h0,
        Real.sqrt_zero]; ring
    have heq_re : (quadAlpha1 (k : WithTop ℝ) γ).re = (quadAlpha2 (k : WithTop ℝ) γ).re :=
      (div_left_inj₀ hk0.ne').mp (by linarith [hr1, hr2, heq_r])
    rw [ha1_eq, heq_re, ← ha2_eq]; exact ha2_fr.1
  · obtain ⟨hn1, _⟩ := real_shift_norm_arg (k := k) (x := (quadAlpha1 (k : WithTop ℝ) γ).re)
      (hr1.symm ▸ hrM_pos)
    have hrad := hcl_rad _ hc; rw [ha1_eq, hn1, hr1] at hrad
    linarith [(polar_roots_pos_of_b_neg ha hb0 hD0).2.2
      ((polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hDp)]

/-- Boundary-case witness at $\kappa = 2, \gamma = 9/16$ ($\gamma\kappa = 9/8 > 1$,
$\Delta_{2, 9/16} = 0$): $\alpha_1 = \alpha_2 \in \partial\Omega_{2, 9/16} \subseteq
\overline{\Omega_{2, 9/16}}$. -/
theorem prop_Omega_case5a_alpha1_closure_counterexample :
    (1 : ℝ) < 2 ∧ (1 : ℝ) < (9 / 16 : ℝ) * 2 ∧ quadDisc ((2 : ℝ) : WithTop ℝ) (9 / 16) = 0 ∧
      quadAlpha1 ((2 : ℝ) : WithTop ℝ) (9 / 16) = quadAlpha2 ((2 : ℝ) : WithTop ℝ) (9 / 16) ∧
      quadAlpha1 ((2 : ℝ) : WithTop ℝ) (9 / 16) ∈
        frontier (omegaDomain ((2 : ℝ) : WithTop ℝ) (9 / 16)) ∧
      quadAlpha1 ((2 : ℝ) : WithTop ℝ) (9 / 16) ∈
        closure (omegaDomain ((2 : ℝ) : WithTop ℝ) (9 / 16)) := by
  have hD : quadDisc ((2 : ℝ) : WithTop ℝ) (9 / 16) = 0 := by rw [quadDisc_coe]; norm_num
  obtain ⟨hfr2, _, _, _⟩ := omegaDomain_coe_of_gt_one_disc_nonneg_frontier (k := 2)
    (γ := 9 / 16) (by norm_num) (by norm_num) hD.ge
  obtain ⟨_, him1, him2, hr1, hr2, _, _, _⟩ := quadAlpha_shift_case5a (k := 2) (γ := 9 / 16)
    (by norm_num) (by norm_num) hD.ge
  have heq_r : polarRMinus 2 ((9 / 16 : ℝ) * 2) 0 = polarRPlus 2 ((9 / 16 : ℝ) * 2) 0 := by
    rw [polarRMinus_def, polarRPlus_def, polarDisc_zero_eq_quadDisc (by norm_num), hD,
      Real.sqrt_zero]; ring
  have heq : quadAlpha1 ((2 : ℝ) : WithTop ℝ) (9 / 16) =
      quadAlpha2 ((2 : ℝ) : WithTop ℝ) (9 / 16) :=
    Complex.ext (by linarith [hr1, hr2, heq_r]) (him1.trans him2.symm)
  exact ⟨by norm_num, by norm_num, hD, heq, heq ▸ hfr2, heq ▸ hfr2.1⟩

/-! ### Case (5b): $\kappa > 1$ and $\Delta_{\kappa,\gamma} < 0$ ($D(0) < 0$) -/

private lemma polar_case5b_core {k a : ℝ} (hk : 1 < k) (hD0 : polarDisc k a 0 < 0) :
    1 < a ∧ ∃ θs ∈ Ioo 0 (Real.pi / k), polarDisc k a θs = 0 ∧
      (∀ θ ∈ Ico 0 θs, polarDisc k a θ < 0) ∧
      (∀ θ ∈ Ioo θs (Real.pi / k),
        0 < polarDisc k a θ ∧ polarB k a θ < 0 ∧ 0 < polarRMinus k a θ ∧
          polarRMinus k a θ < polarRPlus k a θ) ∧
      StrictMonoOn (polarRPlus k a) (Ico θs (Real.pi / k)) ∧
      StrictAntiOn (polarRMinus k a) (Ico θs (Real.pi / k)) ∧
      Tendsto (polarRMinus k a) (𝓝[<] (Real.pi / k)) (𝓝 0) := by
  have hk0 : 0 < k := by linarith
  have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hmin : min Real.pi (Real.pi / k) = Real.pi / k := min_eq_right hpi.le
  have ha : 1 < a := by
    have hD0_eq : polarDisc k a 0 = ((k + 1) / k) ^ 2 - 4 * a / k := by
      rw [polarDisc_def, polarB_zero]; field_simp [hk0.ne']; ring
    rw [hD0_eq] at hD0; field_simp [hk0.ne'] at hD0; nlinarith [sq_pos_of_pos (sub_pos.mpr hk)]
  obtain ⟨hD_c, _, _⟩ := continuousOn_polarDisc_rPlus_rMinus (k := k) (a := a) hk0
  have hφ₀_ex : ∃ φ₀ ∈ Ico 0 (Real.pi / k),
      (∀ θ ∈ Icc 0 φ₀, polarDisc k a θ < 0) ∧
      (∀ θ ∈ Ioo φ₀ (Real.pi / k), deriv (polarB k a) θ < 0) := by
    rcases le_or_gt a (funcG k) with hle | hgt
    · exact ⟨0, ⟨le_rfl, div_pos Real.pi_pos hk0⟩, fun θ hθ ↦ le_antisymm hθ.2 hθ.1 ▸ hD0,
        fun θ hθ ↦ lemma_func_b_prime_neg (Or.inr hk) hle θ (by rwa [hmin])⟩
    · obtain ⟨_, φ, hφ, _, hpos_b', hneg_b'⟩ := lemma_func_b_prime_pos_neg (Or.inr hk) hgt
      rw [hmin] at hφ hneg_b'
      have hb_mono := strictMonoOn_of_deriv_pos (convex_Icc 0 φ)
        ((continuousOn_polarB_Ioo hk0).mono fun t ht ↦ by
          rw [hmin]; exact ⟨by linarith [div_pos Real.pi_pos hk0, ht.1], ht.2.trans_lt hφ.2⟩)
        fun t ht ↦ hpos_b' t (by rwa [interior_Icc] at ht)
      refine ⟨φ, ⟨hφ.1.le, hφ.2⟩, fun θ hθ ↦ ?_, hneg_b'⟩
      rcases eq_or_lt_of_le hθ.1 with rfl | hp; · exact hD0
      by_contra hnn; push Not at hnn
      have hb_neg := polarB_neg_of_disc_nonneg_gt_one hk ha ⟨hp, hθ.2.trans_lt hφ.2⟩ hnn
      have hb_gt := hb_mono ⟨le_rfl, hφ.1.le⟩ hθ hp
      rw [polarDisc_def] at hnn hD0; nlinarith
  obtain ⟨φ₀, hφ₀, hD_neg_φ₀, hbp⟩ := hφ₀_ex
  have : (𝓝[<] (Real.pi / k)).NeBot := nhdsLT_neBot _
  obtain ⟨θ₁, hb₁, hθ₁⟩ := (((tendsto_polarB_nhdsLT_pi_div hk a).eventually
    (eventually_lt_atBot (-2 * a))).and (eventually_mem_set.mpr (Ioo_mem_nhdsLT hφ₀.2))).exists
  have hD₁ : 0 < polarDisc k a θ₁ := by rw [polarDisc_def]; nlinarith
  have hDφ₀ := hD_neg_φ₀ φ₀ ⟨hφ₀.1, le_rfl⟩
  obtain ⟨θs, hθs_Icc, hθs0⟩ := intermediate_value_Icc hθ₁.1.le (hD_c.mono fun t ht ↦ by
    rw [hmin]; exact ⟨by linarith [div_pos Real.pi_pos hk0, hφ₀.1, ht.1], ht.2.trans_lt hθ₁.2⟩)
    ⟨hDφ₀.le, hD₁.le⟩
  have hφ₀_lt : φ₀ < θs := lt_of_le_of_ne hθs_Icc.1 fun e ↦ (e ▸ hDφ₀).ne hθs0
  have hθs_lt : θs < Real.pi / k :=
    (lt_of_le_of_ne hθs_Icc.2 fun e ↦ (e ▸ hD₁).ne' hθs0).trans hθ₁.2
  have hθs_Ioo : θs ∈ Ioo 0 (Real.pi / k) := ⟨hφ₀.1.trans_lt hφ₀_lt, hθs_lt⟩
  have hb_θs := polarB_neg_of_disc_nonneg_gt_one hk ha hθs_Ioo (hθs0 ▸ le_rfl)
  obtain ⟨htail, hrP_mono, hrM_anti, hrM_lim⟩ := polar_tail_props hk ha
    ⟨hθs_Ioo.1.le, hθs_lt⟩ (hθs0 ▸ le_rfl) hb_θs (fun θ hθ ↦ hbp θ ⟨hφ₀_lt.trans hθ.1, hθ.2⟩)
  have hD_neg : ∀ θ ∈ Ico 0 θs, polarDisc k a θ < 0 := fun θ hθ ↦ by
    by_contra hnn; push Not at hnn
    have hgt : φ₀ < θ := not_le.mp fun hle ↦ (hD_neg_φ₀ θ ⟨hθ.1, hle⟩).not_ge hnn
    have hbθ := polarB_neg_of_disc_nonneg_gt_one hk ha ⟨hφ₀.1.trans_lt hgt, hθ.2.trans hθs_lt⟩ hnn
    have hpos_θs := (polar_tail_props hk ha ⟨hθ.1, hθ.2.trans hθs_lt⟩ hnn hbθ
      (fun t ht ↦ hbp t ⟨hgt.trans ht.1, ht.2⟩)).1 θs ⟨hθ.2, hθs_lt⟩
    linarith [hpos_θs.2.1]
  exact ⟨ha, θs, hθs_Ioo, hθs0, hD_neg, fun θ hθ ↦ ⟨(htail θ hθ).2.1, (htail θ hθ).1,
    (htail θ hθ).2.2.1, (htail θ hθ).2.2.2⟩, hrP_mono, hrM_anti, hrM_lim⟩

/-- Existence and uniqueness of $\theta_* \in (0, \pi/\kappa)$ solving $D(\theta_*) = 0$ when
$\kappa > 1$ and $D(0) < 0$. -/
theorem existsUnique_polarDisc_eq_zero_of_gt_one_disc_neg {k a : ℝ} (hk : 1 < k)
    (hD0 : polarDisc k a 0 < 0) :
    ∃! θ, θ ∈ Ioo 0 (Real.pi / k) ∧ polarDisc k a θ = 0 := by
  obtain ⟨_, θs, hθs, h0, hneg, hpos, _, _, _⟩ := polar_case5b_core hk hD0
  exact ⟨θs, ⟨hθs, h0⟩, fun θ ⟨hθ, hz⟩ ↦ le_antisymm
    (not_lt.mp fun hgt ↦ (hpos θ ⟨hgt, hθ.2⟩).1.ne' hz)
    (not_lt.mp fun hlt ↦ (hneg θ ⟨hθ.1.le, hlt⟩).ne hz)⟩

/-- Critical angle $\theta_* \in (0, \pi/\kappa)$ solving $D(\theta_*) = 0$ when $\kappa > 1$ and
$D(0) < 0$ (defaulting to $0$ outside that parameter regime). -/
noncomputable def omegaThetaStarPos (k a : ℝ) : ℝ :=
  if h : 1 < k ∧ polarDisc k a 0 < 0 then
    (existsUnique_polarDisc_eq_zero_of_gt_one_disc_neg h.1 h.2).choose
  else 0

/-- Complete specification of `omegaThetaStarPos k a` when $\kappa > 1$ and $D(0) < 0$. -/
theorem omegaThetaStarPos_spec {k a : ℝ} (hk : 1 < k) (hD0 : polarDisc k a 0 < 0) :
    1 < a ∧ omegaThetaStarPos k a ∈ Ioo 0 (Real.pi / k) ∧
      polarDisc k a (omegaThetaStarPos k a) = 0 ∧
      (∀ θ ∈ Ico 0 (omegaThetaStarPos k a), polarDisc k a θ < 0) ∧
      (∀ θ ∈ Ioo (omegaThetaStarPos k a) (Real.pi / k),
        0 < polarDisc k a θ ∧ polarB k a θ < 0 ∧ 0 < polarRMinus k a θ ∧
          polarRMinus k a θ < polarRPlus k a θ) ∧
      StrictMonoOn (polarRPlus k a) (Ici (omegaThetaStarPos k a) ∩ Iio (Real.pi / k)) ∧
      StrictAntiOn (polarRMinus k a) (Ici (omegaThetaStarPos k a) ∩ Iio (Real.pi / k)) ∧
      Tendsto (polarRMinus k a) (𝓝[<] (Real.pi / k)) (𝓝 0) := by
  obtain ⟨ha, θs, hθs, h0, hneg, hpos, hrP, hrM, hlim⟩ := polar_case5b_core hk hD0
  have heq : omegaThetaStarPos k a = θs := by
    dsimp only [omegaThetaStarPos]; split_ifs with hcond
    · obtain ⟨hm, hz⟩ :=
        (existsUnique_polarDisc_eq_zero_of_gt_one_disc_neg hcond.1 hcond.2).choose_spec.1
      exact (existsUnique_polarDisc_eq_zero_of_gt_one_disc_neg hk hD0).unique ⟨hm, hz⟩ ⟨hθs, h0⟩
    · exact absurd ⟨hk, hD0⟩ hcond
  rw [heq]; exact ⟨ha, hθs, h0, hneg, hpos, hrP, hrM, hlim⟩

private lemma hasPositiveF_case5b_iff {k γ : ℝ} (hk : 1 < k) (hD : quadDisc (k : WithTop ℝ) γ < 0)
    {z : ℂ} (hr : 0 < ‖1 + z / (k : ℂ)‖) (hθ : |(1 + z / (k : ℂ)).arg| < Real.pi / k) :
    HasPositiveF (k : WithTop ℝ) γ z ↔
      (omegaThetaStarPos k (γ * k) ≤ |(1 + z / (k : ℂ)).arg| →
        ‖1 + z / (k : ℂ)‖ < polarRMinus k (γ * k) (1 + z / (k : ℂ)).arg ∨
        polarRPlus k (γ * k) (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖) := by
  set a := γ * k; set θs := omegaThetaStarPos k a; have hk0 : 0 < k := by linarith
  have hΘ_lt : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hD0 : polarDisc k a 0 < 0 := (polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hD
  obtain ⟨ha, hθs, hD_θs, hD_neg, hD_pos, _, _, _⟩ := omegaThetaStarPos_spec hk hD0
  set θ := (1 + z / (k : ℂ)).arg; set r := ‖1 + z / (k : ℂ)‖
  rw [hasPositiveF_coe_polar_iff hk0 hr (by rwa [min_eq_right hΘ_lt.le])]
  by_cases hge : θs ≤ |θ|
  · have hD_nn : 0 ≤ polarDisc k a θ := even_abs (polarDisc_neg k a) θ ▸
      ((eq_or_lt_of_le hge).elim (fun e ↦ e ▸ hD_θs.ge) fun hgt ↦ (hD_pos |θ| ⟨hgt, hθ⟩).1.le)
    have hb_neg : polarB k a θ < 0 := even_abs (polarB_neg k a) θ ▸ ((eq_or_lt_of_le hge).elim
      (fun e ↦ e ▸ polarB_neg_of_disc_nonneg_gt_one hk ha hθs hD_θs.ge)
      fun hgt ↦ (hD_pos |θ| ⟨hgt, hθ⟩).2.1)
    have hle_roots := (polar_roots_pos_of_b_neg ha hb_neg hD_nn).2.1
    rw [polar_quad_eq_mul_roots (by linarith : a ≠ 0) hD_nn]
    refine ⟨fun hp _ ↦ ?_, fun hi ↦ ?_⟩
    · by_contra hmid; push Not at hmid
      linarith [mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ r - polarRMinus k a θ))
        (by linarith : r - polarRPlus k a θ ≤ 0)]
    · rcases hi hge with hlt | hgt
      · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))
          (by linarith)
      · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  · exact ⟨fun _ hge' ↦ absurd hge' hge, fun _ ↦ polar_quad_pos_of_disc_neg (by linarith)
      (even_abs (polarDisc_neg k a) θ ▸ hD_neg |θ| ⟨abs_nonneg θ, not_le.mp hge⟩)⟩

/-- Shifted-polar notched-sector formula for $\Omega_{\kappa,\gamma}$ in Case (5b) ($\kappa > 1$
and $\Delta_{\kappa,\gamma} < 0$). -/
theorem omegaDomain_coe_of_gt_one_disc_neg {k γ : ℝ} (hk : 1 < k)
    (hD : quadDisc (k : WithTop ℝ) γ < 0) :
    omegaDomain (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        0 < ‖1 + z / (k : ℂ)‖ ∧ |(1 + z / (k : ℂ)).arg| < Real.pi / k ∧
        (omegaThetaStarPos k (γ * k) ≤ |(1 + z / (k : ℂ)).arg| →
          ‖1 + z / (k : ℂ)‖ < polarRMinus k (γ * k) (1 + z / (k : ℂ)).arg ∨
          polarRPlus k (γ * k) (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖)} := by
  set a := γ * k; set Θ := Real.pi / k; set θs := omegaThetaStarPos k a
  have hk0 : 0 < k := by linarith
  have hΘ_lt : Θ < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hD0 : polarDisc k a 0 < 0 := (polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hD
  obtain ⟨ha, hθs, hD_θs, _, hD_pos, _, _, _⟩ := omegaThetaStarPos_spec hk hD0
  obtain ⟨_, hrP_c, hrM_c⟩ := continuousOn_polarDisc_rPlus_rMinus (k := k) (a := a) hk0
  rw [min_eq_right hΘ_lt.le] at hrP_c hrM_c
  have hrM_θs := (polar_roots_pos_of_b_neg ha (polarB_neg_of_disc_nonneg_gt_one hk ha hθs
    hD_θs.ge) hD_θs.ge).1
  let r₂ : ℝ → ℝ := fun θ ↦ polarRMinus k a (max θs |θ|)
  have hr₂_c : ContinuousOn r₂ (Ioo (-Θ) Θ) :=
    hrM_c.comp (continuous_const.max continuous_abs).continuousOn fun θ hθ ↦
      ⟨by linarith [div_pos Real.pi_pos hk0, le_max_left θs |θ|, hθs.1],
        max_lt hθs.2 (abs_lt.mpr hθ)⟩
  have hr₂_pos : ∀ θ ∈ Ioo (-Θ) Θ, 0 < r₂ θ := fun θ hθ ↦ by
    dsimp [r₂]; rcases le_or_gt |θ| θs with hle | hgt; · rwa [max_eq_left hle]
    rw [max_eq_right hgt.le]; exact (hD_pos |θ| ⟨hgt, abs_lt.mpr hθ⟩).2.2.1
  let r₃ : ℝ → ℝ := fun θ ↦ max 0 (polarRPlus k a θ)
  have hr₃_c : ContinuousOn r₃ (Ioo (-Θ) Θ) := (Continuous.continuousOn continuous_const).sup hrP_c
  let B_mid := {z ∈ domainF (k : WithTop ℝ) γ |
    |(1 + z / (k : ℂ)).arg| < θs ∧ (0 : ℝ) < ‖1 + z / (k : ℂ)‖}
  let B_low := {z ∈ domainF (k : WithTop ℝ) γ | |(1 + z / (k : ℂ)).arg| < Θ ∧
    (0 : ℝ) < ‖1 + z / (k : ℂ)‖ ∧ ‖1 + z / (k : ℂ)‖ < r₂ (1 + z / (k : ℂ)).arg}
  let B_up := {z ∈ domainF (k : WithTop ℝ) γ |
    |(1 + z / (k : ℂ)).arg| < Θ ∧ r₃ (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖}
  let S := {z ∈ domainF (k : WithTop ℝ) γ |
    0 < ‖1 + z / (k : ℂ)‖ ∧ |(1 + z / (k : ℂ)).arg| < Θ ∧
    (θs ≤ |(1 + z / (k : ℂ)).arg| →
      ‖1 + z / (k : ℂ)‖ < polarRMinus k a (1 + z / (k : ℂ)).arg ∨
      polarRPlus k a (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖)}
  have hS_eq : S = (B_mid ∪ B_low) ∪ B_up := by
    ext z; simp only [S, B_mid, B_low, B_up, r₂, r₃, mem_union, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hd, hr, hθ, hi⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hlt : |(1 + z / (k : ℂ)).arg| < θs
      · exact Or.inl (Or.inl ⟨hd, hlt, hr⟩)
      · have hge := not_lt.mp hlt
        rcases hi hge with hm | hp
        · exact Or.inl (Or.inr ⟨hd, hθ, hr,
            by rw [max_eq_right hge, even_abs (polarRMinus_neg k a)]; exact hm⟩)
        · exact Or.inr ⟨hd, hθ, max_lt hr hp⟩
    · rcases h with (⟨hd, hlt, hr⟩ | ⟨hd, hθ, hr, hm⟩) | ⟨hd, hθ, hp⟩
      · exact ⟨hd, hr, hlt.trans hθs.2, fun hge ↦ absurd hlt (not_lt.mpr hge)⟩
      · exact ⟨hd, hr, hθ, fun hge ↦
          Or.inl (by rwa [max_eq_right hge, even_abs (polarRMinus_neg k a)] at hm)⟩
      · exact ⟨hd, (le_max_left _ _).trans_lt hp, hθ,
          fun _ ↦ Or.inr ((le_max_right _ _).trans_lt hp)⟩
  have hopen : IsOpen S := by
    rw [hS_eq]
    exact ((isOpen_polar_epigraph hk0 (hθs.2.trans hΘ_lt).le continuousOn_const
      fun _ _ ↦ le_rfl).union
      (isOpen_polar_band hk0 hΘ_lt.le continuousOn_const hr₂_c (fun _ _ ↦ le_rfl) hr₂_pos)).union
      (isOpen_polar_epigraph hk0 hΘ_lt.le hr₃_c fun _ _ ↦ le_max_left _ _)
  have hγ : 0 < γ := pos_of_mul_pos_left (by linarith : 0 < γ * k) hk0.le
  have hne12 : (B_mid ∩ B_low).Nonempty := by
    set ρ := min (polarRMinus k a θs / 2) ((a - 1) / (2 * a))
    have hρ : 0 < ρ := lt_min (half_pos hrM_θs) (div_pos (by linarith) (by positivity))
    set x := k * (ρ - 1)
    have hwx : 1 + x / k = ρ := by dsimp [x]; field_simp [hk0.ne']; ring
    obtain ⟨hnx, hargx⟩ := real_shift_norm_arg (hwx ▸ hρ)
    have haρ : a * ρ ≤ (a - 1) / 2 := calc
      a * ρ ≤ a * ((a - 1) / (2 * a)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = (a - 1) / 2 := by field_simp [(by linarith : a ≠ 0)]
    have hdomx : (x : ℂ) ∈ domainF (k : WithTop ℝ) γ :=
      ofReal_mem_domainF_of_pos hk0 (hwx ▸ hρ) fun h0 ↦ by
        have : 1 + γ * x = a * ρ - (a - 1) := by dsimp [x, a]; ring
        linarith
    refine ⟨(x : ℂ), ⟨hdomx, by rw [hargx, abs_zero]; exact hθs.1, hnx ▸ hwx ▸ hρ⟩,
      ⟨hdomx, by rw [hargx, abs_zero]; exact div_pos Real.pi_pos hk0, hnx ▸ hwx ▸ hρ, ?_⟩⟩
    dsimp [r₂]; rw [hnx, hwx, hargx, abs_zero, max_eq_left hθs.1.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hrM_θs)
  have hne13 : ((B_mid ∪ B_low) ∩ B_up).Nonempty := by
    set x := k * (max 0 (polarRPlus k a 0) + 1)
    have hx_nn : 0 ≤ x := mul_nonneg hk0.le (by positivity)
    have hwx : 0 < 1 + x / k := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx_nn hk0.le)
    obtain ⟨hnx, hargx⟩ := real_shift_norm_arg hwx
    have hdomx : (x : ℂ) ∈ domainF (k : WithTop ℝ) γ :=
      ofReal_mem_domainF_of_pos hk0 hwx fun h0 ↦ by nlinarith [mul_nonneg hγ.le hx_nn]
    refine ⟨(x : ℂ), Or.inl ⟨hdomx, by rw [hargx, abs_zero]; exact hθs.1, hnx ▸ hwx⟩,
      ⟨hdomx, by rw [hargx, abs_zero]; exact div_pos Real.pi_pos hk0, ?_⟩⟩
    dsimp [r₃]; rw [hargx, hnx, mul_div_cancel_left₀ _ hk0.ne']; linarith
  have hpre : IsPreconnected S := by
    rw [hS_eq]
    exact ((isPreconnected_polar_epigraph hk0 (hθs.2.trans hΘ_lt).le continuousOn_const
      fun _ _ ↦ le_rfl).union' hne12
      (isPreconnected_polar_band hk0 hΘ_lt.le continuousOn_const hr₂_c (fun _ _ ↦ le_rfl)
        hr₂_pos)).union' hne13
      (isPreconnected_polar_epigraph hk0 hΘ_lt.le hr₃_c fun _ _ ↦ le_max_left _ _)
  refine omegaDomain_eq_of_isPreconnected_clopen
    ⟨zero_mem_domainF (by simp [hk0.ne']) γ, by simp,
      by simp only [zero_div, add_zero, Complex.arg_one, abs_zero]; exact div_pos Real.pi_pos hk0,
      fun hge ↦ absurd (by simpa using hge : θs ≤ 0) (not_le.mpr hθs.1)⟩
    hpre hopen
    (omegaPosSet_def (k : WithTop ℝ) γ ▸ hopen.subset_interior_iff.mpr
      (fun z ⟨hd, hr, hθ, hi⟩ ↦ ⟨hd, (hasPositiveF_case5b_iff hk hD hr hθ).mpr hi⟩))
    (fun z ⟨hcl, hpos⟩ ↦ by
      obtain ⟨hr, hθ, hd, hp⟩ := closure_inter_omegaPosSet_polar hk (S := S)
        (fun _ hu ↦ hu.2.2.1) hcl hpos
      exact ⟨hd, hr, hθ, (hasPositiveF_case5b_iff hk hD hr hθ).mp hp⟩)

/-- Frontier, closure, and non-real root properties for Case (5b) ($\kappa > 1$ and
$\Delta_{\kappa,\gamma} < 0$), including $-\kappa \in \partial\Omega_{\kappa,\gamma}$,
$-1/\gamma \in \overline{\Omega_{\kappa,\gamma}}$, and the slit-cusp boundary points
$z_* = \kappa(r_+(\theta_*) e^{\pm i\theta_*} - 1) \in \partial\Omega_{\kappa,\gamma}$. -/
theorem omegaDomain_coe_of_gt_one_disc_neg_frontier {k γ : ℝ} (hk : 1 < k)
    (hD : quadDisc (k : WithTop ℝ) γ < 0) :
    let θs := omegaThetaStarPos k (γ * k)
    let zs : ℂ :=
      (k : ℂ) * ((polarRPlus k (γ * k) θs : ℂ) * Complex.exp ((θs : ℂ) * Complex.I) - 1)
    (quadAlpha1 (k : WithTop ℝ) γ).im ≠ 0 ∧ (quadAlpha2 (k : WithTop ℝ) γ).im ≠ 0 ∧
      (-(k : ℂ)) ∈ frontier (omegaDomain (k : WithTop ℝ) γ) ∧
      (-1 / (γ : ℂ)) ∈ closure (omegaDomain (k : WithTop ℝ) γ) ∧
      zs ∈ frontier (omegaDomain (k : WithTop ℝ) γ) ∧
      conj zs ∈ frontier (omegaDomain (k : WithTop ℝ) γ) := by
  intro θs zs; set a := γ * k; have hk0 : 0 < k := by linarith
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have hΘ_lt : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  obtain ⟨hγ, him1, him2, _⟩ := quadAlpha_conj_of_disc_neg hD
  have hD0 : polarDisc k a 0 < 0 := (polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hD
  obtain ⟨ha, hθs, hD_θs, _, _, _, _, _⟩ := omegaThetaStarPos_spec hk hD0
  obtain ⟨hrM_θs, hrM_le_P, _⟩ := polar_roots_pos_of_b_neg ha
    (polarB_neg_of_disc_nonneg_gt_one hk ha hθs hD_θs.ge) hD_θs.ge
  have hrP_θs : 0 < polarRPlus k a θs := hrM_θs.trans_le hrM_le_P
  have hdom_eq := omegaDomain_coe_of_gt_one_disc_neg hk hD
  have hreal_mem : ∀ x : ℝ, -k < x → 1 + γ * x ≠ 0 →
      (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ := fun x hx hγx ↦ by
    have hwx : 0 < 1 + x / k := by
      rw [div_eq_mul_inv]; nlinarith [mul_inv_cancel₀ hk0.ne', inv_pos.mpr hk0]
    obtain ⟨hnorm, harg⟩ := real_shift_norm_arg hwx
    rw [hdom_eq]
    exact ⟨ofReal_mem_domainF_of_pos hk0 hwx hγx, hnorm ▸ hwx,
      by rw [harg, abs_zero]; exact div_pos Real.pi_pos hk0,
      fun hge ↦ absurd (by simpa [harg] using hge) (not_le.mpr hθs.1)⟩
  have hnk_fr : (-(k : ℂ)) ∈ frontier (omegaDomain (k : WithTop ℝ) γ) := by
    rw [(isOpen_omegaDomain _ _).frontier_eq]
    refine ⟨mem_closure_of_tendsto (f := fun t : ℝ ↦ ((-k + t : ℝ) : ℂ)) (b := 𝓝[>] 0)
      (by simpa using ((by fun_prop : Continuous fun t : ℝ ↦
        ((-k + t : ℝ) : ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds) ?_, fun hmem ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.mpr ha) hγ)] with t ht
      refine hreal_mem (-k + t) (by linarith [ht.1]) fun h0 ↦ ?_
      have : 1 + γ * (-k + t) = 1 - a + γ * t := by dsimp [a]; ring
      nlinarith [(lt_div_iff₀ hγ).mp ht.2]
    · rw [hdom_eq] at hmem; have := hmem.2.1
      rw [neg_div, div_self hkC, add_neg_cancel, norm_zero] at this; exact lt_irrefl _ this
  have hinv_cl : (-1 / (γ : ℂ)) ∈ closure (omegaDomain (k : WithTop ℝ) γ) := by
    refine mem_closure_of_tendsto (f := fun t : ℝ ↦ ((-1 / γ + t : ℝ) : ℂ)) (b := 𝓝[>] 0)
      (by simpa [neg_div] using ((by fun_prop : Continuous fun t : ℝ ↦
        ((-1 / γ + t : ℝ) : ℂ)).tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine hreal_mem (-1 / γ + t) ?_ fun h0 ↦
      by nlinarith [mul_pos hγ ht, div_mul_cancel₀ (-1 : ℝ) hγ.ne']
    have : 1 / γ < k := (div_lt_iff₀ hγ).mpr (by dsimp [a] at ha; linarith)
    rw [neg_div]; linarith
  have hzs_fr : zs ∈ frontier (omegaDomain (k : WithTop ℝ) γ) := by
    rw [(isOpen_omegaDomain _ _).frontier_eq]
    have hθs_pi : θs ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [hθs.1, Real.pi_pos], hθs.2.trans hΘ_lt⟩
    let u : ℝ → ℂ := fun t ↦ (k : ℂ) *
      (((polarRPlus k a θs + t : ℝ) : ℂ) * Complex.exp ((θs : ℂ) * Complex.I) - 1)
    have hu_tend : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 zs) := by
      have hcont : Continuous u := by fun_prop
      have hu0 : u 0 = zs := by dsimp [u, zs, θs, a]; simp
      simpa [hu0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ⟨mem_closure_of_tendsto hu_tend ?_, fun hmem ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      obtain ⟨_, hnr, harg⟩ := shift_of_polar hk0 (add_pos hrP_θs ht) hθs_pi
      have him_u : 0 < (u t).im := (polar_re_im k (polarRPlus k a θs + t) θs).2 ▸
        mul_pos (mul_pos hk0 (add_pos hrP_θs ht)) (Real.sin_pos_of_mem_Ioo ⟨hθs.1, hθs_pi.2⟩)
      rw [hdom_eq]
      refine ⟨(mem_domainF_coe_iff_of_shiftedPolar hk0 (hnr ▸ add_pos hrP_θs ht)
        (by rw [harg, abs_of_pos hθs.1]; exact hθs_pi.2)).mpr fun h0 ↦ ?_,
        hnr ▸ add_pos hrP_θs ht, by rw [harg, abs_of_pos hθs.1]; exact hθs.2,
        fun _ ↦ Or.inr (by rw [harg, hnr]; linarith)⟩
      have him0 : γ * (u t).im = 0 := by simpa using congr_arg Complex.im h0
      nlinarith
    · rw [hdom_eq] at hmem; obtain ⟨_, hnr, harg⟩ := shift_of_polar hk0 hrP_θs hθs_pi
      have h2 := hmem.2.2.2 (by rw [harg, abs_of_pos hθs.1]); rw [harg, hnr] at h2
      rcases h2 with hlt | hgt; · linarith [hrM_le_P]
      · exact lt_irrefl _ hgt
  have hczs_fr : conj zs ∈ frontier (omegaDomain (k : WithTop ℝ) γ) := by
    have hsym : (conj : ℂ → ℂ) '' omegaDomain (k : WithTop ℝ) γ =
        omegaDomain (k : WithTop ℝ) γ := by
      ext w; exact ⟨fun ⟨u, hu, he⟩ ↦ he ▸ conj_mem_omegaDomain hu,
        fun hw ↦ ⟨conj w, conj_mem_omegaDomain hw, Complex.conj_conj w⟩⟩
    rw [(isOpen_omegaDomain _ _).frontier_eq]
    refine ⟨hsym ▸ image_closure_subset_closure_image Complex.continuous_conj ⟨zs, hzs_fr.1, rfl⟩,
      fun hm ↦ hzs_fr.2 ((isOpen_omegaDomain _ _).interior_eq.symm ▸
        (Complex.conj_conj zs ▸ conj_mem_omegaDomain hm))⟩
  exact ⟨him1.ne', him2.ne, hnk_fr, hinv_cl, hzs_fr, hczs_fr⟩

/-- Counterexample at $\kappa = 2, \gamma = 1$ ($\Delta_{2,1} = -7/4 < 0$): both non-real roots
$\alpha_1, \alpha_2$ belong to $\Omega_{2,1}$, hence neither lies in $\partial\Omega_{2,1}$. -/
theorem prop_Omega_case5b_alpha_not_frontier_counterexample :
    (1 : ℝ) < 2 ∧ quadDisc ((2 : ℝ) : WithTop ℝ) 1 < 0 ∧
      quadAlpha1 ((2 : ℝ) : WithTop ℝ) 1 ∈ omegaDomain ((2 : ℝ) : WithTop ℝ) 1 ∧
      quadAlpha2 ((2 : ℝ) : WithTop ℝ) 1 ∈ omegaDomain ((2 : ℝ) : WithTop ℝ) 1 ∧
      quadAlpha1 ((2 : ℝ) : WithTop ℝ) 1 ∉ frontier (omegaDomain ((2 : ℝ) : WithTop ℝ) 1) ∧
      quadAlpha2 ((2 : ℝ) : WithTop ℝ) 1 ∉ frontier (omegaDomain ((2 : ℝ) : WithTop ℝ) 1) := by
  have hD : quadDisc ((2 : ℝ) : WithTop ℝ) 1 < 0 := by rw [quadDisc_coe]; norm_num
  obtain ⟨_, him1, _, ha2_conj⟩ := quadAlpha_conj_of_disc_neg hD
  set α₁ := quadAlpha1 ((2 : ℝ) : WithTop ℝ) 1
  have hroot : α₁ ^ 2 + ((3 / 2 : ℝ) : ℂ) * α₁ + 1 = 0 := by
    have hq := quadPoly_quadAlpha1_of_ne_zero ((2 : ℝ) : WithTop ℝ) (γ := 1) one_ne_zero
    rw [quadPoly_coe] at hq
    have hcoef : (1 : ℂ) + 1 / ((2 : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; norm_num
    rw [hcoef, Complex.ofReal_one, one_mul] at hq; exact hq
  have hre_eq : α₁.re ^ 2 - α₁.im ^ 2 + (3 / 2) * α₁.re + 1 = 0 := by
    simpa [sq, Complex.add_re, Complex.mul_re] using congr_arg Complex.re hroot
  have him_eq : α₁.im * (2 * α₁.re + 3 / 2) = 0 := by
    have h := congr_arg Complex.im hroot
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_im, zero_mul, add_zero, Complex.zero_im] at h
    linarith
  have hre1 : α₁.re = -3 / 4 := by
    linarith [(mul_eq_zero.mp him_eq).resolve_left him1.ne']
  have him1_sq : α₁.im ^ 2 = 7 / 16 := by rw [hre1] at hre_eq; linarith
  set w : ℂ := 1 + α₁ / ((2 : ℝ) : ℂ)
  have hw_re : w.re = 5 / 8 := by rw [(shift_re_im 2 α₁).1, hre1]; norm_num
  have hw_im : w.im = α₁.im / 2 := (shift_re_im 2 α₁).2
  have hnorm_sq : ‖w‖ ^ 2 = 1 / 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]; nlinarith [him1_sq]
  have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hnorm_sq
  have harg_pos : 0 < w.arg := by
    have hsin : 0 < Real.sin w.arg := Complex.sin_arg w ▸ div_pos (hw_im ▸ half_pos him1) hr_pos
    by_contra hle; push Not at hle
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg w).le]
  have hcos_pos : 0 < Real.cos w.arg := by
    rw [Complex.cos_arg (norm_pos_iff.mp hr_pos), hw_re]; positivity
  have harg_lt : w.arg < Real.pi / 2 := by
    by_contra hge; push Not at hge
    linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (by linarith [Complex.arg_le_pi w, Real.pi_pos])]
  have hposF : HasPositiveF ((2 : ℝ) : WithTop ℝ) 1 α₁ := by
    rw [hasPositiveF_coe_polar_iff (by norm_num : (0 : ℝ) < 2) hr_pos
      (by rw [abs_of_pos harg_pos, min_eq_right (by linarith [Real.pi_pos])]; exact harg_lt)]
    change 0 < (1 * 2 : ℝ) * ‖w‖ ^ 2 + polarB 2 (1 * 2) w.arg * ‖w‖ + (1 * 2 - 1)
    have hsin_ne : Real.sin w.arg ≠ 0 :=
      (Real.sin_pos_of_mem_Ioo ⟨harg_pos, by linarith [Real.pi_pos]⟩).ne'
    have hrcos : ‖w‖ * Real.cos w.arg = 5 / 8 := by rw [Complex.norm_mul_cos_arg, hw_re]
    have hrsin2 : (‖w‖ * Real.sin w.arg) ^ 2 = 7 / 64 := by
      rw [Complex.norm_mul_sin_arg, hw_im]; nlinarith [him1_sq]
    have hpb : polarB 2 (1 * 2) w.arg * ‖w‖ = -33 / 20 := by
      rw [polarB_of_ne_zero harg_pos.ne', Real.cos_two_mul', Real.sin_two_mul]
      field_simp [hsin_ne, hcos_pos.ne', hr_pos.ne']; nlinarith [hrcos, hrsin2]
    rw [hnorm_sq, hpb]; norm_num
  have hdom1 : α₁ ∈ domainF ((2 : ℝ) : WithTop ℝ) 1 :=
    (mem_domainF_coe_iff_of_shiftedPolar (by norm_num) hr_pos
      (by rw [abs_of_pos harg_pos]; linarith [Real.pi_pos])).mpr fun h0 ↦ by
      have him0 := congr_arg Complex.im h0; simp at him0; linarith
  have habs_lt : |w.arg| < Real.pi / 2 := by rwa [abs_of_pos harg_pos]
  have hm1 : α₁ ∈ omegaDomain ((2 : ℝ) : WithTop ℝ) 1 := by
    rw [omegaDomain_coe_of_gt_one_disc_neg (k := 2) (γ := 1) (by norm_num) hD]
    exact ⟨hdom1, hr_pos, habs_lt,
      (hasPositiveF_case5b_iff (k := 2) (γ := 1) (by norm_num) hD hr_pos habs_lt).mp hposF⟩
  have hm2 : quadAlpha2 ((2 : ℝ) : WithTop ℝ) 1 ∈ omegaDomain ((2 : ℝ) : WithTop ℝ) 1 :=
    ha2_conj ▸ conj_mem_omegaDomain hm1
  exact ⟨by norm_num, hD, hm1, hm2,
    fun hf ↦ hf.2 ((isOpen_omegaDomain _ _).interior_eq.symm ▸ hm1),
    fun hf ↦ hf.2 ((isOpen_omegaDomain _ _).interior_eq.symm ▸ hm2)⟩

/-! ### Case (5c): $0 < \kappa < 1$ and $\gamma\kappa > 1$ -/

/-- When $0 < \kappa < 1$ and $a > 1$, any $\theta \in (0, \pi)$ with $D(\theta) \ge 0$ satisfies
$b(\theta) > 0$, $r_+(\theta) < 0$, and $r_-(\theta) < 0$. -/
theorem polarRPlus_polarRMinus_neg_of_lt_one {k a : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ha : 1 < a) :
    ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ polarDisc k a θ →
      0 < polarB k a θ ∧ polarRPlus k a θ < 0 ∧ polarRMinus k a θ < 0 := fun θ hθ hD ↦ by
  have hb := polarB_pos_of_disc_nonneg_lt_one hk0 hk1 ha hθ hD
  have hsqrt_lt : Real.sqrt (polarDisc k a θ) < polarB k a θ :=
    Real.sqrt_sq hb.le ▸ Real.sqrt_lt_sqrt hD (by rw [polarDisc_def]; nlinarith)
  exact ⟨hb, by rw [polarRPlus_def]; exact div_neg_of_neg_of_pos (by linarith) (by linarith),
    by rw [polarRMinus_def]
       exact div_neg_of_neg_of_pos (by linarith [Real.sqrt_nonneg (polarDisc k a θ)]) (by linarith)⟩

/-- In Case (5c) ($0 < \kappa < 1$ and $\gamma\kappa > 1$), $\Omega_{\kappa,\gamma} =
\mathcal{D}(f_{\kappa,\gamma})$. -/
theorem omegaDomain_coe_of_lt_one_mul_gt_one {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (ha : 1 < γ * k) :
    omegaDomain (k : WithTop ℝ) γ = domainF (k : WithTop ℝ) γ := by
  set a := γ * k
  have hnint : ¬ ∃ n : ℤ, k = n := fun ⟨n, hn⟩ ↦ by
    have h1 : (0 : ℤ) < n := by exact_mod_cast (hn ▸ hk0 : (0 : ℝ) < n)
    have h2 : n < (1 : ℤ) := by exact_mod_cast (hn ▸ hk1 : (n : ℝ) < 1)
    omega
  have hquad_pos : ∀ θ ∈ Ioo (-Real.pi) Real.pi, ∀ r : ℝ, 0 < r →
      0 < a * r ^ 2 + polarB k a θ * r + (a - 1) := fun θ hθ r hr ↦ by
    by_cases hD : polarDisc k a θ < 0
    · exact polar_quad_pos_of_disc_neg (by linarith) hD
    · push Not at hD; rcases eq_or_ne θ 0 with rfl | hne
      · have hb0_nn : 0 ≤ polarB k a 0 := by
          by_contra hbn; push Not at hbn; rw [polarB_zero] at hbn
          have hD0_eq : polarDisc k a 0 = ((k + 1) / k) ^ 2 - 4 * a / k := by
            rw [polarDisc_def, polarB_zero]; field_simp [hk0.ne']; ring
          have h2 : 2 * a * ((k + 1) / k) - 4 * a / k = 2 * a * (k - 1) / k := by
            field_simp [hk0.ne']; ring
          nlinarith [div_pos (by linarith : 0 < k + 1) hk0,
            div_neg_of_neg_of_pos (by nlinarith : 2 * a * (k - 1) < 0) hk0]
        nlinarith [mul_nonneg hb0_nn hr.le]
      · have habs : |θ| ∈ Ioo 0 Real.pi := ⟨abs_pos.mpr hne, abs_lt.mpr hθ⟩
        have hb_pos := (polarRPlus_polarRMinus_neg_of_lt_one hk0 hk1 ha |θ| habs
          (even_abs (polarDisc_neg k a) θ ▸ hD)).1
        rw [even_abs (polarB_neg k a) θ] at hb_pos; nlinarith [mul_pos hb_pos hr]
  have hmin : min Real.pi (Real.pi / k) = Real.pi :=
    min_eq_left ((le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos]))
  have hdom_polar : domainF (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        |(1 + z / (k : ℂ)).arg| < Real.pi ∧ (0 : ℝ) < ‖1 + z / (k : ℂ)‖} := by
    ext z; refine ⟨fun hz ↦ ⟨hz, ?_⟩, fun hz ↦ hz.1⟩
    have hslit := ((domainF_of_not_int hk0.ne' hnint γ) ▸ hz).2
    exact ⟨abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.slitPlane_arg_ne_pi hslit)⟩, norm_pos_iff.mpr (Complex.slitPlane_ne_zero hslit)⟩
  have hpre : IsPreconnected (domainF (k : WithTop ℝ) γ) :=
    hdom_polar ▸ isPreconnected_polar_epigraph hk0 le_rfl continuousOn_const fun _ _ ↦ le_rfl
  have hpos_eq : omegaPosSet (k : WithTop ℝ) γ = domainF (k : WithTop ℝ) γ := by
    rw [omegaPosSet_def]
    have heq : {z ∈ domainF (k : WithTop ℝ) γ | HasPositiveF (k : WithTop ℝ) γ z} =
        domainF (k : WithTop ℝ) γ := by
      ext z; refine ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, ?_⟩⟩
      have hz' := hdom_polar ▸ hz
      exact (hasPositiveF_coe_polar_iff hk0 hz'.2.2 (by rw [hmin]; exact hz'.2.1)).mpr
        (hquad_pos _ (abs_lt.mp hz'.2.1) _ hz'.2.2)
    rw [heq, (isOpen_domainF _ _).interior_eq]
  rw [omegaDomain_def, hpos_eq]
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    (hpre.subset_connectedComponentIn (zero_mem_domainF (by simp [hk0.ne']) γ) Subset.rfl)

/-- Counterexample at $\kappa = 1/2, a = 2$: $D(\pi) = 1$ and there exists $\theta \in (0, \pi)$
with $D(\theta) > 0$, while $r_+(\theta) < 0$. -/
theorem prop_Omega_case5c_disc_pos_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ polarDisc (1 / 2) 2 Real.pi = 1 ∧
      ∃ θ ∈ Ioo 0 Real.pi, 0 < polarDisc (1 / 2) 2 θ ∧ polarRPlus (1 / 2) 2 θ < 0 := by
  obtain ⟨hb_pi, hb_c⟩ := polarB_pi_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) 2
  have hD_pi : polarDisc (1 / 2) 2 Real.pi = 1 := by rw [polarDisc_def, hb_pi]; norm_num
  have hD_c : ContinuousOn (polarDisc (1 / 2) 2) (Icc 0 Real.pi) :=
    (show polarDisc (1 / 2) 2 = fun θ ↦ polarB (1 / 2) 2 θ ^ 2 - 4 * 2 * (2 - 1) from
      funext (polarDisc_def (1 / 2) 2)) ▸ (hb_c.pow 2).sub continuousOn_const
  have hlim : Tendsto (polarDisc (1 / 2) 2) (𝓝[<] Real.pi) (𝓝 1) := by
    have h := (hD_c.continuousWithinAt ⟨Real.pi_pos.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT Real.pi_pos))
    rwa [hD_pi] at h
  have : (𝓝[<] Real.pi).NeBot := nhdsLT_neBot Real.pi
  obtain ⟨θ, hθ, hD_pos⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT Real.pi_pos)).and
    (hlim.eventually (lt_mem_nhds zero_lt_one))).exists
  exact ⟨by norm_num, by norm_num, by norm_num, hD_pi, θ, hθ, hD_pos,
    (polarRPlus_polarRMinus_neg_of_lt_one (by norm_num) (by norm_num) (by norm_num) θ hθ
      hD_pos.le).2.1⟩

/-! ### Finite-$\kappa$ Unboundedness of $\Omega_{\kappa,\gamma}$ for $\gamma \ge 0$ -/

/-- Every nonnegative real $t \ge 0$ belongs to $\Omega_{\kappa,\gamma}$ whenever $\kappa > 0$ and
$\gamma \ge 0$. -/
theorem ofReal_mem_omegaDomain_coe_of_nonneg {k γ t : ℝ} (hk : 0 < k) (hγ : 0 ≤ γ)
    (ht : 0 ≤ t) : (t : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ := by
  have hpos_ray : ((↑) : ℝ → ℂ) '' Ici (0 : ℝ) ⊆ omegaPosSet (k : WithTop ℝ) γ := by
    rintro _ ⟨x, (hx : 0 ≤ x), rfl⟩
    rw [omegaPosSet_def, mem_interior_iff_mem_nhds]
    have hwx : 0 < 1 + x / k := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx hk.le)
    obtain ⟨hnormx, hargx⟩ := real_shift_norm_arg hwx
    have hx_dom : (x : ℂ) ∈ domainF (k : WithTop ℝ) γ :=
      ofReal_mem_domainF_of_pos hk hwx (fun h0 ↦ by nlinarith)
    set Θ := min Real.pi (Real.pi / k)
    have hΘ_pos : 0 < Θ := lt_min Real.pi_pos (div_pos Real.pi_pos hk)
    obtain ⟨hc_arg, hc_norm⟩ := continuousAt_shift_arg_norm (z := (x : ℂ)) (hnormx ▸ hwx)
      (by rw [hargx, abs_zero]; exact Real.pi_pos)
    have hc_b := (continuousOn_polarB_Ioo (a := γ * k) hk).continuousAt
      (Ioo_mem_nhds (neg_lt_zero.mpr hΘ_pos) hΘ_pos)
    let Φ : ℂ → ℝ := fun u ↦ (γ * k) * ‖1 + u / (k : ℂ)‖ ^ 2 +
      polarB k (γ * k) (1 + u / (k : ℂ)).arg * ‖1 + u / (k : ℂ)‖ + (γ * k - 1)
    have hc_Φ : ContinuousAt Φ (x : ℂ) :=
      (((hc_norm.pow 2).const_mul (γ * k)).add
        ((ContinuousAt.comp (g := polarB k (γ * k)) (hargx ▸ hc_b) hc_arg).mul hc_norm)).add
        continuousAt_const
    have hΦx : 0 < Φ (x : ℂ) := by
      dsimp [Φ]; rw [hnormx, hargx, polarB_zero]
      have : (γ * k) * (1 + x / k) ^ 2 + ((k + 1) / k - 2 * (γ * k)) * (1 + x / k) +
          (γ * k - 1) = (γ * x ^ 2 + (1 + 1 / k) * x + 1) / k := by field_simp [hk.ne']; ring
      rw [this]; exact div_pos (by positivity) hk
    filter_upwards [(isOpen_domainF _ _).mem_nhds hx_dom,
      hc_norm.eventually (lt_mem_nhds (hnormx ▸ hwx)),
      (continuous_abs.continuousAt.comp hc_arg).eventually
        (gt_mem_nhds (by rw [Function.comp_apply, hargx, abs_zero]; exact hΘ_pos)),
      hc_Φ.eventually (lt_mem_nhds hΦx)] with u hu_dom hu_r hu_θ hu_Φ
    exact ⟨hu_dom, (hasPositiveF_coe_polar_iff hk hu_r hu_θ).mpr hu_Φ⟩
  rw [omegaDomain_def]
  exact (isPreconnected_Ici.image _
    Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
    ⟨0, le_rfl, Complex.ofReal_zero⟩ hpos_ray ⟨t, ht, rfl⟩

/-- For every finite $\kappa > 0$ and $\gamma \ge 0$, $\Omega_{\kappa,\gamma}$ is unbounded. -/
theorem not_isBounded_omegaDomain_coe_of_nonneg {k γ : ℝ} (hk : 0 < k) (hγ : 0 ≤ γ) :
    ¬ Bornology.IsBounded (omegaDomain (k : WithTop ℝ) γ) := by
  intro hB
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hB
  set t := max R 0 + 1; have ht_nn : 0 ≤ t := by positivity
  have hmem := hR (ofReal_mem_omegaDomain_coe_of_nonneg hk hγ ht_nn)
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_nn]
    at hmem
  linarith [le_max_left R 0]

end Papers.arxiv_2011_06199
