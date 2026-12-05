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

public import Papers.arxiv_2011_06199.AuxPolarDerivB
public import Papers.arxiv_2011_06199.OmegaPolarInfra
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shifted-Polar Principal Domains at Low Coupling (`a ≤ 1`)

Explicit shifted-polar descriptions, critical angles, boundedness, and frontier/closure properties
of $\Omega_{\kappa,\gamma}$ for finite $\kappa > 0$ ($\kappa \neq 1$) and $a = \gamma\kappa \le 1$
in Hideto Nakashima and Piotr Graczyk, *Analysis on Lambert-Tsallis functions*
(`arXiv:2011.06199v1`), formalized under standard Lean axioms.

## Source correspondence

* Section 2, Proposition 2.2(1)–(4) (lines 1030–1070 and 1100–1284 of
  `Analysis_of_Lambert_Tsallis_functions.tex`).

## Formalization notes

* Proposition 2.2(1) (lines 1037, 1040, 1161 of `arXiv:2011.06199v1`): for $a = \gamma\kappa < 0$
  and $D(\theta) > 0$, dividing $-b(\theta) \pm \sqrt{D(\theta)}$ by $2a < 0$ yields
  $0 < r_+(\theta) < r_-(\theta)$ rather than $r_-(\theta) < r_+(\theta)$.
* Proposition 2.2(3) (line 1057 of `arXiv:2011.06199v1`): for $0 < \gamma\kappa < 1$ and
  $0 < \kappa < 1$, both $-1/\gamma$ and $\alpha_1$ belong to $\overline{\Omega_{\kappa,\gamma}}$.
-/

public section

namespace Papers.arxiv_2011_06199

open Filter Set
open scoped Topology ComplexConjugate

/-! ### Trigonometric Discriminant Identity and Shared Polar Helpers -/

/-- Factorization of $\sin^2(\kappa\theta)\,D(\theta)$ when $\sin(\kappa\theta) \neq 0$. -/
theorem polarDisc_sin_sq_eq {k a θ : ℝ} (hsin : Real.sin (k * θ) ≠ 0) :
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

private lemma even_abs {f : ℝ → ℝ} (hf : ∀ θ, f (-θ) = f θ) (θ : ℝ) : f |θ| = f θ :=
  (le_or_gt 0 θ).elim (fun h ↦ by rw [abs_of_nonneg h]) (fun h ↦ by rw [abs_of_neg h, hf])

private lemma not_int_01 {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) : ¬ ∃ n : ℤ, k = n := by
  rintro ⟨n, rfl⟩; exact (le_or_gt n 0).elim
    (fun hn ↦ by linarith [show (n : ℝ) ≤ 0 by exact_mod_cast hn])
    (fun hn ↦ by linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])

private lemma pi_div_add1_lt_min {k : ℝ} (hk : 0 < k) :
    Real.pi / (k + 1) < min Real.pi (Real.pi / k) :=
  lt_min ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))
    (div_lt_div_of_pos_left Real.pi_pos hk (by linarith))

private lemma polar_quad_fac {k a θ : ℝ} (ha : a ≠ 0) (hD : 0 ≤ polarDisc k a θ) (r : ℝ) :
    a * r ^ 2 + polarB k a θ * r + (a - 1) =
      a * (r - polarRPlus k a θ) * (r - polarRMinus k a θ) := by
  have hsq : Real.sqrt (polarDisc k a θ) ^ 2 = polarB k a θ ^ 2 - 4 * a * (a - 1) := by
    rw [Real.sq_sqrt hD, polarDisc_def]
  rw [polarRPlus_def, polarRMinus_def]; field_simp [ha]; linear_combination hsq

private lemma polar_quad_at_0_1 {k : ℝ} (hk : 0 < k) (a : ℝ) :
    0 < a * (1 : ℝ) ^ 2 + polarB k a 0 * 1 + (a - 1) := by
  rw [polarB_zero, show a * 1 ^ 2 + ((k + 1) / k - 2 * a) * 1 + (a - 1) = 1 / k by
    field_simp [hk.ne']; ring]; positivity

private lemma contOn_disc_roots {k a : ℝ} {s : Set ℝ} (hb : ContinuousOn (polarB k a) s) :
    ContinuousOn (polarDisc k a) s ∧ ContinuousOn (polarRPlus k a) s ∧
      ContinuousOn (polarRMinus k a) s := by
  have hD : ContinuousOn (polarDisc k a) s :=
    (show polarDisc k a = fun θ ↦ polarB k a θ ^ 2 - 4 * a * (a - 1) from
      funext (polarDisc_def k a)) ▸ (hb.pow 2).sub continuousOn_const
  exact ⟨hD, (show polarRPlus k a = _ from funext (polarRPlus_def k a)) ▸
      (hb.neg.add (Real.continuous_sqrt.comp_continuousOn hD)).div_const (2 * a),
    (show polarRMinus k a = _ from funext (polarRMinus_def k a)) ▸
      (hb.neg.sub (Real.continuous_sqrt.comp_continuousOn hD)).div_const (2 * a)⟩

private lemma quadAlpha_of_real_roots {k γ x₁ x₂ : ℝ} (hγ : γ ≠ 0)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) (hle : x₁ ≤ x₂)
    (hfac : ∀ z : ℂ, quadPoly (k : WithTop ℝ) γ z = (γ : ℂ) * (z - (x₁ : ℂ)) * (z - (x₂ : ℂ))) :
    quadAlpha1 (k : WithTop ℝ) γ = (x₁ : ℂ) ∧ quadAlpha2 (k : WithTop ℝ) γ = (x₂ : ℂ) := by
  set y₁ := (quadAlpha1 (k : WithTop ℝ) γ).re; set y₂ := (quadAlpha2 (k : WithTop ℝ) γ).re
  obtain ⟨him1, him2⟩ := quadAlpha_im_eq_zero_of_disc_nonneg hΔ
  have ha1 : quadAlpha1 (k : WithTop ℝ) γ = (y₁ : ℂ) := Complex.ext rfl (by simpa using him1)
  have ha2 : quadAlpha2 (k : WithTop ℝ) γ = (y₂ : ℂ) := Complex.ext rfl (by simpa using him2)
  have hy : y₁ ≤ y₂ := quadAlpha1_re_le_quadAlpha2_re (k : WithTop ℝ) γ
  have hreal : ∀ t : ℝ, (t - x₁) * (t - x₂) = (t - y₁) * (t - y₂) := fun t ↦ by
    have heq := (hfac t).symm.trans (quadPoly_eq_mul_roots (k : WithTop ℝ) hγ t)
    rw [ha1, ha2] at heq
    exact mul_left_cancel₀ hγ (by simpa [mul_assoc] using congrArg Complex.re heq)
  have hroot : (x₁ - y₁) * (x₁ - y₂) = 0 := by simpa using (hreal x₁).symm
  have hsum : x₁ + x₂ = y₁ + y₂ := by linarith [hreal 0, hreal 1]
  rcases mul_eq_zero.mp hroot with h1 | h2 <;>
    exact ⟨ha1.trans (congrArg Complex.ofReal (by linarith)),
      ha2.trans (congrArg Complex.ofReal (by linarith))⟩

private lemma quadPoly_fac_polar0 {k γ : ℝ} (hk : 0 < k) (hγ : γ ≠ 0)
    (hD : 0 ≤ polarDisc k (γ * k) 0) (z : ℂ) :
    quadPoly (k : WithTop ℝ) γ z =
      (γ : ℂ) * (z - ((k * (polarRPlus k (γ * k) 0 - 1) : ℝ) : ℂ)) *
        (z - ((k * (polarRMinus k (γ * k) 0 - 1) : ℝ) : ℂ)) := by
  have hs : γ * k ^ 2 * (polarRPlus k (γ * k) 0 + polarRMinus k (γ * k) 0) =
      2 * γ * k ^ 2 - k - 1 := by
    rw [polarRPlus_def, polarRMinus_def, polarB_zero]; field_simp [hk.ne', hγ]; ring
  have hp : γ * k * (polarRPlus k (γ * k) 0 * polarRMinus k (γ * k) 0) = γ * k - 1 := by
    have hsq : Real.sqrt (polarDisc k (γ * k) 0) ^ 2 =
        polarB k (γ * k) 0 ^ 2 - 4 * (γ * k) * (γ * k - 1) := by rw [Real.sq_sqrt hD, polarDisc_def]
    rw [polarRPlus_def, polarRMinus_def]; field_simp [hk.ne', hγ]; linear_combination -hsq
  have hsC : (γ : ℂ) * (k : ℂ) ^ 2 *
      ((polarRPlus k (γ * k) 0 : ℂ) + (polarRMinus k (γ * k) 0 : ℂ)) =
      2 * (γ : ℂ) * (k : ℂ) ^ 2 - (k : ℂ) - 1 := by exact_mod_cast hs
  have hpC : (γ : ℂ) * (k : ℂ) *
      ((polarRPlus k (γ * k) 0 : ℂ) * (polarRMinus k (γ * k) 0 : ℂ)) =
      (γ : ℂ) * (k : ℂ) - 1 := by exact_mod_cast hp
  rw [quadPoly_coe]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk.ne']
  linear_combination (z + (k : ℂ)) * hsC - (k : ℂ) ^ 2 * hpC

private lemma mem_polar_domainF {k γ r θ : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) (hsin : Real.sin θ ≠ 0) :
    (k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1) ∈ domainF (k : WithTop ℝ) γ := by
  set z : ℂ := (k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1)
  obtain ⟨_, hnr, harg⟩ := shift_of_polar hk hr hθ
  rw [mem_domainF_coe_iff_of_shiftedPolar hk (hnr.symm ▸ hr) (harg.symm ▸ abs_lt.mpr hθ)]
  rcases eq_or_ne γ 0 with rfl | hγ; · simp
  intro h0
  have him : (1 + (γ : ℂ) * z).im = γ * (k * r * Real.sin θ) := by
    rw [Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, (polar_re_im k r θ).2]
  exact mul_ne_zero hγ (mul_ne_zero (mul_pos hk hr).ne' hsin)
    (by rw [h0, Complex.zero_im] at him; exact him.symm)

private lemma mem_closure_polar {k : ℝ} {S : Set ℂ} {l : Filter ℝ} [l.NeBot] {w : ℝ → ℝ}
    {r₀ θ₀ : ℝ} {z₀ : ℂ} (hw : Tendsto w l (𝓝 r₀)) (hθ : Tendsto id l (𝓝 θ₀))
    (heq : (k : ℂ) * ((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) - 1) = z₀)
    (hmem : ∀ᶠ t in l, (k : ℂ) * ((w t : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - 1) ∈ S) :
    z₀ ∈ closure S :=
  mem_closure_of_tendsto (heq ▸ tendsto_const_nhds.mul
    (((Complex.continuous_ofReal.continuousAt.tendsto.comp hw).mul
      (((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp ((t : ℂ) * Complex.I)).tendsto θ₀).comp hθ)).sub tendsto_const_nhds)) hmem

private lemma pos_lb_Icc {Θ : ℝ} (hΘ : 0 < Θ) {r₁ : ℝ → ℝ} (heven : ∀ θ, r₁ (-θ) = r₁ θ)
    (hcont : ContinuousOn r₁ (Icc 0 Θ)) (hpos : ∀ θ ∈ Icc 0 Θ, 0 < r₁ θ) :
    ∃ c > 0, ∀ θ ∈ Icc (-Θ) Θ, c ≤ r₁ θ := by
  obtain ⟨θ₀, hθ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hΘ.le) hcont
  exact ⟨r₁ θ₀, hpos θ₀ hθ₀, fun θ hθ ↦ even_abs heven θ ▸ hmin ⟨abs_nonneg θ, abs_le.mpr hθ⟩⟩

private lemma pos_lb_atTop {Θ : ℝ} (hΘ : 0 < Θ) {r₁ : ℝ → ℝ} (heven : ∀ θ, r₁ (-θ) = r₁ θ)
    (hcont : ContinuousOn r₁ (Ioo (-Θ) Θ)) (hpos : ∀ θ ∈ Ioo (-Θ) Θ, 0 < r₁ θ)
    (htop : Tendsto r₁ (𝓝[<] Θ) atTop) : ∃ c > 0, ∀ θ ∈ Ioo (-Θ) Θ, c ≤ r₁ θ := by
  obtain ⟨l, hlΘ, hge⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (htop.eventually (eventually_ge_atTop (r₁ 0)))
  set δ := max (Θ / 2) l; have hδ0 : 0 < δ := lt_max_of_lt_left (half_pos hΘ)
  have hsub : Icc 0 δ ⊆ Ioo (-Θ) Θ := fun t ht ↦
    ⟨by linarith [ht.1], ht.2.trans_lt (max_lt (half_lt_self hΘ) hlΘ)⟩
  obtain ⟨c, hc, hmin⟩ := pos_lb_Icc hδ0 heven (hcont.mono hsub) (fun t ht ↦ hpos t (hsub ht))
  exact ⟨c, hc, fun θ hθ ↦ even_abs heven θ ▸ (le_or_gt |θ| δ).elim
    (fun hle ↦ hmin |θ| ⟨by linarith [abs_nonneg θ], hle⟩) fun hgt ↦
      (hmin 0 ⟨by linarith, hδ0.le⟩).trans (hge ⟨(le_max_right _ _).trans_lt hgt, abs_lt.mpr hθ⟩)⟩

private lemma abs_arg_lt_epigraph {k Θ γ : ℝ} (hk : 0 < k) (hΘ : Θ < Real.pi) {r₁ : ℝ → ℝ}
    (heven : ∀ θ, r₁ (-θ) = r₁ θ) (htop : Tendsto r₁ (𝓝[<] Θ) atTop) {z : ℂ}
    (hr : 0 < ‖1 + z / (k : ℂ)‖)
    (hz : z ∈ closure {u ∈ domainF (k : WithTop ℝ) γ |
      |(1 + u / (k : ℂ)).arg| < Θ ∧ r₁ (1 + u / (k : ℂ)).arg < ‖1 + u / (k : ℂ)‖}) :
    |(1 + z / (k : ℂ)).arg| < Θ := by
  refine lt_of_le_of_ne (abs_arg_le_of_mem_closure (S := {u ∈ domainF (k : WithTop ℝ) γ |
      |(1 + u / (k : ℂ)).arg| < Θ ∧ r₁ (1 + u / (k : ℂ)).arg < ‖1 + u / (k : ℂ)‖})
      hk hΘ.le (fun _ ⟨_, hu, _⟩ ↦ hu) hr hz) fun heq ↦ ?_
  have hslit := shiftedPolar_mem_slitPlane hr (heq.trans_lt hΘ)
  obtain ⟨l, hlΘ, hgt⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (htop.eventually (eventually_gt_atTop (‖1 + z / (k : ℂ)‖ + 1)))
  obtain ⟨w, _, _, hwθ, _⟩ := mem_closure_iff.mp hz univ isOpen_univ trivial
  have hc_arg : ContinuousAt (fun u : ℂ ↦ |(1 + u / (k : ℂ)).arg|) z :=
    continuous_abs.continuousAt.comp <| ContinuousAt.comp (f := fun u : ℂ ↦ 1 + u / (k : ℂ))
      (Complex.continuousAt_arg hslit)
      (by fun_prop : Continuous fun u : ℂ ↦ 1 + u / (k : ℂ)).continuousAt
  have hc_norm : ContinuousAt (fun u : ℂ ↦ ‖1 + u / (k : ℂ)‖) z :=
    (by fun_prop : Continuous fun u : ℂ ↦ ‖1 + u / (k : ℂ)‖).continuousAt
  obtain ⟨u, ⟨hu_δ, hu_n⟩, _, hu_θ, hu_r⟩ := mem_closure_iff_nhds.mp hz _ <|
    (hc_arg.eventually (lt_mem_nhds (heq.symm ▸ max_lt ((abs_nonneg _).trans_lt hwθ) hlΘ))).and
      (hc_norm.eventually (gt_mem_nhds (by linarith : ‖1 + z / (k : ℂ)‖ < ‖1 + z / (k : ℂ)‖ + 1)))
  have hbig : ‖1 + z / (k : ℂ)‖ + 1 < r₁ |(1 + u / (k : ℂ)).arg| :=
    hgt ⟨(le_max_right 0 l).trans_lt hu_δ, hu_θ⟩
  rw [even_abs heven] at hbig; linarith

private lemma neg_coe_notMem_closure {k c : ℝ} {S : Set ℂ} (hk : 0 < k) (hc : 0 < c)
    (hS : ∀ u ∈ S, c ≤ ‖1 + u / (k : ℂ)‖) :
    (∀ z ∈ closure S, 0 < ‖1 + z / (k : ℂ)‖) ∧ -(k : ℂ) ∉ closure S := by
  have hcl : closure S ⊆ {z : ℂ | c ≤ ‖1 + z / (k : ℂ)‖} :=
    closure_minimal hS (isClosed_le continuous_const (by fun_prop))
  refine ⟨fun z hz ↦ hc.trans_le (hcl hz), fun hn ↦ ?_⟩
  have hle : c ≤ ‖1 + -(k : ℂ) / (k : ℂ)‖ := hcl hn
  rw [neg_div, div_self (Complex.ofReal_ne_zero.mpr hk.ne'), add_neg_cancel, norm_zero] at hle
  linarith

private lemma omegaDomain_epigraph {k Θ γ : ℝ} (hk : 0 < k) (hΘ0 : 0 < Θ)
    (hΘ_min : Θ ≤ min Real.pi (Real.pi / k)) {r₁ : ℝ → ℝ}
    (hr₁_cont : ContinuousOn r₁ (Ioo (-Θ) Θ)) (hr₁_pos : ∀ θ ∈ Ioo (-Θ) Θ, 0 < r₁ θ)
    (hr₁_0 : r₁ 0 < 1) (hiff : ∀ θ ∈ Ioo (-Θ) Θ, ∀ r > 0,
      0 < (γ * k) * r ^ 2 + polarB k (γ * k) θ * r + (γ * k - 1) ↔ r₁ θ < r)
    (hc_ex : ∃ c > 0, ∀ θ ∈ Ioo (-Θ) Θ, c ≤ r₁ θ)
    (harg_cl : ∀ z ∈ closure {u ∈ domainF (k : WithTop ℝ) γ |
        |(1 + u / (k : ℂ)).arg| < Θ ∧ r₁ (1 + u / (k : ℂ)).arg < ‖1 + u / (k : ℂ)‖},
      z ∈ domainF (k : WithTop ℝ) γ → 0 < ‖1 + z / (k : ℂ)‖ → |(1 + z / (k : ℂ)).arg| < Θ) :
    let S := {z ∈ domainF (k : WithTop ℝ) γ |
      |(1 + z / (k : ℂ)).arg| < Θ ∧ r₁ (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖}
    omegaDomain (k : WithTop ℝ) γ = S ∧
      ((k * (r₁ 0 - 1) : ℝ) : ℂ) ∈ frontier S ∧ -(k : ℂ) ∉ closure S := by
  intro S; have hΘ_pi : Θ ≤ Real.pi := hΘ_min.trans (min_le_left _ _)
  have h0 : (0 : ℂ) ∈ S := ⟨zero_mem_domainF (by simp [hk.ne']) γ,
    by simpa [Complex.arg_one] using hΘ0, by simpa [Complex.arg_one] using hr₁_0⟩
  have hopen := isOpen_polar_epigraph (γ := γ) hk hΘ_pi hr₁_cont fun θ hθ ↦ (hr₁_pos θ hθ).le
  have hpre := isPreconnected_polar_epigraph (γ := γ) hk hΘ_pi hr₁_cont fun θ hθ ↦ (hr₁_pos θ hθ).le
  have hsub : S ⊆ omegaPosSet (k : WithTop ℝ) γ := by
    rw [omegaPosSet_def]; refine hopen.subset_interior_iff.mpr fun z ⟨hd, hθ, hr⟩ ↦ ⟨hd, ?_⟩
    have hr0 : 0 < ‖1 + z / (k : ℂ)‖ := (hr₁_pos _ (abs_lt.mp hθ)).trans hr
    exact (hasPositiveF_coe_polar_iff hk hr0 (hθ.trans_le hΘ_min)).mpr
      ((hiff _ (abs_lt.mp hθ) _ hr0).mpr hr)
  obtain ⟨c, hc0, hcle⟩ := hc_ex
  obtain ⟨hpos_cl, hneg_cl⟩ := neg_coe_notMem_closure (S := S) hk hc0
    fun _ ⟨_, hθ, hr⟩ ↦ (hcle _ (abs_lt.mp hθ)).trans hr.le
  have hcl : closure S ∩ omegaPosSet (k : WithTop ℝ) γ ⊆ S := fun z ⟨hz_cl, hz_pos⟩ ↦ by
    obtain ⟨hd, hF⟩ := interior_subset hz_pos; have hr0 := hpos_cl z hz_cl
    have hθ := harg_cl z hz_cl hd hr0
    exact ⟨hd, hθ, (hiff _ (abs_lt.mp hθ) _ hr0).mp
      ((hasPositiveF_coe_polar_iff hk hr0 (hθ.trans_le hΘ_min)).mp hF)⟩
  set z₀ : ℂ := ((k * (r₁ 0 - 1) : ℝ) : ℂ)
  have hz₀_not : z₀ ∉ S := fun ⟨_, _, hr⟩ ↦ by
    have hw : 1 + z₀ / (k : ℂ) = (r₁ 0 : ℂ) := by
      simp only [z₀]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk.ne']; ring
    have hr0 := hr₁_pos 0 ⟨neg_lt_zero.mpr hΘ0, hΘ0⟩
    rw [hw, Complex.arg_ofReal_of_nonneg hr0.le, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      at hr; exact lt_irrefl _ hr
  have hz₀_cl : z₀ ∈ closure S := by
    have hw : Tendsto (fun t ↦ r₁ t + t) (𝓝[>] 0) (𝓝 (r₁ 0)) := by
      simpa using ((hr₁_cont.continuousAt
        (Ioo_mem_nhds (neg_lt_zero.mpr hΘ0) hΘ0)).tendsto.add tendsto_id).mono_left
        nhdsWithin_le_nhds
    refine mem_closure_polar (k := k) (l := 𝓝[>] (0 : ℝ)) (w := fun t ↦ r₁ t + t) (r₀ := r₁ 0)
      (θ₀ := 0) hw (tendsto_id.mono_left nhdsWithin_le_nhds)
      (by simp only [z₀, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]; push_cast; ring)
      ?_
    filter_upwards [Ioo_mem_nhdsGT hΘ0] with t ht
    have ht_pi : t ∈ Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans_le hΘ_pi⟩
    have hrt : 0 < r₁ t + t := add_pos (hr₁_pos t ⟨by linarith [ht.1], ht.2⟩) ht.1
    obtain ⟨_, hnr, harg⟩ := shift_of_polar hk hrt ht_pi
    exact ⟨mem_polar_domainF hk hrt ht_pi (Real.sin_pos_of_mem_Ioo ⟨ht.1, ht_pi.2⟩).ne',
      by rw [harg, abs_of_pos ht.1]; exact ht.2, by rw [harg, hnr]; linarith [ht.1]⟩
  rw [hopen.frontier_eq]
  exact ⟨omegaDomain_eq_of_isPreconnected_clopen h0 hpre hopen hsub hcl, ⟨hz₀_cl, hz₀_not⟩,
    hneg_cl⟩

/-! ### Case (1): Negative Coupling (`γ < 0`, `a = γ * k < 0`) -/

private lemma polarRPlus_lt_RMinus {k a θ : ℝ} (ha : a < 0) (hD : 0 < polarDisc k a θ) :
    polarRPlus k a θ < polarRMinus k a θ := by
  have hs := Real.sqrt_pos.mpr hD
  rw [polarRPlus_def, polarRMinus_def, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr (by linarith))

private lemma deriv_polarB_neg_Ioo {k a : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (ha : a < 0) :
    ∀ θ ∈ Ioo 0 (Real.pi / (k + 1)), deriv (polarB k a) θ < 0 := by
  have hG : 0 < funcG k := by rw [funcG_def]; positivity
  have hθ₁_min := pi_div_add1_lt_min hk
  rcases lt_trichotomy k (1 / 2) with hlt | rfl | hgt
  · exact fun θ hθ ↦ lemma_func_b_prime_neg (Or.inl ⟨hk, hlt⟩) (ha.trans hG).le θ
      ⟨hθ.1, hθ.2.trans hθ₁_min⟩
  · exact fun θ hθ ↦ (lemma_table_b_prime_half a).2.2.2.2.2 (by linarith) θ
      ⟨hθ.1, hθ.2.trans (hθ₁_min.trans_le (min_le_left _ _))⟩
  · rcases lt_or_gt_of_ne hk1 with hk_lt1 | hk_gt1
    · obtain ⟨_, φ, _, hd0, hneg, hpos⟩ := lemma_func_b_prime_neg_pos hgt hk_lt1 (ha.trans hG)
      set θ₁ := Real.pi / (k + 1); have hk1_pos : 0 < k + 1 := by linarith
      have hθ₁_Ioo : θ₁ ∈ Ioo 0 Real.pi :=
        ⟨div_pos Real.pi_pos hk1_pos, hθ₁_min.trans_le (min_le_left _ _)⟩
      have hs1 := Real.sin_pos_of_mem_Ioo hθ₁_Ioo
      have hs2 := Real.sin_pos_of_mem_Ioo ⟨mul_pos hk hθ₁_Ioo.1,
        mul_comm θ₁ k ▸ (lt_div_iff₀ hk).mp (hθ₁_min.trans_le (min_le_right _ _))⟩
      have hH : funcH (2 * k + 1) θ₁ = -(2 * k + 2) * Real.sin θ₁ := by
        rw [funcH_def, show (2 * k + 1) * θ₁ = -θ₁ + 2 * Real.pi by
          dsimp [θ₁]; field_simp [hk1_pos.ne']; ring, Real.sin_add_two_pi, Real.sin_neg]; ring
      have hd_θ₁ : deriv (polarB k a) θ₁ < 0 := by
        rw [deriv_polarB_eq_funcH hs2.ne', hH]
        linarith [div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith : -(2 * k + 2) < 0)
          hs1) (by positivity : 0 < 2 * Real.sin (k * θ₁) ^ 2),
          mul_neg_of_neg_of_pos (by linarith : 2 * a < 0) hs1]
      have hlt_φ : θ₁ < φ := lt_of_not_ge fun hge ↦ (eq_or_lt_of_le hge).elim
        (fun h ↦ hd_θ₁.ne (h ▸ hd0)) (fun h ↦ lt_asymm hd_θ₁ (hpos θ₁ ⟨h, hθ₁_Ioo.2⟩))
      exact fun θ hθ ↦ hneg θ ⟨hθ.1, hθ.2.trans hlt_φ⟩
    · exact fun θ hθ ↦ lemma_func_b_prime_neg (Or.inr hk_gt1) (ha.trans hG).le θ
        ⟨hθ.1, hθ.2.trans hθ₁_min⟩

private lemma omegaThetaStarNeg_aux {k a : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (ha : a < 0) :
    ∃ θs ∈ Ioo 0 (Real.pi / (k + 1)),
      polarDisc k a θs = 0 ∧ 0 < polarRPlus k a θs ∧
        (∀ θ ∈ Ioo 0 (Real.pi / (k + 1)), polarDisc k a θ = 0 → θ = θs) ∧
        (∀ θ ∈ Ico 0 θs, 0 < polarDisc k a θ ∧ 0 < polarRPlus k a θ) ∧
        (∀ θ ∈ Ioc θs (Real.pi / (k + 1)), polarDisc k a θ < 0) := by
  set θ₁ := Real.pi / (k + 1); have hk1_pos : 0 < k + 1 := by linarith
  have hθ₁_pos : 0 < θ₁ := div_pos Real.pi_pos hk1_pos; have hθ₁_min := pi_div_add1_lt_min hk
  have hb_cont : ContinuousOn (polarB k a) (Icc 0 θ₁) := (continuousOn_polarB_Ioo hk).mono
    fun t ht ↦ ⟨by linarith [ht.1, hθ₁_min], ht.2.trans_lt hθ₁_min⟩
  have hb_anti : StrictAntiOn (polarB k a) (Icc 0 θ₁) := strictAntiOn_of_deriv_neg
    (convex_Icc 0 θ₁) hb_cont fun t ht ↦
      deriv_polarB_neg_Ioo hk hk1 ha t (by rwa [interior_Icc] at ht)
  set c := Real.sqrt (4 * a * (a - 1))
  have hc_sq : c ^ 2 = 4 * a * (a - 1) := Real.sq_sqrt (by nlinarith)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hD_fac : ∀ t, polarDisc k a t = (polarB k a t - c) * (polarB k a t + c) := fun t ↦ by
    rw [polarDisc_def, ← hc_sq]; ring
  have hs_kθ₁ := Real.sin_pos_of_mem_Ioo ⟨mul_pos hk hθ₁_pos,
    mul_comm θ₁ k ▸ (lt_div_iff₀ hk).mp (hθ₁_min.trans_le (min_le_right _ _))⟩
  have hb_θ₁ : polarB k a θ₁ = -2 * a * Real.cos θ₁ := by
    rw [polarB_eq_sin_add hs_kθ₁.ne',
      show (k + 1) * θ₁ = Real.pi by dsimp [θ₁]; field_simp [hk1_pos.ne'], Real.sin_pi, zero_div]
    ring
  have hD_θ₁ : polarDisc k a θ₁ < 0 := by
    rw [polarDisc_def, hb_θ₁, show (-2 * a * Real.cos θ₁) ^ 2 - 4 * a * (a - 1) =
        4 * a * (1 - a * Real.sin θ₁ ^ 2) by
      linear_combination 4 * a ^ 2 * Real.cos_sq_add_sin_sq θ₁]
    exact mul_neg_of_neg_of_pos (by linarith) (by nlinarith [sq_nonneg (Real.sin θ₁)])
  have hb_θ₁_gt : -c < polarB k a θ₁ := lt_of_not_ge fun _ ↦ by rw [hD_fac] at hD_θ₁; nlinarith
  have hb_θ₁_lt : polarB k a θ₁ < c := lt_of_not_ge fun _ ↦ by rw [hD_fac] at hD_θ₁; nlinarith
  have hb0_gt : c < polarB k a 0 := by
    have h0_pos : 0 < polarB k a 0 := by rw [polarB_zero]; linarith [div_pos hk1_pos hk]
    have hD0_pos : 0 < polarDisc k a 0 := by
      rw [polarDisc_def, polarB_zero,
        show ((k + 1) / k - 2 * a) ^ 2 - 4 * a * (a - 1) = ((k + 1) / k) ^ 2 - 4 * a / k by
          field_simp [hk.ne']; ring]
      linarith [sq_nonneg ((k + 1) / k), div_neg_of_neg_of_pos (by linarith : 4 * a < 0) hk]
    exact lt_of_not_ge fun _ ↦ by rw [hD_fac] at hD0_pos; nlinarith
  obtain ⟨θs, hθs, hb_θs⟩ := intermediate_value_Ioo' hθ₁_pos.le hb_cont ⟨hb_θ₁_lt, hb0_gt⟩
  have hpos_sum : ∀ t ∈ Icc 0 θ₁, 0 < polarB k a t + c := fun t ht ↦ by
    have hge : polarB k a θ₁ ≤ polarB k a t := (eq_or_lt_of_le ht.2).elim
      (fun e ↦ e ▸ le_rfl) (fun hlt ↦ (hb_anti ht ⟨hθ₁_pos.le, le_rfl⟩ hlt).le)
    linarith
  have hD_θs : polarDisc k a θs = 0 := by rw [hD_fac, hb_θs, sub_self, zero_mul]
  have hrp_θs : 0 < polarRPlus k a θs := by
    rw [polarRPlus_def, hD_θs, Real.sqrt_zero, add_zero, hb_θs]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  refine ⟨θs, hθs, hD_θs, hrp_θs, fun θ hθ h0 ↦ ?_, fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · have hsum := hpos_sum θ ⟨hθ.1.le, hθ.2.le⟩; rw [hD_fac] at h0
    have hbc : polarB k a θ = c := by rcases mul_eq_zero.mp h0 with h1 | h2 <;> linarith
    exact hb_anti.injOn ⟨hθ.1.le, hθ.2.le⟩ ⟨hθs.1.le, hθs.2.le⟩ (hbc.trans hb_θs.symm)
  · have hbt : c < polarB k a θ :=
      hb_θs ▸ hb_anti ⟨hθ.1, (hθ.2.trans hθs.2).le⟩ ⟨hθs.1.le, hθs.2.le⟩ hθ.2
    have hDt : 0 < polarDisc k a θ := by rw [hD_fac]; exact mul_pos (sub_pos.mpr hbt) (by linarith)
    have hsq_lt : Real.sqrt (polarDisc k a θ) < polarB k a θ := Real.sqrt_sq (hc_pos.trans hbt).le ▸
      Real.sqrt_lt_sqrt hDt.le (by rw [polarDisc_def]; nlinarith)
    exact ⟨hDt, by rw [polarRPlus_def]; exact div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
  · have hbt := hb_θs ▸ hb_anti ⟨hθs.1.le, hθs.2.le⟩ ⟨(hθs.1.trans hθ.1).le, hθ.2⟩ hθ.1
    rw [hD_fac]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hbt)
      (hpos_sum θ ⟨(hθs.1.trans hθ.1).le, hθ.2⟩)

/-- For $\kappa > 0$, $\kappa \neq 1$, and $a < 0$, there is a unique angle
$\theta_* \in (0, \pi/(\kappa + 1))$ at which $D(\theta_*) = 0$. -/
theorem existsUnique_omegaThetaStarNeg {k a : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (ha : a < 0) :
    ∃! θ, θ ∈ Ioo 0 (Real.pi / (k + 1)) ∧ polarDisc k a θ = 0 := by
  obtain ⟨θs, hθs, hD0, _, huniq, _, _⟩ := omegaThetaStarNeg_aux hk hk1 ha
  exact ⟨θs, ⟨hθs, hD0⟩, fun θ ⟨hθ, hz⟩ ↦ huniq θ hθ hz⟩

/-- Unique critical angle $\theta_* \in (0, \pi/(\kappa + 1))$ solving $D(\theta_*) = 0$ when
$\kappa > 0$, $\kappa \neq 1$, and $a < 0$ (defaulting to $0$ outside that parameter regime). -/
noncomputable def omegaThetaStarNeg (k a : ℝ) : ℝ :=
  if h : 0 < k ∧ k ≠ 1 ∧ a < 0 then (existsUnique_omegaThetaStarNeg h.1 h.2.1 h.2.2).choose else 0

/-- Defining properties of `omegaThetaStarNeg k a`: membership in $(0, \pi/(\kappa + 1))$,
vanishing discriminant, root coalescence $r_+(\theta_*) = r_-(\theta_*)$, positivity and strict
ordering $0 < r_+(\theta) < r_-(\theta)$ on $(0, \theta_*)$, and negativity of $D(\theta)$ on
$(\theta_*, \pi/(\kappa + 1)]$. -/
theorem omegaThetaStarNeg_spec {k a : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (ha : a < 0) :
    omegaThetaStarNeg k a ∈ Ioo 0 (Real.pi / (k + 1)) ∧
      polarDisc k a (omegaThetaStarNeg k a) = 0 ∧
      polarRPlus k a (omegaThetaStarNeg k a) = polarRMinus k a (omegaThetaStarNeg k a) ∧
      (∀ θ ∈ Ico 0 (omegaThetaStarNeg k a), 0 < polarDisc k a θ ∧ 0 < polarRPlus k a θ) ∧
      (∀ θ ∈ Ioo 0 (omegaThetaStarNeg k a),
        0 < polarRPlus k a θ ∧ polarRPlus k a θ < polarRMinus k a θ) ∧
      (∀ θ ∈ Ioc (omegaThetaStarNeg k a) (Real.pi / (k + 1)), polarDisc k a θ < 0) := by
  obtain ⟨θs, hθs, hD0, _, huniq, hIco, hIoc⟩ := omegaThetaStarNeg_aux hk hk1 ha
  have heq : omegaThetaStarNeg k a = θs := by
    dsimp only [omegaThetaStarNeg]; split_ifs with hcond
    · obtain ⟨hm, hz⟩ :=
        (existsUnique_omegaThetaStarNeg hcond.1 hcond.2.1 hcond.2.2).choose_spec.1
      exact huniq _ hm hz
    · exact absurd ⟨hk, hk1, ha⟩ hcond
  rw [heq]
  refine ⟨hθs, hD0, ?_, hIco, fun θ hθ ↦ ⟨(hIco θ ⟨hθ.1.le, hθ.2⟩).2,
    polarRPlus_lt_RMinus ha (hIco θ ⟨hθ.1.le, hθ.2⟩).1⟩, hIoc⟩
  rw [polarRPlus_def, polarRMinus_def, hD0, Real.sqrt_zero, add_zero, sub_zero]

private lemma omegaDomain_coe_of_neg_aux {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    let a := γ * k; let θs := omegaThetaStarNeg k a
    let S := {z ∈ domainF (k : WithTop ℝ) γ |
      |(1 + z / (k : ℂ)).arg| < θs ∧ polarRPlus k a (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖ ∧
        ‖1 + z / (k : ℂ)‖ < polarRMinus k a (1 + z / (k : ℂ)).arg}
    omegaDomain (k : WithTop ℝ) γ = S ∧ -(k : ℂ) ∉ closure S ∧
      ContinuousOn (polarRPlus k a) (Icc (-θs) θs) ∧
      ContinuousOn (polarRMinus k a) (Icc (-θs) θs) := by
  intro a θs S; have ha : a < 0 := mul_neg_of_neg_of_pos hγ hk
  obtain ⟨hθs, hDs0, _, hIco, _, _⟩ := omegaThetaStarNeg_spec hk hk1 ha
  obtain ⟨_, _, _, hrp_θs', huniq, _, _⟩ := omegaThetaStarNeg_aux hk hk1 ha
  have hrp_θs : 0 < polarRPlus k a θs := huniq θs hθs hDs0 ▸ hrp_θs'
  have hD_even : ∀ θ ∈ Ioo (-θs) θs, 0 < polarDisc k a θ := fun θ hθ ↦
    even_abs (polarDisc_neg k a) θ ▸ (hIco |θ| ⟨abs_nonneg θ, abs_lt.mpr hθ⟩).1
  have hlt_all : ∀ θ ∈ Ioo (-θs) θs, polarRPlus k a θ < polarRMinus k a θ := fun θ hθ ↦
    polarRPlus_lt_RMinus ha (hD_even θ hθ)
  have hpos_Icc : ∀ θ ∈ Icc 0 θs, 0 < polarRPlus k a θ := fun θ hθ ↦
    (eq_or_lt_of_le hθ.2).elim (fun e ↦ e ▸ hrp_θs) (fun hlt ↦ (hIco θ ⟨hθ.1, hlt⟩).2)
  have hθs_min : θs < min Real.pi (Real.pi / k) := hθs.2.trans (pi_div_add1_lt_min hk)
  have hb_Icc : ContinuousOn (polarB k a) (Icc (-θs) θs) :=
    (continuousOn_polarB_Ioo hk).mono fun t ht ↦
      ⟨by linarith [ht.1, hθs_min], ht.2.trans_lt hθs_min⟩
  obtain ⟨_, hrp_Icc, hrm_Icc⟩ := contOn_disc_roots hb_Icc
  have hrp_nn : ∀ θ ∈ Ioo (-θs) θs, 0 ≤ polarRPlus k a θ := fun θ hθ ↦
    even_abs (polarRPlus_neg k a) θ ▸ (hpos_Icc |θ| ⟨abs_nonneg θ, (abs_lt.mpr hθ).le⟩).le
  have hopen := isOpen_polar_band (γ := γ) hk (hθs_min.le.trans (min_le_left _ _))
    (hrp_Icc.mono Ioo_subset_Icc_self) (hrm_Icc.mono Ioo_subset_Icc_self) hrp_nn hlt_all
  have hpre := isPreconnected_polar_band (γ := γ) hk (hθs_min.le.trans (min_le_left _ _))
    (hrp_Icc.mono Ioo_subset_Icc_self) (hrm_Icc.mono Ioo_subset_Icc_self) hrp_nn hlt_all
  have hquad_band : ∀ θ ∈ Ioo (-θs) θs, ∀ r : ℝ,
      0 < a * r ^ 2 + polarB k a θ * r + (a - 1) ↔
        polarRPlus k a θ < r ∧ r < polarRMinus k a θ := fun θ hθ r ↦ by
    rw [polar_quad_fac ha.ne (hD_even θ hθ).le r, mul_assoc]
    have hlt_θ := hlt_all θ hθ
    refine ⟨fun hp ↦ ?_, fun ⟨h1, h2⟩ ↦
      mul_pos_of_neg_of_neg ha (mul_neg_of_pos_of_neg (by linarith) (by linarith))⟩
    rcases mul_neg_iff.mp (by nlinarith : (r - polarRPlus k a θ) * (r - polarRMinus k a θ) < 0)
      with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact ⟨by linarith, by linarith⟩; linarith]
  have h0_mem : (0 : ℂ) ∈ S := by
    obtain ⟨hr1, hr2⟩ := (hquad_band 0 ⟨neg_lt_zero.mpr hθs.1, hθs.1⟩ 1).mp
      (polar_quad_at_0_1 hk a)
    exact ⟨zero_mem_domainF (by simp [hk.ne']) γ, by simpa [Complex.arg_one] using hθs.1,
      by simpa [Complex.arg_one] using hr1, by simpa [Complex.arg_one] using hr2⟩
  have hsub : S ⊆ omegaPosSet (k : WithTop ℝ) γ := by
    rw [omegaPosSet_def]; refine hopen.subset_interior_iff.mpr fun z ⟨hd, hθ, hr1, hr2⟩ ↦ ⟨hd, ?_⟩
    exact (hasPositiveF_coe_polar_iff hk ((hrp_nn _ (abs_lt.mp hθ)).trans_lt hr1)
      (hθ.trans hθs_min)).mpr ((hquad_band _ (abs_lt.mp hθ) _).mpr ⟨hr1, hr2⟩)
  obtain ⟨c, hc0, hcle⟩ := pos_lb_Icc hθs.1 (polarRPlus_neg k a)
    (hrp_Icc.mono (Icc_subset_Icc (neg_nonpos.mpr hθs.1.le) le_rfl)) hpos_Icc
  obtain ⟨hpos_cl, hneg_cl⟩ := neg_coe_notMem_closure (S := S) hk hc0
    fun _ ⟨_, hθ, hr1, _⟩ ↦ (hcle _ ⟨(abs_lt.mp hθ).1.le, (abs_lt.mp hθ).2.le⟩).trans hr1.le
  have hcl : closure S ∩ omegaPosSet (k : WithTop ℝ) γ ⊆ S := fun z ⟨hz_cl, hz_pos⟩ ↦ by
    obtain ⟨hd, hF⟩ := interior_subset hz_pos; have hr0 := hpos_cl z hz_cl
    have hle_θs := abs_arg_le_of_mem_closure (S := S) hk (hθs_min.le.trans (min_le_left _ _))
      (fun _ ⟨_, hθ, _, _⟩ ↦ hθ) hr0 hz_cl
    rw [hasPositiveF_coe_polar_iff hk hr0 (hle_θs.trans_lt hθs_min)] at hF
    have hlt_θs : |(1 + z / (k : ℂ)).arg| < θs := lt_of_le_of_ne hle_θs fun heq ↦ by
      have hDz0 : polarDisc k a (1 + z / (k : ℂ)).arg = 0 := by
        rw [← even_abs (polarDisc_neg k a), heq]; exact hDs0
      have hle0 : a * ‖1 + z / (k : ℂ)‖ ^ 2 + polarB k a (1 + z / (k : ℂ)).arg *
          ‖1 + z / (k : ℂ)‖ + (a - 1) ≤ 0 := by
        rw [show a * ‖1 + z / (k : ℂ)‖ ^ 2 + polarB k a (1 + z / (k : ℂ)).arg *
            ‖1 + z / (k : ℂ)‖ + (a - 1) = a * (‖1 + z / (k : ℂ)‖ + polarB k a
              (1 + z / (k : ℂ)).arg / (2 * a)) ^ 2 - polarDisc k a (1 + z / (k : ℂ)).arg /
              (4 * a) by rw [polarDisc_def]; field_simp [ha.ne]; ring, hDz0, zero_div, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)
      dsimp only [a] at hle0; linarith
    obtain ⟨hr1, hr2⟩ := (hquad_band _ (abs_lt.mp hlt_θs) _).mp hF
    exact ⟨hd, hlt_θs, hr1, hr2⟩
  exact ⟨omegaDomain_eq_of_isPreconnected_clopen h0_mem hpre hopen hsub hcl, hneg_cl,
    hrp_Icc, hrm_Icc⟩

/-- Explicit shifted-polar radial-band formula for $\Omega_{\kappa,\gamma}$ when $\kappa > 0$,
$\kappa \neq 1$, and $\gamma < 0$. -/
theorem omegaDomain_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    omegaDomain (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        |(1 + z / (k : ℂ)).arg| < omegaThetaStarNeg k (γ * k) ∧
        polarRPlus k (γ * k) (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖ ∧
        ‖1 + z / (k : ℂ)‖ < polarRMinus k (γ * k) (1 + z / (k : ℂ)).arg} :=
  (omegaDomain_coe_of_neg_aux hk hk1 hγ).1

/-- Boundedness of $\Omega_{\kappa,\gamma}$ for $\kappa > 0$, $\kappa \neq 1$, $\gamma < 0$. -/
theorem isBounded_omegaDomain_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    Bornology.IsBounded (omegaDomain (k : WithTop ℝ) γ) := by
  obtain ⟨hΩ, _, _, hrm_Icc⟩ := omegaDomain_coe_of_neg_aux hk hk1 hγ
  obtain ⟨hθs, _, _, _, _, _⟩ := omegaThetaStarNeg_spec hk hk1 (mul_neg_of_neg_of_pos hγ hk)
  obtain ⟨θ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith [hθs.1])) hrm_Icc
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨k * (polarRMinus k (γ * k) θ₀ + 1), fun z hz ↦ ?_⟩
  rw [hΩ] at hz; obtain ⟨_, hθ, _, hr2⟩ := hz
  have hrm_le : polarRMinus k (γ * k) (1 + z / (k : ℂ)).arg ≤ polarRMinus k (γ * k) θ₀ :=
    hmax ⟨(abs_lt.mp hθ).1.le, (abs_lt.mp hθ).2.le⟩
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [Metric.mem_closedBall, dist_zero_right,
    show z = (k : ℂ) * ((1 + z / (k : ℂ)) - 1) by field_simp [hkC]; ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hk.le]
  nlinarith [show ‖(1 + z / (k : ℂ)) - 1‖ ≤ ‖1 + z / (k : ℂ)‖ + 1 by
    simpa using norm_sub_le (1 + z / (k : ℂ)) 1]

/-- Frontier and closure properties for $\gamma < 0$: $\alpha_1, \alpha_2 \in
\partial\Omega_{\kappa,\gamma}$, $-1/\gamma \in \overline{\Omega_{\kappa,\gamma}}$, and
$-\kappa \notin \overline{\Omega_{\kappa,\gamma}}$. -/
theorem omegaDomain_coe_of_neg_frontier {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    quadAlpha1 (k : WithTop ℝ) γ ∈ frontier (omegaDomain (k : WithTop ℝ) γ) ∧
      quadAlpha2 (k : WithTop ℝ) γ ∈ frontier (omegaDomain (k : WithTop ℝ) γ) ∧
      (-1 / (γ : ℂ)) ∈ closure (omegaDomain (k : WithTop ℝ) γ) ∧
      (-(k : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) := by
  set a := γ * k; have ha : a < 0 := mul_neg_of_neg_of_pos hγ hk
  set θs := omegaThetaStarNeg k a
  obtain ⟨hΩ, hneg_not, hrp_Icc, hrm_Icc⟩ := omegaDomain_coe_of_neg_aux hk hk1 hγ
  obtain ⟨hθs, _, _, hIco, hIoo, _⟩ := omegaThetaStarNeg_spec hk hk1 ha
  obtain ⟨hD0, hrp0⟩ := hIco 0 ⟨le_rfl, hθs.1⟩
  have hlt0 := polarRPlus_lt_RMinus ha hD0
  obtain ⟨ha1_eq, ha2_eq⟩ := quadAlpha_of_real_roots hγ.ne
    (polarDisc_zero_eq_quadDisc hk.ne' γ ▸ hD0.le)
    (by nlinarith : k * (polarRPlus k a 0 - 1) ≤ k * (polarRMinus k a 0 - 1))
    (quadPoly_fac_polar0 hk hγ.ne hD0.le)
  have hθs_pi : θs < Real.pi :=
    (hθs.2.trans (pi_div_add1_lt_min hk)).trans_le (min_le_left _ _)
  have hband_cl : ∀ w : ℝ → ℝ, ContinuousAt w 0 →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), polarRPlus k a t < w t ∧ w t < polarRMinus k a t) →
      ((k * (w 0 - 1) : ℝ) : ℂ) ∈ closure (omegaDomain (k : WithTop ℝ) γ) := fun w hwc hwe ↦ by
    refine mem_closure_polar (k := k) (l := 𝓝[>] (0 : ℝ)) (w := w) (r₀ := w 0) (θ₀ := 0)
      (hwc.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_id.mono_left nhdsWithin_le_nhds)
      (by simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]; push_cast; ring) ?_
    filter_upwards [Ioo_mem_nhdsGT hθs.1, hwe] with t ht ⟨hw1, hw2⟩
    have ht_pi : t ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos, ht.1], ht.2.trans hθs_pi⟩
    have hwt : 0 < w t := (hIoo t ht).1.trans hw1
    obtain ⟨_, hnr, harg⟩ := shift_of_polar hk hwt ht_pi
    rw [hΩ]; exact ⟨mem_polar_domainF hk hwt ht_pi (Real.sin_pos_of_mem_Ioo ⟨ht.1, ht_pi.2⟩).ne',
      by rw [harg, abs_of_pos ht.1]; exact ht.2, by rw [harg, hnr]; exact hw1,
      by rw [harg, hnr]; exact hw2⟩
  have hrp_c0 := hrp_Icc.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr hθs.1) hθs.1)
  have hrm_c0 := hrm_Icc.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr hθs.1) hθs.1)
  have hconv_cl : ∀ s : ℝ → ℝ, ContinuousAt s 0 → (∀ᶠ t in 𝓝[>] 0, s t ∈ Ioo 0 1) →
      ((k * ((1 - s 0) * polarRPlus k a 0 + s 0 * polarRMinus k a 0 - 1) : ℝ) : ℂ) ∈
        closure (omegaDomain (k : WithTop ℝ) γ) := fun s hs hse ↦
    hband_cl (fun t ↦ (1 - s t) * polarRPlus k a t + s t * polarRMinus k a t)
      (((continuousAt_const.sub hs).mul hrp_c0).add (hs.mul hrm_c0)) <| by
        filter_upwards [Ioo_mem_nhdsGT hθs.1, hse] with t ht ⟨hs0, hs1⟩
        have := (hIoo t ht).2; exact ⟨by nlinarith, by nlinarith⟩
  have ha1_cl : quadAlpha1 (k : WithTop ℝ) γ ∈ closure (omegaDomain (k : WithTop ℝ) γ) := by
    simpa [ha1_eq] using hconv_cl id continuousAt_id (Ioo_mem_nhdsGT zero_lt_one)
  have ha2_cl : quadAlpha2 (k : WithTop ℝ) γ ∈ closure (omegaDomain (k : WithTop ℝ) γ) := by
    simpa [ha2_eq] using hconv_cl (fun t ↦ 1 - t) (continuousAt_const.sub continuousAt_id) <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hpole_cl : (-1 / (γ : ℂ)) ∈ closure (omegaDomain (k : WithTop ℝ) γ) := by
    set r₀ := (a - 1) / a; have hr₀_pos : 0 < r₀ := div_pos_of_neg_of_neg (by linarith) ha
    have hr₀_val : a * r₀ ^ 2 + polarB k a 0 * r₀ + (a - 1) = r₀ / k := by
      rw [polarB_zero]; dsimp [r₀]; field_simp [ha.ne, hk.ne']; ring
    have hp : 0 < a * (r₀ - polarRPlus k a 0) * (r₀ - polarRMinus k a 0) :=
      polar_quad_fac ha.ne hD0.le r₀ ▸ hr₀_val ▸ div_pos hr₀_pos hk
    have hr₀_in : polarRPlus k a 0 < r₀ ∧ r₀ < polarRMinus k a 0 := by
      rcases mul_neg_iff.mp (by nlinarith : (r₀ - polarRPlus k a 0) * (r₀ - polarRMinus k a 0) < 0)
        with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact ⟨by linarith, by linarith⟩; linarith]
    have heq_pole : ((k * (r₀ - 1) : ℝ) : ℂ) = -1 / (γ : ℂ) := by
      dsimp [r₀, a]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hγ.ne, Complex.ofReal_ne_zero.mpr hk.ne']; ring
    exact heq_pole ▸ hband_cl (fun _ ↦ r₀) continuousAt_const
      (nhdsWithin_le_nhds ((hrp_c0.eventually (gt_mem_nhds hr₀_in.1)).and
        (hrm_c0.eventually (lt_mem_nhds hr₀_in.2))))
  have hnot_root : ∀ r > 0, (r = polarRPlus k a 0 ∨ r = polarRMinus k a 0) →
      ((k * (r - 1) : ℝ) : ℂ) ∉ omegaDomain (k : WithTop ℝ) γ := fun r hr hroot hmem ↦ by
    rw [hΩ] at hmem; obtain ⟨_, _, hr1, hr2⟩ := hmem
    have hw : 1 + ((k * (r - 1) : ℝ) : ℂ) / (k : ℂ) = (r : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk.ne']; ring
    rw [hw, Complex.arg_ofReal_of_nonneg hr.le, Complex.norm_real, Real.norm_of_nonneg hr.le]
      at hr1 hr2
    rcases hroot with rfl | rfl <;> [exact lt_irrefl _ hr1; exact lt_irrefl _ hr2]
  rw [← hΩ] at hneg_not; rw [(isOpen_omegaDomain (k : WithTop ℝ) γ).frontier_eq]
  exact ⟨⟨ha1_cl, ha1_eq ▸ hnot_root _ hrp0 (Or.inl rfl)⟩,
    ⟨ha2_cl, ha2_eq ▸ hnot_root _ (hrp0.trans hlt0) (Or.inr rfl)⟩, hpole_cl, hneg_not⟩

/-- Concrete counterexample at $\kappa = 2$, $\gamma = -1$ ($a = -2 < 0$): at any angle
$\theta \in (0, \theta_*)$, one has $0 < r_+(2, -2, \theta) < r_-(2, -2, \theta)$, so the reversed
interval $\{r \mid r_-(2, -2, \theta) < r < r_+(2, -2, \theta)\}$ is empty. -/
theorem prop_Omega_case1_order_counterexample :
    ∃ θ ∈ Ioo 0 (omegaThetaStarNeg 2 (-2)),
      0 < polarRPlus 2 (-2) θ ∧ polarRPlus 2 (-2) θ < polarRMinus 2 (-2) θ ∧
        {r : ℝ | polarRMinus 2 (-2) θ < r ∧ r < polarRPlus 2 (-2) θ} = ∅ := by
  obtain ⟨hθs, _, _, _, hIoo, _⟩ :=
    omegaThetaStarNeg_spec (k := 2) (a := -2) (by norm_num) (by norm_num) (by norm_num)
  have hθ : omegaThetaStarNeg 2 (-2) / 2 ∈ Ioo 0 (omegaThetaStarNeg 2 (-2)) :=
    ⟨half_pos hθs.1, half_lt_self hθs.1⟩
  obtain ⟨hpos, hlt⟩ := hIoo _ hθ
  exact ⟨_, hθ, hpos, hlt, eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ by linarith⟩

/-! ### Case (2): Zero Coupling (`γ = 0`, `a = 0`) -/

/-- For $\kappa > 0$, $r_0(\theta) > 0$ on $(-\pi/(\kappa + 1), \pi/(\kappa + 1))$. -/
theorem polarRZero_pos_of_abs_lt {k θ : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Ioo (-Real.pi / (k + 1)) (Real.pi / (k + 1))) : 0 < polarRZero k θ := by
  have hk1 : 0 < k + 1 := by linarith
  rcases eq_or_ne θ 0 with rfl | hne; · rw [polarRZero_zero]; positivity
  have hpos : ∀ t ∈ Ioo 0 (Real.pi / (k + 1)), 0 < polarRZero k t := fun t ht ↦ by
    rw [polarRZero_of_ne_zero ht.1.ne']
    exact div_pos (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk ht.1, mul_comm t k ▸ (lt_div_iff₀ hk).mp
      (ht.2.trans ((pi_div_add1_lt_min hk).trans_le (min_le_right _ _)))⟩)
      (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk1 ht.1, mul_comm t (k + 1) ▸ (lt_div_iff₀ hk1).mp ht.2⟩)
  exact (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ polarRZero_neg k θ ▸
      hpos (-θ) ⟨neg_pos.mpr hlt, by rw [mem_Ioo, neg_div] at hθ; linarith⟩)
    (fun hgt ↦ hpos θ ⟨hgt, hθ.2⟩)

private lemma omegaDomain_coe_zero_aux {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    let S := {z ∈ domainF (k : WithTop ℝ) 0 |
      |(1 + z / (k : ℂ)).arg| < Real.pi / (k + 1) ∧
        polarRZero k (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖}
    omegaDomain (k : WithTop ℝ) 0 = S ∧
      ((k * (polarRZero k 0 - 1) : ℝ) : ℂ) ∈ frontier S ∧ -(k : ℂ) ∉ closure S := by
  set θ₁ := Real.pi / (k + 1); have hk1_pos : 0 < k + 1 := by linarith
  have hθ₁_pos : 0 < θ₁ := div_pos Real.pi_pos hk1_pos; have hθ₁_min := pi_div_add1_lt_min hk
  have hprod : ∀ θ ∈ Ioo (-θ₁) θ₁, polarB k 0 θ * polarRZero k θ = 1 := fun θ hθ ↦ by
    rcases eq_or_ne θ 0 with rfl | hne
    · rw [polarB_zero, polarRZero_zero]; field_simp [hk.ne', hk1_pos.ne']; ring
    · have habs : |θ| < θ₁ := abs_lt.mpr hθ
      have hsn : ∀ c > 0, c * |θ| < Real.pi → Real.sin (c * θ) ≠ 0 := fun c hc hlt ↦ by
        have hac : |c * θ| < Real.pi := by rwa [abs_mul, abs_of_pos hc]
        exact (lt_or_gt_of_ne hne).elim
          (fun h ↦ (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hc h)
            (abs_lt.mp hac).1).ne)
          (fun h ↦ (Real.sin_pos_of_mem_Ioo ⟨mul_pos hc h, (abs_lt.mp hac).2⟩).ne')
      have hsk := hsn k hk (mul_comm |θ| k ▸ (lt_div_iff₀ hk).mp
        ((habs.trans hθ₁_min).trans_le (min_le_right _ _)))
      have hsk1 := hsn (k + 1) hk1_pos (mul_comm |θ| (k + 1) ▸ (lt_div_iff₀ hk1_pos).mp habs)
      rw [polarB_eq_sin_add hsk, polarRZero_of_ne_zero hne]; field_simp [hsk, hsk1]; ring
  have hb_Ioo : ContinuousOn (polarB k 0) (Ioo (-θ₁) θ₁) :=
    (continuousOn_polarB_Ioo hk).mono fun t ht ↦ ⟨by linarith [ht.1, hθ₁_min], ht.2.trans hθ₁_min⟩
  have hr0_cont : ContinuousOn (polarRZero k) (Ioo (-θ₁) θ₁) :=
    (hb_Ioo.inv₀ fun θ hθ h0 ↦ by
      have := hprod θ hθ; rw [h0, zero_mul] at this; norm_num at this).congr
      fun θ hθ ↦ eq_inv_of_mul_eq_one_right (hprod θ hθ)
  have hr0_pos : ∀ θ ∈ Ioo (-θ₁) θ₁, 0 < polarRZero k θ := fun θ hθ ↦
    polarRZero_pos_of_abs_lt hk ⟨by simpa [θ₁, neg_div] using hθ.1, hθ.2⟩
  have hr0_top := (tendsto_polar_asymptote_zero hk hk1).1
  refine omegaDomain_epigraph hk hθ₁_pos hθ₁_min.le hr0_cont hr0_pos
    (by rw [polarRZero_zero]; exact (div_lt_one hk1_pos).mpr (by linarith)) (fun θ hθ r _ ↦ ?_)
    (pos_lb_atTop hθ₁_pos (polarRZero_neg k) hr0_cont hr0_pos hr0_top)
    (fun z hz _ hr ↦ abs_arg_lt_epigraph hk (hθ₁_min.trans_le (min_le_left _ _))
      (polarRZero_neg k) hr0_top hr hz)
  have hr_pos := hr0_pos θ hθ
  have hb_eq : polarB k 0 θ = 1 / polarRZero k θ := by
    field_simp [hr_pos.ne']; linarith [hprod θ hθ]
  rw [zero_mul, zero_mul, hb_eq, zero_sub, zero_add, one_div_mul_eq_div]
  exact ⟨fun h ↦ (one_lt_div hr_pos).mp (by linarith),
    fun h ↦ by linarith [(one_lt_div hr_pos).mpr h]⟩

/-- Shifted-polar epigraph description of $\Omega_{\kappa, 0}$ ($\kappa > 0$, $\kappa \neq 1$). -/
theorem omegaDomain_coe_zero {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    omegaDomain (k : WithTop ℝ) 0 =
      {z ∈ domainF (k : WithTop ℝ) 0 |
        |(1 + z / (k : ℂ)).arg| < Real.pi / (k + 1) ∧
        polarRZero k (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖} :=
  (omegaDomain_coe_zero_aux hk hk1).1

/-- Frontier and closure properties at $\gamma = 0$: $-\kappa/(\kappa + 1) \in
\partial\Omega_{\kappa, 0}$ and $-\kappa \notin \overline{\Omega_{\kappa, 0}}$. -/
theorem omegaDomain_coe_zero_frontier {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    ((-k / (k + 1) : ℝ) : ℂ) ∈ frontier (omegaDomain (k : WithTop ℝ) 0) ∧
      (-(k : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) 0) := by
  obtain ⟨hΩ, hfr, hneg⟩ := omegaDomain_coe_zero_aux hk hk1
  have heq : ((k * (polarRZero k 0 - 1) : ℝ) : ℂ) = ((-k / (k + 1) : ℝ) : ℂ) := by
    rw [polarRZero_zero]; congr 1; field_simp [show k + 1 ≠ 0 by linarith]; ring
  rw [hΩ]; exact ⟨heq ▸ hfr, hneg⟩

/-! ### Case (3): Intermediate Positive Coupling (`0 < γ * k < 1`) -/

private lemma polarDisc_roots_Ioo {k a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (θ : ℝ) :
    0 < polarDisc k a θ ∧ polarRMinus k a θ < 0 ∧ 0 < polarRPlus k a θ := by
  have hD : 0 < polarDisc k a θ := by rw [polarDisc_def]; nlinarith [sq_nonneg (polarB k a θ)]
  have hsq : |polarB k a θ| < Real.sqrt (polarDisc k a θ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [polarDisc_def]; nlinarith)
  exact ⟨hD,
    by rw [polarRMinus_def]
       exact div_neg_of_neg_of_pos (by linarith [neg_le_abs (polarB k a θ)]) (by linarith),
    by rw [polarRPlus_def]
       exact div_pos (by linarith [le_abs_self (polarB k a θ)]) (by linarith)⟩

/-- For $a \in (0, 1)$, $D(\theta) > 0$ and $r_-(\theta) < 0 < r_+(\theta)$ for all
$\kappa, \theta \in \mathbb{R}$. -/
theorem polarDisc_and_roots_of_mem_Ioo {k a θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < polarDisc k a θ ∧ polarRMinus k a θ < 0 ∧ 0 < polarRPlus k a θ :=
  polarDisc_roots_Ioo ha0 ha1 θ

private lemma omegaDomain_coe_of_mul_mem_Ioo_aux {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1)
    (ha0 : 0 < γ * k) (ha1 : γ * k < 1) :
    let Θ := min Real.pi (Real.pi / k)
    let S := {z ∈ domainF (k : WithTop ℝ) γ |
      |(1 + z / (k : ℂ)).arg| < Θ ∧ polarRPlus k (γ * k) (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖}
    omegaDomain (k : WithTop ℝ) γ = S ∧
      ((k * (polarRPlus k (γ * k) 0 - 1) : ℝ) : ℂ) ∈ frontier S ∧ -(k : ℂ) ∉ closure S := by
  set a := γ * k; set Θ := min Real.pi (Real.pi / k)
  have hΘ0 : 0 < Θ := lt_min Real.pi_pos (div_pos Real.pi_pos hk)
  obtain ⟨_, hrp_cont, _⟩ := contOn_disc_roots (a := a) (continuousOn_polarB_Ioo hk)
  have hrp_pos : ∀ θ ∈ Ioo (-Θ) Θ, 0 < polarRPlus k a θ := fun θ _ ↦
    (polarDisc_roots_Ioo ha0 ha1 θ).2.2
  have hiff : ∀ θ ∈ Ioo (-Θ) Θ, ∀ r > 0,
      0 < a * r ^ 2 + polarB k a θ * r + (a - 1) ↔ polarRPlus k a θ < r := fun θ _ r _ ↦ by
    obtain ⟨hD, hrm, _⟩ := polarDisc_roots_Ioo (k := k) ha0 ha1 θ
    rw [polar_quad_fac ha0.ne' hD.le r]; have hrm_pos : 0 < r - polarRMinus k a θ := by linarith
    exact ⟨fun hp ↦ sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_left hp hrm_pos.le) ha0.le),
      fun hlt ↦ mul_pos (mul_pos ha0 (sub_pos.mpr hlt)) hrm_pos⟩
  have hrp0_lt1 :=
    (hiff 0 ⟨neg_lt_zero.mpr hΘ0, hΘ0⟩ 1 zero_lt_one).mp (polar_quad_at_0_1 hk a)
  rcases lt_or_gt_of_ne hk1 with hk_lt1 | hk_gt1
  · have hΘ_eq : Θ = Real.pi := min_eq_left ((le_div_iff₀ hk).mpr (by nlinarith [Real.pi_pos]))
    obtain ⟨_, hrp_Icc, _⟩ := contOn_disc_roots (polarB_pi_of_lt_one hk hk_lt1 a).2
    obtain ⟨c, hc0, hcle⟩ := pos_lb_Icc hΘ0 (polarRPlus_neg k a)
      (hΘ_eq ▸ hrp_Icc) (fun θ _ ↦ (polarDisc_roots_Ioo ha0 ha1 θ).2.2)
    refine omegaDomain_epigraph hk hΘ0 le_rfl hrp_cont hrp_pos hrp0_lt1 hiff
      ⟨c, hc0, fun θ hθ ↦ hcle θ ⟨hθ.1.le, hθ.2.le⟩⟩ fun z _ hd _ ↦ ?_
    rw [domainF_of_not_int hk.ne' (not_int_01 hk hk_lt1) γ] at hd
    exact hΘ_eq ▸ abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hd.2)⟩
  · have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ hk).mpr (by nlinarith [Real.pi_pos])
    have hΘ_eq : Θ = Real.pi / k := min_eq_right hpi.le
    have htop : Tendsto (polarRPlus k a) (𝓝[<] Θ) atTop :=
      hΘ_eq ▸ (tendsto_polar_asymptote_pos hk_gt1 ha0).1
    exact omegaDomain_epigraph hk hΘ0 le_rfl hrp_cont hrp_pos hrp0_lt1 hiff
      (pos_lb_atTop hΘ0 (polarRPlus_neg k a) hrp_cont hrp_pos htop)
      fun z hz _ hr ↦ abs_arg_lt_epigraph hk (hΘ_eq ▸ hpi) (polarRPlus_neg k a) htop hr hz

/-- Shifted-polar epigraph description of $\Omega_{\kappa,\gamma}$ when $\kappa > 0$,
$\kappa \neq 1$, and $0 < \gamma\kappa < 1$. -/
theorem omegaDomain_coe_of_mul_mem_Ioo {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (ha0 : 0 < γ * k)
    (ha1 : γ * k < 1) :
    omegaDomain (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        |(1 + z / (k : ℂ)).arg| < min Real.pi (Real.pi / k) ∧
        polarRPlus k (γ * k) (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖} :=
  (omegaDomain_coe_of_mul_mem_Ioo_aux hk hk1 ha0 ha1).1

private lemma quadAlpha_of_mul_mem_Ioo {k γ : ℝ} (hk : 0 < k) (ha0 : 0 < γ * k)
    (ha1 : γ * k < 1) :
    quadAlpha1 (k : WithTop ℝ) γ = ((k * (polarRMinus k (γ * k) 0 - 1) : ℝ) : ℂ) ∧
      quadAlpha2 (k : WithTop ℝ) γ = ((k * (polarRPlus k (γ * k) 0 - 1) : ℝ) : ℂ) := by
  have hγ : 0 < γ := pos_of_mul_pos_left ha0 hk.le
  obtain ⟨hD0, _, _⟩ := polarDisc_roots_Ioo (k := k) ha0 ha1 0
  refine quadAlpha_of_real_roots hγ.ne' (polarDisc_zero_eq_quadDisc hk.ne' γ ▸ hD0.le)
    (by nlinarith : k * (polarRMinus k (γ * k) 0 - 1) ≤ k * (polarRPlus k (γ * k) 0 - 1))
    fun z ↦ by rw [quadPoly_fac_polar0 hk hγ.ne' hD0.le z]; ring

/-- Uniform frontier and closure properties for $0 < \gamma\kappa < 1$:
$\alpha_2 \in \partial\Omega_{\kappa,\gamma}$ and
$-\kappa \notin \overline{\Omega_{\kappa,\gamma}}$. -/
theorem omegaDomain_coe_of_mul_mem_Ioo_frontier {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1)
    (ha0 : 0 < γ * k) (ha1 : γ * k < 1) :
    quadAlpha2 (k : WithTop ℝ) γ ∈ frontier (omegaDomain (k : WithTop ℝ) γ) ∧
      (-(k : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) := by
  obtain ⟨hΩ, hfr, hneg⟩ := omegaDomain_coe_of_mul_mem_Ioo_aux hk hk1 ha0 ha1
  rw [hΩ, (quadAlpha_of_mul_mem_Ioo hk ha0 ha1).2]; exact ⟨hfr, hneg⟩

/-- For $\kappa > 1$ and $0 < \gamma\kappa < 1$, neither $\alpha_1$ nor $-1/\gamma$ belongs to
$\overline{\Omega_{\kappa,\gamma}}$. -/
theorem omegaDomain_coe_of_mul_mem_Ioo_closure_gt_one {k γ : ℝ} (hk1 : 1 < k) (ha0 : 0 < γ * k)
    (ha1 : γ * k < 1) :
    quadAlpha1 (k : WithTop ℝ) γ ∉ closure (omegaDomain (k : WithTop ℝ) γ) ∧
      (-1 / (γ : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) := by
  have hk : 0 < k := by linarith
  have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ hk).mpr (by nlinarith [Real.pi_pos])
  have hΘ_eq : min Real.pi (Real.pi / k) = Real.pi / k := min_eq_right hpi.le
  have hΩ := omegaDomain_coe_of_mul_mem_Ioo hk hk1.ne' ha0 ha1
  have hnot_cl : ∀ z : ℂ, (1 + z / (k : ℂ)).im = 0 → (1 + z / (k : ℂ)).re < 0 →
      z ∉ closure (omegaDomain (k : WithTop ℝ) γ) := fun z him hre hcl ↦ by
    have hne : 1 + z / (k : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre; linarith
    have hle := abs_arg_le_of_mem_closure hk hpi.le
      (fun u hu ↦ by rw [hΩ] at hu; exact hΘ_eq ▸ hu.2.1) (norm_pos_iff.mpr hne) hcl
    rw [Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩, abs_of_pos Real.pi_pos] at hle; linarith
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hw1 : 1 + quadAlpha1 (k : WithTop ℝ) γ / (k : ℂ) = (polarRMinus k (γ * k) 0 : ℂ) := by
    rw [(quadAlpha_of_mul_mem_Ioo hk ha0 ha1).1]; push_cast; field_simp [hkC]; ring
  have hwp : 1 + (-1 / (γ : ℂ)) / (k : ℂ) = (((γ * k - 1) / (γ * k) : ℝ) : ℂ) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr (pos_of_mul_pos_left ha0 hk.le).ne', hkC]
    ring
  exact ⟨hnot_cl _ (by rw [hw1]; exact Complex.ofReal_im _)
      (by rw [hw1, Complex.ofReal_re]; exact (polarDisc_roots_Ioo ha0 ha1 0).2.1),
    hnot_cl _ (by rw [hwp]; exact Complex.ofReal_im _)
      (by rw [hwp, Complex.ofReal_re]; exact div_neg_of_neg_of_pos (by linarith) ha0)⟩

/-- For $0 < \kappa < 1$ and $0 < \gamma\kappa < 1$, both $-1/\gamma$ and $\alpha_1$ belong to
$\overline{\Omega_{\kappa,\gamma}}$. -/
theorem omegaDomain_coe_of_mul_mem_Ioo_closure_lt_one {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (ha0 : 0 < γ * k) (ha1 : γ * k < 1) :
    (-1 / (γ : ℂ)) ∈ closure (omegaDomain (k : WithTop ℝ) γ) ∧
      quadAlpha1 (k : WithTop ℝ) γ ∈ closure (omegaDomain (k : WithTop ℝ) γ) := by
  set a := γ * k; have hγ : 0 < γ := pos_of_mul_pos_left ha0 hk0.le
  have hΘ_eq : min Real.pi (Real.pi / k) = Real.pi :=
    min_eq_left ((le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos]))
  have hΩ := omegaDomain_coe_of_mul_mem_Ioo hk0 hk1.ne ha0 ha1
  obtain ⟨hb_pi, hb_Icc⟩ := polarB_pi_of_lt_one hk0 hk1 a
  obtain ⟨_, hrp_Icc, _⟩ := contOn_disc_roots hb_Icc
  have hrp_pi : polarRPlus k a Real.pi = (1 - a) / a := by
    rw [polarRPlus_def, hb_pi, show polarDisc k a Real.pi = 1 by rw [polarDisc_def, hb_pi]; ring,
      Real.sqrt_one]; field_simp [ha0.ne']; ring
  have hcl_ray : ∀ w : ℝ → ℝ, Tendsto w (𝓝[<] Real.pi) (𝓝 (w Real.pi)) →
      (∀ᶠ θ in 𝓝[<] Real.pi, polarRPlus k a θ < w θ) →
      ((k * (-w Real.pi - 1) : ℝ) : ℂ) ∈ closure (omegaDomain (k : WithTop ℝ) γ) :=
    fun w hw_tend hw_ev ↦ by
      refine mem_closure_polar (k := k) (l := 𝓝[<] Real.pi) (w := w) (r₀ := w Real.pi)
        (θ₀ := Real.pi) hw_tend (tendsto_id.mono_left nhdsWithin_le_nhds)
        (by rw [Complex.exp_pi_mul_I]; push_cast; ring) ?_
      filter_upwards [Ioo_mem_nhdsLT Real.pi_pos, hw_ev] with θ hθ hw_gt
      have hw_pos : 0 < w θ := (polarDisc_roots_Ioo ha0 ha1 θ).2.2.trans hw_gt
      have hθ_pi : θ ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      obtain ⟨_, hnr, harg⟩ := shift_of_polar hk0 hw_pos hθ_pi
      rw [hΩ]; exact ⟨mem_polar_domainF hk0 hw_pos hθ_pi (Real.sin_pos_of_mem_Ioo hθ).ne',
        by rw [harg, hΘ_eq, abs_of_pos hθ.1]; exact hθ.2, by rw [harg, hnr]; exact hw_gt⟩
  have hrp_tend : Tendsto (polarRPlus k a) (𝓝[<] Real.pi) (𝓝 (polarRPlus k a Real.pi)) :=
    (hrp_Icc.continuousWithinAt ⟨Real.pi_pos.le, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT Real.pi_pos))
  have hpole_cl : (-1 / (γ : ℂ)) ∈ closure (omegaDomain (k : WithTop ℝ) γ) := by
    let w : ℝ → ℝ := fun θ ↦ polarRPlus k a θ + (Real.pi - θ)
    have heq : ((k * (-w Real.pi - 1) : ℝ) : ℂ) = -1 / (γ : ℂ) := by
      dsimp [w]; rw [sub_self, add_zero, hrp_pi]; dsimp [a]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hγ.ne', Complex.ofReal_ne_zero.mpr hk0.ne']; ring
    refine heq ▸ hcl_ray w (hrp_tend.add (((continuous_const.sub continuous_id).tendsto
      Real.pi).mono_left nhdsWithin_le_nhds)) ?_
    filter_upwards [self_mem_nhdsWithin] with θ (hθ : θ < Real.pi); dsimp [w]; linarith
  obtain ⟨hD0, hrm0, _⟩ := polarDisc_roots_Ioo (k := k) ha0 ha1 0
  have hp : 0 < a * (1 - polarRPlus k a 0) * (1 - polarRMinus k a 0) :=
    polar_quad_fac ha0.ne' hD0.le 1 ▸ polar_quad_at_0_1 hk0 a
  have hrp0_lt1 : polarRPlus k a 0 < 1 := sub_pos.mp
    (pos_of_mul_pos_right (pos_of_mul_pos_left hp (by linarith)) ha0.le)
  have hprod : a * polarRPlus k a 0 * (-polarRMinus k a 0) = 1 - a := by
    linarith [polar_quad_fac ha0.ne' hD0.le 0]
  have hpi_lt_rm : polarRPlus k a Real.pi < -polarRMinus k a 0 := by
    rw [hrp_pi, div_lt_iff₀ ha0]; have hrm_pos : 0 < -polarRMinus k a 0 := by linarith
    nlinarith [mul_lt_mul_of_pos_right hrp0_lt1 (mul_pos ha0 hrm_pos)]
  have heq_a1 : ((k * (-(-polarRMinus k a 0) - 1) : ℝ) : ℂ) = quadAlpha1 (k : WithTop ℝ) γ := by
    rw [(quadAlpha_of_mul_mem_Ioo hk0 ha0 ha1).1]; push_cast; ring
  exact ⟨hpole_cl, heq_a1 ▸ hcl_ray (fun _ ↦ -polarRMinus k a 0) tendsto_const_nhds
    (hrp_tend.eventually (gt_mem_nhds hpi_lt_rm))⟩

/-- Concrete counterexample at $\kappa = 1/2$, $\gamma = 1$ ($a = 1/2 \in (0, 1)$): both
$-1/\gamma = -1$ and $\alpha_1$ belong to $\overline{\Omega_{1/2, 1}}$. -/
theorem prop_Omega_case3_closure_lt_one_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 * (1 / 2) ∧ (1 : ℝ) * (1 / 2) < 1 ∧
      (-1 / ((1 : ℝ) : ℂ)) ∈ closure (omegaDomain ((1 / 2 : ℝ) : WithTop ℝ) 1) ∧
      quadAlpha1 ((1 / 2 : ℝ) : WithTop ℝ) 1 ∈
        closure (omegaDomain ((1 / 2 : ℝ) : WithTop ℝ) 1) := by
  have hcl := omegaDomain_coe_of_mul_mem_Ioo_closure_lt_one (k := 1 / 2) (γ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hcl.1, hcl.2⟩

/-! ### Case (4): Critical Unit Coupling (`a = γ * k = 1`, `k ≠ 1`) -/

private lemma polarB_one_eq {k θ : ℝ} (hθ : θ ≠ 0) (hsin : Real.sin (k * θ) ≠ 0) :
    polarB k 1 θ = Real.sin ((1 - k) * θ) / Real.sin (k * θ) := by
  rw [polarB_of_ne_zero hθ, show (1 - k) * θ = θ - k * θ by ring, Real.sin_sub]
  field_simp [hsin]; ring

private lemma polarRoots_one (k θ : ℝ) :
    polarRPlus k 1 θ = (-polarB k 1 θ + |polarB k 1 θ|) / 2 ∧
      polarRMinus k 1 θ = (-polarB k 1 θ - |polarB k 1 θ|) / 2 := by
  have hsq : Real.sqrt (polarDisc k 1 θ) = |polarB k 1 θ| := by
    rw [polarDisc_def, sub_self, mul_zero, sub_zero, Real.sqrt_sq_eq_abs]
  exact ⟨by rw [polarRPlus_def, hsq]; ring, by rw [polarRMinus_def, hsq]; ring⟩

private lemma quadPoly_fac_mul_eq_one {k γ : ℝ} (hk : k ≠ 0) (hγk : γ * k = 1) :
    quadDisc (k : WithTop ℝ) γ = (1 - 1 / k) ^ 2 ∧
      ∀ z : ℂ, quadPoly (k : WithTop ℝ) γ z = (γ : ℂ) * (z - (-1 : ℂ)) * (z - (-(k : ℂ))) := by
  have hγ : γ = 1 / k := by field_simp [hk]; linarith
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  exact ⟨by rw [quadDisc_coe, hγ]; field_simp [hk]; ring,
    fun z ↦ by rw [quadPoly_coe, hγ]; push_cast; field_simp [hkC]; ring⟩

/-- For $0 < \kappa < 1$ and $a = 1$, $b(\theta) > 0$, $r_+(\theta) = 0$, and
$r_-(\theta) = -b(\theta) < 0$ on $(0, \pi)$. -/
theorem polarB_and_roots_eq_one_lt_one {k θ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < polarB k 1 θ ∧ polarRPlus k 1 θ = 0 ∧ polarRMinus k 1 θ = -polarB k 1 θ ∧
      polarRMinus k 1 θ < 0 := by
  have hs_k := Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hθ.1, by nlinarith [hθ.1, hθ.2]⟩
  have hs_1k := Real.sin_pos_of_mem_Ioo
    ⟨mul_pos (by linarith : 0 < 1 - k) hθ.1, by nlinarith [hθ.1, hθ.2]⟩
  have hb : 0 < polarB k 1 θ := polarB_one_eq hθ.1.ne' hs_k.ne' ▸ div_pos hs_1k hs_k
  obtain ⟨hrp, hrm⟩ := polarRoots_one k θ; rw [abs_of_pos hb] at hrp hrm
  exact ⟨hb, by linarith, by linarith, by linarith⟩

/-- When $0 < \kappa < 1$ and $\gamma\kappa = 1$, $\Omega_{\kappa,\gamma} =
\mathcal{D}(f_{\kappa,\gamma})$. -/
theorem omegaDomain_coe_of_mul_eq_one_lt_one {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hγk : γ * k = 1) : omegaDomain (k : WithTop ℝ) γ = domainF (k : WithTop ℝ) γ := by
  have hdom_slit : ∀ z ∈ domainF (k : WithTop ℝ) γ,
      0 < ‖1 + z / (k : ℂ)‖ ∧ |(1 + z / (k : ℂ)).arg| < Real.pi := fun z hz ↦ by
    rw [domainF_of_not_int hk0.ne' (not_int_01 hk0 hk1) γ] at hz
    exact ⟨norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz.2), abs_lt.mpr ⟨Complex.neg_pi_lt_arg _,
      lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hz.2)⟩⟩
  have hdom_eq : domainF (k : WithTop ℝ) γ = {z ∈ domainF (k : WithTop ℝ) γ |
      |(1 + z / (k : ℂ)).arg| < Real.pi ∧
        (fun _ : ℝ ↦ (0 : ℝ)) (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖} := by
    ext z; exact ⟨fun hz ↦ ⟨hz, (hdom_slit z hz).2, (hdom_slit z hz).1⟩, fun hz ↦ hz.1⟩
  have hpre : IsPreconnected (domainF (k : WithTop ℝ) γ) :=
    hdom_eq ▸ isPreconnected_polar_epigraph hk0 le_rfl continuousOn_const fun _ _ ↦ le_rfl
  have hb_pos : ∀ θ ∈ Ioo (-Real.pi) Real.pi, 0 < polarB k 1 θ := fun θ hθ ↦ by
    rcases eq_or_ne θ 0 with rfl | hne
    · rw [polarB_zero]; field_simp [hk0.ne']; linarith
    · exact (lt_or_gt_of_ne hne).elim
        (fun hlt ↦ polarB_neg k 1 θ ▸
          (polarB_and_roots_eq_one_lt_one hk0 hk1 ⟨neg_pos.mpr hlt, by linarith [hθ.1]⟩).1)
        (fun hgt ↦ (polarB_and_roots_eq_one_lt_one hk0 hk1 ⟨hgt, hθ.2⟩).1)
  have hΘ_eq : min Real.pi (Real.pi / k) = Real.pi :=
    min_eq_left ((le_div_iff₀ hk0).mpr (by nlinarith [Real.pi_pos]))
  have hsub : domainF (k : WithTop ℝ) γ ⊆ omegaPosSet (k : WithTop ℝ) γ := by
    rw [omegaPosSet_def]
    refine (isOpen_domainF _ _).subset_interior_iff.mpr fun z hz ↦ ⟨hz, ?_⟩
    obtain ⟨hr, hθ⟩ := hdom_slit z hz
    rw [hasPositiveF_coe_polar_iff hk0 hr (hΘ_eq.symm ▸ hθ), hγk]
    nlinarith [hb_pos _ (abs_lt.mp hθ)]
  exact Subset.antisymm (omegaDomain_subset_domainF _ _)
    (hpre.subset_connectedComponentIn (zero_mem_domainF (by simp [hk0.ne']) γ) hsub)

/-- Frontier identities for $0 < \kappa < 1$ and $\gamma\kappa = 1$: $\alpha_1 = -1$ and
$\alpha_2 = -\kappa = -1/\gamma$ both lie in $\partial\Omega_{\kappa,\gamma}$. -/
theorem omegaDomain_coe_of_mul_eq_one_lt_one_frontier {k γ : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hγk : γ * k = 1) :
    quadAlpha1 (k : WithTop ℝ) γ = -1 ∧ quadAlpha2 (k : WithTop ℝ) γ = -(k : ℂ) ∧
      quadAlpha2 (k : WithTop ℝ) γ = -1 / (γ : ℂ) ∧
      quadAlpha1 (k : WithTop ℝ) γ ∈ frontier (omegaDomain (k : WithTop ℝ) γ) ∧
      quadAlpha2 (k : WithTop ℝ) γ ∈ frontier (omegaDomain (k : WithTop ℝ) γ) := by
  have hγ : 0 < γ := pos_of_mul_pos_left (hγk.symm ▸ zero_lt_one) hk0.le
  obtain ⟨hΔ_eq, hfac⟩ := quadPoly_fac_mul_eq_one hk0.ne' hγk
  obtain ⟨ha1, ha2⟩ := quadAlpha_of_real_roots (x₁ := -1) (x₂ := -k) hγ.ne'
    (hΔ_eq ▸ sq_nonneg _) (by linarith) fun z ↦ by simpa using hfac z
  have ha1' : quadAlpha1 (k : WithTop ℝ) γ = -1 := by simpa using ha1
  have ha2' : quadAlpha2 (k : WithTop ℝ) γ = -(k : ℂ) := by simpa using ha2
  have hpole : -(k : ℂ) = -1 / (γ : ℂ) := by
    have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    have h1 : (γ : ℂ) * (k : ℂ) = 1 := by exact_mod_cast hγk
    field_simp [hγC]; linear_combination -h1
  have hdom := domainF_of_not_int hk0.ne' (not_int_01 hk0 hk1) γ
  have hslit_fr : ∀ x : ℝ, x ≤ -k → (x : ℂ) ∈ frontier (domainF (k : WithTop ℝ) γ) :=
    fun x hx ↦ by
      rw [(isOpen_domainF (k : WithTop ℝ) γ).frontier_eq]
      have hnot : (x : ℂ) ∉ domainF (k : WithTop ℝ) γ := by
        rw [hdom]; rintro ⟨_, hslit⟩
        have hw : 1 + (x : ℂ) / (k : ℂ) = ((1 + x / k : ℝ) : ℂ) := by push_cast; rfl
        rw [hw, Complex.mem_slitPlane_iff, Complex.ofReal_re, Complex.ofReal_im] at hslit
        rcases hslit with hre | him
        · linarith [(div_le_iff₀ hk0).mpr (by linarith : x ≤ -1 * k)]
        · exact him rfl
      have hlim : Tendsto (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦
          (x : ℂ) + (t : ℂ) * Complex.I).tendsto 0).mono_left nhdsWithin_le_nhds
      refine ⟨mem_closure_of_tendsto hlim ?_, hnot⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); rw [hdom]
      refine ⟨fun h0 ↦ ?_, Or.inr ?_⟩
      · have him : (1 + (γ : ℂ) * ((x : ℂ) + (t : ℂ) * Complex.I)).im = γ * t := by simp
        rw [h0, Complex.zero_im] at him; nlinarith
      · have him : (1 + ((x : ℂ) + (t : ℂ) * Complex.I) / (k : ℂ)).im = t / k := by
          simp [Complex.div_ofReal_im]
        exact him ▸ (div_pos ht hk0).ne'
  rw [omegaDomain_coe_of_mul_eq_one_lt_one hk0 hk1 hγk]
  exact ⟨ha1', ha2', ha2'.trans hpole, ha1' ▸ by simpa using hslit_fr (-1) (by linarith),
    ha2' ▸ by simpa using hslit_fr (-k) le_rfl⟩

/-- For $\kappa > 1$ and $a = 1$, $b(\theta) < 0$, $r_+(\theta) = -b(\theta) > 0$, and
$r_-(\theta) = 0$ on $(0, \pi/\kappa)$. -/
theorem polarB_and_roots_eq_one_gt_one {k θ : ℝ} (hk : 1 < k) (hθ : θ ∈ Ioo 0 (Real.pi / k)) :
    polarB k 1 θ < 0 ∧ polarRPlus k 1 θ = -polarB k 1 θ ∧ 0 < polarRPlus k 1 θ ∧
      polarRMinus k 1 θ = 0 := by
  have hk0 : 0 < k := by linarith
  have hkθ : k * θ < Real.pi := mul_comm θ k ▸ (lt_div_iff₀ hk0).mp hθ.2
  have hs_k := Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hθ.1, hkθ⟩
  have hs_1k : Real.sin ((1 - k) * θ) < 0 := by
    rw [show (1 - k) * θ = -((k - 1) * θ) by ring, Real.sin_neg]
    exact neg_lt_zero.mpr (Real.sin_pos_of_mem_Ioo ⟨mul_pos (by linarith) hθ.1, by linarith [hθ.1]⟩)
  have hb : polarB k 1 θ < 0 := polarB_one_eq hθ.1.ne' hs_k.ne' ▸
    div_neg_of_neg_of_pos hs_1k hs_k
  obtain ⟨hrp, hrm⟩ := polarRoots_one k θ; rw [abs_of_neg hb] at hrp hrm
  exact ⟨hb, by linarith, by linarith, by linarith⟩

private lemma omegaDomain_coe_of_mul_eq_one_gt_one_aux {k γ : ℝ} (hk : 1 < k) (hγk : γ * k = 1) :
    let S := {z ∈ domainF (k : WithTop ℝ) γ |
      |(1 + z / (k : ℂ)).arg| < Real.pi / k ∧
        polarRPlus k 1 (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖}
    omegaDomain (k : WithTop ℝ) γ = S ∧
      ((k * (polarRPlus k 1 0 - 1) : ℝ) : ℂ) ∈ frontier S ∧ -(k : ℂ) ∉ closure S := by
  have hk0 : 0 < k := by linarith
  have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hΘ_eq : min Real.pi (Real.pi / k) = Real.pi / k := min_eq_right hpi.le
  set Θ := Real.pi / k; have hΘ0 : 0 < Θ := div_pos Real.pi_pos hk0
  obtain ⟨_, hrp_cont, _⟩ := contOn_disc_roots (a := 1) (hΘ_eq ▸ continuousOn_polarB_Ioo hk0)
  have hb_neg_eq : ∀ θ ∈ Ioo (-Θ) Θ, polarB k 1 θ < 0 ∧ polarRPlus k 1 θ = -polarB k 1 θ :=
    fun θ hθ ↦ by
      rcases eq_or_ne θ 0 with rfl | hne
      · have hb0 : polarB k 1 0 < 0 := by
          rw [polarB_zero]; exact sub_neg.mpr ((div_lt_iff₀ hk0).mpr (by linarith))
        have hrp0 := (polarRoots_one k 0).1; rw [abs_of_neg hb0] at hrp0; exact ⟨hb0, by linarith⟩
      · exact (lt_or_gt_of_ne hne).elim
          (fun hlt ↦ by
            obtain ⟨hb, hrp, _, _⟩ :=
              polarB_and_roots_eq_one_gt_one hk ⟨neg_pos.mpr hlt, by linarith [hθ.1]⟩
            simpa [polarB_neg, polarRPlus_neg] using And.intro hb hrp)
          (fun hgt ↦ ⟨(polarB_and_roots_eq_one_gt_one hk ⟨hgt, hθ.2⟩).1,
            (polarB_and_roots_eq_one_gt_one hk ⟨hgt, hθ.2⟩).2.1⟩)
  have hrp_pos : ∀ θ ∈ Ioo (-Θ) Θ, 0 < polarRPlus k 1 θ := fun θ hθ ↦ by
    obtain ⟨hb, hrp⟩ := hb_neg_eq θ hθ; linarith
  have hrp0_lt1 : polarRPlus k 1 0 < 1 := by
    rw [(hb_neg_eq 0 ⟨neg_lt_zero.mpr hΘ0, hΘ0⟩).2, polarB_zero]; field_simp [hk0.ne']; linarith
  have htop := (tendsto_polar_asymptote_pos hk zero_lt_one).1
  refine omegaDomain_epigraph hk0 hΘ0 (hΘ_eq ▸ le_rfl) hrp_cont hrp_pos hrp0_lt1
    (fun θ hθ r hr ↦ ?_) (pos_lb_atTop hΘ0 (polarRPlus_neg k 1) hrp_cont hrp_pos htop)
    (fun z hz _ hr ↦ abs_arg_lt_epigraph hk0 hpi (polarRPlus_neg k 1) htop hr hz)
  rw [hγk, one_mul, sub_self, add_zero,
    show r ^ 2 + polarB k 1 θ * r = r * (r - polarRPlus k 1 θ) by rw [(hb_neg_eq θ hθ).2]; ring]
  exact ⟨fun hp ↦ sub_pos.mp (pos_of_mul_pos_right hp hr.le),
    fun hlt ↦ mul_pos hr (sub_pos.mpr hlt)⟩

/-- Shifted-polar epigraph description of $\Omega_{\kappa,\gamma}$ when $\kappa > 1$ and
$\gamma\kappa = 1$. -/
theorem omegaDomain_coe_of_mul_eq_one_gt_one {k γ : ℝ} (hk : 1 < k) (hγk : γ * k = 1) :
    omegaDomain (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        |(1 + z / (k : ℂ)).arg| < Real.pi / k ∧
        polarRPlus k 1 (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖} :=
  (omegaDomain_coe_of_mul_eq_one_gt_one_aux hk hγk).1

/-- Root values and frontier/closure properties for $\kappa > 1$ and $\gamma\kappa = 1$:
$\alpha_2 = -1 \in \partial\Omega_{\kappa,\gamma}$ and
$\alpha_1 = -\kappa \notin \overline{\Omega_{\kappa,\gamma}}$. -/
theorem omegaDomain_coe_of_mul_eq_one_gt_one_frontier {k γ : ℝ} (hk : 1 < k) (hγk : γ * k = 1) :
    quadAlpha2 (k : WithTop ℝ) γ = -1 ∧ quadAlpha1 (k : WithTop ℝ) γ = -(k : ℂ) ∧
      (-1 : ℂ) ∈ frontier (omegaDomain (k : WithTop ℝ) γ) ∧
      (-(k : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) := by
  have hk0 : 0 < k := by linarith
  have hγ : 0 < γ := pos_of_mul_pos_left (hγk.symm ▸ zero_lt_one) hk0.le
  obtain ⟨hΔ_eq, hfac⟩ := quadPoly_fac_mul_eq_one hk0.ne' hγk
  obtain ⟨ha1, ha2⟩ := quadAlpha_of_real_roots (x₁ := -k) (x₂ := -1) hγ.ne'
    (hΔ_eq ▸ sq_nonneg _) (by linarith) fun z ↦ by rw [hfac z]; push_cast; ring
  obtain ⟨hΩ, hfr, hneg⟩ := omegaDomain_coe_of_mul_eq_one_gt_one_aux hk hγk
  have hb0 : polarB k 1 0 < 0 := by
    rw [polarB_zero]; exact sub_neg.mpr ((div_lt_iff₀ hk0).mpr (by linarith))
  have hrp0 : polarRPlus k 1 0 = (k - 1) / k := by
    have h1 := (polarRoots_one k 0).1
    rw [abs_of_neg hb0, polarB_zero] at h1; field_simp [hk0.ne'] at h1 ⊢; linarith
  have heq : ((k * (polarRPlus k 1 0 - 1) : ℝ) : ℂ) = (-1 : ℂ) := by
    rw [hrp0]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hk0.ne']; ring
  rw [hΩ]; exact ⟨by simpa using ha2, by simpa using ha1, heq ▸ hfr, hneg⟩

end Papers.arxiv_2011_06199
