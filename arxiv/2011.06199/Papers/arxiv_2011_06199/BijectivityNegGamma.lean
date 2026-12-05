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

public import Papers.arxiv_2011_06199.CoveringEngine
public import Papers.arxiv_2011_06199.OmegaFiniteLow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Cut Set, Upper-Half-Plane Bijectivity, and Main Branch for Negative Coupling

Complete Section 4.1 analysis of $f_{\kappa,\gamma}$ for finite deformation parameter
$\kappa > 0$ ($\kappa \neq 1$) and negative coupling $\gamma < 0$ from Hideto Nakashima and Piotr
Graczyk, *Analysis on Lambert-Tsallis functions* (`arXiv:2011.06199v1`), formalized under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06199.quadPolyReal`: real characteristic quadratic
  $\gamma x^2 + (1 + 1/\kappa) x + 1$.
* `Papers.arxiv_2011_06199.realSlice_coe_of_neg`,
  `Papers.arxiv_2011_06199.hasDerivAt_tsallisFun_coe_ofReal_re`,
  `Papers.arxiv_2011_06199.tsallisFun_coe_quadAlpha_lt_of_neg`,
  `Papers.arxiv_2011_06199.cutSetS_coe_of_neg`,
  `Papers.arxiv_2011_06199.isClosed_cutSetS_coe_of_neg`,
  `Papers.arxiv_2011_06199.lemma_cutSetS_coe_neg_endpoint_counterexample`: exact real slice
  $(\alpha_1, -1/\gamma) \cup (-1/\gamma, \alpha_2)$, real-axis derivative, critical-value ordering
  $f_{\kappa,\gamma}(\alpha_2) < f_{\kappa,\gamma}(\alpha_1) < 0$, and compact real cut set
  $\mathcal{S} = [f_{\kappa,\gamma}(\alpha_2), f_{\kappa,\gamma}(\alpha_1)]$.
* `Papers.arxiv_2011_06199.omegaUpper_coe_of_neg_eq`,
  `Papers.arxiv_2011_06199.mapsTo_omegaUpper_coe_of_neg`,
  `Papers.arxiv_2011_06199.bijOn_omegaUpper_coe_of_neg`,
  `Papers.arxiv_2011_06199.bijOn_omegaDomain_coe_of_neg`,
  `Papers.arxiv_2011_06199.hasMainBranch_coe_of_neg`: shifted-polar description of
  $\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$, proper-covering bijectivity onto $\mathbb{C}^+$ and
  $\mathbb{C} \setminus \overline{\mathcal{S}}$, and existence of the main branch
  $W_{\kappa,\gamma}$.

## Source correspondence

* Section 4.1, Lemma 4.3 and upper-half-plane bijectivity
  (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 1795–1986).

## Formalization notes

* In `arXiv:2011.06199v1`, equation (5) (lines 281–284) defines
  $\mathcal{S} := \mathbb{R} \setminus f_{\kappa,\gamma}(\Omega_{\kappa,\gamma} \cap \mathbb{R})$
  where $\Omega_{\kappa,\gamma}$ is open and excludes the real critical roots $\alpha_1, \alpha_2$.
  Consequently, for finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma < 0$, the critical values
  $f_{\kappa,\gamma}(\alpha_1)$ and $f_{\kappa,\gamma}(\alpha_2)$ belong to $\mathcal{S}$, so
  $\mathcal{S}$ is the closed interval $[f_{\kappa,\gamma}(\alpha_2), f_{\kappa,\gamma}(\alpha_1)]$
  rather than the open interval stated in Lemma 4.3 (line 1809); see
  `lemma_cutSetS_coe_neg_endpoint_counterexample`. Definition 1.1 uses $\overline{\mathcal{S}}$, so
  all main-branch statements in Theorem 1.2 remain unaffected.
-/

public section

namespace Papers.arxiv_2011_06199

open Filter Function Set
open scoped Topology ComplexConjugate

/-! ### Part 1: Real Slice, Derivative, Critical-Value Ordering, and Cut Set $\mathcal{S}$ -/

/-- Real characteristic quadratic polynomial $\gamma x^2 + (1 + 1/\kappa) x + 1$ for finite
$\kappa$. -/
@[expose] noncomputable def quadPolyReal (k γ x : ℝ) : ℝ := γ * x ^ 2 + (1 + 1 / k) * x + 1

/-- Definitional expansion of `quadPolyReal`. -/
theorem quadPolyReal_def (k γ x : ℝ) :
    quadPolyReal k γ x = γ * x ^ 2 + (1 + 1 / k) * x + 1 := rfl

private noncomputable def fRealCoe (k γ x : ℝ) : ℝ := x / (1 + γ * x) * (1 + x / k) ^ k

private lemma tsallisFun_coe_ofReal_of_pos {k γ x : ℝ} (hx : 0 < 1 + x / k) :
    tsallisFun (k : WithTop ℝ) γ (x : ℂ) = ((fRealCoe k γ x : ℝ) : ℂ) := by
  have hpow : (1 + (x : ℂ) / (k : ℂ)) ^ (k : ℂ) = (((1 + x / k) ^ k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow hx.le]
  rw [tsallisFun_coe, hpow]
  dsimp [fRealCoe]; push_cast; rfl

/-- Real-axis value of $f_{\kappa,\gamma}(x)$ when $1 + x/\kappa > 0$. -/
theorem tsallisFun_coe_ofReal_re {k γ x : ℝ} (hx : 0 < 1 + x / k) :
    (tsallisFun (k : WithTop ℝ) γ (x : ℂ)).re = x / (1 + γ * x) * (1 + x / k) ^ k := by
  rw [tsallisFun_coe_ofReal_of_pos hx, Complex.ofReal_re]; rfl

private lemma pi_div_add1_lt_min' {k : ℝ} (hk : 0 < k) :
    Real.pi / (k + 1) < min Real.pi (Real.pi / k) :=
  lt_min ((div_lt_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))
    (div_lt_div_of_pos_left Real.pi_pos hk (by linarith))

private lemma quadAlpha_of_real_roots_neg {k γ x₁ x₂ : ℝ} (hγ : γ ≠ 0)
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

private lemma quadPoly_fac_polar0_neg {k γ : ℝ} (hk : 0 < k) (hγ : γ ≠ 0)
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

private lemma quadAlpha_polar0_and_bounds {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    let α₁ := (quadAlpha1 (k : WithTop ℝ) γ).re
    let α₂ := (quadAlpha2 (k : WithTop ℝ) γ).re
    quadAlpha1 (k : WithTop ℝ) γ = (α₁ : ℂ) ∧
      quadAlpha2 (k : WithTop ℝ) γ = (α₂ : ℂ) ∧
      α₁ = k * (polarRPlus k (γ * k) 0 - 1) ∧
      α₂ = k * (polarRMinus k (γ * k) 0 - 1) ∧
      -k < α₁ ∧ α₁ < 0 ∧ 0 < -1 / γ ∧ -1 / γ < α₂ ∧
      0 < 1 + α₁ / k ∧ 0 < 1 + α₂ / k ∧
      0 < 1 + γ * α₁ ∧ 1 + γ * α₂ < 0 ∧
      quadPolyReal k γ α₁ = 0 ∧ quadPolyReal k γ α₂ = 0 ∧
      (∀ x : ℝ, quadPolyReal k γ x = γ * (x - α₁) * (x - α₂)) := by
  intro α₁ α₂
  have ha : γ * k < 0 := mul_neg_of_neg_of_pos hγ hk
  obtain ⟨hΔ, him1, him2, hα1_neg, hα2_pos⟩ := quadAlpha_signs_of_neg (k : WithTop ℝ) hγ
  obtain ⟨hθs, _, _, hIco, _, _⟩ := omegaThetaStarNeg_spec hk hk1 ha
  obtain ⟨hD0, hrp0⟩ := hIco 0 ⟨le_rfl, hθs.1⟩
  have hrp_le_m : polarRPlus k (γ * k) 0 ≤ polarRMinus k (γ * k) 0 := by
    rw [polarRPlus_def, polarRMinus_def, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (by linarith [Real.sqrt_nonneg (polarDisc k (γ * k) 0)])
      (inv_nonpos.mpr (by linarith))
  have hc1 : quadAlpha1 (k : WithTop ℝ) γ = (α₁ : ℂ) := Complex.ext rfl (by simpa using him1)
  have hc2 : quadAlpha2 (k : WithTop ℝ) γ = (α₂ : ℂ) := Complex.ext rfl (by simpa using him2)
  obtain ⟨hr1_c, hr2_c⟩ := quadAlpha_of_real_roots_neg hγ.ne hΔ.le
    (by nlinarith) (quadPoly_fac_polar0_neg hk hγ.ne hD0.le)
  have hα1_eq : α₁ = k * (polarRPlus k (γ * k) 0 - 1) := by
    have := congr_arg Complex.re hr1_c; simpa [α₁] using this
  have hα2_eq : α₂ = k * (polarRMinus k (γ * k) 0 - 1) := by
    have := congr_arg Complex.re hr2_c; simpa [α₂] using this
  have hneg_k_lt : -k < α₁ := by rw [hα1_eq]; nlinarith
  have hpole_pos : 0 < -1 / γ := by
    rw [show -1 / γ = 1 / (-γ) by ring]; exact div_pos one_pos (neg_pos.mpr hγ)
  have hq1 : quadPolyReal k γ α₁ = 0 := by
    have h := congr_arg Complex.re (quadPoly_quadAlpha1_of_ne_zero (k : WithTop ℝ) hγ.ne)
    rw [hc1, quadPoly_coe] at h
    simpa [quadPolyReal_def, pow_two] using h
  have hq2 : quadPolyReal k γ α₂ = 0 := by
    have h := congr_arg Complex.re (quadPoly_quadAlpha2_of_ne_zero (k : WithTop ℝ) hγ.ne)
    rw [hc2, quadPoly_coe] at h
    simpa [quadPolyReal_def, pow_two] using h
  have h1ga2_neg : 1 + γ * α₂ < 0 := by
    have hprod : α₂ * (1 + γ * α₂) = -(α₂ / k + 1) := by
      rw [quadPolyReal_def] at hq2
      have hk_eq : (1 + 1 / k) * α₂ = α₂ + α₂ / k := by field_simp [hk.ne']
      linarith
    have hneg : α₂ * (1 + γ * α₂) < 0 := by linarith [div_pos hα2_pos hk]
    exact neg_of_mul_neg_right hneg hα2_pos.le
  have hpole_lt_α2 : -1 / γ < α₂ := by
    have hsub : α₂ - (-1 / γ) = (1 + γ * α₂) / γ := by field_simp [hγ.ne]; ring
    linarith [div_pos_of_neg_of_neg h1ga2_neg hγ]
  have h1ga1_pos : 0 < 1 + γ * α₁ := by nlinarith [mul_pos_of_neg_of_neg hγ hα1_neg]
  have h1a1_pos : 0 < 1 + α₁ / k := by
    rw [show 1 + α₁ / k = (α₁ + k) / k by field_simp [hk.ne']; ring]
    exact div_pos (by linarith) hk
  have h1a2_pos : 0 < 1 + α₂ / k := by
    rw [show 1 + α₂ / k = (α₂ + k) / k by field_simp [hk.ne']; ring]
    exact div_pos (by linarith [hneg_k_lt.trans (hα1_neg.trans hα2_pos)]) hk
  have hfac : ∀ x : ℝ, quadPolyReal k γ x = γ * (x - α₁) * (x - α₂) := fun x ↦ by
    have h := congr_arg Complex.re (quadPoly_eq_mul_roots (k : WithTop ℝ) hγ.ne (x : ℂ))
    rw [hc1, hc2, quadPoly_coe] at h
    simpa [quadPolyReal_def, pow_two] using h
  exact ⟨hc1, hc2, hα1_eq, hα2_eq, hneg_k_lt, hα1_neg, hpole_pos, hpole_lt_α2, h1a1_pos,
    h1a2_pos, h1ga1_pos, h1ga2_neg, hq1, hq2, hfac⟩

/-- Real slice $\Omega_{\kappa,\gamma} \cap \mathbb{R} = (\alpha_1, -1/\gamma) \cup
(-1/\gamma, \alpha_2)$ for finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma < 0$. -/
theorem realSlice_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    {x : ℝ | (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} =
      Ioo (quadAlpha1 (k : WithTop ℝ) γ).re (-1 / γ) ∪
        Ioo (-1 / γ) (quadAlpha2 (k : WithTop ℝ) γ).re := by
  set a := γ * k
  set θs := omegaThetaStarNeg k a
  have ha : a < 0 := mul_neg_of_neg_of_pos hγ hk
  obtain ⟨hθs, _, _, hIco, _, _⟩ := omegaThetaStarNeg_spec hk hk1 ha
  have hrp0 : 0 < polarRPlus k a 0 := (hIco 0 ⟨le_rfl, hθs.1⟩).2
  have hθs_lt_pi : θs < Real.pi :=
    (hθs.2.trans (pi_div_add1_lt_min' hk)).trans_le (min_le_left _ _)
  obtain ⟨_, _, hα1_eq, hα2_eq, _, hα1_neg, hpole_pos, hpole_lt_α2, _, _, _, _, _, _, _⟩ :=
    quadAlpha_polar0_and_bounds hk hk1 hγ
  ext x; rw [Set.mem_ofPred_eq, omegaDomain_coe_of_neg hk hk1 hγ]
  simp only [Set.mem_ofPred_eq, mem_union, mem_Ioo]
  have hw_eq : 1 + (x : ℂ) / (k : ℂ) = ((1 + x / k : ℝ) : ℂ) := by push_cast; rfl
  constructor
  · rintro ⟨hd, hθ, hr1, hr2⟩
    have hkx_pos : 0 < 1 + x / k := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with h0 | hlt
      · rw [hw_eq, h0, Complex.ofReal_zero, Complex.arg_zero, norm_zero] at hr1
        linarith
      · rw [hw_eq, Complex.arg_eq_pi_iff.mpr ⟨hlt, rfl⟩, abs_of_pos Real.pi_pos] at hθ
        linarith
    have harg0 : (1 + (x : ℂ) / (k : ℂ)).arg = 0 := by
      rw [hw_eq, Complex.arg_ofReal_of_nonneg hkx_pos.le]
    have hnorm : ‖1 + (x : ℂ) / (k : ℂ)‖ = 1 + x / k := by
      rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg hkx_pos.le]
    rw [harg0, hnorm] at hr1 hr2
    have h1 : (quadAlpha1 (k : WithTop ℝ) γ).re < x := by
      rw [hα1_eq]; nlinarith [div_mul_cancel₀ x hk.ne']
    have h2 : x < (quadAlpha2 (k : WithTop ℝ) γ).re := by
      rw [hα2_eq]; nlinarith [div_mul_cancel₀ x hk.ne']
    have hne : x ≠ -1 / γ := by
      intro heq
      have h0 : 1 + (γ : ℂ) * (x : ℂ) = 0 := by
        rw [heq]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hγ.ne]; ring
      exact ((mem_domainF_coe_iff_of_shiftedPolar hk (by rw [hnorm]; exact hkx_pos)
        (by rw [harg0, abs_zero]; exact Real.pi_pos)).mp hd) h0
    exact (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩)
  · intro hx
    have hbounds : (quadAlpha1 (k : WithTop ℝ) γ).re < x ∧
        x < (quadAlpha2 (k : WithTop ℝ) γ).re ∧ x ≠ -1 / γ := by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2.trans hpole_lt_α2, h2.ne⟩
      · exact ⟨(hα1_neg.trans hpole_pos).trans h1, h2, h1.ne'⟩
    have hr1 : polarRPlus k a 0 < 1 + x / k := by
      rw [hα1_eq] at hbounds
      have hlt : k * (polarRPlus k a 0 - 1) < k * ((1 + x / k) - 1) := by
        have : k * ((1 + x / k) - 1) = x := by field_simp [hk.ne']; ring
        linarith
      nlinarith
    have hr2 : 1 + x / k < polarRMinus k a 0 := by
      rw [hα2_eq] at hbounds
      have hlt : k * ((1 + x / k) - 1) < k * (polarRMinus k a 0 - 1) := by
        have : k * ((1 + x / k) - 1) = x := by field_simp [hk.ne']; ring
        linarith
      nlinarith
    have hkx_pos : 0 < 1 + x / k := hrp0.trans hr1
    have harg0 : (1 + (x : ℂ) / (k : ℂ)).arg = 0 := by
      rw [hw_eq, Complex.arg_ofReal_of_nonneg hkx_pos.le]
    have hnorm : ‖1 + (x : ℂ) / (k : ℂ)‖ = 1 + x / k := by
      rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg hkx_pos.le]
    have hγx_ne : 1 + (γ : ℂ) * (x : ℂ) ≠ 0 := by
      intro h0
      have hre : 1 + γ * x = 0 := by simpa using congr_arg Complex.re h0
      exact hbounds.2.2 (by field_simp [hγ.ne]; linear_combination hre)
    refine ⟨(mem_domainF_coe_iff_of_shiftedPolar hk (by rw [hnorm]; exact hkx_pos)
        (by rw [harg0, abs_zero]; exact Real.pi_pos)).mpr hγx_ne, ?_, ?_, ?_⟩
    · rw [harg0, abs_zero]; exact hθs.1
    · rw [harg0, hnorm]; exact hr1
    · rw [harg0, hnorm]; exact hr2

private lemma hasDerivAt_fRealCoe {k γ x : ℝ} (hk : 0 < k) (hx : 0 < 1 + x / k)
    (hden : 1 + γ * x ≠ 0) :
    HasDerivAt (fRealCoe k γ) (quadPolyReal k γ x / (1 + γ * x) ^ 2 * (1 + x / k) ^ (k - 1)) x := by
  have hrat : HasDerivAt (fun t : ℝ ↦ t / (1 + γ * t)) (1 / (1 + γ * x) ^ 2) x :=
    ((hasDerivAt_id x).div (((hasDerivAt_id x).const_mul γ).const_add 1) hden).congr_deriv
      (by simp; ring)
  have haff : HasDerivAt (fun t : ℝ ↦ 1 + t / k) (1 / k) x := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).div_const k).const_add 1
  have hrpow : HasDerivAt (fun t : ℝ ↦ (1 + t / k) ^ k) ((1 + x / k) ^ (k - 1)) x := by
    refine ((Real.hasDerivAt_rpow_const (p := k) (Or.inl hx.ne')).comp x haff).congr_deriv ?_
    field_simp [hk.ne']
  have hsplit : (1 + x / k) ^ k = (1 + x / k) * (1 + x / k) ^ (k - 1) := by
    have hk_eq : (1 + x / k) ^ k = (1 + x / k) ^ (1 + (k - 1)) := by ring_nf
    rw [hk_eq, Real.rpow_add hx, Real.rpow_one]
  refine (hrat.mul hrpow).congr_deriv ?_
  rw [hsplit, quadPolyReal_def]; field_simp [hden, hk.ne']; ring

/-- Real-axis derivative formula for $\mathrm{Re}\,f_{\kappa,\gamma}(x)$ when $\kappa > 0$,
$1 + x/\kappa > 0$, and $1 + \gamma x \neq 0$. -/
theorem hasDerivAt_tsallisFun_coe_ofReal_re {k γ x : ℝ} (hk : 0 < k) (hx : 0 < 1 + x / k)
    (hden : 1 + γ * x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (tsallisFun (k : WithTop ℝ) γ (t : ℂ)).re)
      (quadPolyReal k γ x / (1 + γ * x) ^ 2 * (1 + x / k) ^ (k - 1)) x := by
  refine (hasDerivAt_fRealCoe hk hx hden).congr_of_eventuallyEq ?_
  have hcont : Continuous (fun t : ℝ ↦ 1 + t / k) := by fun_prop
  filter_upwards [(hcont.continuousAt (x := x)).eventually (lt_mem_nhds hx)] with t ht
  rw [tsallisFun_coe_ofReal_of_pos ht, Complex.ofReal_re]

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma < 0$, the real critical values satisfy
$f_{\kappa,\gamma}(\alpha_2) < f_{\kappa,\gamma}(\alpha_1) < 0$. -/
theorem tsallisFun_coe_quadAlpha_lt_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re <
        (tsallisFun (k : WithTop ℝ) γ (quadAlpha1 (k : WithTop ℝ) γ)).re ∧
      (tsallisFun (k : WithTop ℝ) γ (quadAlpha1 (k : WithTop ℝ) γ)).re < 0 := by
  obtain ⟨hc1, hc2, _, _, _, hα1_neg, hpole_pos, hpole_lt_α2, h1a1_pos, h1a2_pos,
    h1ga1_pos, h1ga2_neg, hq1, hq2, _⟩ := quadAlpha_polar0_and_bounds hk hk1 hγ
  set α₁ := (quadAlpha1 (k : WithTop ℝ) γ).re
  set α₂ := (quadAlpha2 (k : WithTop ℝ) γ).re
  rw [hc1, hc2, tsallisFun_coe_ofReal_of_pos (γ := γ) h1a1_pos,
    tsallisFun_coe_ofReal_of_pos (γ := γ) h1a2_pos, Complex.ofReal_re, Complex.ofReal_re]
  have hα2_pos : 0 < α₂ := hpole_pos.trans hpole_lt_α2
  have hf1_neg : fRealCoe k γ α₁ < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hα1_neg h1ga1_pos)
      (Real.rpow_pos_of_pos h1a1_pos k)
  refine ⟨?_, hf1_neg⟩
  have hvieta : γ * (α₁ * α₂) = 1 := by
    have hdiff : (α₁ - α₂) * (γ * (α₁ + α₂) + (1 + 1 / k)) = 0 := by
      rw [quadPolyReal_def] at hq1 hq2; linear_combination hq1 - hq2
    have hsum : γ * (α₁ + α₂) + (1 + 1 / k) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hα1_neg.trans hα2_pos).ne)
    rw [quadPolyReal_def] at hq1
    linear_combination -hq1 + α₁ * hsum
  have hα1_add_1 : 0 < α₁ + 1 := by
    have : α₁ + 1 = α₁ * (1 + γ * α₂) := by linear_combination -hvieta
    rw [this]; exact mul_pos_of_neg_of_neg hα1_neg h1ga2_neg
  have hratio_rat : 1 < (α₂ + 1) / (α₁ + 1) :=
    (one_lt_div hα1_add_1).mpr (by linarith [hα1_neg.trans hα2_pos])
  have hratio_pow : 1 < ((1 + α₂ / k) / (1 + α₁ / k)) ^ k :=
    Real.one_lt_rpow ((one_lt_div h1a1_pos).mpr (by
      rw [add_lt_add_iff_left]; exact div_lt_div_of_pos_right (hα1_neg.trans hα2_pos) hk)) hk
  have hratio : 1 < ((α₂ + 1) / (α₁ + 1)) * ((1 + α₂ / k) / (1 + α₁ / k)) ^ k :=
    one_lt_mul hratio_rat.le hratio_pow
  have hid : fRealCoe k γ α₂ =
      fRealCoe k γ α₁ * (((α₂ + 1) / (α₁ + 1)) * ((1 + α₂ / k) / (1 + α₁ / k)) ^ k) := by
    have hdiv_pow : ((1 + α₂ / k) / (1 + α₁ / k)) ^ k = (1 + α₂ / k) ^ k / (1 + α₁ / k) ^ k :=
      Real.div_rpow h1a2_pos.le h1a1_pos.le k
    have hpow1 : (1 + α₁ / k) ^ k ≠ 0 := (Real.rpow_pos_of_pos h1a1_pos k).ne'
    have h12 : α₁ * (1 + γ * α₂) = α₁ + 1 := by linear_combination hvieta
    have h21 : α₂ * (1 + γ * α₁) = α₂ + 1 := by linear_combination hvieta
    have hrat : α₁ / (1 + γ * α₁) * ((α₂ + 1) / (α₁ + 1)) = α₂ / (1 + γ * α₂) := by
      rw [← h12, ← h21, div_mul_div_comm, div_eq_div_iff
        (mul_ne_zero h1ga1_pos.ne' (mul_ne_zero hα1_neg.ne h1ga2_neg.ne)) h1ga2_neg.ne]
      ring
    dsimp [fRealCoe]; rw [hdiv_pow]
    set p1 := (1 + α₁ / k) ^ k
    set p2 := (1 + α₂ / k) ^ k
    calc α₂ / (1 + γ * α₂) * p2
        = (α₁ / (1 + γ * α₁) * ((α₂ + 1) / (α₁ + 1))) * p2 := by rw [hrat]
      _ = α₁ / (1 + γ * α₁) * p1 * ((α₂ + 1) / (α₁ + 1) * (p2 / p1)) := by
          rw [show α₁ / (1 + γ * α₁) * p1 * ((α₂ + 1) / (α₁ + 1) * (p2 / p1)) =
            (α₁ / (1 + γ * α₁) * ((α₂ + 1) / (α₁ + 1))) * (p1 * (p2 / p1)) by ring,
            mul_div_cancel₀ _ hpow1]
  rw [hid]; nlinarith

private lemma continuousOn_fRealCoe {k γ : ℝ} {s : Set ℝ}
    (hs_pos : ∀ x ∈ s, 0 < 1 + x / k) (hs_den : ∀ x ∈ s, 1 + γ * x ≠ 0) :
    ContinuousOn (fRealCoe k γ) s :=
  (continuousOn_id.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    hs_den).mul fun x hx ↦
    ((Real.continuousAt_rpow_const (1 + x / k) k (Or.inl (hs_pos x hx).ne')).comp
      (f := fun t : ℝ ↦ 1 + t / k)
      (by fun_prop : Continuous fun t : ℝ ↦ 1 + t / k).continuousAt).continuousWithinAt

private lemma strictMonoOn_fRealCoe {k γ : ℝ} {s : Set ℝ} (hk : 0 < k) (hconv : Convex ℝ s)
    (hs_pos : ∀ x ∈ s, 0 < 1 + x / k) (hs_den : ∀ x ∈ s, 1 + γ * x ≠ 0)
    (hs_q : ∀ x ∈ interior s, 0 < quadPolyReal k γ x) :
    StrictMonoOn (fRealCoe k γ) s := by
  refine strictMonoOn_of_deriv_pos hconv (continuousOn_fRealCoe hs_pos hs_den) fun x hx ↦ ?_
  have hpos := hs_pos x (interior_subset hx)
  have hd := hs_den x (interior_subset hx)
  rw [(hasDerivAt_fRealCoe hk hpos hd).deriv]
  exact mul_pos (div_pos (hs_q x hx) (sq_pos_of_ne_zero hd)) (Real.rpow_pos_of_pos hpos _)

private lemma tendsto_fRealCoe_pole {k γ : ℝ} (hk : 0 < k) (hγ : γ < 0) :
    Tendsto (fRealCoe k γ) (𝓝[<] (-1 / γ)) atTop ∧
      Tendsto (fRealCoe k γ) (𝓝[>] (-1 / γ)) atBot := by
  let p : ℝ := -1 / γ
  have hp_pos : 0 < p := by
    dsimp [p]; rw [show -1 / γ = 1 / (-γ) by ring]; exact div_pos one_pos (neg_pos.mpr hγ)
  have hkp : 0 < 1 + p / k := by positivity
  let g : ℝ → ℝ := fun x ↦ (x / γ) * (1 + x / k) ^ k
  have hg_cont : ContinuousAt g p :=
    ((continuous_id.div_const γ).continuousAt).mul
      ((Real.continuousAt_rpow_const (1 + p / k) k (Or.inl hkp.ne')).comp
        (f := fun t : ℝ ↦ 1 + t / k)
        (by fun_prop : Continuous fun t : ℝ ↦ 1 + t / k).continuousAt)
  have hg_neg : g p < 0 := by
    dsimp [g, p]; rw [show -1 / γ / γ = -(1 / γ ^ 2) by ring]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos one_pos (sq_pos_of_ne_zero hγ.ne)))
      (Real.rpow_pos_of_pos hkp k)
  have hid (x : ℝ) : fRealCoe k γ x = g x * (x - p)⁻¹ := by
    dsimp [fRealCoe, g, p]; rw [show 1 + γ * x = γ * (x - -1 / γ) by field_simp [hγ.ne]; ring]
    rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
  have hsub_t : Tendsto (fun x : ℝ ↦ x - p) (𝓝 p) (𝓝 0) := by
    simpa [sub_self] using
      ((by fun_prop : Continuous fun x : ℝ ↦ x - p).continuousAt (x := p)).tendsto
  have hsub_lt : Tendsto (fun x : ℝ ↦ x - p) (𝓝[<] p) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub_t.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hx ↦ sub_neg.mpr hx⟩
  have hsub_gt : Tendsto (fun x : ℝ ↦ x - p) (𝓝[>] p) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub_t.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx⟩
  exact ⟨((hg_cont.tendsto.mono_left nhdsWithin_le_nhds).neg_mul_atBot hg_neg
      (tendsto_inv_nhdsLT_zero.comp hsub_lt)).congr fun x ↦ (hid x).symm,
    ((hg_cont.tendsto.mono_left nhdsWithin_le_nhds).neg_mul_atTop hg_neg
      (tendsto_inv_nhdsGT_zero.comp hsub_gt)).congr fun x ↦ (hid x).symm⟩

private lemma image_Ioo_eq_Ioi_of_mono_atTop {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Ico a b)) (hmono : StrictMonoOn g (Ico a b))
    (htop : Tendsto g (𝓝[<] b) atTop) : g '' Ioo a b = Ioi (g a) := by
  refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hmono ⟨le_rfl, hab⟩ ⟨hx.1.le, hx.2⟩ hx.1)
    fun y hy ↦ ?_
  obtain ⟨c, hc, hcy⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT hab) (htop.eventually_gt_atTop y)).exists
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hc.1.le (hcont.mono (Icc_subset_Ico_right hc.2))
    ⟨hy.le, hcy.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ hy.ne (h ▸ hgx), lt_of_le_of_lt hx.2 hc.2⟩, hgx⟩

private lemma image_Ioo_eq_Iio_of_mono_atBot {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Ioc a b)) (hmono : StrictMonoOn g (Ioc a b))
    (hbot : Tendsto g (𝓝[>] a) atBot) : g '' Ioo a b = Iio (g b) := by
  refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hmono ⟨hx.1, hx.2.le⟩ ⟨hab, le_rfl⟩ hx.2)
    fun y hy ↦ ?_
  obtain ⟨c, hc, hcy⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hab) (hbot.eventually_lt_atBot y)).exists
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hc.2.le (hcont.mono (Icc_subset_Ioc_left hc.1))
    ⟨hcy.le, hy.le⟩
  exact ⟨x, ⟨lt_of_lt_of_le hc.1 hx.1, lt_of_le_of_ne hx.2 fun h ↦ hy.ne' (h ▸ hgx)⟩, hgx⟩

private lemma image_and_injOn_real_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    fRealCoe k γ '' {x : ℝ | (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} =
        Iio (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re ∪
          Ioi (tsallisFun (k : WithTop ℝ) γ (quadAlpha1 (k : WithTop ℝ) γ)).re ∧
      InjOn (fRealCoe k γ) {x : ℝ | (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} := by
  set α₁ := (quadAlpha1 (k : WithTop ℝ) γ).re
  set α₂ := (quadAlpha2 (k : WithTop ℝ) γ).re
  set p := -1 / γ
  obtain ⟨hc1, hc2, _, _, _, hα1_neg, hpole_pos, hpole_lt_α2, h1a1_pos, h1a2_pos,
    _, _, _, _, hfac⟩ := quadAlpha_polar0_and_bounds hk hk1 hγ
  have hα1_lt_p : α₁ < p := hα1_neg.trans hpole_pos
  have hpos1 : ∀ x ∈ Ico α₁ p, 0 < 1 + x / k := fun x hx ↦ by
    have : α₁ / k ≤ x / k := div_le_div_of_nonneg_right hx.1 hk.le; linarith
  have hpos2 : ∀ x ∈ Ioc p α₂, 0 < 1 + x / k := fun x hx ↦ by
    have : α₁ / k ≤ x / k := div_le_div_of_nonneg_right (hα1_lt_p.le.trans hx.1.le) hk.le
    linarith
  have hden1 : ∀ x ∈ Ico α₁ p, 1 + γ * x ≠ 0 := fun x hx h0 ↦
    hx.2.ne (by dsimp [p]; field_simp [hγ.ne]; linear_combination h0)
  have hden2 : ∀ x ∈ Ioc p α₂, 1 + γ * x ≠ 0 := fun x hx h0 ↦
    hx.1.ne' (by dsimp [p]; field_simp [hγ.ne]; linear_combination h0)
  have hq_pos : ∀ x ∈ Ioo α₁ α₂, 0 < quadPolyReal k γ x := fun x hx ↦ by
    rw [hfac x]; exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hγ (sub_pos.mpr hx.1))
      (sub_neg.mpr hx.2)
  have hmono1 : StrictMonoOn (fRealCoe k γ) (Ico α₁ p) :=
    strictMonoOn_fRealCoe hk (convex_Ico α₁ p) hpos1 hden1 fun x hx ↦ by
      rw [interior_Ico] at hx; exact hq_pos x ⟨hx.1, hx.2.trans hpole_lt_α2⟩
  have hmono2 : StrictMonoOn (fRealCoe k γ) (Ioc p α₂) :=
    strictMonoOn_fRealCoe hk (convex_Ioc p α₂) hpos2 hden2 fun x hx ↦ by
      rw [interior_Ioc] at hx; exact hq_pos x ⟨hα1_lt_p.trans hx.1, hx.2⟩
  have him1 := image_Ioo_eq_Ioi_of_mono_atTop hα1_lt_p (continuousOn_fRealCoe hpos1 hden1)
    hmono1 (tendsto_fRealCoe_pole hk hγ).1
  have him2 := image_Ioo_eq_Iio_of_mono_atBot hpole_lt_α2 (continuousOn_fRealCoe hpos2 hden2)
    hmono2 (tendsto_fRealCoe_pole hk hγ).2
  have hf_lt : fRealCoe k γ α₂ < fRealCoe k γ α₁ := by
    have h := (tsallisFun_coe_quadAlpha_lt_of_neg hk hk1 hγ).1
    rwa [hc1, hc2, tsallisFun_coe_ofReal_of_pos (γ := γ) h1a1_pos,
      tsallisFun_coe_ofReal_of_pos (γ := γ) h1a2_pos, Complex.ofReal_re, Complex.ofReal_re] at h
  have hrhs1 : (tsallisFun (k : WithTop ℝ) γ (quadAlpha1 (k : WithTop ℝ) γ)).re =
      fRealCoe k γ α₁ := by
    rw [hc1, tsallisFun_coe_ofReal_of_pos (γ := γ) h1a1_pos, Complex.ofReal_re]
  have hrhs2 : (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re =
      fRealCoe k γ α₂ := by
    rw [hc2, tsallisFun_coe_ofReal_of_pos (γ := γ) h1a2_pos, Complex.ofReal_re]
  rw [realSlice_coe_of_neg hk hk1 hγ]
  refine ⟨by rw [image_union, him1, him2, union_comm, hrhs1, hrhs2], ?_⟩
  intro x₁ hx₁ x₂ hx₂ heq
  rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2
  · exact hmono1.injOn ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩ heq
  · have hv1 : fRealCoe k γ x₁ ∈ Ioi (fRealCoe k γ α₁) := him1 ▸ mem_image_of_mem _ h1
    have hv2 : fRealCoe k γ x₂ ∈ Iio (fRealCoe k γ α₂) := him2 ▸ mem_image_of_mem _ h2
    simp only [mem_Ioi, mem_Iio] at hv1 hv2; linarith
  · have hv1 : fRealCoe k γ x₁ ∈ Iio (fRealCoe k γ α₂) := him2 ▸ mem_image_of_mem _ h1
    have hv2 : fRealCoe k γ x₂ ∈ Ioi (fRealCoe k γ α₁) := him1 ▸ mem_image_of_mem _ h2
    simp only [mem_Ioi, mem_Iio] at hv1 hv2; linarith
  · exact hmono2.injOn ⟨h1.1, h1.2.le⟩ ⟨h2.1, h2.2.le⟩ heq

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma < 0$, the real cut set is the compact
interval $\mathcal{S} = [f_{\kappa,\gamma}(\alpha_2), f_{\kappa,\gamma}(\alpha_1)]$. -/
theorem cutSetS_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    cutSetS (k : WithTop ℝ) γ =
      Icc (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re
        (tsallisFun (k : WithTop ℝ) γ (quadAlpha1 (k : WithTop ℝ) γ)).re := by
  have hcompl : cutSetS (k : WithTop ℝ) γ =
      (fRealCoe k γ '' {x : ℝ | (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ})ᶜ := by
    ext y; simp only [mem_cutSetS_iff, mem_compl_iff, mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro hy ⟨x, hx, hfx⟩
      have hpos : 0 < 1 + x / k := by
        have hx' : x ∈ {t : ℝ | (t : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} := hx
        rw [realSlice_coe_of_neg hk hk1 hγ] at hx'
        obtain ⟨_, _, _, _, hnegk, hα1, hpole, _, _, _, _, _, _, _, _⟩ :=
          quadAlpha_polar0_and_bounds hk hk1 hγ
        have hlt : -k < x := hx'.elim (fun h ↦ hnegk.trans h.1)
          (fun h ↦ (hnegk.trans (hα1.trans hpole)).trans h.1)
        rw [show 1 + x / k = (x + k) / k by field_simp [hk.ne']; ring]
        exact div_pos (by linarith) hk
      exact hy ⟨x, hx, by rw [tsallisFun_coe_ofReal_of_pos hpos, hfx]⟩
    · rintro hy ⟨x, hx, hfx⟩
      have hre : (tsallisFun (k : WithTop ℝ) γ (x : ℂ)).re = y := by simp [hfx]
      have hpos : 0 < 1 + x / k := by
        have hx' : x ∈ {t : ℝ | (t : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} := hx
        rw [realSlice_coe_of_neg hk hk1 hγ] at hx'
        obtain ⟨_, _, _, _, hnegk, hα1, hpole, _, _, _, _, _, _, _, _⟩ :=
          quadAlpha_polar0_and_bounds hk hk1 hγ
        have hlt : -k < x := hx'.elim (fun h ↦ hnegk.trans h.1)
          (fun h ↦ (hnegk.trans (hα1.trans hpole)).trans h.1)
        rw [show 1 + x / k = (x + k) / k by field_simp [hk.ne']; ring]
        exact div_pos (by linarith) hk
      rw [tsallisFun_coe_ofReal_of_pos hpos, Complex.ofReal_re] at hre
      exact hy ⟨x, hx, hre⟩
  rw [hcompl, (image_and_injOn_real_coe_of_neg hk hk1 hγ).1]
  ext y; simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_Icc, not_or, not_lt]

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma < 0$, the real cut set $\mathcal{S}$ is
closed in $\mathbb{R}$. -/
theorem isClosed_cutSetS_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    IsClosed (cutSetS (k : WithTop ℝ) γ) := by
  rw [cutSetS_coe_of_neg hk hk1 hγ]; exact isClosed_Icc

/-- Endpoint witness for negative coupling at finite $\kappa > 0$ ($\kappa \neq 1$) and
$\gamma < 0$: the critical values $f_{\kappa,\gamma}(\alpha_2)$ and
$f_{\kappa,\gamma}(\alpha_1)$ belong to $\mathcal{S}$, whereas neither belongs to the open
interval $(f_{\kappa,\gamma}(\alpha_2), f_{\kappa,\gamma}(\alpha_1))$. -/
theorem lemma_cutSetS_coe_neg_endpoint_counterexample {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1)
    (hγ : γ < 0) :
    (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re ∈
        cutSetS (k : WithTop ℝ) γ ∧
      (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re ∉
        Ioo (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re
          (tsallisFun (k : WithTop ℝ) γ (quadAlpha1 (k : WithTop ℝ) γ)).re ∧
      cutSetS (k : WithTop ℝ) γ ≠
        Ioo (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re
          (tsallisFun (k : WithTop ℝ) γ (quadAlpha1 (k : WithTop ℝ) γ)).re := by
  have hlt := (tsallisFun_coe_quadAlpha_lt_of_neg hk hk1 hγ).1
  rw [cutSetS_coe_of_neg hk hk1 hγ]
  refine ⟨⟨le_rfl, hlt.le⟩, fun h ↦ lt_irrefl _ h.1, fun heq ↦ ?_⟩
  have hmem : (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re ∈
      Ioo (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re
        (tsallisFun (k : WithTop ℝ) γ (quadAlpha1 (k : WithTop ℝ) γ)).re :=
    heq ▸ ⟨le_rfl, hlt.le⟩
  exact lt_irrefl _ hmem.1

/-! ### Part 2: Upper-Half-Plane Slice, Properness, and Global Bijectivity -/

/-- Shifted-polar characterization of the upper-half-plane slice
$D = \Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ for finite $\kappa > 0$ ($\kappa \neq 1$) and
$\gamma < 0$. -/
theorem omegaUpper_coe_of_neg_eq {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    omegaUpper (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        (1 + z / (k : ℂ)).arg ∈ Ioo 0 (omegaThetaStarNeg k (γ * k)) ∧
          polarRPlus k (γ * k) (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖ ∧
          ‖1 + z / (k : ℂ)‖ < polarRMinus k (γ * k) (1 + z / (k : ℂ)).arg} := by
  set a := γ * k
  set θs := omegaThetaStarNeg k a
  have ha : a < 0 := mul_neg_of_neg_of_pos hγ hk
  obtain ⟨hθs, _, _, hIco, _, _⟩ := omegaThetaStarNeg_spec hk hk1 ha
  have hθs_pi : θs < Real.pi :=
    (hθs.2.trans (pi_div_add1_lt_min' hk)).trans_le (min_le_left _ _)
  ext z
  rw [mem_omegaUpper_iff, omegaDomain_coe_of_neg hk hk1 hγ]
  simp only [Set.mem_ofPred_eq, mem_Ioo]
  have hw_im : (1 + z / (k : ℂ)).im = z.im / k := (shift_re_im k z).2
  constructor
  · rintro ⟨⟨hd, hθ_abs, hr1, hr2⟩, hz_im⟩
    have hr1_abs : polarRPlus k a |(1 + z / (k : ℂ)).arg| < ‖1 + z / (k : ℂ)‖ := by
      rcases le_or_gt 0 (1 + z / (k : ℂ)).arg with hge | hlt
      · rwa [abs_of_nonneg hge]
      · rwa [abs_of_neg hlt, polarRPlus_neg]
    have hr_pos : 0 < ‖1 + z / (k : ℂ)‖ :=
      (hIco |(1 + z / (k : ℂ)).arg| ⟨abs_nonneg _, hθ_abs⟩).2.trans hr1_abs
    have hsin_pos : 0 < Real.sin (1 + z / (k : ℂ)).arg := by
      rw [Complex.sin_arg]; exact div_pos (hw_im ▸ div_pos hz_im hk) hr_pos
    have hθ_pos : 0 < (1 + z / (k : ℂ)).arg := by
      by_contra! hle
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le]
    exact ⟨hd, ⟨hθ_pos, (abs_of_pos hθ_pos ▸ hθ_abs)⟩, hr1, hr2⟩
  · rintro ⟨hd, ⟨hθ_pos, hθ_lt⟩, hr1, hr2⟩
    have hr_pos : 0 < ‖1 + z / (k : ℂ)‖ := (hIco _ ⟨hθ_pos.le, hθ_lt⟩).2.trans hr1
    have hsin_pos : 0 < Real.sin (1 + z / (k : ℂ)).arg :=
      Real.sin_pos_of_mem_Ioo ⟨hθ_pos, hθ_lt.trans hθs_pi⟩
    have hw_im_pos : 0 < (1 + z / (k : ℂ)).im := by
      rw [← Complex.norm_mul_sin_arg]; exact mul_pos hr_pos hsin_pos
    have hz_im : 0 < z.im := by
      have : z.im = k * (1 + z / (k : ℂ)).im := by rw [hw_im]; field_simp [hk.ne']
      rw [this]; exact mul_pos hk hw_im_pos
    exact ⟨⟨hd, by rwa [abs_of_pos hθ_pos], hr1, hr2⟩, hz_im⟩

private lemma omegaUpper_coe_of_neg_nonempty {k γ : ℝ} (hk : 0 < k) :
    (omegaUpper (k : WithTop ℝ) γ).Nonempty := by
  have hk0 : (k : WithTop ℝ) ≠ 0 := by simp [hk.ne']
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_omegaDomain (k : WithTop ℝ) γ) 0
    (zero_mem_omegaDomain hk0 γ)
  refine ⟨((δ / 2 : ℝ) : ℂ) * Complex.I, hsub ?_, by simp; linarith⟩
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

private lemma isPreconnected_omegaUpper_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1)
    (hγ : γ < 0) : IsPreconnected (omegaUpper (k : WithTop ℝ) γ) := by
  set a := γ * k
  set θs := omegaThetaStarNeg k a
  have ha : a < 0 := mul_neg_of_neg_of_pos hγ hk
  obtain ⟨hθs, _, _, _, hIoo, _⟩ := omegaThetaStarNeg_spec hk hk1 ha
  have hθs_min : θs < min Real.pi (Real.pi / k) := hθs.2.trans (pi_div_add1_lt_min' hk)
  have hmin_pos : 0 < min Real.pi (Real.pi / k) := lt_min Real.pi_pos (div_pos Real.pi_pos hk)
  have hb_cont : ContinuousOn (polarB k a) (Ioo 0 θs) :=
    (continuousOn_polarB_Ioo hk).mono fun θ hθ ↦
      ⟨by linarith [hθ.1, hmin_pos], hθ.2.trans hθs_min⟩
  have hD_cont : ContinuousOn (polarDisc k a) (Ioo 0 θs) :=
    (show polarDisc k a = fun θ ↦ polarB k a θ ^ 2 - 4 * a * (a - 1) from
      funext (polarDisc_def k a)) ▸ (hb_cont.pow 2).sub continuousOn_const
  have hrp_cont : ContinuousOn (polarRPlus k a) (Ioo 0 θs) :=
    (show polarRPlus k a = _ from funext (polarRPlus_def k a)) ▸
      (hb_cont.neg.add (Real.continuous_sqrt.comp_continuousOn hD_cont)).div_const (2 * a)
  have hrm_cont : ContinuousOn (polarRMinus k a) (Ioo 0 θs) :=
    (show polarRMinus k a = _ from funext (polarRMinus_def k a)) ▸
      (hb_cont.neg.sub (Real.continuous_sqrt.comp_continuousOn hD_cont)).div_const (2 * a)
  let Φ : ℝ × ℝ → ℂ := fun p ↦
    (k : ℂ) * ((((1 - p.2) * polarRPlus k a p.1 + p.2 * polarRMinus k a p.1 : ℝ) : ℂ) *
      Complex.exp ((p.1 : ℂ) * Complex.I) - 1)
  have hr_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      (1 - p.2) * polarRPlus k a p.1 + p.2 * polarRMinus k a p.1) (Ioo 0 θs ×ˢ Ioo 0 1) :=
    ((continuousOn_const.sub continuousOn_snd).mul
      (hrp_cont.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1)).add
      (continuousOn_snd.mul (hrm_cont.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1))
  have hΦ_cont : ContinuousOn Φ (Ioo 0 θs ×ˢ Ioo 0 1) :=
    continuousOn_const.mul (((Complex.continuous_ofReal.comp_continuousOn hr_cont).mul
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).continuousOn)).sub
      continuousOn_const)
  have himg : Φ '' (Ioo 0 θs ×ˢ Ioo 0 1) = omegaUpper (k : WithTop ℝ) γ := by
    rw [omegaUpper_coe_of_neg_eq hk hk1 hγ]
    ext z; simp only [mem_image, mem_prod, mem_Ioo, Prod.exists, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨θ, t, ⟨hθ, ht0, ht1⟩, rfl⟩
      obtain ⟨hrp_pos, hlt⟩ := hIoo θ hθ
      let r : ℝ := (1 - t) * polarRPlus k a θ + t * polarRMinus k a θ
      have hr_pos : 0 < r := by nlinarith
      have hθ_pi : θ ∈ Ioo (-Real.pi) Real.pi :=
        ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.trans (hθs_min.trans_le (min_le_left _ _))⟩
      obtain ⟨_, hnorm, harg⟩ := shift_of_polar hk hr_pos hθ_pi
      have hz_im_ne : (Φ (θ, t)).im ≠ 0 := by
        dsimp [Φ]; rw [(polar_re_im k r θ).2]
        exact mul_ne_zero (mul_pos hk hr_pos).ne'
          (Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ_pi.2⟩).ne'
      have hγz_ne : 1 + (γ : ℂ) * Φ (θ, t) ≠ 0 := fun h0 ↦ by
        have him := congr_arg Complex.im h0
        simp only [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, zero_add,
          Complex.zero_im] at him
        exact hz_im_ne ((mul_eq_zero.mp him).resolve_left hγ.ne)
      have hdom := (mem_domainF_coe_iff_of_shiftedPolar hk (by dsimp [Φ]; rw [hnorm]; exact hr_pos)
        (by dsimp [Φ]; rw [harg]; exact abs_lt.mpr hθ_pi)).mpr hγz_ne
      dsimp [Φ] at hdom hnorm harg ⊢
      rw [harg, hnorm]
      exact ⟨hdom, hθ, by nlinarith, by nlinarith⟩
    · rintro ⟨_, hθ, hr1, hr2⟩
      set θ := (1 + z / (k : ℂ)).arg
      obtain ⟨hrp_pos, hlt⟩ := hIoo θ hθ
      have hr_pos : 0 < ‖1 + z / (k : ℂ)‖ := hrp_pos.trans hr1
      have hdiff : 0 < polarRMinus k a θ - polarRPlus k a θ := sub_pos.mpr hlt
      refine ⟨θ, (‖1 + z / (k : ℂ)‖ - polarRPlus k a θ) / (polarRMinus k a θ - polarRPlus k a θ),
        ⟨hθ, div_pos (sub_pos.mpr hr1) hdiff, (div_lt_one hdiff).mpr (by linarith)⟩, ?_⟩
      dsimp [Φ]
      have hcomb : (1 - (‖1 + z / (k : ℂ)‖ - polarRPlus k a θ) /
          (polarRMinus k a θ - polarRPlus k a θ)) * polarRPlus k a θ +
          (‖1 + z / (k : ℂ)‖ - polarRPlus k a θ) / (polarRMinus k a θ - polarRPlus k a θ) *
          polarRMinus k a θ = ‖1 + z / (k : ℂ)‖ := by field_simp [hdiff.ne']; ring
      rw [hcomb]; exact (z_eq_of_shift hk z).symm
  exact himg ▸ (isPreconnected_Ioo.prod isPreconnected_Ioo).image Φ hΦ_cont

/-- Shifted-polar factorization of $\mathrm{Im}\,f_{\kappa,\gamma}(z)$ for finite
$\kappa > 0$ when $\theta = \arg(1 + z/\kappa) \in (0, \min(\pi, \pi/\kappa))$:
$$\mathrm{Im}\,f_{\kappa,\gamma}(z) = \frac{r^\kappa \sin(\kappa\theta)\,\kappa}
  {|1 + \gamma z|^2}\bigl(a r^2 + b(\theta) r + (a - 1)\bigr).$$ -/
theorem tsallisFun_coe_im_polar {k γ : ℝ} (hk : 0 < k) {z : ℂ}
    (hz : z ∈ domainF (k : WithTop ℝ) γ) (hr : 0 < ‖1 + z / (k : ℂ)‖)
    (hθ : (1 + z / (k : ℂ)).arg ∈ Ioo 0 (min Real.pi (Real.pi / k))) :
    (tsallisFun (k : WithTop ℝ) γ z).im =
      (‖1 + z / (k : ℂ)‖ ^ k * Real.sin (k * (1 + z / (k : ℂ)).arg) * k /
        ‖1 + (γ : ℂ) * z‖ ^ 2) *
        ((γ * k) * ‖1 + z / (k : ℂ)‖ ^ 2 +
          polarB k (γ * k) (1 + z / (k : ℂ)).arg * ‖1 + z / (k : ℂ)‖ + (γ * k - 1)) := by
  set r := ‖1 + z / (k : ℂ)‖
  set θ := (1 + z / (k : ℂ)).arg
  have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, hθ.2.trans_le (min_le_left _ _)⟩
  have hsin_kθ : Real.sin (k * θ) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk hθ.1,
      mul_comm θ k ▸ (lt_div_iff₀ hk).mp (hθ.2.trans_le (min_le_right _ _))⟩).ne'
  have hz_eq : z = (k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1) :=
    z_eq_of_shift hk z
  have hγz : 1 + (γ : ℂ) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) ≠ 0 := by
    rw [Complex.re_add_im]
    exact (mem_domainF_coe_iff_of_shiftedPolar hk hr
      (abs_lt.mpr ⟨by linarith [Real.pi_pos, hθ.1], hθ_pi.2⟩)).mp hz
  have hw_ne : 1 + ((z.re : ℂ) + (z.im : ℂ) * Complex.I) / (k : ℂ) ≠ 0 := by
    rw [Complex.re_add_im]; exact norm_pos_iff.mp hr
  have hnorm_w : (1 + z.re / k) ^ 2 + (z.im / k) ^ 2 = r ^ 2 := by
    dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply, (shift_re_im k z).1, (shift_re_im k z).2]
    ring
  have hnorm_den : (1 + γ * z.re) ^ 2 + γ ^ 2 * z.im ^ 2 = ‖1 + (γ : ℂ) * z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.add_im,
      Complex.one_im, zero_add, Complex.im_ofReal_mul]; ring
  have harg_eq : argShift k z.re z.im = θ := by rw [argShift_def, Complex.re_add_im]
  have hF_pol : implicitFOffAxis (k : WithTop ℝ) γ z.re z.im =
      k * ((γ * k) * r ^ 2 + polarB k (γ * k) θ * r + (γ * k - 1)) := by
    conv_lhs => rw [congr_arg Complex.re hz_eq, congr_arg Complex.im hz_eq]
    exact implicitFOffAxis_polar_eq (γ := γ) hk hr hθ_pi
  conv_lhs =>
    rw [← Complex.re_add_im z, tsallisFun_im_eq hw_ne hγz, hnorm_w,
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le,
      show ((2 : ℕ) : ℝ) * (k / 2) = k by norm_num; ring, hnorm_den, harg_eq]
  have himp : (z.re + γ * z.re ^ 2 + γ * z.im ^ 2) * Real.sin (k * θ) + z.im * Real.cos (k * θ) =
      Real.sin (k * θ) * implicitFOffAxis (k : WithTop ℝ) γ z.re z.im := by
    rw [implicitFOffAxis_coe, harg_eq]; field_simp [hsin_kθ]
  rw [himp, hF_pol, show γ * k = k * γ by ring, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma < 0$, $f_{\kappa,\gamma}$ maps
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ into $\mathbb{C}^+$. -/
theorem mapsTo_omegaUpper_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    Set.MapsTo (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} := by
  intro z hz
  rw [omegaUpper_coe_of_neg_eq hk hk1 hγ] at hz
  obtain ⟨hd, ⟨hθ_pos, hθ_lt⟩, hr1, hr2⟩ := hz
  set a := γ * k
  have ha : a < 0 := mul_neg_of_neg_of_pos hγ hk
  obtain ⟨hθs, _, _, hIco, _, _⟩ := omegaThetaStarNeg_spec hk hk1 ha
  have hθ_min : (1 + z / (k : ℂ)).arg ∈ Ioo 0 (min Real.pi (Real.pi / k)) :=
    ⟨hθ_pos, hθ_lt.trans (hθs.2.trans (pi_div_add1_lt_min' hk))⟩
  have hr_pos : 0 < ‖1 + z / (k : ℂ)‖ := (hIco _ ⟨hθ_pos.le, hθ_lt⟩).2.trans hr1
  have hD_pos : 0 < polarDisc k a (1 + z / (k : ℂ)).arg := (hIco _ ⟨hθ_pos.le, hθ_lt⟩).1
  have hsq : Real.sqrt (polarDisc k a (1 + z / (k : ℂ)).arg) ^ 2 =
      polarB k a (1 + z / (k : ℂ)).arg ^ 2 - 4 * a * (a - 1) := by
    rw [Real.sq_sqrt hD_pos.le, polarDisc_def]
  have hfac : a * ‖1 + z / (k : ℂ)‖ ^ 2 + polarB k a (1 + z / (k : ℂ)).arg * ‖1 + z / (k : ℂ)‖ +
      (a - 1) = a * (‖1 + z / (k : ℂ)‖ - polarRPlus k a (1 + z / (k : ℂ)).arg) *
        (‖1 + z / (k : ℂ)‖ - polarRMinus k a (1 + z / (k : ℂ)).arg) := by
    rw [polarRPlus_def, polarRMinus_def]; field_simp [ha.ne]; linear_combination hsq
  have hquad_pos : 0 < a * ‖1 + z / (k : ℂ)‖ ^ 2 +
      polarB k a (1 + z / (k : ℂ)).arg * ‖1 + z / (k : ℂ)‖ + (a - 1) := by
    rw [hfac, mul_assoc]
    exact mul_pos_of_neg_of_neg ha (mul_neg_of_pos_of_neg (sub_pos.mpr hr1) (sub_neg.mpr hr2))
  have hsin_kθ : 0 < Real.sin (k * (1 + z / (k : ℂ)).arg) :=
    Real.sin_pos_of_mem_Ioo ⟨mul_pos hk hθ_min.1,
      mul_comm (1 + z / (k : ℂ)).arg k ▸ (lt_div_iff₀ hk).mp (hθ_min.2.trans_le (min_le_right _ _))⟩
  have hden_pos : 0 < ‖1 + (γ : ℂ) * z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr ((mem_domainF_coe_iff_of_shiftedPolar hk hr_pos
      (abs_lt.mpr ⟨by linarith [Real.pi_pos, hθ_min.1],
        hθ_min.2.trans_le (min_le_left _ _)⟩)).mp hd))
  rw [Set.mem_ofPred_eq, tsallisFun_coe_im_polar hk hd hr_pos hθ_min]
  exact mul_pos (div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hr_pos k) hsin_kθ) hk) hden_pos)
    hquad_pos

private lemma closure_sublevel_subset_omegaUpper_coe_of_neg {k γ ε M : ℝ} (hk : 0 < k)
    (hk1 : k ≠ 1) (hγ : γ < 0) (hε : 0 < ε) (hM : 0 < M) :
    let S := {z ∈ omegaUpper (k : WithTop ℝ) γ |
      ε ≤ (tsallisFun (k : WithTop ℝ) γ z).im ∧ ‖tsallisFun (k : WithTop ℝ) γ z‖ ≤ M}
    closure S ⊆ omegaUpper (k : WithTop ℝ) γ := by
  intro S z₀ hz₀
  set a := γ * k
  set θs := omegaThetaStarNeg k a
  have ha : a < 0 := mul_neg_of_neg_of_pos hγ hk
  obtain ⟨hθs, hDs0, _, hIco, _, _⟩ := omegaThetaStarNeg_spec hk hk1 ha
  have hθs_min : θs < min Real.pi (Real.pi / k) := hθs.2.trans (pi_div_add1_lt_min' hk)
  have hθs_pi : θs < Real.pi := hθs_min.trans_le (min_le_left _ _)
  have him_nn : 0 ≤ z₀.im := closure_minimal (fun (_ : ℂ) (hz : _ ∈ S) ↦ hz.1.2.le)
    (isClosed_le continuous_const Complex.continuous_im) hz₀
  have hS_sub : S ⊆ omegaDomain (k : WithTop ℝ) γ := fun _ hz ↦ hz.1.1
  have hz₀_ne_k : z₀ ≠ -(k : ℂ) := fun heq ↦
    (omegaDomain_coe_of_neg_frontier hk hk1 hγ).2.2.2 (heq ▸ closure_mono hS_sub hz₀)
  have hr₀_pos : 0 < ‖1 + z₀ / (k : ℂ)‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ hz₀_ne_k ?_
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have h0' := h0; field_simp [hkC] at h0'
    exact eq_of_sub_eq_zero (by linear_combination h0')
  have hθ₀_abs_le : |(1 + z₀ / (k : ℂ)).arg| ≤ θs := by
    refine abs_arg_le_of_mem_closure hk hθs_pi.le (fun u hu ↦ ?_) hr₀_pos (closure_mono hS_sub hz₀)
    have hu' := hu
    rw [omegaDomain_coe_of_neg hk hk1 hγ] at hu'
    exact hu'.2.1
  have hγz₀_ne : 1 + (γ : ℂ) * z₀ ≠ 0 := by
    intro hpole
    let p : ℝ := -1 / γ
    have hp_pos : 0 < p := by
      dsimp [p]; rw [show -1 / γ = 1 / (-γ) by ring]; exact div_pos one_pos (neg_pos.mpr hγ)
    have hkp : 0 < 1 + p / k := by positivity
    have hz₀_eq : z₀ = (p : ℂ) := by
      have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne
      dsimp [p]; push_cast; exact eq_of_sub_eq_zero (by field_simp [hγC]; linear_combination hpole)
    have hw_slit : 1 + z₀ / (k : ℂ) ∈ Complex.slitPlane := by
      rw [hz₀_eq, ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_mem_slitPlane.mpr hkp
    have hnum_ne : z₀ * (1 + z₀ / (k : ℂ)) ^ (k : ℂ) ≠ 0 := by
      refine mul_ne_zero (by rw [hz₀_eq, Complex.ofReal_ne_zero]; exact hp_pos.ne') ?_
      rw [ne_eq, Complex.cpow_eq_zero_iff]
      exact fun h ↦ (Complex.slitPlane_ne_zero hw_slit) h.1
    let c : ℝ := ‖z₀ * (1 + z₀ / (k : ℂ)) ^ (k : ℂ)‖ / 2
    have hc : 0 < c := half_pos (norm_pos_iff.mpr hnum_ne)
    let B : ℝ := M + 1
    have hB : 0 < B := by positivity
    have hcont_lin : ContinuousAt (fun w : ℂ ↦ 1 + w / (k : ℂ)) z₀ :=
      (by fun_prop : Continuous fun w : ℂ ↦ 1 + w / (k : ℂ)).continuousAt
    have hcont_pow : ContinuousAt (fun w : ℂ ↦ (1 + w / (k : ℂ)) ^ (k : ℂ)) z₀ :=
      (Complex.hasStrictDerivAt_cpow_const hw_slit).hasDerivAt.continuousAt.comp
        (f := fun w : ℂ ↦ 1 + w / (k : ℂ)) hcont_lin
    have hcont_num : ContinuousAt (fun w : ℂ ↦ ‖w * (1 + w / (k : ℂ)) ^ (k : ℂ)‖) z₀ :=
      (continuousAt_id.mul hcont_pow).norm
    have hcont_den : ContinuousAt (fun w : ℂ ↦ ‖1 + (γ : ℂ) * w‖) z₀ :=
      (by fun_prop : Continuous fun w : ℂ ↦ ‖1 + (γ : ℂ) * w‖).continuousAt
    have hc_lt : c < ‖z₀ * (1 + z₀ / (k : ℂ)) ^ (k : ℂ)‖ := by
      dsimp [c]; have := norm_pos_iff.mpr hnum_ne; linarith
    have hev1 := hcont_num.eventually (lt_mem_nhds hc_lt)
    have hev2 := hcont_den.eventually (gt_mem_nhds (show ‖1 + (γ : ℂ) * z₀‖ < c / B by
      rw [hpole, norm_zero]; exact div_pos hc hB))
    obtain ⟨z, ⟨hz1, hz2⟩, hzS⟩ := mem_closure_iff_nhds.mp hz₀ _ (hev1.and hev2)
    have hden_pos : 0 < ‖1 + (γ : ℂ) * z‖ :=
      norm_pos_iff.mpr ((mem_domainF_coe_iff_of_shiftedPolar hk
        (by have := hzS.1; rw [omegaUpper_coe_of_neg_eq hk hk1 hγ] at this
            exact (hIco _ ⟨this.2.1.1.le, this.2.1.2⟩).2.trans this.2.2.1)
        (by have := hzS.1; rw [omegaUpper_coe_of_neg_eq hk hk1 hγ] at this
            rw [abs_of_pos this.2.1.1]; exact this.2.1.2.trans hθs_pi)).mp
        (omegaUpper_subset_domainF (k : WithTop ℝ) γ hzS.1))
    have hfn : ‖tsallisFun (k : WithTop ℝ) γ z‖ =
        ‖z * (1 + z / (k : ℂ)) ^ (k : ℂ)‖ / ‖1 + (γ : ℂ) * z‖ := by
      rw [tsallisFun_coe, div_mul_eq_mul_div, norm_div]
    have hgt_B : B < ‖tsallisFun (k : WithTop ℝ) γ z‖ := by
      rw [hfn, lt_div_iff₀ hden_pos]; have := (lt_div_iff₀' hB).mp hz2; linarith
    linarith [hzS.2.2]
  have hz₀_dom : z₀ ∈ domainF (k : WithTop ℝ) γ :=
    (mem_domainF_coe_iff_of_shiftedPolar hk hr₀_pos (hθ₀_abs_le.trans_lt hθs_pi)).mpr hγz₀_ne
  have hcont_im : ContinuousAt (fun w : ℂ ↦ (tsallisFun (k : WithTop ℝ) γ w).im) z₀ :=
    Complex.continuous_im.continuousAt.comp
      ((differentiableOn_tsallisFun (k : WithTop ℝ) γ).continuousOn.continuousAt
        ((isOpen_domainF (k : WithTop ℝ) γ).mem_nhds hz₀_dom))
  have him_ge_ε : ε ≤ (tsallisFun (k : WithTop ℝ) γ z₀).im := by
    by_contra! hlt
    obtain ⟨z, hz_lt, hzS⟩ := mem_closure_iff_nhds.mp hz₀ _ (hcont_im.eventually (gt_mem_nhds hlt))
    exact not_le.mpr hz_lt hzS.2.1
  have hz₀_im_ne : z₀.im ≠ 0 := fun h0 ↦ by
    have hzeq : z₀ = (z₀.re : ℂ) := Complex.ext rfl (by simpa using h0)
    have him0 : (tsallisFun (k : WithTop ℝ) γ z₀).im = 0 := by
      conv_lhs => rw [hzeq]
      exact tsallisFun_ofReal_im_eq_zero (hzeq ▸ hz₀_dom)
    linarith
  have hz₀_im_pos : 0 < z₀.im := lt_of_le_of_ne him_nn hz₀_im_ne.symm
  have hθ₀_pos : 0 < (1 + z₀ / (k : ℂ)).arg := by
    have hsin_pos : 0 < Real.sin (1 + z₀ / (k : ℂ)).arg := by
      rw [Complex.sin_arg]; exact div_pos ((shift_re_im k z₀).2 ▸ div_pos hz₀_im_pos hk) hr₀_pos
    by_contra! hle
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le]
  have hθ₀_le : (1 + z₀ / (k : ℂ)).arg ≤ θs := abs_of_pos hθ₀_pos ▸ hθ₀_abs_le
  have hθ₀_min : (1 + z₀ / (k : ℂ)).arg ∈ Ioo 0 (min Real.pi (Real.pi / k)) :=
    ⟨hθ₀_pos, hθ₀_le.trans_lt hθs_min⟩
  have hquad_pos : 0 < a * ‖1 + z₀ / (k : ℂ)‖ ^ 2 +
      polarB k a (1 + z₀ / (k : ℂ)).arg * ‖1 + z₀ / (k : ℂ)‖ + (a - 1) := by
    have hprod_pos : 0 < (tsallisFun (k : WithTop ℝ) γ z₀).im := hε.trans_le him_ge_ε
    rw [tsallisFun_coe_im_polar hk hz₀_dom hr₀_pos hθ₀_min] at hprod_pos
    have hsin_kθ : 0 < Real.sin (k * (1 + z₀ / (k : ℂ)).arg) :=
      Real.sin_pos_of_mem_Ioo ⟨mul_pos hk hθ₀_pos, mul_comm (1 + z₀ / (k : ℂ)).arg k ▸
        (lt_div_iff₀ hk).mp (hθ₀_min.2.trans_le (min_le_right _ _))⟩
    have hfac_pos : 0 < ‖1 + z₀ / (k : ℂ)‖ ^ k * Real.sin (k * (1 + z₀ / (k : ℂ)).arg) * k /
        ‖1 + (γ : ℂ) * z₀‖ ^ 2 :=
      div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hr₀_pos k) hsin_kθ) hk)
        (sq_pos_of_pos (norm_pos_iff.mpr hγz₀_ne))
    exact pos_of_mul_pos_right hprod_pos hfac_pos.le
  have hθ₀_lt : (1 + z₀ / (k : ℂ)).arg < θs := lt_of_le_of_ne hθ₀_le fun heq ↦ by
    have hDz0 : polarDisc k a (1 + z₀ / (k : ℂ)).arg = 0 := heq ▸ hDs0
    have hle0 : a * ‖1 + z₀ / (k : ℂ)‖ ^ 2 +
        polarB k a (1 + z₀ / (k : ℂ)).arg * ‖1 + z₀ / (k : ℂ)‖ + (a - 1) ≤ 0 := by
      rw [show a * ‖1 + z₀ / (k : ℂ)‖ ^ 2 + polarB k a (1 + z₀ / (k : ℂ)).arg *
          ‖1 + z₀ / (k : ℂ)‖ + (a - 1) = a * (‖1 + z₀ / (k : ℂ)‖ + polarB k a
            (1 + z₀ / (k : ℂ)).arg / (2 * a)) ^ 2 -
            polarDisc k a (1 + z₀ / (k : ℂ)).arg / (4 * a) by
          rw [polarDisc_def]; field_simp [ha.ne]; ring, hDz0, zero_div, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg _)
    linarith
  have hD_pos : 0 < polarDisc k a (1 + z₀ / (k : ℂ)).arg := (hIco _ ⟨hθ₀_pos.le, hθ₀_lt⟩).1
  have hsq : Real.sqrt (polarDisc k a (1 + z₀ / (k : ℂ)).arg) ^ 2 =
      polarB k a (1 + z₀ / (k : ℂ)).arg ^ 2 - 4 * a * (a - 1) := by
    rw [Real.sq_sqrt hD_pos.le, polarDisc_def]
  have hfac : a * ‖1 + z₀ / (k : ℂ)‖ ^ 2 + polarB k a (1 + z₀ / (k : ℂ)).arg *
      ‖1 + z₀ / (k : ℂ)‖ + (a - 1) =
      a * (‖1 + z₀ / (k : ℂ)‖ - polarRPlus k a (1 + z₀ / (k : ℂ)).arg) *
        (‖1 + z₀ / (k : ℂ)‖ - polarRMinus k a (1 + z₀ / (k : ℂ)).arg) := by
    rw [polarRPlus_def, polarRMinus_def]; field_simp [ha.ne]; linear_combination hsq
  have hlt_roots :
      polarRPlus k a (1 + z₀ / (k : ℂ)).arg < polarRMinus k a (1 + z₀ / (k : ℂ)).arg := by
    have hs := Real.sqrt_pos.mpr hD_pos
    rw [polarRPlus_def, polarRMinus_def, div_eq_mul_inv _ (2 * a), div_eq_mul_inv _ (2 * a)]
    exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr (by linarith))
  have hband : polarRPlus k a (1 + z₀ / (k : ℂ)).arg < ‖1 + z₀ / (k : ℂ)‖ ∧
      ‖1 + z₀ / (k : ℂ)‖ < polarRMinus k a (1 + z₀ / (k : ℂ)).arg := by
    rw [hfac, mul_assoc] at hquad_pos
    rcases mul_neg_iff.mp (neg_of_mul_pos_right hquad_pos ha.le) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith, by linarith⟩
    · exfalso; linarith
  rw [omegaUpper_coe_of_neg_eq hk hk1 hγ]
  exact ⟨hz₀_dom, ⟨hθ₀_pos, hθ₀_lt⟩, hband.1, hband.2⟩

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma < 0$, $f_{\kappa,\gamma}$ maps
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ bijectively onto $\mathbb{C}^+$. -/
theorem bijOn_omegaUpper_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ) {w : ℂ | 0 < w.im} :=
  bijOn_omegaUpper_of_proper
    (omegaUpper_coe_of_neg_nonempty hk)
    (isPreconnected_omegaUpper_coe_of_neg hk hk1 hγ)
    (mapsTo_omegaUpper_coe_of_neg hk hk1 hγ)
    (fun _ hz ↦ deriv_tsallisFun_ne_zero_of_gamma_nonpos hγ.le
      (omegaUpper_subset_domainF (k : WithTop ℝ) γ hz) hz.2.ne')
    (fun _ hε _ hM ↦ ⟨(isBounded_omegaDomain_coe_of_neg hk hk1 hγ).subset fun _ hz ↦ hz.1.1,
      closure_sublevel_subset_omegaUpper_coe_of_neg hk hk1 hγ hε hM⟩)

private lemma injOn_real_omegaDomain_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1)
    (hγ : γ < 0) :
    Set.InjOn (tsallisFun (k : WithTop ℝ) γ) {z ∈ omegaDomain (k : WithTop ℝ) γ | z.im = 0} := by
  intro z₁ ⟨hz₁, him₁⟩ z₂ ⟨hz₂, him₂⟩ heq
  have hz₁_eq : z₁ = (z₁.re : ℂ) := Complex.ext rfl (by simpa using him₁)
  have hz₂_eq : z₂ = (z₂.re : ℂ) := Complex.ext rfl (by simpa using him₂)
  rw [hz₁_eq] at hz₁ heq; rw [hz₂_eq] at hz₂ heq
  have hpos_of_mem : ∀ x : ℝ, (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ →
      0 < 1 + x / k := fun x hx ↦ by
    have hx' : x ∈ {t : ℝ | (t : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} := hx
    rw [realSlice_coe_of_neg hk hk1 hγ] at hx'
    obtain ⟨_, _, _, _, hnegk, hα1, hpole, _, _, _, _, _, _, _, _⟩ :=
      quadAlpha_polar0_and_bounds hk hk1 hγ
    have hlt : -k < x := hx'.elim (fun h ↦ hnegk.trans h.1)
      (fun h ↦ (hnegk.trans (hα1.trans hpole)).trans h.1)
    rw [show 1 + x / k = (x + k) / k by field_simp [hk.ne']; ring]
    exact div_pos (by linarith) hk
  have hre_eq : fRealCoe k γ z₁.re = fRealCoe k γ z₂.re := by
    have h := congr_arg Complex.re heq
    rwa [tsallisFun_coe_ofReal_of_pos (γ := γ) (hpos_of_mem z₁.re hz₁),
      tsallisFun_coe_ofReal_of_pos (γ := γ) (hpos_of_mem z₂.re hz₂), Complex.ofReal_re,
      Complex.ofReal_re] at h
  have hxeq := (image_and_injOn_real_coe_of_neg hk hk1 hγ).2 hz₁ hz₂ hre_eq
  rw [hz₁_eq, hz₂_eq, hxeq]

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma < 0$, $f_{\kappa,\gamma}$ maps the
principal domain $\Omega_{\kappa,\gamma}$ bijectively onto
$\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem bijOn_omegaDomain_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaDomain (k : WithTop ℝ) γ)
      (slitComplement (k : WithTop ℝ) γ) :=
  (bijOn_omegaDomain_and_hasMainBranch (by simp [hk.ne']) (isClosed_cutSetS_coe_of_neg hk hk1 hγ)
    (injOn_real_omegaDomain_coe_of_neg hk hk1 hγ) (bijOn_omegaUpper_coe_of_neg hk hk1 hγ)).1

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma < 0$, the main branch $W_{\kappa,\gamma}$
exists on $\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem hasMainBranch_coe_of_neg {k γ : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hγ : γ < 0) :
    HasMainBranch (k : WithTop ℝ) γ :=
  (bijOn_omegaDomain_and_hasMainBranch (by simp [hk.ne']) (isClosed_cutSetS_coe_of_neg hk hk1 hγ)
    (injOn_real_omegaDomain_coe_of_neg hk hk1 hγ) (bijOn_omegaUpper_coe_of_neg hk hk1 hγ)).2.1

end Papers.arxiv_2011_06199
