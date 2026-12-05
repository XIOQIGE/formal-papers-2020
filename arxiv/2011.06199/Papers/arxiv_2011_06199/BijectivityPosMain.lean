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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real Cut Set, Upper-Half-Plane Bijectivity, and Main Branch for Nonnegative Coupling

Complete Section 4.2(1)–(2) and Lemma 4.4(1)–(2) analysis of $f_{\kappa,\gamma}$ for finite
$\kappa > 0$ ($\kappa \neq 1$) in both positive-existence regimes ($\gamma = 0$, and $\kappa > 1$,
$\gamma > 0$, $\Delta_{\kappa,\gamma} \ge 0$) from Hideto Nakashima and Piotr Graczyk, *Analysis
on Lambert-Tsallis functions* (`arXiv:2011.06199v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06199.realSlice_coe_zero`,
  `Papers.arxiv_2011_06199.tsallisFun_coe_zero_quadAlpha2_neg`,
  `Papers.arxiv_2011_06199.cutSetS_coe_zero`,
  `Papers.arxiv_2011_06199.isClosed_cutSetS_coe_zero`: exact real slice $(\alpha_2, \infty)$,
  negative critical value $f_{\kappa,0}(\alpha_2) < 0$, and closed real cut ray
  $\mathcal{S} = (-\infty, f_{\kappa,0}(\alpha_2)]$ for $\kappa > 0$ ($\kappa \neq 1$) and
  $\gamma = 0$.
* `Papers.arxiv_2011_06199.realSlice_coe_of_gt_one_pos_disc_nonneg`,
  `Papers.arxiv_2011_06199.tsallisFun_coe_quadAlpha2_neg_of_gt_one_pos_disc_nonneg`,
  `Papers.arxiv_2011_06199.cutSetS_coe_of_gt_one_pos_disc_nonneg`,
  `Papers.arxiv_2011_06199.isClosed_cutSetS_coe_of_gt_one_pos_disc_nonneg`,
  `Papers.arxiv_2011_06199.lemma_cutSetS_coe_pos_endpoint_counterexample`: exact real slice,
  negative critical value $f_{\kappa,\gamma}(\alpha_2) < 0$, closed real cut ray
  $\mathcal{S} = (-\infty, f_{\kappa,\gamma}(\alpha_2)]$ for $\kappa > 1$, $\gamma > 0$,
  $\Delta_{\kappa,\gamma} \ge 0$, and endpoint witness for Lemma 4.4(1)–(2).
* `Papers.arxiv_2011_06199.omegaUpper_coe_zero_eq`,
  `Papers.arxiv_2011_06199.omegaUpper_coe_of_gt_one_pos_disc_nonneg_eq`,
  `Papers.arxiv_2011_06199.mapsTo_omegaUpper_coe_zero`,
  `Papers.arxiv_2011_06199.mapsTo_omegaUpper_coe_of_gt_one_pos_disc_nonneg`,
  `Papers.arxiv_2011_06199.bijOn_omegaUpper_coe_zero`,
  `Papers.arxiv_2011_06199.bijOn_omegaUpper_coe_of_gt_one_pos_disc_nonneg`,
  `Papers.arxiv_2011_06199.bijOn_omegaDomain_coe_zero`,
  `Papers.arxiv_2011_06199.hasMainBranch_coe_zero`,
  `Papers.arxiv_2011_06199.bijOn_omegaDomain_coe_of_gt_one_pos_disc_nonneg`,
  `Papers.arxiv_2011_06199.hasMainBranch_coe_of_gt_one_pos_disc_nonneg`,
  `Papers.arxiv_2011_06199.hasMainBranch_coe_nonneg_of_gt_one`: shifted-polar descriptions of
  $\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$, proper-covering bijectivity onto $\mathbb{C}^+$ and
  $\mathbb{C} \setminus \overline{\mathcal{S}}$, and existence of the main branch
  $W_{\kappa,\gamma}$.

## Source correspondence

* Section 4.2, Lemma 4.4(1)–(2) and upper-half-plane bijectivity for Cases (1) and (2)
  (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 2030–2160).

## Formalization notes

* In `arXiv:2011.06199v1`, equation (5) (lines 281–284) defines
  $\mathcal{S} := \mathbb{R} \setminus f_{\kappa,\gamma}(\Omega_{\kappa,\gamma} \cap \mathbb{R})$
  with open $\Omega_{\kappa,\gamma}$ excluding the critical point $\alpha_2$. Consequently, both
  for $\kappa > 0$ ($\kappa \neq 1$), $\gamma = 0$ and for $\kappa > 1$, $\gamma > 0$,
  $\Delta_{\kappa,\gamma} \ge 0$, the critical value $f_{\kappa,\gamma}(\alpha_2)$ belongs to
  $\mathcal{S}$, so $\mathcal{S} = (-\infty, f_{\kappa,\gamma}(\alpha_2)]$ rather than the open
  ray $(-\infty, f_{\kappa,\gamma}(\alpha_2))$ printed in Lemma 4.4(1)–(2) (lines 2034 and 2037);
  see `lemma_cutSetS_coe_pos_endpoint_counterexample`. Definition 1.1 uses
  $\overline{\mathcal{S}}$, so all main-branch claims in Theorem 1.2 are unaffected.
-/

public section

namespace Papers.arxiv_2011_06199

open Filter Function Set
open scoped Topology ComplexConjugate

/-! ### Part 1: Real Slice, Monotonicity, and Exact Cut Set $\mathcal{S}$ -/

private noncomputable def fRealPos (k γ x : ℝ) : ℝ := x / (1 + γ * x) * (1 + x / k) ^ k

private lemma tsallisFun_coe_ofReal_pos {k γ x : ℝ} (hx : 0 < 1 + x / k) :
    tsallisFun (k : WithTop ℝ) γ (x : ℂ) = ((fRealPos k γ x : ℝ) : ℂ) := by
  have hpow : (1 + (x : ℂ) / (k : ℂ)) ^ (k : ℂ) = (((1 + x / k) ^ k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow hx.le]
  rw [tsallisFun_coe, hpow]
  dsimp [fRealPos]; push_cast; rfl

private lemma continuousOn_fRealPos {k γ : ℝ} {s : Set ℝ}
    (hs_pos : ∀ x ∈ s, 0 < 1 + x / k) (hs_den : ∀ x ∈ s, 1 + γ * x ≠ 0) :
    ContinuousOn (fRealPos k γ) s :=
  (continuousOn_id.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    hs_den).mul fun x hx ↦
    ((Real.continuousAt_rpow_const (1 + x / k) k (Or.inl (hs_pos x hx).ne')).comp
      (f := fun t : ℝ ↦ 1 + t / k)
      (by fun_prop : Continuous fun t : ℝ ↦ 1 + t / k).continuousAt).continuousWithinAt

private lemma strictMonoOn_fRealPos {k γ : ℝ} {s : Set ℝ} (hk : 0 < k) (hconv : Convex ℝ s)
    (hs_pos : ∀ x ∈ s, 0 < 1 + x / k) (hs_den : ∀ x ∈ s, 1 + γ * x ≠ 0)
    (hs_q : ∀ x ∈ interior s, 0 < quadPolyReal k γ x) :
    StrictMonoOn (fRealPos k γ) s := by
  refine strictMonoOn_of_deriv_pos hconv (continuousOn_fRealPos hs_pos hs_den) fun x hx ↦ ?_
  have hpos := hs_pos x (interior_subset hx)
  have hd := hs_den x (interior_subset hx)
  have hderiv : HasDerivAt (fRealPos k γ)
      (quadPolyReal k γ x / (1 + γ * x) ^ 2 * (1 + x / k) ^ (k - 1)) x := by
    refine (hasDerivAt_tsallisFun_coe_ofReal_re hk hpos hd).congr_of_eventuallyEq ?_
    have hcont : Continuous (fun t : ℝ ↦ 1 + t / k) := by fun_prop
    filter_upwards [(hcont.continuousAt (x := x)).eventually (lt_mem_nhds hpos)] with t ht
    rw [tsallisFun_coe_ofReal_pos ht, Complex.ofReal_re]
  rw [hderiv.deriv]
  exact mul_pos (div_pos (hs_q x hx) (sq_pos_of_ne_zero hd)) (Real.rpow_pos_of_pos hpos _)

private lemma image_Ioi_eq_Ioi_of_mono_atTop {g : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn g (Ici a)) (hmono : StrictMonoOn g (Ici a))
    (htop : Tendsto g atTop atTop) : g '' Ioi a = Ioi (g a) := by
  refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hmono self_mem_Ici hx.le hx)
    fun y hy ↦ ?_
  obtain ⟨c, hac, hcy⟩ := ((eventually_gt_atTop a).and (htop.eventually_gt_atTop y)).exists
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hac.le (hcont.mono Icc_subset_Ici_self)
    ⟨hy.le, hcy.le⟩
  exact ⟨x, lt_of_le_of_ne hx.1 fun h ↦ hy.ne (h ▸ hgx), hgx⟩

private lemma tendsto_fRealPos_atTop_zero {k : ℝ} (hk : 0 < k) :
    Tendsto (fRealPos k 0) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro M
  filter_upwards [eventually_ge_atTop (max M 1)] with x hx
  have hx1 : 1 ≤ x := (le_max_right M 1).trans hx
  have hbase : 1 ≤ 1 + x / k := by linarith [div_pos (by linarith : (0 : ℝ) < x) hk]
  have hpow : 1 ≤ (1 + x / k) ^ k := Real.one_le_rpow hbase hk.le
  dsimp [fRealPos]; simp only [zero_mul, add_zero, div_one]
  nlinarith [le_max_left M 1]

private lemma tendsto_fRealPos_atTop_pos {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ) :
    Tendsto (fRealPos k γ) atTop atTop := by
  have hk0 : 0 < k := by linarith
  rw [Filter.tendsto_atTop]; intro M
  filter_upwards [eventually_ge_atTop (max (1 / γ) (2 * γ * k * max M 0))] with x hx
  have hx_inv : 1 / γ ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := (div_pos one_pos hγ).trans_le hx_inv
  have hγx : 1 ≤ γ * x := by
    have := mul_le_mul_of_nonneg_left hx_inv hγ.le
    rwa [mul_one_div_cancel hγ.ne'] at this
  have hden : 0 < 1 + γ * x := by linarith
  have hrat : 1 / (2 * γ) ≤ x / (1 + γ * x) := by
    rw [div_le_div_iff₀ (by positivity) hden]; nlinarith
  have hbase : 1 ≤ 1 + x / k := by linarith [div_pos hx_pos hk0]
  have hpow : x / k ≤ (1 + x / k) ^ k := by
    calc x / k ≤ 1 + x / k := by linarith
      _ = (1 + x / k) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + x / k) ^ k := Real.rpow_le_rpow_of_exponent_le hbase hk.le
  have hprod : 1 / (2 * γ) * (x / k) ≤ fRealPos k γ x :=
    mul_le_mul hrat hpow (div_pos hx_pos hk0).le (div_nonneg hx_pos.le hden.le)
  have hM' : max M 0 ≤ 1 / (2 * γ) * (x / k) := by
    have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx)
      (by positivity : 0 ≤ 1 / (2 * γ * k))
    have hEq : 1 / (2 * γ * k) * (2 * γ * k * max M 0) = max M 0 := by
      field_simp [hγ.ne', hk0.ne']
    have hEq2 : 1 / (2 * γ * k) * x = 1 / (2 * γ) * (x / k) := by ring
    linarith
  linarith [le_max_left M 0]

private lemma cutSetS_coe_eq_compl_image {k γ : ℝ}
    (hpos : ∀ x : ℝ, (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ → 0 < 1 + x / k) :
    cutSetS (k : WithTop ℝ) γ =
      (fRealPos k γ '' {x : ℝ | (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ})ᶜ := by
  ext y; simp only [mem_cutSetS_iff, mem_compl_iff, mem_image, Set.mem_ofPred_eq]
  refine ⟨fun hy ⟨x, hx, hfx⟩ ↦ hy ⟨x, hx, by rw [tsallisFun_coe_ofReal_pos (hpos x hx), hfx]⟩,
    fun hy ⟨x, hx, hfx⟩ ↦ ?_⟩
  have hre : (tsallisFun (k : WithTop ℝ) γ (x : ℂ)).re = y := by simp [hfx]
  rw [tsallisFun_coe_ofReal_pos (hpos x hx), Complex.ofReal_re] at hre
  exact hy ⟨x, hx, hre⟩

private lemma quadAlpha2_coe_zero_props {k : ℝ} (hk : 0 < k) :
    quadAlpha2 (k : WithTop ℝ) 0 = (((-(k / (k + 1)) : ℝ) : ℂ)) ∧
      (quadAlpha2 (k : WithTop ℝ) 0).re = -(k / (k + 1)) ∧
      (quadAlpha2 (k : WithTop ℝ) 0).re < 0 ∧
      1 + (quadAlpha2 (k : WithTop ℝ) 0).re / k = k / (k + 1) ∧
      0 < 1 + (quadAlpha2 (k : WithTop ℝ) 0).re / k := by
  have hk1 : 0 < k + 1 := by linarith
  have hc : quadAlpha2 (k : WithTop ℝ) 0 = (((-(k / (k + 1)) : ℝ) : ℂ)) := by
    rw [quadAlpha2_coe_zero]; push_cast; rw [neg_div]
  have hre : (quadAlpha2 (k : WithTop ℝ) 0).re = -(k / (k + 1)) := by
    rw [hc, Complex.ofReal_re]
  have hshift : 1 + (quadAlpha2 (k : WithTop ℝ) 0).re / k = k / (k + 1) := by
    rw [hre]; field_simp [hk.ne', hk1.ne']; ring
  exact ⟨hc, hre, by rw [hre]; exact neg_lt_zero.mpr (div_pos hk hk1), hshift,
    hshift.symm ▸ div_pos hk hk1⟩

/-- Real slice $\Omega_{\kappa,0} \cap \mathbb{R} = (\alpha_2, \infty) = (-\kappa/(\kappa+1),
\infty)$ for finite $\kappa > 0$ ($\kappa \neq 1$). -/
theorem realSlice_coe_zero {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    {x : ℝ | (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) 0} =
      Ioi (quadAlpha2 (k : WithTop ℝ) 0).re := by
  have hk1_pos : 0 < k + 1 := by linarith
  have hΘ_lt : Real.pi / (k + 1) < Real.pi :=
    (div_lt_iff₀ hk1_pos).mpr (by nlinarith [Real.pi_pos])
  obtain ⟨_, hα2_re, _, hα2_shift, hα2_pos⟩ := quadAlpha2_coe_zero_props hk
  ext x; rw [Set.mem_ofPred_eq, omegaDomain_coe_zero hk hk1, mem_Ioi]
  simp only [Set.mem_ofPred_eq]
  have hw_eq : 1 + (x : ℂ) / (k : ℂ) = ((1 + x / k : ℝ) : ℂ) := by push_cast; rfl
  constructor
  · rintro ⟨_, hθ, hr⟩
    have hkx_pos : 0 < 1 + x / k := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with h0 | hlt
      · rw [hw_eq, h0, Complex.ofReal_zero, Complex.arg_zero, norm_zero, polarRZero_zero] at hr
        linarith [div_pos hk hk1_pos]
      · rw [hw_eq, Complex.arg_eq_pi_iff.mpr ⟨hlt, rfl⟩, abs_of_pos Real.pi_pos] at hθ
        linarith
    have harg0 : (1 + (x : ℂ) / (k : ℂ)).arg = 0 := by
      rw [hw_eq, Complex.arg_ofReal_of_nonneg hkx_pos.le]
    have hnorm : ‖1 + (x : ℂ) / (k : ℂ)‖ = 1 + x / k := by
      rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg hkx_pos.le]
    rw [harg0, hnorm, polarRZero_zero] at hr
    exact (div_lt_div_iff_of_pos_right hk).mp (by linarith)
  · intro hx
    have hkx_gt : k / (k + 1) < 1 + x / k := by
      rw [← hα2_shift]; linarith [div_lt_div_of_pos_right hx hk]
    have hkx_pos : 0 < 1 + x / k := (div_pos hk hk1_pos).trans hkx_gt
    have harg0 : (1 + (x : ℂ) / (k : ℂ)).arg = 0 := by
      rw [hw_eq, Complex.arg_ofReal_of_nonneg hkx_pos.le]
    have hnorm : ‖1 + (x : ℂ) / (k : ℂ)‖ = 1 + x / k := by
      rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg hkx_pos.le]
    refine ⟨(mem_domainF_coe_iff_of_shiftedPolar hk (by rw [hnorm]; exact hkx_pos)
      (by rw [harg0, abs_zero]; exact Real.pi_pos)).mpr (by simp), ?_, ?_⟩
    · rw [harg0, abs_zero]; exact div_pos Real.pi_pos hk1_pos
    · rw [harg0, hnorm, polarRZero_zero]; exact hkx_gt

/-- For finite $\kappa > 0$, the critical value at $\gamma = 0$ is strictly negative:
$f_{\kappa,0}(\alpha_2) < 0$. -/
theorem tsallisFun_coe_zero_quadAlpha2_neg {k : ℝ} (hk : 0 < k) :
    (tsallisFun (k : WithTop ℝ) 0 (quadAlpha2 (k : WithTop ℝ) 0)).re < 0 := by
  obtain ⟨hc, _, hα2_neg, _, hα2_pos⟩ := quadAlpha2_coe_zero_props hk
  have hc' : quadAlpha2 (k : WithTop ℝ) 0 = (((quadAlpha2 (k : WithTop ℝ) 0).re : ℝ) : ℂ) := by
    rw [hc, Complex.ofReal_re]
  rw [hc', tsallisFun_coe_ofReal_pos (γ := 0) hα2_pos, Complex.ofReal_re]
  dsimp [fRealPos]; simp only [zero_mul, add_zero, div_one]
  exact mul_neg_of_neg_of_pos hα2_neg (Real.rpow_pos_of_pos hα2_pos k)

private lemma strictMonoOn_fRealPos_zero {k : ℝ} (hk : 0 < k) :
    StrictMonoOn (fRealPos k 0) (Ici (quadAlpha2 (k : WithTop ℝ) 0).re) ∧
      ContinuousOn (fRealPos k 0) (Ici (quadAlpha2 (k : WithTop ℝ) 0).re) := by
  obtain ⟨_, hα2_re, _, _, hα2_pos⟩ := quadAlpha2_coe_zero_props hk
  have hpos : ∀ x ∈ Ici (quadAlpha2 (k : WithTop ℝ) 0).re, 0 < 1 + x / k := fun x hx ↦ by
    linarith [div_le_div_of_nonneg_right hx hk.le]
  have hden : ∀ x ∈ Ici (quadAlpha2 (k : WithTop ℝ) 0).re, 1 + 0 * x ≠ 0 := fun _ _ ↦ by simp
  refine ⟨strictMonoOn_fRealPos hk (convex_Ici _) hpos hden fun x hx ↦ ?_,
    continuousOn_fRealPos hpos hden⟩
  rw [interior_Ici, mem_Ioi, hα2_re] at hx
  rw [quadPolyReal_def, zero_mul, zero_add]
  have hk1 : 0 < k + 1 := by linarith
  have h1 : 0 < (k + 1) / k := div_pos hk1 hk
  have hid : (1 + 1 / k) * x + 1 = (k + 1) / k * (x + k / (k + 1)) := by
    field_simp [hk.ne', hk1.ne']
  rw [hid]; exact mul_pos h1 (by linarith)

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma = 0$, the real cut set is the closed ray
$\mathcal{S} = (-\infty, f_{\kappa,0}(\alpha_2)]$. -/
theorem cutSetS_coe_zero {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    cutSetS (k : WithTop ℝ) 0 =
      Iic (tsallisFun (k : WithTop ℝ) 0 (quadAlpha2 (k : WithTop ℝ) 0)).re := by
  obtain ⟨hc, _, _, _, hα2_pos⟩ := quadAlpha2_coe_zero_props hk
  obtain ⟨hmono, hcont⟩ := strictMonoOn_fRealPos_zero hk
  have hpos : ∀ x : ℝ, (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) 0 → 0 < 1 + x / k := fun x hx ↦ by
    have hx' : x ∈ {t : ℝ | (t : ℂ) ∈ omegaDomain (k : WithTop ℝ) 0} := hx
    rw [realSlice_coe_zero hk hk1, mem_Ioi] at hx'
    linarith [div_lt_div_of_pos_right hx' hk]
  have himg := image_Ioi_eq_Ioi_of_mono_atTop hcont hmono (tendsto_fRealPos_atTop_zero hk)
  have hc' : quadAlpha2 (k : WithTop ℝ) 0 = (((quadAlpha2 (k : WithTop ℝ) 0).re : ℝ) : ℂ) := by
    rw [hc, Complex.ofReal_re]
  rw [cutSetS_coe_eq_compl_image hpos, realSlice_coe_zero hk hk1, himg, compl_Ioi]
  conv_rhs => rw [hc', tsallisFun_coe_ofReal_pos (γ := 0) hα2_pos, Complex.ofReal_re]

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma = 0$, the real cut set $\mathcal{S}$ is
closed in $\mathbb{R}$. -/
theorem isClosed_cutSetS_coe_zero {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    IsClosed (cutSetS (k : WithTop ℝ) 0) := by
  rw [cutSetS_coe_zero hk hk1]; exact isClosed_Iic

private lemma omegaDomain_coe_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    omegaDomain (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        |(1 + z / (k : ℂ)).arg| < Real.pi / k ∧
          polarRPlus k (γ * k) (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖} := by
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < γ * k := mul_pos hγ hk0
  have hmin : min Real.pi (Real.pi / k) = Real.pi / k :=
    min_eq_right ((div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])).le
  rcases lt_trichotomy (γ * k) 1 with hlt | heq | hgt
  · simpa [hmin] using omegaDomain_coe_of_mul_mem_Ioo hk0 hk.ne' ha0 hlt
  · simpa [heq] using omegaDomain_coe_of_mul_eq_one_gt_one hk heq
  · exact omegaDomain_coe_of_gt_one_disc_nonneg hk hgt hΔ

private lemma quadAlpha_props_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    let α₁ := (quadAlpha1 (k : WithTop ℝ) γ).re
    let α₂ := (quadAlpha2 (k : WithTop ℝ) γ).re
    quadAlpha1 (k : WithTop ℝ) γ = (α₁ : ℂ) ∧
      quadAlpha2 (k : WithTop ℝ) γ = (α₂ : ℂ) ∧
      1 + α₂ / k = polarRPlus k (γ * k) 0 ∧
      0 < polarRPlus k (γ * k) 0 ∧
      α₁ ≤ α₂ ∧ α₂ < 0 ∧ 0 < 1 + γ * α₂ ∧
      (∀ x : ℝ, quadPolyReal k γ x = γ * (x - α₁) * (x - α₂)) := by
  intro α₁ α₂
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < γ * k := mul_pos hγ hk0
  obtain ⟨him1, him2⟩ := quadAlpha_im_eq_zero_of_disc_nonneg hΔ
  have hc1 : quadAlpha1 (k : WithTop ℝ) γ = (α₁ : ℂ) := Complex.ext rfl (by simpa using him1)
  have hc2 : quadAlpha2 (k : WithTop ℝ) γ = (α₂ : ℂ) := Complex.ext rfl (by simpa using him2)
  have hα2_formula : α₂ = (-(1 + 1 / k) + Real.sqrt (quadDisc (k : WithTop ℝ) γ)) / (2 * γ) := by
    set s := Real.sqrt (quadDisc (k : WithTop ℝ) γ)
    set x₁ := (-(1 + 1 / k) - s) / (2 * γ)
    set x₂ := (-(1 + 1 / k) + s) / (2 * γ)
    have hfac_x : ∀ t : ℝ, γ * (t - x₁) * (t - x₂) = γ * t ^ 2 + (1 + 1 / k) * t + 1 := fun t ↦ by
      have hsq : s ^ 2 = (1 + 1 / k) ^ 2 - 4 * γ := by rw [Real.sq_sqrt hΔ, quadDisc_coe]
      dsimp [x₁, x₂]; field_simp [hγ.ne', hk0.ne']
      have hsq' : k ^ 2 * s ^ 2 = (k + 1) ^ 2 - 4 * γ * k ^ 2 := by
        rw [hsq]; field_simp [hk0.ne']
      linear_combination -hsq'
    have hreal : ∀ t : ℝ, (t - x₁) * (t - x₂) = (t - α₁) * (t - α₂) := fun t ↦ by
      have h1 := congr_arg Complex.re (quadPoly_eq_mul_roots (k : WithTop ℝ) hγ.ne' (t : ℂ))
      rw [hc1, hc2, quadPoly_coe] at h1
      have h2 : γ * t ^ 2 + (1 + 1 / k) * t + 1 = γ * (t - α₁) * (t - α₂) := by
        simpa [pow_two] using h1
      have h3 : γ * ((t - x₁) * (t - x₂)) = γ * ((t - α₁) * (t - α₂)) := by
        linear_combination hfac_x t + h2
      exact mul_left_cancel₀ hγ.ne' h3
    have hle_x : x₁ ≤ x₂ :=
      div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (quadDisc (k : WithTop ℝ) γ)])
        (by positivity)
    have hle_α : α₁ ≤ α₂ := quadAlpha1_re_le_quadAlpha2_re (k : WithTop ℝ) γ
    have hsum : x₁ + x₂ = α₁ + α₂ := by linarith [hreal 0, hreal 1]
    have hroot : (x₁ - α₁) * (x₁ - α₂) = 0 := by simpa using (hreal x₁).symm
    rcases mul_eq_zero.mp hroot with h1 | h2 <;> linarith
  have hshift : 1 + α₂ / k = polarRPlus k (γ * k) 0 := by
    rw [hα2_formula, polarRPlus_def, polarB_zero, polarDisc_zero_eq_quadDisc hk0.ne' γ]
    field_simp [hk0.ne', hγ.ne']; ring
  have hrp0_pos : 0 < polarRPlus k (γ * k) 0 := by
    rcases lt_or_ge (γ * k) 1 with hlt | hge
    · exact (polarDisc_and_roots_of_mem_Ioo ha0 hlt).2.2
    · have hb0 : polarB k (γ * k) 0 < 0 := by
        rw [polarB_zero, sub_lt_zero, div_lt_iff₀ hk0]; nlinarith
      rw [polarRPlus_def]
      exact div_pos (by linarith [Real.sqrt_nonneg (polarDisc k (γ * k) 0)]) (by linarith)
  have hα2_neg : α₂ < 0 := by
    rw [hα2_formula]
    have hsqrt_lt : Real.sqrt (quadDisc (k : WithTop ℝ) γ) < 1 + 1 / k := by
      rw [Real.sqrt_lt' (by positivity : 0 < 1 + 1 / k), quadDisc_coe]; linarith
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hden_pos : 0 < 1 + γ * α₂ := by
    rw [hα2_formula, show 1 + γ * ((-(1 + 1 / k) + Real.sqrt (quadDisc (k : WithTop ℝ) γ)) /
      (2 * γ)) = (1 - 1 / k + Real.sqrt (quadDisc (k : WithTop ℝ) γ)) / 2 by
        field_simp [hγ.ne']; ring]
    have hinv : 1 / k < 1 := (div_lt_one hk0).mpr hk
    linarith [Real.sqrt_nonneg (quadDisc (k : WithTop ℝ) γ)]
  have hfac : ∀ x : ℝ, quadPolyReal k γ x = γ * (x - α₁) * (x - α₂) := fun x ↦ by
    have h := congr_arg Complex.re (quadPoly_eq_mul_roots (k : WithTop ℝ) hγ.ne' (x : ℂ))
    rw [hc1, hc2, quadPoly_coe] at h
    simpa [quadPolyReal_def, pow_two] using h
  exact ⟨hc1, hc2, hshift, hrp0_pos, quadAlpha1_re_le_quadAlpha2_re (k : WithTop ℝ) γ,
    hα2_neg, hden_pos, hfac⟩

/-- Real slice $\Omega_{\kappa,\gamma} \cap \mathbb{R} = (\alpha_2, \infty)$ for $\kappa > 1$,
$\gamma > 0$, and $\Delta_{\kappa,\gamma} \ge 0$. -/
theorem realSlice_coe_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    {x : ℝ | (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} =
      Ioi (quadAlpha2 (k : WithTop ℝ) γ).re := by
  have hk0 : 0 < k := by linarith
  have hΘ_lt : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  obtain ⟨_, _, hshift, hrp0_pos, _, _, hden_pos, _⟩ :=
    quadAlpha_props_of_gt_one_pos_disc_nonneg hk hγ hΔ
  ext x; rw [Set.mem_ofPred_eq, omegaDomain_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ, mem_Ioi]
  simp only [Set.mem_ofPred_eq]
  have hw_eq : 1 + (x : ℂ) / (k : ℂ) = ((1 + x / k : ℝ) : ℂ) := by push_cast; rfl
  constructor
  · rintro ⟨_, hθ, hr⟩
    have hkx_pos : 0 < 1 + x / k := by
      by_contra! hle
      rcases eq_or_lt_of_le hle with h0 | hlt
      · rw [hw_eq, h0, Complex.ofReal_zero, Complex.arg_zero, norm_zero] at hr; linarith
      · rw [hw_eq, Complex.arg_eq_pi_iff.mpr ⟨hlt, rfl⟩, abs_of_pos Real.pi_pos] at hθ; linarith
    have harg0 : (1 + (x : ℂ) / (k : ℂ)).arg = 0 := by
      rw [hw_eq, Complex.arg_ofReal_of_nonneg hkx_pos.le]
    have hnorm : ‖1 + (x : ℂ) / (k : ℂ)‖ = 1 + x / k := by
      rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg hkx_pos.le]
    rw [harg0, hnorm, ← hshift] at hr
    exact (div_lt_div_iff_of_pos_right hk0).mp (by linarith)
  · intro hx
    have hkx_gt : polarRPlus k (γ * k) 0 < 1 + x / k := by
      rw [← hshift]; linarith [div_lt_div_of_pos_right hx hk0]
    have hkx_pos : 0 < 1 + x / k := hrp0_pos.trans hkx_gt
    have harg0 : (1 + (x : ℂ) / (k : ℂ)).arg = 0 := by
      rw [hw_eq, Complex.arg_ofReal_of_nonneg hkx_pos.le]
    have hnorm : ‖1 + (x : ℂ) / (k : ℂ)‖ = 1 + x / k := by
      rw [hw_eq, Complex.norm_real, Real.norm_of_nonneg hkx_pos.le]
    have hγx_ne : 1 + (γ : ℂ) * (x : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.ofReal_ne_zero]
      nlinarith
    refine ⟨(mem_domainF_coe_iff_of_shiftedPolar hk0 (by rw [hnorm]; exact hkx_pos)
      (by rw [harg0, abs_zero]; exact Real.pi_pos)).mpr hγx_ne, ?_, ?_⟩
    · rw [harg0, abs_zero]; exact div_pos Real.pi_pos hk0
    · rw [harg0, hnorm]; exact hkx_gt

/-- For $\kappa > 1$, $\gamma > 0$, and $\Delta_{\kappa,\gamma} \ge 0$, the critical value is
strictly negative: $f_{\kappa,\gamma}(\alpha_2) < 0$. -/
theorem tsallisFun_coe_quadAlpha2_neg_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k)
    (hγ : 0 < γ) (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re < 0 := by
  obtain ⟨_, hc2, hshift, hrp0_pos, _, hα2_neg, hden_pos, _⟩ :=
    quadAlpha_props_of_gt_one_pos_disc_nonneg hk hγ hΔ
  have h1a2_pos : 0 < 1 + (quadAlpha2 (k : WithTop ℝ) γ).re / k := hshift.symm ▸ hrp0_pos
  rw [hc2, tsallisFun_coe_ofReal_pos (γ := γ) h1a2_pos, Complex.ofReal_re]
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hα2_neg hden_pos)
    (Real.rpow_pos_of_pos h1a2_pos k)

private lemma strictMonoOn_fRealPos_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    StrictMonoOn (fRealPos k γ) (Ici (quadAlpha2 (k : WithTop ℝ) γ).re) ∧
      ContinuousOn (fRealPos k γ) (Ici (quadAlpha2 (k : WithTop ℝ) γ).re) := by
  have hk0 : 0 < k := by linarith
  obtain ⟨_, _, hshift, hrp0_pos, hα1_le_α2, _, hden_pos, hfac⟩ :=
    quadAlpha_props_of_gt_one_pos_disc_nonneg hk hγ hΔ
  have h1a2_pos : 0 < 1 + (quadAlpha2 (k : WithTop ℝ) γ).re / k := hshift.symm ▸ hrp0_pos
  have hpos : ∀ x ∈ Ici (quadAlpha2 (k : WithTop ℝ) γ).re, 0 < 1 + x / k := fun x hx ↦ by
    linarith [div_le_div_of_nonneg_right hx hk0.le]
  have hden : ∀ x ∈ Ici (quadAlpha2 (k : WithTop ℝ) γ).re, 1 + γ * x ≠ 0 := fun x hx ↦ by
    rw [mem_Ici] at hx
    have : 0 < 1 + γ * x := by nlinarith
    exact this.ne'
  refine ⟨strictMonoOn_fRealPos hk0 (convex_Ici _) hpos hden fun x hx ↦ ?_,
    continuousOn_fRealPos hpos hden⟩
  rw [interior_Ici, mem_Ioi] at hx; rw [hfac x]
  exact mul_pos (mul_pos hγ (sub_pos.mpr (hα1_le_α2.trans_lt hx))) (sub_pos.mpr hx)

/-- For $\kappa > 1$, $\gamma > 0$, and $\Delta_{\kappa,\gamma} \ge 0$, the real cut set is the
closed ray $\mathcal{S} = (-\infty, f_{\kappa,\gamma}(\alpha_2)]$. -/
theorem cutSetS_coe_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    cutSetS (k : WithTop ℝ) γ =
      Iic (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re := by
  have hk0 : 0 < k := by linarith
  obtain ⟨_, hc2, hshift, hrp0_pos, _, _, _, _⟩ :=
    quadAlpha_props_of_gt_one_pos_disc_nonneg hk hγ hΔ
  have h1a2_pos : 0 < 1 + (quadAlpha2 (k : WithTop ℝ) γ).re / k := hshift.symm ▸ hrp0_pos
  obtain ⟨hmono, hcont⟩ := strictMonoOn_fRealPos_of_gt_one_pos_disc_nonneg hk hγ hΔ
  have hpos : ∀ x : ℝ, (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ → 0 < 1 + x / k := fun x hx ↦ by
    have hx' : x ∈ {t : ℝ | (t : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} := hx
    rw [realSlice_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ, mem_Ioi] at hx'
    linarith [div_lt_div_of_pos_right hx' hk0]
  have himg := image_Ioi_eq_Ioi_of_mono_atTop hcont hmono (tendsto_fRealPos_atTop_pos hk hγ)
  rw [cutSetS_coe_eq_compl_image hpos, realSlice_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ, himg,
    compl_Ioi]
  conv_rhs => rw [hc2, tsallisFun_coe_ofReal_pos (γ := γ) h1a2_pos, Complex.ofReal_re]

/-- For $\kappa > 1$, $\gamma > 0$, and $\Delta_{\kappa,\gamma} \ge 0$, the real cut set
$\mathcal{S}$ is closed in $\mathbb{R}$. -/
theorem isClosed_cutSetS_coe_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) : IsClosed (cutSetS (k : WithTop ℝ) γ) := by
  rw [cutSetS_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ]; exact isClosed_Iic

/-- Endpoint witness for positive-existence regimes ($\gamma = 0$ with $\kappa > 0, \kappa \neq 1$,
and $\kappa > 1, \gamma > 0, \Delta_{\kappa,\gamma} \ge 0$): the critical value
$f_{\kappa,\gamma}(\alpha_2)$ belongs to $\mathcal{S}$, whereas it does not belong to the open
ray $(-\infty, f_{\kappa,\gamma}(\alpha_2))$. -/
theorem lemma_cutSetS_coe_pos_endpoint_counterexample {k γ : ℝ}
    (h : (0 < k ∧ k ≠ 1 ∧ γ = 0) ∨ (1 < k ∧ 0 < γ ∧ 0 ≤ quadDisc (k : WithTop ℝ) γ)) :
    (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re ∈
        cutSetS (k : WithTop ℝ) γ ∧
      (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re ∉
        Iio (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re ∧
      cutSetS (k : WithTop ℝ) γ ≠
        Iio (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re := by
  have hS : cutSetS (k : WithTop ℝ) γ =
      Iic (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re := by
    rcases h with ⟨hk, hk1, rfl⟩ | ⟨hk, hγ, hΔ⟩
    · exact cutSetS_coe_zero hk hk1
    · exact cutSetS_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ
  rw [hS]
  refine ⟨Set.self_mem_Iic, lt_irrefl _, fun heq ↦ ?_⟩
  have hmem : (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re ∈
      Iio (tsallisFun (k : WithTop ℝ) γ (quadAlpha2 (k : WithTop ℝ) γ)).re :=
    heq ▸ Set.self_mem_Iic
  exact lt_irrefl _ hmem

/-! ### Part 2: Upper-Half-Plane Mapping, Properness, and Global Bijectivity -/

private lemma omegaUpper_epigraph_eq {k γ Θ : ℝ} {r₁ : ℝ → ℝ} (hk : 0 < k) (hΘ_pi : Θ ≤ Real.pi)
    (heven : ∀ θ, r₁ (-θ) = r₁ θ) (hr₁_pos : ∀ θ ∈ Ico 0 Θ, 0 < r₁ θ)
    (hΩ : omegaDomain (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        |(1 + z / (k : ℂ)).arg| < Θ ∧ r₁ (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖}) :
    omegaUpper (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        (1 + z / (k : ℂ)).arg ∈ Ioo 0 Θ ∧ r₁ (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖} := by
  ext z; rw [mem_omegaUpper_iff, hΩ]
  simp only [Set.mem_ofPred_eq, mem_Ioo]
  have hw_im : (1 + z / (k : ℂ)).im = z.im / k := (shift_re_im k z).2
  constructor
  · rintro ⟨⟨hd, hθ_abs, hr1⟩, hz_im⟩
    have hr1_abs : r₁ |(1 + z / (k : ℂ)).arg| < ‖1 + z / (k : ℂ)‖ := by
      rcases le_or_gt 0 (1 + z / (k : ℂ)).arg with hge | hlt
      · rwa [abs_of_nonneg hge]
      · rwa [abs_of_neg hlt, heven]
    have hr_pos : 0 < ‖1 + z / (k : ℂ)‖ :=
      (hr₁_pos |(1 + z / (k : ℂ)).arg| ⟨abs_nonneg _, hθ_abs⟩).trans hr1_abs
    have hsin_pos : 0 < Real.sin (1 + z / (k : ℂ)).arg := by
      rw [Complex.sin_arg]; exact div_pos (hw_im ▸ div_pos hz_im hk) hr_pos
    have hθ_pos : 0 < (1 + z / (k : ℂ)).arg := by
      by_contra! hle
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le]
    exact ⟨hd, ⟨hθ_pos, abs_of_pos hθ_pos ▸ hθ_abs⟩, hr1⟩
  · rintro ⟨hd, ⟨hθ_pos, hθ_lt⟩, hr1⟩
    have hr_pos : 0 < ‖1 + z / (k : ℂ)‖ := (hr₁_pos _ ⟨hθ_pos.le, hθ_lt⟩).trans hr1
    have hsin_pos : 0 < Real.sin (1 + z / (k : ℂ)).arg :=
      Real.sin_pos_of_mem_Ioo ⟨hθ_pos, hθ_lt.trans_le hΘ_pi⟩
    have hw_im_pos : 0 < (1 + z / (k : ℂ)).im := by
      rw [← Complex.norm_mul_sin_arg]; exact mul_pos hr_pos hsin_pos
    have hz_im : 0 < z.im := by
      have : z.im = k * (1 + z / (k : ℂ)).im := by rw [hw_im]; field_simp [hk.ne']
      rw [this]; exact mul_pos hk hw_im_pos
    exact ⟨⟨hd, by rwa [abs_of_pos hθ_pos], hr1⟩, hz_im⟩

private lemma polarB_zero_mul_polarRZero {k θ : ℝ} (hk : 0 < k)
    (hθ : θ ∈ Ioo 0 (Real.pi / (k + 1))) : polarB k 0 θ * polarRZero k θ = 1 := by
  have hk1 : 0 < k + 1 := by linarith
  have hsk : Real.sin (k * θ) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk hθ.1, mul_comm θ k ▸ (lt_div_iff₀ hk).mp
      (hθ.2.trans (div_lt_div_of_pos_left Real.pi_pos hk (by linarith)))⟩).ne'
  have hsk1 : Real.sin ((k + 1) * θ) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo
      ⟨mul_pos hk1 hθ.1, mul_comm θ (k + 1) ▸ (lt_div_iff₀ hk1).mp hθ.2⟩).ne'
  rw [polarB_of_ne_zero hθ.1.ne', polarRZero_of_ne_zero hθ.1.ne']
  rw [show (k + 1) * θ = θ + k * θ by ring, Real.sin_add] at hsk1 ⊢
  field_simp [hsk, hsk1]; ring

private lemma polarRPlus_pos_and_cont_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k)
    (hγ : 0 < γ) (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    (∀ θ ∈ Ico 0 (Real.pi / k), 0 < polarRPlus k (γ * k) θ ∧ 0 ≤ polarDisc k (γ * k) θ) ∧
      ContinuousOn (polarRPlus k (γ * k)) (Ioo 0 (Real.pi / k)) ∧
      (-(k : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) ∧
      (-1 / (γ : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) := by
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < γ * k := mul_pos hγ hk0
  have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hmin : min Real.pi (Real.pi / k) = Real.pi / k := min_eq_right hpi.le
  have hD0 : 0 ≤ polarDisc k (γ * k) 0 := (polarDisc_zero_eq_quadDisc hk0.ne' γ).symm ▸ hΔ
  have hcont : ContinuousOn (polarRPlus k (γ * k)) (Ioo 0 (Real.pi / k)) := by
    have hb : ContinuousOn (polarB k (γ * k)) (Ioo 0 (Real.pi / k)) :=
      (continuousOn_polarB_Ioo hk0).mono fun θ hθ ↦ by
        rw [hmin]; exact ⟨by linarith [hθ.1, div_pos Real.pi_pos hk0], hθ.2⟩
    have hD : ContinuousOn (polarDisc k (γ * k)) (Ioo 0 (Real.pi / k)) :=
      (show polarDisc k (γ * k) = fun θ ↦ polarB k (γ * k) θ ^ 2 - 4 * (γ * k) * (γ * k - 1) from
        funext (polarDisc_def k (γ * k))) ▸ (hb.pow 2).sub continuousOn_const
    exact (show polarRPlus k (γ * k) = _ from funext (polarRPlus_def k (γ * k))) ▸
      (hb.neg.add (Real.continuous_sqrt.comp_continuousOn hD)).div_const (2 * (γ * k))
  have hpos_disc : ∀ θ ∈ Ico 0 (Real.pi / k),
      0 < polarRPlus k (γ * k) θ ∧ 0 ≤ polarDisc k (γ * k) θ := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
    · exact ⟨(quadAlpha_props_of_gt_one_pos_disc_nonneg hk hγ hΔ).2.2.2.1, hD0⟩
    · rcases lt_trichotomy (γ * k) 1 with hlt | heq | hgt
      · have h := polarDisc_and_roots_of_mem_Ioo (k := k) (θ := θ) ha0 hlt
        exact ⟨h.2.2, h.1.le⟩
      · rw [heq, polarDisc_def, sub_self, mul_zero, sub_zero]
        exact ⟨(polarB_and_roots_eq_one_gt_one hk ⟨hθ_pos, hθ.2⟩).2.2.1, sq_nonneg _⟩
      · obtain ⟨_, hprops, _, _, _⟩ := polar_case5a_props hk hgt hD0
        have hp := hprops θ ⟨hθ_pos, hθ.2⟩
        exact ⟨hp.2.2.2.1.trans hp.2.2.2.2, hp.2.2.1.le⟩
  have hcl : (-(k : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) ∧
      (-1 / (γ : ℂ)) ∉ closure (omegaDomain (k : WithTop ℝ) γ) := by
    rcases lt_trichotomy (γ * k) 1 with hlt | heq | hgt
    · exact ⟨(omegaDomain_coe_of_mul_mem_Ioo_frontier hk0 hk.ne' ha0 hlt).2,
        (omegaDomain_coe_of_mul_mem_Ioo_closure_gt_one hk ha0 hlt).2⟩
    · have hne_k := (omegaDomain_coe_of_mul_eq_one_gt_one_frontier hk heq).2.2.2
      have hp_eq : -1 / (γ : ℂ) = -(k : ℂ) := by
        have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
        have heqC : (γ : ℂ) * (k : ℂ) = 1 := by exact_mod_cast heq
        rw [div_eq_iff hγC]; linear_combination heqC
      exact ⟨hne_k, hp_eq ▸ hne_k⟩
    · have hfr := omegaDomain_coe_of_gt_one_disc_nonneg_frontier hk hgt hΔ
      exact ⟨hfr.2.1, hfr.2.2.1⟩
  exact ⟨hpos_disc, hcont, hcl.1, hcl.2⟩

/-- Shifted-polar characterization of the upper-half-plane slice
$D = \Omega_{\kappa,0} \cap \mathbb{C}^+$ for finite $\kappa > 0$ ($\kappa \neq 1$). -/
theorem omegaUpper_coe_zero_eq {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    omegaUpper (k : WithTop ℝ) 0 =
      {z ∈ domainF (k : WithTop ℝ) 0 |
        (1 + z / (k : ℂ)).arg ∈ Ioo 0 (Real.pi / (k + 1)) ∧
          polarRZero k (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖} := by
  have hk1_pos : 0 < k + 1 := by linarith
  have hΘ_pi : Real.pi / (k + 1) ≤ Real.pi :=
    ((div_lt_iff₀ hk1_pos).mpr (by nlinarith [Real.pi_pos])).le
  refine omegaUpper_epigraph_eq hk hΘ_pi (polarRZero_neg k) (fun θ hθ ↦ ?_)
    (omegaDomain_coe_zero hk hk1)
  exact polarRZero_pos_of_abs_lt hk
    ⟨by linarith [hθ.1, div_pos Real.pi_pos hk1_pos, neg_div (k + 1) Real.pi], hθ.2⟩

/-- Shifted-polar characterization of the upper-half-plane slice
$D = \Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ for $\kappa > 1$, $\gamma > 0$, and
$\Delta_{\kappa,\gamma} \ge 0$. -/
theorem omegaUpper_coe_of_gt_one_pos_disc_nonneg_eq {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    omegaUpper (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        (1 + z / (k : ℂ)).arg ∈ Ioo 0 (Real.pi / k) ∧
          polarRPlus k (γ * k) (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖} := by
  have hk0 : 0 < k := by linarith
  have hΘ_pi : Real.pi / k ≤ Real.pi := ((div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])).le
  exact omegaUpper_epigraph_eq hk0 hΘ_pi (polarRPlus_neg k (γ * k))
    (fun θ hθ ↦ (polarRPlus_pos_and_cont_of_gt_one_pos_disc_nonneg hk hγ hΔ).1 θ hθ |>.1)
    (omegaDomain_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ)

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma = 0$, $f_{\kappa,0}$ maps
$\Omega_{\kappa,0} \cap \mathbb{C}^+$ into $\mathbb{C}^+$. -/
theorem mapsTo_omegaUpper_coe_zero {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    Set.MapsTo (tsallisFun (k : WithTop ℝ) 0) (omegaUpper (k : WithTop ℝ) 0)
      {w : ℂ | 0 < w.im} := by
  intro z hz
  rw [omegaUpper_coe_zero_eq hk hk1] at hz
  obtain ⟨hd, hθ, hr⟩ := hz
  have hk1_pos : 0 < k + 1 := by linarith
  have hθ_min : (1 + z / (k : ℂ)).arg ∈ Ioo 0 (min Real.pi (Real.pi / k)) :=
    ⟨hθ.1, hθ.2.trans (lt_min ((div_lt_iff₀ hk1_pos).mpr (by nlinarith [Real.pi_pos]))
      (div_lt_div_of_pos_left Real.pi_pos hk (by linarith)))⟩
  have hr0_pos : 0 < polarRZero k (1 + z / (k : ℂ)).arg := polarRZero_pos_of_abs_lt hk
    ⟨by linarith [hθ.1, div_pos Real.pi_pos hk1_pos, neg_div (k + 1) Real.pi], hθ.2⟩
  have hr_pos : 0 < ‖1 + z / (k : ℂ)‖ := hr0_pos.trans hr
  have hprod := polarB_zero_mul_polarRZero hk hθ
  have hlin_pos : 0 < (0 * k) * ‖1 + z / (k : ℂ)‖ ^ 2 +
      polarB k (0 * k) (1 + z / (k : ℂ)).arg * ‖1 + z / (k : ℂ)‖ + (0 * k - 1) := by
    have hb_eq : polarB k 0 (1 + z / (k : ℂ)).arg = 1 / polarRZero k (1 + z / (k : ℂ)).arg := by
      field_simp [hr0_pos.ne']; linarith
    rw [zero_mul, zero_mul, zero_add, zero_sub, hb_eq, one_div_mul_eq_div]
    linarith [(one_lt_div hr0_pos).mpr hr]
  have hsin_kθ : 0 < Real.sin (k * (1 + z / (k : ℂ)).arg) :=
    Real.sin_pos_of_mem_Ioo ⟨mul_pos hk hθ_min.1, mul_comm (1 + z / (k : ℂ)).arg k ▸
      (lt_div_iff₀ hk).mp (hθ_min.2.trans_le (min_le_right _ _))⟩
  rw [Set.mem_ofPred_eq, tsallisFun_coe_im_polar hk hd hr_pos hθ_min]
  exact mul_pos (div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hr_pos k) hsin_kθ) hk)
    (by simp)) hlin_pos

/-- For $\kappa > 1$, $\gamma > 0$, and $\Delta_{\kappa,\gamma} \ge 0$, $f_{\kappa,\gamma}$ maps
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ into $\mathbb{C}^+$. -/
theorem mapsTo_omegaUpper_coe_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    Set.MapsTo (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} := by
  intro z hz
  rw [omegaUpper_coe_of_gt_one_pos_disc_nonneg_eq hk hγ hΔ] at hz
  obtain ⟨hd, hθ, hr⟩ := hz
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < γ * k := mul_pos hγ hk0
  have hpi : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hmin : min Real.pi (Real.pi / k) = Real.pi / k := min_eq_right hpi.le
  have hθ_min : (1 + z / (k : ℂ)).arg ∈ Ioo 0 (min Real.pi (Real.pi / k)) := hmin.symm ▸ hθ
  obtain ⟨hrp_pos, hD_nn⟩ :=
    (polarRPlus_pos_and_cont_of_gt_one_pos_disc_nonneg hk hγ hΔ).1 _ ⟨hθ.1.le, hθ.2⟩
  have hr_pos : 0 < ‖1 + z / (k : ℂ)‖ := hrp_pos.trans hr
  have hquad_pos : 0 < (γ * k) * ‖1 + z / (k : ℂ)‖ ^ 2 +
      polarB k (γ * k) (1 + z / (k : ℂ)).arg * ‖1 + z / (k : ℂ)‖ + (γ * k - 1) := by
    have hsq : Real.sqrt (polarDisc k (γ * k) (1 + z / (k : ℂ)).arg) ^ 2 =
        polarB k (γ * k) (1 + z / (k : ℂ)).arg ^ 2 - 4 * (γ * k) * (γ * k - 1) := by
      rw [Real.sq_sqrt hD_nn, polarDisc_def]
    have hfac : (γ * k) * ‖1 + z / (k : ℂ)‖ ^ 2 +
        polarB k (γ * k) (1 + z / (k : ℂ)).arg * ‖1 + z / (k : ℂ)‖ + (γ * k - 1) =
        (γ * k) * (‖1 + z / (k : ℂ)‖ - polarRPlus k (γ * k) (1 + z / (k : ℂ)).arg) *
          (‖1 + z / (k : ℂ)‖ - polarRMinus k (γ * k) (1 + z / (k : ℂ)).arg) := by
      rw [polarRPlus_def, polarRMinus_def]; field_simp [ha0.ne']; linear_combination hsq
    have hrm_le : polarRMinus k (γ * k) (1 + z / (k : ℂ)).arg ≤
        polarRPlus k (γ * k) (1 + z / (k : ℂ)).arg := by
      rw [polarRMinus_def, polarRPlus_def]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.sqrt_nonneg (polarDisc k (γ * k) (1 + z / (k : ℂ)).arg)])
        (by linarith)
    rw [hfac]
    exact mul_pos (mul_pos ha0 (sub_pos.mpr hr)) (sub_pos.mpr (hrm_le.trans_lt hr))
  have hsin_kθ : 0 < Real.sin (k * (1 + z / (k : ℂ)).arg) :=
    Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hθ.1, mul_comm (1 + z / (k : ℂ)).arg k ▸
      (lt_div_iff₀ hk0).mp hθ.2⟩
  have hden_pos : 0 < ‖1 + (γ : ℂ) * z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr ((mem_domainF_coe_iff_of_shiftedPolar hk0 hr_pos
      (abs_lt.mpr ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.trans hpi⟩)).mp hd))
  rw [Set.mem_ofPred_eq, tsallisFun_coe_im_polar hk0 hd hr_pos hθ_min]
  exact mul_pos (div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hr_pos k) hsin_kθ) hk0) hden_pos)
    hquad_pos

private lemma omegaUpper_coe_nonempty {k : ℝ} (hk : 0 < k) (γ : ℝ) :
    (omegaUpper (k : WithTop ℝ) γ).Nonempty := by
  have hk0 : (k : WithTop ℝ) ≠ 0 := by simp [hk.ne']
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_omegaDomain (k : WithTop ℝ) γ) 0
    (zero_mem_omegaDomain hk0 γ)
  refine ⟨((δ / 2 : ℝ) : ℂ) * Complex.I, hsub ?_, by simp; linarith⟩
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

private lemma isPreconnected_omegaUpper_epigraph {k γ Θ : ℝ} {r₁ : ℝ → ℝ} (hk : 0 < k)
    (hΘ_pi : Θ ≤ Real.pi) (hr₁_cont : ContinuousOn r₁ (Ioo 0 Θ))
    (hr₁_pos : ∀ θ ∈ Ioo 0 Θ, 0 < r₁ θ)
    (hU : omegaUpper (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        (1 + z / (k : ℂ)).arg ∈ Ioo 0 Θ ∧ r₁ (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖}) :
    IsPreconnected (omegaUpper (k : WithTop ℝ) γ) := by
  let Φ : ℝ × ℝ → ℂ := fun p ↦
    (k : ℂ) * (((r₁ p.1 + p.2 : ℝ) : ℂ) * Complex.exp ((p.1 : ℂ) * Complex.I) - 1)
  have hr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ r₁ p.1 + p.2) (Ioo 0 Θ ×ˢ Ioi 0) :=
    (hr₁_cont.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1).add continuousOn_snd
  have hΦ_cont : ContinuousOn Φ (Ioo 0 Θ ×ˢ Ioi 0) :=
    continuousOn_const.mul (((Complex.continuous_ofReal.comp_continuousOn hr_cont).mul
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).continuousOn)).sub
      continuousOn_const)
  have himg : Φ '' (Ioo 0 Θ ×ˢ Ioi 0) = omegaUpper (k : WithTop ℝ) γ := by
    rw [hU]
    ext z; simp only [mem_image, mem_prod, mem_Ioo, mem_Ioi, Prod.exists, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨θ, t, ⟨hθ, ht⟩, rfl⟩
      have hr_pos : 0 < r₁ θ + t := add_pos (hr₁_pos θ hθ) ht
      have hθ_pi : θ ∈ Ioo (-Real.pi) Real.pi :=
        ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.trans_le hΘ_pi⟩
      obtain ⟨_, hnorm, harg⟩ := shift_of_polar hk hr_pos hθ_pi
      have hz_im_ne : (Φ (θ, t)).im ≠ 0 := by
        dsimp [Φ]; rw [(polar_re_im k (r₁ θ + t) θ).2]
        exact mul_ne_zero (mul_pos hk hr_pos).ne'
          (Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ_pi.2⟩).ne'
      have hγz_ne : 1 + (γ : ℂ) * Φ (θ, t) ≠ 0 := fun h0 ↦ by
        rcases eq_or_ne γ 0 with rfl | hγ
        · simp at h0
        · have him := congr_arg Complex.im h0
          simp only [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, zero_add,
            Complex.zero_im] at him
          exact hz_im_ne ((mul_eq_zero.mp him).resolve_left hγ)
      have hdom := (mem_domainF_coe_iff_of_shiftedPolar hk
        (by dsimp [Φ]; rw [hnorm]; exact hr_pos)
        (by dsimp [Φ]; rw [harg]; exact abs_lt.mpr hθ_pi)).mpr hγz_ne
      dsimp [Φ] at hdom hnorm harg ⊢
      rw [harg, hnorm]; exact ⟨hdom, hθ, by linarith⟩
    · rintro ⟨_, hθ, hr⟩
      refine ⟨(1 + z / (k : ℂ)).arg, ‖1 + z / (k : ℂ)‖ - r₁ (1 + z / (k : ℂ)).arg,
        ⟨hθ, sub_pos.mpr hr⟩, ?_⟩
      dsimp [Φ]; rw [add_sub_cancel]; exact (z_eq_of_shift hk z).symm
  exact himg ▸ (isPreconnected_Ioo.prod isPreconnected_Ioi).image Φ hΦ_cont

private lemma isBounded_sublevel_omegaUpper_coe {k γ ε M : ℝ} (hk : 0 < k) :
    Bornology.IsBounded
      {z ∈ omegaUpper (k : WithTop ℝ) γ |
        ε ≤ (tsallisFun (k : WithTop ℝ) γ z).im ∧ ‖tsallisFun (k : WithTop ℝ) γ z‖ ≤ M} := by
  let C : ℝ := |γ| + 1 / k
  have hC : 0 < C := by positivity
  let R : ℝ := max 2 ((M * C) ^ (1 / k))
  rw [isBounded_iff_forall_norm_le]
  refine ⟨k * (R + 1), fun z ⟨hz_up, _, hz_M⟩ ↦ ?_⟩
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  set r : ℝ := ‖1 + z / (k : ℂ)‖
  have hz_eq : z = (k : ℂ) * ((1 + z / (k : ℂ)) - 1) := by field_simp [hkC]; ring
  have hr_le : r ≤ R := by
    rcases le_or_gt r 2 with hle | hgt
    · exact hle.trans (le_max_left _ _)
    · have hzn_ge : k ≤ ‖z‖ := by
        have h1 : r - 1 ≤ ‖(1 + z / (k : ℂ)) - 1‖ := by
          simpa [r] using norm_sub_norm_le (1 + z / (k : ℂ)) 1
        have h2 : ‖z‖ = k * ‖(1 + z / (k : ℂ)) - 1‖ := by
          conv_lhs => rw [hz_eq]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
        nlinarith
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (hk.trans_le hzn_ge)
      have hγz_ne : 1 + (γ : ℂ) * z ≠ 0 := fun h0 ↦ by
        rcases eq_or_ne γ 0 with rfl | hγ
        · simp at h0
        · have him := congr_arg Complex.im h0
          simp only [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, zero_add,
            Complex.zero_im] at him
          exact hz_up.2.ne' ((mul_eq_zero.mp him).resolve_left hγ)
      have hden_pos : 0 < ‖1 + (γ : ℂ) * z‖ := norm_pos_iff.mpr hγz_ne
      have hden_le : ‖1 + (γ : ℂ) * z‖ ≤ ‖z‖ * C := by
        have hfac : 1 + (γ : ℂ) * z = z * ((γ : ℂ) + 1 / z) := by field_simp [hz_ne]; ring
        have htri : ‖(γ : ℂ) + 1 / z‖ ≤ C := by
          calc ‖(γ : ℂ) + 1 / z‖ ≤ ‖(γ : ℂ)‖ + ‖1 / z‖ := norm_add_le _ _
            _ = |γ| + 1 / ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs, norm_div, norm_one]
            _ ≤ |γ| + 1 / k := add_le_add le_rfl (one_div_le_one_div_of_le hk hzn_ge)
        rw [hfac, norm_mul]
        exact mul_le_mul_of_nonneg_left htri (norm_nonneg z)
      have hcpow_norm : ‖(1 + z / (k : ℂ)) ^ (k : ℂ)‖ = r ^ k := by
        have hw_ne : 1 + z / (k : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith : 0 < r)
        rw [Complex.norm_cpow_of_ne_zero hw_ne (k : ℂ), Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, Real.exp_zero, div_one]
      have hfn : ‖tsallisFun (k : WithTop ℝ) γ z‖ = ‖z‖ / ‖1 + (γ : ℂ) * z‖ * r ^ k := by
        rw [tsallisFun_coe, norm_mul, norm_div, hcpow_norm]
      have hrat : 1 / C ≤ ‖z‖ / ‖1 + (γ : ℂ) * z‖ := by
        rw [div_le_div_iff₀ hC hden_pos]; linarith
      have hrk_le : r ^ k ≤ M * C := by
        have h1 : 1 / C * r ^ k ≤ M :=
          (mul_le_mul_of_nonneg_right hrat
            (Real.rpow_pos_of_pos (by linarith : 0 < r) k).le).trans (hfn ▸ hz_M)
        rw [one_div_mul_eq_div, div_le_iff₀ hC] at h1; exact h1
      have hr_pow : r = (r ^ k) ^ (1 / k) := by
        rw [← Real.rpow_mul (by linarith : 0 ≤ r), mul_one_div_cancel hk.ne', Real.rpow_one]
      rw [hr_pow]
      exact (Real.rpow_le_rpow (Real.rpow_nonneg (by linarith : 0 ≤ r) k) hrk_le
        (by positivity)).trans (le_max_right _ _)
  have hzn : ‖z‖ ≤ k * (r + 1) := by
    calc ‖z‖ = k * ‖(1 + z / (k : ℂ)) - 1‖ := by
          conv_lhs => rw [hz_eq]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
      _ ≤ k * (r + 1) := mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans_eq (by rw [norm_one])) hk.le
  nlinarith

private lemma closure_sublevel_subset_omegaUpper_epigraph {k γ Θ ε M : ℝ} {r₁ : ℝ → ℝ}
    (hk : 0 < k) (hΘ_lt_pi : Θ < Real.pi) (hΘ_le_div : Θ ≤ Real.pi / k) (hε : 0 < ε)
    (heven : ∀ θ, r₁ (-θ) = r₁ θ) (hr₁_cont : ContinuousOn r₁ (Ioo 0 Θ))
    (htop : Tendsto r₁ (𝓝[<] Θ) atTop)
    (hΩ : omegaDomain (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        |(1 + z / (k : ℂ)).arg| < Θ ∧ r₁ (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖})
    (hU : omegaUpper (k : WithTop ℝ) γ =
      {z ∈ domainF (k : WithTop ℝ) γ |
        (1 + z / (k : ℂ)).arg ∈ Ioo 0 Θ ∧ r₁ (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖})
    (hneg_k : -(k : ℂ) ∉ closure (omegaDomain (k : WithTop ℝ) γ))
    (hden_cl : ∀ z ∈ closure (omegaDomain (k : WithTop ℝ) γ), 1 + (γ : ℂ) * z ≠ 0)
    (hroot : ∀ θ ∈ Ioo 0 Θ,
      (γ * k) * r₁ θ ^ 2 + polarB k (γ * k) θ * r₁ θ + (γ * k - 1) = 0) :
    let S := {z ∈ omegaUpper (k : WithTop ℝ) γ |
      ε ≤ (tsallisFun (k : WithTop ℝ) γ z).im ∧ ‖tsallisFun (k : WithTop ℝ) γ z‖ ≤ M}
    closure S ⊆ omegaUpper (k : WithTop ℝ) γ := by
  intro S z₀ hz₀
  have hS_sub : S ⊆ omegaDomain (k : WithTop ℝ) γ := fun _ hz ↦ hz.1.1
  have hz₀_cl : z₀ ∈ closure (omegaDomain (k : WithTop ℝ) γ) := closure_mono hS_sub hz₀
  have hz₀_ne_k : z₀ ≠ -(k : ℂ) := fun heq ↦ hneg_k (heq ▸ hz₀_cl)
  have hr₀_pos : 0 < ‖1 + z₀ / (k : ℂ)‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ hz₀_ne_k ?_
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have h0' := h0; field_simp [hkC] at h0'
    exact eq_of_sub_eq_zero (by linear_combination h0')
  have hγz₀_ne : 1 + (γ : ℂ) * z₀ ≠ 0 := hden_cl z₀ hz₀_cl
  have hθ₀_abs_le : |(1 + z₀ / (k : ℂ)).arg| ≤ Θ :=
    abs_arg_le_of_mem_closure hk hΘ_lt_pi.le
      (fun u hu ↦ by rw [hΩ] at hu; exact hu.2.1) hr₀_pos hz₀_cl
  have hθ₀_abs_lt : |(1 + z₀ / (k : ℂ)).arg| < Θ := by
    refine lt_of_le_of_ne hθ₀_abs_le fun heq ↦ ?_
    have hslit := shiftedPolar_mem_slitPlane hr₀_pos (heq.trans_lt hΘ_lt_pi)
    obtain ⟨l, hlΘ, hgt⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (htop.eventually (eventually_gt_atTop (‖1 + z₀ / (k : ℂ)‖ + 1)))
    obtain ⟨w, hwS⟩ := mem_closure_iff_nhds.mp hz₀ univ Filter.univ_mem
    have hwθ : |(1 + w / (k : ℂ)).arg| < Θ := by
      have hwΩ := hS_sub hwS.2; rw [hΩ] at hwΩ; exact hwΩ.2.1
    have hc_arg : ContinuousAt (fun u : ℂ ↦ |(1 + u / (k : ℂ)).arg|) z₀ :=
      continuous_abs.continuousAt.comp <| ContinuousAt.comp (f := fun u : ℂ ↦ 1 + u / (k : ℂ))
        (Complex.continuousAt_arg hslit)
        (by fun_prop : Continuous fun u : ℂ ↦ 1 + u / (k : ℂ)).continuousAt
    have hc_norm : ContinuousAt (fun u : ℂ ↦ ‖1 + u / (k : ℂ)‖) z₀ :=
      (by fun_prop : Continuous fun u : ℂ ↦ ‖1 + u / (k : ℂ)‖).continuousAt
    obtain ⟨u, ⟨hu_δ, hu_n⟩, huS⟩ := mem_closure_iff_nhds.mp hz₀ _ <|
      (hc_arg.eventually (lt_mem_nhds (heq.symm ▸ max_lt ((abs_nonneg _).trans_lt hwθ) hlΘ))).and
        (hc_norm.eventually (gt_mem_nhds (by linarith :
          ‖1 + z₀ / (k : ℂ)‖ < ‖1 + z₀ / (k : ℂ)‖ + 1)))
    have huΩ := hS_sub huS; rw [hΩ] at huΩ
    have hbig : ‖1 + z₀ / (k : ℂ)‖ + 1 < r₁ |(1 + u / (k : ℂ)).arg| :=
      hgt ⟨(le_max_right 0 l).trans_lt hu_δ, huΩ.2.1⟩
    have hev : r₁ |(1 + u / (k : ℂ)).arg| = r₁ (1 + u / (k : ℂ)).arg := by
      rcases le_or_gt 0 (1 + u / (k : ℂ)).arg with hge | hlt
      · rw [abs_of_nonneg hge]
      · rw [abs_of_neg hlt, heven]
    linarith [huΩ.2.2]
  have hz₀_dom : z₀ ∈ domainF (k : WithTop ℝ) γ :=
    (mem_domainF_coe_iff_of_shiftedPolar hk hr₀_pos (hθ₀_abs_lt.trans hΘ_lt_pi)).mpr hγz₀_ne
  have hcont_im : ContinuousAt (fun w : ℂ ↦ (tsallisFun (k : WithTop ℝ) γ w).im) z₀ :=
    Complex.continuous_im.continuousAt.comp
      ((differentiableOn_tsallisFun (k : WithTop ℝ) γ).continuousOn.continuousAt
        ((isOpen_domainF (k : WithTop ℝ) γ).mem_nhds hz₀_dom))
  have him_ge_ε : ε ≤ (tsallisFun (k : WithTop ℝ) γ z₀).im := by
    by_contra! hlt
    obtain ⟨z, hz_lt, hzS⟩ :=
      mem_closure_iff_nhds.mp hz₀ _ (hcont_im.eventually (gt_mem_nhds hlt))
    exact not_le.mpr hz_lt hzS.2.1
  have him_nn : 0 ≤ z₀.im := closure_minimal (fun (_ : ℂ) (hz : _ ∈ S) ↦ hz.1.2.le)
    (isClosed_le continuous_const Complex.continuous_im) hz₀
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
  have hθ₀_mem : (1 + z₀ / (k : ℂ)).arg ∈ Ioo 0 Θ := ⟨hθ₀_pos, abs_of_pos hθ₀_pos ▸ hθ₀_abs_lt⟩
  have hθ₀_min : (1 + z₀ / (k : ℂ)).arg ∈ Ioo 0 (min Real.pi (Real.pi / k)) :=
    ⟨hθ₀_pos, lt_min (hθ₀_mem.2.trans hΘ_lt_pi) (hθ₀_mem.2.trans_le hΘ_le_div)⟩
  have hr₀_ge : r₁ (1 + z₀ / (k : ℂ)).arg ≤ ‖1 + z₀ / (k : ℂ)‖ := by
    have hslit := shiftedPolar_mem_slitPlane hr₀_pos (hθ₀_abs_lt.trans hΘ_lt_pi)
    have hc_arg : ContinuousAt (fun u : ℂ ↦ (1 + u / (k : ℂ)).arg) z₀ :=
      (Complex.continuousAt_arg hslit).comp (f := fun u : ℂ ↦ 1 + u / (k : ℂ))
        (by fun_prop : Continuous fun u : ℂ ↦ 1 + u / (k : ℂ)).continuousAt
    have hc_r1 : ContinuousAt (fun u : ℂ ↦ r₁ (1 + u / (k : ℂ)).arg) z₀ :=
      ContinuousAt.comp (g := r₁)
        (hr₁_cont.continuousAt (Ioo_mem_nhds hθ₀_mem.1 hθ₀_mem.2)) hc_arg
    have hc_diff : ContinuousAt (fun u : ℂ ↦ ‖1 + u / (k : ℂ)‖ - r₁ (1 + u / (k : ℂ)).arg) z₀ :=
      ((by fun_prop : Continuous fun u : ℂ ↦ ‖1 + u / (k : ℂ)‖).continuousAt).sub hc_r1
    by_contra! hlt
    obtain ⟨u, hu_neg, huS⟩ := mem_closure_iff_nhds.mp hz₀ _
      (hc_diff.eventually (gt_mem_nhds (sub_neg.mpr hlt)))
    have hu_lt : ‖1 + u / (k : ℂ)‖ - r₁ (1 + u / (k : ℂ)).arg < 0 := hu_neg
    have huU := huS.1; rw [hU] at huU
    linarith [huU.2.2]
  have hquad_pos : 0 < (γ * k) * ‖1 + z₀ / (k : ℂ)‖ ^ 2 +
      polarB k (γ * k) (1 + z₀ / (k : ℂ)).arg * ‖1 + z₀ / (k : ℂ)‖ + (γ * k - 1) := by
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
  have hr₀_gt : r₁ (1 + z₀ / (k : ℂ)).arg < ‖1 + z₀ / (k : ℂ)‖ :=
    lt_of_le_of_ne hr₀_ge fun heq ↦ by
      have h0 := hroot _ hθ₀_mem
      rw [heq] at h0; linarith
  rw [hU]; exact ⟨hz₀_dom, hθ₀_mem, hr₀_gt⟩

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma = 0$, $f_{\kappa,0}$ maps
$\Omega_{\kappa,0} \cap \mathbb{C}^+$ bijectively onto $\mathbb{C}^+$. -/
theorem bijOn_omegaUpper_coe_zero {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    Set.BijOn (tsallisFun (k : WithTop ℝ) 0) (omegaUpper (k : WithTop ℝ) 0)
      {w : ℂ | 0 < w.im} := by
  have hk1_pos : 0 < k + 1 := by linarith
  have hΘ_lt_pi : Real.pi / (k + 1) < Real.pi :=
    (div_lt_iff₀ hk1_pos).mpr (by nlinarith [Real.pi_pos])
  have hΘ_le_div : Real.pi / (k + 1) ≤ Real.pi / k :=
    (div_lt_div_of_pos_left Real.pi_pos hk (by linarith)).le
  have hr0_cont : ContinuousOn (polarRZero k) (Ioo 0 (Real.pi / (k + 1))) := by
    refine ContinuousOn.congr (f := fun θ ↦ Real.sin (k * θ) / Real.sin ((k + 1) * θ)) ?_
      fun θ hθ ↦ polarRZero_of_ne_zero hθ.1.ne'
    refine ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin (k * θ)).continuousOn).div
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin ((k + 1) * θ)).continuousOn) fun θ hθ ↦ ?_
    exact (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk1_pos hθ.1,
      mul_comm θ (k + 1) ▸ (lt_div_iff₀ hk1_pos).mp hθ.2⟩).ne'
  have hr0_pos : ∀ θ ∈ Ioo 0 (Real.pi / (k + 1)), 0 < polarRZero k θ := fun θ hθ ↦
    polarRZero_pos_of_abs_lt hk
      ⟨by linarith [hθ.1, div_pos Real.pi_pos hk1_pos, neg_div (k + 1) Real.pi], hθ.2⟩
  refine bijOn_omegaUpper_of_proper (omegaUpper_coe_nonempty hk 0)
    (isPreconnected_omegaUpper_epigraph hk hΘ_lt_pi.le hr0_cont hr0_pos
      (omegaUpper_coe_zero_eq hk hk1))
    (mapsTo_omegaUpper_coe_zero hk hk1)
    (fun _ hz ↦ deriv_tsallisFun_ne_zero_of_gamma_nonpos le_rfl
      (omegaUpper_subset_domainF (k : WithTop ℝ) 0 hz) hz.2.ne')
    (fun _ hε _ _ ↦ ⟨isBounded_sublevel_omegaUpper_coe hk,
      closure_sublevel_subset_omegaUpper_epigraph hk hΘ_lt_pi hΘ_le_div hε (polarRZero_neg k)
        hr0_cont (tendsto_polar_asymptote_zero hk hk1).1 (omegaDomain_coe_zero hk hk1)
        (omegaUpper_coe_zero_eq hk hk1) (omegaDomain_coe_zero_frontier hk hk1).2
        (fun _ _ ↦ by simp) fun θ hθ ↦ by
          rw [zero_mul, zero_mul, zero_add, zero_sub, polarB_zero_mul_polarRZero hk hθ,
            add_neg_cancel]⟩)

/-- For $\kappa > 1$, $\gamma > 0$, and $\Delta_{\kappa,\gamma} \ge 0$, $f_{\kappa,\gamma}$ maps
$\Omega_{\kappa,\gamma} \cap \mathbb{C}^+$ bijectively onto $\mathbb{C}^+$. -/
theorem bijOn_omegaUpper_coe_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaUpper (k : WithTop ℝ) γ)
      {w : ℂ | 0 < w.im} := by
  have hk0 : 0 < k := by linarith
  have ha0 : 0 < γ * k := mul_pos hγ hk0
  have hΘ_lt_pi : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  obtain ⟨hpos_disc, hrp_cont, hneg_k, hneg_inv⟩ :=
    polarRPlus_pos_and_cont_of_gt_one_pos_disc_nonneg hk hγ hΔ
  have hden_cl : ∀ z ∈ closure (omegaDomain (k : WithTop ℝ) γ), 1 + (γ : ℂ) * z ≠ 0 := by
    intro z hz h0
    apply hneg_inv
    have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
    have hzeq : -1 / (γ : ℂ) = z :=
      eq_of_sub_eq_zero (by field_simp [hγC]; linear_combination -h0)
    exact hzeq ▸ hz
  refine bijOn_omegaUpper_of_proper (omegaUpper_coe_nonempty hk0 γ)
    (isPreconnected_omegaUpper_epigraph hk0 hΘ_lt_pi.le hrp_cont
      (fun θ hθ ↦ (hpos_disc θ ⟨hθ.1.le, hθ.2⟩).1)
      (omegaUpper_coe_of_gt_one_pos_disc_nonneg_eq hk hγ hΔ))
    (mapsTo_omegaUpper_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ)
    (fun _ hz ↦ deriv_tsallisFun_ne_zero_of_disc_nonneg hΔ
      (omegaUpper_subset_domainF (k : WithTop ℝ) γ hz) hz.2.ne')
    (fun _ hε _ _ ↦ ⟨isBounded_sublevel_omegaUpper_coe hk0,
      closure_sublevel_subset_omegaUpper_epigraph hk0 hΘ_lt_pi le_rfl hε
        (polarRPlus_neg k (γ * k)) hrp_cont (tendsto_polar_asymptote_pos hk ha0).1
        (omegaDomain_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ)
        (omegaUpper_coe_of_gt_one_pos_disc_nonneg_eq hk hγ hΔ) hneg_k hden_cl fun θ hθ ↦ by
          have hD := (hpos_disc θ ⟨hθ.1.le, hθ.2⟩).2
          have hsq : Real.sqrt (polarDisc k (γ * k) θ) ^ 2 =
              polarB k (γ * k) θ ^ 2 - 4 * (γ * k) * (γ * k - 1) := by
            rw [Real.sq_sqrt hD, polarDisc_def]
          rw [polarRPlus_def]; field_simp [ha0.ne']; linear_combination hsq⟩)

private lemma injOn_real_omegaDomain_coe_of_Ioi {k γ a : ℝ} (hk : 0 < k)
    (hslice : {x : ℝ | (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} = Ioi a)
    (h1a : 0 < 1 + a / k) (hmono : StrictMonoOn (fRealPos k γ) (Ici a)) :
    Set.InjOn (tsallisFun (k : WithTop ℝ) γ) {z ∈ omegaDomain (k : WithTop ℝ) γ | z.im = 0} := by
  intro z₁ ⟨hz₁, him₁⟩ z₂ ⟨hz₂, him₂⟩ heq
  have hz₁_eq : z₁ = (z₁.re : ℂ) := Complex.ext rfl (by simpa using him₁)
  have hz₂_eq : z₂ = (z₂.re : ℂ) := Complex.ext rfl (by simpa using him₂)
  rw [hz₁_eq] at hz₁ heq; rw [hz₂_eq] at hz₂ heq
  have hx₁ : a < z₁.re := by
    have h : z₁.re ∈ {x : ℝ | (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} := hz₁
    rwa [hslice, mem_Ioi] at h
  have hx₂ : a < z₂.re := by
    have h : z₂.re ∈ {x : ℝ | (x : ℂ) ∈ omegaDomain (k : WithTop ℝ) γ} := hz₂
    rwa [hslice, mem_Ioi] at h
  have hpos₁ : 0 < 1 + z₁.re / k := by linarith [div_lt_div_of_pos_right hx₁ hk]
  have hpos₂ : 0 < 1 + z₂.re / k := by linarith [div_lt_div_of_pos_right hx₂ hk]
  have hre_eq : fRealPos k γ z₁.re = fRealPos k γ z₂.re := by
    have h := congr_arg Complex.re heq
    rwa [tsallisFun_coe_ofReal_pos (γ := γ) hpos₁, tsallisFun_coe_ofReal_pos (γ := γ) hpos₂,
      Complex.ofReal_re, Complex.ofReal_re] at h
  have hxeq := hmono.injOn hx₁.le hx₂.le hre_eq
  rw [hz₁_eq, hz₂_eq, hxeq]

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma = 0$, $f_{\kappa,0}$ maps the principal
domain $\Omega_{\kappa,0}$ bijectively onto $\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem bijOn_omegaDomain_coe_zero {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    Set.BijOn (tsallisFun (k : WithTop ℝ) 0) (omegaDomain (k : WithTop ℝ) 0)
      (slitComplement (k : WithTop ℝ) 0) :=
  (bijOn_omegaDomain_and_hasMainBranch (by simp [hk.ne']) (isClosed_cutSetS_coe_zero hk hk1)
    (injOn_real_omegaDomain_coe_of_Ioi hk (realSlice_coe_zero hk hk1)
      (quadAlpha2_coe_zero_props hk).2.2.2.2 (strictMonoOn_fRealPos_zero hk).1)
    (bijOn_omegaUpper_coe_zero hk hk1)).1

/-- For finite $\kappa > 0$ ($\kappa \neq 1$) and $\gamma = 0$, the main branch $W_{\kappa,0}$
exists on $\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem hasMainBranch_coe_zero {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    HasMainBranch (k : WithTop ℝ) 0 :=
  (bijOn_omegaDomain_and_hasMainBranch (by simp [hk.ne']) (isClosed_cutSetS_coe_zero hk hk1)
    (injOn_real_omegaDomain_coe_of_Ioi hk (realSlice_coe_zero hk hk1)
      (quadAlpha2_coe_zero_props hk).2.2.2.2 (strictMonoOn_fRealPos_zero hk).1)
    (bijOn_omegaUpper_coe_zero hk hk1)).2.1

/-- For $\kappa > 1$, $\gamma > 0$, and $\Delta_{\kappa,\gamma} \ge 0$, $f_{\kappa,\gamma}$ maps
the principal domain $\Omega_{\kappa,\gamma}$ bijectively onto
$\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem bijOn_omegaDomain_coe_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) :
    Set.BijOn (tsallisFun (k : WithTop ℝ) γ) (omegaDomain (k : WithTop ℝ) γ)
      (slitComplement (k : WithTop ℝ) γ) := by
  have hk0 : 0 < k := by linarith
  obtain ⟨_, _, hshift, hrp0_pos, _, _, _, _⟩ :=
    quadAlpha_props_of_gt_one_pos_disc_nonneg hk hγ hΔ
  exact (bijOn_omegaDomain_and_hasMainBranch (by simp [hk0.ne'])
    (isClosed_cutSetS_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ)
    (injOn_real_omegaDomain_coe_of_Ioi hk0 (realSlice_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ)
      (hshift.symm ▸ hrp0_pos) (strictMonoOn_fRealPos_of_gt_one_pos_disc_nonneg hk hγ hΔ).1)
    (bijOn_omegaUpper_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ)).1

/-- For $\kappa > 1$, $\gamma > 0$, and $\Delta_{\kappa,\gamma} \ge 0$, the main branch
$W_{\kappa,\gamma}$ exists on $\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem hasMainBranch_coe_of_gt_one_pos_disc_nonneg {k γ : ℝ} (hk : 1 < k) (hγ : 0 < γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) : HasMainBranch (k : WithTop ℝ) γ := by
  have hk0 : 0 < k := by linarith
  obtain ⟨_, _, hshift, hrp0_pos, _, _, _, _⟩ :=
    quadAlpha_props_of_gt_one_pos_disc_nonneg hk hγ hΔ
  exact (bijOn_omegaDomain_and_hasMainBranch (by simp [hk0.ne'])
    (isClosed_cutSetS_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ)
    (injOn_real_omegaDomain_coe_of_Ioi hk0 (realSlice_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ)
      (hshift.symm ▸ hrp0_pos) (strictMonoOn_fRealPos_of_gt_one_pos_disc_nonneg hk hγ hΔ).1)
    (bijOn_omegaUpper_coe_of_gt_one_pos_disc_nonneg hk hγ hΔ)).2.1

/-- Unified main-branch existence for $\kappa > 1$, $\gamma \ge 0$, and
$\Delta_{\kappa,\gamma} \ge 0$. -/
theorem hasMainBranch_coe_nonneg_of_gt_one {k γ : ℝ} (hk : 1 < k) (hγ : 0 ≤ γ)
    (hΔ : 0 ≤ quadDisc (k : WithTop ℝ) γ) : HasMainBranch (k : WithTop ℝ) γ :=
  (eq_or_lt_of_le hγ).elim (fun h0 ↦ h0 ▸ hasMainBranch_coe_zero (by linarith) hk.ne')
    (fun hpos ↦ hasMainBranch_coe_of_gt_one_pos_disc_nonneg hk hpos hΔ)

end Papers.arxiv_2011_06199
