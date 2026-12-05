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
public import Papers.arxiv_2011_06199.OmegaKappaInfty
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complete Bijectivity, Cut-Set, and Main-Branch Analysis at Infinite Deformation Parameter

Complete Section 4 analysis for the infinite deformation parameter $\kappa = \infty$ across all
real values $\gamma \in \mathbb{R}$ for Hideto Nakashima and Piotr Graczyk, *Analysis on
Lambert-Tsallis functions* (`arXiv:2011.06199v1`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_06199.omegaDomain_top_real_of_neg`,
  `Papers.arxiv_2011_06199.tsallisFun_top_quadAlpha_lt_of_neg`,
  `Papers.arxiv_2011_06199.cutSetS_top_of_neg`,
  `Papers.arxiv_2011_06199.omegaDomain_top_real_zero`,
  `Papers.arxiv_2011_06199.cutSetS_top_zero`,
  `Papers.arxiv_2011_06199.omegaDomain_top_real_of_pos_le_quarter`,
  `Papers.arxiv_2011_06199.cutSetS_top_of_pos_le_quarter`,
  `Papers.arxiv_2011_06199.omegaDomain_top_real_of_gt_quarter`,
  `Papers.arxiv_2011_06199.cutSetS_top_of_gt_quarter`,
  `Papers.arxiv_2011_06199.isClosed_cutSetS_top`,
  `Papers.arxiv_2011_06199.lemma_cutSetS_top_endpoint_counterexample`: exact real slices,
  critical-value ordering, and real branch-cut sets $\mathcal{S}$ across all
  $\gamma \in \mathbb{R}$.
* `Papers.arxiv_2011_06199.tsallisFun_top_im_eq_mul_implicit`,
  `Papers.arxiv_2011_06199.mapsTo_omegaUpper_top`,
  `Papers.arxiv_2011_06199.bijOn_omegaUpper_top_of_le_quarter`,
  `Papers.arxiv_2011_06199.bijOn_omegaDomain_top_of_le_quarter`,
  `Papers.arxiv_2011_06199.hasMainBranch_top_of_le_quarter`: upper-half-plane mapping, properness,
  global bijectivity on $\Omega_{\infty,\gamma} \cap \mathbb{C}^+$ and $\Omega_{\infty,\gamma}$,
  and existence of $W_{\infty,\gamma}$ for $\gamma \le 1/4$.
* `Papers.arxiv_2011_06199.not_hasMainBranch_top_of_gt_quarter`,
  `Papers.arxiv_2011_06199.quadAlpha1_mem_omegaUpper_top_of_gt_quarter`,
  `Papers.arxiv_2011_06199.not_injOn_omegaUpper_top_of_gt_quarter`,
  `Papers.arxiv_2011_06199.not_bijOn_omegaUpper_top_of_gt_quarter`,
  `Papers.arxiv_2011_06199.image_frontier_omegaDomain_top_of_gt_quarter`,
  `Papers.arxiv_2011_06199.hasMainBranch_top_iff`: failure for $\gamma > 1/4$, boundary image
  $(-\infty, 0)$, and full criterion `HasMainBranch ⊤ γ ↔ γ ≤ 1 / 4`.

## Source correspondence

* Section 1.2, Theorem 1.2(v) (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 302–314).
* Section 4.1–4.2, Lemma 4.3, Lemma 4.4(1),(2),(4) (`Analysis_of_Lambert_Tsallis_functions.tex`,
  lines 1800–1866 and 2030–2242).

## Formalization notes

* Equation (5) (`arXiv:2011.06199v1`, lines 281–284) defines
  $\mathcal{S} := \mathbb{R} \setminus f_{\kappa,\gamma}(\Omega_{\kappa,\gamma} \cap \mathbb{R})$
  with open $\Omega_{\kappa,\gamma}$, so the critical values $f_{\infty,\gamma}(\alpha_i)$ belong
  to $\mathcal{S}$ (`Icc` / `Iic`) rather than open intervals as printed in Lemma 4.3 (line 1809)
  and Lemma 4.4(1)–(2) (lines 2034 and 2037); see `lemma_cutSetS_top_endpoint_counterexample`.
-/

public section

namespace Papers.arxiv_2011_06199

open Filter Function Set
open scoped Topology ComplexConjugate

/-! ### Part 1: Real Slice, Monotonicity, and Exact Cut Set $\mathcal{S}$ at $\kappa = \infty$ -/

private noncomputable def fReal (γ x : ℝ) : ℝ := x / (1 + γ * x) * Real.exp x

private lemma tsallisFun_top_ofReal (γ x : ℝ) :
    tsallisFun ⊤ γ (x : ℂ) = ((fReal γ x : ℝ) : ℂ) := by
  simp [tsallisFun_top, fReal, Complex.ofReal_exp]

private lemma tsallisFun_top_ofReal_re (γ x : ℝ) :
    (tsallisFun ⊤ γ (x : ℂ)).re = fReal γ x := by
  rw [tsallisFun_top_ofReal, Complex.ofReal_re]

private lemma mem_domainF_top_ofReal_iff {γ x : ℝ} (hγ : γ ≠ 0) :
    (x : ℂ) ∈ domainF ⊤ γ ↔ x ≠ -1 / γ := by
  rw [domainF_top, Set.mem_ofPred_eq, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  exact ⟨fun h heq ↦ h (by rw [heq]; field_simp [hγ]; ring),
    fun h h0 ↦ h (by field_simp [hγ]; linear_combination h0)⟩

private lemma mem_domainF_top_of_im_ne_zero {γ : ℝ} {z : ℂ} (him : z.im ≠ 0) :
    z ∈ domainF ⊤ γ := by
  rw [domainF_top, Set.mem_ofPred_eq]; intro h0
  rcases eq_or_ne γ 0 with rfl | hγ; · simp at h0
  have h := congr_arg Complex.im h0
  simp only [Complex.add_im, Complex.one_im, Complex.im_ofReal_mul, zero_add, Complex.zero_im] at h
  exact mul_ne_zero hγ him h

private lemma implicitFOffAxis_top_eq_inftyH {γ x y : ℝ} (hγ : γ ≠ 0) (hy : y ≠ 0) :
    implicitFOffAxis ⊤ γ x y = γ * ((x + 1 / (2 * γ)) ^ 2 - inftyH γ y) := by
  rw [implicitFOffAxis_top, inftyH_of_ne_zero hy]; field_simp [hγ]; ring

private lemma inftyX_zero_eq_quadAlpha_re {γ : ℝ} (hγ : γ ≠ 0) (hle : γ ≤ 1 / 4) :
    inftyX1 γ 0 = (quadAlpha1 ⊤ γ).re ∧ inftyX2 γ 0 = (quadAlpha2 ⊤ γ).re ∧
      quadAlpha1 ⊤ γ = ((quadAlpha1 ⊤ γ).re : ℂ) ∧
      quadAlpha2 ⊤ γ = ((quadAlpha2 ⊤ γ).re : ℂ) := by
  have hΔ : 0 ≤ quadDisc ⊤ γ := by rw [quadDisc_top]; linarith
  obtain ⟨him1, him2⟩ := quadAlpha_im_eq_zero_of_disc_nonneg hΔ
  have hc1 : quadAlpha1 ⊤ γ = ((quadAlpha1 ⊤ γ).re : ℂ) := Complex.ext rfl (by simpa using him1)
  have hc2 : quadAlpha2 ⊤ γ = ((quadAlpha2 ⊤ γ).re : ℂ) := Complex.ext rfl (by simpa using him2)
  have hH : 0 ≤ inftyH γ 0 := by rw [inftyH_zero]; exact div_nonneg (by linarith) (by positivity)
  have hdiv : (-1 : ℝ) / (2 * γ) = -(1 / (2 * γ)) := by ring
  have hsq_mem (α : ℂ) (hc : α = (α.re : ℂ)) (hq : quadPoly ⊤ γ α = 0) :
      α.re = inftyX1 γ 0 ∨ α.re = inftyX2 γ 0 := by
    have hre : γ * α.re ^ 2 + α.re + 1 = 0 := by
      have h := congr_arg Complex.re hq; conv_lhs at h => rw [hc, quadPoly_top]
      simpa [pow_two] using h
    have hsq : (α.re + 1 / (2 * γ)) ^ 2 = Real.sqrt (inftyH γ 0) ^ 2 := by
      rw [Real.sq_sqrt hH, inftyH_zero]
      have hid : γ * ((α.re + 1 / (2 * γ)) ^ 2 - (1 - 4 * γ) / (4 * γ ^ 2)) =
          γ * α.re ^ 2 + α.re + 1 := by field_simp [hγ]; ring
      rw [hre] at hid; exact sub_eq_zero.mp ((mul_eq_zero.mp hid).resolve_left hγ)
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hp | hn
    · exact Or.inr (by rw [inftyX2_def, hdiv]; linarith)
    · exact Or.inl (by rw [inftyX1_def, hdiv]; linarith)
  have hm1 := hsq_mem (quadAlpha1 ⊤ γ) hc1 (quadPoly_quadAlpha1_of_ne_zero ⊤ hγ)
  have hm2 := hsq_mem (quadAlpha2 ⊤ γ) hc2 (quadPoly_quadAlpha2_of_ne_zero ⊤ hγ)
  rcases eq_or_lt_of_le hΔ with h0 | hpos
  · have hH0 : inftyH γ 0 = 0 := by
      rw [inftyH_zero, show 1 - 4 * γ = quadDisc ⊤ γ from (quadDisc_top γ).symm, ← h0]; simp
    have hx_eq : inftyX1 γ 0 = inftyX2 γ 0 := by simp [inftyX1_def, inftyX2_def, hH0]
    exact ⟨by rcases hm1 with h | h <;> linarith, by rcases hm2 with h | h <;> linarith, hc1, hc2⟩
  · have hlt_α := quadAlpha1_re_lt_quadAlpha2_re_of_disc_pos hγ hpos
    have hH_pos : 0 < inftyH γ 0 := by
      rw [inftyH_zero, show 1 - 4 * γ = quadDisc ⊤ γ from (quadDisc_top γ).symm]
      exact div_pos hpos (mul_pos (by norm_num) (sq_pos_of_ne_zero hγ))
    have hlt_x : inftyX1 γ 0 < inftyX2 γ 0 := by
      rw [inftyX1_def, inftyX2_def]; linarith [Real.sqrt_pos.mpr hH_pos]
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact absurd (by linarith : (quadAlpha1 ⊤ γ).re = (quadAlpha2 ⊤ γ).re) hlt_α.ne
    · exact ⟨h1.symm, h2.symm, hc1, hc2⟩
    · exfalso; linarith
    · exact absurd (by linarith : (quadAlpha1 ⊤ γ).re = (quadAlpha2 ⊤ γ).re) hlt_α.ne

private lemma quad_root_props {γ : ℝ} (hγ : γ ≠ 0) (hle : γ ≤ 1 / 4) :
    let α₁ := (quadAlpha1 ⊤ γ).re
    let α₂ := (quadAlpha2 ⊤ γ).re
    γ * α₁ ^ 2 + α₁ + 1 = 0 ∧ γ * α₂ ^ 2 + α₂ + 1 = 0 ∧
      fReal γ α₁ = -α₁ ^ 2 * Real.exp α₁ ∧ fReal γ α₂ = -α₂ ^ 2 * Real.exp α₂ ∧
      fReal γ α₁ < 0 ∧ fReal γ α₂ < 0 ∧
      ∀ x : ℝ, γ * x ^ 2 + x + 1 = γ * (x - α₁) * (x - α₂) := by
  intro α₁ α₂
  obtain ⟨_, _, hc1, hc2⟩ := inftyX_zero_eq_quadAlpha_re hγ hle
  have hq1 : γ * α₁ ^ 2 + α₁ + 1 = 0 := by
    have h := congr_arg Complex.re (quadPoly_quadAlpha1_of_ne_zero ⊤ hγ)
    rw [hc1, quadPoly_top] at h; simpa [pow_two] using h
  have hq2 : γ * α₂ ^ 2 + α₂ + 1 = 0 := by
    have h := congr_arg Complex.re (quadPoly_quadAlpha2_of_ne_zero ⊤ hγ)
    rw [hc2, quadPoly_top] at h; simpa [pow_two] using h
  have hmagic (α : ℝ) (hq : γ * α ^ 2 + α + 1 = 0) :
      fReal γ α = -α ^ 2 * Real.exp α ∧ fReal γ α < 0 := by
    have hprod : α * (1 + γ * α) = -1 := by linarith
    have hα0 : α ≠ 0 := fun h ↦ by rw [h] at hprod; norm_num at hprod
    have hden : 1 + γ * α ≠ 0 := fun h ↦ by rw [h] at hprod; norm_num at hprod
    have hrat : α / (1 + γ * α) = -α ^ 2 := by
      rw [div_eq_iff hden]; linear_combination α * hprod
    exact ⟨by rw [fReal, hrat], by
      rw [fReal, hrat]; nlinarith [sq_pos_of_ne_zero hα0, Real.exp_pos α]⟩
  refine ⟨hq1, hq2, (hmagic α₁ hq1).1, (hmagic α₂ hq2).1, (hmagic α₁ hq1).2, (hmagic α₂ hq2).2,
    fun x ↦ ?_⟩
  have h := congr_arg Complex.re (quadPoly_eq_mul_roots ⊤ hγ (x : ℂ))
  rw [hc1, hc2, quadPoly_top] at h; simpa [pow_two] using h

private lemma hasDerivAt_fReal {γ x : ℝ} (hden : 1 + γ * x ≠ 0) :
    HasDerivAt (fReal γ) (((γ * x ^ 2 + x + 1) / (1 + γ * x) ^ 2) * Real.exp x) x := by
  have hrat : HasDerivAt (fun t : ℝ ↦ t / (1 + γ * t)) (1 / (1 + γ * x) ^ 2) x :=
    ((hasDerivAt_id x).div (((hasDerivAt_id x).const_mul γ).const_add 1) hden).congr_deriv
      (by simp; ring)
  exact (hrat.mul (Real.hasDerivAt_exp x)).congr_deriv (by field_simp [hden]; ring)

private lemma continuousOn_fReal {γ : ℝ} {s : Set ℝ} (hs : ∀ x ∈ s, 1 + γ * x ≠ 0) :
    ContinuousOn (fReal γ) s :=
  (continuousOn_id.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hs).mul
    Real.continuous_exp.continuousOn

private lemma strictMonoOn_fReal_of_quad_pos {γ : ℝ} {s : Set ℝ} (hconv : Convex ℝ s)
    (hs_den : ∀ x ∈ s, 1 + γ * x ≠ 0) (hs_q : ∀ x ∈ interior s, 0 < γ * x ^ 2 + x + 1) :
    StrictMonoOn (fReal γ) s := by
  refine strictMonoOn_of_deriv_pos hconv (continuousOn_fReal hs_den) fun x hx ↦ ?_
  have hd := hs_den x (interior_subset hx)
  rw [(hasDerivAt_fReal hd).deriv]
  exact mul_pos (div_pos (hs_q x hx) (sq_pos_of_ne_zero hd)) (Real.exp_pos x)

private lemma tendsto_fReal_pole {γ : ℝ} (hγ : γ ≠ 0) :
    Tendsto (fReal γ) (𝓝[<] (-1 / γ)) atTop ∧ Tendsto (fReal γ) (𝓝[>] (-1 / γ)) atBot := by
  let g : ℝ → ℝ := fun x ↦ x / γ * Real.exp x
  have hC : g (-1 / γ) < 0 := by
    dsimp [g]; rw [show -1 / γ / γ = -(1 / γ ^ 2) by ring]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos one_pos (sq_pos_of_ne_zero hγ)))
      (Real.exp_pos _)
  have hid (x : ℝ) : fReal γ x = g x * (x - -1 / γ)⁻¹ := by
    dsimp [fReal, g]; rw [show 1 + γ * x = γ * (x - -1 / γ) by field_simp [hγ]; ring]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hsub_t : Tendsto (fun x : ℝ ↦ x - -1 / γ) (𝓝 (-1 / γ)) (𝓝 0) := by
    simpa [sub_self] using
      ((by fun_prop : Continuous fun x : ℝ ↦ x - -1 / γ).continuousAt (x := -1 / γ)).tendsto
  have hsub_lt : Tendsto (fun x : ℝ ↦ x - -1 / γ) (𝓝[<] (-1 / γ)) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub_t.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hx ↦ sub_neg.mpr hx⟩
  have hsub_gt : Tendsto (fun x : ℝ ↦ x - -1 / γ) (𝓝[>] (-1 / γ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub_t.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hx ↦ sub_pos.mpr hx⟩
  have hg_t := (by fun_prop : Continuous g).continuousAt (x := -1 / γ) |>.tendsto
  exact ⟨((hg_t.mono_left nhdsWithin_le_nhds).neg_mul_atBot hC
      (tendsto_inv_nhdsLT_zero.comp hsub_lt)).congr fun x ↦ (hid x).symm,
    ((hg_t.mono_left nhdsWithin_le_nhds).neg_mul_atTop hC
      (tendsto_inv_nhdsGT_zero.comp hsub_gt)).congr fun x ↦ (hid x).symm⟩

private lemma tendsto_fReal_atTop {γ : ℝ} (hγ : 0 ≤ γ) : Tendsto (fReal γ) atTop atTop := by
  rw [Filter.tendsto_atTop]; intro M
  rcases eq_or_lt_of_le hγ with rfl | hγ0
  · filter_upwards [eventually_ge_atTop (max M 1)] with x hx
    have hx1 : 1 ≤ x := (le_max_right M 1).trans hx
    have hexp : 1 ≤ Real.exp x := Real.one_le_exp (by linarith)
    dsimp [fReal]; simp only [zero_mul, add_zero, div_one]; nlinarith [le_max_left M 1]
  · filter_upwards [eventually_ge_atTop (max (1 / γ) (2 * γ * max M 0))] with x hx
    have hx_inv : 1 / γ ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := lt_of_lt_of_le (div_pos one_pos hγ0) hx_inv
    have hγx : 1 ≤ γ * x := by
      have := mul_le_mul_of_nonneg_left hx_inv hγ0.le; rwa [mul_one_div_cancel hγ0.ne'] at this
    have hden : 0 < 1 + γ * x := by linarith
    have hrat : 1 / (2 * γ) ≤ x / (1 + γ * x) := by
      rw [div_le_div_iff₀ (by positivity) hden]; nlinarith
    have hprod : 1 / (2 * γ) * x ≤ fReal γ x :=
      mul_le_mul hrat (by linarith [Real.add_one_le_exp x]) hx_pos.le (div_nonneg hx_pos.le hden.le)
    have hM' : max M 0 ≤ 1 / (2 * γ) * x := by
      have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx)
        (by positivity : 0 ≤ 1 / (2 * γ))
      rwa [← mul_assoc, one_div_mul_cancel (by positivity : (2 * γ) ≠ 0), one_mul] at this
    linarith [le_max_left M 0]

private lemma image_Ioo_eq_Ioi_of_mono_atTop {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Ico a b)) (hmono : StrictMonoOn g (Ico a b))
    (htop : Tendsto g (𝓝[<] b) atTop) : g '' Ioo a b = Ioi (g a) := by
  refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hmono ⟨le_rfl, hab⟩ ⟨hx.1.le, hx.2⟩ hx.1)
    fun y hy ↦ ?_
  obtain ⟨c, hc_Ioo, hcy⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsLT hab) (htop.eventually_gt_atTop y)).exists
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hc_Ioo.1.le
    (hcont.mono (Icc_subset_Ico_right hc_Ioo.2)) ⟨hy.le, hcy.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ hy.ne (h ▸ hgx), lt_of_le_of_lt hx.2 hc_Ioo.2⟩, hgx⟩

private lemma image_Ioo_eq_Iio_of_mono_atBot {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Ioc a b)) (hmono : StrictMonoOn g (Ioc a b))
    (hbot : Tendsto g (𝓝[>] a) atBot) : g '' Ioo a b = Iio (g b) := by
  refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hmono ⟨hx.1, hx.2.le⟩ ⟨hab, le_rfl⟩ hx.2)
    fun y hy ↦ ?_
  obtain ⟨c, hc_Ioo, hcy⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hab) (hbot.eventually_lt_atBot y)).exists
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hc_Ioo.2.le
    (hcont.mono (Icc_subset_Ioc_left hc_Ioo.1)) ⟨hcy.le, hy.le⟩
  exact ⟨x, ⟨lt_of_lt_of_le hc_Ioo.1 hx.1, lt_of_le_of_ne hx.2 fun h ↦ hy.ne' (h ▸ hgx)⟩, hgx⟩

private lemma image_Ioi_eq_Ioi_of_mono_atTop {g : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn g (Ici a)) (hmono : StrictMonoOn g (Ici a))
    (htop : Tendsto g atTop atTop) : g '' Ioi a = Ioi (g a) := by
  refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hmono self_mem_Ici (le_of_lt hx) hx)
    fun y hy ↦ ?_
  obtain ⟨c, hac, hcy⟩ := ((eventually_gt_atTop a).and (htop.eventually_gt_atTop y)).exists
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hac.le (hcont.mono Icc_subset_Ici_self)
    ⟨hy.le, hcy.le⟩
  exact ⟨x, lt_of_le_of_ne hx.1 fun h ↦ hy.ne (h ▸ hgx), hgx⟩

private lemma strictMonoOn_fReal_Ici_of_pos_le_quarter {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4) :
    StrictMonoOn (fReal γ) (Ici (quadAlpha2 ⊤ γ).re) ∧
      ContinuousOn (fReal γ) (Ici (quadAlpha2 ⊤ γ).re) := by
  obtain ⟨_, hx2, _, _⟩ := inftyX_zero_eq_quadAlpha_re hγ0.ne' hγ
  obtain ⟨_, _, _, _, _, _, hfac⟩ := quad_root_props hγ0.ne' hγ
  have hα1_le_α2 := quadAlpha1_re_le_quadAlpha2_re ⊤ γ
  have hα2_gt_pole : -1 / γ < (quadAlpha2 ⊤ γ).re := by
    have hge : -1 / (2 * γ) ≤ (quadAlpha2 ⊤ γ).re := by
      rw [← hx2, inftyX2_def]; linarith [Real.sqrt_nonneg (inftyH γ 0)]
    have hdiff : -1 / (2 * γ) - (-1 / γ) = 1 / (2 * γ) := by ring
    linarith [div_pos one_pos (by positivity : 0 < 2 * γ)]
  have hden : ∀ x ∈ Ici (quadAlpha2 ⊤ γ).re, 1 + γ * x ≠ 0 := fun x hx h0 ↦
    (hα2_gt_pole.trans_le hx).ne' (by field_simp [hγ0.ne']; linear_combination h0)
  refine ⟨strictMonoOn_fReal_of_quad_pos (convex_Ici _) hden fun x hx ↦ ?_, continuousOn_fReal hden⟩
  rw [interior_Ici, mem_Ioi] at hx; rw [hfac x]
  exact mul_pos (mul_pos hγ0 (sub_pos.mpr (hα1_le_α2.trans_lt hx))) (sub_pos.mpr hx)

private lemma cutSetS_top_eq_compl_image (γ : ℝ) :
    cutSetS ⊤ γ = (fReal γ '' {x : ℝ | (x : ℂ) ∈ omegaDomain ⊤ γ})ᶜ := by
  ext y; simp only [mem_cutSetS_iff, mem_compl_iff, mem_image, Set.mem_ofPred_eq,
    tsallisFun_top_ofReal, Complex.ofReal_inj]

/-- Real slice of $\Omega_{\infty,\gamma}$ for $\gamma < 0$. -/
theorem omegaDomain_top_real_of_neg {γ : ℝ} (hγ : γ < 0) :
    {x : ℝ | (x : ℂ) ∈ omegaDomain ⊤ γ} =
      Ioo (quadAlpha1 ⊤ γ).re (-1 / γ) ∪ Ioo (-1 / γ) (quadAlpha2 ⊤ γ).re := by
  obtain ⟨hx1, hx2, -, -⟩ := inftyX_zero_eq_quadAlpha_re hγ.ne (by linarith)
  obtain ⟨_, _, _, hα1_neg, hα2_pos⟩ := quadAlpha_signs_of_neg ⊤ hγ
  have hp_pos : 0 < -1 / γ := by
    rw [show -1 / γ = 1 / (-γ) by ring]; exact div_pos one_pos (neg_pos.mpr hγ)
  have hp_lt_α2 : -1 / γ < (quadAlpha2 ⊤ γ).re := by
    have hq2 := (quad_root_props hγ.ne (by linarith)).2.1
    have h1 : 1 + γ * (quadAlpha2 ⊤ γ).re < 0 := by nlinarith
    have h2 : (quadAlpha2 ⊤ γ).re - (-1 / γ) = (1 + γ * (quadAlpha2 ⊤ γ).re) / γ := by
      field_simp [hγ.ne]; ring
    linarith [div_pos_of_neg_of_neg h1 hγ]
  ext x; rw [Set.mem_ofPred_eq, omegaDomain_top_of_neg hγ]
  simp only [Set.mem_ofPred_eq, mem_domainF_top_ofReal_iff hγ.ne, Complex.ofReal_im, abs_zero,
    (inftyY0Neg_spec hγ).1.1, hx1, hx2, Complex.ofReal_re, true_and, mem_union, mem_Ioo]
  exact ⟨fun ⟨hne, h1, h2⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
    fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h2.ne, h1, h2.trans hp_lt_α2⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨h1.ne', (hα1_neg.trans hp_pos).trans h1, h2⟩)⟩

/-- For $\kappa = \infty$ and $\gamma < 0$, the critical values satisfy
$f_{\infty,\gamma}(\alpha_2) < f_{\infty,\gamma}(\alpha_1) < 0$. -/
theorem tsallisFun_top_quadAlpha_lt_of_neg {γ : ℝ} (hγ : γ < 0) :
    (tsallisFun ⊤ γ (quadAlpha2 ⊤ γ)).re < (tsallisFun ⊤ γ (quadAlpha1 ⊤ γ)).re ∧
      (tsallisFun ⊤ γ (quadAlpha1 ⊤ γ)).re < 0 := by
  obtain ⟨_, _, hc1, hc2⟩ := inftyX_zero_eq_quadAlpha_re hγ.ne (by linarith)
  obtain ⟨hq1, hq2, hf1, hf2, hf1_neg, -, -⟩ := quad_root_props hγ.ne (by linarith)
  obtain ⟨_, _, _, hα1_neg, hα2_pos⟩ := quadAlpha_signs_of_neg ⊤ hγ
  rw [hc1, hc2, tsallisFun_top_ofReal_re, tsallisFun_top_ofReal_re]
  refine ⟨?_, hf1_neg⟩
  have hlt : (quadAlpha1 ⊤ γ).re < (quadAlpha2 ⊤ γ).re := hα1_neg.trans hα2_pos
  have hsum : γ * ((quadAlpha1 ⊤ γ).re + (quadAlpha2 ⊤ γ).re) + 1 = 0 :=
    (mul_eq_zero.mp (show ((quadAlpha1 ⊤ γ).re - (quadAlpha2 ⊤ γ).re) *
      (γ * ((quadAlpha1 ⊤ γ).re + (quadAlpha2 ⊤ γ).re) + 1) = 0 by
        linear_combination hq1 - hq2)).resolve_left (sub_ne_zero.mpr hlt.ne)
  have hsq_lt : (quadAlpha1 ⊤ γ).re ^ 2 < (quadAlpha2 ⊤ γ).re ^ 2 := by nlinarith
  rw [hf1, hf2]
  nlinarith [Real.exp_lt_exp.mpr hlt, sq_pos_of_neg hα1_neg, Real.exp_pos (quadAlpha1 ⊤ γ).re]

private lemma image_and_injOn_real_of_neg {γ : ℝ} (hγ : γ < 0) :
    fReal γ '' {x : ℝ | (x : ℂ) ∈ omegaDomain ⊤ γ} =
      Iio (tsallisFun ⊤ γ (quadAlpha2 ⊤ γ)).re ∪ Ioi (tsallisFun ⊤ γ (quadAlpha1 ⊤ γ)).re ∧
      InjOn (fReal γ) {x : ℝ | (x : ℂ) ∈ omegaDomain ⊤ γ} := by
  let α₁ := (quadAlpha1 ⊤ γ).re; let α₂ := (quadAlpha2 ⊤ γ).re; let p := -1 / γ
  obtain ⟨_, _, hc1, hc2⟩ := inftyX_zero_eq_quadAlpha_re hγ.ne (by linarith)
  obtain ⟨_, hq2, -, -, -, -, hfac⟩ := quad_root_props hγ.ne (by linarith)
  obtain ⟨_, _, _, hα1_neg, hα2_pos⟩ := quadAlpha_signs_of_neg ⊤ hγ
  have hp_pos : 0 < p := by
    dsimp [p]; rw [show -1 / γ = 1 / (-γ) by ring]; exact div_pos one_pos (neg_pos.mpr hγ)
  have hp_lt_α2 : p < α₂ := by
    have h1 : 1 + γ * α₂ < 0 := by nlinarith
    have h2 : α₂ - p = (1 + γ * α₂) / γ := by dsimp [p]; field_simp [hγ.ne]; ring
    linarith [div_pos_of_neg_of_neg h1 hγ]
  have hα1_lt_p : α₁ < p := hα1_neg.trans hp_pos
  have hden1 : ∀ x ∈ Ico α₁ p, 1 + γ * x ≠ 0 := fun x hx h0 ↦
    hx.2.ne (by dsimp [p]; field_simp [hγ.ne]; linear_combination h0)
  have hden2 : ∀ x ∈ Ioc p α₂, 1 + γ * x ≠ 0 := fun x hx h0 ↦
    hx.1.ne' (by dsimp [p]; field_simp [hγ.ne]; linear_combination h0)
  have hq_pos : ∀ x ∈ Ioo α₁ α₂, 0 < γ * x ^ 2 + x + 1 := fun x hx ↦ by
    rw [hfac x]; exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hγ (sub_pos.mpr hx.1))
      (sub_neg.mpr hx.2)
  have hmono1 : StrictMonoOn (fReal γ) (Ico α₁ p) :=
    strictMonoOn_fReal_of_quad_pos (convex_Ico α₁ p) hden1 fun x hx ↦ by
      rw [interior_Ico] at hx; exact hq_pos x ⟨hx.1, hx.2.trans hp_lt_α2⟩
  have hmono2 : StrictMonoOn (fReal γ) (Ioc p α₂) :=
    strictMonoOn_fReal_of_quad_pos (convex_Ioc p α₂) hden2 fun x hx ↦ by
      rw [interior_Ioc] at hx; exact hq_pos x ⟨hα1_lt_p.trans hx.1, hx.2⟩
  have him1 := image_Ioo_eq_Ioi_of_mono_atTop hα1_lt_p (continuousOn_fReal hden1) hmono1
    (tendsto_fReal_pole hγ.ne).1
  have him2 := image_Ioo_eq_Iio_of_mono_atBot hp_lt_α2 (continuousOn_fReal hden2) hmono2
    (tendsto_fReal_pole hγ.ne).2
  have hf_lt : fReal γ α₂ < fReal γ α₁ := by
    have h := (tsallisFun_top_quadAlpha_lt_of_neg hγ).1
    rwa [hc1, hc2, tsallisFun_top_ofReal_re, tsallisFun_top_ofReal_re] at h
  rw [omegaDomain_top_real_of_neg hγ]
  refine ⟨by rw [image_union, him1, him2, union_comm, hc1, hc2, tsallisFun_top_ofReal_re,
    tsallisFun_top_ofReal_re], fun x₁ hx₁ x₂ hx₂ heq ↦ ?_⟩
  rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2
  · exact hmono1.injOn ⟨h1.1.le, h1.2⟩ ⟨h2.1.le, h2.2⟩ heq
  · have hv1 : fReal γ x₁ ∈ Ioi (fReal γ α₁) := him1 ▸ mem_image_of_mem _ h1
    have hv2 : fReal γ x₂ ∈ Iio (fReal γ α₂) := him2 ▸ mem_image_of_mem _ h2
    simp only [mem_Ioi, mem_Iio] at hv1 hv2; linarith
  · have hv1 : fReal γ x₁ ∈ Iio (fReal γ α₂) := him2 ▸ mem_image_of_mem _ h1
    have hv2 : fReal γ x₂ ∈ Ioi (fReal γ α₁) := him1 ▸ mem_image_of_mem _ h2
    simp only [mem_Ioi, mem_Iio] at hv1 hv2; linarith
  · exact hmono2.injOn ⟨h1.1, h1.2.le⟩ ⟨h2.1, h2.2.le⟩ heq

/-- For $\kappa = \infty$ and $\gamma < 0$, the real cut set is the compact interval
$\mathcal{S} = [f_{\infty,\gamma}(\alpha_2), f_{\infty,\gamma}(\alpha_1)]$. -/
theorem cutSetS_top_of_neg {γ : ℝ} (hγ : γ < 0) :
    cutSetS ⊤ γ =
      Icc (tsallisFun ⊤ γ (quadAlpha2 ⊤ γ)).re (tsallisFun ⊤ γ (quadAlpha1 ⊤ γ)).re := by
  rw [cutSetS_top_eq_compl_image, (image_and_injOn_real_of_neg hγ).1]
  ext y; simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_Icc, not_or, not_lt]

/-- Real slice of $\Omega_{\infty,0}$ at $\gamma = 0$. -/
theorem omegaDomain_top_real_zero : {x : ℝ | (x : ℂ) ∈ omegaDomain ⊤ 0} = Ioi (-1 : ℝ) := by
  ext x; simp [omegaDomain_top_zero, Real.pi_pos]

/-- At $(\kappa, \gamma) = (\infty, 0)$, the real cut set is the classical Lambert ray
$\mathcal{S} = (-\infty, -e^{-1}] = (-\infty, f_{\infty,0}(\alpha_2)]$. -/
theorem cutSetS_top_zero : cutSetS ⊤ 0 = Iic (-Real.exp (-1)) := by
  have hmono : StrictMonoOn (fReal 0) (Ici (-1)) :=
    strictMonoOn_fReal_of_quad_pos (convex_Ici (-1)) (fun _ _ ↦ by simp) fun x hx ↦ by
      rw [interior_Ici, mem_Ioi] at hx; linarith
  have himg : fReal 0 '' Ioi (-1) = Ioi (-Real.exp (-1)) := by
    rw [image_Ioi_eq_Ioi_of_mono_atTop (continuousOn_fReal fun _ _ ↦ by simp) hmono
      (tendsto_fReal_atTop le_rfl)]
    simp [fReal]
  rw [cutSetS_top_eq_compl_image, omegaDomain_top_real_zero, himg, compl_Ioi]

/-- Real slice of $\Omega_{\infty,\gamma}$ for $0 < \gamma \le 1/4$. -/
theorem omegaDomain_top_real_of_pos_le_quarter {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4) :
    {x : ℝ | (x : ℂ) ∈ omegaDomain ⊤ γ} = Ioi (quadAlpha2 ⊤ γ).re := by
  obtain ⟨_, hx2, _, _⟩ := inftyX_zero_eq_quadAlpha_re hγ0.ne' hγ
  ext x; simp [omegaDomain_top_of_pos_le_quarter hγ0 hγ, Real.pi_pos, hx2]

/-- For $\kappa = \infty$ and $0 < \gamma \le 1/4$, one has $f_{\infty,\gamma}(\alpha_2) < 0$ and
$\mathcal{S} = (-\infty, f_{\infty,\gamma}(\alpha_2)]$. -/
theorem cutSetS_top_of_pos_le_quarter {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4) :
    (tsallisFun ⊤ γ (quadAlpha2 ⊤ γ)).re < 0 ∧
      cutSetS ⊤ γ = Iic (tsallisFun ⊤ γ (quadAlpha2 ⊤ γ)).re := by
  obtain ⟨_, _, _, hc2⟩ := inftyX_zero_eq_quadAlpha_re hγ0.ne' hγ
  obtain ⟨_, _, _, _, _, hf2_neg, _⟩ := quad_root_props hγ0.ne' hγ
  obtain ⟨hmono, hcont⟩ := strictMonoOn_fReal_Ici_of_pos_le_quarter hγ0 hγ
  have himg := image_Ioi_eq_Ioi_of_mono_atTop hcont hmono (tendsto_fReal_atTop hγ0.le)
  rw [hc2, tsallisFun_top_ofReal_re]
  exact ⟨hf2_neg, by
    rw [cutSetS_top_eq_compl_image, omegaDomain_top_real_of_pos_le_quarter hγ0 hγ, himg, compl_Ioi]⟩

/-- Real slice of $\Omega_{\infty,\gamma}$ for $\gamma > 1/4$. -/
theorem omegaDomain_top_real_of_gt_quarter {γ : ℝ} (hγ : 1 / 4 < γ) :
    {x : ℝ | (x : ℂ) ∈ omegaDomain ⊤ γ} = {x : ℝ | x ≠ -1 / γ} := by
  have hγ0 : 0 < γ := by linarith
  ext x; rw [Set.mem_ofPred_eq, omegaDomain_top_of_gt_quarter hγ]
  simp only [Set.mem_ofPred_eq, mem_domainF_top_ofReal_iff hγ0.ne', Complex.ofReal_im, abs_zero,
    Real.pi_pos, true_and, and_iff_left_iff_imp]
  exact fun _ hge ↦ absurd hge (not_le.mpr (inftyY0Pos_spec hγ).1.1)

/-- For $\kappa = \infty$ and $\gamma > 1/4$, the real cut set is empty:
$\mathcal{S} = \emptyset$. -/
theorem cutSetS_top_of_gt_quarter {γ : ℝ} (hγ : 1 / 4 < γ) : cutSetS ⊤ γ = ∅ := by
  have hγ0 : 0 < γ := by linarith
  rw [eq_empty_iff_forall_notMem]; intro y hy
  rw [cutSetS_top_eq_compl_image, mem_compl_iff, omegaDomain_top_real_of_gt_quarter hγ] at hy
  have hev_a : ∀ᶠ a in 𝓝[>] (-1 / γ), -1 / γ < a ∧ fReal γ a < y :=
    Filter.Eventually.and self_mem_nhdsWithin ((tendsto_fReal_pole hγ0.ne').2.eventually_lt_atBot y)
  obtain ⟨a, ha_gt, hay⟩ := hev_a.exists
  obtain ⟨b, hab, hby⟩ :=
    ((eventually_gt_atTop a).and ((tendsto_fReal_atTop hγ0.le).eventually_gt_atTop y)).exists
  have hden : ∀ x ∈ Icc a b, 1 + γ * x ≠ 0 := fun x hx h0 ↦
    (ha_gt.trans_le hx.1).ne' (by field_simp [hγ0.ne']; linear_combination h0)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le (continuousOn_fReal hden) ⟨hay.le, hby.le⟩
  exact hy ⟨x, (ha_gt.trans_le hx.1).ne', hfx⟩

/-- For every $\gamma \in \mathbb{R}$, the real cut set $\mathcal{S}$ at $\kappa = \infty$ is closed
in $\mathbb{R}$. -/
theorem isClosed_cutSetS_top (γ : ℝ) : IsClosed (cutSetS ⊤ γ) := by
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · rw [cutSetS_top_of_neg hneg]; exact isClosed_Icc
  · rw [cutSetS_top_zero]; exact isClosed_Iic
  · rcases le_or_gt γ (1 / 4) with hle | hgt
    · rw [(cutSetS_top_of_pos_le_quarter hpos hle).2]; exact isClosed_Iic
    · rw [cutSetS_top_of_gt_quarter hgt]; exact isClosed_empty

/-- Endpoint witness at $(\kappa, \gamma) = (\infty, 0)$: the branch-point value
$-e^{-1} = f_{\infty,0}(-1)$ belongs to $\mathcal{S} = \mathrm{cutSetS}\,\top\,0$, whereas it is
excluded from the open ray $(-\infty, -e^{-1})$. -/
theorem lemma_cutSetS_top_endpoint_counterexample :
    -Real.exp (-1) ∈ cutSetS ⊤ 0 ∧ -Real.exp (-1) ∉ Iio (-Real.exp (-1)) := by
  rw [cutSetS_top_zero]; exact ⟨Set.self_mem_Iic, lt_irrefl _⟩

/-! ### Part 2: Upper-Half-Plane Bijectivity and Main Branch for $\gamma \le 1/4$ -/

/-- Off-axis imaginary-part factorization at $\kappa = \infty$: for
$z \in \mathcal{D}(f_{\infty,\gamma})$ with $\sin(\mathrm{Im}\,z) \neq 0$,
$\mathrm{Im}\,f_{\infty,\gamma}(z) = \frac{e^{\mathrm{Re}\,z} \sin(\mathrm{Im}\,z)}
{\|1 + \gamma z\|^2} F(\mathrm{Re}\,z, \mathrm{Im}\,z)$. -/
theorem tsallisFun_top_im_eq_mul_implicit {γ : ℝ} {z : ℂ} (hz : z ∈ domainF ⊤ γ)
    (hsin : Real.sin z.im ≠ 0) :
    (tsallisFun ⊤ γ z).im =
      (Real.exp z.re * Real.sin z.im / ‖1 + (γ : ℂ) * z‖ ^ 2) *
        implicitFOffAxis ⊤ γ z.re z.im := by
  have hγz : 1 + (γ : ℂ) * ((z.re : ℂ) + (z.im : ℂ) * Complex.I) ≠ 0 := by rwa [Complex.re_add_im]
  have hnorm : ‖1 + (γ : ℂ) * z‖ ^ 2 = (1 + γ * z.re) ^ 2 + γ ^ 2 * z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.add_im,
      Complex.one_im, zero_add, Complex.im_ofReal_mul]; ring
  have hden0 : (1 + γ * z.re) ^ 2 + γ ^ 2 * z.im ^ 2 ≠ 0 := by
    rw [← hnorm]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  conv_lhs => rw [← Complex.re_add_im z, tsallisFun_top_im_eq hγz]
  rw [hnorm, implicitFOffAxis_top]; field_simp [hsin, hden0]

private lemma abs_im_lt_pi_of_mem_omegaDomain_top {γ : ℝ} {z : ℂ} (hz : z ∈ omegaDomain ⊤ γ) :
    |z.im| < Real.pi := by
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · rw [omegaDomain_top_of_neg hneg] at hz; exact hz.2.1.trans (inftyY0Neg_spec hneg).1.2
  · rw [omegaDomain_top_zero] at hz; exact hz.1
  · rcases le_or_gt γ (1 / 4) with hle | hgt
    · rw [omegaDomain_top_of_pos_le_quarter hpos hle] at hz; exact hz.1
    · rw [omegaDomain_top_of_gt_quarter hgt] at hz; exact hz.2.1

/-- For all $\gamma \in \mathbb{R}$, $f_{\infty,\gamma}$ maps the upper-half-plane slice
$\Omega_{\infty,\gamma} \cap \mathbb{C}^+$ into $\mathbb{C}^+$. -/
theorem mapsTo_omegaUpper_top (γ : ℝ) :
    Set.MapsTo (tsallisFun ⊤ γ) (omegaUpper ⊤ γ) {w : ℂ | 0 < w.im} := by
  intro z ⟨hz, him_pos⟩
  have hzF : z ∈ domainF ⊤ γ := omegaDomain_subset_domainF ⊤ γ hz
  have him_pi : z.im < Real.pi := (abs_lt.mp (abs_im_lt_pi_of_mem_omegaDomain_top hz)).2
  have hsin_pos : 0 < Real.sin z.im := Real.sin_pos_of_pos_of_lt_pi him_pos him_pi
  have hposF : HasPositiveF ⊤ γ z := (interior_subset (connectedComponentIn_subset _ _ hz)).2
  have hF : 0 < implicitFOffAxis ⊤ γ z.re z.im :=
    hposF.elim (fun h ↦ h.2.2) (fun h ↦ absurd h.1 him_pos.ne')
  rw [Set.mem_ofPred_eq, tsallisFun_top_im_eq_mul_implicit hzF hsin_pos.ne']
  exact mul_pos (div_pos (mul_pos (Real.exp_pos z.re) hsin_pos)
    (pow_pos (norm_pos_iff.mpr hzF) 2)) hF

private lemma omegaUpper_top_nonempty (γ : ℝ) : (omegaUpper ⊤ γ).Nonempty := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_omegaDomain ⊤ γ) 0
    (zero_mem_omegaDomain (by simp) γ)
  refine ⟨((δ / 2 : ℝ) : ℂ) * Complex.I, hsub ?_, by simp; linarith⟩
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith

private lemma isPreconnected_epigraph_top {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ioo 0 Real.pi)) :
    IsPreconnected {z : ℂ | z.im ∈ Ioo 0 Real.pi ∧ φ z.im < z.re} := by
  let ψ : ℝ × ℝ → ℂ := fun p ↦ ((φ p.2 + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I
  have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.2 + p.1) (Ioi 0 ×ˢ Ioo 0 Real.pi) :=
    (hφ.comp continuous_snd.continuousOn fun (_ : ℝ × ℝ) (hp : _ ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 Real.pi) ↦
      hp.2).add continuous_fst.continuousOn
  have hcont : ContinuousOn ψ (Ioi 0 ×ˢ Ioo 0 Real.pi) :=
    (Complex.continuous_ofReal.comp_continuousOn hc1).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).continuousOn
  have himg : ψ '' (Ioi 0 ×ˢ Ioo 0 Real.pi) = {z : ℂ | z.im ∈ Ioo 0 Real.pi ∧ φ z.im < z.re} := by
    ext z; simp only [mem_image, mem_prod, mem_Ioi, Set.mem_ofPred_eq, ψ]
    refine ⟨fun ⟨⟨t, y⟩, ⟨ht, hy⟩, hz⟩ ↦ ?_, fun ⟨hy, hx⟩ ↦
      ⟨⟨z.re - φ z.im, z.im⟩, ⟨sub_pos.mpr hx, hy⟩, by simp [Complex.re_add_im]⟩⟩
    rw [← hz]; simp [ht, hy]
  exact himg ▸ (isPreconnected_Ioi.prod isPreconnected_Ioo).image ψ hcont

private lemma isPreconnected_omegaUpper_top_of_le_quarter {γ : ℝ} (hγ : γ ≤ 1 / 4) :
    IsPreconnected (omegaUpper ⊤ γ) := by
  have hIo : Ioo 0 Real.pi ⊆ Ioo (-Real.pi) Real.pi :=
    fun _ hy ↦ ⟨by linarith [Real.pi_pos, hy.1], hy.2⟩
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · obtain ⟨hy₀, -⟩ := inftyY0Neg_spec hneg; let y₀ := inftyY0Neg γ
    let ψ : ℝ × ℝ → ℂ := fun p ↦
      (((1 - p.1) * inftyX1 γ p.2 + p.1 * inftyX2 γ p.2 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I
    have hJp : Ioo 0 y₀ ⊆ Ioo (-Real.pi) Real.pi :=
      fun _ hy ↦ ⟨by linarith [Real.pi_pos, hy.1], hy.2.trans hy₀.2⟩
    have hHJ : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (inftyH γ p.2)) (Ioo 0 1 ×ˢ Ioo 0 y₀) :=
      Real.continuous_sqrt.comp_continuousOn (((continuousOn_inftyH hneg.ne).mono hJp).comp
        continuous_snd.continuousOn fun (_ : ℝ × ℝ) (hp : _ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 y₀) ↦ hp.2)
    have hcont : ContinuousOn ψ (Ioo 0 1 ×ˢ Ioo 0 y₀) :=
      (Complex.continuous_ofReal.comp_continuousOn (((continuousOn_const.sub
        continuous_fst.continuousOn).mul (continuousOn_const.sub hHJ)).add
          (continuous_fst.continuousOn.mul (continuousOn_const.add hHJ)))).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const).continuousOn
    have himg : ψ '' (Ioo 0 1 ×ˢ Ioo 0 y₀) = omegaUpper ⊤ γ := by
      ext z; rw [mem_omegaUpper_iff, omegaDomain_top_of_neg hneg]
      simp only [mem_image, mem_prod, mem_Ioo, Set.mem_ofPred_eq, ψ]
      refine ⟨fun ⟨⟨t, y⟩, ⟨⟨ht0, ht1⟩, ⟨hy1, hy2⟩⟩, hz⟩ ↦ ?_, fun ⟨⟨_, hy, hx1, hx2⟩, hp⟩ ↦ ?_⟩
      · have hH_pos : 0 < inftyH γ y := ((inftyY0Neg_spec hneg).2.2.2.2.1 y ⟨hy1, hy2⟩).2
        have hlt_x : inftyX1 γ y < inftyX2 γ y := by
          rw [inftyX1_def, inftyX2_def]; linarith [Real.sqrt_pos.mpr hH_pos]
        have hz_re : z.re = (1 - t) * inftyX1 γ y + t * inftyX2 γ y := by rw [← hz]; simp
        have hz_im : z.im = y := by rw [← hz]; simp
        exact ⟨⟨mem_domainF_top_of_im_ne_zero (hz_im ▸ hy1.ne'),
          by rw [hz_im, abs_of_pos hy1]; exact hy2,
          by rw [hz_re, hz_im]; nlinarith, by rw [hz_re, hz_im]; nlinarith⟩, hz_im ▸ hy1⟩
      · have hd : 0 < inftyX2 γ z.im - inftyX1 γ z.im := by linarith
        refine ⟨⟨(z.re - inftyX1 γ z.im) / (inftyX2 γ z.im - inftyX1 γ z.im), z.im⟩,
          ⟨⟨div_pos (by linarith) hd, (div_lt_one hd).mpr (by linarith)⟩,
            ⟨hp, by rwa [abs_of_pos hp] at hy⟩⟩, ?_⟩
        rw [show (1 - (z.re - inftyX1 γ z.im) / (inftyX2 γ z.im - inftyX1 γ z.im)) *
          inftyX1 γ z.im + (z.re - inftyX1 γ z.im) / (inftyX2 γ z.im - inftyX1 γ z.im) *
          inftyX2 γ z.im = z.re by field_simp [hd.ne']; ring]; exact Complex.re_add_im z
    exact himg ▸ (isPreconnected_Ioo.prod isPreconnected_Ioo).image ψ hcont
  · convert isPreconnected_epigraph_top (continuousOn_inftyXZero.mono hIo) using 1
    ext z; rw [mem_omegaUpper_iff, omegaDomain_top_zero]; simp only [Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨⟨hi, hx⟩, hp⟩ ↦ ⟨⟨hp, (abs_lt.mp hi).2⟩, hx⟩,
      fun ⟨⟨hp, hi⟩, hx⟩ ↦ ⟨⟨abs_lt.mpr ⟨by linarith [Real.pi_pos], hi⟩, hx⟩, hp⟩⟩
  · convert isPreconnected_epigraph_top (φ := inftyX2 γ) (continuousOn_const.add
      (Real.continuous_sqrt.comp_continuousOn ((continuousOn_inftyH hpos.ne').mono hIo))) using 1
    ext z; rw [mem_omegaUpper_iff, omegaDomain_top_of_pos_le_quarter hpos hγ]
    simp only [Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨fun ⟨⟨hi, hx⟩, hp⟩ ↦ ⟨⟨hp, (abs_lt.mp hi).2⟩, hx⟩,
      fun ⟨⟨hp, hi⟩, hx⟩ ↦ ⟨⟨abs_lt.mpr ⟨by linarith [Real.pi_pos], hi⟩, hx⟩, hp⟩⟩

private lemma isBounded_sublevel_omegaUpper_top {γ ε M : ℝ} (hγ : γ ≤ 1 / 4) (hε : 0 < ε)
    (hM : 0 < M) :
    Bornology.IsBounded
      {z ∈ omegaUpper ⊤ γ | ε ≤ (tsallisFun ⊤ γ z).im ∧ ‖tsallisFun ⊤ γ z‖ ≤ M} := by
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · exact (isBounded_omegaDomain_top_of_neg hneg).subset fun _ hz ↦ hz.1.1
  · rw [isBounded_iff_forall_norm_le]
    let B : ℝ := max (max 1 (Real.log M)) (max (8 / ε) Real.pi)
    have hB_ge1 : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
    refine ⟨B + Real.pi, fun z ⟨⟨hz_om, hz_im⟩, hz_ε, hz_M⟩ ↦ ?_⟩
    have him_pi : z.im < Real.pi := (abs_lt.mp (abs_im_lt_pi_of_mem_omegaDomain_top hz_om)).2
    have hfnorm : ‖tsallisFun ⊤ 0 z‖ = ‖z‖ * Real.exp z.re := by
      rw [tsallisFun_infty_zero, norm_mul, Complex.norm_exp]
    have hre_le : z.re ≤ B := by
      rcases le_or_gt 1 z.re with h1 | h1
      · have hzn : 1 ≤ ‖z‖ := h1.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))
        have hexp : Real.exp z.re ≤ M := by nlinarith [Real.exp_pos z.re, hfnorm ▸ hz_M]
        exact (Real.exp_le_exp.mp (by rwa [Real.exp_log hM])).trans
          ((le_max_right 1 _).trans (le_max_left _ _))
      · exact h1.le.trans hB_ge1
    have hre_ge : -B ≤ z.re := by
      rcases le_or_gt 0 z.re with h0 | h0; · linarith
      let t : ℝ := -z.re; have ht0 : 0 < t := neg_pos.mpr h0
      have hsq : (1 + t / 2) ^ 2 ≤ Real.exp t := by
        calc (1 + t / 2) ^ 2 ≤ Real.exp (t / 2) ^ 2 :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (t / 2)]) 2
          _ = Real.exp t := by rw [sq, ← Real.exp_add]; ring_nf
      have hbound : ε * (1 + t / 2) ^ 2 ≤ t + Real.pi := by
        calc ε * (1 + t / 2) ^ 2 ≤ ε * Real.exp t := mul_le_mul_of_nonneg_left hsq hε.le
          _ ≤ (‖z‖ * Real.exp z.re) * Real.exp t := mul_le_mul_of_nonneg_right
              (hfnorm ▸ hz_ε.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _)))
              (Real.exp_pos t).le
          _ = ‖z‖ := by rw [mul_assoc, ← Real.exp_add]; simp [t]
          _ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
          _ ≤ t + Real.pi := by rw [abs_of_neg h0, abs_of_pos hz_im]; linarith
      have ht_le : t ≤ max (8 / ε) Real.pi := by
        by_contra! hgt
        have h8 : 8 < ε * t := (div_lt_iff₀' hε).mp (lt_of_le_of_lt (le_max_left _ _) hgt)
        have hpi : Real.pi < t := lt_of_le_of_lt (le_max_right _ _) hgt
        have hexpand : ε + ε * t + (ε * t) * t / 4 = ε * (1 + t / 2) ^ 2 := by ring
        nlinarith
      exact by
        have := ht_le.trans (le_max_right (max 1 (Real.log M)) _)
        dsimp [t] at this; linarith
    exact (Complex.norm_le_abs_re_add_abs_im z).trans
      (add_le_add (abs_le.mpr ⟨hre_ge, hre_le⟩) (by rw [abs_of_pos hz_im]; exact him_pi.le))
  · rw [isBounded_iff_forall_norm_le]
    let B : ℝ := max (|(-1 / (2 * γ))|) (max (max 1 (1 / γ)) (M * (γ * (2 + Real.pi))))
    refine ⟨B + Real.pi, fun z ⟨⟨hz_om, hz_im⟩, _, hz_M⟩ ↦ ?_⟩
    rw [omegaDomain_top_of_pos_le_quarter hpos hγ] at hz_om
    have him_pi : z.im < Real.pi := (abs_lt.mp hz_om.1).2
    have hre_low : -1 / (2 * γ) < z.re := by
      have := hz_om.2; rw [inftyX2_def] at this; linarith [Real.sqrt_nonneg (inftyH γ z.im)]
    have hre_ge : -B ≤ z.re := by
      linarith [neg_abs_le (-1 / (2 * γ)), le_max_left (|(-1 / (2 * γ))|)
        (max (max 1 (1 / γ)) (M * (γ * (2 + Real.pi))))]
    have hre_le : z.re ≤ B := by
      rcases lt_or_ge z.re (max 1 (1 / γ)) with hlt | hge
      · exact hlt.le.trans ((le_max_left _ _).trans (le_max_right _ _))
      · have hx1 : 1 ≤ z.re := (le_max_left _ _).trans hge
        have hγx : 1 ≤ γ * z.re := by
          have := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hge) hpos.le
          rwa [mul_one_div_cancel hpos.ne'] at this
        have hzn : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
        have hzn_up : ‖z‖ ≤ z.re + Real.pi := (Complex.norm_le_abs_re_add_abs_im z).trans
          (by rw [abs_of_pos (by linarith), abs_of_pos hz_im]; linarith)
        have hden_up : ‖1 + (γ : ℂ) * z‖ ≤ γ * (2 + Real.pi) * z.re := by
          have h1 : ‖1 + (γ : ℂ) * z‖ ≤ 1 + γ * ‖z‖ := (norm_add_le _ _).trans_eq
            (by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le])
          have h2 : γ * Real.pi ≤ (γ * Real.pi) * z.re :=
            le_mul_of_one_le_right (by positivity) hx1
          nlinarith
        have hden_pos : 0 < ‖1 + (γ : ℂ) * z‖ :=
          norm_pos_iff.mpr (mem_domainF_top_of_im_ne_zero hz_im.ne')
        have hC_pos : 0 < γ * (2 + Real.pi) := by positivity
        have hrat : 1 / (γ * (2 + Real.pi)) ≤ ‖z‖ / ‖1 + (γ : ℂ) * z‖ := by
          rw [div_le_div_iff₀ hC_pos hden_pos]; nlinarith
        have hfnorm : ‖tsallisFun ⊤ γ z‖ = ‖z‖ / ‖1 + (γ : ℂ) * z‖ * Real.exp z.re := by
          rw [tsallisFun_top, norm_mul, norm_div, Complex.norm_exp]
        have hprod : z.re / (γ * (2 + Real.pi)) ≤ M := by
          calc z.re / (γ * (2 + Real.pi)) = 1 / (γ * (2 + Real.pi)) * z.re := by ring
            _ ≤ ‖z‖ / ‖1 + (γ : ℂ) * z‖ * Real.exp z.re := mul_le_mul hrat
                (by linarith [Real.add_one_le_exp z.re]) (by linarith)
                (div_nonneg (norm_nonneg z) hden_pos.le)
            _ ≤ M := hfnorm ▸ hz_M
        exact ((div_le_iff₀ hC_pos).mp hprod).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact (Complex.norm_le_abs_re_add_abs_im z).trans
      (add_le_add (abs_le.mpr ⟨hre_ge, hre_le⟩) (by rw [abs_of_pos hz_im]; exact him_pi.le))

private lemma closure_sublevel_subset_omegaUpper_top {γ ε M : ℝ} (hγ : γ ≤ 1 / 4) (hε : 0 < ε) :
    let S := {z ∈ omegaUpper ⊤ γ | ε ≤ (tsallisFun ⊤ γ z).im ∧ ‖tsallisFun ⊤ γ z‖ ≤ M}
    closure S ⊆ omegaUpper ⊤ γ := by
  intro S z₀ hz₀
  have him_nn : 0 ≤ z₀.im := closure_minimal (fun (_ : ℂ) (hz : _ ∈ S) ↦ hz.1.2.le)
    (isClosed_le continuous_const Complex.continuous_im) hz₀
  have him_le_pi : z₀.im ≤ Real.pi := closure_minimal
    (fun (_ : ℂ) (hz : _ ∈ S) ↦ (abs_lt.mp (abs_im_lt_pi_of_mem_omegaDomain_top hz.1.1)).2.le)
    (isClosed_le Complex.continuous_im continuous_const) hz₀
  have hre_ge_pos (hpos : 0 < γ) : -1 / (2 * γ) ≤ z₀.re := closure_minimal
    (fun (w : ℂ) (hz : w ∈ S) ↦ by
      have h := hz.1.1; rw [omegaDomain_top_of_pos_le_quarter hpos hγ] at h
      have h2 := h.2; rw [inftyX2_def] at h2
      change -1 / (2 * γ) ≤ w.re; linarith [Real.sqrt_nonneg (inftyH γ w.im)])
    (isClosed_le continuous_const Complex.continuous_re) hz₀
  have hz₀_dom : z₀ ∈ domainF ⊤ γ := by
    rw [domainF_top, Set.mem_ofPred_eq]; rcases lt_trichotomy γ 0 with hneg | rfl | hpos
    · intro hpole
      let p : ℝ := -1 / γ
      have hp_pos : 0 < p := by
        dsimp [p]; rw [show -1 / γ = 1 / (-γ) by ring]; exact div_pos one_pos (neg_pos.mpr hneg)
      have hz₀_eq : z₀ = (p : ℂ) := by
        have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hneg.ne
        dsimp [p]; push_cast
        exact eq_of_sub_eq_zero (by field_simp [hγC]; linear_combination hpole)
      let c : ℝ := p * Real.exp p / 2; have hc : 0 < c := by dsimp [c]; positivity
      have hnum_z₀ : ‖z₀ * Complex.exp z₀‖ = 2 * c := by
        rw [hz₀_eq, norm_mul, Complex.norm_exp, Complex.ofReal_re, Complex.norm_real,
          Real.norm_of_nonneg hp_pos.le]; dsimp [c]; ring
      let B : ℝ := max M 0 + 1; have hB : 0 < B := by positivity
      have hcont_num : ContinuousAt (fun w : ℂ ↦ ‖w * Complex.exp w‖) z₀ :=
        (by fun_prop : Continuous fun w : ℂ ↦ ‖w * Complex.exp w‖).continuousAt
      have hev1 : ∀ᶠ w : ℂ in 𝓝 z₀, c < ‖w * Complex.exp w‖ :=
        hcont_num.eventually (lt_mem_nhds
          (show c < ‖z₀ * Complex.exp z₀‖ by rw [hnum_z₀]; linarith))
      have hcont_den : ContinuousAt (fun w : ℂ ↦ ‖1 + (γ : ℂ) * w‖) z₀ :=
        (by fun_prop : Continuous fun w : ℂ ↦ ‖1 + (γ : ℂ) * w‖).continuousAt
      have hev2 : ∀ᶠ w : ℂ in 𝓝 z₀, ‖1 + (γ : ℂ) * w‖ < c / B :=
        hcont_den.eventually (gt_mem_nhds (show ‖1 + (γ : ℂ) * z₀‖ < c / B by
          rw [hpole, norm_zero]; exact div_pos hc hB))
      obtain ⟨z, ⟨hz1, hz2⟩, hzS⟩ := mem_closure_iff_nhds.mp hz₀ _ (hev1.and hev2)
      have hden_pos : 0 < ‖1 + (γ : ℂ) * z‖ :=
        norm_pos_iff.mpr (omegaUpper_subset_domainF ⊤ γ hzS.1)
      have hfn : ‖tsallisFun ⊤ γ z‖ = ‖z * Complex.exp z‖ / ‖1 + (γ : ℂ) * z‖ := by
        rw [tsallisFun_top, norm_mul, norm_div, div_mul_eq_mul_div, norm_mul]
      have hgt_B : B < ‖tsallisFun ⊤ γ z‖ := by
        rw [hfn, lt_div_iff₀ hden_pos]; have := (lt_div_iff₀' hB).mp hz2; linarith
      linarith [hzS.2.2, le_max_left M 0]
    · simp
    · intro hpole
      have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hz₀_eq : z₀ = ((-1 / γ : ℝ) : ℂ) := by
        push_cast; exact eq_of_sub_eq_zero (by field_simp [hγC]; linear_combination hpole)
      have hre_ge := hre_ge_pos hpos; rw [hz₀_eq, Complex.ofReal_re] at hre_ge
      have hdiff : -1 / (2 * γ) - (-1 / γ) = 1 / (2 * γ) := by ring
      linarith [div_pos one_pos (by positivity : 0 < 2 * γ)]
  have hcont_im : ContinuousAt (fun w : ℂ ↦ (tsallisFun ⊤ γ w).im) z₀ :=
    Complex.continuous_im.continuousAt.comp
      ((differentiableOn_tsallisFun ⊤ γ).continuousOn.continuousAt
        ((isOpen_domainF ⊤ γ).mem_nhds hz₀_dom))
  have him_ge_ε : ε ≤ (tsallisFun ⊤ γ z₀).im := by
    by_contra! hlt
    obtain ⟨z, hz_lt, hzS⟩ := mem_closure_iff_nhds.mp hz₀ _ (hcont_im.eventually (gt_mem_nhds hlt))
    exact not_le.mpr hz_lt hzS.2.1
  have him_ne0 : z₀.im ≠ 0 := fun h0 ↦ by
    have hzeq : z₀ = (z₀.re : ℂ) := Complex.ext rfl (by simpa using h0)
    have him0 : (tsallisFun ⊤ γ z₀).im = 0 := by
      conv_lhs => rw [hzeq]
      exact tsallisFun_ofReal_im_eq_zero (hzeq ▸ hz₀_dom)
    linarith
  have him_ne_pi : z₀.im ≠ Real.pi := fun hpi ↦ by
    have hzeq : z₀ = (z₀.re : ℂ) + (Real.pi : ℂ) * Complex.I := by rw [← hpi, Complex.re_add_im]
    have him_val := tsallisFun_top_im_eq (hzeq ▸ hz₀_dom :
      1 + (γ : ℂ) * ((z₀.re : ℂ) + (Real.pi : ℂ) * Complex.I) ≠ 0)
    rw [← hzeq, Real.sin_pi, Real.cos_pi, mul_zero, zero_add, mul_neg_one] at him_val
    have hnp : (tsallisFun ⊤ γ z₀).im ≤ 0 := by
      rw [him_val]; exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (Real.exp_pos _).le (by positivity)) (by linarith [Real.pi_pos])
    linarith
  have him_pos : 0 < z₀.im := lt_of_le_of_ne him_nn him_ne0.symm
  have him_lt_pi : z₀.im < Real.pi := lt_of_le_of_ne him_le_pi him_ne_pi
  have hsin_pos : 0 < Real.sin z₀.im := Real.sin_pos_of_pos_of_lt_pi him_pos him_lt_pi
  have hF_pos : 0 < implicitFOffAxis ⊤ γ z₀.re z₀.im := by
    have hprod_pos : 0 < (tsallisFun ⊤ γ z₀).im := hε.trans_le him_ge_ε
    rw [tsallisFun_top_im_eq_mul_implicit hz₀_dom hsin_pos.ne'] at hprod_pos
    exact pos_of_mul_pos_right hprod_pos
      (div_pos (mul_pos (Real.exp_pos _) hsin_pos) (pow_pos (norm_pos_iff.mpr hz₀_dom) 2)).le
  refine ⟨?_, him_pos⟩
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · have hy_le : z₀.im ≤ inftyY0Neg γ := closure_minimal
      (fun (_ : ℂ) (hz : _ ∈ S) ↦ by
        have h := hz.1.1; rw [omegaDomain_top_of_neg hneg] at h; exact (abs_lt.mp h.2.1).2.le)
      (isClosed_le Complex.continuous_im continuous_const) hz₀
    rw [implicitFOffAxis_top_eq_inftyH hneg.ne him_pos.ne'] at hF_pos
    have hsq_lt : (z₀.re + 1 / (2 * γ)) ^ 2 < inftyH γ z₀.im := by
      have := neg_of_mul_pos_right hF_pos hneg.le; linarith
    have hH_pos : 0 < inftyH γ z₀.im := lt_of_le_of_lt (sq_nonneg _) hsq_lt
    have hy_ne : z₀.im ≠ inftyY0Neg γ := fun heq ↦ by
      rw [heq, (inftyY0Neg_spec hneg).2.2.1] at hH_pos; exact lt_irrefl 0 hH_pos
    rw [← Real.sq_sqrt hH_pos.le, sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_lt] at hsq_lt
    have hdiv_neg : -1 / (2 * γ) = -(1 / (2 * γ)) := by ring
    rw [omegaDomain_top_of_neg hneg]
    exact ⟨hz₀_dom, by rw [abs_of_pos him_pos]; exact lt_of_le_of_ne hy_le hy_ne,
      by rw [inftyX1_def, hdiv_neg]; linarith [hsq_lt.1],
      by rw [inftyX2_def, hdiv_neg]; linarith [hsq_lt.2]⟩
  · rw [omegaDomain_top_zero]; rw [implicitFOffAxis_top, zero_mul, add_zero, zero_mul,
      add_zero] at hF_pos
    exact ⟨abs_lt.mpr ⟨by linarith [Real.pi_pos], him_lt_pi⟩,
      by rw [inftyXZero_of_ne_zero him_pos.ne']; linarith⟩
  · have hre_ge := hre_ge_pos hpos
    rw [implicitFOffAxis_top_eq_inftyH hpos.ne' him_pos.ne'] at hF_pos
    have hH_nn := ((inftyG_inftyH_of_pos_le_quarter hpos hγ).1 z₀.im ⟨him_pos, him_lt_pi⟩).2.2.le
    have hsq_gt : Real.sqrt (inftyH γ z₀.im) ^ 2 < (z₀.re + 1 / (2 * γ)) ^ 2 := by
      rw [Real.sq_sqrt hH_nn]; have := pos_of_mul_pos_right hF_pos hpos.le; linarith
    have hdiv_neg : -1 / (2 * γ) = -(1 / (2 * γ)) := by ring
    rw [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by linarith)] at hsq_gt
    rw [omegaDomain_top_of_pos_le_quarter hpos hγ]
    exact ⟨abs_lt.mpr ⟨by linarith [Real.pi_pos], him_lt_pi⟩,
      by rw [inftyX2_def, hdiv_neg]; linarith⟩

/-- For $\kappa = \infty$ and $\gamma \le 1/4$, $f_{\infty,\gamma}$ maps
$\Omega_{\infty,\gamma} \cap \mathbb{C}^+$ bijectively onto $\mathbb{C}^+$. -/
theorem bijOn_omegaUpper_top_of_le_quarter {γ : ℝ} (hγ : γ ≤ 1 / 4) :
    Set.BijOn (tsallisFun ⊤ γ) (omegaUpper ⊤ γ) {w : ℂ | 0 < w.im} := by
  have hΔ : 0 ≤ quadDisc ⊤ γ := by rw [quadDisc_top]; linarith
  refine bijOn_omegaUpper_of_proper (omegaUpper_top_nonempty γ)
    (isPreconnected_omegaUpper_top_of_le_quarter hγ) (mapsTo_omegaUpper_top γ)
    (fun z hz ↦ deriv_tsallisFun_ne_zero_of_disc_nonneg hΔ (omegaUpper_subset_domainF ⊤ γ hz)
      hz.2.ne')
    (fun ε hε M hM ↦ ⟨isBounded_sublevel_omegaUpper_top hγ hε hM,
      closure_sublevel_subset_omegaUpper_top hγ hε⟩)

private lemma injOn_real_omegaDomain_top_of_le_quarter {γ : ℝ} (hγ : γ ≤ 1 / 4) :
    Set.InjOn (tsallisFun ⊤ γ) {z ∈ omegaDomain ⊤ γ | z.im = 0} := by
  intro z₁ ⟨hz₁, him₁⟩ z₂ ⟨hz₂, him₂⟩ heq
  have hz₁_eq : z₁ = (z₁.re : ℂ) := Complex.ext rfl (by simpa using him₁)
  have hz₂_eq : z₂ = (z₂.re : ℂ) := Complex.ext rfl (by simpa using him₂)
  have hf_eq : fReal γ z₁.re = fReal γ z₂.re := by
    have h := congr_arg Complex.re heq
    rwa [hz₁_eq, hz₂_eq, tsallisFun_top_ofReal_re, tsallisFun_top_ofReal_re] at h
  suffices hre : z₁.re = z₂.re by rw [hz₁_eq, hz₂_eq, hre]
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · exact (image_and_injOn_real_of_neg hneg).2 (hz₁_eq ▸ hz₁) (hz₂_eq ▸ hz₂) hf_eq
  · have hmono : StrictMonoOn (fReal 0) (Ici (-1)) :=
      strictMonoOn_fReal_of_quad_pos (convex_Ici (-1)) (fun _ _ ↦ by simp) fun x hx ↦ by
        rw [interior_Ici, mem_Ioi] at hx; linarith
    exact hmono.injOn (le_of_lt (omegaDomain_top_real_zero ▸ (hz₁_eq ▸ hz₁) : z₁.re ∈ Ioi (-1 : ℝ)))
      (le_of_lt (omegaDomain_top_real_zero ▸ (hz₂_eq ▸ hz₂) : z₂.re ∈ Ioi (-1 : ℝ))) hf_eq
  · obtain ⟨hmono, _⟩ := strictMonoOn_fReal_Ici_of_pos_le_quarter hpos hγ
    exact hmono.injOn
      (le_of_lt (omegaDomain_top_real_of_pos_le_quarter hpos hγ ▸ (hz₁_eq ▸ hz₁) :
        z₁.re ∈ Ioi (quadAlpha2 ⊤ γ).re))
      (le_of_lt (omegaDomain_top_real_of_pos_le_quarter hpos hγ ▸ (hz₂_eq ▸ hz₂) :
        z₂.re ∈ Ioi (quadAlpha2 ⊤ γ).re)) hf_eq

/-- For $\kappa = \infty$ and $\gamma \le 1/4$, $f_{\infty,\gamma}$ maps the principal domain
$\Omega_{\infty,\gamma}$ bijectively onto the slit complement
$\mathbb{C} \setminus \overline{\mathcal{S}}$. -/
theorem bijOn_omegaDomain_top_of_le_quarter {γ : ℝ} (hγ : γ ≤ 1 / 4) :
    Set.BijOn (tsallisFun ⊤ γ) (omegaDomain ⊤ γ) (slitComplement ⊤ γ) :=
  (bijOn_omegaDomain_and_hasMainBranch (by simp) (isClosed_cutSetS_top γ)
    (injOn_real_omegaDomain_top_of_le_quarter hγ) (bijOn_omegaUpper_top_of_le_quarter hγ)).1

/-- For $\kappa = \infty$ and $\gamma \le 1/4$, the main branch $W_{\infty,\gamma}$ exists and is
realized by `Function.invFunOn (tsallisFun ⊤ γ) (omegaDomain ⊤ γ)` mapping
$\mathbb{C} \setminus \overline{\mathcal{S}}$ into $\Omega_{\infty,\gamma}$. -/
theorem hasMainBranch_top_of_le_quarter {γ : ℝ} (hγ : γ ≤ 1 / 4) : HasMainBranch ⊤ γ :=
  (bijOn_omegaDomain_and_hasMainBranch (by simp) (isClosed_cutSetS_top γ)
    (injOn_real_omegaDomain_top_of_le_quarter hγ) (bijOn_omegaUpper_top_of_le_quarter hγ)).2.1

/-! ### Part 3: Non-Existence, Non-Bijectivity, and Boundary Image for $\gamma > 1/4$ -/

/-- For $\kappa = \infty$ and $\gamma > 1/4$, no main branch $W_{\infty,\gamma}$ exists. -/
theorem not_hasMainBranch_top_of_gt_quarter {γ : ℝ} (hγ : 1 / 4 < γ) : ¬ HasMainBranch ⊤ γ :=
  not_hasMainBranch_of_cutSetS_empty (by simp) (cutSetS_top_of_gt_quarter hγ)
    ⟨-1 / (γ : ℂ), neg_inv_gamma_notMem_domainF ⊤ (by linarith)⟩

/-- When $\kappa = \infty$ and $\gamma > 1/4$, the upper-half-plane critical root $\alpha_1$
belongs to $\Omega_{\infty,\gamma} \cap \mathbb{C}^+$ with $f_{\infty,\gamma}'(\alpha_1) = 0$. -/
theorem quadAlpha1_mem_omegaUpper_top_of_gt_quarter {γ : ℝ} (hγ : 1 / 4 < γ) :
    quadAlpha1 ⊤ γ ∈ omegaUpper ⊤ γ ∧ deriv (tsallisFun ⊤ γ) (quadAlpha1 ⊤ γ) = 0 := by
  have hγ0 : 0 < γ := by linarith
  have hΔ : quadDisc ⊤ γ < 0 := by rw [quadDisc_top]; linarith
  have hy_pos : 0 < (quadAlpha1 ⊤ γ).im := (quadAlpha_conj_of_disc_neg hΔ).2.1
  let x : ℝ := (quadAlpha1 ⊤ γ).re; let y : ℝ := (quadAlpha1 ⊤ γ).im
  have hq := quadPoly_quadAlpha1_of_ne_zero ⊤ hγ0.ne'; rw [quadPoly_top, sq] at hq
  have hq_im := congr_arg Complex.im hq; have hq_re := congr_arg Complex.re hq
  simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at hq_im
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hq_re
  change γ * (x * y + y * x) + y = 0 at hq_im; change γ * (x * x - y * y) + x + 1 = 0 at hq_re
  have hx : x = -1 / (2 * γ) := by
    have hlin : 2 * γ * x + 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hy_pos.ne'
    field_simp [hγ0.ne']; linarith
  have hy_sq : y ^ 2 = (4 * γ - 1) / (4 * γ ^ 2) := by
    have h1 : γ * y ^ 2 = γ * x ^ 2 + x + 1 := by linarith
    rw [hx] at h1; field_simp [hγ0.ne'] at h1 ⊢; linarith
  let u : ℝ := 1 - 1 / (2 * γ)
  have hunit : u ^ 2 + y ^ 2 = 1 := by rw [hy_sq]; dsimp [u]; field_simp [hγ0.ne']; ring
  have hy_le_one : y ≤ 1 := by nlinarith [sq_nonneg u, sq_nonneg (y - 1)]
  have hy_lt_pi : y < Real.pi := by linarith [Real.pi_gt_three]
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_pos hy_lt_pi
  have hcos_pos : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
  have hsq_diff : (y * Real.cos y) ^ 2 - (-u * Real.sin y) ^ 2 = y ^ 2 - Real.sin y ^ 2 := by
    linear_combination y ^ 2 * Real.cos_sq_add_sin_sq y - Real.sin y ^ 2 * hunit
  have hcomb_pos : 0 < u * Real.sin y + y * Real.cos y := by
    have hsq_lt : (-u * Real.sin y) ^ 2 < (y * Real.cos y) ^ 2 := by
      have := Real.sin_lt hy_pos; nlinarith [hsq_diff]
    by_contra! hle; have : y * Real.cos y ≤ -u * Real.sin y := by linarith
    nlinarith [mul_pos hy_pos hcos_pos]
  have hF_pos : 0 < implicitFOffAxis ⊤ γ x y := by
    have hid : x + γ * x ^ 2 + γ * y ^ 2 = u := by
      rw [hx, hy_sq]; dsimp [u]; field_simp [hγ0.ne']; ring
    rw [implicitFOffAxis_top, hid,
      show u + y * (Real.cos y / Real.sin y) = (u * Real.sin y + y * Real.cos y) / Real.sin y by
        field_simp [hsin_pos.ne']]
    exact div_pos hcomb_pos hsin_pos
  have hH_neg : inftyH γ y < 0 := by
    rw [implicitFOffAxis_top_eq_inftyH hγ0.ne' hy_pos.ne',
      show x + 1 / (2 * γ) = 0 by rw [hx]; ring] at hF_pos
    nlinarith
  obtain ⟨_, -, hH₀, -, -, hgt, -⟩ := inftyY0Pos_spec hγ
  have hy_lt_y0 : y < inftyY0Pos γ := by
    by_contra! hge; rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hH₀; linarith
    · linarith [(hgt y ⟨hlt, hy_lt_pi⟩).2]
  have hdom : quadAlpha1 ⊤ γ ∈ domainF ⊤ γ := mem_domainF_top_of_im_ne_zero hy_pos.ne'
  have hmem : quadAlpha1 ⊤ γ ∈ omegaUpper ⊤ γ := by
    rw [mem_omegaUpper_iff, omegaDomain_top_of_gt_quarter hγ]
    refine ⟨⟨hdom, by rw [show (quadAlpha1 ⊤ γ).im = y from rfl, abs_of_pos hy_pos]; exact hy_lt_pi,
      fun hge ↦ absurd (by rwa [show (quadAlpha1 ⊤ γ).im = y from rfl, abs_of_pos hy_pos] at hge)
        (not_le.mpr hy_lt_y0)⟩, hy_pos⟩
  exact ⟨hmem, (deriv_tsallisFun_eq_zero_iff hdom hy_pos.ne').mpr
    (quadPoly_quadAlpha1_of_ne_zero ⊤ hγ0.ne')⟩

/-- When $\kappa = \infty$ and $\gamma > 1/4$, $f_{\infty,\gamma}$ is not injective on
$\Omega_{\infty,\gamma} \cap \mathbb{C}^+$. -/
theorem not_injOn_omegaUpper_top_of_gt_quarter {γ : ℝ} (hγ : 1 / 4 < γ) :
    ¬ Set.InjOn (tsallisFun ⊤ γ) (omegaUpper ⊤ γ) := by
  obtain ⟨hmem, hd0⟩ := quadAlpha1_mem_omegaUpper_top_of_gt_quarter hγ
  exact not_injOn_tsallisFun_of_deriv_eq_zero (omegaUpper_subset_domainF ⊤ γ hmem) hd0
    ((isOpen_omegaUpper ⊤ γ).mem_nhds hmem)

/-- When $\kappa = \infty$ and $\gamma > 1/4$, $f_{\infty,\gamma}$ does not map
$\Omega_{\infty,\gamma} \cap \mathbb{C}^+$ bijectively onto $\mathbb{C}^+$. -/
theorem not_bijOn_omegaUpper_top_of_gt_quarter {γ : ℝ} (hγ : 1 / 4 < γ) :
    ¬ Set.BijOn (tsallisFun ⊤ γ) (omegaUpper ⊤ γ) {w : ℂ | 0 < w.im} :=
  fun hbij ↦ not_injOn_omegaUpper_top_of_gt_quarter hγ hbij.injOn

private lemma frontier_val_of_implicit_zero {γ x y : ℝ} (hγ0 : 0 < γ) (hy : y ∈ Ioo 0 Real.pi)
    (hF0 : implicitFOffAxis ⊤ γ x y = 0) :
    let r : ℝ := -(Real.exp x / ((1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2)) * (y / Real.sin y)
    tsallisFun ⊤ γ ((x : ℂ) + (y : ℂ) * Complex.I) = (r : ℂ) ∧ r < 0 := by
  intro r; have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hdom : z ∈ domainF ⊤ γ := mem_domainF_top_of_im_ne_zero (hz_im ▸ hy.1.ne')
  have hden_pos : 0 < (1 + γ * x) ^ 2 + γ ^ 2 * y ^ 2 := by have := hy.1; positivity
  have him0 : (tsallisFun ⊤ γ z).im = 0 := by
    have := tsallisFun_top_im_eq_mul_implicit hdom (hz_im ▸ hsin.ne')
    rwa [hz_re, hz_im, hF0, mul_zero] at this
  have hquad : x + γ * x ^ 2 + γ * y ^ 2 = -y * (Real.cos y / Real.sin y) := by
    rw [implicitFOffAxis_top] at hF0; linarith
  have hre : (tsallisFun ⊤ γ z).re = r := by
    rw [tsallisFun_top_re_eq hdom, hquad]
    have htrig : (-y * (Real.cos y / Real.sin y)) * Real.cos y - y * Real.sin y =
        -y / Real.sin y := by
      field_simp [hsin.ne']; linear_combination -y * Real.cos_sq_add_sin_sq y
    rw [htrig]; dsimp [r]; ring
  exact ⟨Complex.ext (hre.trans (Complex.ofReal_re r).symm) (him0.trans (Complex.ofReal_im r).symm),
    mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (Real.exp_pos x) hden_pos))
      (div_pos hy.1 hsin)⟩

/-- For $\kappa = \infty$ and $\gamma > 1/4$, the upper-half-plane boundary image of
$\Omega_{\infty,\gamma}$ under $f_{\infty,\gamma}$ is the negative real ray $(-\infty, 0)$. -/
theorem image_frontier_omegaDomain_top_of_gt_quarter {γ : ℝ} (hγ : 1 / 4 < γ) :
    tsallisFun ⊤ γ '' (frontier (omegaDomain ⊤ γ) ∩ {z : ℂ | 0 < z.im}) =
      ((↑) : ℝ → ℂ) '' Iio (0 : ℝ) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨hy₀, -, hH₀, -, -, hgt, -⟩ := inftyY0Pos_spec hγ
  let y₀ := inftyY0Pos γ
  have hy₀_pos : 0 < y₀ := hy₀.1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, ⟨⟨hz_cl, hz_nint⟩, him_pos⟩, rfl⟩
    rw [(isOpen_omegaDomain ⊤ γ).interior_eq] at hz_nint
    have him_pos' : 0 < z.im := him_pos
    have him_le_pi : z.im ≤ Real.pi := closure_minimal
      (fun (_ : ℂ) (hw : _ ∈ omegaDomain ⊤ γ) ↦
        (abs_lt.mp (abs_im_lt_pi_of_mem_omegaDomain_top hw)).2.le)
      (isClosed_le Complex.continuous_im continuous_const) hz_cl
    have him_ne_pi : z.im ≠ Real.pi := fun hpi ↦ by
      let R : ℝ := |z.re + 1 / (2 * γ)| + 2; have hR : 0 < R := by positivity
      have hev := Filter.Eventually.and (Ioo_mem_nhdsLT hy₀.2)
        ((tendsto_abs_inftyH_nhdsWithin_pi hγ0.ne').eventually_gt_atTop (R ^ 2))
      obtain ⟨a, ha_lt, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
      let V : Set ℂ := {w : ℂ | |w.re - z.re| < 1 ∧ a < w.im}
      have hV_open : IsOpen V := (isOpen_lt (continuous_abs.comp
        (Complex.continuous_re.sub continuous_const)) continuous_const).inter
          (isOpen_lt continuous_const Complex.continuous_im)
      obtain ⟨w, hw_V, hw_om⟩ := mem_closure_iff.mp hz_cl V hV_open ⟨by simp, hpi ▸ ha_lt⟩
      obtain ⟨hw_y0, hw_R2⟩ := ha_sub ⟨hw_V.2,
        (abs_lt.mp (abs_im_lt_pi_of_mem_omegaDomain_top hw_om)).2⟩
      have hH_pos : 0 < inftyH γ w.im := (hgt w.im hw_y0).2
      rw [abs_of_pos hH_pos, ← Real.sq_sqrt hH_pos.le, sq_lt_sq, abs_of_pos hR,
        abs_of_nonneg (Real.sqrt_nonneg _)] at hw_R2
      have hre_abs : |w.re + 1 / (2 * γ)| < R := by
        have := abs_add_le (z.re + 1 / (2 * γ)) (w.re - z.re)
        rw [show z.re + 1 / (2 * γ) + (w.re - z.re) = w.re + 1 / (2 * γ) by ring] at this
        dsimp [R]; linarith [hw_V.1]
      obtain ⟨h1, h2⟩ := abs_lt.mp (hre_abs.trans hw_R2)
      have hdiv_neg : -1 / (2 * γ) = -(1 / (2 * γ)) := by ring
      rw [omegaDomain_top_of_gt_quarter hγ] at hw_om
      have hw_ge : y₀ ≤ |w.im| := by rw [abs_of_pos (hy₀.1.trans hw_y0.1)]; exact hw_y0.1.le
      rcases hw_om.2.2 hw_ge with hl | hr
      · rw [inftyX1_def, hdiv_neg] at hl; linarith
      · rw [inftyX2_def, hdiv_neg] at hr; linarith
    have him_lt_pi : z.im < Real.pi := lt_of_le_of_ne him_le_pi him_ne_pi
    have hsin_pos : 0 < Real.sin z.im := Real.sin_pos_of_pos_of_lt_pi him_pos' him_lt_pi
    have hz_dom : z ∈ domainF ⊤ γ := mem_domainF_top_of_im_ne_zero him_pos'.ne'
    have him_f_nn : 0 ≤ (tsallisFun ⊤ γ z).im := by
      have hcont_im := Complex.continuous_im.continuousAt.comp
        (((differentiableOn_tsallisFun ⊤ γ).continuousOn.continuousAt
          ((isOpen_domainF ⊤ γ).mem_nhds hz_dom)))
      by_contra! hneg
      have hmem_im : ∀ᶠ b : ℂ in 𝓝 z, 0 < b.im :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds him_pos'
      obtain ⟨w, ⟨hw_im, hw_fneg⟩, hw_om⟩ :=
        mem_closure_iff_nhds.mp hz_cl _ (hmem_im.and (hcont_im.eventually (gt_mem_nhds hneg)))
      exact not_lt.mpr hw_fneg.le (mapsTo_omegaUpper_top γ ⟨hw_om, hw_im⟩)
    have hF_nn : 0 ≤ implicitFOffAxis ⊤ γ z.re z.im := by
      rw [tsallisFun_top_im_eq_mul_implicit hz_dom hsin_pos.ne'] at him_f_nn
      exact nonneg_of_mul_nonneg_right him_f_nn
        (div_pos (mul_pos (Real.exp_pos _) hsin_pos) (pow_pos (norm_pos_iff.mpr hz_dom) 2))
    have hF_np : implicitFOffAxis ⊤ γ z.re z.im ≤ 0 := by
      by_contra! hF_pos; refine hz_nint ?_; rw [omegaDomain_top_of_gt_quarter hγ]
      refine ⟨hz_dom, abs_lt.mpr ⟨by linarith [Real.pi_pos, him_pos'], him_lt_pi⟩, fun hge ↦ ?_⟩
      rw [abs_of_pos him_pos'] at hge
      have hH_nn : 0 ≤ inftyH γ z.im := (eq_or_lt_of_le hge).elim
        (fun heq ↦ heq ▸ hH₀.ge) (fun hlt ↦ (hgt z.im ⟨hlt, him_lt_pi⟩).2.le)
      rw [implicitFOffAxis_top_eq_inftyH hγ0.ne' him_pos'.ne'] at hF_pos
      have hsq_gt : Real.sqrt (inftyH γ z.im) ^ 2 < (z.re + 1 / (2 * γ)) ^ 2 := by
        rw [Real.sq_sqrt hH_nn]; have := pos_of_mul_pos_right hF_pos hγ0.le; linarith
      rw [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg _), lt_abs] at hsq_gt
      have hdiv_neg : -1 / (2 * γ) = -(1 / (2 * γ)) := by ring
      rcases hsq_gt with hr | hl
      · exact Or.inr (by rw [inftyX2_def, hdiv_neg]; linarith)
      · exact Or.inl (by rw [inftyX1_def, hdiv_neg]; linarith)
    obtain ⟨hf_eq, hf_neg⟩ :=
      frontier_val_of_implicit_zero hγ0 ⟨him_pos', him_lt_pi⟩ (le_antisymm hF_np hF_nn)
    rw [Complex.re_add_im z] at hf_eq; exact ⟨_, hf_neg, hf_eq.symm⟩
  · rintro _ ⟨u, hu_neg, rfl⟩
    let xs (s y : ℝ) : ℝ := -1 / (2 * γ) + s * Real.sqrt (inftyH γ y)
    let cs (s y : ℝ) : ℂ := (xs s y : ℂ) + (y : ℂ) * Complex.I
    let φs (s y : ℝ) : ℝ :=
      -(Real.exp (xs s y) / ((1 + γ * xs s y) ^ 2 + γ ^ 2 * y ^ 2)) * (y / Real.sin y)
    have hbranch {s y : ℝ} (hs : s = -1 ∨ s = 1) (hy : y ∈ Ico y₀ Real.pi) :
        cs s y ∈ frontier (omegaDomain ⊤ γ) ∩ {z : ℂ | 0 < z.im} ∧
          tsallisFun ⊤ γ (cs s y) = (φs s y : ℂ) := by
      have hy_pos : 0 < y := hy₀.1.trans_le hy.1
      have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hH_nn : 0 ≤ inftyH γ y := (eq_or_lt_of_le hy.1).elim
        (fun heq ↦ heq ▸ hH₀.ge) (fun hlt ↦ (hgt y ⟨hlt, hy.2⟩).2.le)
      have hF0 : implicitFOffAxis ⊤ γ (xs s y) y = 0 := by
        rw [implicitFOffAxis_top_eq_inftyH hγ0.ne' hy_pos.ne',
          show xs s y + 1 / (2 * γ) = s * Real.sqrt (inftyH γ y) by dsimp [xs]; ring,
          mul_pow, hs2, one_mul, Real.sq_sqrt hH_nn, sub_self, mul_zero]
      have hnot : cs s y ∉ omegaDomain ⊤ γ := by
        rw [omegaDomain_top_of_gt_quarter hγ]; rintro ⟨_, _, hc⟩
        have hx_re : (cs s y).re = xs s y := by simp [cs]
        have hx_im : (cs s y).im = y := by simp [cs]
        rcases hc (by rw [hx_im, abs_of_pos hy_pos]; exact hy.1) with hl | hr <;>
          simp only [hx_re, hx_im] at *
        · rw [inftyX1_def] at hl; rcases hs with rfl | rfl <;> dsimp [xs] at hl <;>
            linarith [Real.sqrt_nonneg (inftyH γ y)]
        · rw [inftyX2_def] at hr; rcases hs with rfl | rfl <;> dsimp [xs] at hr <;>
            linarith [Real.sqrt_nonneg (inftyH γ y)]
      have hcl : cs s y ∈ closure (omegaDomain ⊤ γ) := Metric.mem_closure_iff.mpr fun ε hε ↦ by
        let w : ℂ := ((xs s y + s * (ε / 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I
        have hw_re : w.re = xs s y + s * (ε / 2) := by simp [w]
        have hw_im : w.im = y := by simp [w]
        refine ⟨w, ?_, ?_⟩
        · rw [omegaDomain_top_of_gt_quarter hγ]
          refine ⟨mem_domainF_top_of_im_ne_zero (hw_im ▸ hy_pos.ne'),
            by rw [hw_im, abs_of_pos hy_pos]; exact hy.2, fun _ ↦ ?_⟩
          rcases hs with rfl | rfl
          · exact Or.inl (by rw [hw_re, hw_im, inftyX1_def]; dsimp [xs]; linarith)
          · exact Or.inr (by rw [hw_re, hw_im, inftyX2_def]; dsimp [xs]; linarith)
        · have habs_s : |-s| = 1 := by rcases hs with rfl | rfl <;> norm_num
          rw [dist_eq_norm,
            show cs s y - w = ((-s * (ε / 2) : ℝ) : ℂ) by dsimp [cs, w]; push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_mul, habs_s, one_mul,
            abs_of_pos (half_pos hε)]; linarith
      rw [frontier, (isOpen_omegaDomain ⊤ γ).interior_eq]
      exact ⟨⟨⟨hcl, hnot⟩, by simp [cs, hy_pos]⟩,
        (frontier_val_of_implicit_zero hγ0 ⟨hy_pos, hy.2⟩ hF0).1⟩
    have hφ_cont (s : ℝ) : ContinuousOn (φs s) (Ico y₀ Real.pi) := by
      have hIco_sub : Ico y₀ Real.pi ⊆ Ioo (-Real.pi) Real.pi :=
        fun _ hy ↦ ⟨by linarith [Real.pi_pos, hy₀.1, hy.1], hy.2⟩
      have hxs_c : ContinuousOn (xs s) (Ico y₀ Real.pi) := continuousOn_const.add
        (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
          ((continuousOn_inftyH hγ0.ne').mono hIco_sub)))
      exact (((Real.continuous_exp.comp_continuousOn hxs_c).div
        (((continuousOn_const.add (continuousOn_const.mul hxs_c)).pow 2).add
          (continuousOn_const.mul (continuousOn_id.pow 2)))
        (fun y hy ↦ by
          have hy_pos : 0 < y := hy₀.1.trans_le hy.1
          exact (add_pos_of_nonneg_of_pos (sq_nonneg _)
            (mul_pos (sq_pos_of_pos hγ0) (sq_pos_of_pos hy_pos))).ne')).neg).mul
        (continuousOn_id.div Real.continuous_sin.continuousOn
          fun y hy ↦ (Real.sin_pos_of_pos_of_lt_pi (hy₀.1.trans_le hy.1) hy.2).ne')
    have hsqrt_atTop : Tendsto (fun y ↦ Real.sqrt (inftyH γ y)) (𝓝[<] Real.pi) atTop := by
      rw [Filter.tendsto_atTop]; intro B
      filter_upwards [Ioo_mem_nhdsLT hy₀.2,
        (tendsto_abs_inftyH_nhdsWithin_pi hγ0.ne').eventually_gt_atTop ((max B 0) ^ 2)] with y hy hH
      have hHp : 0 < inftyH γ y := (hgt y hy).2
      rw [abs_of_pos hHp, ← Real.sq_sqrt hHp.le, sq_lt_sq, abs_of_nonneg (le_max_right B 0),
        abs_of_nonneg (Real.sqrt_nonneg _)] at hH
      exact le_of_lt ((le_max_left B 0).trans_lt hH)
    have hφ_y0 : φs (-1) y₀ = φs 1 y₀ := by
      have hxs : xs (-1) y₀ = xs 1 y₀ := by
        dsimp [xs]; rw [show y₀ = inftyY0Pos γ from rfl, hH₀, Real.sqrt_zero]; ring
      simp [φs, hxs]
    rcases lt_trichotomy u (φs (-1) y₀) with hlt | rfl | hgt_u
    · have htend_bot : Tendsto (φs 1) (𝓝[<] Real.pi) atBot := by
        rw [Filter.tendsto_atBot]; intro M
        have hxs_top : Tendsto (xs 1) (𝓝[<] Real.pi) atTop := by
          simpa [xs] using tendsto_const_nhds.add_atTop (by simpa using hsqrt_atTop)
        have hcore : Tendsto (fun y ↦ y₀ / (4 * γ ^ 2) * (Real.exp (xs 1 y) / xs 1 y ^ 2))
            (𝓝[<] Real.pi) atTop :=
          ((Real.tendsto_exp_div_pow_atTop 2).comp hxs_top).const_mul_atTop (by positivity)
        filter_upwards [Ioo_mem_nhdsLT hy₀.2,
          hxs_top.eventually_ge_atTop (max 1 ((1 + γ * Real.pi) / γ)),
          hcore.eventually_ge_atTop (-M)] with y hy hx hM
        have hy_pos : 0 < y := hy₀.1.trans hy.1
        have hx1 : 1 ≤ xs 1 y := (le_max_left _ _).trans hx
        have h1 : 1 + γ * Real.pi ≤ γ * xs 1 y :=
          (div_le_iff₀' hγ0).mp ((le_max_right _ _).trans hx)
        have h2 : 1 + γ * xs 1 y + γ * y ≤ 2 * γ * xs 1 y := by nlinarith [hy.2]
        have h3 : (1 + γ * xs 1 y) ^ 2 + γ ^ 2 * y ^ 2 ≤ (2 * γ * xs 1 y) ^ 2 := by
          have : 0 ≤ (1 + γ * xs 1 y) * (γ * y) := by positivity
          nlinarith [pow_le_pow_left₀ (by positivity) h2 2,
            show γ ^ 2 * y ^ 2 = (γ * y) ^ 2 by ring]
        have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_pos hy.2
        have hysin : y₀ ≤ y / Real.sin y := by
          rw [le_div_iff₀ hsin_pos]; nlinarith [hy.1, Real.sin_le_one y]
        have hden_pos : 0 < (1 + γ * xs 1 y) ^ 2 + γ ^ 2 * y ^ 2 := by positivity
        have hrat : (Real.exp (xs 1 y) / xs 1 y ^ 2) / (4 * γ ^ 2) ≤
            Real.exp (xs 1 y) / ((1 + γ * xs 1 y) ^ 2 + γ ^ 2 * y ^ 2) := by
          rw [div_div, show xs 1 y ^ 2 * (4 * γ ^ 2) = (2 * γ * xs 1 y) ^ 2 by ring]
          exact div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos h3
        have hneg_le : -M ≤ -φs 1 y := by
          rw [show -φs 1 y = (Real.exp (xs 1 y) / ((1 + γ * xs 1 y) ^ 2 + γ ^ 2 * y ^ 2)) *
            (y / Real.sin y) by dsimp [φs]; ring]
          have hreorder : (Real.exp (xs 1 y) / xs 1 y ^ 2) / (4 * γ ^ 2) * y₀ =
              y₀ / (4 * γ ^ 2) * (Real.exp (xs 1 y) / xs 1 y ^ 2) := by ring
          calc -M ≤ ((Real.exp (xs 1 y) / xs 1 y ^ 2) / (4 * γ ^ 2)) * y₀ := by linarith
            _ ≤ _ := mul_le_mul hrat hysin hy₀.1.le (by positivity)
        linarith
      obtain ⟨y₂, hy₂_Ioo, hy₂_lt⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hy₀.2) (htend_bot.eventually_lt_atBot u)).exists
      obtain ⟨y, hy_Icc, hφ2_y⟩ := intermediate_value_Icc' hy₂_Ioo.1.le
        ((hφ_cont 1).mono (Icc_subset_Ico_right hy₂_Ioo.2)) ⟨hy₂_lt.le, hφ_y0 ▸ hlt.le⟩
      exact ⟨cs 1 y, (hbranch (Or.inr rfl) ⟨hy_Icc.1, hy_Icc.2.trans_lt hy₂_Ioo.2⟩).1,
        (hbranch (Or.inr rfl) ⟨hy_Icc.1, hy_Icc.2.trans_lt hy₂_Ioo.2⟩).2.trans (by rw [hφ2_y])⟩
    · exact ⟨cs (-1) y₀, (hbranch (Or.inl rfl) ⟨le_rfl, hy₀.2⟩).1,
        (hbranch (Or.inl rfl) ⟨le_rfl, hy₀.2⟩).2⟩
    · let C₁ : ℝ := 4 * Real.exp (-1 / (2 * γ)) / (γ * y₀ ^ 2)
      have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
      have hpow2 : Tendsto (fun t : ℝ ↦ t ^ 2 / Real.exp t) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_div_pow_atTop 2)).congr fun t ↦ by
          simp [inv_div]
      have hcos_ev : ∀ᶠ y in 𝓝[<] Real.pi, Real.cos y < -1 / 2 :=
        (Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (gt_mem_nhds (by rw [Real.cos_pi]; norm_num))
      have hcore : Tendsto (fun y ↦ -(C₁ * (Real.sqrt (inftyH γ y) ^ 2 /
          Real.exp (Real.sqrt (inftyH γ y))))) (𝓝[<] Real.pi) (𝓝 0) := by
        simpa using ((hpow2.comp hsqrt_atTop).const_mul C₁).neg
      have htend_zero : Tendsto (φs (-1)) (𝓝[<] Real.pi) (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hcore tendsto_const_nhds ?_ ?_
        · filter_upwards [Ioo_mem_nhdsLT hy₀.2, hcos_ev,
            hsqrt_atTop.eventually_ge_atTop (max 1 Real.pi)] with y hy hy_cos hs_ge
          have hy_pos : 0 < y := hy₀.1.trans hy.1; have hH_pos : 0 < inftyH γ y := (hgt y hy).2
          let s : ℝ := Real.sqrt (inftyH γ y)
          have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_pos hy.2
          have hysin_le : y / Real.sin y ≤ 4 * γ * s ^ 2 := by
            have hH_id : s ^ 2 = 1 / (4 * γ ^ 2) - y ^ 2 +
                (y / Real.sin y) * (-Real.cos y / γ) := by
              dsimp [s]; rw [Real.sq_sqrt hH_pos.le, inftyH_of_ne_zero hy_pos.ne']; ring
            have hcos_div : 1 / (2 * γ) ≤ -Real.cos y / γ := by
              rw [show (1 / (2 * γ) : ℝ) = (1 / 2) / γ by ring]
              exact div_le_div_of_nonneg_right (by linarith) hγ0.le
            have h1 : (y / Real.sin y) * (1 / (2 * γ)) ≤ s ^ 2 + y ^ 2 := by
              have hmul := mul_le_mul_of_nonneg_left hcos_div (div_pos hy_pos hsin_pos).le
              have hnn : 0 ≤ 1 / (4 * γ ^ 2) := by positivity
              linarith
            have hy_sq : y ^ 2 ≤ s ^ 2 :=
              pow_le_pow_left₀ hy_pos.le (hy.2.le.trans ((le_max_right 1 Real.pi).trans hs_ge)) 2
            have := mul_le_mul_of_nonneg_right (by linarith : (y / Real.sin y) * (1 / (2 * γ)) ≤
              2 * s ^ 2) (by positivity : 0 ≤ 2 * γ)
            rwa [mul_assoc, one_div_mul_cancel (by positivity : (2 * γ) ≠ 0), mul_one,
              show 2 * s ^ 2 * (2 * γ) = 4 * γ * s ^ 2 by ring] at this
          have hexp_eq : Real.exp (xs (-1) y) = Real.exp (-1 / (2 * γ)) / Real.exp s := by
            dsimp [xs, s]; rw [neg_one_mul, ← sub_eq_add_neg, Real.exp_sub]
          have hden_low : γ ^ 2 * y₀ ^ 2 ≤ (1 + γ * xs (-1) y) ^ 2 + γ ^ 2 * y ^ 2 := by
            nlinarith [pow_le_pow_left₀ hy₀.1.le hy.1.le 2, sq_nonneg (1 + γ * xs (-1) y)]
          have hden_pos : 0 < γ ^ 2 * y₀ ^ 2 := by positivity
          have hbound : -φs (-1) y ≤ C₁ * (s ^ 2 / Real.exp s) := by
            rw [show -φs (-1) y = (Real.exp (xs (-1) y) / ((1 + γ * xs (-1) y) ^ 2 +
              γ ^ 2 * y ^ 2)) * (y / Real.sin y) by dsimp [φs]; ring, hexp_eq]
            calc _ ≤ ((Real.exp (-1 / (2 * γ)) / Real.exp s) / (γ ^ 2 * y₀ ^ 2)) *
                    (4 * γ * s ^ 2) := mul_le_mul (div_le_div_of_nonneg_left (by positivity)
                      hden_pos hden_low) hysin_le (div_pos hy_pos hsin_pos).le (by positivity)
              _ = C₁ * (s ^ 2 / Real.exp s) := by dsimp [C₁]; field_simp [hden_pos.ne']
          change -(C₁ * (s ^ 2 / Real.exp s)) ≤ φs (-1) y; linarith
        · filter_upwards [Ioo_mem_nhdsLT hy₀.2] with y hy
          have hy_pos : 0 < y := hy₀.1.trans hy.1
          have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_pos hy.2
          have hden_pos : 0 < (1 + γ * xs (-1) y) ^ 2 + γ ^ 2 * y ^ 2 := by positivity
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (Real.exp_pos _).le
            hden_pos.le)) (div_nonneg hy_pos.le hsin_pos.le)
      obtain ⟨y₁, hy₁_Ioo, hy₁_gt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hy₀.2)
        (htend_zero.eventually (lt_mem_nhds hu_neg))).exists
      obtain ⟨y, hy_Icc, hφ1_y⟩ := intermediate_value_Icc hy₁_Ioo.1.le
        ((hφ_cont (-1)).mono (Icc_subset_Ico_right hy₁_Ioo.2)) ⟨hgt_u.le, hy₁_gt.le⟩
      exact ⟨cs (-1) y, (hbranch (Or.inl rfl) ⟨hy_Icc.1, hy_Icc.2.trans_lt hy₁_Ioo.2⟩).1,
        (hbranch (Or.inl rfl) ⟨hy_Icc.1, hy_Icc.2.trans_lt hy₁_Ioo.2⟩).2.trans (by rw [hφ1_y])⟩

/-- Complete main-branch existence criterion at $\kappa = \infty$: the main branch
$W_{\infty,\gamma}$ exists if and only if $\gamma \le 1/4$. -/
theorem hasMainBranch_top_iff (γ : ℝ) : HasMainBranch ⊤ γ ↔ γ ≤ 1 / 4 :=
  ⟨fun h ↦ le_of_not_gt fun hgt ↦ not_hasMainBranch_top_of_gt_quarter hgt h,
    hasMainBranch_top_of_le_quarter⟩

end Papers.arxiv_2011_06199
