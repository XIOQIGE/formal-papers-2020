module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwini D. Mali, Kishor D. Kucche,
   "Nonlocal Boundary Value Problem for Generalized Hilfer Implicit Fractional Differential
   Equations", arXiv:2001.08479 (v1, arXiv:2001.08479v1), https://arxiv.org/abs/2001.08479, DOI:
   https://doi.org/10.1002/mma.6521. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_08479.Defs
public import Papers.arxiv_2001_08479.UlamStability

import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferComposition
import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferInversion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2001_08479.IntegralEquivalence

/-!
# Implicit Slope Regularity and Caputo Classical Uplift

Provides 1D $C^1([a, b])$ differentiability of the implicit fixed-point slope
$t \mapsto \Phi_f(t, y(t))$ when $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$ satisfies
$0 \le L < 1$, together with unconditional Caputo ($\nu = 1$, arbitrary $C^1$ scale $\varphi$)
classical uplift theorems turning integral FDE and nonlocal BVP solutions into classical
`IsImplicitFDESolution` and `IsImplicitNonlocalBVPSolution` witnesses.
-/

public section

namespace Papers.arxiv_2001_08479

open Asymptotics Filter Function MeasureTheory PsiHilfer Set
open scoped Topology

private lemma isImplicitLipschitzOn_Icc_of_continuousOn {a b K L : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hab : a < b) (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
      (Icc a b ×ˢ univ)) (hLip : IsImplicitLipschitzOn a b K L f) :
    ∀ t ∈ Icc a b, ∀ x₁ x₂ y₁ y₂ : ℝ,
      |f t x₁ y₁ - f t x₂ y₂| ≤ K * |x₁ - x₂| + L * |y₁ - y₂| := by
  intro t ht x₁ x₂ y₁ y₂
  rcases ht.1.eq_or_lt with hta | hta
  · subst hta
    have hsub : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self)
    have hc₁ : Tendsto (fun s ↦ f s x₁ y₁) (𝓝[>] a) (𝓝 (f a x₁ y₁)) :=
      ((hf_cont.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, trivial⟩).continuousWithinAt ⟨le_rfl, hab.le⟩).mono_left hsub
    have hc₂ : Tendsto (fun s ↦ f s x₂ y₂) (𝓝[>] a) (𝓝 (f a x₂ y₂)) :=
      ((hf_cont.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun s hs ↦ ⟨hs, trivial⟩).continuousWithinAt ⟨le_rfl, hab.le⟩).mono_left hsub
    have hlim : Tendsto (fun s ↦ |f s x₁ y₁ - f s x₂ y₂|) (𝓝[>] a)
        (𝓝 |f a x₁ y₁ - f a x₂ y₂|) := (hc₁.sub hc₂).abs
    have : (𝓝[>] a).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto hlim (eventually_of_mem (Ioc_mem_nhdsGT hab) fun s hs ↦
      (isImplicitLipschitzOn_def a b K L f).mp hLip s hs x₁ x₂ y₁ y₂)
  · exact (isImplicitLipschitzOn_def a b K L f).mp hLip t ⟨hta, ht.2⟩ x₁ x₂ y₁ y₂

private noncomputable def closedSlope {a b K L : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hab : a < b) (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
      (Icc a b ×ˢ univ))
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    (t : ℝ) (u : ℝ) : ℝ :=
  if ht : t ∈ Icc a b then
    have hc : ContractingWith (Real.toNNReal L) (fun v : ℝ ↦ f t u v) := by
      refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal L hL₀, NNReal.coe_one]; exact hL₁,
        LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
      rw [Real.coe_toNNReal L hL₀, Real.dist_eq, Real.dist_eq]
      have h := isImplicitLipschitzOn_Icc_of_continuousOn hab hf_cont hLip t ht u u v₁ v₂
      simpa using h
    hc.fixedPoint (fun v : ℝ ↦ f t u v)
  else 0

private lemma closedSlope_fixed {a b K L : ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hab : a < b) (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
      (Icc a b ×ˢ univ))
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    {t : ℝ} (ht : t ∈ Icc a b) (u : ℝ) :
    closedSlope hab hf_cont hL₀ hL₁ hLip t u = f t u (closedSlope hab hf_cont hL₀ hL₁ hLip t u) :=
  by
    simp only [closedSlope, ht, ↓reduceDIte]
    exact (ContractingWith.fixedPoint_isFixedPt _).symm

/-- **1D Implicit Slope $C^1$-Regularity**: if $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$
satisfies `IsImplicitLipschitzOn a b K L f` ($0 \le L < 1$) and $y \in C^1([a, b]; \mathbb{R})$,
then there exists $g \in C^1([a, b]; \mathbb{R})$ satisfying $g(t) = f(t, y(t), g(t))$ on $[a, b]$
and agreeing with `fun t ↦ implicitSlope f t (y t)` on $(a, b]$. -/
theorem exists_contDiffOn_eqOn_implicitSlope {a b K L : ℝ} {f : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hy : ContDiffOn ℝ 1 y (Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Icc a b) ∧
      EqOn g (fun t ↦ implicitSlope f t (y t)) (Ioc a b) ∧
      ∀ t ∈ Icc a b, g t = f t (y t) (g t) := by
  have h1L : 0 < 1 - L := sub_pos.mpr hL₁
  have hLip_cc := isImplicitLipschitzOn_Icc_of_continuousOn hab hf.continuousOn hLip
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ (univ : Set ℝ)
  have hS_uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  let F : ℝ × ℝ → ℝ := fun p ↦ f p.1 (y p.1) p.2
  have hF : ContDiffOn ℝ 1 F S := by
    have hyS : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ y p.1) S :=
      hy.comp contDiffOn_fst fun p (hp : p ∈ S) ↦ hp.1
    have hφ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (p.1, y p.1, p.2)) S :=
      contDiffOn_fst.prodMk (hyS.prodMk contDiffOn_snd)
    exact hf.comp hφ fun p (hp : p ∈ S) ↦ ⟨hp.1, trivial⟩
  have hF_lip : ∀ t ∈ Icc a b, ∀ v₁ v₂ : ℝ, |F (t, v₁) - F (t, v₂)| ≤ L * |v₁ - v₂| := by
    intro t ht v₁ v₂; dsimp only [F]
    simpa using hLip_cc t ht (y t) (y t) v₁ v₂
  let g : ℝ → ℝ := fun t ↦ closedSlope hab hf.continuousOn hL₀ hL₁ hLip t (y t)
  have hg_fp : ∀ t ∈ Icc a b, g t = F (t, g t) := fun t ht ↦
    closedSlope_fixed hab hf.continuousOn hL₀ hL₁ hLip ht (y t)
  have hg_diff_bd : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b,
      |g s - g t| ≤ (1 - L)⁻¹ * |F (s, g t) - F (t, g t)| := fun t ht s hs ↦ by
    have htri : |g s - g t| ≤ L * |g s - g t| + |F (s, g t) - F (t, g t)| := by
      calc |g s - g t| = |(F (s, g s) - F (s, g t)) + (F (s, g t) - F (t, g t))| := by
            congr 1; rw [← hg_fp s hs, ← hg_fp t ht]; ring
        _ ≤ |F (s, g s) - F (s, g t)| + |F (s, g t) - F (t, g t)| := abs_add_le _ _
        _ ≤ L * |g s - g t| + |F (s, g t) - F (t, g t)| := add_le_add (hF_lip s hs _ _) le_rfl
    rw [inv_mul_eq_div, le_div_iff₀ h1L]; linarith
  have hg_cont : ContinuousOn g (Icc a b) := by
    intro t₀ ht₀
    have hFt_cont : ContinuousWithinAt (fun s ↦ F (s, g t₀)) (Icc a b) t₀ :=
      (hF.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, trivial⟩).continuousWithinAt ht₀
    have h0 : Tendsto (fun s ↦ (1 - L)⁻¹ * |F (s, g t₀) - F (t₀, g t₀)|) (𝓝[Icc a b] t₀)
        (𝓝 0) := by
      simpa using ((hFt_cont.tendsto.sub_const (F (t₀, g t₀))).abs).const_mul (1 - L)⁻¹
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [Real.norm_eq_abs] using hg_diff_bd t₀ ht₀ s hs
  let DF : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fderivWithin ℝ F S
  have hDF_cont : ContinuousOn DF S := hF.continuousOn_fderivWithin hS_uniq le_rfl
  let a_t : ℝ × ℝ → ℝ := fun p ↦ DF p (1, 0)
  let b_v : ℝ × ℝ → ℝ := fun p ↦ DF p (0, 1)
  have ha_cont : ContinuousOn a_t S :=
    (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn hDF_cont
  have hb_cont : ContinuousOn b_v S :=
    (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn hDF_cont
  have hb_le : ∀ p ∈ S, |b_v p| ≤ L := by
    rintro ⟨t, v⟩ hp
    have hderiv : HasDerivAt (fun w ↦ F (t, w)) (b_v (t, v)) v := by
      have hfd := (hF.differentiableOn_one (t, v) hp).hasFDerivWithinAt
      have hline : HasDerivAt (fun w : ℝ ↦ (t, w)) ((0 : ℝ), (1 : ℝ)) v :=
        (hasDerivAt_const v t).prodMk (hasDerivAt_id v)
      exact hfd.comp_hasDerivAt v hline (Eventually.of_forall fun w ↦ ⟨hp.1, trivial⟩)
    have hlim : Tendsto (fun w ↦ ‖w - v‖⁻¹ * ‖F (t, w) - F (t, v) - (w - v) • b_v (t, v)‖)
        (𝓝[>] v) (𝓝 0) :=
      (hasDerivAt_iff_tendsto.mp hderiv).mono_left nhdsWithin_le_nhds
    have : (𝓝[>] v).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hle : ∀ᶠ w in 𝓝[>] v,
        |b_v (t, v)| ≤ ‖w - v‖⁻¹ * ‖F (t, w) - F (t, v) - (w - v) • b_v (t, v)‖ + L := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hpos : 0 < |w - v| := abs_pos.mpr (sub_pos.mpr hw).ne'
      have h1 : |(w - v) * b_v (t, v)| ≤
          |F (t, w) - F (t, v) - (w - v) • b_v (t, v)| + |F (t, w) - F (t, v)| := by
        calc |(w - v) * b_v (t, v)|
            = |(-(F (t, w) - F (t, v) - (w - v) • b_v (t, v))) + (F (t, w) - F (t, v))| := by
              congr 1; simp only [smul_eq_mul]; ring
          _ ≤ |-(F (t, w) - F (t, v) - (w - v) • b_v (t, v))| + |F (t, w) - F (t, v)| :=
              abs_add_le _ _
          _ = _ := by rw [abs_neg]
      have h2 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl (hF_lip t hp.1 w v)))
        (inv_nonneg.mpr hpos.le)
      rw [abs_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_add] at h2
      have h3 : |w - v|⁻¹ * (L * |w - v|) = L := by field_simp [hpos.ne']
      simpa [Real.norm_eq_abs, h3] using h2
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hlim.add_const L) hle
  let dg : ℝ → ℝ := fun t ↦ a_t (t, g t) / (1 - b_v (t, g t))
  have h1b_ne : ∀ t ∈ Icc a b, 1 - b_v (t, g t) ≠ 0 := fun t ht ↦ by
    have := (abs_le.mp (hb_le (t, g t) ⟨ht, trivial⟩)).2; linarith
  have hdg_cont : ContinuousOn dg (Icc a b) :=
    (ha_cont.comp (continuousOn_id.prodMk hg_cont) fun t ht ↦ ⟨ht, trivial⟩).div
      (continuousOn_const.sub (hb_cont.comp (continuousOn_id.prodMk hg_cont)
        fun t ht ↦ ⟨ht, trivial⟩)) h1b_ne
  have hg_hasDeriv : ∀ t₀ ∈ Icc a b, HasDerivWithinAt g (dg t₀) (Icc a b) t₀ := by
    intro t₀ ht₀
    set p₀ : ℝ × ℝ := (t₀, g t₀)
    have hp₀ : p₀ ∈ S := ⟨ht₀, trivial⟩
    have hfd := (hF.differentiableOn_one p₀ hp₀).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, g t₀)) ((1 : ℝ), (0 : ℝ)) (Icc a b) t₀ :=
      (hasDerivWithinAt_id t₀ (Icc a b)).prodMk (hasDerivWithinAt_const t₀ (Icc a b) (g t₀))
    have hFt₀ : HasDerivWithinAt (fun s ↦ F (s, g t₀)) (a_t p₀) (Icc a b) t₀ :=
      hfd.comp_hasDerivWithinAt_of_eq t₀ hline (fun s hs ↦ ⟨hs, trivial⟩) rfl
    have hF_big : (fun t ↦ F (t, g t₀) - F (t₀, g t₀)) =O[𝓝[Icc a b] t₀] (fun t ↦ t - t₀) :=
      hFt₀.isBigO_sub.comp_tendsto (tendsto_id.prodMk tendsto_const_pure)
    obtain ⟨C₀, hC₀⟩ := hF_big.bound
    have hg_big : (fun t ↦ g t - g t₀) =O[𝓝[Icc a b] t₀] (fun t ↦ t - t₀) := by
      refine IsBigO.of_bound ((1 - L)⁻¹ * C₀) ?_
      filter_upwards [self_mem_nhdsWithin, hC₀] with t ht hCt
      have h1 := hg_diff_bd t₀ ht₀ t ht
      rw [Real.norm_eq_abs] at hCt ⊢
      exact h1.trans ((mul_le_mul_of_nonneg_left hCt (inv_nonneg.mpr h1L.le)).trans_eq (by ring))
    obtain ⟨C₁, hC₁⟩ := hg_big.bound
    let C : ℝ := max 1 C₁
    have hp_big : (fun t : ℝ ↦ (t, g t) - p₀) =O[𝓝[Icc a b] t₀] (fun t ↦ t - t₀) := by
      refine IsBigO.of_bound C ?_
      filter_upwards [hC₁] with t ht
      have hC_ge1 : 1 ≤ C := le_max_left _ _
      have hC_ge : C₁ ≤ C := le_max_right _ _
      have h1 : ‖t - t₀‖ ≤ C * ‖t - t₀‖ := le_mul_of_one_le_left (norm_nonneg _) hC_ge1
      rw [show (t, g t) - p₀ = (t - t₀, g t - g t₀) from rfl, Prod.norm_mk]
      exact max_le h1 (ht.trans (mul_le_mul_of_nonneg_right hC_ge (norm_nonneg _)))
    have hp_tend : Tendsto (fun t : ℝ ↦ (t, g t)) (𝓝[Icc a b] t₀) (𝓝[S] p₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuousOn_id.prodMk hg_cont).continuousWithinAt ht₀,
        eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ⟨ht, trivial⟩⟩
    have hlo : (fun t ↦ F (t, g t) - F p₀ - DF p₀ ((t, g t) - p₀)) =o[𝓝[Icc a b] t₀]
        (fun t ↦ t - t₀) := (hfd.isLittleO.comp_tendsto hp_tend).trans_isBigO hp_big
    have hDF_eq : ∀ dt dv : ℝ, DF p₀ (dt, dv) = dt * a_t p₀ + dv * b_v p₀ := fun dt dv ↦ by
      have hp : (dt, dv) = dt • ((1 : ℝ), (0 : ℝ)) + dv • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hres_eq : (fun t ↦ F (t, g t) - F p₀ - DF p₀ ((t, g t) - p₀)) =ᶠ[𝓝[Icc a b] t₀]
        (fun t ↦ (1 - b_v p₀) * (g t - g t₀) - (t - t₀) * a_t p₀) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← hg_fp t ht, ← hg_fp t₀ ht₀, show (t, g t) - p₀ = (t - t₀, g t - g t₀) from rfl,
        hDF_eq]
      ring
    have hlo2 : (fun t ↦ (1 - b_v p₀) * (g t - g t₀) - (t - t₀) * a_t p₀) =o[𝓝[Icc a b] t₀]
        (fun t ↦ t - t₀) := hlo.congr' hres_eq EventuallyEq.rfl
    have hlo3 := hlo2.const_smul_left (1 - b_v p₀)⁻¹
    rw [hasDerivWithinAt_iff_isLittleO]
    refine hlo3.congr' (Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
    dsimp only [dg, p₀]
    rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ (h1b_ne t₀ ht₀), one_mul]
    ring
  have hg_cd : ContDiffOn ℝ 1 g (Icc a b) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
    refine ⟨fun t ht ↦ (hg_hasDeriv t ht).differentiableWithinAt,
      hdg_cont.congr fun t ht ↦ (hg_hasDeriv t ht).derivWithin (uniqueDiffOn_Icc hab t ht)⟩
  refine ⟨g, hg_cd, fun t ht ↦ ?_, hg_fp⟩
  exact (eq_implicitSlope_iff hL₀ hL₁ hLip ht).mpr (hg_fp t (Ioc_subset_Icc_self ht))

/-- Every $C^1([a, b]; \mathbb{R})$ scale $\varphi$ and continuous forcing $g \in C([a, b];
\mathbb{R})$ produces a $C^1([a, b]; \mathbb{R})$ Riemann–Liouville fractional integral
$\mathcal{I}_{a^+}^{\mu;\varphi} g$ whenever $\mu > 1$. -/
theorem contDiffOn_psiRiemannLiouvilleIntegral_of_continuousOn {μ a b : ℝ} {φ g : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hg : ContinuousOn g (Icc a b)) :
    ContDiffOn ℝ 1 (psiRiemannLiouvilleIntegral μ a φ g) (Icc a b) := by
  have hμ_pos : 0 < μ - 1 := sub_pos.mpr hμ_lo
  have hg_mem := MemPsiWeightedContinuousOn.of_continuousOn le_rfl hφ hg
  let H₀ := psiRiemannLiouvilleIntegral (μ - 1) a φ g
  have hH₀_cont : ContinuousOn H₀ (Icc a b) :=
    continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt hμ_pos zero_lt_one hμ_pos hab hφ hg_mem
  let dφ_ext : ℝ → ℝ := fun t ↦ derivWithin φ (Icc a b) (Set.projIcc a b hab.le t)
  let H_ext : ℝ → ℝ := fun t ↦ H₀ (Set.projIcc a b hab.le t)
  have hdφ_cont : Continuous dφ_ext :=
    (hφ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t ↦ Subtype.coe_prop _
  have hH_cont : Continuous H_ext := hH₀_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t ↦ Subtype.coe_prop _
  let J : ℝ → ℝ := fun t ↦ ∫ s in a..t, dφ_ext s * H_ext s
  have hJ_deriv : ∀ t : ℝ, HasDerivAt J (dφ_ext t * H_ext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right ((hdφ_cont.mul hH_cont).intervalIntegrable a t)
      (hdφ_cont.mul hH_cont).aestronglyMeasurable.stronglyMeasurableAtFilter
      (hdφ_cont.mul hH_cont).continuousAt
  have hJ_cd : ContDiff ℝ 1 J := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hJ_deriv t).differentiableAt,
      by rw [show deriv J = fun t ↦ dφ_ext t * H_ext t from funext fun t ↦ (hJ_deriv t).deriv]
         exact hdφ_cont.mul hH_cont⟩
  have hI_eq : EqOn (psiRiemannLiouvilleIntegral μ a φ g) J (Icc a b) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hta
    · simp [J, psiRiemannLiouvilleIntegral_same]
    · have hcomp := psiRiemannLiouvilleIntegral_comp_of_continuousOn one_pos hμ_pos hab hφ hg ht
      rw [show (1 : ℝ) + (μ - 1) = μ by ring] at hcomp
      rw [← hcomp, psiRiemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral φ H₀ ht.1]
      simp only [Real.Gamma_one, inv_one, sub_self, Real.rpow_zero, mul_one, smul_eq_mul, one_mul]
      dsimp only [J]
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs_oo : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hs_cc : s ∈ Icc a b := Ioo_subset_Icc_self hs_oo
      dsimp only [dφ_ext, H_ext]
      rw [Set.projIcc_of_mem hab.le hs_cc, derivWithin_of_mem_nhds (Icc_mem_nhds hs_oo.1 hs_oo.2)]
  exact hJ_cd.contDiffOn.congr hI_eq

private lemma contDiffOn_initialModeProfile_caputo {μ a b : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPsiScaleOn a b φ) (c₀ c₁ : ℝ) :
    ContDiffOn ℝ 1 (initialModeProfile μ 1 a φ c₀ c₁) (Icc a b) :=
  ((contDiffOn_const (c := c₁)).mul (hφ.contDiffOn.sub contDiffOn_const)).add contDiffOn_const
    |>.congr fun t _ ↦ by
      have hG2 : Real.Gamma 2 = 1 := by simp
      rw [initialModeProfile_apply, hilferXi_one_right, show (2 : ℝ) - 1 = 1 by norm_num,
        show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_one, Real.rpow_zero, Real.Gamma_one, hG2,
        div_one, div_one, mul_one]

/-- Every Caputo ($\nu = 1$) mild formula $c_1(\varphi(t)-\varphi(a)) + c_0 +
\mathcal{I}_{a^+}^{\mu;\varphi} g(t)$ with $g \in C_{0;\varphi}([a, b]; \mathbb{R})$ admits a
$C^1([a, b]; \mathbb{R})$ extension agreeing with it on $[a, b]$. -/
theorem exists_contDiffOn_caputo_of_mem {μ a b : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (c₀ c₁ : ℝ) {g : ℝ → ℝ}
    (hg : MemPsiWeightedContinuousOn (2 - hilferXi μ 1) a b φ g) :
    ∃ y_ext : ℝ → ℝ, ContDiffOn ℝ 1 y_ext (Icc a b) ∧
      EqOn (fun t ↦ initialModeProfile μ 1 a φ c₀ c₁ t +
        psiRiemannLiouvilleIntegral μ a φ g t) y_ext (Icc a b) := by
  have h2ξ : 2 - hilferXi μ 1 = 0 := by rw [hilferXi_one_right, sub_self]
  obtain ⟨g₀, hg₀_cont, hg₀_eq⟩ := (memPsiWeightedContinuousOn_iff).mp (h2ξ ▸ hg)
  have hg₀_Ioc : EqOn g₀ g (Ioc a b) := fun s hs ↦ by
    simpa [Real.rpow_zero, one_smul] using hg₀_eq s hs
  let y_ext : ℝ → ℝ := fun t ↦ initialModeProfile μ 1 a φ c₀ c₁ t +
    psiRiemannLiouvilleIntegral μ a φ g₀ t
  refine ⟨y_ext, (contDiffOn_initialModeProfile_caputo hφ c₀ c₁).add
    (contDiffOn_psiRiemannLiouvilleIntegral_of_continuousOn hab hφ hμ_lo hg₀_cont), fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | hta
  · simp [y_ext, psiRiemannLiouvilleIntegral_same]
  · dsimp only [y_ext]
    rw [psiRiemannLiouvilleIntegral_congr fun s hs ↦ (hg₀_Ioc ⟨hs.1, hs.2.le.trans ht.2⟩).symm]

private lemma memHilferDomain_initialModeProfile_caputo {μ a b : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_hi : μ ≤ 2) (c₀ c₁ : ℝ) :
    MemHilferDomain μ 1 a b φ (initialModeProfile μ 1 a φ c₀ c₁) ∧
      ∀ t ∈ Ioo a b, psiHilferDerivOrder 2 μ 1 a φ (initialModeProfile μ 1 a φ c₀ c₁) t = 0 := by
  have h2ξ : 2 - hilferXi μ 1 = 0 := by rw [hilferXi_one_right, sub_self]
  let p := initialModeProfile μ 1 a φ c₀ c₁
  have hp_eq : ∀ t : ℝ, p t = c₁ * (φ t - φ a) + c₀ := fun t ↦ by
    have hG2 : Real.Gamma 2 = 1 := by simp
    dsimp only [p]; rw [initialModeProfile_apply, hilferXi_one_right,
      show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num,
      Real.rpow_one, Real.rpow_zero, Real.Gamma_one, hG2, div_one, div_one, mul_one]
  have hp_u : unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ 1) a φ p = p := by
    ext t; rw [h2ξ, unitalPsiRiemannLiouvilleIntegral_zero_order]
  have hdp_eq : ∀ s ∈ Ioo a b, psiDeriv φ p s = c₁ := fun s hs ↦ by
    rw [psiDeriv_congr_on_Ioo (g := fun z ↦ c₁ * (φ z - φ a) + c₀) hs (fun _ _ ↦ hp_eq _),
      psiDeriv_def,
      ((((hφ.hasDerivAt_on_Ioo hs).sub_const (φ a)).const_mul c₁).add_const c₀).deriv,
      smul_eq_mul]
    field_simp [(hφ.deriv_pos_on_Ioo hs).ne']
  have hφ_lim : Tendsto φ (𝓝[>] a) (𝓝 (φ a)) :=
    (hφ.continuousOn.continuousWithinAt (left_mem_Icc.mpr hab.le)).mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self))
  have hp_lim0 : Tendsto p (𝓝[>] a) (𝓝 c₀) := by
    have h0 : Tendsto (fun s ↦ c₁ * (φ s - φ a) + c₀) (𝓝[>] a) (𝓝 c₀) := by
      simpa using ((hφ_lim.sub_const (φ a)).const_mul c₁).add_const c₀
    exact h0.congr' (Eventually.of_forall fun s ↦ (hp_eq s).symm)
  refine ⟨(memHilferDomain_def μ 1 a b φ p).mpr ⟨MemPsiWeightedContinuousOn.of_continuousOn
      (by rw [h2ξ]) hφ (contDiffOn_initialModeProfile_caputo hφ c₀ c₁).continuousOn,
    fun t ht ↦ by
      rw [hp_u]
      exact ((((hφ.hasDerivAt_on_Ioo ht).sub_const (φ a)).const_mul c₁).add_const
        c₀).differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ hp_eq z),
    fun t ht ↦ by
      rw [hp_u]; exact (differentiableAt_const c₁).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hdp_eq),
    ⟨c₀, by rw [hp_u]; exact hp_lim0⟩,
    ⟨c₁, by rw [hp_u]
            exact tendsto_const_nhds.congr'
              (eventuallyEq_of_mem (Ioo_mem_nhdsGT hab) fun s hs ↦ (hdp_eq s hs).symm)⟩,
    0, zero_lt_one, 0, MemPsiWeightedContinuousOn.zero_fun 0 a b φ, fun t ht ↦ by
      rw [hp_u, iteratedPsiDeriv_two, psiDeriv_congr_on_Ioo ht hdp_eq, psiDeriv_const,
        Pi.zero_apply]⟩, fun t ht ↦ ?_⟩
  have h0 : unitalPsiRiemannLiouvilleIntegral ((1 - (1 : ℝ)) * ((2 : ℕ) - μ)) a φ p = p := by
    ext s; rw [sub_self, zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order]
  rw [psiHilferDerivOrder_def, h0]
  have hp_d2 : ∀ s ∈ Ioo a b, iteratedPsiDeriv 2 φ p s = 0 := fun s hs ↦ by
    rw [iteratedPsiDeriv_two, psiDeriv_congr_on_Ioo hs hdp_eq, psiDeriv_const]
  rcases eq_or_lt_of_le (by norm_num; exact hμ_hi : (0 : ℝ) ≤ (1 : ℝ) * ((2 : ℕ) - μ)) with
    h | hpos
  · rw [← h, unitalPsiRiemannLiouvilleIntegral_zero_order]; exact hp_d2 t ht
  · rw [unitalPsiRiemannLiouvilleIntegral_of_pos hpos,
      psiRiemannLiouvilleIntegral_congr (g := (0 : ℝ → ℝ))
        fun s hs ↦ hp_d2 s ⟨hs.1, hs.2.trans ht.2⟩,
      psiRiemannLiouvilleIntegral_zero]

/-- **Unconditional Caputo ($\nu = 1$) classical BVP uplift** for any $C^1$ scale $\varphi$ and
$f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$ satisfying `IsImplicitLipschitzOn`
($0 \le L < 1$). -/
theorem classical_uplift_caputo_bvp_of_contDiffOn {m : ℕ} {μ a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ 1 a b φ lam δ τ ≠ 0) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hy : IsImplicitIntegralBVPSolution μ 1 a b φ lam δ τ f y) :
    IsImplicitNonlocalBVPSolution μ 1 a b φ lam δ τ f y := by
  obtain ⟨g, hg_mem, hg_fp, hy_eq⟩ :=
    (isImplicitIntegralBVPSolution_def μ 1 a b φ lam δ τ f y).mp hy
  let c₁ := boundaryCoeff μ 1 a b φ lam δ τ g
  have hlin_eq : EqOn (linearIntegralSolution μ 1 a b φ lam δ τ g)
      (fun t ↦ initialModeProfile μ 1 a φ 0 c₁ t +
        psiRiemannLiouvilleIntegral μ a φ g t) (Icc a b) := fun t _ ↦ by
    have hG2 : Real.Gamma 2 = 1 := by simp
    simp only [linearIntegralSolution_apply, initialModeProfile_apply, hilferXi_one_right, hG2,
      show (2 : ℝ) - 1 = 1 by norm_num, div_one, zero_mul, add_zero, mul_comm c₁, c₁]
  obtain ⟨y_ext, hy_ext_cd, hy_ext_eq⟩ := exists_contDiffOn_caputo_of_mem hab hφ hμ_lo 0 c₁ hg_mem
  have hy_lin_ext : EqOn (linearIntegralSolution μ 1 a b φ lam δ τ g) y_ext (Icc a b) :=
    fun t ht ↦ (hlin_eq ht).trans (hy_ext_eq ht)
  obtain ⟨g_s, hg_s_cd, hg_s_slope, _⟩ :=
    exists_contDiffOn_eqOn_implicitSlope hab hL₀ hL₁ hLip hf hy_ext_cd
  have hg_s_eq : EqOn g_s g (Ioc a b) := fun t ht ↦ by
    have hgs := hg_s_slope ht; dsimp only at hgs
    rw [hgs, ← hy_lin_ext (Ioc_subset_Icc_self ht)]
    exact ((eq_implicitSlope_iff hL₀ hL₁ hLip ht).mpr (hg_fp t ht)).symm
  have hI_eq : ∀ (p : ℝ) {t : ℝ}, t ∈ Icc a b →
      psiRiemannLiouvilleIntegral p a φ g_s t = psiRiemannLiouvilleIntegral p a φ g t :=
    fun p t ht ↦ ht.1.eq_or_lt.elim
      (fun h ↦ by rw [← h, psiRiemannLiouvilleIntegral_same, psiRiemannLiouvilleIntegral_same])
      fun htp ↦ psiRiemannLiouvilleIntegral_congr fun s hs ↦ hg_s_eq ⟨hs.1, hs.2.le.trans ht.2⟩
  have hL_eq : EqOn (linearIntegralSolution μ 1 a b φ lam δ τ g_s)
      (linearIntegralSolution μ 1 a b φ lam δ τ g) (Icc a b) := fun t ht ↦ by
    rw [linearIntegralSolution_apply, linearIntegralSolution_apply, boundaryCoeff_def,
      boundaryCoeff_def, hI_eq μ ht, hI_eq μ ⟨hab.le, le_rfl⟩]
    congr 2; congr 2; congr 1
    exact funext fun i ↦ congrArg (lam i * ·) (hI_eq (μ + δ i) (hτ i))
  have h2ξ : 2 - hilferXi μ 1 = 0 := by rw [hilferXi_one_right, sub_self]
  exact isImplicitNonlocalBVPSolution_of_integral_witness hab hφ hμ_lo hμ_hi zero_le_one le_rfl
    hδ hτ hΛ (MemPsiWeightedContinuousOn.of_continuousOn (by rw [h2ξ]) hφ hg_s_cd.continuousOn)
    (isHilferRhsRegular_of_contDiffOn_one hμ_lo hμ_hi zero_le_one le_rfl hab hφ hg_s_cd)
    (fun t ht ↦ by rw [hL_eq (Ioc_subset_Icc_self ht), hg_s_eq ht]; exact hg_fp t ht)
    fun t ht ↦ (hy_eq ht).trans (hL_eq ht).symm

/-- **Unconditional Caputo ($\nu = 1$) classical FDE uplift** turning any integral solution
`IsImplicitIntegralFDESolution μ 1 a b φ f y` into a classical solution
`IsImplicitFDESolution μ 1 a b φ f y` when $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$
satisfies `IsImplicitLipschitzOn` ($0 \le L < 1$). -/
theorem classical_uplift_caputo_fde_of_contDiffOn {μ a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hy : IsImplicitIntegralFDESolution μ 1 a b φ f y) :
    IsImplicitFDESolution μ 1 a b φ f y := by
  obtain ⟨c₀, c₁, g, hg_mem, hg_fp, hy_int⟩ :=
    (isImplicitIntegralFDESolution_def μ 1 a b φ f y).mp hy
  obtain ⟨y_ext, hy_ext_cd, hy_ext_eq⟩ := exists_contDiffOn_caputo_of_mem hab hφ hμ_lo c₀ c₁ hg_mem
  have hy_eq_ext : EqOn y y_ext (Ioc a b) := fun t ht ↦ by
    have h1 : y t = initialModeProfile μ 1 a φ c₀ c₁ t + psiRiemannLiouvilleIntegral μ a φ g t := by
      simpa [initialModeProfile_apply] using hy_int t ht
    exact h1.trans (hy_ext_eq (Ioc_subset_Icc_self ht))
  obtain ⟨g_s, hg_s_cd, hg_s_slope, _⟩ :=
    exists_contDiffOn_eqOn_implicitSlope hab hL₀ hL₁ hLip hf hy_ext_cd
  have hg_s_eq : EqOn g_s g (Ioc a b) := fun t ht ↦ by
    have hgs := hg_s_slope ht; dsimp only at hgs
    rw [hgs, ← hy_eq_ext ht]
    exact ((eq_implicitSlope_iff hL₀ hL₁ hLip ht).mpr (hg_fp t ht)).symm
  let Ig := psiRiemannLiouvilleIntegral μ a φ g_s
  let y_sum : ℝ → ℝ := initialModeProfile μ 1 a φ c₀ c₁ + Ig
  have h2ξ : 2 - hilferXi μ 1 = 0 := by rw [hilferXi_one_right, sub_self]
  obtain ⟨hp_dom, hp_deriv⟩ := memHilferDomain_initialModeProfile_caputo (μ := μ) hab hφ
    hμ_hi.le c₀ c₁
  obtain ⟨hIg_dom, hIg_deriv⟩ := memHilferDomain_psiHilferDerivOrder_psiRiemannLiouvilleIntegral
    hμ_lo hμ_hi zero_le_one le_rfl hab hφ
    (MemPsiWeightedContinuousOn.of_continuousOn (by rw [h2ξ]) hφ hg_s_cd.continuousOn)
    (isHilferRhsRegular_of_contDiffOn_one hμ_lo hμ_hi zero_le_one le_rfl hab hφ hg_s_cd)
  obtain ⟨hsum_dom, hsum_deriv⟩ := MemHilferDomain.add_and_psiHilferDerivOrder_eq
    hμ_lo hμ_hi zero_le_one le_rfl hab hφ hp_dom hIg_dom
  have hy_eq_sum : EqOn y_sum y (Ioc a b) := fun t ht ↦ by
    dsimp only [y_sum, Pi.add_apply, Ig]
    rw [psiRiemannLiouvilleIntegral_congr fun s hs ↦ hg_s_eq ⟨hs.1, hs.2.le.trans ht.2⟩]
    simpa [initialModeProfile_apply] using (hy_int t ht).symm
  refine (isImplicitFDESolution_def μ 1 a b φ f y).mpr ⟨hsum_dom.congr_Ioc hab hy_eq_sum,
    fun t ht ↦ ?_⟩
  rw [psiHilferDerivOrder_congr_on_Ioo ht (hy_eq_sum.symm.mono Ioo_subset_Ioc_self),
    hsum_deriv t ht, hp_deriv t ht, zero_add, hIg_deriv t ht, hg_s_eq (Ioo_subset_Ioc_self ht)]
  exact hg_fp t (Ioo_subset_Ioc_self ht)

/-- **Unconditional Caputo ($\nu = 1$) Cauchy classical existence** with arbitrary initial modes
$(c_0, c_1)$. -/
theorem exists_isImplicitFDESolution_caputo_of_contDiffOn_with_initialModes
    {μ a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ)) (c₀ c₁ : ℝ) :
    ∃ y : ℝ → ℝ, IsImplicitFDESolution μ 1 a b φ f y ∧ ∀ t ∈ Ioc a b,
      y t = initialModeProfile μ 1 a φ c₀ c₁ t +
        psiRiemannLiouvilleIntegral μ a φ (fun s ↦ implicitSlope f s (y s)) t := by
  obtain ⟨Y, hY, -⟩ := existsUnique_cauchyIntegralSolution hab hφ hμ_lo hμ_hi.le zero_le_one
    hK hL₀ hL₁ hMap hLip c₀ c₁
  have hY_int : IsImplicitIntegralFDESolution μ 1 a b φ f Y :=
    (isImplicitIntegralFDESolution_def μ 1 a b φ f Y).mpr ⟨c₀, c₁,
      fun s ↦ implicitSlope f s (Y s),
      memPsiWeightedContinuousOn_implicitSlope hab hφ hL₀ hL₁ hMap hLip
        (Y.memPsiWeightedContinuousOn hφ),
      fun t ht ↦ implicitSlope_fixed hL₀ hL₁ hLip ht (Y t),
      fun t ht ↦ by simpa [initialModeProfile_apply] using hY t ht⟩
  exact ⟨Y, classical_uplift_caputo_fde_of_contDiffOn hab hφ hμ_lo hμ_hi hL₀ hL₁ hLip hf hY_int,
    hY⟩

/-- Invariance of `IsHilferRhsRegular` under pointwise agreement on $(a, b]$. -/
theorem isHilferRhsRegular_congr_Ioc {μ ν a b : ℝ} {φ g₁ g₂ : ℝ → ℝ}
    (hab : a < b) (h₁ : IsHilferRhsRegular μ ν a b φ g₁) (hg : EqOn g₁ g₂ (Ioc a b)) :
    IsHilferRhsRegular μ ν a b φ g₂ := by
  rw [isHilferRhsRegular_def] at h₁ ⊢
  rcases h₁ with rfl | ⟨η, hη, d, hd_mem, hlim, hdiff, hd_eq⟩
  · exact Or.inl rfl
  · right
    have hI_eq : EqOn (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a φ g₁)
        (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a φ g₂) (Ioc a b) := fun _ hs ↦
      psiRiemannLiouvilleIntegral_congr fun _ hz ↦ hg ⟨hz.1, hz.2.le.trans hs.2⟩
    have hI_oo := hI_eq.mono Ioo_subset_Ioc_self
    exact ⟨η, hη, d, hd_mem,
      hlim.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun _ hs ↦ hI_eq hs),
      fun t ht ↦ (hdiff t ht).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hI_oo.symm),
      fun _ ht ↦ (psiDeriv_congr_on_Ioo ht hI_oo.symm).trans (hd_eq ht)⟩

/-- Every initial-mode profile `initialModeProfile μ ν a φ c₀ c₁` lies in `MemHilferDomain` and is
annihilated by `psiHilferDerivOrder 2 μ ν a φ` on $(a, b)$ for all $1 < \mu < 2$ and
$0 \le \nu \le 1$. -/
theorem memHilferDomain_initialModeProfile {μ ν a b : ℝ} {φ : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (c₀ c₁ : ℝ) :
    MemHilferDomain μ ν a b φ (initialModeProfile μ ν a φ c₀ c₁) ∧
      ∀ t ∈ Ioo a b, psiHilferDerivOrder 2 μ ν a φ (initialModeProfile μ ν a φ c₀ c₁) t = 0 := by
  rcases hν₁.eq_or_lt with rfl | hν_lt
  · exact memHilferDomain_initialModeProfile_caputo hab hφ hμ_hi.le c₀ c₁
  · set ξ := hilferXi μ ν
    set α := 2 - ξ
    have hα_pos : 0 < α := by
      dsimp only [α, ξ]; rw [two_sub_hilferXi_eq]; exact mul_pos (sub_pos.mpr hν_lt)
        (sub_pos.mpr hμ_hi)
    have hγ_lt : α < 1 := two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀
    have hξ1_pos : 0 < ξ - 1 := sub_pos.mpr (one_lt_hilferXi hμ_lo hμ_hi.le hν₀)
    have hξ_pos : 0 < ξ := hilferXi_pos hμ_lo hμ_hi.le hν₀
    let p := initialModeProfile μ ν a φ c₀ c₁
    set u := unitalPsiRiemannLiouvilleIntegral α a φ p
    set q : ℝ → ℝ := fun t ↦ c₀ + c₁ * (φ t - φ a)
    have hu_eq : ∀ t ∈ Ioc a b, u t = q t := fun t ht ↦ by
      have ht_cc := Ioc_subset_Icc_self ht
      change unitalPsiRiemannLiouvilleIntegral α a φ p t = q t
      rw [unitalPsiRiemannLiouvilleIntegral_of_pos hα_pos]
      set m₁ : ℝ → ℝ := fun s ↦ (φ s - φ a) ^ (ξ - 1) • (c₁ / Real.Gamma ξ)
      set m₀ : ℝ → ℝ := fun s ↦ (φ s - φ a) ^ ((ξ - 1) - 1) • (c₀ / Real.Gamma (ξ - 1))
      have hm₁ : MemPsiWeightedContinuousOn α a b φ m₁ :=
        memPsiWeightedContinuousOn_sub_rpow_smul (δ := ξ) hφ (by dsimp only [α]; linarith) _
      have hm₀ : MemPsiWeightedContinuousOn α a b φ m₀ :=
        memPsiWeightedContinuousOn_sub_rpow_smul (δ := ξ - 1) hφ (by dsimp only [α]; linarith) _
      let hint := fun {w : ℝ → ℝ} (hw : MemPsiWeightedContinuousOn α a b φ w) ↦
        psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hα_pos hγ_lt hab hφ hw ht_cc
      have hp_split : p = m₁ + m₀ := by
        ext s; dsimp only [p, m₁, m₀, Pi.add_apply, smul_eq_mul]
        rw [initialModeProfile_apply, show ξ - 1 - 1 = ξ - 2 by ring]; ring
      rw [hp_split, psiRiemannLiouvilleIntegral_add (hint hm₁) (hint hm₀),
        psiRiemannLiouvilleIntegral_sub_rpow_smul hα_pos hξ_pos hab hφ ht,
        psiRiemannLiouvilleIntegral_sub_rpow_smul hα_pos hξ1_pos hab hφ ht]
      have hG2 : Real.Gamma 2 = 1 := by simp
      dsimp only [q]; rw [show α + ξ - 1 = 1 by dsimp only [α]; ring,
        show α + ξ = 2 by dsimp only [α]; ring, Real.rpow_one, hG2,
        show α + (ξ - 1) - 1 = 0 by dsimp only [α]; ring,
        show α + (ξ - 1) = 1 by dsimp only [α]; ring, Real.rpow_zero, Real.Gamma_one,
        smul_eq_mul, smul_eq_mul]
      field_simp [(Real.Gamma_pos_of_pos hξ_pos).ne', (Real.Gamma_pos_of_pos hξ1_pos).ne']
      ring
    have hq_diff : ∀ t ∈ Ioo a b, HasDerivAt q (c₁ * deriv φ t) t := fun t ht ↦
      ((((hφ.hasDerivAt_on_Ioo ht).sub_const (φ a)).const_mul c₁).const_add c₀).congr_deriv
        (by simp)
    have hdu_eq : ∀ t ∈ Ioo a b, psiDeriv φ u t = c₁ := fun t ht ↦ by
      rw [psiDeriv_congr_on_Ioo ht (fun s hs ↦ hu_eq s (Ioo_subset_Ioc_self hs)), psiDeriv_def,
        (hq_diff t ht).deriv, smul_eq_mul]
      field_simp [(hφ.deriv_pos_on_Ioo ht).ne']
    have hd2_eq : ∀ t ∈ Ioo a b, iteratedPsiDeriv 2 φ u t = 0 := fun t ht ↦ by
      rw [iteratedPsiDeriv_two, psiDeriv_congr_on_Ioo ht hdu_eq, psiDeriv_const]
    have hφ_lim : Tendsto φ (𝓝[>] a) (𝓝 (φ a)) :=
      (hφ.continuousOn.continuousWithinAt (left_mem_Icc.mpr hab.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self))
    have hq_lim : Tendsto q (𝓝[>] a) (𝓝 c₀) := by
      simpa [q] using tendsto_const_nhds.add ((hφ_lim.sub_const (φ a)).const_mul c₁)
    refine ⟨(memHilferDomain_def μ ν a b φ p).mpr
      ⟨memPsiWeightedContinuousOn_initialModeProfile μ ν a b hφ c₀ c₁,
        fun t ht ↦ (hq_diff t ht).differentiableAt.congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
            fun s hs ↦ hu_eq s (Ioo_subset_Ioc_self hs)),
        fun t ht ↦ (differentiableAt_const c₁).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hdu_eq),
        ⟨c₀, hq_lim.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun s hs ↦ (hu_eq s hs).symm)⟩,
        ⟨c₁, tendsto_const_nhds.congr'
          (eventuallyEq_of_mem (Ioo_mem_nhdsGT hab) fun s hs ↦ (hdu_eq s hs).symm)⟩,
        0, zero_lt_one, 0, MemPsiWeightedContinuousOn.zero_fun 0 a b φ, hd2_eq⟩, fun t ht ↦ ?_⟩
    have hsub : (1 - ν) * ((2 : ℕ) - μ) = α := by
      push_cast; dsimp only [α, ξ]; exact (two_sub_hilferXi_eq μ ν).symm
    rw [psiHilferDerivOrder_def, hsub]
    rcases hν₀.eq_or_lt with rfl | hν_pos
    · rw [zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order]; exact hd2_eq t ht
    · have hout : 0 < ν * ((2 : ℕ) - μ) := by push_cast; exact mul_pos hν_pos (sub_pos.mpr hμ_hi)
      rw [unitalPsiRiemannLiouvilleIntegral_of_pos hout,
        psiRiemannLiouvilleIntegral_congr (g := (0 : ℝ → ℝ))
          fun s hs ↦ hd2_eq s ⟨hs.1, hs.2.trans ht.2⟩,
        psiRiemannLiouvilleIntegral_zero]

/-- Classical FDE uplift for general $0 \le \nu \le 1$ whenever the implicit slope map produces
`IsHilferRhsRegular` forcing profiles on $C_{2-\xi;\varphi}([a, b]; \mathbb{R})$. -/
theorem isImplicitFDESolution_of_isImplicitIntegralFDESolution_of_regular {μ ν a b K L : ℝ}
    {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hreg : ∀ u : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ u →
      IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (u t)))
    (hy : IsImplicitIntegralFDESolution μ ν a b φ f y) :
    IsImplicitFDESolution μ ν a b φ f y := by
  obtain ⟨c₀, c₁, g, hg_mem, hg_fp, hy_int⟩ :=
    (isImplicitIntegralFDESolution_def μ ν a b φ f y).mp hy
  let Ig := psiRiemannLiouvilleIntegral μ a φ g
  let y_sum : ℝ → ℝ := initialModeProfile μ ν a φ c₀ c₁ + Ig
  have hysum_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ y_sum :=
    (memPsiWeightedContinuousOn_initialModeProfile μ ν a b hφ c₀ c₁).add
      (memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral (zero_lt_one.trans hμ_lo)
        (two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀) hab hφ hg_mem)
  have hysum_eq : EqOn y_sum y (Ioc a b) := fun t ht ↦ by
    dsimp only [y_sum, Pi.add_apply, Ig]; rw [initialModeProfile_apply]; exact (hy_int t ht).symm
  have hg_reg : IsHilferRhsRegular μ ν a b φ g :=
    isHilferRhsRegular_congr_Ioc hab (hreg y_sum hysum_mem) fun t ht ↦ by
      rw [hysum_eq ht]
      exact ((eq_implicitSlope_iff hL₀ hL₁ hLip ht).mpr (hg_fp t ht)).symm
  obtain ⟨hp_dom, hp_deriv⟩ :=
    memHilferDomain_initialModeProfile hab hφ hμ_lo hμ_hi hν₀ hν₁ c₀ c₁
  obtain ⟨hIg_dom, hIg_deriv⟩ := memHilferDomain_psiHilferDerivOrder_psiRiemannLiouvilleIntegral
    hμ_lo hμ_hi hν₀ hν₁ hab hφ hg_mem hg_reg
  obtain ⟨hsum_dom, hsum_deriv⟩ := MemHilferDomain.add_and_psiHilferDerivOrder_eq
    hμ_lo hμ_hi hν₀ hν₁ hab hφ hp_dom hIg_dom
  refine (isImplicitFDESolution_def μ ν a b φ f y).mpr ⟨hsum_dom.congr_Ioc hab hysum_eq,
    fun t ht ↦ ?_⟩
  rw [psiHilferDerivOrder_congr_on_Ioo ht (hysum_eq.symm.mono Ioo_subset_Ioc_self),
    hsum_deriv t ht, hp_deriv t ht, zero_add, hIg_deriv t ht]
  exact hg_fp t (Ioo_subset_Ioc_self ht)

end Papers.arxiv_2001_08479
