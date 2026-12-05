module

/- Source paper attribution (adapted work):
   Adapted from: Alberto Bressan and Wen Shen,
   "Entropy Admissibility of the Limit Solution for a Nonlocal Model of Traffic Flow",
   arXiv:2011.05430 (v1), https://arxiv.org/abs/2011.05430.
   Copyright (c) 2020 Alberto Bressan and Wen Shen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2011_05430.NonlocalKernel

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovDoubling
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spatial Mollification and One-Dimensional Friedrichs Commutator Theory

Develops the 1D spatial mollification and Friedrichs commutator machinery needed to renormalize
distributional weak solutions `Papers.«arxiv-2011.05430».IsNonlocalTrafficSolution` (including
discontinuous $BV$
and piecewise-constant solutions) without smoothness hypotheses on the density $\rho$:

1. **Space-time range lifting and 1D Lipschitz calculus**: lifting slicewise $[a, b]$ bounds to
   joint $(0, +\infty) \times \mathbb{R}$ almost-everywhere bounds via measurable representatives,
   together with a difference-quotient fundamental theorem of calculus for Lipschitz functions with
   almost-everywhere derivatives.
2. **Scaled 1D mollification and $L^1$ approximation**: smooth compactly supported spatial
   mollifiers `Papers.«arxiv-2011.05430».scaledMoll` and `Papers.«arxiv-2011.05430».convMoll` with
   $[a, b]$-range preservation,
   $C^1$ regularity, and $L^1([-R, R])$ convergence.
3. **One-dimensional Friedrichs commutator**: uniform $L^1 \to L^1$ operator bounds and vanishing
   $L^1([-R, R])$ limit of `Papers.«arxiv-2011.05430».friedrichsComm` for Lipschitz transport
   speeds.

## Main declarations

* `Papers.«arxiv-2011.05430».IsNonlocalTrafficSolution.ae_mem_Icc_uncurry`: lifts slicewise range
  bounds
  `ρ t x ∈ [a, b]` to `volume.restrict (Ioi 0 ×ˢ univ)`.
* `Papers.«arxiv-2011.05430».integral_Ioc_eq_sub_of_lipschitzOnWith_ae_hasDerivAt`,
  `Papers.«arxiv-2011.05430».integral_eq_zero_of_lipschitzOnWith_Icc_ae_hasDerivAt`: 1D Lipschitz
  fundamental
  theorem of calculus for almost-everywhere derivatives.
* `Papers.«arxiv-2011.05430».unitMoll`, `Papers.«arxiv-2011.05430».scaledMoll`,
  `Papers.«arxiv-2011.05430».convMoll`: unit and $\delta$-scaled
  1D mollification operators with `convMoll_mem_Icc` and `tendsto_convMoll_setIntegral_l1`.
* `Papers.«arxiv-2011.05430».friedrichsComm`,
  `Papers.«arxiv-2011.05430».tendsto_setIntegral_abs_friedrichsComm`: 1D Friedrichs
  commutator operator, uniform local $L^1$ bound, and vanishing $L^1([-R, R])$ limit.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* `\label{1}`, `\label{2}`, `\label{id}`:
  `Papers.«arxiv-2011.05430».IsNonlocalTrafficSolution.ae_mem_Icc_uncurry`,
  `Papers.«arxiv-2011.05430».convMoll`, `Papers.«arxiv-2011.05430».convMoll_mem_Icc`,
  `Papers.«arxiv-2011.05430».tendsto_convMoll_setIntegral_l1`.
* `\label{eep}`, `\label{dr}`, `\label{ee5}`:
  `Papers.«arxiv-2011.05430».friedrichsComm`,
  `Papers.«arxiv-2011.05430».tendsto_setIntegral_abs_friedrichsComm`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2011_05430

open TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal Convolution

/-! ### Section 1: Lipschitz Fundamental Theorem of Calculus and Space-Time Range Lifting -/

section LipschitzFTC

/-- Space-time integrability of `G * ψ` on `Ω` from an a.e. norm bound on `G` and compactly
supported continuity of `ψ`. -/
theorem integrableOn_mul_of_ae_bound_cs {Ω : Set (ℝ × ℝ)} {G ψ : ℝ × ℝ → ℝ} {C : ℝ}
    (hG_m : AEStronglyMeasurable G (volume.restrict Ω))
    (hG_b : ∀ᵐ p ∂volume.restrict Ω, ‖G p‖ ≤ C)
    (hψ_c : Continuous ψ) (hψ_cs : HasCompactSupport ψ) :
    IntegrableOn (fun p ↦ G p * ψ p) Ω volume := by
  have hψ_i : IntegrableOn ψ Ω volume := (hψ_c.integrable_of_hasCompactSupport hψ_cs).integrableOn
  refine (hψ_i.norm.const_mul (max C 0)).mono' (hG_m.mul hψ_i.aestronglyMeasurable) ?_
  filter_upwards [hG_b] with p hp
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hp.trans (le_max_left C 0)) (norm_nonneg _)

/-- Every $C^1$ function on `ℝ` is Lipschitz on every closed interval `[a, b]`. -/
theorem exists_lipschitzOnWith_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuous_deriv le_rfl).continuousOn (s := Set.Icc a b)
    refine ⟨⟨max M 0, le_max_right M 0⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ ↦ hf.differentiable one_ne_zero s)
      (fun s hs ↦ (hM s hs).trans (le_max_left M 0)) (convex_Icc a b) hy hx
    change |f x - f y| ≤ max M 0 * |x - y|
    simpa [Real.norm_eq_abs] using hmvt
  · exact ⟨0, LipschitzOnWith.of_dist_le_mul fun _ hx _ _ ↦
      False.elim (hba.not_ge (hx.1.trans hx.2))⟩

/-- Product of two functions that are Lipschitz on a compact set `K ⊆ ℝ` is Lipschitz on `K`. -/
theorem exists_lipschitzOnWith_mul_of_isCompact {K : Set ℝ} (hK : IsCompact K) {f g : ℝ → ℝ}
    (hf : ∃ L : ℝ≥0, LipschitzOnWith L f K) (hg : ∃ L : ℝ≥0, LipschitzOnWith L g K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ f x * g x) K := by
  rcases hf with ⟨Lf, hLf⟩; rcases hg with ⟨Lg, hLg⟩
  obtain ⟨Bf, hBf⟩ := hK.exists_bound_of_continuousOn hLf.continuousOn
  obtain ⟨Bg, hBg⟩ := hK.exists_bound_of_continuousOn hLg.continuousOn
  let Bf' : ℝ≥0 := ⟨max Bf 0, le_max_right Bf 0⟩
  let Bg' : ℝ≥0 := ⟨max Bg 0, le_max_right Bg 0⟩
  refine ⟨Lf * Bg' + Bf' * Lg, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have h1 := hLf.dist_le_mul x hx y hy
  have h2 := hLg.dist_le_mul x hx y hy
  have hgx : |g x| ≤ (Bg' : ℝ) := by
    change |g x| ≤ max Bg 0; simpa [Real.norm_eq_abs] using (hBg x hx).trans (le_max_left Bg 0)
  have hfy : |f y| ≤ (Bf' : ℝ) := by
    change |f y| ≤ max Bf 0; simpa [Real.norm_eq_abs] using (hBf y hy).trans (le_max_left Bf 0)
  rw [Real.dist_eq] at h1 h2; rw [Real.dist_eq]
  calc |f x * g x - f y * g y|
      = |(f x - f y) * g x + f y * (g x - g y)| := by ring_nf
    _ ≤ |f x - f y| * |g x| + |f y| * |g x - g y| := by
        simpa only [abs_mul] using abs_add_le ((f x - f y) * g x) (f y * (g x - g y))
    _ ≤ ((Lf : ℝ) * dist x y) * (Bg' : ℝ) + (Bf' : ℝ) * ((Lg : ℝ) * dist x y) :=
        add_le_add (mul_le_mul h1 hgx (abs_nonneg _) (by positivity))
          (mul_le_mul hfy h2 (abs_nonneg _) (NNReal.coe_nonneg Bf'))
    _ = ↑(Lf * Bg' + Bf' * Lg) * dist x y := by push_cast; ring

/-- Composition `ψ ∘ f` of a $C^1$ map `ψ` with a function `f` Lipschitz on a compact set `K ⊆ ℝ`
is Lipschitz on `K`. -/
theorem exists_lipschitzOnWith_comp_of_isCompact {K : Set ℝ} (hK : IsCompact K)
    {ψ f : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hf : ∃ L : ℝ≥0, LipschitzOnWith L f K) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ ψ (f x)) K := by
  rcases hf with ⟨Lf, hLf⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hLf.continuousOn
  obtain ⟨Lψ, hLψ⟩ := exists_lipschitzOnWith_of_contDiff hψ (-(max B 0)) (max B 0)
  refine ⟨Lψ * Lf, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hfx : f x ∈ Set.Icc (-(max B 0)) (max B 0) :=
    abs_le.mp (by simpa [Real.norm_eq_abs] using (hB x hx).trans (le_max_left B 0))
  have hfy : f y ∈ Set.Icc (-(max B 0)) (max B 0) :=
    abs_le.mp (by simpa [Real.norm_eq_abs] using (hB y hy).trans (le_max_left B 0))
  calc dist (ψ (f x)) (ψ (f y))
      ≤ (Lψ : ℝ) * dist (f x) (f y) := hLψ.dist_le_mul (f x) hfx (f y) hfy
    _ ≤ (Lψ : ℝ) * ((Lf : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hLf.dist_le_mul x hx y hy) (NNReal.coe_nonneg Lψ)
    _ = ↑(Lψ * Lf) * dist x y := by push_cast; ring

/-- Fundamental theorem of calculus on `(a, b]` (`a ≤ b`) for a Lipschitz function `G` on `[a, b]`
with almost-everywhere derivative `G'` on `(a, b)`. -/
theorem integral_Ioc_eq_sub_of_lipschitzOnWith_ae_hasDerivAt {a b : ℝ} (hab : a ≤ b)
    {L : ℝ≥0} {G G' : ℝ → ℝ} (hG : LipschitzOnWith L G (Set.Icc a b))
    (hd : ∀ᵐ t ∂volume, t ∈ Set.Ioo a b → HasDerivAt G (G' t) t) :
    IntegrableOn G' (Set.Ioc a b) volume ∧ ∫ t in Set.Ioc a b, G' t = G b - G a := by
  let Gc : ℝ → ℝ := fun t ↦ G (max a (min t b))
  have hGc_lip : LipschitzWith L Gc := LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    have hm₁ : max a (min t₁ b) ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hm₂ : max a (min t₂ b) ∈ Set.Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hc := ((LipschitzWith.id.const_max a).dist_le_mul (min t₁ b) (min t₂ b)).trans
      (by simpa using (LipschitzWith.id.min_const b).dist_le_mul t₁ t₂)
    exact (hG.dist_le_mul _ hm₁ _ hm₂).trans
      (by simpa using mul_le_mul_of_nonneg_left hc (NNReal.coe_nonneg L))
  have hGc_cont : Continuous Gc := hGc_lip.continuous
  let D : ℕ → ℝ → ℝ := fun k t ↦ ((k : ℝ) + 1) * (Gc (t + ((k : ℝ) + 1)⁻¹) - Gc t)
  have hD_bd : ∀ k : ℕ, ∀ t : ℝ, ‖D k t‖ ≤ (L : ℝ) := fun k t ↦ by
    have hk : 0 < (k : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hk, ← Real.dist_eq]
    have hdist := hGc_lip.dist_le_mul (t + ((k : ℝ) + 1)⁻¹) t
    rw [Real.dist_eq (t + ((k : ℝ) + 1)⁻¹) t, add_sub_cancel_left,
      abs_of_pos (inv_pos.mpr hk)] at hdist
    exact (mul_le_mul_of_nonneg_left hdist hk.le).trans_eq (by field_simp)
  have hIoo_ae : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), t ∈ Set.Ioo a b := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬ t ≠ b} = 0)] with t ht hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
  have hD_lim : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), Tendsto (fun k ↦ D k t) atTop (𝓝 (G' t)) := by
    filter_upwards [hIoo_ae, ae_restrict_of_ae hd] with t ht hdt
    have hd_gc : HasDerivAt Gc (G' t) t := (hdt ht).congr_of_eventuallyEq
      (eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ by
        simp [Gc, min_eq_left hs.2.le, max_eq_right hs.1.le])
    have hseq : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
        (Eventually.of_forall fun _ ↦ Set.mem_compl_singleton_iff.mpr (by positivity))
    exact (hd_gc.tendsto_slope_zero.comp hseq).congr fun k ↦ by
      dsimp only [Function.comp_apply, D]; rw [smul_eq_mul, inv_inv]
  have hD_meas : ∀ k : ℕ, AEStronglyMeasurable (D k) (volume.restrict (Set.Ioc a b)) := fun _ ↦
    (continuous_const.mul ((hGc_cont.comp (continuous_id.add continuous_const)).sub
      hGc_cont)).aestronglyMeasurable
  have hdom : IntegrableOn (fun _ : ℝ ↦ (L : ℝ)) (Set.Ioc a b) volume :=
    integrableOn_const (by simp)
  have hG'_int : IntegrableOn G' (Set.Ioc a b) volume :=
    hdom.mono' (aestronglyMeasurable_of_tendsto_ae atTop hD_meas hD_lim)
      (hD_lim.mono fun t ht ↦ le_of_tendsto ht.norm (Eventually.of_forall fun k ↦ hD_bd k t))
  have hint_lim := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (L : ℝ))
    (Eventually.of_forall hD_meas)
    (Eventually.of_forall fun k ↦ Eventually.of_forall fun t ↦ hD_bd k t) hdom hD_lim
  have hval_lim : Tendsto (fun k ↦ ∫ t in Set.Ioc a b, D k t) atTop (𝓝 (G b - G a)) := by
    have hdiff : ∀ k : ℕ,
        |(∫ t in Set.Ioc a b, D k t) - (G b - G a)| ≤ (L : ℝ) * ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      let h : ℝ := ((k : ℝ) + 1)⁻¹
      have hh : 0 < h := by positivity
      have hi_all : ∀ c d : ℝ, IntegrableOn Gc (Set.Ioc c d) volume := fun c d ↦
        (hGc_cont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have htrans : ∫ t in Set.Ioc a b, Gc (t + h) = ∫ u in Set.Ioc (a + h) (b + h), Gc u := by
        have hmp := measurePreserving_add_right (volume : Measure ℝ) h
        have hpre : (fun t : ℝ ↦ t + h) ⁻¹' Set.Ioc (a + h) (b + h) = Set.Ioc a b := by
          ext t; simp only [Set.mem_preimage, Set.mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        rw [← hmp.setIntegral_preimage_emb (Homeomorph.addRight h).measurableEmbedding
          Gc (Set.Ioc (a + h) (b + h)), hpre]
      have hsplit₁ : (∫ u in Set.Ioc a b, Gc u) + (∫ u in Set.Ioc b (b + h), Gc u) =
          ∫ u in Set.Ioc a (b + h), Gc u := by
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hi_all a b) (hi_all b (b + h)), Ioc_union_Ioc_eq_Ioc hab (by linarith)]
      have hsplit₂ : (∫ u in Set.Ioc a (a + h), Gc u) + (∫ u in Set.Ioc (a + h) (b + h), Gc u) =
          ∫ u in Set.Ioc a (b + h), Gc u := by
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hi_all a (a + h)) (hi_all (a + h) (b + h)),
          Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
      have hright : ∫ u in Set.Ioc b (b + h), Gc u = h * G b := by
        have heq : EqOn Gc (fun _ ↦ G b) (Set.Ioc b (b + h)) := fun u hu ↦ by
          dsimp only [Gc]; rw [min_eq_right hu.1.le, max_eq_right hab]
        rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const, Measure.real,
          Real.volume_Ioc, add_sub_cancel_left, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
      have hleft_const : ∫ _ in Set.Ioc a (a + h), G a = h * G a := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
          ENNReal.toReal_ofReal hh.le, smul_eq_mul]
      have hi_sh : IntegrableOn (fun t ↦ Gc (t + h)) (Set.Ioc a b) volume :=
        (hGc_cont.comp (continuous_id.add continuous_const)).continuousOn.integrableOn_Icc
          |>.mono_set Ioc_subset_Icc_self
      have hDk_eq : ∫ t in Set.Ioc a b, D k t = G b - h⁻¹ * ∫ u in Set.Ioc a (a + h), Gc u := by
        rw [show D k = fun t ↦ h⁻¹ * (Gc (t + h) - Gc t) from funext fun _ ↦ by
            dsimp only [D, h]; rw [inv_inv],
          integral_const_mul, integral_sub hi_sh (hi_all a b), htrans,
          show (∫ u in Set.Ioc (a + h) (b + h), Gc u) - (∫ u in Set.Ioc a b, Gc u) =
            h * G b - ∫ u in Set.Ioc a (a + h), Gc u by linarith,
          mul_sub, inv_mul_cancel_left₀ hh.ne']
      rw [hDk_eq, show G b - h⁻¹ * (∫ u in Set.Ioc a (a + h), Gc u) - (G b - G a) =
          -(h⁻¹ * ((∫ u in Set.Ioc a (a + h), Gc u) - h * G a)) by
            rw [mul_sub, inv_mul_cancel_left₀ hh.ne']; ring,
        abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hh), ← hleft_const,
        ← integral_sub (hi_all a (a + h)) (integrableOn_const (by simp))]
      have hnorm_le : |∫ u in Set.Ioc a (a + h), (Gc u - G a)| ≤
          ∫ u in Set.Ioc a (a + h), ‖Gc u - G a‖ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (f := fun u ↦ Gc u - G a) (μ := volume.restrict (Set.Ioc a (a + h)))
      have hpt_le : ∫ u in Set.Ioc a (a + h), ‖Gc u - G a‖ ≤ h * ((L : ℝ) * h) := by
        calc ∫ u in Set.Ioc a (a + h), ‖Gc u - G a‖
            ≤ ∫ _ in Set.Ioc a (a + h), (L : ℝ) * h :=
              setIntegral_mono_on ((hi_all a (a + h)).sub (integrableOn_const (by simp))).norm
                (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦ by
                  rw [show G a = Gc a by simp [Gc, min_eq_left hab], Real.norm_eq_abs,
                    ← Real.dist_eq]
                  exact (hGc_lip.dist_le_mul u a).trans (mul_le_mul_of_nonneg_left
                    (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2])
                    (NNReal.coe_nonneg L))
          _ = h * ((L : ℝ) * h) := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc, add_sub_cancel_left,
                ENNReal.toReal_ofReal hh.le, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (hnorm_le.trans hpt_le) (inv_nonneg.mpr hh.le)).trans_eq
        (inv_mul_cancel_left₀ hh.ne' _)
    have hzero : Tendsto (fun k : ℕ ↦ (L : ℝ) * ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (L : ℝ))).mul
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
        (fun _ ↦ norm_nonneg _) fun k ↦ by simpa [Real.norm_eq_abs] using hdiff k
  exact ⟨hG'_int, tendsto_nhds_unique hint_lim hval_lim⟩

/-- Vanishing global integral `∫ x, G' x = 0` for an a.e. derivative `G'` of a function `G`
Lipschitz on `[-R, R]` (`R ≥ 0`) with `G(-R) = G(R) = 0` and `G' = 0` outside `(-R, R]`. -/
theorem integral_eq_zero_of_lipschitzOnWith_Icc_ae_hasDerivAt {R : ℝ} (hR : 0 ≤ R)
    {L : ℝ≥0} {G G' : ℝ → ℝ} (hG : LipschitzOnWith L G (Set.Icc (-R) R))
    (hG_left : G (-R) = 0) (hG_right : G R = 0) (hG'_out : ∀ x ∉ Set.Ioc (-R) R, G' x = 0)
    (hd : ∀ᵐ x ∂volume, x ∈ Set.Ioo (-R) R → HasDerivAt G (G' x) x) :
    Integrable G' volume ∧ ∫ x : ℝ, G' x = 0 := by
  obtain ⟨hint_Ioc, hval_Ioc⟩ :=
    integral_Ioc_eq_sub_of_lipschitzOnWith_ae_hasDerivAt (by linarith) hG hd
  have h_ind : (Set.Ioc (-R) R).indicator G' = G' := funext fun x ↦ by
    by_cases hx : x ∈ Set.Ioc (-R) R
    · exact Set.indicator_of_mem hx G'
    · rw [Set.indicator_of_notMem hx, hG'_out x hx]
  refine ⟨h_ind ▸ hint_Ioc.integrable_indicator measurableSet_Ioc, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hG'_out, hval_Ioc, hG_left, hG_right,
    sub_self]

/-- Space-time almost-everywhere range `[a, b]` on `(0, +∞) × ℝ` lifted from slicewise almost-
everywhere bounds `ρ t x ∈ [a, b]` (`t > 0`) for any `IsNonlocalTrafficSolution`. -/
theorem IsNonlocalTrafficSolution.ae_mem_Icc_uncurry {ε a b : ℝ} {v ρ₀ : ℝ → ℝ}
    {ρ : ℝ → ℝ → ℝ} (hsol : IsNonlocalTrafficSolution ε v ρ₀ ρ)
    (hρ_range : ∀ t > 0, ∀ᵐ x ∂volume, ρ t x ∈ Set.Icc a b) :
    ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), ρ p.1 p.2 ∈ Set.Icc a b := by
  let μ_t : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hvol : volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) = μ_t.prod volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hρ_meas : AEStronglyMeasurable (Function.uncurry ρ) (μ_t.prod volume) :=
    hvol ▸ hsol.locallyIntegrableOn.aestronglyMeasurable
  let U : ℝ × ℝ → ℝ := hρ_meas.mk (Function.uncurry ρ)
  have hU_m : Measurable U := hρ_meas.stronglyMeasurable_mk.measurable
  have hU_ae : Function.uncurry ρ =ᵐ[μ_t.prod volume] U := hρ_meas.ae_eq_mk
  have hU_slice : ∀ᵐ t ∂μ_t, ∀ᵐ x ∂volume, U (t, x) ∈ Set.Icc a b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, Measure.ae_ae_of_ae_prod hU_ae]
      with t ht hslice
    filter_upwards [hρ_range t ht, hslice] with x hx heq
    exact heq ▸ hx
  rw [hvol]
  filter_upwards [hU_ae, (Measure.ae_prod_iff_ae_ae (hU_m measurableSet_Icc)).mpr hU_slice]
    with p hp_eq hp_mem
  change Function.uncurry ρ p ∈ Set.Icc a b
  rwa [hp_eq]

end LipschitzFTC

/-! ### Section 2: Scaled 1D Mollifiers and $L^1(\mathbb{R})$ Convolution Approximation -/

section Mollifier1D

private lemma integrable_conv_nonneg_and_integral_eq {g K : ℝ → ℝ} (hg : Integrable g volume)
    (hK : Integrable K volume) (hK_nn : ∀ z, 0 ≤ K z) :
    Integrable (fun p : ℝ × ℝ ↦ |g p.2| * K (p.1 - p.2)) (volume.prod volume) ∧
      Integrable (fun x : ℝ ↦ ∫ y : ℝ, |g y| * K (x - y)) volume ∧
      ∫ x : ℝ, (∫ y : ℝ, |g y| * K (x - y)) = (∫ z : ℝ, K z) * ∫ y : ℝ, |g y| := by
  have hqmp : QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.1 - p.2) (volume.prod volume) volume :=
    QuasiMeasurePreserving.prod_of_left (measurable_fst.sub measurable_snd).aemeasurable
      (Eventually.of_forall fun y ↦ (measurePreserving_sub_right volume y).quasiMeasurePreserving)
  have hm_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ |g p.2| * K (p.1 - p.2))
      (volume.prod volume) :=
    hg.abs.aestronglyMeasurable.comp_snd.mul
      (hK.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp)
  have hval_y : ∀ y : ℝ, ∫ x : ℝ, ‖|g y| * K (x - y)‖ = |g y| * ∫ z : ℝ, K z := fun y ↦ by
    rw [show (fun x : ℝ ↦ ‖|g y| * K (x - y)‖) = fun x ↦ |g y| * K (x - y) from funext fun _ ↦
        Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hK_nn _)),
      integral_const_mul, integral_sub_right_eq_self K y]
  have hprod : Integrable (fun p : ℝ × ℝ ↦ |g p.2| * K (p.1 - p.2)) (volume.prod volume) := by
    refine (integrable_prod_iff' hm_prod).mpr
      ⟨Eventually.of_forall fun y ↦ (hK.comp_sub_right y).const_mul |g y|, ?_⟩
    simp_rw [hval_y]; exact hg.abs.mul_const _
  have hint_x : Integrable (fun x : ℝ ↦ ∫ y : ℝ, |g y| * K (x - y)) volume :=
    hprod.integral_norm_prod_left.congr (Eventually.of_forall fun x ↦
      integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; exact Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hK_nn _))))
  refine ⟨hprod, hint_x, ?_⟩
  rw [integral_integral_swap hprod]
  calc ∫ y : ℝ, ∫ x : ℝ, |g y| * K (x - y)
      = ∫ y : ℝ, |g y| * ∫ z : ℝ, K z := integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [integral_const_mul, integral_sub_right_eq_self K y])
    _ = (∫ z : ℝ, K z) * ∫ y : ℝ, |g y| := by rw [integral_mul_const, mul_comm]

/-- Canonical non-negative smooth unit-mass 1D mollifier supported in `[-1, 1]`. -/
def unitMoll : ℝ → ℝ := (MeasureTheory.exists_unit_mollifier (E := ℝ) zero_lt_one).choose

/-- Smoothness $C^\infty$ of `unitMoll`. -/
theorem unitMoll_contDiff : ContDiff ℝ ∞ unitMoll :=
  (MeasureTheory.exists_unit_mollifier (E := ℝ) zero_lt_one).choose_spec.1
/-- Compact support of `unitMoll`. -/
theorem unitMoll_hasCompactSupport : HasCompactSupport unitMoll :=
  (MeasureTheory.exists_unit_mollifier (E := ℝ) zero_lt_one).choose_spec.2.1
/-- Non-negativity of `unitMoll`. -/
theorem unitMoll_nonneg (s : ℝ) : 0 ≤ unitMoll s :=
  (MeasureTheory.exists_unit_mollifier (E := ℝ) zero_lt_one).choose_spec.2.2.1 s
/-- Support containment `tsupport unitMoll ⊆ closedBall 0 1`. -/
theorem unitMoll_tsupport : tsupport unitMoll ⊆ Metric.closedBall 0 1 :=
  (MeasureTheory.exists_unit_mollifier (E := ℝ) zero_lt_one).choose_spec.2.2.2.1
/-- Unit-mass normalization `∫ s, unitMoll s = 1`. -/
theorem integral_unitMoll : ∫ s : ℝ, unitMoll s = 1 :=
  (MeasureTheory.exists_unit_mollifier (E := ℝ) zero_lt_one).choose_spec.2.2.2.2

/-- Scaled 1D mollifier `κ_δ(z) = δ⁻¹ * unitMoll(z / δ)`. -/
def scaledMoll (δ z : ℝ) : ℝ := δ⁻¹ * unitMoll (z / δ)
/-- Function-level definitional unfolding of `scaledMoll`. -/
theorem scaledMoll_def (δ : ℝ) : scaledMoll δ = fun z ↦ δ⁻¹ * unitMoll (z / δ) := rfl
@[simp, grind =]
theorem scaledMoll_apply (δ z : ℝ) : scaledMoll δ z = δ⁻¹ * unitMoll (z / δ) := rfl

/-- Spatial 1D mollification `(convMoll δ f)(x) = ∫ y, f(y) * scaledMoll δ (x - y)`. -/
def convMoll (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, f y * scaledMoll δ (x - y)
/-- Function-level definitional unfolding of `convMoll`. -/
theorem convMoll_def (δ : ℝ) (f : ℝ → ℝ) :
    convMoll δ f = fun x ↦ ∫ y : ℝ, f y * scaledMoll δ (x - y) := rfl
@[simp, grind =]
theorem convMoll_apply (δ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convMoll δ f x = ∫ y : ℝ, f y * scaledMoll δ (x - y) := rfl

private lemma convMoll_eq_convolution (δ : ℝ) (f : ℝ → ℝ) :
    convMoll δ f = f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] scaledMoll δ := rfl

/-- Smoothness $C^\infty$ of `scaledMoll δ`. -/
theorem contDiff_scaledMoll (δ : ℝ) : ContDiff ℝ ∞ (scaledMoll δ) :=
  contDiff_const.mul (unitMoll_contDiff.comp (contDiff_id.div_const δ))

/-- Non-negativity of `scaledMoll δ` for `δ > 0`. -/
theorem scaledMoll_nonneg {δ : ℝ} (hδ : 0 < δ) (z : ℝ) : 0 ≤ scaledMoll δ z :=
  mul_nonneg (inv_nonneg.mpr hδ.le) (unitMoll_nonneg _)

/-- Vanishing of `scaledMoll δ z` for `|z| > δ > 0`. -/
theorem scaledMoll_eq_zero_of_abs_gt {δ : ℝ} (hδ : 0 < δ) {z : ℝ} (hz : δ < |z|) :
    scaledMoll δ z = 0 := by
  have hnot : z / δ ∉ tsupport unitMoll := fun hm ↦ by
    have hb := unitMoll_tsupport hm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ] at hb
    exact hz.not_ge ((div_le_one hδ).mp hb)
  simp [scaledMoll_apply, eq_zero_of_notMem_tsupport hnot]

private lemma deriv_scaledMoll (δ z : ℝ) :
    deriv (scaledMoll δ) z = δ⁻¹ * δ⁻¹ * deriv unitMoll (z / δ) := by
  have h1 : ContDiff ℝ 1 unitMoll := unitMoll_contDiff.of_le (by simp)
  rw [scaledMoll_def]
  exact ((((h1.differentiable one_ne_zero (z / δ)).hasDerivAt.comp z
    ((hasDerivAt_id z).div_const δ)).const_mul δ⁻¹).congr_deriv (by ring)).deriv

/-- Vanishing of `deriv (scaledMoll δ) z` for `|z| > δ > 0`. -/
theorem deriv_scaledMoll_eq_zero_of_abs_gt {δ : ℝ} (hδ : 0 < δ) {z : ℝ} (hz : δ < |z|) :
    deriv (scaledMoll δ) z = 0 := by
  have hnot : z / δ ∉ tsupport unitMoll := fun hm ↦ by
    have hb := unitMoll_tsupport hm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hδ] at hb
    exact hz.not_ge ((div_le_one hδ).mp hb)
  rw [deriv_scaledMoll, deriv_eq_zero_of_notMem_tsupport hnot, mul_zero]

/-- Compact support of `scaledMoll δ` for `δ > 0`. -/
theorem hasCompactSupport_scaledMoll {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (scaledMoll δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -δ) (b := δ)) fun _ hz ↦
    abs_le.mp (le_of_not_gt fun hgt ↦ hz (scaledMoll_eq_zero_of_abs_gt hδ hgt))

/-- Integrability of `scaledMoll δ` on `ℝ` for `δ > 0`. -/
theorem integrable_scaledMoll {δ : ℝ} (hδ : 0 < δ) : Integrable (scaledMoll δ) volume :=
  (contDiff_scaledMoll δ).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_scaledMoll hδ)

private lemma integral_scaledMoll {δ : ℝ} (hδ : 0 < δ) : ∫ z : ℝ, scaledMoll δ z = 1 := by
  rw [scaledMoll_def, integral_const_mul, Measure.integral_comp_div unitMoll δ, abs_of_pos hδ,
    smul_eq_mul, integral_unitMoll, mul_one, inv_mul_cancel₀ hδ.ne']

/-- $C^1$ regularity and derivative convolution formula for `convMoll δ f` when `f` is locally
integrable and `δ > 0`. -/
theorem hasDerivAt_convMoll_of_locallyIntegrable {δ : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) :
    ContDiff ℝ 1 (convMoll δ f) ∧
      ∀ x : ℝ, HasDerivAt (convMoll δ f) (∫ y : ℝ, f y * deriv (scaledMoll δ) (x - y)) x := by
  rw [convMoll_eq_convolution]
  have hcs := hasCompactSupport_scaledMoll hδ
  have hcd := contDiff_scaledMoll δ
  exact ⟨(hcs.contDiff_convolution_right _ hf hcd).of_le (by simp),
    fun x ↦ hcs.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
      (hcd.of_le (by simp)) x⟩

/-- Range preservation `convMoll δ f x ∈ [a, b]` for any `δ > 0` and measurable `f` taking values
almost everywhere in `[a, b]`. -/
theorem convMoll_mem_Icc {δ a b : ℝ} (hδ : 0 < δ) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_mem : ∀ᵐ y ∂volume, f y ∈ Set.Icc a b)
    (x : ℝ) : convMoll δ f x ∈ Set.Icc a b := by
  have hκ_int : Integrable (fun y : ℝ ↦ scaledMoll δ (x - y)) volume :=
    (integrable_scaledMoll hδ).comp_sub_left x
  have hκ_one : ∫ y : ℝ, scaledMoll δ (x - y) = 1 := by
    rw [integral_sub_left_eq_self _ volume x, integral_scaledMoll hδ]
  have hf_int : Integrable (fun y : ℝ ↦ f y * scaledMoll δ (x - y)) volume := by
    refine (hκ_int.const_mul (max |a| |b|)).mono' (hf_meas.mul
      ((contDiff_scaledMoll δ).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable) ?_
    filter_upwards [hf_mem] with y hy
    have habs : |f y| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hy.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hy.2]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledMoll_nonneg hδ _)]
    exact mul_le_mul_of_nonneg_right habs (scaledMoll_nonneg hδ _)
  rw [convMoll_apply]
  refine ⟨?_, ?_⟩
  · have hle := integral_mono_ae (hκ_int.const_mul a) hf_int
      (hf_mem.mono fun _ hy ↦ mul_le_mul_of_nonneg_right hy.1 (scaledMoll_nonneg hδ _))
    rwa [integral_const_mul, hκ_one, mul_one] at hle
  · have hle := integral_mono_ae hf_int (hκ_int.const_mul b)
      (hf_mem.mono fun _ hy ↦ mul_le_mul_of_nonneg_right hy.2 (scaledMoll_nonneg hδ _))
    rwa [integral_const_mul, hκ_one, mul_one] at hle

private lemma integrable_convMoll_and_mass_le {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : Integrable g volume) :
    Integrable (convMoll δ g) volume ∧ ∫ x : ℝ, |convMoll δ g x| ≤ ∫ y : ℝ, |g y| := by
  obtain ⟨_, hint_abs, hmass⟩ := integrable_conv_nonneg_and_integral_eq hg
    (integrable_scaledMoll hδ) (scaledMoll_nonneg hδ)
  have hpt : ∀ x : ℝ, |convMoll δ g x| ≤ ∫ y : ℝ, |g y| * scaledMoll δ (x - y) := fun _ ↦
    (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledMoll_nonneg hδ _)]))
  have hint : Integrable (convMoll δ g) volume := hint_abs.mono'
    (hasDerivAt_convMoll_of_locallyIntegrable hδ
      hg.locallyIntegrable).1.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ hpt x)
  refine ⟨hint, (integral_mono hint.abs hint_abs hpt).trans_eq ?_⟩
  rw [hmass, integral_scaledMoll hδ, one_mul]

private lemma tendsto_convMoll_l1 {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun k : ℕ ↦ ∫ x : ℝ, |convMoll ((k + 1 : ℝ)⁻¹) f x - f x|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε₀ hε₀
  obtain ⟨g, hg_cs, hg_err, hg_cont, hg_int⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (div_pos hε₀ four_pos)
  obtain ⟨Rg, hRg⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := 2 * (max Rg 0 + 1) + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp
    (hg_cs.uniformContinuous_of_continuous hg_cont) ((ε₀ / 4) / M)
    (div_pos (div_pos hε₀ four_pos) hM_pos)
  obtain ⟨N, hN⟩ := exists_nat_gt δ₀⁻¹
  refine ⟨N, fun k hk ↦ ?_⟩
  let δ : ℝ := ((k + 1 : ℝ)⁻¹)
  have hδ : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hδ_lt : δ < δ₀ := by
    rw [inv_lt_comm₀ (by positivity) hδ₀_pos]
    exact hN.trans (by exact_mod_cast (by omega : N < k + 1))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  obtain ⟨hfg_conv_int, hfg_conv_bd⟩ := integrable_convMoll_and_mass_le hδ (hf.sub hg_int)
  obtain ⟨hf_conv_int, _⟩ := integrable_convMoll_and_mass_le hδ hf
  obtain ⟨hg_conv_int, _⟩ := integrable_convMoll_and_mass_le hδ hg_int
  have hcs := hasCompactSupport_scaledMoll hδ
  have hconv_sub : ∀ x : ℝ, convMoll δ (f - g) x = convMoll δ f x - convMoll δ g x := fun x ↦ by
    have hi_f : Integrable (fun y ↦ f y * scaledMoll δ (x - y)) volume :=
      hcs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf.locallyIntegrable
        (contDiff_scaledMoll δ).continuous x
    have hi_g : Integrable (fun y ↦ g y * scaledMoll δ (x - y)) volume :=
      hcs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hg_int.locallyIntegrable
        (contDiff_scaledMoll δ).continuous x
    simp only [convMoll_apply]
    rw [← integral_sub hi_f hi_g]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ sub_mul _ _ _)
  have hg_diff_lt : ∫ x : ℝ, |convMoll δ g x - g x| ≤ ε₀ / 4 := by
    let B_set := Set.Icc (-(max Rg 0 + 1)) (max Rg 0 + 1)
    have hout : ∀ x ∉ B_set, |convMoll δ g x - g x| = 0 := fun x hx ↦ by
      have hx_abs : max Rg 0 + 1 < |x| := not_le.mp fun hle ↦ hx (abs_le.mp hle)
      have hgx : g x = 0 := eq_zero_of_notMem_tsupport fun hm ↦ by
        have hb := hRg hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
        linarith [le_max_left Rg 0]
      have hconv0 : convMoll δ g x = 0 := by
        rw [convMoll_apply]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only [Pi.zero_apply]
        by_cases hz : δ < |x - y|
        · rw [scaledMoll_eq_zero_of_abs_gt hδ hz, mul_zero]
        · have hy0 : g y = 0 := eq_zero_of_notMem_tsupport fun hm ↦ by
            have hb := hRg hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
            linarith [not_lt.mp hz, abs_sub_abs_le_abs_sub x y, le_max_left Rg 0]
          rw [hy0, zero_mul]
      rw [hconv0, hgx, sub_self, abs_zero]
    have hpt_B : ∀ x : ℝ, |convMoll δ g x - g x| ≤ (ε₀ / 4) / M := fun x ↦ by
      have hκ_int : Integrable (fun y ↦ scaledMoll δ (x - y)) volume :=
        (integrable_scaledMoll hδ).comp_sub_left x
      have hκ_one : ∫ y : ℝ, scaledMoll δ (x - y) = 1 := by
        rw [integral_sub_left_eq_self _ volume x, integral_scaledMoll hδ]
      have hgy_int : Integrable (fun y ↦ g y * scaledMoll δ (x - y)) volume :=
        hcs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hg_int.locallyIntegrable
          (contDiff_scaledMoll δ).continuous x
      have hsub_eq : convMoll δ g x - g x =
          ∫ y : ℝ, (g y - g x) * scaledMoll δ (x - y) := by
        symm
        rw [show (fun y ↦ (g y - g x) * scaledMoll δ (x - y)) =
            fun y ↦ g y * scaledMoll δ (x - y) - g x * scaledMoll δ (x - y) from
              funext fun _ ↦ sub_mul _ _ _,
          integral_sub hgy_int (hκ_int.const_mul (g x)), integral_const_mul, hκ_one, mul_one]; rfl
      have hdiff_int : Integrable (fun y ↦ (g y - g x) * scaledMoll δ (x - y)) volume :=
        (hgy_int.sub (hκ_int.const_mul (g x))).congr
          (Eventually.of_forall fun _ ↦ (sub_mul _ _ _).symm)
      rw [hsub_eq]
      calc |∫ y : ℝ, (g y - g x) * scaledMoll δ (x - y)|
          ≤ ∫ y : ℝ, ‖(g y - g x) * scaledMoll δ (x - y)‖ :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ y : ℝ, ((ε₀ / 4) / M) * scaledMoll δ (x - y) := by
            refine integral_mono hdiff_int.norm (hκ_int.const_mul _) fun y ↦ ?_
            dsimp only
            by_cases hz : δ < |x - y|
            · rw [scaledMoll_eq_zero_of_abs_gt hδ hz, mul_zero, mul_zero, norm_zero]
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledMoll_nonneg hδ _)]
              have hd := hδ₀ (a := y) (b := x) (by
                rw [Real.dist_eq, abs_sub_comm]; exact (not_lt.mp hz).trans_lt hδ_lt)
              rw [Real.dist_eq] at hd
              exact mul_le_mul_of_nonneg_right hd.le (scaledMoll_nonneg hδ _)
        _ = (ε₀ / 4) / M := by rw [integral_const_mul, hκ_one, mul_one]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    calc ∫ x in B_set, |convMoll δ g x - g x|
        ≤ ∫ _ in B_set, (ε₀ / 4) / M :=
          setIntegral_mono_on (hg_conv_int.sub hg_int).abs.integrableOn
            (integrableOn_const (by simp [B_set])) measurableSet_Icc fun x _ ↦ hpt_B x
      _ = 2 * (max Rg 0 + 1) * ((ε₀ / 4) / M) := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith [le_max_right Rg 0]), smul_eq_mul]; ring
      _ ≤ M * ((ε₀ / 4) / M) := mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith)
          (div_nonneg (div_nonneg hε₀.le four_pos.le) hM_pos.le)
      _ = ε₀ / 4 := mul_div_cancel₀ _ hM_pos.ne'
  have htri : ∫ x : ℝ, |convMoll δ f x - f x| ≤
      (∫ x : ℝ, |convMoll δ (f - g) x|) + (∫ x : ℝ, |convMoll δ g x - g x|) +
        ∫ x : ℝ, |f x - g x| := by
    have hi1 : Integrable (fun x ↦ |convMoll δ (f - g) x|) volume := hfg_conv_int.abs
    have hi2 : Integrable (fun x ↦ |convMoll δ g x - g x|) volume := (hg_conv_int.sub hg_int).abs
    have hi3 : Integrable (fun x ↦ |f x - g x|) volume := (hf.sub hg_int).abs
    have hi12 : Integrable (fun x ↦ |convMoll δ (f - g) x| + |convMoll δ g x - g x|) volume :=
      hi1.add hi2
    have hle := integral_mono (hf_conv_int.sub hf).abs (hi12.add hi3) fun x ↦ by
      change |convMoll δ f x - f x| ≤
        (|convMoll δ (f - g) x| + |convMoll δ g x - g x|) + |f x - g x|
      have heq : convMoll δ f x - f x =
          convMoll δ (f - g) x + (convMoll δ g x - g x) + (g x - f x) := by
        rw [hconv_sub x]; ring
      rw [heq]
      have ht1 := abs_add_le (convMoll δ (f - g) x + (convMoll δ g x - g x)) (g x - f x)
      have ht2 := abs_add_le (convMoll δ (f - g) x) (convMoll δ g x - g x)
      rw [abs_sub_comm (g x) (f x)] at ht1
      linarith
    have hsum1 := integral_add hi12 hi3
    have hsum2 := integral_add hi1 hi2
    change ∫ x : ℝ, |convMoll δ f x - f x| ≤
      ∫ x : ℝ, ((|convMoll δ (f - g) x| + |convMoll δ g x - g x|) + |f x - g x|) at hle
    change ∫ x : ℝ, ((|convMoll δ (f - g) x| + |convMoll δ g x - g x|) + |f x - g x|) = _ at hsum1
    change ∫ x : ℝ, (|convMoll δ (f - g) x| + |convMoll δ g x - g x|) = _ at hsum2
    linarith
  have herr_abs : ∫ x : ℝ, |f x - g x| ≤ ε₀ / 4 := by simpa [Real.norm_eq_abs] using hg_err
  have hconv_err : ∫ x : ℝ, |convMoll δ (f - g) x| ≤ ε₀ / 4 :=
    hfg_conv_bd.trans herr_abs
  linarith

/-- Local $L^1([-R, R])$ convergence of `convMoll ((k + 1)⁻¹) f` to `f` for bounded measurable `f`.
-/
theorem tendsto_convMoll_setIntegral_l1 {R B : ℝ} {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bd : ∀ᵐ y ∂volume, |f y| ≤ B) :
    Tendsto (fun k : ℕ ↦ ∫ x in Set.Icc (-R) R, |convMoll ((k + 1 : ℝ)⁻¹) f x - f x|)
      atTop (𝓝 0) := by
  let S := Set.Icc (-(max R 0 + 2)) (max R 0 + 2)
  have hfS : IntegrableOn f S volume :=
    (integrableOn_const (C := max B 0) (by simp [S])).mono'
      (hf_meas.mono_measure Measure.restrict_le_self)
      ((ae_restrict_of_ae hf_bd).mono fun _ hy ↦
        (Real.norm_eq_abs _ ▸ hy).trans (le_max_left B 0))
  let g := S.indicator f
  have hg_int : Integrable g volume := hfS.integrable_indicator measurableSet_Icc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_convMoll_l1 hg_int)
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ ?_
  let δ : ℝ := ((k + 1 : ℝ)⁻¹)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have heq : EqOn (fun x ↦ |convMoll δ f x - f x|) (fun x ↦ |convMoll δ g x - g x|)
      (Set.Icc (-R) R) := fun x hx ↦ by
    have hx_abs : |x| ≤ max R 0 :=
      abs_le.mpr ⟨by linarith [hx.1, le_max_left R 0], hx.2.trans (le_max_left R 0)⟩
    have hxS : x ∈ S := abs_le.mp (by linarith)
    have hc_eq : convMoll δ f x = convMoll δ g x := by
      rw [convMoll_apply, convMoll_apply]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hz : δ < |x - y|
      · rw [scaledMoll_eq_zero_of_abs_gt hδ hz, mul_zero, mul_zero]
      · have hyS : y ∈ S := abs_le.mp (by
          linarith [not_lt.mp hz, abs_sub_abs_le_abs_sub y x, abs_sub_comm x y])
        dsimp only [g]; rw [Set.indicator_of_mem hyS]
    dsimp only [g]; rw [hc_eq, Set.indicator_of_mem hxS]
  rw [setIntegral_congr_fun measurableSet_Icc heq]
  exact setIntegral_le_integral ((integrable_convMoll_and_mass_le hδ hg_int).1.sub hg_int).abs
    (Eventually.of_forall fun _ ↦ abs_nonneg _)

end Mollifier1D

/-! ### Section 3: One-Dimensional Friedrichs Commutator Lemma -/

section FriedrichsCommutator

/-- One-dimensional Friedrichs commutator
`friedrichsComm a a' δ g x = ∫ (a y - a x) g y ∂ₓ κ_δ(x - y) dy - a'(x) (convMoll δ g x)`. -/
def friedrichsComm (a a' : ℝ → ℝ) (δ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ y : ℝ, (a y - a x) * g y * deriv (scaledMoll δ) (x - y)) - a' x * convMoll δ g x

/-- Function-level definitional unfolding of `friedrichsComm`. -/
theorem friedrichsComm_def (a a' : ℝ → ℝ) (δ : ℝ) (g : ℝ → ℝ) :
    friedrichsComm a a' δ g = fun x ↦
      (∫ y : ℝ, (a y - a x) * g y * deriv (scaledMoll δ) (x - y)) - a' x * convMoll δ g x := rfl

@[simp, grind =]
theorem friedrichsComm_apply (a a' : ℝ → ℝ) (δ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    friedrichsComm a a' δ g x =
      (∫ y : ℝ, (a y - a x) * g y * deriv (scaledMoll δ) (x - y)) - a' x * convMoll δ g x := rfl

private lemma abs_sub_lip_mul_le {La : ℝ≥0} {a : ℝ → ℝ} (ha : LipschitzWith La a) {δ x y : ℝ}
    (hz : |x - y| ≤ δ) : |a y - a x| ≤ (La : ℝ) * δ := by
  have hd := ha.dist_le_mul y x
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm y x] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left hz (NNReal.coe_nonneg La))

private lemma integrable_comm_integrand {a : ℝ → ℝ} {La : ℝ≥0} (ha : LipschitzWith La a)
    {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg : Integrable g volume) (x : ℝ) :
    Integrable (fun y ↦ (a y - a x) * g y * deriv (scaledMoll δ) (x - y)) volume := by
  have hκ1 : ContDiff ℝ 1 (scaledMoll δ) := (contDiff_scaledMoll δ).of_le (by simp)
  obtain ⟨M1, hM1⟩ := (hasCompactSupport_scaledMoll hδ).deriv.isCompact.exists_bound_of_continuousOn
    (hκ1.continuous_deriv le_rfl).continuousOn
  refine (hg.norm.mul_const ((La : ℝ) * δ * max M1 0)).mono'
    (((ha.continuous.sub continuous_const).aestronglyMeasurable.mul hg.aestronglyMeasurable).mul
      ((hκ1.continuous_deriv le_rfl).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  by_cases hz : δ < |x - y|
  · simp only [deriv_scaledMoll_eq_zero_of_abs_gt hδ hz, mul_zero, norm_zero]; positivity
  · have hdκ : ‖deriv (scaledMoll δ) (x - y)‖ ≤ max M1 0 := by
      by_cases hts : x - y ∈ tsupport (deriv (scaledMoll δ))
      · exact (hM1 _ hts).trans (le_max_left M1 0)
      · simp [eq_zero_of_notMem_tsupport hts, le_max_right M1 0]
    rw [norm_mul, norm_mul, Real.norm_eq_abs (a y - a x)]
    calc |a y - a x| * ‖g y‖ * ‖deriv (scaledMoll δ) (x - y)‖
        ≤ ((La : ℝ) * δ) * ‖g y‖ * max M1 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (abs_sub_lip_mul_le ha (not_lt.mp hz))
            (norm_nonneg _)) hdκ (norm_nonneg _) (by positivity)
      _ = ‖g y‖ * ((La : ℝ) * δ * max M1 0) := by ring

private lemma friedrichsComm_sub {a a' : ℝ → ℝ} {La : ℝ≥0} (ha : LipschitzWith La a)
    {δ : ℝ} (hδ : 0 < δ) {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁ volume)
    (hg₂ : Integrable g₂ volume) (x : ℝ) :
    friedrichsComm a a' δ (fun y ↦ g₁ y - g₂ y) x =
      friedrichsComm a a' δ g₁ x - friedrichsComm a a' δ g₂ x := by
  have hcs := hasCompactSupport_scaledMoll hδ
  have hi₁ : Integrable (fun y ↦ g₁ y * scaledMoll δ (x - y)) volume :=
    hcs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hg₁.locallyIntegrable
      (contDiff_scaledMoll δ).continuous x
  have hi₂ : Integrable (fun y ↦ g₂ y * scaledMoll δ (x - y)) volume :=
    hcs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hg₂.locallyIntegrable
      (contDiff_scaledMoll δ).continuous x
  have h1 : ∫ y : ℝ, (a y - a x) * (g₁ y - g₂ y) * deriv (scaledMoll δ) (x - y) =
      (∫ y : ℝ, (a y - a x) * g₁ y * deriv (scaledMoll δ) (x - y)) -
        ∫ y : ℝ, (a y - a x) * g₂ y * deriv (scaledMoll δ) (x - y) := by
    rw [← integral_sub (integrable_comm_integrand ha hδ hg₁ x)
      (integrable_comm_integrand ha hδ hg₂ x)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have h2 : ∫ y : ℝ, (g₁ y - g₂ y) * scaledMoll δ (x - y) =
      (∫ y : ℝ, g₁ y * scaledMoll δ (x - y)) - ∫ y : ℝ, g₂ y * scaledMoll δ (x - y) := by
    rw [← integral_sub hi₁ hi₂]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  simp only [friedrichsComm_apply, convMoll_apply]
  rw [h1, h2]; ring

private lemma integrable_friedrichsComm_and_le {a a' : ℝ → ℝ} {La : ℝ≥0} (ha : LipschitzWith La a)
    (ha'_meas : AEStronglyMeasurable a' volume) (ha'_bd : ∀ᵐ x ∂volume, |a' x| ≤ (La : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg : Integrable g volume) :
    Integrable (friedrichsComm a a' δ g) volume ∧
      ∫ x : ℝ, |friedrichsComm a a' δ g x| ≤
        (La : ℝ) * ((∫ s : ℝ, |deriv unitMoll s|) + 1) * ∫ y : ℝ, |g y| := by
  have hω1 : ContDiff ℝ 1 unitMoll := unitMoll_contDiff.of_le (by simp)
  obtain ⟨Mω, hMω⟩ := unitMoll_hasCompactSupport.deriv.isCompact.exists_bound_of_continuousOn
    (hω1.continuous_deriv le_rfl).continuousOn
  let K₁ : ℝ → ℝ := fun z ↦ (La : ℝ) * δ⁻¹ * |deriv unitMoll (z / δ)|
  have hK₁_nn : ∀ z, 0 ≤ K₁ z := fun _ ↦ by dsimp only [K₁]; positivity
  have hK₁_cont : Continuous K₁ := continuous_const.mul
    ((hω1.continuous_deriv le_rfl).abs.comp (continuous_id.div_const δ))
  have hK₁_int : Integrable K₁ volume :=
    (((hω1.continuous_deriv le_rfl).abs.integrable_of_hasCompactSupport
      unitMoll_hasCompactSupport.deriv.abs).comp_div hδ.ne').const_mul ((La : ℝ) * δ⁻¹)
  have hK₁_mass : ∫ z : ℝ, K₁ z = (La : ℝ) * ∫ s : ℝ, |deriv unitMoll s| := by
    let Gd : ℝ → ℝ := fun s ↦ |deriv unitMoll s|
    rw [show K₁ = fun z ↦ ((La : ℝ) * δ⁻¹) * Gd (z / δ) from rfl, integral_const_mul,
      Measure.integral_comp_div Gd δ, abs_of_pos hδ, smul_eq_mul]
    change (La : ℝ) * δ⁻¹ * (δ * ∫ s : ℝ, |deriv unitMoll s|) = _
    field_simp [hδ.ne']
  obtain ⟨_, hint_dom₁, hmass₁⟩ := integrable_conv_nonneg_and_integral_eq hg hK₁_int hK₁_nn
  let κ := scaledMoll δ
  have hκ1 : ContDiff ℝ 1 κ := (contDiff_scaledMoll δ).of_le (by simp)
  have hκ_cs := hasCompactSupport_scaledMoll hδ
  have hag_loc : LocallyIntegrable (fun y ↦ a y * g y) volume := fun x₀ ↦
    ⟨Set.Icc (x₀ - 1) (x₀ + 1), Icc_mem_nhds (by linarith) (by linarith), by
      obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ha.continuous.continuousOn (s := Set.Icc (x₀ - 1) (x₀ + 1))
      refine (hg.integrableOn.norm.const_mul (max Ma 0)).mono'
        (ha.continuous.aestronglyMeasurable.mul hg.integrableOn.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hMa y hy).trans (le_max_left Ma 0)) (norm_nonneg _)⟩
  let T₁ : ℝ → ℝ := fun x ↦ ∫ y : ℝ, (a y - a x) * g y * deriv κ (x - y)
  have hT₁_eq : T₁ = (fun x ↦ ((fun y ↦ a y * g y) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      deriv κ) x - a x * (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] deriv κ) x) := funext fun x ↦ by
    have hi₁ : Integrable (fun y ↦ (a y * g y) * deriv κ (x - y)) volume :=
      hκ_cs.deriv.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hag_loc
        (hκ1.continuous_deriv le_rfl) x
    have hi₂ : Integrable (fun y ↦ g y * deriv κ (x - y)) volume :=
      hκ_cs.deriv.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hg.locallyIntegrable
        (hκ1.continuous_deriv le_rfl) x
    dsimp only [T₁, MeasureTheory.convolution]
    change (∫ y : ℝ, (a y - a x) * g y * deriv κ (x - y)) =
      (∫ y : ℝ, (a y * g y) * deriv κ (x - y)) - a x * ∫ y : ℝ, g y * deriv κ (x - y)
    rw [← integral_const_mul, ← integral_sub hi₁ (hi₂.const_mul (a x))]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hT₁_cont : Continuous T₁ := by
    rw [hT₁_eq]
    exact (hκ_cs.deriv.continuous_convolution_right _ hag_loc (hκ1.continuous_deriv le_rfl)).sub
      (ha.continuous.mul (hκ_cs.deriv.continuous_convolution_right _ hg.locallyIntegrable
        (hκ1.continuous_deriv le_rfl)))
  have hT₁_pt : ∀ x : ℝ, |T₁ x| ≤ ∫ y : ℝ, |g y| * K₁ (x - y) := fun x ↦ by
    have hiy : Integrable (fun y : ℝ ↦ |g y| * K₁ (x - y)) volume :=
      (hg.abs.mul_const ((La : ℝ) * δ⁻¹ * max Mω 0)).mono'
        (hg.abs.aestronglyMeasurable.mul
          (hK₁_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y ↦ by
          rw [norm_mul, Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (hK₁_nn _)]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (abs_nonneg _)
          by_cases hts : (x - y) / δ ∈ tsupport (deriv unitMoll)
          · exact (Real.norm_eq_abs _ ▸ hMω _ hts).trans (le_max_left Mω 0)
          · simp [eq_zero_of_notMem_tsupport hts, le_max_right Mω 0])
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hiy
        (Eventually.of_forall fun y ↦ ?_))
    dsimp only
    by_cases hz : δ < |x - y|
    · rw [deriv_scaledMoll_eq_zero_of_abs_gt hδ hz, mul_zero, norm_zero]
      exact mul_nonneg (abs_nonneg _) (hK₁_nn _)
    · rw [Real.norm_eq_abs, deriv_scaledMoll, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hδ)]
      calc |a y - a x| * |g y| * (δ⁻¹ * δ⁻¹ * |deriv unitMoll ((x - y) / δ)|)
          ≤ ((La : ℝ) * δ) * |g y| * (δ⁻¹ * δ⁻¹ * |deriv unitMoll ((x - y) / δ)|) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (abs_sub_lip_mul_le ha (not_lt.mp hz)) (abs_nonneg _))
              (by positivity)
        _ = |g y| * K₁ (x - y) := by dsimp only [K₁]; field_simp [hδ.ne']
  have hT₁_int : Integrable T₁ volume := hint_dom₁.mono' hT₁_cont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ hT₁_pt x)
  obtain ⟨hconv_int, hconv_mass⟩ := integrable_convMoll_and_mass_le hδ hg
  have hT₂_int : Integrable (fun x ↦ a' x * convMoll δ g x) volume :=
    (hconv_int.norm.const_mul (La : ℝ)).mono' (ha'_meas.mul hconv_int.aestronglyMeasurable)
      (ha'_bd.mono fun _ hx ↦ by
        rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  have hcomm_int : Integrable (friedrichsComm a a' δ g) volume := hT₁_int.sub hT₂_int
  refine ⟨hcomm_int, ?_⟩
  calc ∫ x : ℝ, |friedrichsComm a a' δ g x|
      ≤ (∫ x : ℝ, |T₁ x|) + ∫ x : ℝ, |a' x * convMoll δ g x| :=
        (integral_mono hcomm_int.abs (hT₁_int.abs.add hT₂_int.abs) fun _ ↦ abs_sub _ _).trans_eq
          (integral_add hT₁_int.abs hT₂_int.abs)
    _ ≤ (∫ x : ℝ, ∫ y : ℝ, |g y| * K₁ (x - y)) + ∫ x : ℝ, (La : ℝ) * |convMoll δ g x| :=
        add_le_add (integral_mono hT₁_int.abs hint_dom₁ hT₁_pt)
          (integral_mono_ae hT₂_int.abs (hconv_int.abs.const_mul (La : ℝ))
            (ha'_bd.mono fun _ hx ↦ by
              dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)))
    _ ≤ (La : ℝ) * ((∫ s : ℝ, |deriv unitMoll s|) + 1) * ∫ y : ℝ, |g y| := by
        rw [hmass₁, hK₁_mass, integral_const_mul]
        linarith [mul_le_mul_of_nonneg_left hconv_mass (NNReal.coe_nonneg La)]

private lemma tendsto_integral_abs_friedrichsComm_contDiff {a a' : ℝ → ℝ} {La : ℝ≥0}
    (ha : LipschitzWith La a) (ha'_meas : AEStronglyMeasurable a' volume)
    (ha'_bd : ∀ᵐ x ∂volume, |a' x| ≤ (La : ℝ)) (ha_deriv : ∀ᵐ x ∂volume, HasDerivAt a (a' x) x)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hh_cs : HasCompactSupport h) :
    Tendsto (fun k : ℕ ↦ ∫ x : ℝ, |friedrichsComm a a' ((k + 1 : ℝ)⁻¹) h x|) atTop (𝓝 0) := by
  have hh_int : Integrable h volume := hh.continuous.integrable_of_hasCompactSupport hh_cs
  have hdh_int : Integrable (deriv h) volume :=
    (hh.continuous_deriv le_rfl).integrable_of_hasCompactSupport hh_cs.deriv
  have ha'h_int : Integrable (fun y ↦ a' y * h y) volume :=
    (hh_int.norm.const_mul (La : ℝ)).mono' (ha'_meas.mul hh_int.aestronglyMeasurable)
      (ha'_bd.mono fun _ hy ↦ by
        rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have hdecomp : ∀ {δ : ℝ}, 0 < δ → ∀ x : ℝ, friedrichsComm a a' δ h x =
      (convMoll δ (fun y ↦ a' y * h y) x - a' x * h x) + a' x * (h x - convMoll δ h x) +
        ∫ y : ℝ, (a y - a x) * deriv h y * scaledMoll δ (x - y) := fun {δ} hδ x ↦ by
    let κ := scaledMoll δ
    have hκ1 : ContDiff ℝ 1 κ := (contDiff_scaledMoll δ).of_le (by simp)
    have hκ_cs := hasCompactSupport_scaledMoll hδ
    let R₀ : ℝ := |x| + δ + 1
    have hout_κ : ∀ y ∉ Set.Ioo (-R₀) R₀, κ (x - y) = 0 ∧ deriv κ (x - y) = 0 := fun y hy ↦ by
      have hy_abs : R₀ ≤ |y| := le_of_not_gt fun hlt ↦ hy (abs_lt.mp hlt)
      have hgt : δ < |x - y| := by
        dsimp only [R₀] at hy_abs; linarith [abs_sub_abs_le_abs_sub y x, abs_sub_comm x y]
      exact ⟨scaledMoll_eq_zero_of_abs_gt hδ hgt, deriv_scaledMoll_eq_zero_of_abs_gt hδ hgt⟩
    let G : ℝ → ℝ := fun y ↦ ((a y - a x) * h y) * κ (x - y)
    let G' : ℝ → ℝ := fun y ↦
      (a' y * h y * κ (x - y) + (a y - a x) * deriv h y * κ (x - y)) -
        (a y - a x) * h y * deriv κ (x - y)
    have ha_sub_lip : LipschitzWith La (fun y ↦ a y - a x) :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by simpa [Real.dist_eq] using ha.dist_le_mul y₁ y₂
    obtain ⟨LG, hLG⟩ := exists_lipschitzOnWith_mul_of_isCompact isCompact_Icc
      (exists_lipschitzOnWith_mul_of_isCompact isCompact_Icc ⟨La, ha_sub_lip.lipschitzOnWith⟩
        (exists_lipschitzOnWith_of_contDiff hh (-R₀) R₀))
      (exists_lipschitzOnWith_of_contDiff (hκ1.comp (contDiff_const.sub contDiff_id)) (-R₀) R₀)
    obtain ⟨_, hG'_zero⟩ := integral_eq_zero_of_lipschitzOnWith_Icc_ae_hasDerivAt
      (G := G) (G' := G') (by dsimp only [R₀]; positivity) hLG
      (by dsimp only [G]; rw [(hout_κ (-R₀) (by simp)).1, mul_zero])
      (by dsimp only [G]; rw [(hout_κ R₀ (by simp)).1, mul_zero])
      (fun y hy ↦ by
        have hy' : y ∉ Set.Ioo (-R₀) R₀ := fun hm ↦ hy ⟨hm.1, hm.2.le⟩
        dsimp only [G']; rw [(hout_κ y hy').1, (hout_κ y hy').2]; ring)
      (ha_deriv.mono fun y hy _ ↦ by
        have hd1 := (hy.sub_const (a x)).fun_mul (hh.differentiable one_ne_zero y).hasDerivAt
        have hd2 := ((hκ1.differentiable one_ne_zero (x - y)).hasDerivAt.comp y
          ((hasDerivAt_const y x).fun_sub (hasDerivAt_id y))).congr_deriv (by
            change deriv κ (x - y) * (0 - 1) = -deriv κ (x - y); ring)
        change HasDerivAt (fun y ↦ ((a y - a x) * h y) * κ (x - y)) (G' y) y
        exact (hd1.fun_mul hd2).congr_deriv (by dsimp only [G', Function.comp_def]; ring))
    have hi_a'h : Integrable (fun y ↦ a' y * h y * κ (x - y)) volume :=
      hκ_cs.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) ha'h_int.locallyIntegrable
        hκ1.continuous x
    have hi_adh : Integrable (fun y ↦ (a y - a x) * deriv h y * κ (x - y)) volume :=
      (((ha.continuous.sub continuous_const).mul (hh.continuous_deriv le_rfl)).mul
        (hκ1.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (hκ_cs.comp_homeomorph (Homeomorph.subLeft x)).mul_left
    have hG'_sub : ∫ y : ℝ, G' y =
        (∫ y : ℝ, (a' y * h y * κ (x - y) + (a y - a x) * deriv h y * κ (x - y))) -
          ∫ y : ℝ, (a y - a x) * h y * deriv κ (x - y) :=
      integral_sub (hi_a'h.add hi_adh) (integrable_comm_integrand ha hδ hh_int x)
    rw [hG'_sub, integral_add hi_a'h hi_adh] at hG'_zero
    simp only [friedrichsComm_apply, convMoll_apply]
    change (∫ y : ℝ, (a y - a x) * h y * deriv κ (x - y)) - a' x * ∫ y : ℝ, h y * κ (x - y) =
      ((∫ y : ℝ, a' y * h y * κ (x - y)) - a' x * h x) +
        a' x * (h x - ∫ y : ℝ, h y * κ (x - y)) + ∫ y : ℝ, (a y - a x) * deriv h y * κ (x - y)
    linarith
  have hlim₃ : Tendsto (fun k : ℕ ↦ (La : ℝ) * ((k + 1 : ℝ)⁻¹) * ∫ y : ℝ, |deriv h y|)
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (La : ℝ))).mul
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))).mul_const _
  have hupper : Tendsto (fun k : ℕ ↦
      (∫ x : ℝ, |convMoll ((k + 1 : ℝ)⁻¹) (fun y ↦ a' y * h y) x - a' x * h x|) +
        (La : ℝ) * (∫ x : ℝ, |convMoll ((k + 1 : ℝ)⁻¹) h x - h x|) +
        (La : ℝ) * ((k + 1 : ℝ)⁻¹) * ∫ y : ℝ, |deriv h y|) atTop (𝓝 0) := by
    simpa using ((tendsto_convMoll_l1 ha'h_int).add
      ((tendsto_const_nhds (x := (La : ℝ))).mul (tendsto_convMoll_l1 hh_int))).add hlim₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ ?_
  let δ : ℝ := ((k + 1 : ℝ)⁻¹)
  have hδ : 0 < δ := by positivity
  have hcomm_int := (integrable_friedrichsComm_and_le ha ha'_meas ha'_bd hδ hh_int).1
  have hi₁ := ((integrable_convMoll_and_mass_le hδ ha'h_int).1.sub ha'h_int).abs
  have hi₂ := ((integrable_convMoll_and_mass_le hδ hh_int).1.sub hh_int).abs.const_mul (La : ℝ)
  obtain ⟨_, hi₃_dom, hmass₃⟩ := integrable_conv_nonneg_and_integral_eq hdh_int
    (integrable_scaledMoll hδ) (scaledMoll_nonneg hδ)
  have hi₃ := hi₃_dom.const_mul ((La : ℝ) * δ)
  have hle := integral_mono_ae hcomm_int.abs ((hi₁.add hi₂).add hi₃) (ha'_bd.mono fun x hx ↦ by
    dsimp only
    rw [hdecomp hδ x]
    have h_mid : |a' x * (h x - convMoll δ h x)| ≤ (La : ℝ) * |convMoll δ h x - h x| := by
      rw [abs_mul, abs_sub_comm (h x)]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    have h_rem : |∫ y : ℝ, (a y - a x) * deriv h y * scaledMoll δ (x - y)| ≤
        (La : ℝ) * δ * ∫ y : ℝ, |deriv h y| * scaledMoll δ (x - y) := by
      have hiy : Integrable (fun y ↦ (La : ℝ) * δ * (|deriv h y| * scaledMoll δ (x - y))) volume :=
        (((hh.continuous_deriv le_rfl).abs.mul ((contDiff_scaledMoll δ).continuous.comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          ((hasCompactSupport_scaledMoll hδ).comp_homeomorph
            (Homeomorph.subLeft x)).mul_left).const_mul ((La : ℝ) * δ)
      rw [← integral_const_mul]
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hiy
          (Eventually.of_forall fun y ↦ ?_))
      dsimp only
      by_cases hz : δ < |x - y|
      · rw [scaledMoll_eq_zero_of_abs_gt hδ hz, mul_zero, mul_zero, mul_zero, norm_zero]
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (scaledMoll_nonneg hδ _)]
        calc |a y - a x| * |deriv h y| * scaledMoll δ (x - y)
            ≤ ((La : ℝ) * δ) * |deriv h y| * scaledMoll δ (x - y) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (abs_sub_lip_mul_le ha (not_lt.mp hz)) (abs_nonneg _))
                (scaledMoll_nonneg hδ _)
          _ = (La : ℝ) * δ * (|deriv h y| * scaledMoll δ (x - y)) := by ring
    have htri₁ := abs_add_le
      ((convMoll δ (fun y ↦ a' y * h y) x - a' x * h x) + a' x * (h x - convMoll δ h x))
      (∫ y : ℝ, (a y - a x) * deriv h y * scaledMoll δ (x - y))
    have htri₂ := abs_add_le
      (convMoll δ (fun y ↦ a' y * h y) x - a' x * h x) (a' x * (h x - convMoll δ h x))
    change |convMoll δ (fun y ↦ a' y * h y) x - a' x * h x + a' x * (h x - convMoll δ h x) +
        ∫ y : ℝ, (a y - a x) * deriv h y * scaledMoll δ (x - y)| ≤
      |convMoll δ (fun y ↦ a' y * h y) x - a' x * h x| +
        (La : ℝ) * |convMoll δ h x - h x| +
        (La : ℝ) * δ * ∫ y : ℝ, |deriv h y| * scaledMoll δ (x - y)
    linarith)
  have h2_eq : ∫ x : ℝ, (La : ℝ) * |(convMoll δ h - h) x| =
      (La : ℝ) * ∫ x : ℝ, |convMoll δ h x - h x| := integral_const_mul _ _
  have h3_eq : ∫ x : ℝ, (La : ℝ) * δ * ∫ y : ℝ, |deriv h y| * scaledMoll δ (x - y) =
      (La : ℝ) * δ * ∫ y : ℝ, |deriv h y| := by
    rw [integral_const_mul, hmass₃, integral_scaledMoll hδ, one_mul]
  have hadd12 : (∫ x : ℝ, (|convMoll δ (fun y ↦ a' y * h y) x - a' x * h x| +
      (La : ℝ) * |convMoll δ h x - h x|)) =
      (∫ x : ℝ, |convMoll δ (fun y ↦ a' y * h y) x - a' x * h x|) +
        (La : ℝ) * ∫ x : ℝ, |convMoll δ h x - h x| := by
    have h_int := integral_add hi₁ hi₂
    change (∫ x : ℝ, (|convMoll δ (fun y ↦ a' y * h y) x - a' x * h x| +
        (La : ℝ) * |convMoll δ h x - h x|)) = _ at h_int
    rw [h_int, h2_eq]; rfl
  have hadd123 := integral_add (hi₁.add hi₂) hi₃
  change (∫ x : ℝ, (|convMoll δ (fun y ↦ a' y * h y) x - a' x * h x| +
      (La : ℝ) * |convMoll δ h x - h x| +
      (La : ℝ) * δ * ∫ y : ℝ, |deriv h y| * scaledMoll δ (x - y))) =
      (∫ x : ℝ, (|convMoll δ (fun y ↦ a' y * h y) x - a' x * h x| +
        (La : ℝ) * |convMoll δ h x - h x|)) +
        ∫ x : ℝ, (La : ℝ) * δ * ∫ y : ℝ, |deriv h y| * scaledMoll δ (x - y) at hadd123
  rw [hadd12, h3_eq] at hadd123
  exact hle.trans_eq hadd123

/-- Uniform local $L^1([-R, R])$ bound and vanishing $L^1([-R, R])$ limit of the 1D Friedrichs
commutator `friedrichsComm a a' δ f` for any Lipschitz coefficient `a` with a.e. derivative `a'`
and bounded measurable `f`. -/
theorem tendsto_setIntegral_abs_friedrichsComm {a a' : ℝ → ℝ} {La : ℝ≥0}
    (ha : LipschitzWith La a) (ha'_meas : AEStronglyMeasurable a' volume)
    (ha'_bd : ∀ᵐ x ∂volume, |a' x| ≤ (La : ℝ)) (ha_deriv : ∀ᵐ x ∂volume, HasDerivAt a (a' x) x)
    {R B : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bd : ∀ᵐ y ∂volume, |f y| ≤ B) :
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      IntegrableOn (friedrichsComm a a' δ f) (Set.Icc (-R) R) volume ∧
        ∫ x in Set.Icc (-R) R, |friedrichsComm a a' δ f x| ≤
          (La : ℝ) * ((∫ s : ℝ, |deriv unitMoll s|) + 1) * (max B 0 * (2 * (R + 2)))) ∧
      Tendsto (fun k : ℕ ↦
        ∫ x in Set.Icc (-R) R, |friedrichsComm a a' ((k + 1 : ℝ)⁻¹) f x|) atTop (𝓝 0) := by
  let S : Set ℝ := Set.Icc (-(R + 2)) (R + 2)
  have hfS : IntegrableOn f S volume :=
    (integrableOn_const (C := max B 0) (by simp [S])).mono'
      (hf_meas.mono_measure Measure.restrict_le_self)
      ((ae_restrict_of_ae hf_bd).mono fun _ hy ↦
        (Real.norm_eq_abs _ ▸ hy).trans (le_max_left B 0))
  let g : ℝ → ℝ := S.indicator f
  have hg_int : Integrable g volume := hfS.integrable_indicator measurableSet_Icc
  have hg_l1 : ∫ y : ℝ, |g y| ≤ max B 0 * (2 * (R + 2)) := by
    rw [show (fun y ↦ |g y|) = S.indicator (fun y ↦ |f y|) from funext fun y ↦ by
        by_cases hy : y ∈ S <;> simp [g, hy],
      integral_indicator measurableSet_Icc]
    calc ∫ y in S, |f y|
        ≤ ∫ _ in S, max B 0 := integral_mono_ae hfS.abs (integrableOn_const (by simp [S]))
            (by rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
                exact hf_bd.mono fun _ hy _ ↦ hy.trans (le_max_left B 0))
      _ = max B 0 * (2 * (R + 2)) := by
            rw [setIntegral_const, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
  have heq_Icc : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      EqOn (friedrichsComm a a' δ f) (friedrichsComm a a' δ g) (Set.Icc (-R) R) :=
    fun {δ} hδ hδ1 x hx ↦ by
      have h1 : convMoll δ f x = convMoll δ g x := by
        rw [convMoll_apply, convMoll_apply]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        by_cases hz : δ < |x - y|
        · rw [scaledMoll_eq_zero_of_abs_gt hδ hz, mul_zero, mul_zero]
        · have hyS : y ∈ S := abs_le.mp (by
            linarith [abs_le.mpr hx, not_lt.mp hz, abs_sub_abs_le_abs_sub y x, abs_sub_comm x y])
          dsimp only [g]; rw [Set.indicator_of_mem hyS]
      have h2 : (∫ y : ℝ, (a y - a x) * f y * deriv (scaledMoll δ) (x - y)) =
          ∫ y : ℝ, (a y - a x) * g y * deriv (scaledMoll δ) (x - y) :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only
          by_cases hz : δ < |x - y|
          · simp [deriv_scaledMoll_eq_zero_of_abs_gt hδ hz]
          · have hyS : y ∈ S := abs_le.mp (by
              linarith [abs_le.mpr hx, not_lt.mp hz, abs_sub_abs_le_abs_sub y x, abs_sub_comm x y])
            dsimp only [g]; rw [Set.indicator_of_mem hyS])
      simp only [friedrichsComm_apply, h1, h2]
  have hC_nn : 0 ≤ (La : ℝ) * ((∫ s : ℝ, |deriv unitMoll s|) + 1) :=
    mul_nonneg (NNReal.coe_nonneg La)
      (add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) zero_le_one)
  refine ⟨fun {δ} hδ hδ1 ↦ ?_, ?_⟩
  · obtain ⟨hcomm_int, hcomm_bd⟩ := integrable_friedrichsComm_and_le ha ha'_meas ha'_bd hδ hg_int
    refine ⟨hcomm_int.integrableOn.congr_fun (heq_Icc hδ hδ1).symm measurableSet_Icc, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Icc fun _ hx ↦ congrArg abs (heq_Icc hδ hδ1 hx)]
    exact (setIntegral_le_integral hcomm_int.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans
      (hcomm_bd.trans (mul_le_mul_of_nonneg_left hg_l1 hC_nn))
  · have hg_global : Tendsto
        (fun k : ℕ ↦ ∫ x : ℝ, |friedrichsComm a a' ((k + 1 : ℝ)⁻¹) g x|) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε₀ hε₀
      let C₀ : ℝ := (La : ℝ) * ((∫ s : ℝ, |deriv unitMoll s|) + 1) + 1
      have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; linarith
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp (tendsto_convMoll_l1 hg_int)
        ((ε₀ / 2) / C₀) (div_pos (half_pos hε₀) hC₀_pos)
      let hm_fn : ℝ → ℝ := convMoll ((m + 1 : ℝ)⁻¹) g
      have hδm : 0 < ((m + 1 : ℝ)⁻¹) := by positivity
      have hhm_cd : ContDiff ℝ 1 hm_fn :=
        (hasDerivAt_convMoll_of_locallyIntegrable hδm hg_int.locallyIntegrable).1
      have hg_cs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
        isCompact_Icc fun _ hy ↦ by_contra fun hnot ↦ hy (Set.indicator_of_notMem hnot f)
      have hhm_cs : HasCompactSupport hm_fn := by
        rw [show hm_fn = convMoll ((m + 1 : ℝ)⁻¹) g from rfl, convMoll_eq_convolution]
        exact hg_cs.convolution _ (hasCompactSupport_scaledMoll hδm)
      have hhm_int : Integrable hm_fn volume :=
        hhm_cd.continuous.integrable_of_hasCompactSupport hhm_cs
      have hgm_err : ∫ y : ℝ, |g y - hm_fn y| < (ε₀ / 2) / C₀ := by
        have hd := hm m le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hd
        simpa [hm_fn, abs_sub_comm] using hd
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
        (tendsto_integral_abs_friedrichsComm_contDiff ha ha'_meas ha'_bd ha_deriv hhm_cd hhm_cs)
        (ε₀ / 2) (half_pos hε₀)
      refine ⟨N, fun k hk ↦ ?_⟩
      let δk : ℝ := ((k + 1 : ℝ)⁻¹)
      have hδk : 0 < δk := by positivity
      obtain ⟨hci_diff, hbd_diff⟩ :=
        integrable_friedrichsComm_and_le ha ha'_meas ha'_bd hδk (hg_int.sub hhm_int)
      obtain ⟨hci_hm, _⟩ := integrable_friedrichsComm_and_le ha ha'_meas ha'_bd hδk hhm_int
      obtain ⟨hci_g, _⟩ := integrable_friedrichsComm_and_le ha ha'_meas ha'_bd hδk hg_int
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
      have htri : ∫ x : ℝ, |friedrichsComm a a' δk g x| ≤
          (∫ x : ℝ, |friedrichsComm a a' δk (fun y ↦ g y - hm_fn y) x|) +
            ∫ x : ℝ, |friedrichsComm a a' δk hm_fn x| := by
        rw [show (fun x ↦ |friedrichsComm a a' δk (fun y ↦ g y - hm_fn y) x|) =
            fun x ↦ |friedrichsComm a a' δk (g - hm_fn) x| from rfl,
          ← integral_add hci_diff.abs hci_hm.abs]
        refine integral_mono hci_g.abs (hci_diff.abs.add hci_hm.abs) fun x ↦ ?_
        have hsub := friedrichsComm_sub (a' := a') ha hδk hg_int hhm_int x
        have heq : friedrichsComm a a' δk g x =
            friedrichsComm a a' δk (fun y ↦ g y - hm_fn y) x + friedrichsComm a a' δk hm_fn x := by
          linarith
        change |friedrichsComm a a' δk g x| ≤
          |friedrichsComm a a' δk (g - hm_fn) x| + |friedrichsComm a a' δk hm_fn x|
        rw [heq]; exact abs_add_le _ _
      have hterm₁ : ∫ x : ℝ, |friedrichsComm a a' δk (fun y ↦ g y - hm_fn y) x| < ε₀ / 2 := by
        have hle1 : (La : ℝ) * ((∫ s : ℝ, |deriv unitMoll s|) + 1) * ∫ y : ℝ, |g y - hm_fn y| ≤
            C₀ * ∫ y : ℝ, |g y - hm_fn y| :=
          mul_le_mul_of_nonneg_right (by dsimp only [C₀]; linarith)
            (integral_nonneg fun _ ↦ abs_nonneg _)
        exact (hbd_diff.trans hle1).trans_lt
          ((mul_lt_mul_of_pos_left hgm_err hC₀_pos).trans_eq (mul_div_cancel₀ _ hC₀_pos.ne'))
      have hterm₂ : ∫ x : ℝ, |friedrichsComm a a' δk hm_fn x| < ε₀ / 2 := by
        have hd := hN k hk
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hd
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg_global
      (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun k ↦ ?_
    have hδk : 0 < ((k + 1 : ℝ)⁻¹) := by positivity
    have hδk1 : ((k + 1 : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [setIntegral_congr_fun measurableSet_Icc fun _ hx ↦ congrArg abs (heq_Icc hδk hδk1 hx)]
    exact setIntegral_le_integral
      (integrable_friedrichsComm_and_le ha ha'_meas ha'_bd hδk hg_int).1.abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _)

end FriedrichsCommutator

end Papers.arxiv_2011_05430
