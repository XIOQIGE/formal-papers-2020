module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tito Alexandro Medina Tejeda,
   "Extendibility and boundedness of invariants on singularities of wavefronts",
   arXiv:2011.09511v2, https://arxiv.org/abs/2011.09511. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09511.RankOneCurvature

/-!
# Parallel Smoothability at Rank-1 Singularities

Completes Section 4 of T. A. Medina-Tejeda, *Extendibility and boundedness of invariants on
singularities of wavefronts* (`arXiv:2011.09511v2`):

* **Theorem 4.3 (`\label{pa1}`)**: Six-way equivalence for parallel smoothability at a rank-1
  singularity with `K_Ω(p) ≠ 0` (`H_Ω(p) < 0` and `H_Ω(p) > 0`).
* **Theorem 4.4 (`\label{pa2}`)**: Four-way equivalence for parallel smoothability at a rank-1
  singularity with `K_Ω(p) = 0` (`H_Ω(p) < 0` and `H_Ω(p) > 0`).
* **Corollaries 4.2–4.4 (`\label{app}`)**: Parallel smoothability at rank 1 iff `λ_Ω` does not
  change sign near `p`; parallelly smoothable rank-1 singularities are degenerate; isolated
  rank-1 singularities are parallelly smoothable.
* **Theorem 4.5 (`\label{ka}`)**: One of the classical principal curvatures `κ₋, κ₊` admits a
  `C^∞` extension near a rank-1 singularity `p` if and only if `(x, w)` is parallelly smoothable
  at `p`.

## Main declarations

* `Papers.arxiv_2011_09511.parallelSmoothable_rankOne_relCurv_ne_zero_neg`,
  `Papers.arxiv_2011_09511.parallelSmoothable_rankOne_relCurv_ne_zero_pos`,
  `Papers.arxiv_2011_09511.parallelSmoothable_rankOne_relCurv_eq_zero_neg`,
  `Papers.arxiv_2011_09511.parallelSmoothable_rankOne_relCurv_eq_zero_pos`.
* `Papers.arxiv_2011_09511.isParallellySmoothableAt_rankOne_iff_doesNotChangeSignOn`,
  `Papers.arxiv_2011_09511.not_isNonDegenerateSingularity_of_isParallellySmoothableAt_rankOne`,
  `Papers.arxiv_2011_09511.isParallellySmoothableAt_of_isolated_rankOne`.
* `Papers.arxiv_2011_09511.classicalPrincipalCurv1`,
  `Papers.arxiv_2011_09511.classicalPrincipalCurv2`,
  `exists_smooth_extension_classicalPrincipalCurv_iff_isParallellySmoothableAt` (Theorem 4.5).
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductGeometry Matrix Metric Set Topology WaveFront WithLp
open scoped ContDiff Matrix RealInnerProductSpace

namespace Papers.arxiv_2011_09511

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Parallel Smoothability at Rank 1 with `K_Ω(p) ≠ 0` (Theorem 4.3) -/

private lemma relCurv_mul_sub_roots_eq {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U) (t : ℝ)
    (hKne : tmbRelCurv w q ≠ 0) :
    tmbRelCurv w q *
      (t - tmbRelPrincipalCurv1 x w q / tmbRelCurv w q) *
      (t - tmbRelPrincipalCurv2 x w q / tmbRelCurv w q) =
      tmbDensity x w q - 2 * t * tmbRelMeanCurv x w q + t ^ 2 * tmbRelCurv w q := by
  have hsum : tmbRelPrincipalCurv1 x w q + tmbRelPrincipalCurv2 x w q =
      2 * tmbRelMeanCurv x w q := by rw [tmbRelPrincipalCurv1_def, tmbRelPrincipalCurv2_def]; ring
  have hprod := tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 hw hq
  calc tmbRelCurv w q * (t - tmbRelPrincipalCurv1 x w q / tmbRelCurv w q) *
        (t - tmbRelPrincipalCurv2 x w q / tmbRelCurv w q)
      = (tmbRelCurv w q * t - tmbRelPrincipalCurv1 x w q) *
          (tmbRelCurv w q * t - tmbRelPrincipalCurv2 x w q) / tmbRelCurv w q := by
        field_simp [hKne]
    _ = ((tmbRelCurv w q) ^ 2 * t ^ 2 -
          tmbRelCurv w q * t * (tmbRelPrincipalCurv1 x w q + tmbRelPrincipalCurv2 x w q) +
          tmbRelPrincipalCurv1 x w q * tmbRelPrincipalCurv2 x w q) / tmbRelCurv w q := by ring
    _ = (tmbRelCurv w q * (tmbDensity x w q - 2 * t * tmbRelMeanCurv x w q +
          t ^ 2 * tmbRelCurv w q)) / tmbRelCurv w q := by rw [hsum, hprod]; ring
    _ = tmbDensity x w q - 2 * t * tmbRelMeanCurv x w q + t ^ 2 * tmbRelCurv w q :=
        mul_div_cancel_left₀ _ hKne

private lemma doesNotChangeSignOn_tmbDensity_of_isParallellySmoothableAt
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) {p : ℝ²}
    (hsmooth : IsParallellySmoothableAt x w U p) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbDensity x w) V := by
  obtain ⟨ε, hε, V₀, hV₀, hpV₀, hV₀U, hor⟩ := hsmooth
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hV₀ p hpV₀
  let B := Metric.ball p r
  let P : ℝ² × ℝ → ℝ := fun z ↦
    tmbDensity x w z.1 - 2 * z.2 * tmbRelMeanCurv x w z.1 + z.2 ^ 2 * tmbRelCurv w z.1
  have hP_cont : ContinuousOn P (B ×ˢ univ) := by
    have hlam : ContinuousOn (fun z : ℝ² × ℝ ↦ tmbDensity x w z.1) (B ×ˢ univ) :=
      (hw.contDiffOn_tmbDensity.continuousOn.mono (hr_sub.trans hV₀U)).comp
        continuousOn_fst fun z hz ↦ hz.1
    have hH : ContinuousOn (fun z : ℝ² × ℝ ↦ tmbRelMeanCurv x w z.1) (B ×ˢ univ) :=
      (hw.contDiffOn_tmbRelMeanCurv.continuousOn.mono (hr_sub.trans hV₀U)).comp
        continuousOn_fst fun z hz ↦ hz.1
    have hK : ContinuousOn (fun z : ℝ² × ℝ ↦ tmbRelCurv w z.1) (B ×ˢ univ) :=
      (hw.contDiffOn_tmbRelCurv.continuousOn.mono (hr_sub.trans hV₀U)).comp
        continuousOn_fst fun z hz ↦ hz.1
    exact (hlam.sub ((continuousOn_const.mul continuousOn_snd).mul hH)).add
      ((continuousOn_snd.pow 2).mul hK)
  have hconst_sign {I : Set ℝ} (hI_conn : IsPreconnected I)
      (hP_ne : ∀ q ∈ B, ∀ l ∈ I, P (q, l) ≠ 0) :
      (∀ q ∈ B, ∀ l ∈ I, 0 < P (q, l)) ∨ (∀ q ∈ B, ∀ l ∈ I, P (q, l) < 0) := by
    have himg := (((convex_ball p r).isPreconnected.prod hI_conn).image P
      (hP_cont.mono (prod_mono_right (subset_univ I)))).ordConnected
    by_cases hpos : ∀ q ∈ B, ∀ l ∈ I, 0 < P (q, l)
    · exact Or.inl hpos
    · push Not at hpos; obtain ⟨q₁, hq₁, l₁, hl₁, hle₁⟩ := hpos
      have hlt₁ := lt_of_le_of_ne hle₁ (hP_ne q₁ hq₁ l₁ hl₁)
      refine Or.inr fun q₂ hq₂ l₂ hl₂ ↦ ?_; by_contra hge₂; push Not at hge₂
      obtain ⟨⟨q₀, l₀⟩, ⟨hq₀, hl₀⟩, hP0⟩ :=
        himg.out ⟨(q₁, l₁), ⟨hq₁, hl₁⟩, rfl⟩ ⟨(q₂, l₂), ⟨hq₂, hl₂⟩, rfl⟩ ⟨hlt₁.le, hge₂⟩
      exact hP_ne q₀ hq₀ l₀ hl₀ hP0
  refine ⟨B, hr_sub.trans hV₀U, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  rcases hor with hpos_I | hneg_I
  · have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
    have ht (q : ℝ²) : Tendsto (fun l ↦ P (q, l)) (𝓝[>] (0 : ℝ)) (𝓝 (tmbDensity x w q)) := by
      simpa [P] using
        ((show Continuous fun l ↦ P (q, l) by dsimp [P]; fun_prop).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rcases hconst_sign (convex_Ioo 0 ε).isPreconnected (fun q hq l hl ↦
        (injective_fderiv_parallelSurface_iff hw l (hV₀U (hr_sub hq))).mp
          (hpos_I q (hr_sub hq) l hl)) with hgt | hlt
    · exact Or.inl fun q hq ↦ ge_of_tendsto (ht q) (by
        filter_upwards [Ioo_mem_nhdsGT hε] with l hl; exact (hgt q hq l hl).le)
    · exact Or.inr fun q hq ↦ le_of_tendsto (ht q) (by
        filter_upwards [Ioo_mem_nhdsGT hε] with l hl; exact (hlt q hq l hl).le)
  · have : NeBot (𝓝[<] (0 : ℝ)) := nhdsLT_neBot 0
    have ht (q : ℝ²) : Tendsto (fun l ↦ P (q, l)) (𝓝[<] (0 : ℝ)) (𝓝 (tmbDensity x w q)) := by
      simpa [P] using
        ((show Continuous fun l ↦ P (q, l) by dsimp [P]; fun_prop).continuousAt
          (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    rcases hconst_sign (convex_Ioo (-ε) 0).isPreconnected (fun q hq l hl ↦
        (injective_fderiv_parallelSurface_iff hw l (hV₀U (hr_sub hq))).mp
          (hneg_I q (hr_sub hq) l hl)) with hgt | hlt
    · exact Or.inl fun q hq ↦ ge_of_tendsto (ht q) (by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hε)] with l hl; exact (hgt q hq l hl).le)
    · exact Or.inr fun q hq ↦ le_of_tendsto (ht q) (by
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hε)] with l hl; exact (hlt q hq l hl).le)

private lemma tendsto_div_atTop_or_atBot_of_doesNotChangeSignOn
    {x : ℝ² → ℝ³} {U : Set ℝ²} {f g : ℝ² → ℝ} {p : ℝ²}
    (hf : ContinuousAt f p) (hfp : f p ≠ 0)
    (hg : ContinuousAt g p) (hgp : g p = 0)
    (hg_ne : ∀ᶠ q in 𝓝[U \ singularSet x] p, g q ≠ 0)
    (hsign : ∃ V, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn g V) :
    Tendsto (fun q ↦ f q / g q) (𝓝[U \ singularSet x] p) atBot ∨
      Tendsto (fun q ↦ f q / g q) (𝓝[U \ singularSet x] p) atTop := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hg_ne
  obtain ⟨r, hr, hr_ne⟩ := hg_ne
  let U' := U ∩ Metric.ball p r
  have hnhds_eq : 𝓝[U' \ singularSet x] p = 𝓝[U \ singularSet x] p := by
    have hsub : U' \ singularSet x = (U \ singularSet x) ∩ Metric.ball p r := by
      ext q; simp [U', and_comm, and_assoc]
    rw [hsub, nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Metric.ball_mem_nhds p hr))]
  have hg_ne' : ∀ q ∈ U' \ singularSet x, g q ≠ 0 :=
    fun q hq ↦ hr_ne hq.1.2 ⟨hq.1.1, hq.2⟩
  have habs : Tendsto (fun q ↦ |f q / g q|) (𝓝[U \ singularSet x] p) atTop := by
    rw [← hnhds_eq]; exact tendsto_abs_div_atTop_of_ne_zero hf hfp hg hgp hg_ne'
  obtain ⟨V, hV, hpV, hsg⟩ := hsign
  have hV_nhds : ∀ᶠ q in 𝓝[U \ singularSet x] p, q ∈ V := nhdsWithin_le_nhds (hV.mem_nhds hpV)
  have hg_ne_ev : ∀ᶠ q in 𝓝[U \ singularSet x] p, g q ≠ 0 := by
    rw [← hnhds_eq]; filter_upwards [self_mem_nhdsWithin] with q hq; exact hg_ne' q hq
  rcases lt_or_gt_of_ne hfp with hf_neg | hf_pos
  · have hf_ev : ∀ᶠ q in 𝓝[U \ singularSet x] p, f q < 0 :=
      nhdsWithin_le_nhds (hf.eventually (gt_mem_nhds hf_neg))
    rcases hsg with hg_nonneg | hg_nonpos
    · refine Or.inl (tendsto_neg_atTop_iff.mp (habs.congr' ?_))
      filter_upwards [hV_nhds, hf_ev, hg_ne_ev] with q hqV hfq hgneq
      rw [abs_of_neg (div_neg_of_neg_of_pos hfq (lt_of_le_of_ne (hg_nonneg q hqV) hgneq.symm))]
    · refine Or.inr (habs.congr' ?_)
      filter_upwards [hV_nhds, hf_ev, hg_ne_ev] with q hqV hfq hgneq
      rw [abs_of_pos (div_pos_of_neg_of_neg hfq (lt_of_le_of_ne (hg_nonpos q hqV) hgneq))]
  · have hf_ev : ∀ᶠ q in 𝓝[U \ singularSet x] p, 0 < f q :=
      nhdsWithin_le_nhds (hf.eventually (lt_mem_nhds hf_pos))
    rcases hsg with hg_nonneg | hg_nonpos
    · refine Or.inr (habs.congr' ?_)
      filter_upwards [hV_nhds, hf_ev, hg_ne_ev] with q hqV hfq hgneq
      rw [abs_of_pos (div_pos hfq (lt_of_le_of_ne (hg_nonneg q hqV) hgneq.symm))]
    · refine Or.inl (tendsto_neg_atTop_iff.mp (habs.congr' ?_))
      filter_upwards [hV_nhds, hf_ev, hg_ne_ev] with q hqV hfq hgneq
      rw [abs_of_neg (div_neg_of_pos_of_neg hfq (lt_of_le_of_ne (hg_nonpos q hqV) hgneq))]

private lemma doesNotChangeSignOn_of_tendsto_div_atTop_or_atBot
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} {f g : ℝ² → ℝ} {p : ℝ²}
    (hpf : IsProperFrontOn x w U) (hpu : p ∈ U)
    (hf : ContinuousAt f p) (hfp : f p ≠ 0)
    (hg : ContinuousOn g U)
    (hdiv : Tendsto (fun q ↦ f q / g q) (𝓝[U \ singularSet x] p) atBot ∨
      Tendsto (fun q ↦ f q / g q) (𝓝[U \ singularSet x] p) atTop) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn g V := by
  have hsign_ev : (∀ᶠ q in 𝓝[U \ singularSet x] p, f q / g q < 0) ∨
      (∀ᶠ q in 𝓝[U \ singularSet x] p, 0 < f q / g q) :=
    hdiv.imp (fun h ↦ h.eventually (Iio_mem_atBot 0))
      (fun h ↦ h.eventually (Ioi_mem_atTop 0))
  have hf_sign : (∀ᶠ q in 𝓝[U \ singularSet x] p, f q < 0) ∨
      (∀ᶠ q in 𝓝[U \ singularSet x] p, 0 < f q) :=
    (lt_or_gt_of_ne hfp).imp (fun h ↦ nhdsWithin_le_nhds (hf.eventually (gt_mem_nhds h)))
      (fun h ↦ nhdsWithin_le_nhds (hf.eventually (lt_mem_nhds h)))
  have hg_ev : (∀ᶠ q in 𝓝[U \ singularSet x] p, 0 ≤ g q) ∨
      (∀ᶠ q in 𝓝[U \ singularSet x] p, g q ≤ 0) := by
    rcases hf_sign with hf_neg | hf_pos
    · rcases hsign_ev with hd_neg | hd_pos
      · exact Or.inl (by
          filter_upwards [hf_neg, hd_neg] with q hfq hdq; by_contra hle; push Not at hle
          exact not_lt.mpr (div_pos_of_neg_of_neg hfq hle).le hdq)
      · exact Or.inr (by
          filter_upwards [hf_neg, hd_pos] with q hfq hdq; by_contra hge; push Not at hge
          exact not_lt.mpr (div_neg_of_neg_of_pos hfq hge).le hdq)
    · rcases hsign_ev with hd_neg | hd_pos
      · exact Or.inr (by
          filter_upwards [hf_pos, hd_neg] with q hfq hdq; by_contra hge; push Not at hge
          exact not_lt.mpr (div_pos hfq hge).le hdq)
      · exact Or.inl (by
          filter_upwards [hf_pos, hd_pos] with q hfq hdq; by_contra hle; push Not at hle
          exact not_lt.mpr (div_neg_of_pos_of_neg hfq hle).le hdq)
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp hpf.1.1.isOpen p hpu
  rcases hg_ev with hge0 | hle0
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hge0
    obtain ⟨δ₁, hδ₁, hδ₁_ev⟩ := hge0
    let B := Metric.ball p (min δ₁ δ₂)
    have hBU : B ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hδ₂_sub
    refine ⟨B, hBU, Metric.isOpen_ball, Metric.mem_ball_self (lt_min hδ₁ hδ₂), Or.inl fun q hq ↦ ?_⟩
    have : (𝓝[B \ singularSet x] q).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hpf.1.subset_closure_diff Metric.isOpen_ball hBU hq)
    exact isClosed_Ici.mem_of_tendsto ((hg.mono hBU).continuousWithinAt hq |>.mono_left
      (nhdsWithin_mono _ sdiff_subset)) (Eventually.mono self_mem_nhdsWithin fun r hr ↦
        hδ₁_ev (Metric.ball_subset_ball (min_le_left _ _) hr.1) ⟨hBU hr.1, hr.2⟩)
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hle0
    obtain ⟨δ₁, hδ₁, hδ₁_ev⟩ := hle0
    let B := Metric.ball p (min δ₁ δ₂)
    have hBU : B ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hδ₂_sub
    refine ⟨B, hBU, Metric.isOpen_ball, Metric.mem_ball_self (lt_min hδ₁ hδ₂), Or.inr fun q hq ↦ ?_⟩
    have : (𝓝[B \ singularSet x] q).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (hpf.1.subset_closure_diff Metric.isOpen_ball hBU hq)
    exact isClosed_Iic.mem_of_tendsto ((hg.mono hBU).continuousWithinAt hq |>.mono_left
      (nhdsWithin_mono _ sdiff_subset)) (Eventually.mono self_mem_nhdsWithin fun r hr ↦
        hδ₁_ev (Metric.ball_subset_ball (min_le_left _ _) hr.1) ⟨hBU hr.1, hr.2⟩)

private lemma meanCurv_div_iff_density_doesNotChangeSignOn
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hpf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hH_ne : tmbRelMeanCurv x w p ≠ 0) :
    (∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbDensity x w) V) ↔
      (Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atTop) := by
  have hw := hpf.1.1
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hp.1).not.mp (fun h ↦ h.2 hp.2))
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hlam_cont : ContinuousAt (tmbDensity x w) p :=
    hw.contDiffOn_tmbDensity.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1)
  have hH_cont : ContinuousAt (tmbRelMeanCurv x w) p :=
    hw.contDiffOn_tmbRelMeanCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1)
  have hcongr : (fun q ↦ tmbRelMeanCurv x w q / tmbDensity x w q) =ᶠ[𝓝[U \ singularSet x] p]
      tmbMeanCurv x w := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw hq).2, mul_div_cancel_left₀ _ (hlam_ne q hq)]
  refine ⟨fun ⟨V, _, hV, hpV, hsign⟩ ↦ ?_, fun hdiv ↦ ?_⟩
  · exact (tendsto_div_atTop_or_atBot_of_doesNotChangeSignOn hH_cont hH_ne hlam_cont hlam0
      (eventually_nhdsWithin_of_forall hlam_ne) ⟨V, hV, hpV, hsign⟩).imp
      (fun h ↦ h.congr' hcongr) (fun h ↦ h.congr' hcongr)
  · exact doesNotChangeSignOn_of_tendsto_div_atTop_or_atBot hpf hp.1 hH_cont hH_ne
      hw.contDiffOn_tmbDensity.continuousOn
      (hdiv.imp (fun h ↦ h.congr' hcongr.symm) (fun h ↦ h.congr' hcongr.symm))

private lemma gaussCurv_div_iff_density_doesNotChangeSignOn
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hpf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hK_ne : tmbRelCurv w p ≠ 0) :
    (∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbDensity x w) V) ↔
      (Tendsto (tmbGaussCurv x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbGaussCurv x w) (𝓝[U \ singularSet x] p) atTop) := by
  have hw := hpf.1.1
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hp.1).not.mp (fun h ↦ h.2 hp.2))
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hlam_cont : ContinuousAt (tmbDensity x w) p :=
    hw.contDiffOn_tmbDensity.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1)
  have hK_cont : ContinuousAt (tmbRelCurv w) p :=
    hw.contDiffOn_tmbRelCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1)
  have hcongr : (fun q ↦ tmbRelCurv w q / tmbDensity x w q) =ᶠ[𝓝[U \ singularSet x] p]
      tmbGaussCurv x w := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw hq).1, mul_div_cancel_left₀ _ (hlam_ne q hq)]
  refine ⟨fun ⟨V, _, hV, hpV, hsign⟩ ↦ ?_, fun hdiv ↦ ?_⟩
  · exact (tendsto_div_atTop_or_atBot_of_doesNotChangeSignOn hK_cont hK_ne hlam_cont hlam0
      (eventually_nhdsWithin_of_forall hlam_ne) ⟨V, hV, hpV, hsign⟩).imp
      (fun h ↦ h.congr' hcongr) (fun h ↦ h.congr' hcongr)
  · exact doesNotChangeSignOn_of_tendsto_div_atTop_or_atBot hpf hp.1 hK_cont hK_ne
      hw.contDiffOn_tmbDensity.continuousOn
      (hdiv.imp (fun h ↦ h.congr' hcongr.symm) (fun h ↦ h.congr' hcongr.symm))

private lemma tmbPrincipalCurv1_add_tmbPrincipalCurv2_on_regular {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U)
    {q : ℝ²} (hq : q ∈ U \ singularSet x) :
    tmbPrincipalCurv1 x w q + tmbPrincipalCurv2 x w q = 2 * tmbMeanCurv x w q := by
  have hlam_ne : tmbDensity x w q ≠ 0 :=
    (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hsum : tmbRelPrincipalCurv1 x w q + tmbRelPrincipalCurv2 x w q =
      2 * tmbRelMeanCurv x w q := by rw [tmbRelPrincipalCurv1_def, tmbRelPrincipalCurv2_def]; ring
  rw [(relPrincipalCurv_eq_mul_on_regular hw hq).1, (relPrincipalCurv_eq_mul_on_regular hw hq).2,
    (relCurv_and_relMeanCurv_eq_mul_on_regular hw hq).2] at hsum
  exact mul_left_cancel₀ hlam_ne (by linear_combination hsum)

private lemma tendsto_meanCurv_iff_tendsto_principalCurv_of_ext
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} {p : ℝ²}
    {ki kj : ℝ² → ℝ} (hsum : ∀ q ∈ U \ singularSet x, ki q + kj q = 2 * tmbMeanCurv x w q)
    (hext : ∃ V, IsOpen V ∧ p ∈ V ∧ HasSmoothExtensionOn kj (singularSet x) V) :
    (Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atBot ∨
      Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atTop) ↔
    (Tendsto ki (𝓝[U \ singularSet x] p) atBot ∨
      Tendsto ki (𝓝[U \ singularSet x] p) atTop) := by
  obtain ⟨V, hV, hpV, g, hg_cd, hg_eq⟩ := hext
  have hkj_tendsto : Tendsto kj (𝓝[U \ singularSet x] p) (𝓝 (g p)) := by
    refine ((hg_cd.continuousOn.continuousAt (hV.mem_nhds hpV)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hpV), self_mem_nhdsWithin] with q hqV hqreg
    exact hg_eq q ⟨hqV, hqreg.2⟩
  have h2H_iff :
      (Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atTop) ↔
      (Tendsto (fun q ↦ 2 * tmbMeanCurv x w q) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (fun q ↦ 2 * tmbMeanCurv x w q) (𝓝[U \ singularSet x] p) atTop) := by
    refine ⟨fun h ↦ h.imp (fun hb ↦ hb.const_mul_atBot (by norm_num))
      (fun ht ↦ ht.const_mul_atTop (by norm_num)), fun h ↦ h.imp
      (fun hb ↦ (hb.const_mul_atBot (show (0 : ℝ) < 1 / 2 by norm_num)).congr fun _ ↦ by ring)
      (fun ht ↦ (ht.const_mul_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).congr fun _ ↦ by ring)⟩
  rw [h2H_iff]
  refine ⟨fun h ↦ h.imp (fun hb ↦ (hb.atBot_add hkj_tendsto.neg).congr' ?_)
    (fun ht ↦ (ht.atTop_add hkj_tendsto.neg).congr' ?_),
    fun h ↦ h.imp (fun hb ↦ (hb.atBot_add hkj_tendsto).congr' ?_)
    (fun ht ↦ (ht.atTop_add hkj_tendsto).congr' ?_)⟩
  all_goals filter_upwards [self_mem_nhdsWithin] with q hq; linarith [hsum q hq]

private lemma principalCurv1_mul_principalCurv2_on_regular {x : ℝ² → ℝ³}
    {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U)
    {q : ℝ²} (hq : q ∈ U \ singularSet x) :
    tmbPrincipalCurv1 x w q * tmbPrincipalCurv2 x w q = tmbGaussCurv x w q := by
  have hlam_ne : tmbDensity x w q ≠ 0 :=
    (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hprod := tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 hw hq.1
  rw [(relPrincipalCurv_eq_mul_on_regular hw hq).1, (relPrincipalCurv_eq_mul_on_regular hw hq).2,
    (relCurv_and_relMeanCurv_eq_mul_on_regular hw hq).1] at hprod
  exact mul_left_cancel₀ (pow_ne_zero 2 hlam_ne) (by linear_combination hprod)

private lemma parallelSmoothable_of_relCurv_ne_zero_sign
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) {p : ℝ²} (hpu : p ∈ U)
    (hK_ne : tmbRelCurv w p ≠ 0) {ki_rel kj_rel : ℝ² → ℝ}
    (hki_cont : ContinuousAt ki_rel p) (hki_ne : ki_rel p ≠ 0)
    (hroots : ∀ q ∈ U, ∀ t, tmbRelCurv w q ≠ 0 →
      tmbRelCurv w q * (t - ki_rel q / tmbRelCurv w q) * (t - kj_rel q / tmbRelCurv w q) =
        tmbDensity x w q - 2 * t * tmbRelMeanCurv x w q + t ^ 2 * tmbRelCurv w q)
    (hsign : ∃ V, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn kj_rel V) :
    IsParallellySmoothableAt x w U p := by
  obtain ⟨V₀, hV₀, hpV₀, hkj_sign⟩ := hsign
  have hK_cont : ContinuousAt (tmbRelCurv w) p :=
    hw.contDiffOn_tmbRelCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hpu)
  let ε := |ki_rel p / tmbRelCurv w p| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr (div_ne_zero hki_ne hK_ne))
  have hratio_ev : ∀ᶠ q in 𝓝 p, ε < |ki_rel q / tmbRelCurv w q| :=
    (hki_cont.div hK_cont hK_ne).norm.eventually
      (lt_mem_nhds (half_lt_self (abs_pos.mpr (div_ne_zero hki_ne hK_ne))))
  obtain ⟨δU, hδU, hδU_sub⟩ := Metric.isOpen_iff.mp hw.isOpen p hpu
  obtain ⟨δV, hδV, hδV_sub⟩ := Metric.isOpen_iff.mp hV₀ p hpV₀
  obtain ⟨δr, hδr, hδr_ev⟩ := Metric.eventually_nhds_iff.mp hratio_ev
  rcases lt_or_gt_of_ne hK_ne with hK_neg | hK_pos
  · obtain ⟨δK, hδK, hδK_ev⟩ :=
      Metric.eventually_nhds_iff.mp (hK_cont.eventually (gt_mem_nhds hK_neg))
    let δ := min (min δU δV) (min δr δK)
    have hδ : 0 < δ := lt_min (lt_min hδU hδV) (lt_min hδr hδK)
    let B := Metric.ball p δ
    have hBU : B ⊆ U :=
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hδU_sub
    have hBV : B ⊆ V₀ :=
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hδV_sub
    have hBr : ∀ q ∈ B, ε < |ki_rel q / tmbRelCurv w q| := fun q hq ↦
      hδr_ev (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hq)
    have hBK : ∀ q ∈ B, tmbRelCurv w q < 0 := fun q hq ↦
      hδK_ev (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hq)
    rcases hkj_sign with hkj_nn | hkj_np
    · refine ⟨ε, hε, B, Metric.isOpen_ball, Metric.mem_ball_self hδ, hBU, Or.inl fun q hq l hl ↦ ?_⟩
      change Injective (fderiv ℝ (parallelSurface x w l) q)
      rw [injective_fderiv_parallelSurface_iff hw l (hBU hq), ← hroots q (hBU hq) l (hBK q hq).ne]
      have h1 : l ≠ ki_rel q / tmbRelCurv w q := fun heq ↦
        by have hlt := hBr q hq; rw [← heq, abs_of_pos hl.1] at hlt; linarith [hl.2]
      have h2 : l ≠ kj_rel q / tmbRelCurv w q :=
        by have := div_nonpos_of_nonneg_of_nonpos (hkj_nn q (hBV hq)) (hBK q hq).le; linarith [hl.1]
      exact mul_ne_zero (mul_ne_zero (hBK q hq).ne (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h2)
    · refine ⟨ε, hε, B, Metric.isOpen_ball, Metric.mem_ball_self hδ, hBU, Or.inr fun q hq l hl ↦ ?_⟩
      change Injective (fderiv ℝ (parallelSurface x w l) q)
      rw [injective_fderiv_parallelSurface_iff hw l (hBU hq), ← hroots q (hBU hq) l (hBK q hq).ne]
      have h1 : l ≠ ki_rel q / tmbRelCurv w q := fun heq ↦
        by have hlt := hBr q hq; rw [← heq, abs_of_neg hl.2] at hlt; linarith [hl.1]
      have h2 : l ≠ kj_rel q / tmbRelCurv w q :=
        by have := div_nonneg_of_nonpos (hkj_np q (hBV hq)) (hBK q hq).le; linarith [hl.2]
      exact mul_ne_zero (mul_ne_zero (hBK q hq).ne (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h2)
  · obtain ⟨δK, hδK, hδK_ev⟩ :=
      Metric.eventually_nhds_iff.mp (hK_cont.eventually (lt_mem_nhds hK_pos))
    let δ := min (min δU δV) (min δr δK)
    have hδ : 0 < δ := lt_min (lt_min hδU hδV) (lt_min hδr hδK)
    let B := Metric.ball p δ
    have hBU : B ⊆ U :=
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hδU_sub
    have hBV : B ⊆ V₀ :=
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hδV_sub
    have hBr : ∀ q ∈ B, ε < |ki_rel q / tmbRelCurv w q| := fun q hq ↦
      hδr_ev (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hq)
    have hBK : ∀ q ∈ B, 0 < tmbRelCurv w q := fun q hq ↦
      hδK_ev (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hq)
    rcases hkj_sign with hkj_nn | hkj_np
    · refine ⟨ε, hε, B, Metric.isOpen_ball, Metric.mem_ball_self hδ, hBU, Or.inr fun q hq l hl ↦ ?_⟩
      change Injective (fderiv ℝ (parallelSurface x w l) q)
      rw [injective_fderiv_parallelSurface_iff hw l (hBU hq), ← hroots q (hBU hq) l (hBK q hq).ne']
      have h1 : l ≠ ki_rel q / tmbRelCurv w q := fun heq ↦
        by have hlt := hBr q hq; rw [← heq, abs_of_neg hl.2] at hlt; linarith [hl.1]
      have h2 : l ≠ kj_rel q / tmbRelCurv w q :=
        by have := div_nonneg (hkj_nn q (hBV hq)) (hBK q hq).le; linarith [hl.2]
      exact mul_ne_zero (mul_ne_zero (hBK q hq).ne' (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h2)
    · refine ⟨ε, hε, B, Metric.isOpen_ball, Metric.mem_ball_self hδ, hBU, Or.inl fun q hq l hl ↦ ?_⟩
      change Injective (fderiv ℝ (parallelSurface x w l) q)
      rw [injective_fderiv_parallelSurface_iff hw l (hBU hq), ← hroots q (hBU hq) l (hBK q hq).ne']
      have h1 : l ≠ ki_rel q / tmbRelCurv w q := fun heq ↦
        by have hlt := hBr q hq; rw [← heq, abs_of_pos hl.1] at hlt; linarith [hl.2]
      have h2 : l ≠ kj_rel q / tmbRelCurv w q :=
        by have := div_nonpos_of_nonpos_of_nonneg (hkj_np q (hBV hq)) (hBK q hq).le; linarith [hl.1]
      exact mul_ne_zero (mul_ne_zero (hBK q hq).ne' (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h2)

/-- **Theorem 4.3 (`\label{pa1}`, case `H_Ω(p) < 0`)**: at a rank-1 singular point `p` of a
proper wavefront `(x, w)` with `K_Ω(p) ≠ 0` and `H_Ω(p) < 0`, parallel smoothability at `p`,
divergence of `H`, `k₁`, or `K` to `±∞`, and local sign-constancy of `λ_Ω` or `k_{2Ω}` near `p`
are all equivalent. -/
theorem parallelSmoothable_rankOne_relCurv_ne_zero_neg
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hpf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hrk1 : IsRankOneSingularPoint x p) (hK_ne : tmbRelCurv w p ≠ 0)
    (hH_neg : tmbRelMeanCurv x w p < 0) :
    List.TFAE [
      IsParallellySmoothableAt x w U p,
      Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atTop,
      Tendsto (tmbPrincipalCurv1 x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbPrincipalCurv1 x w) (𝓝[U \ singularSet x] p) atTop,
      Tendsto (tmbGaussCurv x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbGaussCurv x w) (𝓝[U \ singularSet x] p) atTop,
      ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbDensity x w) V,
      ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbRelPrincipalCurv2 x w) V
    ] := by
  have hw := hpf.1.1
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hK_cont : ContinuousAt (tmbRelCurv w) p :=
    hw.contDiffOn_tmbRelCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1)
  obtain ⟨W_k, hWk, hpWk, _, hk1_cd, hk2_cd⟩ :=
    exists_nhds_contDiffOn_tmbRelPrincipalCurvs hw hpf.2 hp.1 hrk1
  have hk1_ne : tmbRelPrincipalCurv1 x w p ≠ 0 :=
    (relPrincipalCurvs_rankOne hw hpf.2 hp.1 hrk1).2.2.2.1.mp hH_neg
  have hk2_0 : tmbRelPrincipalCurv2 x w p = 0 :=
    (relPrincipalCurvs_rankOne hw hpf.2 hp.1 hrk1).2.1 hk1_ne
  tfae_have 1 → 5 := doesNotChangeSignOn_tmbDensity_of_isParallellySmoothableAt hw
  tfae_have 5 ↔ 2 := meanCurv_div_iff_density_doesNotChangeSignOn hpf hp hH_neg.ne
  tfae_have 5 ↔ 4 := gaussCurv_div_iff_density_doesNotChangeSignOn hpf hp hK_ne
  tfae_have 2 ↔ 3 :=
    tendsto_meanCurv_iff_tendsto_principalCurv_of_ext
      (fun q hq ↦ tmbPrincipalCurv1_add_tmbPrincipalCurv2_on_regular hw hq)
      (by obtain ⟨V, hV, hpV, _, hext⟩ :=
            exists_nhds_smooth_extension_principalCurv2 hw hpf.2 hp.1 hrk1 hk2_0
          exact ⟨V, hV, hpV, hext⟩)
  tfae_have 3 ↔ 6 := by
    have hk2_on_U : ContinuousOn (tmbRelPrincipalCurv2 x w) U :=
      hw.contDiffOn_tmbRelMeanCurv.continuousOn.add
        ((hw.contDiffOn_tmbRelMeanCurv.continuousOn.pow 2).sub
          (hw.contDiffOn_tmbDensity.continuousOn.mul hw.contDiffOn_tmbRelCurv.continuousOn)).sqrt
    have hK_ev : ∀ᶠ q in 𝓝[U \ singularSet x] p, tmbRelCurv w q ≠ 0 :=
      nhdsWithin_le_nhds (hK_cont.eventually_ne hK_ne)
    have hratio_eq :
        (fun q ↦ tmbRelCurv w q / tmbRelPrincipalCurv2 x w q) =ᶠ[𝓝[U \ singularSet x] p]
          tmbPrincipalCurv1 x w := by
      filter_upwards [self_mem_nhdsWithin, hK_ev] with q hq hKq
      have hprod := principalCurv1_mul_principalCurv2_on_regular hw hq
      have hK_rel := (relCurv_and_relMeanCurv_eq_mul_on_regular hw hq).1
      rw [(relPrincipalCurv_eq_mul_on_regular hw hq).2, hK_rel, ← hprod]
      have hk2q : tmbPrincipalCurv2 x w q ≠ 0 :=
        right_ne_zero_of_mul (hprod ▸ (mul_ne_zero_iff.mp (hK_rel ▸ hKq)).2)
      field_simp [hlam_ne q hq, hk2q]
    refine ⟨fun hk1_div ↦ doesNotChangeSignOn_of_tendsto_div_atTop_or_atBot hpf hp.1 hK_cont hK_ne
        hk2_on_U (hk1_div.imp (fun h ↦ h.congr' hratio_eq.symm) (fun h ↦ h.congr' hratio_eq.symm)),
      fun ⟨V, _, hV, hpV, hsign⟩ ↦ ?_⟩
    have hk2_ne_ev : ∀ᶠ q in 𝓝[U \ singularSet x] p, tmbRelPrincipalCurv2 x w q ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin, hK_ev] with q hq hKq hk20
      have hprod := tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 hw hq.1
      rw [hk20, mul_zero] at hprod
      exact mul_ne_zero (hlam_ne q hq) hKq hprod.symm
    exact (tendsto_div_atTop_or_atBot_of_doesNotChangeSignOn hK_cont hK_ne
      (hk2_cd.continuousOn.continuousAt (hWk.mem_nhds hpWk)) hk2_0 hk2_ne_ev
      ⟨V, hV, hpV, hsign⟩).imp (fun h ↦ h.congr' hratio_eq) (fun h ↦ h.congr' hratio_eq)
  tfae_have 6 → 1 := fun ⟨V, _, hV, hpV, hsign⟩ ↦
    parallelSmoothable_of_relCurv_ne_zero_sign hw hp.1 hK_ne
      (hk1_cd.continuousOn.continuousAt (hWk.mem_nhds hpWk)) hk1_ne
      (fun q hq t hKq ↦ relCurv_mul_sub_roots_eq hw hq t hKq) ⟨V, hV, hpV, hsign⟩
  tfae_finish

/-- **Theorem 4.3 (`\label{pa1}`, case `H_Ω(p) > 0`)**: at a rank-1 singular point `p` of a
proper wavefront `(x, w)` with `K_Ω(p) ≠ 0` and `H_Ω(p) > 0`, parallel smoothability at `p`,
divergence of `H`, `k₂`, or `K` to `±∞`, and local sign-constancy of `λ_Ω` or `k_{1Ω}` near `p`
are all equivalent. -/
theorem parallelSmoothable_rankOne_relCurv_ne_zero_pos
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hpf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hrk1 : IsRankOneSingularPoint x p) (hK_ne : tmbRelCurv w p ≠ 0)
    (hH_pos : 0 < tmbRelMeanCurv x w p) :
    List.TFAE [
      IsParallellySmoothableAt x w U p,
      Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atTop,
      Tendsto (tmbPrincipalCurv2 x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbPrincipalCurv2 x w) (𝓝[U \ singularSet x] p) atTop,
      Tendsto (tmbGaussCurv x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbGaussCurv x w) (𝓝[U \ singularSet x] p) atTop,
      ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbDensity x w) V,
      ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbRelPrincipalCurv1 x w) V
    ] := by
  have hw := hpf.1.1
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hK_cont : ContinuousAt (tmbRelCurv w) p :=
    hw.contDiffOn_tmbRelCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1)
  obtain ⟨W_k, hWk, hpWk, _, hk1_cd, hk2_cd⟩ :=
    exists_nhds_contDiffOn_tmbRelPrincipalCurvs hw hpf.2 hp.1 hrk1
  have hk2_ne : tmbRelPrincipalCurv2 x w p ≠ 0 :=
    (relPrincipalCurvs_rankOne hw hpf.2 hp.1 hrk1).2.2.2.2.mp hH_pos
  have hk1_0 : tmbRelPrincipalCurv1 x w p = 0 :=
    (relPrincipalCurvs_rankOne hw hpf.2 hp.1 hrk1).2.2.1 hk2_ne
  tfae_have 1 → 5 := doesNotChangeSignOn_tmbDensity_of_isParallellySmoothableAt hw
  tfae_have 5 ↔ 2 := meanCurv_div_iff_density_doesNotChangeSignOn hpf hp hH_pos.ne'
  tfae_have 5 ↔ 4 := gaussCurv_div_iff_density_doesNotChangeSignOn hpf hp hK_ne
  tfae_have 2 ↔ 3 :=
    tendsto_meanCurv_iff_tendsto_principalCurv_of_ext
      (fun q hq ↦ by
        rw [add_comm]; exact tmbPrincipalCurv1_add_tmbPrincipalCurv2_on_regular hw hq)
      (by obtain ⟨V, hV, hpV, _, hext⟩ :=
            exists_nhds_smooth_extension_principalCurv1 hw hpf.2 hp.1 hrk1 hk1_0
          exact ⟨V, hV, hpV, hext⟩)
  tfae_have 3 ↔ 6 := by
    have hk1_on_U : ContinuousOn (tmbRelPrincipalCurv1 x w) U :=
      hw.contDiffOn_tmbRelMeanCurv.continuousOn.sub
        ((hw.contDiffOn_tmbRelMeanCurv.continuousOn.pow 2).sub
          (hw.contDiffOn_tmbDensity.continuousOn.mul hw.contDiffOn_tmbRelCurv.continuousOn)).sqrt
    have hK_ev : ∀ᶠ q in 𝓝[U \ singularSet x] p, tmbRelCurv w q ≠ 0 :=
      nhdsWithin_le_nhds (hK_cont.eventually_ne hK_ne)
    have hratio_eq :
        (fun q ↦ tmbRelCurv w q / tmbRelPrincipalCurv1 x w q) =ᶠ[𝓝[U \ singularSet x] p]
          tmbPrincipalCurv2 x w := by
      filter_upwards [self_mem_nhdsWithin, hK_ev] with q hq hKq
      have hprod := principalCurv1_mul_principalCurv2_on_regular hw hq
      have hK_rel := (relCurv_and_relMeanCurv_eq_mul_on_regular hw hq).1
      rw [(relPrincipalCurv_eq_mul_on_regular hw hq).1, hK_rel, ← hprod]
      have hk1q : tmbPrincipalCurv1 x w q ≠ 0 :=
        left_ne_zero_of_mul (hprod ▸ (mul_ne_zero_iff.mp (hK_rel ▸ hKq)).2)
      field_simp [hlam_ne q hq, hk1q]
    refine ⟨fun hk2_div ↦ doesNotChangeSignOn_of_tendsto_div_atTop_or_atBot hpf hp.1 hK_cont hK_ne
        hk1_on_U (hk2_div.imp (fun h ↦ h.congr' hratio_eq.symm) (fun h ↦ h.congr' hratio_eq.symm)),
      fun ⟨V, _, hV, hpV, hsign⟩ ↦ ?_⟩
    have hk1_ne_ev : ∀ᶠ q in 𝓝[U \ singularSet x] p, tmbRelPrincipalCurv1 x w q ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin, hK_ev] with q hq hKq hk10
      have hprod := tmbRelPrincipalCurv1_mul_tmbRelPrincipalCurv2 hw hq.1
      rw [hk10, zero_mul] at hprod
      exact mul_ne_zero (hlam_ne q hq) hKq hprod.symm
    exact (tendsto_div_atTop_or_atBot_of_doesNotChangeSignOn hK_cont hK_ne
      (hk1_cd.continuousOn.continuousAt (hWk.mem_nhds hpWk)) hk1_0 hk1_ne_ev
      ⟨V, hV, hpV, hsign⟩).imp (fun h ↦ h.congr' hratio_eq) (fun h ↦ h.congr' hratio_eq)
  tfae_have 6 → 1 := fun ⟨V, _, hV, hpV, hsign⟩ ↦
    parallelSmoothable_of_relCurv_ne_zero_sign hw hp.1 hK_ne
      (hk2_cd.continuousOn.continuousAt (hWk.mem_nhds hpWk)) hk2_ne
      (fun q hq t hKq ↦ by
        have h1 := relCurv_mul_sub_roots_eq hw hq t hKq
        linarith [show tmbRelCurv w q * (t - tmbRelPrincipalCurv2 x w q / tmbRelCurv w q) *
            (t - tmbRelPrincipalCurv1 x w q / tmbRelCurv w q) =
          tmbRelCurv w q * (t - tmbRelPrincipalCurv1 x w q / tmbRelCurv w q) *
            (t - tmbRelPrincipalCurv2 x w q / tmbRelCurv w q) by ring])
      ⟨V, hV, hpV, hsign⟩
  tfae_finish

/-! ### 2. Theorem 4.4 and Corollaries 4.2–4.4 -/

private lemma parallelSmoothable_of_relCurv_eq_zero_sign_and_div
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hpf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hK_zero : tmbRelCurv w p = 0) (hH_ne : tmbRelMeanCurv x w p ≠ 0)
    {ki_rel kj_rel kj : ℝ² → ℝ}
    (hki_cont : ContinuousAt ki_rel p) (hki_ne : ki_rel p ≠ 0)
    (hkj_on_U : ContinuousOn kj_rel U)
    (hkj_rel_reg : ∀ q ∈ U \ singularSet x, kj_rel q = tmbDensity x w q * kj q)
    (hkj_ext : ∃ V, IsOpen V ∧ p ∈ V ∧ HasSmoothExtensionOn kj (singularSet x) V)
    (hroots : ∀ q ∈ U, ∀ t, tmbRelCurv w q ≠ 0 →
      tmbRelCurv w q * (t - ki_rel q / tmbRelCurv w q) * (t - kj_rel q / tmbRelCurv w q) =
        tmbDensity x w q - 2 * t * tmbRelMeanCurv x w q + t ^ 2 * tmbRelCurv w q)
    (hlam_sign : ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbDensity x w) V)
    (hH_div : Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atBot ∨
      Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atTop) :
    IsParallellySmoothableAt x w U p := by
  have hw := hpf.1.1
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  have hH_cont : ContinuousAt (tmbRelMeanCurv x w) p :=
    hw.contDiffOn_tmbRelMeanCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1)
  have hK_cont : ContinuousAt (tmbRelCurv w) p :=
    hw.contDiffOn_tmbRelCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1)
  let A := {q ∈ U | tmbRelCurv w q ≠ 0}
  obtain ⟨V_lam, hV_lamU, hV_lam, hpV_lam, hlam_sg⟩ := hlam_sign
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp hV_lam p hpV_lam
  have hlim : Tendsto (fun q ↦ |ki_rel q / tmbRelCurv w q|) (𝓝[A] p) atTop := by
    have ha2 : Tendsto (fun q ↦ |tmbRelCurv w q|) (𝓝[A] p) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa [hK_zero] using hK_cont.norm.tendsto.mono_left nhdsWithin_le_nhds,
         Eventually.mono self_mem_nhdsWithin fun _ hq ↦ abs_pos.mpr hq.2⟩
    have hmul := (hki_cont.norm.tendsto.mono_left nhdsWithin_le_nhds).pos_mul_atTop
      (abs_pos.mpr hki_ne) (tendsto_inv_nhdsGT_zero.comp ha2)
    refine hmul.congr fun q ↦ ?_
    change |ki_rel q| * |tmbRelCurv w q|⁻¹ = |ki_rel q / tmbRelCurv w q|
    rw [← abs_inv, ← abs_mul, div_eq_mul_inv]
  obtain ⟨δ₁, hδ₁, hδ₁_ev⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hlim.eventually (Ioi_mem_atTop 1)))
  obtain ⟨V_kj, hV_kj, hpV_kj, g_kj, hgkj_cd, hgkj_eq⟩ := hkj_ext
  have hgkj_cont : ContinuousAt g_kj p := hgkj_cd.continuousOn.continuousAt (hV_kj.mem_nhds hpV_kj)
  obtain ⟨δ_kj, hδ_kj, hδ_kj_sub⟩ := Metric.isOpen_iff.mp hV_kj p hpV_kj
  obtain ⟨δ_gkj, hδ_gkj, hδ_gkj_ev⟩ := Metric.eventually_nhds_iff.mp
    (hgkj_cont.eventually (Metric.ball_mem_nhds (g_kj p) zero_lt_one))
  have hH_large : ∀ᶠ q in 𝓝[U \ singularSet x] p, |g_kj p| + 1 < |tmbMeanCurv x w q| := by
    rcases hH_div with hbot | htop
    · exact (hbot.eventually (Iio_mem_atBot (-(|g_kj p| + 1)))).mono fun q hq ↦ by
        have hlt : tmbMeanCurv x w q < 0 := by linarith [abs_nonneg (g_kj p)]
        rw [abs_of_neg hlt]; linarith
    · exact (htop.eventually (Ioi_mem_atTop (|g_kj p| + 1))).mono fun q hq ↦ by
        have hpos : 0 < tmbMeanCurv x w q := by linarith [abs_nonneg (g_kj p)]
        rw [abs_of_pos hpos]; exact hq
  obtain ⟨δ_H, hδ_H, hδ_H_ev⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp hH_large)
  obtain ⟨sH, hsH_pm, hsH_pos⟩ : ∃ sH : ℝ, (sH = 1 ∨ sH = -1) ∧ 0 < sH * tmbRelMeanCurv x w p := by
    rcases lt_or_gt_of_ne hH_ne with hn | hp'
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨sL, hsL_pm, hsL_nn⟩ :
      ∃ sL : ℝ, (sL = 1 ∨ sL = -1) ∧ ∀ q ∈ V_lam, 0 ≤ sL * tmbDensity x w q := by
    rcases hlam_sg with hnn | hnp
    · exact ⟨1, Or.inl rfl, fun q hq ↦ by simpa using hnn q hq⟩
    · exact ⟨-1, Or.inr rfl, fun q hq ↦ by have := hnp q hq; linarith⟩
  obtain ⟨δ₃, hδ₃, hδ₃_ev⟩ := Metric.eventually_nhds_iff.mp
    ((continuousAt_const.mul hH_cont).eventually (lt_mem_nhds hsH_pos))
  let δ := min (min δ₁ δ₂) (min (min δ₃ δ_H) (min δ_kj δ_gkj))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min (lt_min hδ₃ hδ_H) (lt_min hδ_kj hδ_gkj))
  let B := Metric.ball p δ
  have hBU : B ⊆ U :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans
      (hδ₂_sub.trans hV_lamU)
  have hB_lam : ∀ q ∈ B, 0 ≤ sL * tmbDensity x w q := fun q hq ↦
    hsL_nn q (hδ₂_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq))
  have hB_H : ∀ q ∈ B, 0 < sH * tmbRelMeanCurv x w q := fun q hq ↦
    hδ₃_ev (Metric.ball_subset_ball
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hq)
  have hBA_open : IsOpen (B ∩ A) := Metric.isOpen_ball.inter
    (hw.contDiffOn_tmbRelCurv.continuousOn.isOpen_inter_preimage
      hw.isOpen isOpen_compl_singleton)
  have hsHL_pm : sH * sL = 1 ∨ sH * sL = -1 := by
    rcases hsH_pm with rfl | rfl <;> rcases hsL_pm with rfl | rfl <;> simp
  have hkj_sign_BA : ∀ q ∈ B ∩ A, 0 ≤ (sH * sL) * (kj_rel q / tmbRelCurv w q) := by
    have h_reg : ∀ q ∈ (B ∩ A) \ singularSet x, 0 ≤ (sH * sL) * (kj_rel q / tmbRelCurv w q) := by
      intro q hq
      have hqB : q ∈ B := hq.1.1
      have hqU : q ∈ U := hBU hqB
      have hsL_pos : 0 < sL * tmbDensity x w q :=
        lt_of_le_of_ne (hB_lam q hqB) (mul_ne_zero
          (by rcases hsL_pm with rfl | rfl <;> norm_num) (hlam_ne q ⟨hqU, hq.2⟩)).symm
      have hsHL_H : 0 < (sH * sL) * tmbMeanCurv x w q := by
        have h1 := (relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hqU, hq.2⟩).2
        have h2 := hB_H q hqB; rw [h1] at h2
        have hmul : 0 < (sL * tmbDensity x w q) * ((sH * sL) * tmbMeanCurv x w q) := by
          rcases hsL_pm with rfl | rfl <;> linarith
        exact (mul_pos_iff.mp hmul).resolve_right (fun h ↦ not_lt.mpr hsL_pos.le h.1) |>.2
      have hlg : |g_kj p| + 1 < |tmbMeanCurv x w q| := hδ_H_ev (Metric.ball_subset_ball
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hqB) ⟨hqU, hq.2⟩
      have hkj_b : |kj q| < |g_kj p| + 1 := by
        have hqV : q ∈ V_kj := hδ_kj_sub (Metric.ball_subset_ball
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hqB)
        rw [← hgkj_eq q ⟨hqV, hq.2⟩]
        have hd := hδ_gkj_ev (Metric.ball_subset_ball
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hqB)
        rw [Real.dist_eq] at hd
        linarith [abs_sub_abs_le_abs_sub (g_kj q) (g_kj p)]
      have hki_pos : 0 < (sH * sL) * (2 * tmbMeanCurv x w q - kj q) := by
        rcases hsHL_pm with h1 | hm1
        · rw [h1, one_mul] at hsHL_H ⊢; rw [abs_of_pos hsHL_H] at hlg
          linarith [(abs_lt.mp hkj_b).2]
        · rw [hm1, neg_one_mul] at hsHL_H ⊢
          have hHneg : tmbMeanCurv x w q < 0 := by linarith
          rw [abs_of_neg hHneg] at hlg
          linarith [(abs_lt.mp hkj_b).1]
      have hK_rel := (relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hqU, hq.2⟩).1
      have hKq_ne : tmbRelCurv w q ≠ 0 := hq.1.2.2
      have hkjq_ne : kj q ≠ 0 := by
        intro h0
        have h1 := hkj_rel_reg q ⟨hqU, hq.2⟩; rw [h0, mul_zero] at h1
        have hprod := hroots q hqU 0 hKq_ne
        simp only [zero_sub, mul_neg, h1, zero_div, mul_zero] at hprod
        have hprod' : tmbDensity x w q = 0 := by linear_combination -hprod
        exact hlam_ne q ⟨hqU, hq.2⟩ hprod'
      have hprod_id : tmbGaussCurv x w q = (2 * tmbMeanCurv x w q - kj q) * kj q := by
        have h1 := hroots q hqU 0 hKq_ne
        simp only [zero_sub, mul_neg, neg_mul, neg_neg] at h1
        have hsum : ki_rel q + kj_rel q = 2 * tmbRelMeanCurv x w q := by
          have h2 := hroots q hqU 1 hKq_ne
          have h0 := hroots q hqU 0 hKq_ne
          field_simp [hKq_ne] at h2 h0
          exact mul_left_cancel₀ hKq_ne (by linear_combination h0 - h2)
        rw [(relCurv_and_relMeanCurv_eq_mul_on_regular hw ⟨hqU, hq.2⟩).2,
          hkj_rel_reg q ⟨hqU, hq.2⟩] at hsum
        have hki_rel_eq : ki_rel q = tmbDensity x w q * (2 * tmbMeanCurv x w q - kj q) := by
          linarith
        rw [hki_rel_eq, hkj_rel_reg q ⟨hqU, hq.2⟩] at h1
        have h1' : (tmbDensity x w q) ^ 2 * ((2 * tmbMeanCurv x w q - kj q) * kj q) =
            tmbDensity x w q * tmbRelCurv w q := by
          field_simp [hKq_ne] at h1
          linear_combination h1
        rw [hK_rel] at h1'
        exact mul_left_cancel₀ (pow_ne_zero 2 (hlam_ne q ⟨hqU, hq.2⟩)) (by linear_combination -h1')
      rw [hkj_rel_reg q ⟨hqU, hq.2⟩, hK_rel, hprod_id]
      have hdiv_eq : tmbDensity x w q * kj q /
          (tmbDensity x w q * ((2 * tmbMeanCurv x w q - kj q) * kj q)) =
          1 / (2 * tmbMeanCurv x w q - kj q) := by field_simp [hlam_ne q ⟨hqU, hq.2⟩, hkjq_ne]
      rw [hdiv_eq]
      have hki_ne' : 2 * tmbMeanCurv x w q - kj q ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hki_pos; exact lt_irrefl 0 hki_pos
      have hsHL_sq : (sH * sL) ^ 2 = 1 := by rcases hsHL_pm with heq | heq <;> simp [heq]
      have hmul : 0 < ((sH * sL) * (2 * tmbMeanCurv x w q - kj q)) *
          ((sH * sL) * (1 / (2 * tmbMeanCurv x w q - kj q))) := by
        have heq : ((sH * sL) * (2 * tmbMeanCurv x w q - kj q)) *
            ((sH * sL) * (1 / (2 * tmbMeanCurv x w q - kj q))) = (sH * sL) ^ 2 := by
          field_simp [hki_ne']
        rw [heq, hsHL_sq]; exact zero_lt_one
      exact ((mul_pos_iff.mp hmul).resolve_right (fun h ↦ not_lt.mpr hki_pos.le h.1) |>.2).le
    have hcont_f : ContinuousOn (fun q ↦ (sH * sL) * (kj_rel q / tmbRelCurv w q)) (B ∩ A) :=
      continuousOn_const.mul
        ((hkj_on_U.mono ((inter_subset_right : B ∩ A ⊆ A).trans fun _ hq ↦ hq.1)).div
          (hw.contDiffOn_tmbRelCurv.continuousOn.mono
            ((inter_subset_right : B ∩ A ⊆ A).trans fun _ hq ↦ hq.1))
          (fun _ hr ↦ hr.2.2))
    exact fun q hq ↦ by
      have : (𝓝[(B ∩ A) \ singularSet x] q).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (hpf.1.subset_closure_diff hBA_open (inter_subset_left.trans hBU) hq)
      exact isClosed_Ici.mem_of_tendsto
        ((hcont_f.continuousWithinAt hq).mono_left (nhdsWithin_mono _ sdiff_subset))
        (Eventually.mono self_mem_nhdsWithin h_reg)
  have hcheck (q : ℝ²) (hq : q ∈ B) (l : ℝ) (hl_abs : |l| < 1) (hl_sign : 0 < -(sH * sL) * l) :
      Injective (fderiv ℝ (fun r ↦ x r + l • tmbNormal w r) q) := by
    change Injective (fderiv ℝ (parallelSurface x w l) q)
    rw [injective_fderiv_parallelSurface_iff hw l (hBU hq)]
    by_cases hKq : tmbRelCurv w q = 0
    · rw [hKq, mul_zero, add_zero]
      have hpos : 0 < sL * (tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q) := by
        have hid : sL * (tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q) =
            sL * tmbDensity x w q + 2 * (-(sH * sL) * l) * (sH * tmbRelMeanCurv x w q) := by
          rcases hsH_pm with rfl | rfl <;> rcases hsL_pm with rfl | rfl <;> ring
        rw [hid]
        have h1 := hB_lam q hq; have h2 := hB_H q hq
        have h3 : 0 < 2 * (-(sH * sL) * l) * (sH * tmbRelMeanCurv x w q) :=
          mul_pos (mul_pos two_pos hl_sign) h2
        linarith
      intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    · rw [← hroots q (hBU hq) l hKq]
      have hqBA : q ∈ B ∩ A := ⟨hq, hBU hq, hKq⟩
      have hgt1 : 1 < |ki_rel q / tmbRelCurv w q| :=
        hδ₁_ev (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq) hqBA.2
      have h1 : l ≠ ki_rel q / tmbRelCurv w q := fun heq ↦ by rw [← heq] at hgt1; linarith
      have h2 : l ≠ kj_rel q / tmbRelCurv w q := by
        intro heq; have hge := hkj_sign_BA q hqBA; rw [← heq] at hge; linarith
      exact mul_ne_zero (mul_ne_zero hKq (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr h2)
  rcases hsHL_pm with h1 | hm1
  · exact ⟨1, zero_lt_one, B, Metric.isOpen_ball, Metric.mem_ball_self hδ, hBU,
      Or.inr fun q hq l hl ↦ hcheck q hq l (abs_lt.mpr ⟨hl.1, by linarith [hl.2]⟩)
        (by rw [h1]; linarith [hl.2])⟩
  · exact ⟨1, zero_lt_one, B, Metric.isOpen_ball, Metric.mem_ball_self hδ, hBU,
      Or.inl fun q hq l hl ↦ hcheck q hq l (abs_lt.mpr ⟨by linarith [hl.1], hl.2⟩)
        (by rw [hm1]; linarith [hl.1])⟩

/-- **Theorem 4.4 (`\label{pa2}`, case `H_Ω(p) < 0`)**: at a rank-1 singular point `p` of a
proper wavefront `(x, w)` with `K_Ω(p) = 0` and `H_Ω(p) < 0`, parallel smoothability at `p`,
divergence of `H` or `k₁` to `±∞`, and local sign-constancy of `λ_Ω` near `p` are all
equivalent. -/
theorem parallelSmoothable_rankOne_relCurv_eq_zero_neg
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hpf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hrk1 : IsRankOneSingularPoint x p) (hK_zero : tmbRelCurv w p = 0)
    (hH_neg : tmbRelMeanCurv x w p < 0) :
    List.TFAE [
      IsParallellySmoothableAt x w U p,
      Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atTop,
      Tendsto (tmbPrincipalCurv1 x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbPrincipalCurv1 x w) (𝓝[U \ singularSet x] p) atTop,
      ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbDensity x w) V
    ] := by
  have hw := hpf.1.1
  have hk1_ne : tmbRelPrincipalCurv1 x w p ≠ 0 :=
    (relPrincipalCurvs_rankOne hw hpf.2 hp.1 hrk1).2.2.2.1.mp hH_neg
  have hk2_0 : tmbRelPrincipalCurv2 x w p = 0 :=
    (relPrincipalCurvs_rankOne hw hpf.2 hp.1 hrk1).2.1 hk1_ne
  tfae_have 1 → 4 := doesNotChangeSignOn_tmbDensity_of_isParallellySmoothableAt hw
  tfae_have 4 ↔ 2 := meanCurv_div_iff_density_doesNotChangeSignOn hpf hp hH_neg.ne
  tfae_have 2 ↔ 3 :=
    tendsto_meanCurv_iff_tendsto_principalCurv_of_ext
      (fun q hq ↦ tmbPrincipalCurv1_add_tmbPrincipalCurv2_on_regular hw hq)
      (by obtain ⟨V, hV, hpV, _, hext⟩ :=
            exists_nhds_smooth_extension_principalCurv2 hw hpf.2 hp.1 hrk1 hk2_0
          exact ⟨V, hV, hpV, hext⟩)
  tfae_have 2 → 1 := by
    intro hH_div
    obtain ⟨W_k, hWk, hpWk, _, hk1_cd, _⟩ :=
      exists_nhds_contDiffOn_tmbRelPrincipalCurvs hw hpf.2 hp.1 hrk1
    obtain ⟨V_k2, hVk2, hpVk2, _, hext2⟩ :=
      exists_nhds_smooth_extension_principalCurv2 hw hpf.2 hp.1 hrk1 hk2_0
    have hk2_on_U : ContinuousOn (tmbRelPrincipalCurv2 x w) U :=
      hw.contDiffOn_tmbRelMeanCurv.continuousOn.add
        ((hw.contDiffOn_tmbRelMeanCurv.continuousOn.pow 2).sub
          (hw.contDiffOn_tmbDensity.continuousOn.mul hw.contDiffOn_tmbRelCurv.continuousOn)).sqrt
    exact parallelSmoothable_of_relCurv_eq_zero_sign_and_div hpf hp hK_zero hH_neg.ne
      (hk1_cd.continuousOn.continuousAt (hWk.mem_nhds hpWk)) hk1_ne hk2_on_U
      (fun q hq ↦ (relPrincipalCurv_eq_mul_on_regular hw hq).2) ⟨V_k2, hVk2, hpVk2, hext2⟩
      (fun q hq t hKq ↦ relCurv_mul_sub_roots_eq hw hq t hKq) (tfae_4_iff_2.mpr hH_div) hH_div
  tfae_finish

/-- **Theorem 4.4 (`\label{pa2}`, case `H_Ω(p) > 0`)**: at a rank-1 singular point `p` of a
proper wavefront `(x, w)` with `K_Ω(p) = 0` and `H_Ω(p) > 0`, parallel smoothability at `p`,
divergence of `H` or `k₂` to `±∞`, and local sign-constancy of `λ_Ω` near `p` are all
equivalent. -/
theorem parallelSmoothable_rankOne_relCurv_eq_zero_pos
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hpf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hrk1 : IsRankOneSingularPoint x p) (hK_zero : tmbRelCurv w p = 0)
    (hH_pos : 0 < tmbRelMeanCurv x w p) :
    List.TFAE [
      IsParallellySmoothableAt x w U p,
      Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbMeanCurv x w) (𝓝[U \ singularSet x] p) atTop,
      Tendsto (tmbPrincipalCurv2 x w) (𝓝[U \ singularSet x] p) atBot ∨
        Tendsto (tmbPrincipalCurv2 x w) (𝓝[U \ singularSet x] p) atTop,
      ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbDensity x w) V
    ] := by
  have hw := hpf.1.1
  have hk2_ne : tmbRelPrincipalCurv2 x w p ≠ 0 :=
    (relPrincipalCurvs_rankOne hw hpf.2 hp.1 hrk1).2.2.2.2.mp hH_pos
  have hk1_0 : tmbRelPrincipalCurv1 x w p = 0 :=
    (relPrincipalCurvs_rankOne hw hpf.2 hp.1 hrk1).2.2.1 hk2_ne
  tfae_have 1 → 4 := doesNotChangeSignOn_tmbDensity_of_isParallellySmoothableAt hw
  tfae_have 4 ↔ 2 := meanCurv_div_iff_density_doesNotChangeSignOn hpf hp hH_pos.ne'
  tfae_have 2 ↔ 3 :=
    tendsto_meanCurv_iff_tendsto_principalCurv_of_ext
      (fun q hq ↦ by
        rw [add_comm]; exact tmbPrincipalCurv1_add_tmbPrincipalCurv2_on_regular hw hq)
      (by obtain ⟨V, hV, hpV, _, hext⟩ :=
            exists_nhds_smooth_extension_principalCurv1 hw hpf.2 hp.1 hrk1 hk1_0
          exact ⟨V, hV, hpV, hext⟩)
  tfae_have 2 → 1 := by
    intro hH_div
    obtain ⟨W_k, hWk, hpWk, _, _, hk2_cd⟩ :=
      exists_nhds_contDiffOn_tmbRelPrincipalCurvs hw hpf.2 hp.1 hrk1
    obtain ⟨V_k1, hVk1, hpVk1, _, hext1⟩ :=
      exists_nhds_smooth_extension_principalCurv1 hw hpf.2 hp.1 hrk1 hk1_0
    have hk1_on_U : ContinuousOn (tmbRelPrincipalCurv1 x w) U :=
      hw.contDiffOn_tmbRelMeanCurv.continuousOn.sub
        ((hw.contDiffOn_tmbRelMeanCurv.continuousOn.pow 2).sub
          (hw.contDiffOn_tmbDensity.continuousOn.mul hw.contDiffOn_tmbRelCurv.continuousOn)).sqrt
    exact parallelSmoothable_of_relCurv_eq_zero_sign_and_div hpf hp hK_zero hH_pos.ne'
      (hk2_cd.continuousOn.continuousAt (hWk.mem_nhds hpWk)) hk2_ne hk1_on_U
      (fun q hq ↦ (relPrincipalCurv_eq_mul_on_regular hw hq).1) ⟨V_k1, hVk1, hpVk1, hext1⟩
      (fun q hq t hKq ↦ by
        have h1 := relCurv_mul_sub_roots_eq hw hq t hKq
        linarith [show tmbRelCurv w q * (t - tmbRelPrincipalCurv2 x w q / tmbRelCurv w q) *
            (t - tmbRelPrincipalCurv1 x w q / tmbRelCurv w q) =
          tmbRelCurv w q * (t - tmbRelPrincipalCurv1 x w q / tmbRelCurv w q) *
            (t - tmbRelPrincipalCurv2 x w q / tmbRelCurv w q) by ring])
      (tfae_4_iff_2.mpr hH_div) hH_div
  tfae_finish

/-- **Corollary 4.2 (`\label{app}`)**: a wavefront `(x, w)` is parallelly smoothable at a
rank-1 singular point `p ∈ U ∩ Σ(x)` if and only if `λ_Ω` does not change sign on an open
neighborhood of `p`. -/
theorem isParallellySmoothableAt_rankOne_iff_doesNotChangeSignOn
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hp : p ∈ U ∩ singularSet x) (hrk1 : IsRankOneSingularPoint x p) :
    IsParallellySmoothableAt x w U p ↔
      ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ DoesNotChangeSignOn (tmbDensity x w) V := by
  refine ⟨doesNotChangeSignOn_tmbDensity_of_isParallellySmoothableAt hw, ?_⟩
  rintro ⟨V, hVU, hV, hpV, hsign⟩
  have hH_ne : tmbRelMeanCurv x w p ≠ 0 :=
    (isRankOneSingularPoint_iff_tmbRelMeanCurv_ne_zero hw hf hp.1 hp.2).mp hrk1
  obtain ⟨sH, hsH_pm, hsH_pos⟩ : ∃ sH : ℝ, (sH = 1 ∨ sH = -1) ∧ 0 < sH * tmbRelMeanCurv x w p := by
    rcases lt_or_gt_of_ne hH_ne with hn | hp'
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨sL, hsL_pm, hsL_nn⟩ :
      ∃ sL : ℝ, (sL = 1 ∨ sL = -1) ∧ ∀ q ∈ V, 0 ≤ sL * tmbDensity x w q := by
    rcases hsign with hnn | hnp
    · exact ⟨1, Or.inl rfl, fun q hq ↦ by simpa using hnn q hq⟩
    · exact ⟨-1, Or.inr rfl, fun q hq ↦ by have := hnp q hq; linarith⟩
  let c : ℝ := (sH * tmbRelMeanCurv x w p) / 2
  have hc : 0 < c := half_pos hsH_pos
  let M : ℝ := |tmbRelCurv w p| + 1
  have hM : 0 < M := by positivity
  let ε : ℝ := c / M
  have hε : 0 < ε := div_pos hc hM
  have hH_cont : ContinuousAt (fun q ↦ sH * tmbRelMeanCurv x w q) p :=
    continuousAt_const.mul
      (hw.contDiffOn_tmbRelMeanCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1))
  have hK_cont : ContinuousAt (fun q ↦ |tmbRelCurv w q|) p :=
    continuous_abs.continuousAt.comp
      (hw.contDiffOn_tmbRelCurv.continuousOn.continuousAt (hw.isOpen.mem_nhds hp.1))
  obtain ⟨rV, hrV, hrV_sub⟩ := Metric.isOpen_iff.mp hV p hpV
  obtain ⟨rH, hrH, hrH_ev⟩ :=
    Metric.eventually_nhds_iff.mp (hH_cont.eventually (lt_mem_nhds (half_lt_self hsH_pos)))
  obtain ⟨rK, hrK, hrK_ev⟩ :=
    Metric.eventually_nhds_iff.mp (hK_cont.eventually (gt_mem_nhds (lt_add_one |tmbRelCurv w p|)))
  let r : ℝ := min rV (min rH rK)
  have hr : 0 < r := lt_min hrV (lt_min hrH hrK)
  let B := Metric.ball p r
  have hBV : B ⊆ V := (Metric.ball_subset_ball (min_le_left _ _)).trans hrV_sub
  have hBU : B ⊆ U := hBV.trans hVU
  have hsHL_pm : sH * sL = 1 ∨ sH * sL = -1 := by
    rcases hsH_pm with rfl | rfl <;> rcases hsL_pm with rfl | rfl <;> simp
  have hcheck (q : ℝ²) (hq : q ∈ B) (l : ℝ) (hl_abs : |l| < ε) (hl_sign : 0 < -(sH * sL) * l) :
      Injective (fderiv ℝ (fun r ↦ x r + l • tmbNormal w r) q) := by
    change Injective (fderiv ℝ (parallelSurface x w l) q)
    rw [injective_fderiv_parallelSurface_iff hw l (hBU hq)]
    have hlam_nn : 0 ≤ sL * tmbDensity x w q := hsL_nn q (hBV hq)
    have hH_gt : c < sH * tmbRelMeanCurv x w q :=
      hrH_ev (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hq)
    have hK_lt : |tmbRelCurv w q| < M :=
      hrK_ev (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hq)
    have hl_eq : -(sH * sL) * l = |l| := by
      rcases hsHL_pm with h1 | hm1
      · have hneg : l < 0 := by rw [h1] at hl_sign; linarith
        rw [h1, abs_of_neg hneg]; ring
      · have hpos : 0 < l := by rw [hm1] at hl_sign; linarith
        rw [hm1, abs_of_pos hpos]; ring
    have hl_pos : 0 < |l| := hl_eq ▸ hl_sign
    have hid : sL * (tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q + l ^ 2 * tmbRelCurv w q) =
        sL * tmbDensity x w q + 2 * (-(sH * sL) * l) * (sH * tmbRelMeanCurv x w q) +
          sL * (l ^ 2 * tmbRelCurv w q) := by
      rcases hsH_pm with rfl | rfl <;> rcases hsL_pm with rfl | rfl <;> ring
    have hquad_bound : -(sL * (l ^ 2 * tmbRelCurv w q)) ≤ |l| * c := by
      have h1 : |sL * (l ^ 2 * tmbRelCurv w q)| = |l| * (|l| * |tmbRelCurv w q|) := by
        rw [abs_mul, abs_mul, abs_pow, sq]
        have hsL_abs : |sL| = 1 := by rcases hsL_pm with rfl | rfl <;> norm_num
        rw [hsL_abs, one_mul, mul_assoc]
      have h2 : |l| * |tmbRelCurv w q| ≤ ε * M :=
        mul_le_mul hl_abs.le hK_lt.le (abs_nonneg _) hε.le
      have h3 : ε * M = c := div_mul_cancel₀ c hM.ne'
      have h4 : -(sL * (l ^ 2 * tmbRelCurv w q)) ≤ |sL * (l ^ 2 * tmbRelCurv w q)| :=
        neg_le_abs _
      nlinarith
    have hpos : 0 < sL * (tmbDensity x w q - 2 * l * tmbRelMeanCurv x w q +
        l ^ 2 * tmbRelCurv w q) := by
      rw [hid, hl_eq]
      nlinarith
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  rcases hsHL_pm with h1 | hm1
  · exact ⟨ε, hε, B, Metric.isOpen_ball, Metric.mem_ball_self hr, hBU,
      Or.inr fun q hq l hl ↦ hcheck q hq l (abs_lt.mpr ⟨hl.1, by linarith [hl.2]⟩)
        (by rw [h1]; linarith [hl.2])⟩
  · exact ⟨ε, hε, B, Metric.isOpen_ball, Metric.mem_ball_self hr, hBU,
      Or.inl fun q hq l hl ↦ hcheck q hq l (abs_lt.mpr ⟨by linarith [hl.1], hl.2⟩)
        (by rw [hm1]; linarith [hl.1])⟩

/-- **Corollary 4.3**: if a wavefront `(x, w)` is parallelly smoothable at a rank-1
singular point `p`, then `p` is a degenerate singularity (`Dλ_Ω(p) = 0`). -/
theorem not_isNonDegenerateSingularity_of_isParallellySmoothableAt_rankOne
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hp : p ∈ U ∩ singularSet x) (hrk1 : IsRankOneSingularPoint x p)
    (hsmooth : IsParallellySmoothableAt x w U p) :
    ¬IsNonDegenerateSingularity x w p := by
  intro hdeg
  obtain ⟨V, _, hV, hpV, hsign⟩ :=
    (isParallellySmoothableAt_rankOne_iff_doesNotChangeSignOn hw hf hp hrk1).mp hsmooth
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hp.1).not.mp (fun h ↦ h.2 hp.2))
  have hlam_diff : DifferentiableAt ℝ (tmbDensity x w) p :=
    (hw.contDiffOn_tmbDensity.contDiffAt (hw.isOpen.mem_nhds hp.1)).differentiableAt (by simp)
  have hex_v : ∃ v : ℝ², fderiv ℝ (tmbDensity x w) p v ≠ 0 := by
    by_contra hall; push Not at hall; exact hdeg.2 (ContinuousLinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex_v
  let φ : ℝ → ℝ := fun t ↦ tmbDensity x w (p + t • v)
  have hline_fd : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hp0 : p + (0 : ℝ) • v = p := by simp
  have hφ_deriv : HasDerivAt φ (fderiv ℝ (tmbDensity x w) p v) 0 := by
    have hlam_fd : HasFDerivAt (tmbDensity x w) (fderiv ℝ (tmbDensity x w) p) (p + (0 : ℝ) • v) :=
      hp0.symm ▸ hlam_diff.hasFDerivAt
    exact hlam_fd.comp_hasDerivAt (0 : ℝ) hline_fd
  have hnhds : ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ V :=
    hline_fd.continuousAt.tendsto (by rw [hp0]; exact hV.mem_nhds hpV)
  rcases hsign with hnn | hnp
  · exact hv (IsLocalMin.hasDerivAt_eq_zero (by
      filter_upwards [hnhds] with t ht
      change tmbDensity x w (p + 0 • v) ≤ tmbDensity x w (p + t • v)
      simp only [zero_smul, add_zero, hlam0]; exact hnn _ ht) hφ_deriv)
  · exact hv (IsLocalMax.hasDerivAt_eq_zero (by
      filter_upwards [hnhds] with t ht
      change tmbDensity x w (p + t • v) ≤ tmbDensity x w (p + 0 • v)
      simp only [zero_smul, add_zero, hlam0]; exact hnp _ ht) hφ_deriv)

private lemma isPreconnected_ball_diff_singleton (p : ℝ²) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball p r \ {p}) := by
  have hconv : Convex ℝ (Metric.ball p r) := convex_ball p r
  have hseg_in {a b : ℝ²} (ha : a ∈ Metric.ball p r \ {p}) (hb : b ∈ Metric.ball p r \ {p})
      (h0 : p ∉ segment ℝ a b) : JoinedIn (Metric.ball p r \ {p}) a b := by
    let γ : Path a b :=
      { toFun := fun t ↦ (1 - (t : ℝ)) • a + (t : ℝ) • b
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    refine ⟨γ, fun t ↦ ?_⟩
    have ht_mem : γ t ∈ segment ℝ a b :=
      ⟨1 - (t : ℝ), t, sub_nonneg.mpr t.2.2, t.2.1, sub_add_cancel _ _, rfl⟩
    exact ⟨hconv.segment_subset ha.1 hb.1 ht_mem, fun hp_eq ↦ h0 (hp_eq ▸ ht_mem)⟩
  have hbase : p + EuclideanSpace.single 0 (r / 2) ∈ Metric.ball p r \ {p} := by
    refine ⟨?_, fun heq ↦ ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
        PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · have h1 := congrArg (fun z : ℝ² ↦ z 0) heq
      simp at h1; linarith
  have hconn : IsPathConnected (Metric.ball p r \ {p}) := by
    refine ⟨p + EuclideanSpace.single 0 (r / 2), hbase, fun y hy ↦ ?_⟩
    set x₀ := p + EuclideanSpace.single 0 (r / 2)
    by_cases h0 : p ∉ segment ℝ x₀ y
    · exact hseg_in hbase hy h0
    · push Not at h0
      let u := x₀ - p
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr hbase.2
      let w₀ : ℝ² := toLp 2 ![-(u 1), u 0]
      have hw₀_norm : ‖w₀‖ = ‖u‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
        simp [Fin.sum_univ_two, w₀, u]; ring
      have hw₀_ne : w₀ ≠ 0 := norm_ne_zero_iff.mp (hw₀_norm ▸ norm_ne_zero_iff.mpr hu_ne)
      have huw : inner ℝ u w₀ = 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, w₀, u]; ring
      let z := p + w₀
      have hz_mem : z ∈ Metric.ball p r \ {p} := by
        refine ⟨?_, fun heq ↦ hw₀_ne ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, show z - p = w₀ by simp [z], hw₀_norm]
          simpa [u, dist_eq_norm] using hbase.1
        · simpa [z] using heq
      have hz_not_x : p ∉ segment ℝ x₀ z := by
        rintro ⟨a, b, _, _, hab, hcomb⟩
        have h1 : a • u + b • w₀ = 0 := by
          have hx₀ : x₀ = p + u := by simp [u]
          have hz' : z = p + w₀ := rfl
          calc a • u + b • w₀ = (a • (p + u) + b • (p + w₀)) - (a + b) • p := by module
            _ = (a • x₀ + b • z) - (a + b) • p := by rw [← hx₀, ← hz']
            _ = 0 := by rw [hcomb, hab, one_smul, sub_self]
        have hin := congrArg (inner ℝ u) h1
        rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          huw, mul_zero, add_zero, real_inner_self_eq_norm_sq] at hin
        have ha0 :=
          (mul_eq_zero.mp hin).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne))
        rw [ha0, zero_smul, zero_add] at h1
        have hb0 := (smul_eq_zero.mp h1).resolve_right hw₀_ne
        linarith
      have hz_not_y : p ∉ segment ℝ z y := by
        rintro ⟨a, b, _, _, hab, hcomb⟩
        obtain ⟨c, d, _, _, hcd, hxy⟩ := h0
        let v := y - p
        have hxy' : c • u + d • v = 0 := by
          have hx₀ : x₀ = p + u := by simp [u]
          have hy' : y = p + v := by simp [v]
          calc c • u + d • v = (c • (p + u) + d • (p + v)) - (c + d) • p := by module
            _ = (c • x₀ + d • y) - (c + d) • p := by rw [← hx₀, ← hy']
            _ = 0 := by rw [hxy, hcd, one_smul, sub_self]
        have hzy' : a • w₀ + b • v = 0 := by
          have hz' : z = p + w₀ := rfl
          have hy' : y = p + v := by simp [v]
          calc a • w₀ + b • v = (a • (p + w₀) + b • (p + v)) - (a + b) • p := by module
            _ = (a • z + b • y) - (a + b) • p := by rw [← hz', ← hy']
            _ = 0 := by rw [hcomb, hab, one_smul, sub_self]
        have hvw : inner ℝ v w₀ = 0 := by
          have hin := congrArg (fun q : ℝ² ↦ inner ℝ q w₀) hxy'
          rw [inner_zero_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            huw, mul_zero, zero_add] at hin
          rcases mul_eq_zero.mp hin with hd0 | hvw0
          · rw [hd0, zero_smul, add_zero] at hxy'
            have hc0 := (smul_eq_zero.mp hxy').resolve_right hu_ne
            linarith
          · exact hvw0
        have hin2 := congrArg (inner ℝ w₀) hzy'
        rw [inner_zero_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm v w₀, hvw, mul_zero, add_zero, real_inner_self_eq_norm_sq] at hin2
        have ha0 :=
          (mul_eq_zero.mp hin2).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw₀_ne))
        rw [ha0, zero_smul, zero_add] at hzy'
        have hb0 := (smul_eq_zero.mp hzy').resolve_right (sub_ne_zero.mpr hy.2)
        linarith
      exact (hseg_in hbase hz_mem hz_not_x).trans (hseg_in hz_mem hy hz_not_y)
  exact hconn.isConnected.isPreconnected

/-- **Corollary 4.4**: if `p ∈ U ∩ Σ(x)` is an isolated rank-1 singularity of a
wavefront `(x, w)`, then `(x, w)` is parallelly smoothable at `p`. -/
theorem isParallellySmoothableAt_of_isolated_rankOne
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hw : IsTangentMovingBaseOn x w U) (hf : IsFrontOn x (tmbNormal w) U)
    {p : ℝ²} (hp : p ∈ U ∩ singularSet x) (hrk1 : IsRankOneSingularPoint x p)
    (hiso : ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ∀ q ∈ V, q ≠ p → q ∉ singularSet x) :
    IsParallellySmoothableAt x w U p := by
  obtain ⟨V, hVU, hV, hpV, hreg⟩ := hiso
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hV p hpV
  let B := Metric.ball p r
  let B₀ := B \ {p}
  have hlam_ne : ∀ q ∈ B₀, tmbDensity x w q ≠ 0 := fun q hq ↦
    (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hVU (hr_sub hq.1))).mp
      ⟨hVU (hr_sub hq.1), hreg q (hr_sub hq.1) hq.2⟩
  have hlam0 : tmbDensity x w p = 0 :=
    not_ne_iff.mp ((mem_diff_singularSet_iff_tmbDensity_ne_zero hw hp.1).not.mp (fun h ↦ h.2 hp.2))
  have himg := ((isPreconnected_ball_diff_singleton p hr).image (tmbDensity x w)
    (hw.contDiffOn_tmbDensity.continuousOn.mono
      ((sdiff_subset.trans hr_sub).trans hVU))).ordConnected
  have hsign : DoesNotChangeSignOn (tmbDensity x w) B := by
    by_cases hnn : ∀ q ∈ B₀, 0 < tmbDensity x w q
    · exact Or.inl fun q hq ↦ by
        by_cases hqp : q = p
        · rw [hqp, hlam0]
        · exact (hnn q ⟨hq, hqp⟩).le
    · push Not at hnn; obtain ⟨q₁, hq₁, hle₁⟩ := hnn
      have hlt₁ := lt_of_le_of_ne hle₁ (hlam_ne q₁ hq₁)
      refine Or.inr fun q hq ↦ ?_; by_cases hqp : q = p
      · simp [hqp, hlam0]
      · by_contra hgt; push Not at hgt
        obtain ⟨q₀, hq₀, h0⟩ := himg.out ⟨q₁, hq₁, rfl⟩ ⟨q, ⟨hq, hqp⟩, rfl⟩ ⟨hlt₁.le, hgt.le⟩
        exact hlam_ne q₀ hq₀ h0
  exact (isParallellySmoothableAt_rankOne_iff_doesNotChangeSignOn hw hf hp hrk1).mpr
    ⟨B, hr_sub.trans hVU, Metric.isOpen_ball, Metric.mem_ball_self hr, hsign⟩

/-! ### 3. Classical Principal Curvatures and Theorem 4.5 -/

/-- Smaller classical principal curvature `κ₋ = H - √(H² - K)` relative to `tmbNormal w`. -/
def classicalPrincipalCurv1 (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ :=
  tmbMeanCurv x w q - √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q)

/-- Larger classical principal curvature `κ₊ = H + √(H² - K)` relative to `tmbNormal w`. -/
def classicalPrincipalCurv2 (x : ℝ² → ℝ³) (w : ℝ² → (Fin 2 → ℝ³)) (q : ℝ²) : ℝ :=
  tmbMeanCurv x w q + √(tmbMeanCurv x w q ^ 2 - tmbGaussCurv x w q)

private lemma tmbPrincipalCurv_eq_classical_of_pos {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U)
    (hpos : 0 < tmbDensity x w q) :
    tmbPrincipalCurv1 x w q = classicalPrincipalCurv1 x w q ∧
      tmbPrincipalCurv2 x w q = classicalPrincipalCurv2 x w q := by
  obtain ⟨hK, hH⟩ := hw.tmbMeanCurv_eq_unitNormal hq hpos.ne'
  obtain ⟨h1, h2⟩ := (hw.tmbPrincipalCurv_eq_parametric hq hpos.ne').1 hpos
  rw [h1, h2, ParametricSurface.principalCurvMin_def, ParametricSurface.principalCurvMax_def,
    classicalPrincipalCurv1, classicalPrincipalCurv2, hK, hH,
    ite_eq_left_iff.mpr fun hn ↦ absurd hpos hn]
  exact ⟨rfl, rfl⟩

private lemma tmbPrincipalCurv_eq_classical_of_neg {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)}
    {U : Set ℝ²} (hw : IsTangentMovingBaseOn x w U) {q : ℝ²} (hq : q ∈ U)
    (hneg : tmbDensity x w q < 0) :
    tmbPrincipalCurv1 x w q = classicalPrincipalCurv2 x w q ∧
      tmbPrincipalCurv2 x w q = classicalPrincipalCurv1 x w q := by
  obtain ⟨hK, hH⟩ := hw.tmbMeanCurv_eq_unitNormal hq hneg.ne
  obtain ⟨h1, h2⟩ := (hw.tmbPrincipalCurv_eq_parametric hq hneg.ne).2 hneg
  rw [h1, h2, ParametricSurface.principalCurvMin_def, ParametricSurface.principalCurvMax_def,
    classicalPrincipalCurv1, classicalPrincipalCurv2, hK, hH,
    ite_eq_right_iff.mpr fun hp ↦ absurd hp (not_lt.mpr hneg.le), neg_sq]
  exact ⟨by ring, by ring⟩

/-- **Theorem 4.5 (`\label{ka}`)**: at a rank-1 singular point `p ∈ U ∩ Σ(x)` of a proper
wavefront `(x, w)`, one of the classical principal curvatures `κ₋, κ₊` admits a `C^∞` extension
to an open neighborhood of `p` if and only if `(x, w)` is parallelly smoothable at `p`. -/
theorem exists_smooth_extension_classicalPrincipalCurv_iff_isParallellySmoothableAt
    {x : ℝ² → ℝ³} {w : ℝ² → (Fin 2 → ℝ³)} {U : Set ℝ²}
    (hpf : IsProperFrontOn x w U) {p : ℝ²} (hp : p ∈ U ∩ singularSet x)
    (hrk1 : IsRankOneSingularPoint x p) :
    ((∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
        HasSmoothExtensionOn (classicalPrincipalCurv1 x w) (singularSet x) V) ∨
      (∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧
        HasSmoothExtensionOn (classicalPrincipalCurv2 x w) (singularSet x) V)) ↔
      IsParallellySmoothableAt x w U p := by
  have hw := hpf.1.1
  have hlam_ne : ∀ q ∈ U \ singularSet x, tmbDensity x w q ≠ 0 :=
    fun q hq ↦ (mem_diff_singularSet_iff_tmbDensity_ne_zero hw hq.1).mp hq
  constructor
  · intro hext
    rw [isParallellySmoothableAt_rankOne_iff_doesNotChangeSignOn hw hpf.2 hp hrk1]
    by_contra hno_sign; push Not at hno_sign
    have hex_seq (n : ℕ) :
        (∃ a ∈ U ∩ Metric.ball p (1 / ((n : ℝ) + 1)), tmbDensity x w a < 0) ∧
        (∃ b ∈ U ∩ Metric.ball p (1 / ((n : ℝ) + 1)), 0 < tmbDensity x w b) := by
      have hns := hno_sign (U ∩ Metric.ball p (1 / ((n : ℝ) + 1))) inter_subset_left
        (hw.isOpen.inter Metric.isOpen_ball) ⟨hp.1, Metric.mem_ball_self (by positivity)⟩
      have ⟨h1, h2⟩ : ¬(∀ q ∈ U ∩ Metric.ball p (1 / ((n : ℝ) + 1)), 0 ≤ tmbDensity x w q) ∧
          ¬(∀ q ∈ U ∩ Metric.ball p (1 / ((n : ℝ) + 1)), tmbDensity x w q ≤ 0) := not_or.mp hns
      push Not at h1 h2; exact ⟨h1, h2⟩
    choose a ha_mem ha_neg using fun n ↦ (hex_seq n).1
    choose b hb_mem hb_pos using fun n ↦ (hex_seq n).2
    have hlim_seq {s : ℕ → ℝ²} (hs : ∀ n, dist (s n) p < 1 / ((n : ℝ) + 1)) :
        Tendsto s atTop (𝓝 p) := by
      rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have h1 : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hε' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        nlinarith
      exact (hs n).trans h1
    have ha_tendsto := hlim_seq fun n ↦ (ha_mem n).2
    have hb_tendsto := hlim_seq fun n ↦ (hb_mem n).2
    have ha_reg (n : ℕ) : a n ∈ U \ singularSet x :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (ha_mem n).1).mpr (ha_neg n).ne
    have hb_reg (n : ℕ) : b n ∈ U \ singularSet x :=
      (mem_diff_singularSet_iff_tmbDensity_ne_zero hw (hb_mem n).1).mpr (hb_pos n).ne'
    have hdiv_or := (tendsto_abs_curvatures_rankOne hpf hp.1 hrk1).2.2.1
    rcases hext with ⟨V, _, hV, hpV, g, hg_cd, hg_eq⟩ | ⟨V, _, hV, hpV, g, hg_cd, hg_eq⟩
    · have hg_cont : ContinuousAt (fun q ↦ |g q|) p :=
        continuous_abs.continuousAt.comp (hg_cd.continuousOn.continuousAt (hV.mem_nhds hpV))
      have hk1_b : Tendsto (fun n ↦ |tmbPrincipalCurv1 x w (b n)|) atTop (𝓝 |g p|) :=
        (hg_cont.tendsto.comp hb_tendsto).congr' (by
          filter_upwards [hb_tendsto (hV.mem_nhds hpV)] with n hbnV
          change |g (b n)| = |tmbPrincipalCurv1 x w (b n)|
          rw [(tmbPrincipalCurv_eq_classical_of_pos hw (hb_mem n).1 (hb_pos n)).1,
            ← hg_eq (b n) ⟨hbnV, (hb_reg n).2⟩])
      have hk2_a : Tendsto (fun n ↦ |tmbPrincipalCurv2 x w (a n)|) atTop (𝓝 |g p|) :=
        (hg_cont.tendsto.comp ha_tendsto).congr' (by
          filter_upwards [ha_tendsto (hV.mem_nhds hpV)] with n hanV
          change |g (a n)| = |tmbPrincipalCurv2 x w (a n)|
          rw [(tmbPrincipalCurv_eq_classical_of_neg hw (ha_mem n).1 (ha_neg n)).2,
            ← hg_eq (a n) ⟨hanV, (ha_reg n).2⟩])
      rcases hdiv_or with h1 | h2
      · exact not_tendsto_atTop_of_tendsto_nhds hk1_b
          (h1.comp (tendsto_nhdsWithin_iff.mpr ⟨hb_tendsto, Eventually.of_forall hb_reg⟩))
      · exact not_tendsto_atTop_of_tendsto_nhds hk2_a
          (h2.comp (tendsto_nhdsWithin_iff.mpr ⟨ha_tendsto, Eventually.of_forall ha_reg⟩))
    · have hg_cont : ContinuousAt (fun q ↦ |g q|) p :=
        continuous_abs.continuousAt.comp (hg_cd.continuousOn.continuousAt (hV.mem_nhds hpV))
      have hk2_b : Tendsto (fun n ↦ |tmbPrincipalCurv2 x w (b n)|) atTop (𝓝 |g p|) :=
        (hg_cont.tendsto.comp hb_tendsto).congr' (by
          filter_upwards [hb_tendsto (hV.mem_nhds hpV)] with n hbnV
          change |g (b n)| = |tmbPrincipalCurv2 x w (b n)|
          rw [(tmbPrincipalCurv_eq_classical_of_pos hw (hb_mem n).1 (hb_pos n)).2,
            ← hg_eq (b n) ⟨hbnV, (hb_reg n).2⟩])
      have hk1_a : Tendsto (fun n ↦ |tmbPrincipalCurv1 x w (a n)|) atTop (𝓝 |g p|) :=
        (hg_cont.tendsto.comp ha_tendsto).congr' (by
          filter_upwards [ha_tendsto (hV.mem_nhds hpV)] with n hanV
          change |g (a n)| = |tmbPrincipalCurv1 x w (a n)|
          rw [(tmbPrincipalCurv_eq_classical_of_neg hw (ha_mem n).1 (ha_neg n)).1,
            ← hg_eq (a n) ⟨hanV, (ha_reg n).2⟩])
      rcases hdiv_or with h1 | h2
      · exact not_tendsto_atTop_of_tendsto_nhds hk1_a
          (h1.comp (tendsto_nhdsWithin_iff.mpr ⟨ha_tendsto, Eventually.of_forall ha_reg⟩))
      · exact not_tendsto_atTop_of_tendsto_nhds hk2_b
          (h2.comp (tendsto_nhdsWithin_iff.mpr ⟨hb_tendsto, Eventually.of_forall hb_reg⟩))
  · intro hsmooth
    obtain ⟨V₀, hV₀U, hV₀, hpV₀, hsign⟩ :=
      (isParallellySmoothableAt_rankOne_iff_doesNotChangeSignOn hw hpf.2 hp hrk1).mp hsmooth
    obtain ⟨V₁, hV₁, hpV₁, _, hext_or⟩ :=
      (hasSmoothExtensionOn_principalCurvs_rankOne hpf hp.1 hrk1).2.2
    let V := V₀ ∩ V₁
    have hVU : V ⊆ U := inter_subset_left.trans hV₀U
    rcases hsign with hlam_nn | hlam_np
    · rcases hext_or with ⟨g, hg_cd, hg_eq⟩ | ⟨g, hg_cd, hg_eq⟩
      · exact Or.inl ⟨V, hVU, hV₀.inter hV₁, ⟨hpV₀, hpV₁⟩, g, hg_cd.mono inter_subset_right,
          fun q hq ↦ by
            rw [hg_eq q ⟨hq.1.2, hq.2⟩,
              (tmbPrincipalCurv_eq_classical_of_pos hw (hVU hq.1)
                (lt_of_le_of_ne (hlam_nn q hq.1.1) (hlam_ne q ⟨hVU hq.1, hq.2⟩).symm)).1]⟩
      · exact Or.inr ⟨V, hVU, hV₀.inter hV₁, ⟨hpV₀, hpV₁⟩, g, hg_cd.mono inter_subset_right,
          fun q hq ↦ by
            rw [hg_eq q ⟨hq.1.2, hq.2⟩,
              (tmbPrincipalCurv_eq_classical_of_pos hw (hVU hq.1)
                (lt_of_le_of_ne (hlam_nn q hq.1.1) (hlam_ne q ⟨hVU hq.1, hq.2⟩).symm)).2]⟩
    · rcases hext_or with ⟨g, hg_cd, hg_eq⟩ | ⟨g, hg_cd, hg_eq⟩
      · exact Or.inr ⟨V, hVU, hV₀.inter hV₁, ⟨hpV₀, hpV₁⟩, g, hg_cd.mono inter_subset_right,
          fun q hq ↦ by
            rw [hg_eq q ⟨hq.1.2, hq.2⟩,
              (tmbPrincipalCurv_eq_classical_of_neg hw (hVU hq.1)
                (lt_of_le_of_ne (hlam_np q hq.1.1) (hlam_ne q ⟨hVU hq.1, hq.2⟩))).1]⟩
      · exact Or.inl ⟨V, hVU, hV₀.inter hV₁, ⟨hpV₀, hpV₁⟩, g, hg_cd.mono inter_subset_right,
          fun q hq ↦ by
            rw [hg_eq q ⟨hq.1.2, hq.2⟩,
              (tmbPrincipalCurv_eq_classical_of_neg hw (hVU hq.1)
                (lt_of_le_of_ne (hlam_np q hq.1.1) (hlam_ne q ⟨hVU hq.1, hq.2⟩))).2]⟩

end Papers.arxiv_2011_09511
