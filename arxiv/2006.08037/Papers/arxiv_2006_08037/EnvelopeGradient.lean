module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Ashwin Renganathan, Jeffrey Larson,
   Stefan Wild, "Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian
   Optimization", arXiv:2006.08037 (v1), https://arxiv.org/abs/2006.08037. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2006_08037.AugmentedMeanGradient
public import Papers.arxiv_2006_08037.GaussianProcess
public import Papers.arxiv_2006_08037.LookaheadAcquisition

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Envelope Theorem for Optimal Horizon Payoff and Pathwise Reparameterization

This module formalizes Danskin's envelope theorem for compact pointwise suprema at unique
maximizers, together with its specialization to the optimal horizon payoff
$g^*(\mathbf{x}_{\mathrm{next}}, T, y_{\mathrm{next}})$ and its standard normal
reparameterization $\tilde{g}^*(\mathbf{x}_{\mathrm{next}}, T, z)$, from Renganathan, Larson, and
Wild (*Recursive Two-Step Lookahead Expected Payoff for Time-Dependent Bayesian Optimization*,
`arXiv:2006.08037v1`, Sections 2–3 and Supplementary Material):

1. **General Danskin envelope theorem at a unique maximizer**:
   * `Papers.arxiv_2006_08037.hasFDerivAt_sSup_of_unique_maximizer` and
     `Papers.arxiv_2006_08037.hasDerivAt_sSup_of_unique_maximizer`: Fréchet and scalar
     differentiability of $x \mapsto \sup_{q \in \mathcal{X}} F(x, q)$ over a nonempty compact set
     $\mathcal{X}$ whenever $F(x_0, \cdot)$ attains its maximum at a unique $q^* \in \mathcal{X}$.
2. **Envelope theorem for `optimalHorizonPayoff`**:
   * `Papers.arxiv_2006_08037.hasFDerivAt_optimalHorizonPayoff` and
     `Papers.arxiv_2006_08037.hasDerivAt_optimalHorizonPayoff`: joint Fréchet derivative in
     $(\mathbf{x}_{\mathrm{next}}, y_{\mathrm{next}})$ and partial derivative in
     $x_{\mathrm{next}}$ of $g^*(\mathbf{x}_{\mathrm{next}}, T, y_{\mathrm{next}})$ via the
     Schur-complement gradient.
3. **Pathwise standard normal reparameterization**:
   * `Papers.arxiv_2006_08037.reparamOptimalHorizonPayoff`,
     `Papers.arxiv_2006_08037.reparamOptimalHorizonPayoff_eq_sSup`,
     `Papers.arxiv_2006_08037.hasFDerivAt_reparamOptimalHorizonPayoff`, and
     `Papers.arxiv_2006_08037.hasDerivAt_reparamOptimalHorizonPayoff`: cancellation of the
     predictive mean derivative $D_x \mu_n(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}})$ in the
     pathwise gradient of $\tilde{g}^*(\mathbf{x}_{\mathrm{next}}, T, z)$.

## Main declarations

* `Papers.arxiv_2006_08037.hasFDerivAt_sSup_of_unique_maximizer`,
  `Papers.arxiv_2006_08037.hasDerivAt_sSup_of_unique_maximizer`.
* `Papers.arxiv_2006_08037.hasFDerivAt_optimalHorizonPayoff`,
  `Papers.arxiv_2006_08037.hasDerivAt_optimalHorizonPayoff`.
* `Papers.arxiv_2006_08037.reparamOptimalHorizonPayoff`,
  `Papers.arxiv_2006_08037.reparamOptimalHorizonPayoff_eq_sSup`,
  `Papers.arxiv_2006_08037.hasFDerivAt_reparamOptimalHorizonPayoff`,
  `Papers.arxiv_2006_08037.hasDerivAt_reparamOptimalHorizonPayoff`.

## Source correspondence

* Sections 2–3 and Supplementary Material (`neurips_2020.tex`): differentiation of
  $g^*(\mathbf{x}_{j+1}, T, y_{j+1}) = \max_{\mathbf{x}_q \in \mathcal{X}}
  \mu_{j+1}(\mathbf{x}_q, T \mid y_{j+1}, \mathbf{x}_{j+1})$ at an optimal horizon action
  $\mathbf{x}_q^*$ via Danskin's envelope theorem and standard normal reparameterization.

## Formalization notes

None in the envelope-theorem and reparameterization identities formalized here; all results are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2006_08037

open Set
open scoped Matrix Topology

section EnvelopeTheorem

private lemma mvt_ball_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {L : E →L[ℝ] ℝ} {x₀ x : E} {r ε : ℝ}
    (hr : 0 < r) (hx : x ∈ Metric.ball x₀ r)
    (hf : ∀ y ∈ Metric.ball x₀ r, HasFDerivAt f (f' y) y)
    (hb : ∀ y ∈ Metric.ball x₀ r, ‖f' y - L‖ ≤ ε) :
    f x - f x₀ - L (x - x₀) ≤ ε * ‖x - x₀‖ := by
  have hg_deriv : ∀ y ∈ Metric.ball x₀ r,
      HasFDerivWithinAt (fun z ↦ f z - L z) (f' y - L) (Metric.ball x₀ r) y :=
    fun y hy ↦ ((hf y hy).sub L.hasFDerivAt).hasFDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (hs := convex_ball x₀ r) hg_deriv hb (Metric.mem_ball_self hr) hx
  have hdiff : (f x - L x) - (f x₀ - L x₀) = f x - f x₀ - L (x - x₀) := by
    rw [map_sub]
    ring
  rw [hdiff, Real.norm_eq_abs] at hmvt
  exact (abs_le.mp hmvt).2

private lemma uniform_cont_compact_ball {E X : Type*}
    [NormedAddCommGroup E] [TopologicalSpace X]
    {F : E → X → ℝ} {Xset : Set X} {x₀ : E} {r η : ℝ}
    (hr : 0 < r) (hX_comp : IsCompact Xset) (hη : 0 < η)
    (hcont : ContinuousOn F.uncurry (Metric.ball x₀ r ×ˢ Xset)) :
    ∃ U ∈ 𝓝 x₀, U ⊆ Metric.ball x₀ r ∧
      ∀ x ∈ U, ∀ q ∈ Xset, |F x q - F x₀ q| < η := by
  have hpt : ∀ q ∈ Xset, ∃ A ∈ 𝓝 x₀, ∃ B ∈ 𝓝[Xset] q,
      ∀ x ∈ A, ∀ q' ∈ B, |F x q' - F x₀ q'| < η := by
    intro q hq
    have hc_diff : ContinuousWithinAt
        (fun p : E × X ↦ |F p.1 p.2 - F x₀ p.2|)
        (Metric.ball x₀ r ×ˢ Xset) (x₀, q) := by
      have h1 : ContinuousWithinAt (fun p : E × X ↦ F p.1 p.2)
          (Metric.ball x₀ r ×ˢ Xset) (x₀, q) :=
        hcont (x₀, q) ⟨Metric.mem_ball_self hr, hq⟩
      have h2 : ContinuousWithinAt (fun p : E × X ↦ F x₀ p.2)
          (Metric.ball x₀ r ×ˢ Xset) (x₀, q) :=
        (hcont.uncurry_left x₀ (Metric.mem_ball_self hr) q hq).comp
          continuousWithinAt_snd (fun _ hp ↦ hp.2)
      exact (h1.sub h2).abs
    have hball : Metric.ball (0 : ℝ) η ∈
        𝓝 |F (x₀, q).1 (x₀, q).2 - F x₀ (x₀, q).2| := by
      simpa using Metric.ball_mem_nhds (0 : ℝ) hη
    have hmem_nhds := hc_diff.preimage_mem_nhdsWithin hball
    rw [nhdsWithin_prod_eq,
      Metric.isOpen_ball.nhdsWithin_eq (Metric.mem_ball_self hr)] at hmem_nhds
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hmem_nhds
    exact ⟨A, hA, B, hB, fun x hx q' hq' ↦ by
      simpa [Real.dist_eq] using hAB (Set.mk_mem_prod hx hq')⟩
  choose! A hA B hB hAB using hpt
  obtain ⟨t, ht_sub, ht_cov⟩ := hX_comp.elim_nhdsWithin_subcover B hB
  refine ⟨Metric.ball x₀ r ∩ ⋂ q ∈ t, A q,
    Filter.inter_mem (Metric.ball_mem_nhds x₀ hr)
      ((Filter.biInter_finset_mem t).mpr fun q hq ↦ hA q (ht_sub q hq)),
    Set.inter_subset_left, fun x hx q' hq' ↦ ?_⟩
  obtain ⟨q, hqt, hq'B⟩ := Set.mem_iUnion₂.mp (ht_cov hq')
  exact hAB q (ht_sub q hqt) x (Set.mem_iInter₂.mp hx.2 q hqt) q' hq'B

/-- Envelope theorem (Danskin's theorem) at a unique maximizer: if $\mathcal{X}$ is nonempty
and compact, $F$ is jointly continuous on a neighborhood of $x_0$ times $\mathcal{X}$, $F(\cdot,
q)$ is Fréchet differentiable near $x_0$ with derivative $F'(x, q)$ continuous at $(x_0, q^*)$, and
$q^* \in \mathcal{X}$ is the unique maximizer of $F(x_0, \cdot)$ on $\mathcal{X}$, then
$V(x) = \sup_{q \in \mathcal{X}} F(x, q)$ is Fréchet differentiable at $x_0$ with derivative
$F'(x_0, q^*)$. -/
theorem hasFDerivAt_sSup_of_unique_maximizer {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    {F : E → X → ℝ} {F' : E → X → E →L[ℝ] ℝ} {Xset : Set X} {x₀ : E} {qStar : X}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hq_mem : qStar ∈ Xset) (hq_max : IsMaxOn (F x₀) Xset qStar)
    (hq_uniq : ∀ q ∈ Xset, F x₀ q = F x₀ qStar → q = qStar)
    (hF_cont : ∃ U ∈ 𝓝 x₀, ContinuousOn F.uncurry (U ×ˢ Xset))
    (hF_deriv : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ q ∈ Xset,
      HasFDerivAt (fun y ↦ F y q) (F' x q) x)
    (hF'_cont : ContinuousAt (fun p : E × X ↦ F' p.1 p.2) (x₀, qStar)) :
    HasFDerivAt (fun x ↦ sSup ((F x) '' Xset)) (F' x₀ qStar) x₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨U₁, hU₁, hcont⟩ := hF_cont
  obtain ⟨U₂, hU₂, hderiv⟩ := hF_deriv
  set L : E →L[ℝ] ℝ := F' x₀ qStar
  have hV₀ : sSup ((F x₀) '' Xset) = F x₀ qStar :=
    (hq_max.isLUB hq_mem).csSup_eq ⟨_, Set.mem_image_of_mem _ hq_mem⟩
  have hL_fderiv : HasFDerivAt (fun y ↦ F y qStar) L x₀ :=
    hderiv x₀ (mem_of_mem_nhds hU₂) qStar hq_mem
  have hev_low : ∀ᶠ x in 𝓝 x₀,
      ‖F x qStar - F x₀ qStar - L (x - x₀)‖ ≤ ε * ‖x - x₀‖ :=
    (hasFDerivAt_iff_isLittleO.mp hL_fderiv).bound hε
  have hF'_ball : (fun p : E × X ↦ F' p.1 p.2) ⁻¹' Metric.closedBall L ε ∈ 𝓝 (x₀, qStar) :=
    hF'_cont.preimage_mem_nhds (Metric.closedBall_mem_nhds L hε)
  obtain ⟨U₃, hU₃, W₁, hW₁, hU₃W₁⟩ := mem_nhds_prod_iff.mp hF'_ball
  obtain ⟨W, hW_sub, hW_open, hqStar_W⟩ := mem_nhds_iff.mp hW₁
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU₁ (Filter.inter_mem hU₂ hU₃))
  have hr_U₁ : Metric.ball x₀ r ⊆ U₁ := fun x hx ↦ (hr_sub hx).1
  have hr_U₂ : Metric.ball x₀ r ⊆ U₂ := fun x hx ↦ (hr_sub hx).2.1
  have hr_U₃ : Metric.ball x₀ r ⊆ U₃ := fun x hx ↦ (hr_sub hx).2.2
  have hmvt_W : ∀ x ∈ Metric.ball x₀ r, ∀ q ∈ Xset ∩ W,
      F x q ≤ sSup ((F x₀) '' Xset) + L (x - x₀) + ε * ‖x - x₀‖ := by
    intro x hx q hq
    have h1 := mvt_ball_sub_le hr hx (fun y hy ↦ hderiv y (hr_U₂ hy) q hq.1)
      (fun y hy ↦ by
        have hmem : (y, q) ∈ (fun p : E × X ↦ F' p.1 p.2) ⁻¹' Metric.closedBall L ε :=
          hU₃W₁ ⟨hr_U₃ hy, hW_sub hq.2⟩
        exact dist_eq_norm (F' y q) L ▸ Metric.mem_closedBall.mp hmem)
    have h2 : F x₀ q ≤ sSup ((F x₀) '' Xset) := by
      rw [hV₀]
      exact hq_max hq.1
    linarith
  have hev_up : ∀ᶠ x in 𝓝 x₀,
      sSup ((F x) '' Xset) ≤ sSup ((F x₀) '' Xset) + L (x - x₀) + ε * ‖x - x₀‖ := by
    set K' : Set X := Xset \ W
    have hK'_comp : IsCompact K' := hX_comp.diff hW_open
    rcases Set.eq_empty_or_nonempty K' with hK'_empty | hK'_ne
    · refine Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx ↦ ?_
      obtain ⟨q_x, hq_x, hmax_x⟩ :=
        hX_comp.exists_isMaxOn hX_ne (hcont.uncurry_left x (hr_U₁ hx))
      have hVx : sSup ((F x) '' Xset) = F x q_x :=
        (hmax_x.isLUB hq_x).csSup_eq ⟨_, Set.mem_image_of_mem _ hq_x⟩
      have hq_x_W : q_x ∈ W := by
        by_contra hnot
        have hmem : q_x ∈ K' := ⟨hq_x, hnot⟩
        rw [hK'_empty] at hmem
        exact hmem
      rw [hVx]
      exact hmvt_W x hx q_x ⟨hq_x, hq_x_W⟩
    · have hcont₀ : ContinuousOn (F x₀) K' :=
        (hcont.uncurry_left x₀ (mem_of_mem_nhds hU₁)).mono Set.sdiff_subset
      obtain ⟨q₁, hq₁, hmax₁⟩ := hK'_comp.exists_isMaxOn hK'_ne hcont₀
      have hq₁_ne : q₁ ≠ qStar := fun h ↦ hq₁.2 (h ▸ hqStar_W)
      have hq₁_lt : F x₀ q₁ < F x₀ qStar :=
        lt_of_le_of_ne (hq_max hq₁.1) (fun h ↦ hq₁_ne (hq_uniq q₁ hq₁.1 h))
      set η : ℝ := (F x₀ qStar - F x₀ q₁) / 3
      have hη : 0 < η := by positivity
      obtain ⟨U_unif, hU_unif, hU_sub, hU_bound⟩ := uniform_cont_compact_ball hr hX_comp hη
        (hcont.mono (Set.prod_mono_left hr_U₁))
      refine Filter.eventually_of_mem hU_unif fun x hx ↦ ?_
      obtain ⟨q_x, hq_x, hmax_x⟩ :=
        hX_comp.exists_isMaxOn hX_ne (hcont.uncurry_left x (hr_U₁ (hU_sub hx)))
      have hVx : sSup ((F x) '' Xset) = F x q_x :=
        (hmax_x.isLUB hq_x).csSup_eq ⟨_, Set.mem_image_of_mem _ hq_x⟩
      have hq_x_W : q_x ∈ W := by
        by_contra hnot
        have h1 : F x q_x < F x₀ q_x + η := by
          linarith [(abs_lt.mp (hU_bound x hx q_x hq_x)).2]
        have h2 : F x₀ q_x ≤ F x₀ q₁ := hmax₁ ⟨hq_x, hnot⟩
        have h3 : F x₀ qStar - η < F x qStar := by
          linarith [(abs_lt.mp (hU_bound x hx qStar hq_mem)).1]
        have h4 : F x qStar ≤ F x q_x := hmax_x hq_mem
        have hη_eq : 3 * η = F x₀ qStar - F x₀ q₁ := by ring
        linarith
      rw [hVx]
      exact hmvt_W x (hU_sub hx) q_x ⟨hq_x, hq_x_W⟩
  filter_upwards [Filter.eventually_of_mem hU₁ fun x hx ↦ hx, hev_low, hev_up]
    with x hxU₁ hlow hup
  have hle : F x qStar ≤ sSup ((F x) '' Xset) :=
    le_csSup (hX_comp.image_of_continuousOn (hcont.uncurry_left x hxU₁)).bddAbove
      ⟨qStar, hq_mem, rfl⟩
  rw [Real.norm_eq_abs, abs_le]
  rw [Real.norm_eq_abs, abs_le] at hlow
  refine ⟨?_, ?_⟩ <;> linarith

/-- Scalar envelope theorem at a unique maximizer: if $\mathcal{X}$ is nonempty and compact,
$F : \mathbb{R} \times \mathcal{X} \to \mathbb{R}$ is jointly continuous near $x_0$, $F(\cdot, q)$
is differentiable near $x_0$ with derivative $F'(x, q)$ continuous at $(x_0, q^*)$, and $q^* \in
\mathcal{X}$ is the unique maximizer of $F(x_0, \cdot)$ on $\mathcal{X}$, then $V(x) =
\sup_{q \in \mathcal{X}} F(x, q)$ has derivative $F'(x_0, q^*)$ at $x_0$. -/
theorem hasDerivAt_sSup_of_unique_maximizer {X : Type*} [TopologicalSpace X]
    {F : ℝ → X → ℝ} {F' : ℝ → X → ℝ} {Xset : Set X} {x₀ : ℝ} {qStar : X}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    (hq_mem : qStar ∈ Xset) (hq_max : IsMaxOn (F x₀) Xset qStar)
    (hq_uniq : ∀ q ∈ Xset, F x₀ q = F x₀ qStar → q = qStar)
    (hF_cont : ∃ U ∈ 𝓝 x₀, ContinuousOn F.uncurry (U ×ˢ Xset))
    (hF_deriv : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ q ∈ Xset,
      HasDerivAt (fun y ↦ F y q) (F' x q) x)
    (hF'_cont : ContinuousAt (fun p : ℝ × X ↦ F' p.1 p.2) (x₀, qStar)) :
    HasDerivAt (fun x ↦ sSup ((F x) '' Xset)) (F' x₀ qStar) x₀ := by
  let L : ℝ → X → ℝ →L[ℝ] ℝ :=
    fun x q ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' x q)
  obtain ⟨U, hU, hderiv⟩ := hF_deriv
  have hL_deriv : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ q ∈ Xset,
      HasFDerivAt (fun y ↦ F y q) (L x q) x :=
    ⟨U, hU, fun x hx q hq ↦ (hderiv x hx q hq).hasFDerivAt⟩
  have hL_cont : ContinuousAt (fun p : ℝ × X ↦ L p.1 p.2) (x₀, qStar) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.continuousAt.comp hF'_cont
  have hfderiv := hasFDerivAt_sSup_of_unique_maximizer hX_ne hX_comp hq_mem hq_max hq_uniq
    hF_cont hL_deriv hL_cont
  simpa [L] using hfderiv.hasDerivAt

private lemma continuous_finsetSum {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_gpPosteriorCov_prod {E T : Type*} [TopologicalSpace E]
    {k : (E × T) → (E × T) → ℝ} (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (tNext T_hor : T)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : E × E ↦ k (p.2, T_hor) (p.1, tNext))) :
    Continuous
      (fun p : E × E ↦ gpPosteriorCov k noiseVar pts (p.2, T_hor) (p.1, tNext)) := by
  have heq : (fun p : E × E ↦ gpPosteriorCov k noiseVar pts (p.2, T_hor) (p.1, tNext)) =
      fun p : E × E ↦ k (p.2, T_hor) (p.1, tNext) -
        ∑ i : Fin n, k (p.2, T_hor) (pts i) *
          ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts p.1 tNext) i := by
    ext p
    simp [gpPosteriorCov_apply, dotProduct, crossCovVec_apply]
  rw [heq]
  refine hk_joint.sub (continuous_finsetSum Finset.univ fun i _ ↦ ?_)
  refine (hk_left (pts i)).comp continuous_snd |>.mul ?_
  have hvec : Continuous (fun x ↦
      ((noisyCovMatrix k noiseVar pts)⁻¹ *ᵥ crossCovVec k pts x tNext) i) := by
    simp_rw [Matrix.mulVec, dotProduct, crossCovVec_apply]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (hk_right (pts j))
  exact hvec.comp continuous_fst

private lemma continuousOn_augmentedHorizonMean_prod {E T : Type*}
    [NormedAddCommGroup E]
    {k : (E × T) → (E × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {U Xset : Set E}
    (hU_pos : ∀ x ∈ U, 0 < gpObsVar k noiseVar pts x tNext)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hcov_prod : Continuous
      (fun p : E × E ↦ gpPosteriorCov k noiseVar pts (p.2, T_hor) (p.1, tNext)))
    (hs2_on : ContinuousOn (fun x ↦ gpObsVar k noiseVar pts x tNext) U)
    (hμ_on : ContinuousOn (fun x ↦ gpPosteriorMean k noiseVar pts obs x tNext) U) :
    ContinuousOn
      (Function.uncurry
        (fun (p : E × ℝ) (xq : E) ↦
          augmentedHorizonMean k noiseVar pts obs tNext T_hor p.1 p.2 xq))
      ((U ×ˢ Set.univ) ×ˢ Xset) := by
  have heq : Set.EqOn
      (Function.uncurry
        (fun (p : E × ℝ) (xq : E) ↦
          augmentedHorizonMean k noiseVar pts obs tNext T_hor p.1 p.2 xq))
      (fun q : (E × ℝ) × E ↦ gpPosteriorMean k noiseVar pts obs q.2 T_hor +
        (gpPosteriorCov k noiseVar pts (q.2, T_hor) (q.1.1, tNext) /
          gpObsVar k noiseVar pts q.1.1 tNext) *
          (q.1.2 - gpPosteriorMean k noiseVar pts obs q.1.1 tNext))
      ((U ×ˢ Set.univ) ×ˢ Xset) := by
    rintro ⟨⟨x, y⟩, xq⟩ ⟨⟨hxU, -⟩, -⟩
    exact gpPosteriorMean_snoc_eq hk hK obs (hU_pos x hxU) xq T_hor y
  refine ContinuousOn.congr ?_ heq
  have h1 : ContinuousOn (fun q : (E × ℝ) × E ↦ gpPosteriorMean k noiseVar pts obs q.2 T_hor)
      ((U ×ˢ Set.univ) ×ˢ Xset) :=
    (continuous_gpPosteriorMean T_hor hk_left noiseVar pts obs).continuousOn.comp
      continuousOn_snd (fun _ h ↦ h.2)
  have h2 : ContinuousOn
      (fun q : (E × ℝ) × E ↦ gpPosteriorCov k noiseVar pts (q.2, T_hor) (q.1.1, tNext))
      ((U ×ˢ Set.univ) ×ˢ Xset) :=
    hcov_prod.continuousOn.comp (continuousOn_fst.fst.prodMk continuousOn_snd)
      (fun _ _ ↦ Set.mem_univ _)
  have h3 : ContinuousOn (fun q : (E × ℝ) × E ↦ gpObsVar k noiseVar pts q.1.1 tNext)
      ((U ×ˢ Set.univ) ×ˢ Xset) :=
    hs2_on.comp continuousOn_fst.fst (fun _ h ↦ h.1.1)
  have h4 : ContinuousOn
      (fun q : (E × ℝ) × E ↦ q.1.2 - gpPosteriorMean k noiseVar pts obs q.1.1 tNext)
      ((U ×ˢ Set.univ) ×ˢ Xset) :=
    continuousOn_fst.snd.sub (hμ_on.comp continuousOn_fst.fst (fun _ h ↦ h.1.1))
  exact h1.add ((h2.div h3 (fun _ h ↦ (hU_pos _ h.1.1).ne')).mul h4)

private noncomputable def augMeanJointDeriv {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : (E × T) → (E × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (obs : Fin n → ℝ) (tNext T_hor : T)
    (c' : E → E → E →L[ℝ] ℝ) (s2' : E → E →L[ℝ] ℝ) (μ' : E → E →L[ℝ] ℝ)
    (p : E × ℝ) (xq : E) : (E × ℝ) →L[ℝ] ℝ :=
  (((p.2 - gpPosteriorMean k noiseVar pts obs p.1 tNext) /
        gpObsVar k noiseVar pts p.1 tNext ^ 2) •
        (gpObsVar k noiseVar pts p.1 tNext • c' p.1 xq -
          gpPosteriorCov k noiseVar pts (xq, T_hor) (p.1, tNext) • s2' p.1) -
      (gpPosteriorCov k noiseVar pts (xq, T_hor) (p.1, tNext) /
        gpObsVar k noiseVar pts p.1 tNext) • μ' p.1).comp
      (ContinuousLinearMap.fst ℝ E ℝ) +
    (gpPosteriorCov k noiseVar pts (xq, T_hor) (p.1, tNext) /
      gpObsVar k noiseVar pts p.1 tNext) • ContinuousLinearMap.snd ℝ E ℝ

private lemma continuousAt_augMeanJointDeriv {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : (E × T) → (E × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (x₀ : E) (y₀ : ℝ) (xqStar : E)
    (hs₀ : 0 < gpObsVar k noiseVar pts x₀ tNext)
    (hcov_prod : Continuous
      (fun p : E × E ↦ gpPosteriorCov k noiseVar pts (p.2, T_hor) (p.1, tNext)))
    (hs2_ca₀ : ContinuousAt (fun y ↦ gpObsVar k noiseVar pts y tNext) x₀)
    (hμ_ca₀ : ContinuousAt (fun y ↦ gpPosteriorMean k noiseVar pts obs y tNext) x₀)
    {c' : E → E → E →L[ℝ] ℝ}
    (hc'_cont : ContinuousAt (fun p : E × E ↦ c' p.1 p.2) (x₀, xqStar))
    {s2' : E → E →L[ℝ] ℝ} (hs2'_cont : ContinuousAt s2' x₀)
    {μ' : E → E →L[ℝ] ℝ} (hμ'_cont : ContinuousAt μ' x₀) :
    ContinuousAt
      (fun q : (E × ℝ) × E ↦ augMeanJointDeriv k noiseVar pts obs tNext T_hor c' s2' μ' q.1 q.2)
      ((x₀, y₀), xqStar) := by
  have hfst_x : ContinuousAt (fun q : (E × ℝ) × E ↦ q.1.1) ((x₀, y₀), xqStar) :=
    continuousAt_fst.fst
  have hfst_y : ContinuousAt (fun q : (E × ℝ) × E ↦ q.1.2) ((x₀, y₀), xqStar) :=
    continuousAt_fst.snd
  have hpair : ContinuousAt (fun q : (E × ℝ) × E ↦ (q.1.1, q.2)) ((x₀, y₀), xqStar) :=
    hfst_x.prodMk continuousAt_snd
  have hcov_ca : ContinuousAt
      (fun q : (E × ℝ) × E ↦ gpPosteriorCov k noiseVar pts (q.2, T_hor) (q.1.1, tNext))
      ((x₀, y₀), xqStar) :=
    hcov_prod.continuousAt.comp_of_eq hpair rfl
  have hs2_ca : ContinuousAt
      (fun q : (E × ℝ) × E ↦ gpObsVar k noiseVar pts q.1.1 tNext)
      ((x₀, y₀), xqStar) :=
    hs2_ca₀.comp_of_eq hfst_x rfl
  have hμ_ca : ContinuousAt
      (fun q : (E × ℝ) × E ↦ gpPosteriorMean k noiseVar pts obs q.1.1 tNext)
      ((x₀, y₀), xqStar) :=
    hμ_ca₀.comp_of_eq hfst_x rfl
  have hc'_ca : ContinuousAt (fun q : (E × ℝ) × E ↦ c' q.1.1 q.2) ((x₀, y₀), xqStar) :=
    hc'_cont.comp_of_eq hpair rfl
  have hs2'_ca : ContinuousAt (fun q : (E × ℝ) × E ↦ s2' q.1.1) ((x₀, y₀), xqStar) :=
    hs2'_cont.comp_of_eq hfst_x rfl
  have hμ'_ca : ContinuousAt (fun q : (E × ℝ) × E ↦ μ' q.1.1) ((x₀, y₀), xqStar) :=
    hμ'_cont.comp_of_eq hfst_x rfl
  have hcomp_fst : Continuous
      (fun L : E →L[ℝ] ℝ ↦ L.comp (ContinuousLinearMap.fst ℝ E ℝ)) :=
    (ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (ContinuousLinearMap.fst ℝ E ℝ)
      |>.continuous
  dsimp only [augMeanJointDeriv]
  refine (hcomp_fst.continuousAt.comp ?_).add ?_
  · refine (((hfst_y.sub hμ_ca).div (hs2_ca.pow 2) (pow_ne_zero 2 hs₀.ne')).smul
      ((hs2_ca.smul hc'_ca).sub (hcov_ca.smul hs2'_ca))).sub ?_
    exact (hcov_ca.div hs2_ca hs₀.ne').smul hμ'_ca
  · exact (hcov_ca.div hs2_ca hs₀.ne').smul continuousAt_const

/-- Envelope theorem (joint Fréchet derivative in $(x_{\mathrm{next}}, y_{\mathrm{next}})$) for
`optimalHorizonPayoff` at a unique horizon maximizer $\mathbf{x}_q^* \in \mathcal{X}$. -/
theorem hasFDerivAt_optimalHorizonPayoff {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : (E × T) → (E × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set E}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {x₀ : E} {y₀ : ℝ} (hs₀ : 0 < gpObsVar k noiseVar pts x₀ tNext)
    {xqStar : E} (hxq_mem : xqStar ∈ Xset)
    (hxq_max : IsMaxOn
      (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y₀ xq)
      Xset xqStar)
    (hxq_uniq : ∀ xq ∈ Xset,
      augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y₀ xq =
        augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y₀ xqStar →
      xq = xqStar)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : E × E ↦ k (p.2, T_hor) (p.1, tNext)))
    {c' : E → E → E →L[ℝ] ℝ}
    (hc' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ xq ∈ Xset,
      HasFDerivAt (fun y ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (y, tNext)) (c' x xq) x)
    (hc'_cont : ContinuousAt (fun p : E × E ↦ c' p.1 p.2) (x₀, xqStar))
    {s2' : E → E →L[ℝ] ℝ}
    (hs2' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
      HasFDerivAt (fun y ↦ gpObsVar k noiseVar pts y tNext) (s2' x) x)
    (hs2'_cont : ContinuousAt s2' x₀)
    {μ' : E → E →L[ℝ] ℝ}
    (hμ' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
      HasFDerivAt (fun y ↦ gpPosteriorMean k noiseVar pts obs y tNext) (μ' x) x)
    (hμ'_cont : ContinuousAt μ' x₀) :
    HasFDerivAt
      (fun p : E × ℝ ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset p.1 p.2)
      ((((y₀ - gpPosteriorMean k noiseVar pts obs x₀ tNext) /
            gpObsVar k noiseVar pts x₀ tNext ^ 2) •
            (gpObsVar k noiseVar pts x₀ tNext • c' x₀ xqStar -
              gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) • s2' x₀) -
          (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
            gpObsVar k noiseVar pts x₀ tNext) • μ' x₀).comp
          (ContinuousLinearMap.fst ℝ E ℝ) +
        (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
          gpObsVar k noiseVar pts x₀ tNext) • ContinuousLinearMap.snd ℝ E ℝ)
      (x₀, y₀) := by
  simp_rw [optimalHorizonPayoff_def]
  obtain ⟨U₂, hU₂, hc_d⟩ := hc'
  obtain ⟨U₃, hU₃, hs2_d⟩ := hs2'
  obtain ⟨U₄, hU₄, hμ_d⟩ := hμ'
  have hs_ev : {x | 0 < gpObsVar k noiseVar pts x tNext} ∈ 𝓝 x₀ :=
    (hs2_d x₀ (mem_of_mem_nhds hU₃)).continuousAt.eventually (Ioi_mem_nhds hs₀)
  let U : Set E := U₂ ∩ (U₃ ∩ U₄) ∩ {x | 0 < gpObsVar k noiseVar pts x tNext}
  have hU_nhds : U ∈ 𝓝 x₀ :=
    Filter.inter_mem (Filter.inter_mem hU₂ (Filter.inter_mem hU₃ hU₄)) hs_ev
  have hx₀U : x₀ ∈ U := mem_of_mem_nhds hU_nhds
  have hU_pos : ∀ x ∈ U, 0 < gpObsVar k noiseVar pts x tNext := fun _ hx ↦ hx.2
  have hU_2 : U ⊆ U₂ := fun _ hx ↦ hx.1.1
  have hU_3 : U ⊆ U₃ := fun _ hx ↦ hx.1.2.1
  have hU_4 : U ⊆ U₄ := fun _ hx ↦ hx.1.2.2
  have hcov_prod : Continuous
      (fun p : E × E ↦ gpPosteriorCov k noiseVar pts (p.2, T_hor) (p.1, tNext)) :=
    continuous_gpPosteriorCov_prod noiseVar pts tNext T_hor hk_left hk_right hk_joint
  let F : (E × ℝ) → E → ℝ := fun p xq ↦
    augmentedHorizonMean k noiseVar pts obs tNext T_hor p.1 p.2 xq
  let F' : (E × ℝ) → E → (E × ℝ) →L[ℝ] ℝ :=
    augMeanJointDeriv k noiseVar pts obs tNext T_hor c' s2' μ'
  have hF_cont : ∃ V ∈ 𝓝 (x₀, y₀), ContinuousOn F.uncurry (V ×ˢ Xset) :=
    ⟨U ×ˢ Set.univ, prod_mem_nhds hU_nhds Filter.univ_mem,
      continuousOn_augmentedHorizonMean_prod hk noiseVar pts hK obs tNext T_hor hU_pos
        hk_left hcov_prod
        (fun x hx ↦ (hs2_d x (hU_3 hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hμ_d x (hU_4 hx)).continuousAt.continuousWithinAt)⟩
  have hF_deriv : ∃ V ∈ 𝓝 (x₀, y₀), ∀ p ∈ V, ∀ xq ∈ Xset,
      HasFDerivAt (fun q : E × ℝ ↦ F q xq) (F' p xq) p := by
    refine ⟨U ×ˢ Set.univ, prod_mem_nhds hU_nhds Filter.univ_mem, fun p hp xq hxq ↦ ?_⟩
    have hd := hasFDerivAt_augmentedHorizonMean_prod hk noiseVar pts hK obs tNext T_hor
      (x₀ := p.1) (y₀ := p.2) xq
      (hU_pos p.1 hp.1) (hc_d p.1 (hU_2 hp.1) xq hxq) (hs2_d p.1 (hU_3 hp.1))
      (hμ_d p.1 (hU_4 hp.1))
    exact hd.congr_fderiv (by simp [F', augMeanJointDeriv])
  have hF'_cont : ContinuousAt (fun q : (E × ℝ) × E ↦ F' q.1 q.2) ((x₀, y₀), xqStar) :=
    continuousAt_augMeanJointDeriv k noiseVar pts obs tNext T_hor x₀ y₀ xqStar hs₀ hcov_prod
      (hs2_d x₀ (hU_3 hx₀U)).continuousAt (hμ_d x₀ (hU_4 hx₀U)).continuousAt
      hc'_cont hs2'_cont hμ'_cont
  have hres : HasFDerivAt (fun p : E × ℝ ↦ sSup ((F p) '' Xset)) (F' (x₀, y₀) xqStar) (x₀, y₀) :=
    hasFDerivAt_sSup_of_unique_maximizer (F := F) (F' := F')
      hX_ne hX_comp hxq_mem hxq_max hxq_uniq hF_cont hF_deriv hF'_cont
  exact hres.congr_fderiv (by simp [F', augMeanJointDeriv])

/-- Scalar envelope theorem for `xNext ↦ optimalHorizonPayoff ... xNext y₀` at fixed `y₀` and
unique horizon maximizer $\mathbf{x}_q^* \in \mathcal{X}$. -/
theorem hasDerivAt_optimalHorizonPayoff {T : Type*}
    {k : (ℝ × T) → (ℝ × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set ℝ}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {x₀ : ℝ} (y₀ : ℝ) (hs₀ : 0 < gpObsVar k noiseVar pts x₀ tNext)
    {xqStar : ℝ} (hxq_mem : xqStar ∈ Xset)
    (hxq_max : IsMaxOn
      (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y₀ xq)
      Xset xqStar)
    (hxq_uniq : ∀ xq ∈ Xset,
      augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y₀ xq =
        augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀ y₀ xqStar →
      xq = xqStar)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : ℝ × ℝ ↦ k (p.2, T_hor) (p.1, tNext)))
    {c' : ℝ → ℝ → ℝ}
    (hc' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ xq ∈ Xset,
      HasDerivAt (fun y ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (y, tNext)) (c' x xq) x)
    (hc'_cont : ContinuousAt (fun p : ℝ × ℝ ↦ c' p.1 p.2) (x₀, xqStar))
    {s2' : ℝ → ℝ}
    (hs2' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
      HasDerivAt (fun y ↦ gpObsVar k noiseVar pts y tNext) (s2' x) x)
    (hs2'_cont : ContinuousAt s2' x₀)
    {μ' : ℝ → ℝ}
    (hμ' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
      HasDerivAt (fun y ↦ gpPosteriorMean k noiseVar pts obs y tNext) (μ' x) x)
    (hμ'_cont : ContinuousAt μ' x₀) :
    HasDerivAt
      (fun x ↦ optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x y₀)
      (((c' x₀ xqStar * gpObsVar k noiseVar pts x₀ tNext -
          gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) * s2' x₀) /
          gpObsVar k noiseVar pts x₀ tNext ^ 2) *
          (y₀ - gpPosteriorMean k noiseVar pts obs x₀ tNext) -
        (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
          gpObsVar k noiseVar pts x₀ tNext) * μ' x₀)
      x₀ := by
  let sm : ℝ → ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
  have hsm : Continuous sm := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous
  obtain ⟨U₂, hU₂, hc_d⟩ := hc'
  obtain ⟨U₃, hU₃, hs2_d⟩ := hs2'
  obtain ⟨U₄, hU₄, hμ_d⟩ := hμ'
  have hfderiv := hasFDerivAt_optimalHorizonPayoff hk noiseVar pts hK obs tNext T_hor
    hX_ne hX_comp hs₀ hxq_mem hxq_max hxq_uniq hk_left hk_right hk_joint
    (c' := fun x xq ↦ sm (c' x xq))
    ⟨U₂, hU₂, fun x hx xq hxq ↦ (hc_d x hx xq hxq).hasFDerivAt⟩
    (hsm.continuousAt.comp hc'_cont)
    (s2' := fun x ↦ sm (s2' x))
    ⟨U₃, hU₃, fun x hx ↦ (hs2_d x hx).hasFDerivAt⟩
    (hsm.continuousAt.comp hs2'_cont)
    (μ' := fun x ↦ sm (μ' x))
    ⟨U₄, hU₄, fun x hx ↦ (hμ_d x hx).hasFDerivAt⟩
    (hsm.continuousAt.comp hμ'_cont)
  have hpath : HasFDerivAt (fun x : ℝ ↦ (x, y₀))
      (ContinuousLinearMap.inl ℝ ℝ ℝ) x₀ :=
    (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const y₀ x₀)
  refine (hfderiv.comp x₀ hpath).hasDerivAt.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, sm]
  ring

/-- Reparameterized optimal horizon payoff
$$\tilde{g}^*(\mathbf{x}_{\mathrm{next}}, T, z) =
g^*\bigl(\mathbf{x}_{\mathrm{next}}, T,\,
\mu_n(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}) +
\sqrt{\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}})}\, z\bigr).$$ -/
@[expose] noncomputable def reparamOptimalHorizonPayoff {X T : Type*}
    (k : (X × T) → (X × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (Xset : Set X) (xNext : X) (z : ℝ) : ℝ :=
  optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext
    (gpPosteriorMean k noiseVar pts obs xNext tNext +
      Real.sqrt (gpObsVar k noiseVar pts xNext tNext) * z)

/-- Unfolding equation for `Papers.arxiv_2006_08037.reparamOptimalHorizonPayoff`. -/
lemma reparamOptimalHorizonPayoff_def {X T : Type*}
    (k : (X × T) → (X × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (Xset : Set X) (xNext : X) (z : ℝ) :
    reparamOptimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext z =
      optimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext
        (gpPosteriorMean k noiseVar pts obs xNext tNext +
          Real.sqrt (gpObsVar k noiseVar pts xNext tNext) * z) := rfl

/-- Evaluation equation for `Papers.arxiv_2006_08037.reparamOptimalHorizonPayoff`. -/
@[simp, grind =]
lemma reparamOptimalHorizonPayoff_apply {X T : Type*}
    (k : (X × T) → (X × T) → ℝ) (noiseVar : ℝ) {n : ℕ} (pts : Fin n → X × T)
    (obs : Fin n → ℝ) (tNext T_hor : T) (Xset : Set X) (xNext : X) (z : ℝ) :
    reparamOptimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext z =
      sSup ((fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor xNext
        (gpPosteriorMean k noiseVar pts obs xNext tNext +
          Real.sqrt (gpObsVar k noiseVar pts xNext tNext) * z) xq) '' Xset) := rfl

/-- Schur-complement simplification of `reparamOptimalHorizonPayoff` when
$\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}) > 0$:
$$\tilde{g}^*(\mathbf{x}_{\mathrm{next}}, T, z) = \sup_{\mathbf{x}_q \in \mathcal{X}}
\left(\mu_n(\mathbf{x}_q, T) +
\frac{\mathrm{cov}_n((\mathbf{x}_q, T), (\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}}))}
{\sqrt{\sigma_{n, \mathrm{obs}}^2(\mathbf{x}_{\mathrm{next}}, t_{\mathrm{next}})}}\, z\right).$$ -/
theorem reparamOptimalHorizonPayoff_eq_sSup {X T : Type*}
    {k : (X × T) → (X × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    {noiseVar : ℝ} {n : ℕ} {pts : Fin n → X × T}
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) {tNext T_hor : T} (Xset : Set X) {xNext : X}
    (hs : 0 < gpObsVar k noiseVar pts xNext tNext) (z : ℝ) :
    reparamOptimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset xNext z =
      sSup ((fun xq ↦ gpPosteriorMean k noiseVar pts obs xq T_hor +
        (gpPosteriorCov k noiseVar pts (xq, T_hor) (xNext, tNext) /
          Real.sqrt (gpObsVar k noiseVar pts xNext tNext)) * z) '' Xset) := by
  rw [reparamOptimalHorizonPayoff_apply]
  congr 1
  ext y
  simp only [Set.mem_image]
  refine exists_congr fun xq ↦ and_congr_right fun _ ↦ ?_
  rw [augmentedHorizonMean_apply, gpPosteriorMean_snoc_eq hk hK obs hs xq T_hor]
  set σ : ℝ := Real.sqrt (gpObsVar k noiseVar pts xNext tNext)
  have hs2_eq : gpObsVar k noiseVar pts xNext tNext = σ ^ 2 := (Real.sq_sqrt hs.le).symm
  have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  rw [hs2_eq]
  have hnum : gpPosteriorMean k noiseVar pts obs xq T_hor +
      gpPosteriorCov k noiseVar pts (xq, T_hor) (xNext, tNext) / σ ^ 2 *
        (gpPosteriorMean k noiseVar pts obs xNext tNext + σ * z -
          gpPosteriorMean k noiseVar pts obs xNext tNext) =
      gpPosteriorMean k noiseVar pts obs xq T_hor +
        gpPosteriorCov k noiseVar pts (xq, T_hor) (xNext, tNext) / σ * z := by
    field_simp
    ring
  rw [hnum]

/-- Pathwise Fréchet derivative of $x \mapsto \tilde{g}^*(x, T, z)$ at $x_0$:
$$D_x \tilde{g}^*(x, T, z)\big|_{x = x_0} = z \cdot \left(
\frac{1}{\sigma_0}\, D_x \mathrm{cov}_n((\mathbf{x}_q^*, T), (x, t_{\mathrm{next}}))\big|_{x_0}
- \frac{\mathrm{cov}_n((\mathbf{x}_q^*, T), (x_0, t_{\mathrm{next}}))}{2 \sigma_0^3}\,
D_x \sigma_{n, \mathrm{obs}}^2(x, t_{\mathrm{next}})\big|_{x_0}\right),$$
where $\sigma_0 = \sqrt{\sigma_{n, \mathrm{obs}}^2(x_0, t_{\mathrm{next}})}$. Notice that the
predictive mean derivative $D_x \mu_n(x, t_{\mathrm{next}})$ cancels out identically. -/
theorem hasFDerivAt_reparamOptimalHorizonPayoff {E T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : (E × T) → (E × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → E × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set E}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {x₀ : E} (z : ℝ) (hs₀ : 0 < gpObsVar k noiseVar pts x₀ tNext)
    {xqStar : E} (hxq_mem : xqStar ∈ Xset)
    (hxq_max : IsMaxOn
      (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
        (gpPosteriorMean k noiseVar pts obs x₀ tNext +
          Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq)
      Xset xqStar)
    (hxq_uniq : ∀ xq ∈ Xset,
      augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
          (gpPosteriorMean k noiseVar pts obs x₀ tNext +
            Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq =
        augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
          (gpPosteriorMean k noiseVar pts obs x₀ tNext +
            Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xqStar →
      xq = xqStar)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : E × E ↦ k (p.2, T_hor) (p.1, tNext)))
    {c' : E → E → E →L[ℝ] ℝ}
    (hc' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ xq ∈ Xset,
      HasFDerivAt (fun y ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (y, tNext)) (c' x xq) x)
    (hc'_cont : ContinuousAt (fun p : E × E ↦ c' p.1 p.2) (x₀, xqStar))
    {s2' : E → E →L[ℝ] ℝ}
    (hs2' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
      HasFDerivAt (fun y ↦ gpObsVar k noiseVar pts y tNext) (s2' x) x)
    (hs2'_cont : ContinuousAt s2' x₀)
    {μ' : E → E →L[ℝ] ℝ}
    (hμ' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
      HasFDerivAt (fun y ↦ gpPosteriorMean k noiseVar pts obs y tNext) (μ' x) x)
    (hμ'_cont : ContinuousAt μ' x₀) :
    HasFDerivAt
      (fun x ↦ reparamOptimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x z)
      (z • ((Real.sqrt (gpObsVar k noiseVar pts x₀ tNext))⁻¹ • c' x₀ xqStar -
        (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
          (2 * Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) ^ 3)) • s2' x₀))
      x₀ := by
  obtain ⟨U₃, hU₃, hs2_d⟩ := hs2'
  obtain ⟨U₄, hU₄, hμ_d⟩ := hμ'
  have houter := hasFDerivAt_optimalHorizonPayoff hk noiseVar pts hK obs tNext T_hor
    hX_ne hX_comp hs₀ hxq_mem hxq_max hxq_uniq hk_left hk_right hk_joint
    hc' hc'_cont ⟨U₃, hU₃, hs2_d⟩ hs2'_cont ⟨U₄, hU₄, hμ_d⟩ hμ'_cont
  have hsqrt : HasFDerivAt
      (fun x ↦ Real.sqrt (gpObsVar k noiseVar pts x tNext))
      ((1 / (2 * Real.sqrt (gpObsVar k noiseVar pts x₀ tNext))) • s2' x₀) x₀ :=
    (hs2_d x₀ (mem_of_mem_nhds hU₃)).sqrt hs₀.ne'
  have hy : HasFDerivAt
      (fun x ↦ gpPosteriorMean k noiseVar pts obs x tNext +
        Real.sqrt (gpObsVar k noiseVar pts x tNext) * z)
      (μ' x₀ + z • ((1 / (2 * Real.sqrt (gpObsVar k noiseVar pts x₀ tNext))) • s2' x₀)) x₀ := by
    have hmul := hsqrt.mul_const z
    refine (hμ_d x₀ (mem_of_mem_nhds hU₄)).add ?_
    refine hmul.congr_fderiv ?_
    ext v
    simp [smul_eq_mul, mul_comm]
  have hcomp := houter.comp x₀ ((hasFDerivAt_id x₀).prodMk hy)
  refine hcomp.congr_fderiv ?_
  have hsq : Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) ^ 2 =
      gpObsVar k noiseVar pts x₀ tNext := Real.sq_sqrt hs₀.le
  have hsqrt_ne : Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) ≠ 0 :=
    (Real.sqrt_pos.mpr hs₀).ne'
  have hs₀_ne : gpObsVar k noiseVar pts x₀ tNext ≠ 0 := hs₀.ne'
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  generalize Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) = σ at hsq hsqrt_ne ⊢
  rw [← hsq]
  field_simp
  ring

/-- Scalar pathwise derivative of $x \mapsto \tilde{g}^*(x, T, z)$ at $x_0$:
$$\frac{\mathrm{d}}{\mathrm{d}x} \tilde{g}^*(x, T, z)\big|_{x = x_0} = z \cdot \left(
\frac{1}{\sigma_0}\, \frac{\mathrm{d}}{\mathrm{d}x}
\mathrm{cov}_n((\mathbf{x}_q^*, T), (x, t_{\mathrm{next}}))\big|_{x_0}
- \frac{\mathrm{cov}_n((\mathbf{x}_q^*, T), (x_0, t_{\mathrm{next}}))}{2 \sigma_0^3}\,
\frac{\mathrm{d}}{\mathrm{d}x}\sigma_{n, \mathrm{obs}}^2(x, t_{\mathrm{next}})\big|_{x_0}\right),$$
where $\sigma_0 = \sqrt{\sigma_{n, \mathrm{obs}}^2(x_0, t_{\mathrm{next}})}$. -/
theorem hasDerivAt_reparamOptimalHorizonPayoff {T : Type*}
    {k : (ℝ × T) → (ℝ × T) → ℝ} (hk : ∀ p q, k p q = k q p)
    (noiseVar : ℝ) {n : ℕ} (pts : Fin n → ℝ × T)
    (hK : (noisyCovMatrix k noiseVar pts).PosDef)
    (obs : Fin n → ℝ) (tNext T_hor : T) {Xset : Set ℝ}
    (hX_ne : Xset.Nonempty) (hX_comp : IsCompact Xset)
    {x₀ : ℝ} (z : ℝ) (hs₀ : 0 < gpObsVar k noiseVar pts x₀ tNext)
    {xqStar : ℝ} (hxq_mem : xqStar ∈ Xset)
    (hxq_max : IsMaxOn
      (fun xq ↦ augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
        (gpPosteriorMean k noiseVar pts obs x₀ tNext +
          Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq)
      Xset xqStar)
    (hxq_uniq : ∀ xq ∈ Xset,
      augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
          (gpPosteriorMean k noiseVar pts obs x₀ tNext +
            Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xq =
        augmentedHorizonMean k noiseVar pts obs tNext T_hor x₀
          (gpPosteriorMean k noiseVar pts obs x₀ tNext +
            Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) * z) xqStar →
      xq = xqStar)
    (hk_left : ∀ p, Continuous (fun xq ↦ k (xq, T_hor) p))
    (hk_right : ∀ p, Continuous (fun x ↦ k (x, tNext) p))
    (hk_joint : Continuous (fun p : ℝ × ℝ ↦ k (p.2, T_hor) (p.1, tNext)))
    {c' : ℝ → ℝ → ℝ}
    (hc' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ xq ∈ Xset,
      HasDerivAt (fun y ↦ gpPosteriorCov k noiseVar pts (xq, T_hor) (y, tNext)) (c' x xq) x)
    (hc'_cont : ContinuousAt (fun p : ℝ × ℝ ↦ c' p.1 p.2) (x₀, xqStar))
    {s2' : ℝ → ℝ}
    (hs2' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
      HasDerivAt (fun y ↦ gpObsVar k noiseVar pts y tNext) (s2' x) x)
    (hs2'_cont : ContinuousAt s2' x₀)
    {μ' : ℝ → ℝ}
    (hμ' : ∃ U ∈ 𝓝 x₀, ∀ x ∈ U,
      HasDerivAt (fun y ↦ gpPosteriorMean k noiseVar pts obs y tNext) (μ' x) x)
    (hμ'_cont : ContinuousAt μ' x₀) :
    HasDerivAt
      (fun x ↦ reparamOptimalHorizonPayoff k noiseVar pts obs tNext T_hor Xset x z)
      (z * ((Real.sqrt (gpObsVar k noiseVar pts x₀ tNext))⁻¹ * c' x₀ xqStar -
        (gpPosteriorCov k noiseVar pts (xqStar, T_hor) (x₀, tNext) /
          (2 * Real.sqrt (gpObsVar k noiseVar pts x₀ tNext) ^ 3)) * s2' x₀))
      x₀ := by
  let sm : ℝ → ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
  have hsm : Continuous sm := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous
  obtain ⟨U₂, hU₂, hc_d⟩ := hc'
  obtain ⟨U₃, hU₃, hs2_d⟩ := hs2'
  obtain ⟨U₄, hU₄, hμ_d⟩ := hμ'
  have hfderiv := hasFDerivAt_reparamOptimalHorizonPayoff hk noiseVar pts hK obs tNext T_hor
    hX_ne hX_comp z hs₀ hxq_mem hxq_max hxq_uniq hk_left hk_right hk_joint
    (c' := fun x xq ↦ sm (c' x xq))
    ⟨U₂, hU₂, fun x hx xq hxq ↦ (hc_d x hx xq hxq).hasFDerivAt⟩
    (hsm.continuousAt.comp hc'_cont)
    (s2' := fun x ↦ sm (s2' x))
    ⟨U₃, hU₃, fun x hx ↦ (hs2_d x hx).hasFDerivAt⟩
    (hsm.continuousAt.comp hs2'_cont)
    (μ' := fun x ↦ sm (μ' x))
    ⟨U₄, hU₄, fun x hx ↦ (hμ_d x hx).hasFDerivAt⟩
    (hsm.continuousAt.comp hμ'_cont)
  refine hfderiv.hasDerivAt.congr_deriv ?_
  simp [sm, smul_eq_mul]

end EnvelopeTheorem

end Papers.arxiv_2006_08037
