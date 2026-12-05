module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, Jia-hui Lv,
   "Continuation Newton methods with the residual trust-region time-stepping scheme for
   nonlinear equations", arXiv:2006.02634, https://arxiv.org/abs/2006.02634. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02634.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Newton Flow, Linear Conservation Laws, and Analytic Lemmas (`arXiv:2006.02634`)

Formalizes Property 1 (Branin 1972 / Tanabe 1979) on the exponential residual decay, limit points,
and absence of finite-time convergence for the continuous Newton flow `-J(x(t)) x'(t) = F(x(t))`,
the linear test equation (eqs. (12)–(13)), linear conservation laws (eqs. (17)–(19)), preservation
of linear invariants along Algorithm CNMTr (eq. (24)), and shared Taylor remainder and sequence
convergence lemmas used in Section 3.

## Main declarations

- `continuousNewtonFlow_F_eq`, `continuousNewtonFlow_tendsto_zero`,
  `continuousNewtonFlow_limit_point_eq_zero`, `continuousNewtonFlow_no_finite_time_convergence`:
  Property 1 (eqs. (10)–(11)).
- `linear_continuousNewtonFlow_sol`: linear continuous Newton flow (eqs. (12)–(13)).
- `hasLinearConservationLaw_fderiv`, `hasLinearConservationLaw_not_surjective`,
  `ode_preserves_linearConservationLaw`, `cnmtrSeq_preserves_linearConservationLaw`:
  linear conservation laws and invariance of `⟪c, x_k⟫` (eqs. (17), (19), (24)).
- `taylor_remainder_bound_of_lipschitzOn_fderiv`: second-order Taylor remainder estimate
  `‖F(x + s) - F(x) - J(x)s‖ ≤ (1/2) L ‖s‖²` (eqs. (37), (71)).

## Source correspondence

- Section 2.1 (Property 1, eqs. (10)–(13)): `continuousNewtonFlow_hasDerivAt_exp_smul_F`,
  `continuousNewtonFlow_F_eq`, `continuousNewtonFlow_tendsto_zero`,
  `continuousNewtonFlow_limit_point_eq_zero`, `continuousNewtonFlow_no_finite_time_convergence`,
  `linear_continuousNewtonFlow_sol`.
- Section 2.2 (eqs. (17)–(19), (24)): `hasLinearConservationLaw_fderiv`,
  `hasLinearConservationLaw_not_surjective`, `ode_preserves_linearConservationLaw`,
  `regNewtonStep_orthogonal`, `cnmtrStep_preserves_linearConservationLaw`,
  `cnmtrSeq_preserves_linearConservationLaw`.
- Section 3 (eqs. (37), (46), (71)): `taylor_remainder_bound_of_lipschitzOn_fderiv`,
  `antitone_nonneg_tendsto_zero_of_frequent_drop`.
-/

public section

namespace Papers.arxiv_2006_02634

section ContinuousNewtonFlowProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along any solution of the continuous Newton flow `-J(x(t)) x'(t) = F(x(t))` on `[t₀, ∞)`,
the scaled residual `e^t • F(x(t))` has zero derivative for all `t ≥ t₀`. -/
theorem continuousNewtonFlow_hasDerivAt_exp_smul_F {F : E → E} {x : ℝ → E} {t₀ : ℝ}
    (hflow : IsContinuousNewtonFlow F x t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivAt (fun s : ℝ ↦ Real.exp s • F (x s)) 0 t := by
  obtain ⟨hF, hx, heq⟩ := hflow t ht
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (x s)) (fderiv ℝ F (x t) (deriv x t)) t :=
    hF.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt
  have hsmul : HasDerivAt (fun s : ℝ ↦ Real.exp s • F (x s))
      (Real.exp t • fderiv ℝ F (x t) (deriv x t) + Real.exp t • F (x t)) t :=
    (Real.hasDerivAt_exp t).smul hcomp
  have hzero : Real.exp t • fderiv ℝ F (x t) (deriv x t) + Real.exp t • F (x t) = 0 := by
    have hneg : fderiv ℝ F (x t) (deriv x t) = -F (x t) := neg_eq_iff_eq_neg.mp heq
    rw [hneg, smul_neg, neg_add_cancel]
  rwa [hzero] at hsmul

/-- Equation `\eqref{FUNPAR}` (Property ): for any solution `x(t)` of the
continuous Newton flow on `[t₀, ∞)`, `F(x(t)) = exp(-(t - t₀)) • F(x(t₀))` for all `t ≥ t₀`. -/
theorem continuousNewtonFlow_F_eq {F : E → E} {x : ℝ → E} {t₀ : ℝ}
    (hflow : IsContinuousNewtonFlow F x t₀) {t : ℝ} (ht : t₀ ≤ t) :
    F (x t) = Real.exp (-(t - t₀)) • F (x t₀) := by
  let g : ℝ → E := fun s ↦ Real.exp s • F (x s)
  have hg_diff : DifferentiableOn ℝ g (Set.Ici t₀) := fun s hs ↦
    (continuousNewtonFlow_hasDerivAt_exp_smul_F hflow hs).differentiableAt.differentiableWithinAt
  have hg_zero : ∀ s ∈ Set.Ici t₀, fderivWithin ℝ g (Set.Ici t₀) s = 0 := by
    intro s hs
    have hd := (continuousNewtonFlow_hasDerivAt_exp_smul_F hflow hs).hasDerivWithinAt
      (s := Set.Ici t₀)
    rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici t₀ s hs)]
    simp
  have hEq : g t = g t₀ :=
    (convex_Ici t₀).is_const_of_fderivWithin_eq_zero hg_diff hg_zero ht le_rfl
  calc
    F (x t) = (Real.exp (-t) * Real.exp t) • F (x t) := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    _ = Real.exp (-t) • g t := mul_smul _ _ _
    _ = Real.exp (-t) • g t₀ := by rw [hEq]
    _ = (Real.exp (-t) * Real.exp t₀) • F (x t₀) := (mul_smul _ _ _).symm
    _ = Real.exp (-(t - t₀)) • F (x t₀) := by
      rw [← Real.exp_add]
      ring_nf

/-- Specialization of `\eqref{FUNPAR}` at `t₀ = 0`: `F(x(t)) = exp(-t) • F(x(0))` for `t ≥ 0`. -/
theorem continuousNewtonFlow_F_eq_zero_init {F : E → E} {x : ℝ → E}
    (hflow : IsContinuousNewtonFlow F x 0) {t : ℝ} (ht : 0 ≤ t) :
    F (x t) = Real.exp (-t) • F (x 0) := by
  simpa using continuousNewtonFlow_F_eq hflow ht

/-- Property  (part 1): along the continuous Newton flow, both `F(x(t))` and
`‖F(x(t))‖` converge exponentially to `0` as `t → ∞`. -/
theorem continuousNewtonFlow_tendsto_zero {F : E → E} {x : ℝ → E} {t₀ : ℝ}
    (hflow : IsContinuousNewtonFlow F x t₀) :
    Filter.Tendsto (fun t : ℝ ↦ F (x t)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℝ ↦ ‖F (x t)‖) Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(t - t₀))) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    exact Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.atTop_add tendsto_const_nhds)
  have hF : Filter.Tendsto (fun t : ℝ ↦ F (x t)) Filter.atTop (nhds 0) := by
    have hev : (fun t : ℝ ↦ F (x t)) =ᶠ[Filter.atTop]
        fun t : ℝ ↦ Real.exp (-(t - t₀)) • F (x t₀) := by
      filter_upwards [Filter.eventually_ge_atTop t₀] with t ht
      exact continuousNewtonFlow_F_eq hflow ht
    rw [Filter.tendsto_congr' hev]
    simpa using hexp.smul_const (F (x t₀))
  exact ⟨hF, hF.norm.trans (by simp)⟩

/-- Property  (part 2): every limit point `x*` of `x(t)` as `t → ∞` satisfies
`F(x*) = 0` whenever `F` is continuous at `x*`. -/
theorem continuousNewtonFlow_limit_point_eq_zero {F : E → E} {x : ℝ → E} {t₀ : ℝ} {xStar : E}
    (hflow : IsContinuousNewtonFlow F x t₀) (hcont : ContinuousAt F xStar)
    (hclust : MapClusterPt xStar Filter.atTop x) :
    F xStar = 0 := by
  have hcl0 : ClusterPt (F xStar) (nhds (0 : E)) :=
    hclust.map hcont (Filter.tendsto_map'_iff.mpr (continuousNewtonFlow_tendsto_zero hflow).1)
  exact eq_of_nhds_neBot hcl0

/-- Property  (part 3, `\eqref{FLIMT}`): if `F(x(t₀)) ≠ 0` and `F` is
continuous at `x*` with `F(x*) = 0`, then `x(t)` cannot converge to `x*` on any finite interval
`[t₀, T)` (`T > t₀`). -/
theorem continuousNewtonFlow_no_finite_time_convergence {F : E → E} {x : ℝ → E} {t₀ T : ℝ}
    {xStar : E} (hflow : IsContinuousNewtonFlow F x t₀) (ht₀T : t₀ < T)
    (hinit : F (x t₀) ≠ 0) (hcont : ContinuousAt F xStar) (hroot : F xStar = 0) :
    ¬ Filter.Tendsto x (nhdsWithin T (Set.Iio T)) (nhds xStar) := by
  intro hlim
  have hFlim1 : Filter.Tendsto (fun t : ℝ ↦ F (x t)) (nhdsWithin T (Set.Iio T)) (nhds 0) := by
    rw [← hroot]
    exact hcont.tendsto.comp hlim
  have hexp_lim : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(t - t₀)) • F (x t₀))
      (nhdsWithin T (Set.Iio T)) (nhds (Real.exp (-(T - t₀)) • F (x t₀))) := by
    have hcont_exp : Continuous (fun t : ℝ ↦ Real.exp (-(t - t₀)) • F (x t₀)) := by
      fun_prop
    exact hcont_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun t : ℝ ↦ F (x t)) =ᶠ[nhdsWithin T (Set.Iio T)]
      fun t : ℝ ↦ Real.exp (-(t - t₀)) • F (x t₀) := by
    filter_upwards [Ioo_mem_nhdsLT ht₀T] with t ht
    exact continuousNewtonFlow_F_eq hflow ht.1.le
  have hFlim2 : Filter.Tendsto (fun t : ℝ ↦ F (x t)) (nhdsWithin T (Set.Iio T))
      (nhds (Real.exp (-(T - t₀)) • F (x t₀))) :=
    hexp_lim.congr' hev.symm
  have hzero : Real.exp (-(T - t₀)) • F (x t₀) = 0 :=
    tendsto_nhds_unique hFlim2 hFlim1
  rcases smul_eq_zero.mp hzero with hexp0 | hF0
  · exact Real.exp_ne_zero _ hexp0
  · exact hinit hF0

/-- Linear continuous Newton flow –: for `F(x) = A x`, the
trajectory `x(t) = exp(-t) • x₀` solves `-A x'(t) = A x(t)` with `x(0) = x₀` and converges
exponentially to `0` as `t → ∞`. -/
theorem linear_continuousNewtonFlow_sol (A : E →L[ℝ] E) (x₀ : E) :
    (fun t : ℝ ↦ Real.exp (-t) • x₀) 0 = x₀ ∧
      (∀ t : ℝ, -(A (deriv (fun s : ℝ ↦ Real.exp (-s) • x₀) t)) =
        A ((fun s : ℝ ↦ Real.exp (-s) • x₀) t)) ∧
      Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t) • x₀) Filter.atTop (nhds 0) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro t
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) • x₀) (-Real.exp (-t) • x₀) t := by
      simpa using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).smul_const x₀
    rw [hd.deriv, map_smul, neg_smul, neg_neg, map_smul]
  · simpa using (Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot).smul_const x₀

end ContinuousNewtonFlowProperties

section LinearConservationLaws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation `\eqref{SINJAC}`: if `F` satisfies the linear conservation law `⟪c, F x⟫ = 0` for all
`x`, then `⟪c, J(x) y⟫ = 0` for all `x` and `y`. -/
theorem hasLinearConservationLaw_fderiv {F : E → E} {c : E}
    (hcons : HasLinearConservationLaw F c) {x : E} (hF : DifferentiableAt ℝ F x) (y : E) :
    inner ℝ c (fderiv ℝ F x y) = 0 := by
  have hg : (fun z : E ↦ inner ℝ c (F z)) = fun _ : E ↦ (0 : ℝ) := by
    ext z
    exact hcons z
  have hcomp : HasFDerivAt (fun z : E ↦ inner ℝ c (F z))
      ((innerSL ℝ c).comp (fderiv ℝ F x)) x :=
    (innerSL ℝ c).hasFDerivAt.comp x hF.hasFDerivAt
  have hzero : HasFDerivAt (fun z : E ↦ inner ℝ c (F z)) (0 : E →L[ℝ] ℝ) x := by
    rw [hg]
    exact hasFDerivAt_const (0 : ℝ) x
  have hfd := hcomp.unique hzero
  have happ := DFunLike.congr_fun hfd y
  simpa using happ

/-- Singularity of `J(x)` under a nontrivial linear conservation law (`c ≠ 0`): `J(x)` cannot be
surjective because its range is contained in `S_c = {y | ⟪c, y⟫ = 0}` while `⟪c, c⟫ > 0`. -/
theorem hasLinearConservationLaw_not_surjective {F : E → E} {c : E}
    (hcons : HasLinearConservationLaw F c) (hc : c ≠ 0) {x : E}
    (hF : DifferentiableAt ℝ F x) :
    ¬ Function.Surjective (fderiv ℝ F x) := by
  intro hsurj
  obtain ⟨y, hy⟩ := hsurj c
  have horth := hasLinearConservationLaw_fderiv hcons hF y
  rw [hy] at horth
  exact hc (inner_self_eq_zero.mp horth)

/-- Equation `\eqref{LCL}`: any solution `x(t)` of `dx/dt = F(x)` preserves `⟪c, x(t)⟫ = ⟪c, x(t₀)⟫`
when `F` satisfies the linear conservation law `⟪c, F x⟫ = 0`. -/
theorem ode_preserves_linearConservationLaw {F : E → E} {x : ℝ → E} {c : E} {t₀ : ℝ}
    (hcons : HasLinearConservationLaw F c)
    (hode : ∀ t ≥ t₀, HasDerivAt x (F (x t)) t) {t : ℝ} (ht : t₀ ≤ t) :
    inner ℝ c (x t) = inner ℝ c (x t₀) := by
  let g : ℝ → ℝ := fun r ↦ inner ℝ c (x r)
  have hg_hd : ∀ r ≥ t₀, HasDerivAt g 0 r := by
    intro r hr
    have hd : HasDerivAt g (inner ℝ c (F (x r))) r :=
      (innerSL ℝ c).hasFDerivAt.comp_hasDerivAt r (hode r hr)
    rwa [hcons (x r)] at hd
  have hg_diff : DifferentiableOn ℝ g (Set.Ici t₀) := fun r hr ↦
    (hg_hd r hr).differentiableAt.differentiableWithinAt
  have hg_zero : ∀ r ∈ Set.Ici t₀, fderivWithin ℝ g (Set.Ici t₀) r = 0 := by
    intro r hr
    rw [(hg_hd r hr).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici t₀ r hr)]
    simp
  exact (convex_Ici t₀).is_const_of_fderivWithin_eq_zero hg_diff hg_zero ht le_rfl

/-- Equation `\eqref{SKNULLC}`: if `⟪c, F x⟫ = 0` for all `x`, `μ ≠ 0`, and
`(μ I - J(x)) s = (Δt / (1 + Δt)) • F x`, then `⟪c, s⟫ = 0`. -/
theorem regNewtonStep_orthogonal {F : E → E} {c : E}
    (hcons : HasLinearConservationLaw F c) {x s : E} (hF : DifferentiableAt ℝ F x)
    {mu dt : ℝ} (hmu : mu ≠ 0)
    (hs : shiftedNegJacobian F x mu s = (dt / (1 + dt)) • F x) :
    inner ℝ c s = 0 := by
  have hlin : inner ℝ c (shiftedNegJacobian F x mu s) =
      inner ℝ c ((dt / (1 + dt)) • F x) := by
    rw [hs]
  rw [shiftedNegJacobian_apply, inner_sub_right, inner_smul_right, inner_smul_right,
    hasLinearConservationLaw_fderiv hcons hF s, hcons x, mul_zero, sub_zero] at hlin
  exact (mul_eq_zero.mp hlin).resolve_left hmu

/-- Equation `\eqref{CTX}`: one step of Algorithm CNMTr preserves `⟪c, x_{k+1}⟫ = ⟪c, x_k⟫`
whenever `⟪c, F x⟫ = 0` for all `x` and `μ_k I - J(x_k)` is bijective. -/
theorem cnmtrStep_preserves_linearConservationLaw {F : E → E} {c : E}
    (hcons : HasLinearConservationLaw F c) (sched : TrustRegionSchedule)
    (it : ContinuationIterate E) (hF : DifferentiableAt ℝ F it.point)
    (hmu_pos : 0 < it.currentMu sched)
    (hpred_eq : shiftedNegJacobian F it.point (it.currentMu sched)
      (it.currentPredictorStep F sched) = F it.point) :
    inner ℝ c (cnmtrStep F sched it).point = inner ℝ c it.point := by
  by_cases hacc : sched.etaA ≤ trustRegionRatio F it.point (it.trialStep F sched)
  · rw [(cnmtrStep_point_of_accepted F sched hacc).1, inner_add_right]
    have hs := it.shiftedNegJacobian_trialStep F sched hpred_eq
    rw [regNewtonStep_orthogonal hcons hF hmu_pos.ne' hs, add_zero]
  · rw [(cnmtrStep_point_of_rejected F sched hacc).1]

/-- Equation `\eqref{CTX}` along the entire sequence: `⟪c, x_k⟫ = ⟪c, x₀⟫` for every `k : ℕ`. -/
theorem cnmtrSeq_preserves_linearConservationLaw {F : E → E} {c : E}
    (hcons : HasLinearConservationLaw F c) (sched : TrustRegionSchedule) (x₀ : E)
    (hF : ∀ x : E, DifferentiableAt ℝ F x)
    (hbij : ∀ k : ℕ, ∀ mu : ℝ, 0 < mu → mu ≤ sched.cEps →
      Function.Bijective (shiftedNegJacobian F (cnmtrSeq F sched x₀ k).point mu))
    (k : ℕ) :
    inner ℝ c (cnmtrSeq F sched x₀ k).point = inner ℝ c x₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cnmtrSeq_succ, ← ih]
    refine cnmtrStep_preserves_linearConservationLaw hcons sched _ (hF _)
      (cnmtrSeq_currentMu_pos_and_le F sched x₀ k).1 ?_
    exact cnmtrSeq_predictor_eq F sched x₀ k (fun j _ mu hmu1 hmu2 ↦ hbij j mu hmu1 hmu2)

end LinearConservationLaws

section AnalyticHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Equations `\eqref{LIPAPUB}` and `\eqref{SLIPAPUB}`: second-order Taylor remainder bound
`‖F(x + s) - F(x) - J(x)s‖ ≤ (1 / 2) L ‖s‖²` on a convex set `S` where `F` is differentiable
and `J = fderiv ℝ F` is `L`-Lipschitz. -/
theorem taylor_remainder_bound_of_lipschitzOn_fderiv [CompleteSpace E]
    {F : E → E} {S : Set E} {L : NNReal}
    {x s : E} (hconv : Convex ℝ S) (hx : x ∈ S) (hxs : x + s ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ F z) (hlip : LipschitzOnWith L (fderiv ℝ F) S) :
    ‖F (x + s) - F x - fderiv ℝ F x s‖ ≤ (1 / 2 : ℝ) * (L : ℝ) * ‖s‖ ^ 2 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • s ∈ S := by
    intro t ht
    have hcomb : (1 - t) • x + t • (x + s) = x + t • s := by
      rw [sub_smul, one_smul, smul_add]
      abel
    rw [← hcomb]
    exact hconv hx hxs (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let g : ℝ → E := fun t ↦ F (x + t • s) - F x - t • fderiv ℝ F x s
  let g' : ℝ → E := fun t ↦ (fderiv ℝ F (x + t • s) - fderiv ℝ F x) s
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hline : HasDerivAt (fun r : ℝ ↦ x + r • s) s t := by
      simpa using ((hasDerivAt_id t).smul_const s).const_add x
    have hF1 : HasDerivAt (fun r : ℝ ↦ F (x + r • s)) (fderiv ℝ F (x + t • s) s) t :=
      (hdiff _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t hline
    have hF2 : HasDerivAt (fun r : ℝ ↦ r • fderiv ℝ F x s) (fderiv ℝ F x s) t := by
      simpa using (hasDerivAt_id t).smul_const (fderiv ℝ F x s)
    convert (hF1.sub_const (F x)).sub hF2 using 1
  have hcont_g' : ContinuousOn g' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hpath : Continuous (fun t : ℝ ↦ x + t • s) := by fun_prop
    have hfd_cont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ F (x + t • s)) (Set.Icc 0 1) :=
      hlip.continuousOn.comp hpath.continuousOn (fun t ht ↦ hseg t ht)
    exact ((hfd_cont.sub continuousOn_const).clm_apply continuousOn_const)
  have hint : (∫ t in (0 : ℝ)..1, g' t) = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g'.intervalIntegrable
  have hg_diff : g 1 - g 0 = F (x + s) - F x - fderiv ℝ F x s := by
    simp [g]
  rw [← hg_diff, ← hint]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖g' t‖ ≤ ((L : ℝ) * ‖s‖ ^ 2) * t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht.2⟩
    have h1 : ‖g' t‖ ≤ ‖fderiv ℝ F (x + t • s) - fderiv ℝ F x‖ * ‖s‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖fderiv ℝ F (x + t • s) - fderiv ℝ F x‖ ≤ (L : ℝ) * ‖(x + t • s) - x‖ := by
      simpa [dist_eq_norm] using hlip.dist_le_mul (x + t • s) (hseg t ht_mem) x hx
    have h3 : ‖(x + t • s) - x‖ = t * ‖s‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
    rw [h3] at h2
    calc
      ‖g' t‖ ≤ ‖fderiv ℝ F (x + t • s) - fderiv ℝ F x‖ * ‖s‖ := h1
      _ ≤ ((L : ℝ) * (t * ‖s‖)) * ‖s‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg s)
      _ = ((L : ℝ) * ‖s‖ ^ 2) * t := by ring
  have hint_bound : ‖∫ t in (0 : ℝ)..1, g' t‖ ≤
      ∫ t in (0 : ℝ)..1, ((L : ℝ) * ‖s‖ ^ 2) * t := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ hbound t ht)
      ((continuous_const.mul continuous_id').intervalIntegrable 0 1)
  have hint_id : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (t * t) / 2) (f' := fun t : ℝ ↦ t) (a := 0) (b := 1)
      (fun t _ ↦ by
        have hm := ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
        simpa [Pi.mul_def, two_mul, add_halves] using hm)
      (continuous_id'.intervalIntegrable 0 1)
    linarith
  have hint_val : (∫ t in (0 : ℝ)..1, ((L : ℝ) * ‖s‖ ^ 2) * t) =
      (1 / 2 : ℝ) * (L : ℝ) * ‖s‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, hint_id]
    ring
  exact hint_bound.trans_eq hint_val

/-- Telescoping subsequence argument used in Theorems  and :
if `a : ℕ → ℝ` is antitone and nonnegative, and from every `N` there exists `k ≥ N` with
`a k - a (k + 1) ≥ α * a k` (`α > 0`), then `liminf_{k → ∞} a k = 0` and `lim_{k → ∞} a k = 0`. -/
theorem antitone_nonneg_tendsto_zero_of_frequent_drop {a : ℕ → ℝ}
    (hant : Antitone a) (hnonneg : ∀ k : ℕ, 0 ≤ a k)
    {alpha : ℝ} (halpha : 0 < alpha)
    (hdrop : ∀ N : ℕ, ∃ k ≥ N, alpha * a k ≤ a k - a (k + 1)) :
    Filter.liminf a Filter.atTop = 0 ∧ Filter.Tendsto a Filter.atTop (nhds 0) := by
  have hconv : Filter.Tendsto a Filter.atTop (nhds (⨅ k : ℕ, a k)) :=
    tendsto_atTop_ciInf hant ⟨0, Set.forall_mem_range.mpr hnonneg⟩
  set L := ⨅ k : ℕ, a k
  have hL_nonneg : 0 ≤ L := le_ciInf hnonneg
  have hL_le : ∀ k : ℕ, L ≤ a k := fun k ↦ ciInf_le ⟨0, Set.forall_mem_range.mpr hnonneg⟩ k
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    have heps : 0 < alpha * L := mul_pos halpha hL_pos
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hconv.eventually (Metric.ball_mem_nhds L heps))
    obtain ⟨k, hkN, hdrop_k⟩ := hdrop N
    have hball := hN k hkN
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hL_le k))] at hball
    have hLk1 : L ≤ a (k + 1) := hL_le (k + 1)
    have hLk : L ≤ a k := hL_le k
    have halphaL : alpha * L ≤ alpha * a k := mul_le_mul_of_nonneg_left hLk halpha.le
    linarith
  rw [hL_zero] at hconv
  exact ⟨hconv.liminf_eq, hconv⟩

/-- In a finite-dimensional real normed space, any injective continuous linear endomorphism is
bijective. -/
theorem bijective_of_injective_finiteDimensional [FiniteDimensional ℝ E] (T : E →L[ℝ] E)
    (hinj : Function.Injective T) :
    Function.Bijective T :=
  ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Section 1 motivational example (–): for the diagonal linear
system `A(x₀, x₁) = (x₀, 10⁻⁶ x₁)` with unique root `x* = (0, 0)` and tolerance `ε = 10⁻⁶`, any
point `x = (0, c)` with `1 ≤ c < 10⁶` satisfies the merit-function gradient stopping condition
`‖J(x)ᵀ F(x)‖ < ε` while remaining at distance `‖x - 0‖ = c ≥ 1` far from the root `x* = 0`. -/
theorem illConditioned_gradient_stop_example (c : ℝ) (hc_lo : 1 ≤ c) (hc_hi : c < 1e6) :
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 ![v 0, (1e-6 : ℝ) * v 1]
          map_add' := fun u v ↦ by
            ext i
            fin_cases i <;> [simp; (simp; ring)]
          map_smul' := fun r v ↦ by
            ext i
            fin_cases i <;> [simp; (simp; ring)] }
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, c]
    (∀ z : EuclideanSpace ℝ (Fin 2), A z = 0 ↔ z = 0) ∧
      ‖ContinuousLinearMap.adjoint (fderiv ℝ A x) (A x)‖ < 1e-6 ∧
      1 ≤ ‖x - (0 : EuclideanSpace ℝ (Fin 2))‖ := by
  intro A x
  refine ⟨?_, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      ext i
      have hi : (A z) i = 0 := by rw [hz]; rfl
      fin_cases i
      · exact hi
      · change (1e-6 : ℝ) * z 1 = 0 at hi
        change z 1 = 0
        linarith
    · intro hz
      rw [hz, map_zero]
  · rw [A.fderiv]
    have hadj : ContinuousLinearMap.adjoint A = A := by
      apply ContinuousLinearMap.ext
      intro u
      apply ext_inner_left ℝ
      intro v
      rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      have hu0 : (A u) 0 = u 0 := rfl
      have hu1 : (A u) 1 = (1e-6 : ℝ) * u 1 := rfl
      have hv0 : (A v) 0 = v 0 := rfl
      have hv1 : (A v) 1 = (1e-6 : ℝ) * v 1 := rfl
      rw [hu0, hu1, hv0, hv1]
      ring
    rw [hadj]
    have hc_pos : 0 < c := zero_lt_one.trans_le hc_lo
    have hnorm : ‖A (A x)‖ = (1e-12 : ℝ) * c := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (A (A x)) 0 = 0 := by
        change (0 : ℝ) = 0
        rfl
      have h1 : (A (A x)) 1 = (1e-12 : ℝ) * c := by
        change (1e-6 : ℝ) * ((1e-6 : ℝ) * c) = (1e-12 : ℝ) * c
        ring
      rw [h0, h1]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        Real.norm_eq_abs, sq_abs]
      rw [Real.sqrt_sq (by positivity)]
    rw [hnorm]
    linarith
  · rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hx0 : x 0 = 0 := rfl
    have hx1 : x 1 = c := rfl
    rw [hx0, hx1]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq (zero_le_one.trans hc_lo)]
    exact hc_lo

end AnalyticHelpers

end Papers.arxiv_2006_02634
