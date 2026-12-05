module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baruch Meerson, Pavel Sasorov, "Persistent
   fluctuations of the swarm size of Brownian bees", arXiv:2012.12096 (v1),
   https://arxiv.org/abs/2012.12096v1, DOI: https://doi.org/10.1103/PhysRevE.103.032140. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12096.Defs
public import Papers.arxiv_2012_12096.SteadyState
public import Papers.arxiv_2012_12096.NearSteadyAsymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-Radius Scaling Duality and Rate Asymptotics in $d$ Dimensions

Formalization of Section III.B (, Eqs. (`\ref{ellsmall}`),
(`\ref{largeP}`)--(`\ref{mostofregion}`)) of Baruch Meerson and Pavel Sasorov, *Persistent
fluctuations of the swarm size of Brownian bees* (`arXiv:2012.12096v1`, Phys. Rev. E 103, 032140,
2021).

## Main declarations

* `radialLaplacian_rescaled_momentum`, `radialLaplacian_rescaled_density`: Exact radial scaling
  identities for $P(r) = \sqrt{\lambda}\,\hat{P}(r\sqrt{\lambda})$ and
  $Q(r) = \hat{Q}(r\sqrt{\lambda})$ establishing the duality
  $\sqrt{\lambda} \leftrightarrow 1/\sqrt{\lambda}$ between Eqs. (`\ref{eqP0large}`)--
  (`\ref{eqQ1large}`) and Eqs. (`\ref{eqP0}`)--(`\ref{eqQ1}`).
* `smallRadiusRateExact`, `smallRadiusRateExact_solves_dual_eq`: Exact positive root
  $\lambda = R_d(\ell)$ of the dual zero-coincidence equation
  $1/\lambda = \alpha_d(\ell\sqrt{\lambda} - \ell_0)^2$ on $\ell\sqrt{\lambda} < \ell_0$.
* `tendsto_smallRadiusRateExact_sub_asymptotic`: Two-term small-$\ell$ asymptotic expansion
  $R_d(\ell) - \bigl(\ell_0^2/\ell^2 - 2/(\sqrt{\alpha_d}\,\ell)\bigr) \to
  -(\alpha_d \ell_0^2)^{-1}$ as $\ell \to 0^+$ (Eq. `\ref{ellsmall}`).
* `smallRadiusAsymptotic_one`, `smallRadiusAsymptotic_three`: Explicit $d = 1$ and $d = 3$
  small-$\ell$ asymptotic formulas (Eqs. `\ref{r1smalll}`, `\ref{r3smalll}`).
* `smallRadius_bulk_density_normalization`: Unit total mass normalization of the bulk density
  profile $q_{\mathrm{bulk}}(r) = C_d(\ell_0/\ell)^d [F(\ell_0 r/\ell)]^2$ on $[0, \ell]$
  (Eq. `\ref{mostofregion}`).

## Source correspondence

* `BrownianBees_revision_3.tex`, Sec. I, Eq. (`\ref{ellsmall}`).
* `BrownianBees_revision_3.tex`, Sec. III.B,
  Eqs. (`\ref{largeP}`)--(`\ref{mostofregion}`).
-/

public section

namespace Papers.arxiv_2012_12096

open Real MeasureTheory Filter Set Topology

private lemma continuousOn_besselProfile_Ici_small (d : ℕ) :
    ContinuousOn (besselProfile d) (Ici 0) := by
  have heq : EqOn (besselProfile d)
      (fun r : ℝ ↦ (2 : ℝ) ^ (-((d : ℝ) / 2 - 1)) *
        besselJOrderReduced ((d : ℝ) / 2 - 1) (r ^ 2)) (Ici 0) := by
    intro r hr
    rw [besselProfile_def]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        besselJOrderReduced_zero, rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_inv_rev, mul_comm]
      rw [show ((d : ℝ) / 2 - 1) + 1 = (d : ℝ) / 2 by ring]
    · simp only [hr0, ↓reduceIte]
      rw [besselJ_eq_rpow_mul_besselJOrderReduced]
      have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      rw [div_rpow hr (by norm_num : (0 : ℝ) ≤ 2), rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have hrν : r ^ ((d : ℝ) / 2 - 1) ≠ 0 := (rpow_pos_of_pos hr_pos _).ne'
      field_simp [hrν]
  exact ((continuous_const.mul ((contDiff_besselJOrderReduced _).continuous.comp
    (continuous_pow 2))).continuousOn).congr heq

private lemma deriv_comp_mul_const {g : ℝ → ℝ} {r s : ℝ}
    (hg : DifferentiableAt ℝ g (r * s)) :
    deriv (fun x : ℝ ↦ g (x * s)) r = deriv g (r * s) * s :=
  (hg.hasDerivAt.comp r ((hasDerivAt_id r).mul_const s |>.congr_deriv (one_mul s))).deriv

private lemma deriv_deriv_comp_mul_const {g : ℝ → ℝ} {r s : ℝ}
    (hg1 : ∀ᶠ y in 𝓝 (r * s), DifferentiableAt ℝ g y)
    (hg2 : DifferentiableAt ℝ (deriv g) (r * s)) :
    deriv (deriv (fun x : ℝ ↦ g (x * s))) r = deriv (deriv g) (r * s) * s ^ 2 := by
  have hev : deriv (fun x : ℝ ↦ g (x * s)) =ᶠ[𝓝 r] fun x : ℝ ↦ deriv g (x * s) * s := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x * s) r := continuousAt_id.mul continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds hg1] with x hx using deriv_comp_mul_const hx
  have hmul : HasDerivAt (fun x : ℝ ↦ x * s) s r :=
    ((hasDerivAt_id r).mul_const s).congr_deriv (one_mul s)
  have hd : HasDerivAt (fun x : ℝ ↦ deriv g (x * s) * s)
      ((deriv (deriv g) (r * s) * s) * s) r :=
    (hg2.hasDerivAt.comp (h := fun x : ℝ ↦ x * s) r hmul).mul_const s
  rw [(hd.congr_of_eventuallyEq hev).deriv]; ring

/-- Exact scaling identity for $P(r) = \sqrt{\lambda}\,\hat{P}(r\sqrt{\lambda})$, exhibiting the
duality $\sqrt{\lambda} \leftrightarrow 1/\sqrt{\lambda}$ between Eqs. (`\ref{eqP0large}`),
(`\ref{eqP1large}`) and Eqs. (`\ref{eqP0}`), (`\ref{eqP1}`). -/
theorem radialLaplacian_rescaled_momentum (d : ℕ) {P_hat : ℝ → ℝ} {lam r : ℝ}
    (hlam : 0 < lam) (hr : 0 < r)
    (hP1 : ∀ᶠ y in 𝓝 (r * Real.sqrt lam), DifferentiableAt ℝ P_hat y)
    (hP2 : DifferentiableAt ℝ (deriv P_hat) (r * Real.sqrt lam)) :
    let P : ℝ → ℝ := fun x ↦ Real.sqrt lam * P_hat (x * Real.sqrt lam)
    radialLaplacian d P r + (P r + 1) * (P r + lam) =
      lam ^ ((3 : ℝ) / 2) *
        (radialLaplacian d P_hat (r * Real.sqrt lam) + P_hat (r * Real.sqrt lam) +
          (1 / Real.sqrt lam) * (1 + (P_hat (r * Real.sqrt lam)) ^ 2) +
          (1 / lam) * P_hat (r * Real.sqrt lam)) := by
  intro P
  set s := Real.sqrt lam
  have hs_ne : s ≠ 0 := (sqrt_pos.mpr hlam).ne'
  have hs_sq : s ^ 2 = lam := Real.sq_sqrt hlam.le
  have hlam_32 : lam ^ ((3 : ℝ) / 2) = lam * s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, rpow_add hlam, rpow_one, ← sqrt_eq_rpow]
  have hd1 : deriv P r = lam * deriv P_hat (r * s) := by
    have hdiff : DifferentiableAt ℝ (fun z : ℝ ↦ P_hat (z * s)) r :=
      (hP1.self_of_nhds).comp r (differentiableAt_id.mul_const s)
    calc
      deriv P r = deriv (fun x : ℝ ↦ s * P_hat (x * s)) r := rfl
      _ = s * deriv (fun z : ℝ ↦ P_hat (z * s)) r := deriv_const_mul s hdiff
      _ = s ^ 2 * deriv P_hat (r * s) := by rw [deriv_comp_mul_const hP1.self_of_nhds]; ring
      _ = lam * deriv P_hat (r * s) := by rw [hs_sq]
  have hd2 : deriv (deriv P) r = (lam * s) * deriv (deriv P_hat) (r * s) := by
    have hev : deriv P = fun x : ℝ ↦ s * deriv (fun z : ℝ ↦ P_hat (z * s)) x := by
      funext x; exact deriv_const_mul_field s
    rw [hev, deriv_const_mul_field s, deriv_deriv_comp_mul_const hP1 hP2]
    calc
      s * (deriv (deriv P_hat) (r * s) * s ^ 2) = s ^ 2 * s * deriv (deriv P_hat) (r * s) := by ring
      _ = (lam * s) * deriv (deriv P_hat) (r * s) := by rw [hs_sq]
  have h1 : ((d : ℝ) - 1) / r * (lam * deriv P_hat (r * s)) =
      (lam * s) * (((d : ℝ) - 1) / (r * s) * deriv P_hat (r * s)) := by
    rw [← hs_sq]; field_simp [hr.ne', hs_ne]
  have h2 : (s * P_hat (r * s) + 1) * (s * P_hat (r * s) + lam) =
      (lam * s) * (P_hat (r * s) + 1 / s * (1 + P_hat (r * s) ^ 2) +
        1 / lam * P_hat (r * s)) := by
    rw [← hs_sq]; field_simp [hs_ne]; ring
  rw [radialLaplacian_def, radialLaplacian_def, hd2, hd1, hlam_32]
  dsimp only [P]
  linarith [h1, h2]

/-- Exact scaling identity for $Q(r) = \hat{Q}(r\sqrt{\lambda})$ paired with
$P(r) = \sqrt{\lambda}\,\hat{P}(r\sqrt{\lambda})$ (Eqs. `\ref{largeQ}`, `\ref{eqQ0large}`,
`\ref{eqQ1large}`). -/
theorem radialLaplacian_rescaled_density (d : ℕ) {P_hat Q_hat : ℝ → ℝ} {lam r : ℝ}
    (hlam : 0 < lam) (hr : 0 < r)
    (hQ1 : ∀ᶠ y in 𝓝 (r * Real.sqrt lam), DifferentiableAt ℝ Q_hat y)
    (hQ2 : DifferentiableAt ℝ (deriv Q_hat) (r * Real.sqrt lam)) :
    let P : ℝ → ℝ := fun x ↦ Real.sqrt lam * P_hat (x * Real.sqrt lam)
    let Q : ℝ → ℝ := fun x ↦ Q_hat (x * Real.sqrt lam)
    radialLaplacian d Q r + (2 * P r + 1 + lam) * Q r =
      lam * (radialLaplacian d Q_hat (r * Real.sqrt lam) + Q_hat (r * Real.sqrt lam) +
        (2 / Real.sqrt lam) * P_hat (r * Real.sqrt lam) * Q_hat (r * Real.sqrt lam) +
        (1 / lam) * Q_hat (r * Real.sqrt lam)) := by
  intro P Q
  set s := Real.sqrt lam
  have hs_ne : s ≠ 0 := (sqrt_pos.mpr hlam).ne'
  have hs_sq : s ^ 2 = lam := Real.sq_sqrt hlam.le
  have hd1 : deriv Q r = deriv Q_hat (r * s) * s := deriv_comp_mul_const hQ1.self_of_nhds
  have hd2 : deriv (deriv Q) r = deriv (deriv Q_hat) (r * s) * lam := by
    rw [deriv_deriv_comp_mul_const hQ1 hQ2, hs_sq]
  have h1 : ((d : ℝ) - 1) / r * (deriv Q_hat (r * s) * s) =
      lam * (((d : ℝ) - 1) / (r * s) * deriv Q_hat (r * s)) := by
    rw [← hs_sq]; field_simp [hr.ne', hs_ne]
  have h2 : (2 * (s * P_hat (r * s)) + 1 + lam) * Q_hat (r * s) =
      lam * (Q_hat (r * s) + (2 / s) * P_hat (r * s) * Q_hat (r * s) +
        (1 / lam) * Q_hat (r * s)) := by
    rw [← hs_sq]; field_simp [hs_ne]; ring
  rw [radialLaplacian_def, radialLaplacian_def, hd2, hd1]
  dsimp only [P, Q]
  linarith [h1, h2]

/-- Exact positive root $\lambda = R_d(\ell)$ of the dual zero-coincidence equation
$1/\lambda = \alpha_d (\ell\sqrt{\lambda} - \ell_0)^2$ on the small-radius branch
$\ell\sqrt{\lambda} < \ell_0$ (Sec. III.B, Eq. `\ref{ellsmall}`). -/
@[expose] noncomputable def smallRadiusRateExact (d : ℕ) (ell : ℝ) : ℝ :=
  ((besselSteadyRadius d +
      Real.sqrt ((besselSteadyRadius d) ^ 2 - 4 * ell / Real.sqrt (nearSteadyCurvature d))) /
    (2 * ell)) ^ 2

lemma smallRadiusRateExact_def (d : ℕ) (ell : ℝ) :
    smallRadiusRateExact d ell =
      ((besselSteadyRadius d +
          Real.sqrt ((besselSteadyRadius d) ^ 2 - 4 * ell / Real.sqrt (nearSteadyCurvature d))) /
        (2 * ell)) ^ 2 := rfl

private lemma smallRadiusRateExact_branch_props {d : ℕ} (hd : 1 ≤ d) {ell : ℝ} (hell : 0 < ell)
    (hell_ub : ell < Real.sqrt (nearSteadyCurvature d) * (besselSteadyRadius d) ^ 2 / 4) :
    0 < smallRadiusRateExact d ell ∧
      ell * Real.sqrt (smallRadiusRateExact d ell) < besselSteadyRadius d ∧
      1 / smallRadiusRateExact d ell =
        nearSteadyCurvature d *
          (ell * Real.sqrt (smallRadiusRateExact d ell) - besselSteadyRadius d) ^ 2 := by
  set ℓ₀ := besselSteadyRadius d
  set α := nearSteadyCurvature d
  set sα := Real.sqrt α
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hα : 0 < α := nearSteadyCurvature_pos hd
  have hsα : 0 < sα := sqrt_pos.mpr hα
  have hdisc_pos : 0 < ℓ₀ ^ 2 - 4 * ell / sα := by
    rw [sub_pos, div_lt_iff₀ hsα]; linarith
  set Δ := Real.sqrt (ℓ₀ ^ 2 - 4 * ell / sα)
  have hΔ_pos : 0 < Δ := sqrt_pos.mpr hdisc_pos
  have hΔ_sq : Δ ^ 2 = ℓ₀ ^ 2 - 4 * ell / sα := Real.sq_sqrt hdisc_pos.le
  have hΔ_lt : Δ < ℓ₀ := by
    nlinarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hell) hsα]
  set s := (ℓ₀ + Δ) / (2 * ell)
  have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
  have hlam_eq : smallRadiusRateExact d ell = s ^ 2 := rfl
  have hsqrt_eq : Real.sqrt (smallRadiusRateExact d ell) = s := Real.sqrt_sq hs_pos.le
  have hell_s : ell * s = (ℓ₀ + Δ) / 2 := by dsimp only [s]; field_simp [hell.ne']
  refine ⟨sq_pos_of_pos hs_pos, ?_, ?_⟩
  · rw [hsqrt_eq, hell_s]; linarith
  · rw [hlam_eq, Real.sqrt_sq hs_pos.le, hell_s, div_eq_iff (sq_pos_of_pos hs_pos).ne']
    have hsα_sq : sα ^ 2 = α := Real.sq_sqrt hα.le
    calc
      (1 : ℝ)
        = (sα ^ 2 * (4 * ell / sα) ^ 2) / (16 * ell ^ 2) := by
          field_simp [hell.ne', hsα.ne']; norm_num
      _ = (sα ^ 2 * (ℓ₀ ^ 2 - Δ ^ 2) ^ 2) / (16 * ell ^ 2) := by rw [hΔ_sq]; ring
      _ = α * ((ℓ₀ + Δ) / 2 - ℓ₀) ^ 2 * ((ℓ₀ + Δ) / (2 * ell)) ^ 2 := by
          rw [hsα_sq]; field_simp [hell.ne']; ring

/-- For $0 < \ell < \sqrt{\alpha_d}\,\ell_0^2 / 4$, `smallRadiusRateExact d ell` solves the dual
zero-coincidence equation $1/\lambda = \alpha_d(\ell\sqrt{\lambda} - \ell_0)^2$ on the small-$\ell$
branch $\ell\sqrt{\lambda} < \ell_0$. -/
theorem smallRadiusRateExact_solves_dual_eq {d : ℕ} (hd : 1 ≤ d) {ell : ℝ} (hell : 0 < ell)
    (hell_ub : ell < Real.sqrt (nearSteadyCurvature d) * (besselSteadyRadius d) ^ 2 / 4) :
    1 / smallRadiusRateExact d ell =
      nearSteadyCurvature d *
        (ell * Real.sqrt (smallRadiusRateExact d ell) - besselSteadyRadius d) ^ 2 :=
  (smallRadiusRateExact_branch_props hd hell hell_ub).2.2

/-- Small-$\ell$ asymptotic expansion $R_d(\ell) - \bigl(\ell_0^2/\ell^2 - 2/(\sqrt{\alpha_d}\,\ell)
\bigr) \to -(\alpha_d \ell_0^2)^{-1} = O(1)$ as $\ell \to 0^+$ (Eq. `\ref{ellsmall}`). -/
theorem tendsto_smallRadiusRateExact_sub_asymptotic {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun ell : ℝ ↦ smallRadiusRateExact d ell - smallRadiusAsymptotic d ell)
      (𝓝[>] 0) (𝓝 (-(1 / nearSteadyCurvature d / (besselSteadyRadius d) ^ 2))) := by
  set ℓ₀ := besselSteadyRadius d
  set α := nearSteadyCurvature d
  set sα := Real.sqrt α
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hα : 0 < α := nearSteadyCurvature_pos hd
  have hsα : 0 < sα := sqrt_pos.mpr hα
  have hsα_sq : sα ^ 2 = α := Real.sq_sqrt hα.le
  let g : ℝ → ℝ := fun ell ↦ -4 / (α * (ℓ₀ + Real.sqrt (ℓ₀ ^ 2 - 4 * ell / sα)) ^ 2)
  have hg_cont : ContinuousAt g 0 := by
    have hrad : ContinuousAt (fun ell : ℝ ↦ Real.sqrt (ℓ₀ ^ 2 - 4 * ell / sα)) 0 :=
      (continuous_sqrt.continuousAt).comp (by fun_prop)
    have hden_ne : α * (ℓ₀ + Real.sqrt (ℓ₀ ^ 2 - 4 * (0 : ℝ) / sα)) ^ 2 ≠ 0 := by
      simp only [mul_zero, zero_div, sub_zero, Real.sqrt_sq hℓ₀.le]; positivity [hα, hℓ₀]
    exact continuousAt_const.div (continuousAt_const.mul ((continuousAt_const.add hrad).pow 2))
      hden_ne
  have hg_val : g 0 = -(1 / α / ℓ₀ ^ 2) := by
    dsimp only [g]
    simp only [mul_zero, zero_div, sub_zero, Real.sqrt_sq hℓ₀.le]
    field_simp [hα.ne', hℓ₀.ne']; ring
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (-(1 / α / ℓ₀ ^ 2))) := by
    rw [← hg_val]; exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hub : 0 < sα * ℓ₀ ^ 2 / 4 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hub] with ell hell
  have hdisc_pos : 0 < ℓ₀ ^ 2 - 4 * ell / sα := by
    rw [sub_pos, div_lt_iff₀ hsα]; linarith [hell.2]
  set Δ := Real.sqrt (ℓ₀ ^ 2 - 4 * ell / sα)
  have hΔ_nonneg : 0 ≤ Δ := sqrt_nonneg _
  have hΔ_sq : Δ ^ 2 = ℓ₀ ^ 2 - 4 * ell / sα := Real.sq_sqrt hdisc_pos.le
  have hsum_ne : ℓ₀ + Δ ≠ 0 := by linarith
  have hell_ne : ell ≠ 0 := hell.1.ne'
  have hsα_ne : sα ≠ 0 := hsα.ne'
  symm
  calc
    smallRadiusRateExact d ell - smallRadiusAsymptotic d ell
      = ((ℓ₀ + Δ) / (2 * ell)) ^ 2 - (ℓ₀ ^ 2 / ell ^ 2 - 2 / (sα * ell)) := rfl
    _ = (sα * (ℓ₀ ^ 2 + 2 * ℓ₀ * Δ + Δ ^ 2 - 4 * ℓ₀ ^ 2) + 8 * ell) / (4 * sα * ell ^ 2) := by
        field_simp [hell_ne, hsα_ne]; ring
    _ = (2 * sα * ℓ₀ * (Δ - ℓ₀) + 4 * ell) / (4 * sα * ell ^ 2) := by
        rw [hΔ_sq]; field_simp [hell_ne, hsα_ne]; ring
    _ = (4 * ell * (Δ ^ 2 - ℓ₀ ^ 2)) / (4 * sα * ell ^ 2 * (ℓ₀ + Δ) ^ 2) := by
        have hrel : (2 * sα * ℓ₀ * (Δ - ℓ₀) + 4 * ell) * (ℓ₀ + Δ) ^ 2 =
            4 * ell * (Δ ^ 2 - ℓ₀ ^ 2) := by
          have h1 : (2 * sα * ℓ₀ * (Δ - ℓ₀) + 4 * ell) * (ℓ₀ + Δ) ^ 2 =
              2 * sα * ℓ₀ * (Δ ^ 2 - ℓ₀ ^ 2) * (ℓ₀ + Δ) + 4 * ell * (ℓ₀ + Δ) ^ 2 := by ring
          have h2 : Δ ^ 2 - ℓ₀ ^ 2 = -(4 * ell / sα) := by rw [hΔ_sq]; ring
          have hsα_cancel : sα * (4 * ell / sα) = 4 * ell := mul_div_cancel₀ _ hsα_ne
          rw [h1, h2]
          linear_combination -(2 * ℓ₀ * (ℓ₀ + Δ)) * hsα_cancel + 4 * ell * h2
        rw [← hrel]; field_simp [hell_ne, hsα_ne, hsum_ne]
    _ = -4 / (α * (ℓ₀ + Δ) ^ 2) := by
        rw [hΔ_sq, ← hsα_sq]; field_simp [hell_ne, hsα_ne, hsum_ne]; ring

/-- Explicit small-$\ell$ rate asymptotic in $d = 1$:
$R_1(\ell) \simeq \frac{\pi^2}{4\ell^2} - \sqrt{\frac{32}{3}}\,\frac{1}{\ell}$
(Eq. `\ref{r1smalll}`). -/
theorem smallRadiusAsymptotic_one (ell : ℝ) :
    smallRadiusAsymptotic 1 ell =
      Real.pi ^ 2 / (4 * ell ^ 2) - Real.sqrt (32 / 3) / ell := by
  rw [smallRadiusAsymptotic_def, besselSteadyRadius_one, nearSteadyCurvature_one]
  have hsqrt : Real.sqrt (32 / 3) * Real.sqrt (3 / 8) = 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (32 / 3 : ℝ) * (3 / 8) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs_ne : Real.sqrt (3 / 8) ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
  have h2 : 2 / (Real.sqrt (3 / 8) * ell) = Real.sqrt (32 / 3) / ell := by
    rw [← hsqrt]; field_simp [hs_ne]
  rw [div_pow, h2]; ring

/-- Explicit small-$\ell$ rate asymptotic in $d = 3$:
$R_3(\ell) \simeq \frac{\pi^2}{\ell^2} - \frac{2}{\sqrt{\alpha_3}\,\ell}$ (Eq. `\ref{r3smalll}`). -/
theorem smallRadiusAsymptotic_three (ell : ℝ) :
    smallRadiusAsymptotic 3 ell =
      Real.pi ^ 2 / ell ^ 2 - 2 / (Real.sqrt (nearSteadyCurvature 3) * ell) := by
  rw [smallRadiusAsymptotic_def, besselSteadyRadius_three]

/-- Small-$\ell$ bulk density normalization: the rescaled squared Bessel profile
$q_{\mathrm{bulk}}(r) = C_d (\ell_0/\ell)^d [F(\ell_0 r / \ell)]^2$ has unit total mass over the
$d$-dimensional ball of radius $\ell$ for every $d \ge 1$ and $\ell > 0$
(Eq. `\ref{mostofregion}`). -/
theorem smallRadius_bulk_density_normalization {d : ℕ} (hd : 1 ≤ d) {ell : ℝ} (hell : 0 < ell) :
    let ℓ₀ := besselSteadyRadius d
    let C_d := (sphereSurfaceArea d *
      ∫ u in (0 : ℝ)..ℓ₀, u ^ (d - 1) * (besselProfile d u) ^ 2)⁻¹
    sphereSurfaceArea d * ∫ r in (0 : ℝ)..ell,
      r ^ (d - 1) * (C_d * (ℓ₀ ^ d / ell ^ d) * (besselProfile d (ℓ₀ * r / ell)) ^ 2) = 1 := by
  intro ℓ₀ C_d
  have hℓ₀ : 0 < ℓ₀ := besselSteadyRadius_pos hd
  have hc_pos : 0 < ℓ₀ / ell := div_pos hℓ₀ hell
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := ell)
    (fun u : ℝ ↦ u ^ (d - 1) * (besselProfile d u) ^ 2) hc_pos.ne'
  simp only [mul_zero, smul_eq_mul, div_mul_cancel₀ _ hell.ne'] at hcomp
  have hscale : ∫ r in (0 : ℝ)..ell,
      r ^ (d - 1) * (C_d * (ℓ₀ ^ d / ell ^ d) * (besselProfile d (ℓ₀ * r / ell)) ^ 2) =
      C_d * ∫ u in (0 : ℝ)..ℓ₀, u ^ (d - 1) * (besselProfile d u) ^ 2 := by
    have hfun : (fun r : ℝ ↦
        r ^ (d - 1) * (C_d * (ℓ₀ ^ d / ell ^ d) * (besselProfile d (ℓ₀ * r / ell)) ^ 2)) =
        fun r : ℝ ↦ C_d * ((ℓ₀ / ell) *
          (((ℓ₀ / ell) * r) ^ (d - 1) * (besselProfile d ((ℓ₀ / ell) * r)) ^ 2)) := by
      funext r
      rw [mul_pow, div_pow, mul_div_right_comm ℓ₀ r ell]
      have hd_eq : (ℓ₀ / ell) * (ℓ₀ ^ (d - 1) / ell ^ (d - 1)) = ℓ₀ ^ d / ell ^ d := by
        rw [div_mul_div_comm, ← pow_succ', ← pow_succ', Nat.sub_add_cancel hd]
      rw [← hd_eq]; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hcomp,
      ← mul_assoc (ℓ₀ / ell), mul_inv_cancel₀ hc_pos.ne', one_mul]
  have hL2_pos : 0 < ∫ u in (0 : ℝ)..ℓ₀, u ^ (d - 1) * (besselProfile d u) ^ 2 := by
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (d - 1) * (besselProfile d u) ^ 2) (Icc 0 ℓ₀) :=
      (continuous_pow (d - 1)).continuousOn.mul
        (((continuousOn_besselProfile_Ici_small d).mono
          (fun _ hu ↦ (mem_Icc.mp hu).1)).pow 2)
    refine intervalIntegral.integral_pos hℓ₀ hcont
      (fun u hu ↦ mul_nonneg (pow_nonneg (mem_Ioc.mp hu).1.le _) (sq_nonneg _))
      ⟨ℓ₀ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact mul_pos (pow_pos (half_pos hℓ₀) _)
      (sq_pos_of_pos (besselProfile_pos_of_lt hd (half_pos hℓ₀).le (half_lt_self hℓ₀)))
  rw [hscale, ← mul_assoc, mul_comm (sphereSurfaceArea d) C_d, mul_assoc C_d]
  exact inv_mul_cancel₀ (mul_pos (sphereSurfaceArea_pos hd) hL2_pos).ne'

end Papers.arxiv_2012_12096

end
