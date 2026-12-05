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

public import Papers.arxiv_2011_06199.OmegaKappaOne
public import Papers.arxiv_2011_06199.PolarDefs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Shifted-Polar Domain Infrastructure and Boundary Asymptotes

Shifted-polar coordinate identities, open and preconnected polar epigraph/band constructors,
closure angle bounds, and boundary asymptote limits (including the vertical asymptote at
$\kappa = 2$) for the principal domain $\Omega_{\kappa,\gamma}$ at finite $\kappa > 0$ from
Hideto Nakashima and Piotr Graczyk, *Analysis on Lambert-Tsallis functions*
(`arXiv:2011.06199v1`), formalized under standard Lean axioms.

## Main declarations

* `shift_re_im`, `polar_re_im`, `shift_of_polar`, `z_eq_of_shift`, `shiftedPolar_mem_slitPlane`,
  `mem_domainF_coe_iff_of_shiftedPolar`: shifted-polar coordinate conversion and domain membership
  characterization for $1 + z/\kappa = r e^{i\theta}$.
* `hasPositiveF_coe_polar_iff`, `continuousOn_polarB_Ioo`: polar positivity reduction for
  $F(\mathrm{Re}\,z, \mathrm{Im}\,z) > 0$ and continuity of $b(\theta)$.
* `isPreconnected_sdiff_singleton`, `isOpen_polar_epigraph`, `isPreconnected_polar_epigraph`,
  `isOpen_polar_band`, `isPreconnected_polar_band`, `abs_arg_le_of_mem_closure`: topological
  openness, preconnectedness, and closure angle-bound lemmas for shifted-polar regions.
* `tendsto_polar_asymptote_zero`, `tendsto_polar_asymptote_pos`,
  `tendsto_polar_asymptote_pos_neg`, `prop_Omega_asymptote_kappa_two_vertical_counterexample`:
  boundary asymptote limits for $a = 0$ and $a > 0$, together with the $\kappa = 2$
  vertical-asymptote counterexample.

## Source correspondence

* Section 2, Proposition 2.2 (asymptotic statements at lines 1049, 1056, 1069, 1079, 1090 and
  asymptotic derivation at lines 1503–1569 of `Analysis_of_Lambert_Tsallis_functions.tex`).

## Formalization notes

* Proposition 2.2 asymptotes (lines 1056, 1069, 1079, 1090 and derivation at lines 1506–1507,
  1556–1560 of `arXiv:2011.06199v1`): for $\kappa = 2$ and $a > 0$, $\theta_0 = \pi/2$ yields the
  vertical asymptote $x = 1/a - 2$ rather than $y = \pm \tan(\theta_0)(x + \kappa - 1/a)$
  (`prop_Omega_asymptote_kappa_two_vertical_counterexample`, `tendsto_polar_asymptote_pos`).
-/

public section

namespace Papers.arxiv_2011_06199

open Filter Set
open scoped Topology ComplexConjugate

/-! ### Shifted-Polar Coordinate Helpers and Positivity Reduction -/

/-- Real and imaginary parts of the shifted coordinate $1 + z/\kappa$ for real $\kappa$. -/
theorem shift_re_im (k : ℝ) (z : ℂ) :
    (1 + z / (k : ℂ)).re = 1 + z.re / k ∧ (1 + z / (k : ℂ)).im = z.im / k := by
  rw [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, zero_add]
  exact ⟨rfl, rfl⟩

/-- Real and imaginary parts of $\kappa (r e^{i\theta} - 1)$ for real $\kappa, r, \theta$. -/
theorem polar_re_im (k r θ : ℝ) :
    ((k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1)).re = k * (r * Real.cos θ - 1) ∧
      ((k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1)).im = k * r * Real.sin θ := by
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hz : (k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1) =
      ((k * (r * Real.cos θ - 1) : ℝ) : ℂ) + ((k * r * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [hexp]; simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hz]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
    and_self]

/-- Shifted value, norm, and principal argument of $z = \kappa (r e^{i\theta} - 1)$ when
$\kappa > 0$, $r > 0$, and $\theta \in (-\pi, \pi)$. -/
theorem shift_of_polar {k r θ : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    let z : ℂ := (k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1)
    1 + z / (k : ℂ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∧
      ‖1 + z / (k : ℂ)‖ = r ∧ (1 + z / (k : ℂ)).arg = θ := by
  intro z; have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hw : 1 + z / (k : ℂ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp only [z]; field_simp [hkC]; ring
  refine ⟨hw, by rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.norm_exp_ofReal_mul_I, mul_one], ?_⟩
  rw [hw, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨hθ.1, hθ.2.le⟩

/-- Polar reconstruction $z = \kappa (\|1 + z/\kappa\| e^{i \arg(1 + z/\kappa)} - 1)$ for
$\kappa > 0$. -/
theorem z_eq_of_shift {k : ℝ} (hk : 0 < k) (z : ℂ) :
    z = (k : ℂ) * ((‖1 + z / (k : ℂ)‖ : ℂ) *
      Complex.exp (((1 + z / (k : ℂ)).arg : ℂ) * Complex.I) - 1) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [Complex.norm_mul_exp_arg_mul_I]; field_simp [hkC]; ring

/-- If $1 + z/\kappa \neq 0$ and $|\arg(1 + z/\kappa)| < \pi$, then $1 + z/\kappa$ lies in
`Complex.slitPlane`. -/
theorem shiftedPolar_mem_slitPlane {k : ℝ} {z : ℂ} (hr : 0 < ‖1 + z / (k : ℂ)‖)
    (hθ : |(1 + z / (k : ℂ)).arg| < Real.pi) : 1 + z / (k : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_not_le_zero]; intro ⟨hre, him⟩
  have hlt := lt_of_le_of_ne hre fun h0 ↦ (norm_pos_iff.mp hr) (Complex.ext h0 him)
  rw [Complex.arg_eq_pi_iff.mpr ⟨hlt, him⟩, abs_of_pos Real.pi_pos] at hθ; exact lt_irrefl _ hθ

/-- For $\kappa > 0$, $\|1 + z/\kappa\| > 0$, and $|\arg(1 + z/\kappa)| < \pi$, membership in
$\mathcal{D}(f_{\kappa,\gamma})$ reduces to $1 + \gamma z \neq 0$. -/
theorem mem_domainF_coe_iff_of_shiftedPolar {k γ : ℝ} (hk : 0 < k) {z : ℂ}
    (hr : 0 < ‖1 + z / (k : ℂ)‖) (hθ : |(1 + z / (k : ℂ)).arg| < Real.pi) :
    z ∈ domainF (k : WithTop ℝ) γ ↔ 1 + (γ : ℂ) * z ≠ 0 := by
  by_cases hint : ∃ n : ℤ, k = n
  · rw [domainF_of_pos_int hk hint γ, Set.mem_ofPred_eq]
  · rw [domainF_of_not_int hk.ne' hint γ, Set.mem_ofPred_eq]
    exact and_iff_left (shiftedPolar_mem_slitPlane hr hθ)

/-- For $\kappa > 0$ and $z \in \mathbb{C}$ with $w = 1 + z/\kappa$, $\|w\| > 0$, and
$|\arg w| < \min(\pi, \pi/\kappa)$, the positivity condition $F(\mathrm{Re}\,z, \mathrm{Im}\,z)
> 0$ is equivalent to $a \|w\|^2 + b(\arg w)\|w\| + a - 1 > 0$ where $a = \gamma\kappa$. -/
theorem hasPositiveF_coe_polar_iff {k γ : ℝ} (hk : 0 < k) {z : ℂ}
    (hr : 0 < ‖1 + z / (k : ℂ)‖) (hθ : |(1 + z / (k : ℂ)).arg| < min Real.pi (Real.pi / k)) :
    HasPositiveF (k : WithTop ℝ) γ z ↔
      0 < (γ * k) * ‖1 + z / (k : ℂ)‖ ^ 2 +
        polarB k (γ * k) (1 + z / (k : ℂ)).arg * ‖1 + z / (k : ℂ)‖ + (γ * k - 1) := by
  set w : ℂ := 1 + z / (k : ℂ)
  have hw_slit := shiftedPolar_mem_slitPlane hr (hθ.trans_le (min_le_left _ _))
  have hre_im := shift_re_im k z
  by_cases him : z.im = 0
  · have hw_im : w.im = 0 := by rw [hre_im.2, him, zero_div]
    have hw_re : 0 < w.re :=
      (Complex.mem_slitPlane_iff.mp hw_slit).resolve_right (not_not.mpr hw_im)
    have hnorm : ‖w‖ = 1 + z.re / k := by
      rw [show w = (w.re : ℂ) from Complex.ext rfl (by simpa using hw_im), Complex.norm_real,
        Real.norm_of_nonneg hw_re.le, hre_im.1]
    rw [show z = (z.re : ℂ) from Complex.ext rfl (by simpa using him),
      hasPositiveF_ofReal_coe_iff hk.ne' (hre_im.1 ▸ hw_re),
      Complex.arg_eq_zero_iff.mpr ⟨hw_re.le, hw_im⟩, polarB_zero, hnorm,
      show (γ * k) * (1 + z.re / k) ^ 2 + ((k + 1) / k - 2 * (γ * k)) * (1 + z.re / k) +
        (γ * k - 1) = (γ * z.re ^ 2 + (1 + 1 / k) * z.re + 1) / k by field_simp [hk.ne']; ring]
    exact ⟨fun h ↦ div_pos h hk, fun h ↦ by
      nlinarith [div_mul_cancel₀ (γ * z.re ^ 2 + (1 + 1 / k) * z.re + 1) hk.ne']⟩
  · have hup : ∀ u : ℂ, 0 < u.im → 0 < ‖1 + u / (k : ℂ)‖ →
        |(1 + u / (k : ℂ)).arg| < min Real.pi (Real.pi / k) →
        (HasPositiveF (k : WithTop ℝ) γ u ↔ 0 < (γ * k) * ‖1 + u / (k : ℂ)‖ ^ 2 +
          polarB k (γ * k) (1 + u / (k : ℂ)).arg * ‖1 + u / (k : ℂ)‖ + (γ * k - 1)) := by
      intro u hu_im hu_r hu_θ; set wu : ℂ := 1 + u / (k : ℂ)
      have hwu_im : 0 < wu.im := (shift_re_im k u).2 ▸ div_pos hu_im hk
      have harg_pos : 0 < wu.arg := by
        have hsin : 0 < Real.sin wu.arg := by rw [Complex.sin_arg]; exact div_pos hwu_im hu_r
        by_contra hle; push Not at hle
        linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg wu).le]
      have harg_lt : wu.arg < Real.pi := (abs_of_pos harg_pos ▸ hu_θ).trans_le (min_le_left _ _)
      have hsin : 0 < Real.sin (k * argShift k u.re u.im) := by
        rw [argShift_def, Complex.re_add_im]
        exact Real.sin_pos_of_mem_Ioo ⟨mul_pos hk harg_pos, mul_comm wu.arg k ▸
          (lt_div_iff₀ hk).mp ((abs_of_pos harg_pos ▸ hu_θ).trans_le (min_le_right _ _))⟩
      have hpol : implicitFOffAxis (k : WithTop ℝ) γ u.re u.im =
          k * ((γ * k) * ‖wu‖ ^ 2 + polarB k (γ * k) wu.arg * ‖wu‖ + (γ * k - 1)) := by
        have hu_eq : u = (k : ℂ) * ((‖wu‖ : ℂ) * Complex.exp ((wu.arg : ℂ) * Complex.I) - 1) :=
          z_eq_of_shift hk u
        rw [congr_arg Complex.re hu_eq, congr_arg Complex.im hu_eq]
        exact implicitFOffAxis_polar_eq (γ := γ) hk hu_r ⟨harg_pos, harg_lt⟩
      rw [hasPositiveF_def, hpol]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ pos_of_mul_pos_right h1.2.2 hk.le)
        (fun h2 ↦ absurd h2.1 hu_im.ne'),
        fun h ↦ Or.inl ⟨hu_im.ne', by simp [hsin.ne'], mul_pos hk h⟩⟩
    rcases lt_or_gt_of_ne him with hlt | hgt
    · have hwc : 1 + conj z / (k : ℂ) = conj w := by
        simp only [w, map_add, map_one, map_div₀, Complex.conj_ofReal]
      have hwc_arg : (1 + conj z / (k : ℂ)).arg = -w.arg := by
        rw [hwc, Complex.arg_conj, ite_eq_right_iff]; intro hpi
        exact absurd (hpi ▸ abs_of_pos Real.pi_pos ▸ hθ.trans_le (min_le_left _ _)) (lt_irrefl _)
      have hiff := hup (conj z) (by simp [hlt]) (by rw [hwc, Complex.norm_conj]; exact hr)
        (by rw [hwc_arg, abs_neg]; exact hθ)
      rw [hwc, Complex.norm_conj, ← hwc, hwc_arg, polarB_neg] at hiff; rw [← hiff]
      exact ⟨HasPositiveF.conj, fun h ↦ by simpa using h.conj⟩
    · exact hup z hgt hr hθ

/-- Continuity of $b(\theta)$ on $(-\min(\pi, \pi/\kappa), \min(\pi, \pi/\kappa))$ for
$\kappa > 0$. -/
theorem continuousOn_polarB_Ioo {k a : ℝ} (hk : 0 < k) :
    ContinuousOn (polarB k a) (Ioo (-min Real.pi (Real.pi / k)) (min Real.pi (Real.pi / k))) := by
  intro θ hθ; rcases eq_or_ne θ 0 with rfl | hne
  · rw [ContinuousWithinAt, polarB_zero]
    exact (tendsto_polarB_zero hk.ne' a).mono_left nhdsWithin_le_nhds
  · have habs : |k * θ| < Real.pi := by
      rw [abs_mul, abs_of_pos hk]; exact mul_comm |θ| k ▸
        (lt_div_iff₀ hk).mp ((abs_lt.mpr hθ).trans_le (min_le_right _ _))
    have hsin : Real.sin (k * θ) ≠ 0 := (lt_or_gt_of_ne hne).elim
      (fun h ↦
        (Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hk h) (abs_lt.mp habs).1).ne)
      (fun h ↦ (Real.sin_pos_of_mem_Ioo ⟨mul_pos hk h, (abs_lt.mp habs).2⟩).ne')
    exact (hasDerivAt_polarB hsin).continuousAt.continuousWithinAt

/-! ### Openness, Preconnectedness, and Closure Bounds for Shifted-Polar Sets -/

private lemma punctured_ball_isPreconnected (p : ℂ) {r : ℝ} :
    IsPreconnected (Metric.ball p r \ {p}) := by
  let ψ : ℝ × ℝ → ℂ := fun q ↦ p + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)
  have hcont : Continuous ψ := by fun_prop
  have himg : ψ '' (Ioo 0 r ×ˢ univ) = Metric.ball p r \ {p} := by
    ext z; simp only [ψ, mem_image, mem_prod, mem_Ioo, mem_univ, and_true, Prod.exists,
      Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, mem_singleton_iff]
    refine ⟨fun ⟨s, θ, ⟨hs0, hsr⟩, hz⟩ ↦ ?_, fun ⟨hzr, hzp⟩ ↦ ?_⟩
    · rw [← hz, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨hsr, fun h0 ↦ hs0.ne' <| by
        simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le,
          Complex.norm_exp_ofReal_mul_I] using congrArg (‖· - p‖) h0⟩
    · exact ⟨‖z - p‖, (z - p).arg, ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hzp), hzr⟩,
        by rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]⟩
  exact himg ▸ (isPreconnected_Ioo.prod isPreconnected_univ).image ψ hcont.continuousOn

/-- Removing a single point from an open preconnected subset of $\mathbb{C}$ preserves
preconnectedness. -/
theorem isPreconnected_sdiff_singleton {U : Set ℂ} (hU_open : IsOpen U)
    (hU_pre : IsPreconnected U) (p : ℂ) : IsPreconnected (U \ {p}) := by
  by_cases hp : p ∉ U; · rwa [sdiff_singleton_eq_self hp]
  push Not at hp; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open p hp
  have hbp : Metric.ball p r \ {p} ⊆ U \ {p} := sdiff_subset_sdiff_left hball
  intro A₀ B₀ hA₀ hB₀ hcov₀ hneA₀ hneB₀
  by_contra hdisj₀
  set A := A₀ ∩ (U \ {p}); set B := B₀ ∩ (U \ {p})
  have hA : IsOpen A := hA₀.inter (hU_open.sdiff isClosed_singleton)
  have hB : IsOpen B := hB₀.inter (hU_open.sdiff isClosed_singleton)
  have hdisj : Disjoint A B := Set.disjoint_iff.mpr fun x ⟨hxa, hxb⟩ ↦
    hdisj₀ ⟨x, hxa.2, hxa.1, hxb.1⟩
  have hcov : U \ {p} ⊆ A ∪ B := fun x hx ↦ (hcov₀ hx).imp (fun h ↦ ⟨h, hx⟩) (fun h ↦ ⟨h, hx⟩)
  have hball_sub : Metric.ball p r \ {p} ⊆ A ∨ Metric.ball p r \ {p} ⊆ B := by
    by_cases ha : ((Metric.ball p r \ {p}) ∩ A).Nonempty
    · by_cases hb : ((Metric.ball p r \ {p}) ∩ B).Nonempty
      · obtain ⟨x, _, hxa, hxb⟩ :=
          punctured_ball_isPreconnected p A B hA hB (hbp.trans hcov) ha hb
        exact absurd hxb (Set.disjoint_left.mp hdisj hxa)
      · exact Or.inl fun x hx ↦ (hcov (hbp hx)).resolve_right fun hxb ↦ hb ⟨x, hx, hxb⟩
    · exact Or.inr fun x hx ↦ (hcov (hbp hx)).resolve_left fun hxa ↦ ha ⟨x, hx, hxa⟩
  have haux : ∀ (C D : Set ℂ), IsOpen C → IsOpen D → Disjoint C D →
      (U \ {p} ∩ C).Nonempty → (U \ {p} ∩ D).Nonempty → U \ {p} ⊆ C ∪ D →
      Metric.ball p r \ {p} ⊆ C → False := fun C D hC hD hd hneC hneD hc hsub ↦ by
    have hUc : U ⊆ (C ∪ Metric.ball p r) ∪ D := fun z hz ↦ (eq_or_ne z p).elim
      (fun e ↦ Or.inl (Or.inr (e ▸ Metric.mem_ball_self hr)))
      (fun hne ↦ (hc ⟨hz, hne⟩).imp Or.inl id)
    obtain ⟨x, _, hxC, hxD⟩ := hU_pre (C ∪ Metric.ball p r) D (hC.union Metric.isOpen_ball) hD
      hUc (hneC.imp fun _ ⟨hx, hxc⟩ ↦ ⟨hx.1, Or.inl hxc⟩)
      (hneD.imp fun _ ⟨hx, hxd⟩ ↦ ⟨hx.1, hxd⟩)
    rcases hxC with hxc | hxb
    · exact Set.disjoint_left.mp hd hxc hxD
    · rcases eq_or_ne x p with rfl | hne
      · obtain ⟨δ, hδ, hDδ⟩ := Metric.isOpen_iff.mp hD x hxD
        set s := min δ r / 2; have hs : 0 < s := half_pos (lt_min hδ hr)
        have hpt : x + (s : ℂ) ∈ Metric.ball x r \ {x} := by
          simp only [Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
            Complex.norm_real, Real.norm_of_nonneg hs.le, mem_singleton_iff, add_eq_left,
            Complex.ofReal_eq_zero]
          exact ⟨(half_lt_self (lt_min hδ hr)).trans_le (min_le_right _ _), hs.ne'⟩
        exact Set.disjoint_left.mp hd (hsub hpt) (hDδ (by
          simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg hs.le]
          exact (half_lt_self (lt_min hδ hr)).trans_le (min_le_left _ _)))
      · exact Set.disjoint_left.mp hd (hsub ⟨hxb, hne⟩) hxD
  rcases hball_sub with hsub | hsub
  · exact haux A B hA hB hdisj (hneA₀.imp fun _ ⟨hx, ha⟩ ↦ ⟨hx, ha, hx⟩)
      (hneB₀.imp fun _ ⟨hx, hb⟩ ↦ ⟨hx, hb, hx⟩) hcov hsub
  · exact haux B A hB hA hdisj.symm (hneB₀.imp fun _ ⟨hx, hb⟩ ↦ ⟨hx, hb, hx⟩)
      (hneA₀.imp fun _ ⟨hx, ha⟩ ↦ ⟨hx, ha, hx⟩) (fun x hx ↦ (hcov hx).symm) hsub

private lemma polar_open_preconnected {k Θ : ℝ} (hk : 0 < k) (hΘ : Θ ≤ Real.pi)
    {P : ℝ → ℝ → Prop} (hP_pos : ∀ θ r, |θ| < Θ → P θ r → 0 < r)
    (hP_open : IsOpen {q : ℝ × ℝ | |q.1| < Θ ∧ P q.1 q.2})
    (hP_pre : IsPreconnected {q : ℝ × ℝ | |q.1| < Θ ∧ P q.1 q.2}) (γ : ℝ) :
    IsOpen {z ∈ domainF (k : WithTop ℝ) γ | |(1 + z / (k : ℂ)).arg| < Θ ∧
        P (1 + z / (k : ℂ)).arg ‖1 + z / (k : ℂ)‖} ∧
      IsPreconnected {z ∈ domainF (k : WithTop ℝ) γ | |(1 + z / (k : ℂ)).arg| < Θ ∧
        P (1 + z / (k : ℂ)).arg ‖1 + z / (k : ℂ)‖} := by
  let U : Set ℂ := {z : ℂ | |(1 + z / (k : ℂ)).arg| < Θ ∧
    P (1 + z / (k : ℂ)).arg ‖1 + z / (k : ℂ)‖}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]; intro z ⟨hθ, hPz⟩
    have hr : 0 < ‖1 + z / (k : ℂ)‖ := hP_pos _ _ hθ hPz
    have hslit : 1 + z / (k : ℂ) ∈ Complex.slitPlane :=
      shiftedPolar_mem_slitPlane hr (hθ.trans_le hΘ)
    have h1 : ContinuousAt (fun u : ℂ ↦ (1 + u / (k : ℂ)).arg) z :=
      ContinuousAt.comp (f := fun u : ℂ ↦ 1 + u / (k : ℂ)) (Complex.continuousAt_arg hslit)
        (by fun_prop : Continuous fun u : ℂ ↦ 1 + u / (k : ℂ)).continuousAt
    have h2 : ContinuousAt (fun u : ℂ ↦ ‖1 + u / (k : ℂ)‖) z :=
      (by fun_prop : Continuous fun u : ℂ ↦ ‖1 + u / (k : ℂ)‖).continuousAt
    exact Metric.mem_nhds_iff.mp ((h1.prodMk h2).preimage_mem_nhds (hP_open.mem_nhds ⟨hθ, hPz⟩))
  have hU_pre : IsPreconnected U := by
    let ψ : ℝ × ℝ → ℂ := fun q ↦ (k : ℂ) * ((q.2 : ℂ) * Complex.exp ((q.1 : ℂ) * Complex.I) - 1)
    have himg : ψ '' {q : ℝ × ℝ | |q.1| < Θ ∧ P q.1 q.2} = U := by
      ext z; simp only [U, mem_image, Prod.exists, Set.mem_ofPred_eq]
      refine ⟨fun ⟨θ, r, ⟨hθ, hPr⟩, hz⟩ ↦ ?_, fun ⟨hθ, hPz⟩ ↦ ?_⟩
      · obtain ⟨_, hnr, harg⟩ := shift_of_polar hk (hP_pos _ _ hθ hPr)
          ⟨by linarith [abs_lt.mp hθ], (abs_lt.mp hθ).2.trans_le hΘ⟩
        rw [← hz]; dsimp only [ψ]
        rw [harg, hnr]; exact ⟨hθ, hPr⟩
      · exact ⟨(1 + z / (k : ℂ)).arg, ‖1 + z / (k : ℂ)‖, ⟨hθ, hPz⟩, (z_eq_of_shift hk z).symm⟩
    exact himg ▸ hP_pre.image ψ (Continuous.continuousOn (by fun_prop))
  have hdom_eq : {z ∈ domainF (k : WithTop ℝ) γ | |(1 + z / (k : ℂ)).arg| < Θ ∧
      P (1 + z / (k : ℂ)).arg ‖1 + z / (k : ℂ)‖} =
      if γ = 0 then U else U \ {-1 / (γ : ℂ)} := by
    ext z; split_ifs with hγ
    · subst hγ; simp only [U, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro ⟨hθ, hPz⟩; rw [mem_domainF_coe_iff_of_shiftedPolar hk (hP_pos _ _ hθ hPz)
        (hθ.trans_le hΘ)]; simp
    · have hγC : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
      simp only [U, Set.mem_sdiff, mem_singleton_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hd, hθ, hPz⟩ ↦ ⟨⟨hθ, hPz⟩, fun heq ↦ ?_⟩, fun ⟨⟨hθ, hPz⟩, hne⟩ ↦
        ⟨(mem_domainF_coe_iff_of_shiftedPolar hk (hP_pos _ _ hθ hPz) (hθ.trans_le hΘ)).mpr ?_,
          hθ, hPz⟩⟩
      · rw [mem_domainF_coe_iff_of_shiftedPolar hk (hP_pos _ _ hθ hPz) (hθ.trans_le hΘ), heq]
          at hd
        exact hd (by field_simp [hγC]; ring)
      · intro h0; exact hne (mul_left_cancel₀ hγC (by field_simp [hγC]; linear_combination h0))
  refine ⟨(isOpen_domainF _ _).inter hU_open, ?_⟩
  rw [hdom_eq]; split_ifs; · exact hU_pre
  · exact isPreconnected_sdiff_singleton hU_open hU_pre _

private lemma epigraph_open_preconnected_R2 {Θ : ℝ} {r₁ : ℝ → ℝ}
    (hr₁_cont : ContinuousOn r₁ (Ioo (-Θ) Θ)) :
    IsOpen {q : ℝ × ℝ | |q.1| < Θ ∧ r₁ q.1 < q.2} ∧
      IsPreconnected {q : ℝ × ℝ | |q.1| < Θ ∧ r₁ q.1 < q.2} := by
  have hopen : IsOpen {q : ℝ × ℝ | |q.1| < Θ ∧ r₁ q.1 < q.2} := by
    rw [Metric.isOpen_iff]; intro q ⟨hq1, hq2⟩
    have hc : ContinuousAt (fun p : ℝ × ℝ ↦ p.2 - r₁ p.1) q :=
      continuousAt_snd.sub ((hr₁_cont.continuousAt
        (Ioo_mem_nhds (abs_lt.mp hq1).1 (abs_lt.mp hq1).2)).comp continuousAt_fst)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
      (IsOpen.mem_nhds (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const) hq1)
      (hc.eventually (lt_mem_nhds (sub_pos.mpr hq2))))
    exact ⟨ε, hε, fun p hp ↦ ⟨(hsub hp).1, sub_pos.mp (hsub hp).2⟩⟩
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, r₁ p.1 + p.2)
  have hΦ_cont : ContinuousOn Φ (Ioo (-Θ) Θ ×ˢ Ioi (0 : ℝ)) :=
    continuousOn_fst.prodMk ((hr₁_cont.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1).add
      continuousOn_snd)
  have himg : Φ '' (Ioo (-Θ) Θ ×ˢ Ioi (0 : ℝ)) = {q : ℝ × ℝ | |q.1| < Θ ∧ r₁ q.1 < q.2} := by
    ext ⟨x, y⟩; simp only [Φ, mem_image, mem_prod, mem_Ioo, mem_Ioi, Prod.exists, Prod.mk.injEq,
      Set.mem_ofPred_eq, abs_lt]
    refine ⟨fun ⟨a, b, ⟨ha, hb⟩, e1, e2⟩ ↦ ?_,
      fun ⟨hq1, hq2⟩ ↦ ⟨x, y - r₁ x, ⟨hq1, sub_pos.mpr hq2⟩, rfl, by ring⟩⟩
    subst e1; subst e2; exact ⟨ha, by linarith⟩
  exact ⟨hopen, himg ▸ (isPreconnected_Ioo.prod isPreconnected_Ioi).image Φ hΦ_cont⟩

private lemma band_open_preconnected_R2 {Θ : ℝ} {r₁ r₂ : ℝ → ℝ}
    (hr₁_cont : ContinuousOn r₁ (Ioo (-Θ) Θ)) (hr₂_cont : ContinuousOn r₂ (Ioo (-Θ) Θ))
    (hlt : ∀ θ ∈ Ioo (-Θ) Θ, r₁ θ < r₂ θ) :
    IsOpen {q : ℝ × ℝ | |q.1| < Θ ∧ r₁ q.1 < q.2 ∧ q.2 < r₂ q.1} ∧
      IsPreconnected {q : ℝ × ℝ | |q.1| < Θ ∧ r₁ q.1 < q.2 ∧ q.2 < r₂ q.1} := by
  have hopen : IsOpen {q : ℝ × ℝ | |q.1| < Θ ∧ r₁ q.1 < q.2 ∧ q.2 < r₂ q.1} := by
    have h1 := (epigraph_open_preconnected_R2 hr₁_cont).1
    have h2 : IsOpen {q : ℝ × ℝ | |q.1| < Θ ∧ q.2 < r₂ q.1} := by
      rw [Metric.isOpen_iff]; intro q ⟨hq1, hq2⟩
      have hc : ContinuousAt (fun p : ℝ × ℝ ↦ r₂ p.1 - p.2) q :=
        ((hr₂_cont.continuousAt (Ioo_mem_nhds (abs_lt.mp hq1).1 (abs_lt.mp hq1).2)).comp
          continuousAt_fst).sub continuousAt_snd
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
        (IsOpen.mem_nhds (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const) hq1)
        (hc.eventually (lt_mem_nhds (sub_pos.mpr hq2))))
      exact ⟨ε, hε, fun p hp ↦ ⟨(hsub hp).1, sub_pos.mp (hsub hp).2⟩⟩
    convert h1.inter h2 using 1; ext q; simp; tauto
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, (1 - p.2) * r₁ p.1 + p.2 * r₂ p.1)
  have hΦ_cont : ContinuousOn Φ (Ioo (-Θ) Θ ×ˢ Ioo (0 : ℝ) 1) :=
    continuousOn_fst.prodMk (((continuousOn_const.sub continuousOn_snd).mul
      (hr₁_cont.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1)).add
      (continuousOn_snd.mul (hr₂_cont.comp continuousOn_fst fun _ hp ↦ (mem_prod.mp hp).1)))
  have himg : Φ '' (Ioo (-Θ) Θ ×ˢ Ioo (0 : ℝ) 1) =
      {q : ℝ × ℝ | |q.1| < Θ ∧ r₁ q.1 < q.2 ∧ q.2 < r₂ q.1} := by
    ext ⟨x, y⟩; simp only [Φ, mem_image, mem_prod, mem_Ioo, Prod.exists, Prod.mk.injEq,
      Set.mem_ofPred_eq, abs_lt]
    refine ⟨fun ⟨a, t, ⟨ha, ht0, ht1⟩, e1, e2⟩ ↦ ⟨e1 ▸ ha, ?_, ?_⟩, fun ⟨hq1, h1, h2⟩ ↦ ?_⟩
    · subst e1; nlinarith [hlt a ha]
    · subst e1; nlinarith [hlt a ha]
    · have hd : 0 < r₂ x - r₁ x := sub_pos.mpr (hlt x hq1)
      refine ⟨x, (y - r₁ x) / (r₂ x - r₁ x), ⟨hq1, div_pos (sub_pos.mpr h1) hd,
        (div_lt_one hd).mpr (by linarith)⟩, rfl, by field_simp [hd.ne']; ring⟩
  exact ⟨hopen, himg ▸ (isPreconnected_Ioo.prod isPreconnected_Ioo).image Φ hΦ_cont⟩

/-- Openness of the shifted-polar epigraph $\{z \in \mathcal{D}(f_{\kappa,\gamma}) \mid
|\arg(1+z/\kappa)| < \Theta,\ r_1(\arg(1+z/\kappa)) < \|1+z/\kappa\|\}$. -/
theorem isOpen_polar_epigraph {k Θ γ : ℝ} (hk : 0 < k) (hΘ : Θ ≤ Real.pi) {r₁ : ℝ → ℝ}
    (hr₁_cont : ContinuousOn r₁ (Ioo (-Θ) Θ)) (hr₁_nn : ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ r₁ θ) :
    IsOpen {z ∈ domainF (k : WithTop ℝ) γ |
      |(1 + z / (k : ℂ)).arg| < Θ ∧ r₁ (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖} :=
  (polar_open_preconnected hk hΘ (fun θ _ hθ hr ↦ (hr₁_nn θ (abs_lt.mp hθ)).trans_lt hr)
    (epigraph_open_preconnected_R2 hr₁_cont).1 (epigraph_open_preconnected_R2 hr₁_cont).2 γ).1

/-- Preconnectedness of the shifted-polar epigraph $\{z \in \mathcal{D}(f_{\kappa,\gamma}) \mid
|\arg(1+z/\kappa)| < \Theta,\ r_1(\arg(1+z/\kappa)) < \|1+z/\kappa\|\}$. -/
theorem isPreconnected_polar_epigraph {k Θ γ : ℝ} (hk : 0 < k) (hΘ : Θ ≤ Real.pi) {r₁ : ℝ → ℝ}
    (hr₁_cont : ContinuousOn r₁ (Ioo (-Θ) Θ)) (hr₁_nn : ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ r₁ θ) :
    IsPreconnected {z ∈ domainF (k : WithTop ℝ) γ |
      |(1 + z / (k : ℂ)).arg| < Θ ∧ r₁ (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖} :=
  (polar_open_preconnected hk hΘ (fun θ _ hθ hr ↦ (hr₁_nn θ (abs_lt.mp hθ)).trans_lt hr)
    (epigraph_open_preconnected_R2 hr₁_cont).1 (epigraph_open_preconnected_R2 hr₁_cont).2 γ).2

/-- Openness of the shifted-polar radial band $\{z \in \mathcal{D}(f_{\kappa,\gamma}) \mid
|\arg(1+z/\kappa)| < \Theta,\ r_1(\arg(1+z/\kappa)) < \|1+z/\kappa\| < r_2(\arg(1+z/\kappa))\}$. -/
theorem isOpen_polar_band {k Θ γ : ℝ} (hk : 0 < k) (hΘ : Θ ≤ Real.pi) {r₁ r₂ : ℝ → ℝ}
    (hr₁_cont : ContinuousOn r₁ (Ioo (-Θ) Θ)) (hr₂_cont : ContinuousOn r₂ (Ioo (-Θ) Θ))
    (hr₁_nn : ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ r₁ θ) (hlt : ∀ θ ∈ Ioo (-Θ) Θ, r₁ θ < r₂ θ) :
    IsOpen {z ∈ domainF (k : WithTop ℝ) γ | |(1 + z / (k : ℂ)).arg| < Θ ∧
      r₁ (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖ ∧
      ‖1 + z / (k : ℂ)‖ < r₂ (1 + z / (k : ℂ)).arg} :=
  (polar_open_preconnected (P := fun θ r ↦ r₁ θ < r ∧ r < r₂ θ) hk hΘ
    (fun θ _ hθ hr ↦ (hr₁_nn θ (abs_lt.mp hθ)).trans_lt hr.1)
    (band_open_preconnected_R2 hr₁_cont hr₂_cont hlt).1
    (band_open_preconnected_R2 hr₁_cont hr₂_cont hlt).2 γ).1

/-- Preconnectedness of the shifted-polar radial band $\{z \in \mathcal{D}(f_{\kappa,\gamma}) \mid
|\arg(1+z/\kappa)| < \Theta,\ r_1(\arg(1+z/\kappa)) < \|1+z/\kappa\| < r_2(\arg(1+z/\kappa))\}$. -/
theorem isPreconnected_polar_band {k Θ γ : ℝ} (hk : 0 < k) (hΘ : Θ ≤ Real.pi) {r₁ r₂ : ℝ → ℝ}
    (hr₁_cont : ContinuousOn r₁ (Ioo (-Θ) Θ)) (hr₂_cont : ContinuousOn r₂ (Ioo (-Θ) Θ))
    (hr₁_nn : ∀ θ ∈ Ioo (-Θ) Θ, 0 ≤ r₁ θ) (hlt : ∀ θ ∈ Ioo (-Θ) Θ, r₁ θ < r₂ θ) :
    IsPreconnected {z ∈ domainF (k : WithTop ℝ) γ | |(1 + z / (k : ℂ)).arg| < Θ ∧
      r₁ (1 + z / (k : ℂ)).arg < ‖1 + z / (k : ℂ)‖ ∧
      ‖1 + z / (k : ℂ)‖ < r₂ (1 + z / (k : ℂ)).arg} :=
  (polar_open_preconnected (P := fun θ r ↦ r₁ θ < r ∧ r < r₂ θ) hk hΘ
    (fun θ _ hθ hr ↦ (hr₁_nn θ (abs_lt.mp hθ)).trans_lt hr.1)
    (band_open_preconnected_R2 hr₁_cont hr₂_cont hlt).1
    (band_open_preconnected_R2 hr₁_cont hr₂_cont hlt).2 γ).2

private lemma abs_arg_le_of_mem_closure_aux {Θ : ℝ} (hΘ : Θ ≤ Real.pi) {T : Set ℂ}
    (hT : ∀ w ∈ T, |w.arg| < Θ) {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hcl : w₀ ∈ closure T) :
    |w₀.arg| ≤ Θ := by
  obtain ⟨w₁, _, hw₁⟩ := mem_closure_iff.mp hcl univ isOpen_univ trivial
  have hΘ_mem : Θ ∈ Icc 0 Real.pi := ⟨((abs_nonneg _).trans_lt (hT w₁ hw₁)).le, hΘ⟩
  by_contra hgt; push Not at hgt
  have hcos_lt : w₀.re / ‖w₀‖ < Real.cos Θ := by
    rw [← Complex.cos_arg hw₀, ← Real.cos_abs w₀.arg]
    exact Real.strictAntiOn_cos hΘ_mem ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ hgt
  have hc : ContinuousAt (fun w : ℂ ↦ w.re / ‖w‖) w₀ :=
    Complex.continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hw₀)
  have hnhds : {w : ℂ | w ≠ 0 ∧ w.re / ‖w‖ < Real.cos Θ} ∈ 𝓝 w₀ :=
    (eventually_ne_nhds hw₀).and (hc.eventually (gt_mem_nhds hcos_lt))
  obtain ⟨w, ⟨hw_ne, hw_lt⟩, hwT⟩ := mem_closure_iff_nhds.mp hcl _ hnhds
  have hcos_gt : Real.cos Θ < w.re / ‖w‖ := by
    rw [← Complex.cos_arg hw_ne, ← Real.cos_abs w.arg]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩ hΘ_mem (hT w hwT)
  exact lt_asymm hw_lt hcos_gt

/-- If $|\arg(1 + u/\kappa)| < \Theta \le \pi$ for all $u \in S$ and $\kappa > 0$, then every
$z \in \overline{S}$ with $\|1 + z/\kappa\| > 0$ satisfies $|\arg(1 + z/\kappa)| \le \Theta$. -/
theorem abs_arg_le_of_mem_closure {k Θ : ℝ} (hk : 0 < k) (hΘ : Θ ≤ Real.pi) {S : Set ℂ}
    (hS : ∀ u ∈ S, |(1 + u / (k : ℂ)).arg| < Θ) {z : ℂ} (hr : 0 < ‖1 + z / (k : ℂ)‖)
    (hz : z ∈ closure S) : |(1 + z / (k : ℂ)).arg| ≤ Θ := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have harg : ∀ u : ℂ, ((k : ℂ) + u).arg = (1 + u / (k : ℂ)).arg := fun u ↦ by
    rw [show (k : ℂ) + u = (k : ℂ) * (1 + u / (k : ℂ)) by field_simp [hkC],
      Complex.arg_real_mul _ hk]
  rw [← harg z]
  refine abs_arg_le_of_mem_closure_aux hΘ ?_ ?_
    (image_closure_subset_closure_image (by fun_prop : Continuous fun u : ℂ ↦ (k : ℂ) + u)
      (mem_image_of_mem _ hz))
  · rintro _ ⟨u, hu, rfl⟩; rw [harg u]; exact hS u hu
  · rw [show (k : ℂ) + z = (k : ℂ) * (1 + z / (k : ℂ)) by field_simp [hkC]]
    exact mul_ne_zero hkC (norm_pos_iff.mp hr)

/-! ### Boundary Asymptotes and Vertical-Asymptote Counterexample -/

/-- Boundary asymptote at $\theta_1 = \pi/(\kappa + 1)$ for the linear case $a = 0$
($\kappa > 0$, $\kappa \neq 1$), including both $+\theta_1^-$ and $-\theta_1^+$ limits. -/
theorem tendsto_polar_asymptote_zero {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) :
    let θ₁ := Real.pi / (k + 1)
    let z : ℝ → ℂ :=
      fun θ ↦ (k : ℂ) * ((polarRZero k θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1)
    Tendsto (polarRZero k) (𝓝[<] θ₁) atTop ∧
      Tendsto (fun θ ↦ (z θ).im - Real.tan θ₁ * ((z θ).re + k ^ 2 / (k + 1))) (𝓝[<] θ₁) (𝓝 0) ∧
      Tendsto (polarRZero k) (𝓝[>] (-θ₁)) atTop ∧
      Tendsto (fun θ ↦ (z θ).im + Real.tan θ₁ * ((z θ).re + k ^ 2 / (k + 1)))
        (𝓝[>] (-θ₁)) (𝓝 0) := by
  intro θ₁ z
  have hk1_pos : 0 < k + 1 := by linarith
  have hθ₁_pos : 0 < θ₁ := div_pos Real.pi_pos hk1_pos
  have hkθ₁ : k * θ₁ = Real.pi - θ₁ := by dsimp [θ₁]; field_simp [hk1_pos.ne']; ring
  have hsin_θ₁ : 0 < Real.sin θ₁ :=
    Real.sin_pos_of_mem_Ioo ⟨hθ₁_pos, (div_lt_iff₀ hk1_pos).mpr (by nlinarith [Real.pi_pos])⟩
  have hcos_ne : Real.cos θ₁ ≠ 0 := by
    rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt
        ((div_lt_div_iff₀ (by norm_num) hk1_pos).mpr (by nlinarith [Real.pi_pos]))
        ((div_lt_iff₀ hk1_pos).mpr (by nlinarith [Real.pi_pos]))).ne
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ₁_pos],
        (div_lt_div_iff₀ hk1_pos (by norm_num)).mpr (by nlinarith [Real.pi_pos])⟩).ne'
  have hsin0 : Tendsto (fun θ : ℝ ↦ Real.sin ((k + 1) * θ)) (𝓝[<] θ₁) (𝓝 0) := by
    simpa [θ₁, mul_div_cancel₀ _ hk1_pos.ne'] using
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin ((k + 1) * θ)).tendsto θ₁).mono_left
        nhdsWithin_le_nhds
  have hden : Tendsto (fun θ : ℝ ↦ (Real.sin ((k + 1) * θ))⁻¹) (𝓝[<] θ₁) atTop :=
    Filter.Tendsto.inv_tendsto_nhdsGT_zero <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsin0 (by
        filter_upwards [Ioo_mem_nhdsLT hθ₁_pos] with θ hθ
        exact Real.sin_pos_of_mem_Ioo ⟨mul_pos hk1_pos hθ.1,
          by have := (lt_div_iff₀ hk1_pos).mp hθ.2; linarith⟩)
  have hnum : Tendsto (fun θ : ℝ ↦ Real.sin (k * θ)) (𝓝[<] θ₁) (𝓝 (Real.sin θ₁)) := by
    simpa [hkθ₁, Real.sin_pi_sub] using
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin (k * θ)).tendsto θ₁).mono_left
        nhdsWithin_le_nhds
  have hr_top : Tendsto (polarRZero k) (𝓝[<] θ₁) atTop :=
    (hden.atTop_mul_pos hsin_θ₁ hnum).congr' <| by
      filter_upwards [Ioo_mem_nhdsLT hθ₁_pos] with θ hθ
      rw [polarRZero_of_ne_zero hθ.1.ne', div_eq_inv_mul]
  have hlim_pos : Tendsto (fun θ ↦ (z θ).im - Real.tan θ₁ * ((z θ).re + k ^ 2 / (k + 1)))
      (𝓝[<] θ₁) (𝓝 0) := by
    let g : ℝ → ℝ := fun θ ↦ -(k / Real.cos θ₁) *
      (Real.sin (k * θ) * Real.sinc (θ₁ - θ) / ((k + 1) * Real.sinc ((k + 1) * (θ₁ - θ)))) +
      Real.tan θ₁ * (k - k ^ 2 / (k + 1))
    have hg_cont : ContinuousAt g θ₁ := ContinuousAt.add
      (continuousAt_const.mul <|
        ((by fun_prop : Continuous fun θ : ℝ ↦
          Real.sin (k * θ) * Real.sinc (θ₁ - θ)).continuousAt).div
          ((by fun_prop : Continuous fun θ : ℝ ↦
            (k + 1) * Real.sinc ((k + 1) * (θ₁ - θ))).continuousAt)
          (by simp [hk1_pos.ne']))
      continuousAt_const
    have hg_val : g θ₁ = 0 := by
      simp only [g, sub_self, Real.sinc_zero, mul_one, mul_zero, hkθ₁, Real.sin_pi_sub,
        Real.tan_eq_sin_div_cos]; field_simp [hcos_ne, hk1_pos.ne']; ring
    rw [← hg_val]; refine (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hθ₁_pos] with θ hθ
    obtain ⟨hre, him⟩ := polar_re_im k (polarRZero k θ) θ
    have hd_pos : 0 < θ₁ - θ := sub_pos.mpr hθ.2
    have hkd_lt : (k + 1) * (θ₁ - θ) < Real.pi := by
      have : (k + 1) * (θ₁ - θ) = Real.pi - (k + 1) * θ := by dsimp [θ₁]; field_simp [hk1_pos.ne']
      linarith [mul_pos hk1_pos hθ.1]
    have hsinc_ne : Real.sinc ((k + 1) * (θ₁ - θ)) ≠ 0 :=
      (Real.sinc_pos (abs_lt.mpr ⟨by linarith [Real.pi_pos, mul_pos hk1_pos hd_pos], hkd_lt⟩)).ne'
    have hsin_k1 : Real.sin ((k + 1) * θ) =
        (k + 1) * (θ₁ - θ) * Real.sinc ((k + 1) * (θ₁ - θ)) := by
      have : (k + 1) * θ = Real.pi - (k + 1) * (θ₁ - θ) := by
        dsimp [θ₁]; field_simp [hk1_pos.ne']; ring
      rw [this, Real.sin_pi_sub, Real.sinc_of_ne_zero (mul_pos hk1_pos hd_pos).ne',
        mul_div_cancel₀ _ (mul_pos hk1_pos hd_pos).ne']
    have hdiff : Real.sin θ * Real.cos θ₁ - Real.sin θ₁ * Real.cos θ =
        -(θ₁ - θ) * Real.sinc (θ₁ - θ) := by
      rw [show Real.sin θ * Real.cos θ₁ - Real.sin θ₁ * Real.cos θ = -Real.sin (θ₁ - θ) by
        rw [Real.sin_sub]; ring, Real.sinc_of_ne_zero hd_pos.ne', neg_mul,
        mul_div_cancel₀ _ hd_pos.ne']
    dsimp only [z, g]
    rw [hre, him, Real.tan_eq_sin_div_cos, show k * polarRZero k θ * Real.sin θ -
      Real.sin θ₁ / Real.cos θ₁ * (k * (polarRZero k θ * Real.cos θ - 1) + k ^ 2 / (k + 1)) =
      (k * polarRZero k θ / Real.cos θ₁) * (Real.sin θ * Real.cos θ₁ - Real.sin θ₁ * Real.cos θ) +
        (Real.sin θ₁ / Real.cos θ₁) * (k - k ^ 2 / (k + 1)) by field_simp [hcos_ne]; ring,
      hdiff, polarRZero_of_ne_zero hθ.1.ne', hsin_k1]
    generalize θ₁ = t at hd_pos hsinc_ne hcos_ne ⊢
    generalize Real.sinc ((k + 1) * (t - θ)) = sc at hsinc_ne ⊢
    have hsin_ne : (k + 1) * (t - θ) * sc ≠ 0 := mul_ne_zero (mul_pos hk1_pos hd_pos).ne' hsinc_ne
    field_simp [hcos_ne, hd_pos.ne', hk1_pos.ne', hsinc_ne, hsin_ne]
  have hneg_map : Tendsto (fun θ : ℝ ↦ -θ) (𝓝[>] (-θ₁)) (𝓝[<] θ₁) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (-θ₁)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun θ (h : -θ₁ < θ) ↦ by change -θ < θ₁; linarith)
  refine ⟨hr_top, hlim_pos, (hr_top.comp hneg_map).congr fun θ ↦ by simp [polarRZero_neg], ?_⟩
  simpa using ((hlim_pos.comp hneg_map).neg).congr fun θ ↦ by
    obtain ⟨hre1, him1⟩ := polar_re_im k (polarRZero k (-θ)) (-θ)
    obtain ⟨hre2, him2⟩ := polar_re_im k (polarRZero k θ) θ
    dsimp only [z, Function.comp_def]; rw [hre1, him1, hre2, him2, polarRZero_neg, Real.cos_neg,
      Real.sin_neg]; ring

private lemma tendsto_polarB_nhdsLT_pi_div_aux {k : ℝ} (hk : 1 < k) (a : ℝ) :
    Tendsto (polarB k a) (𝓝[<] (Real.pi / k)) atBot := by
  have hk0 : 0 < k := by linarith
  have hθ₀_pos : 0 < Real.pi / k := div_pos Real.pi_pos hk0
  have hθ₀_lt : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hcot : Tendsto (fun θ : ℝ ↦ Real.sin θ * (Real.cos (k * θ) / Real.sin (k * θ)))
      (𝓝[<] (Real.pi / k)) atBot := by
    have hnum : Tendsto (fun θ : ℝ ↦ Real.sin θ * Real.cos (k * θ)) (𝓝[<] (Real.pi / k))
        (𝓝 (-Real.sin (Real.pi / k))) := by
      simpa [mul_div_cancel₀ _ hk0.ne'] using
        ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ * Real.cos (k * θ)).tendsto
          (Real.pi / k)).mono_left nhdsWithin_le_nhds
    have hsin0 : Tendsto (fun θ : ℝ ↦ Real.sin (k * θ)) (𝓝[<] (Real.pi / k)) (𝓝 0) := by
      simpa [mul_div_cancel₀ _ hk0.ne'] using
        ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin (k * θ)).tendsto
          (Real.pi / k)).mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun θ : ℝ ↦ (Real.sin (k * θ))⁻¹) (𝓝[<] (Real.pi / k)) atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero <|
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsin0
          (by filter_upwards [Ioo_mem_nhdsLT hθ₀_pos] with θ hθ
              exact Real.sin_pos_of_mem_Ioo ⟨mul_pos hk0 hθ.1,
                mul_comm θ k ▸ (lt_div_iff₀ hk0).mp hθ.2⟩)
    exact (hden.atTop_mul_neg (neg_neg_of_pos (Real.sin_pos_of_mem_Ioo ⟨hθ₀_pos, hθ₀_lt⟩))
      hnum).congr fun θ ↦ by ring
  have hcos : Tendsto (fun θ : ℝ ↦ (1 - 2 * a) * Real.cos θ) (𝓝[<] (Real.pi / k))
      (𝓝 ((1 - 2 * a) * Real.cos (Real.pi / k))) :=
    ((by fun_prop : Continuous fun θ : ℝ ↦ (1 - 2 * a) * Real.cos θ).tendsto
      (Real.pi / k)).mono_left nhdsWithin_le_nhds
  exact (hcos.add_atBot hcot).congr' <| by
    filter_upwards [Ioo_mem_nhdsLT hθ₀_pos] with θ hθ; exact (polarB_of_ne_zero hθ.1.ne').symm

/-- Boundary asymptote at $\theta_0 = \pi/\kappa$ for $a > 0$ and $\kappa > 1$, proving both the
normal-form asymptote valid for all $\kappa > 1$ (including $\kappa = 2$) and the slope-intercept
form when $\kappa \neq 2$. -/
theorem tendsto_polar_asymptote_pos {k a : ℝ} (hk : 1 < k) (ha : 0 < a) :
    let θ₀ := Real.pi / k
    let z : ℝ → ℂ :=
      fun θ ↦ (k : ℂ) * ((polarRPlus k a θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1)
    Tendsto (polarRPlus k a) (𝓝[<] θ₀) atTop ∧
      Tendsto (fun θ ↦ (z θ).re * Real.sin θ₀ - (z θ).im * Real.cos θ₀) (𝓝[<] θ₀)
        (𝓝 ((1 / a - k) * Real.sin θ₀)) ∧
      (k ≠ 2 → Tendsto (fun θ ↦ (z θ).im - Real.tan θ₀ * ((z θ).re + k - 1 / a))
        (𝓝[<] θ₀) (𝓝 0)) := by
  intro θ₀ z; have hk0 : 0 < k := by linarith
  have hθ₀_pos : 0 < θ₀ := div_pos Real.pi_pos hk0
  have hθ₀_lt : θ₀ < Real.pi := (div_lt_iff₀ hk0).mpr (by nlinarith [Real.pi_pos])
  have hb_bot : Tendsto (polarB k a) (𝓝[<] θ₀) atBot := tendsto_polarB_nhdsLT_pi_div_aux hk a
  have hnb_top : Tendsto (fun θ ↦ -polarB k a θ) (𝓝[<] θ₀) atTop :=
    tendsto_neg_atBot_atTop.comp hb_bot
  have hr_top : Tendsto (polarRPlus k a) (𝓝[<] θ₀) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] θ₀) ?_
      (Tendsto.atTop_div_const (by positivity : 0 < 2 * a) hnb_top)
    filter_upwards [hb_bot.eventually (eventually_le_atBot (-2 * a))] with θ hθ
    rw [polarRPlus_def]
    exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (polarDisc k a θ)])
      (by positivity)
  have hsum_zero : Tendsto (fun θ ↦ polarRPlus k a θ + polarB k a θ / a) (𝓝[<] θ₀) (𝓝 0) := by
    have hden_top : Tendsto (fun θ ↦ -polarB k a θ + Real.sqrt (polarDisc k a θ))
        (𝓝[<] θ₀) atTop :=
      tendsto_atTop_mono (fun θ ↦ by linarith [Real.sqrt_nonneg (polarDisc k a θ)]) hnb_top
    have h4 : Tendsto (fun θ ↦ 2 * ((1 - a) * (-polarB k a θ + Real.sqrt (polarDisc k a θ))⁻¹))
        (𝓝[<] θ₀) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden_top))
    refine h4.congr' ?_
    filter_upwards [hb_bot.eventually (eventually_lt_atBot (-2 * a))] with θ hb_lt
    have hb_sq : 4 * a ^ 2 < polarB k a θ ^ 2 := by nlinarith
    have hD_nn : 0 ≤ polarDisc k a θ := by rw [polarDisc_def]; nlinarith
    have hden_pos : 0 < -polarB k a θ + Real.sqrt (polarDisc k a θ) := by
      linarith [Real.sqrt_nonneg (polarDisc k a θ)]
    have hsq : Real.sqrt (polarDisc k a θ) ^ 2 = polarB k a θ ^ 2 - 4 * a * (a - 1) := by
      rw [Real.sq_sqrt hD_nn, polarDisc_def]
    rw [polarRPlus_def]; field_simp [ha.ne', hden_pos.ne']; linear_combination -hsq
  have hnorm : Tendsto (fun θ ↦ (z θ).re * Real.sin θ₀ - (z θ).im * Real.cos θ₀) (𝓝[<] θ₀)
      (𝓝 ((1 / a - k) * Real.sin θ₀)) := by
    let g : ℝ → ℝ := fun θ ↦ -k * (polarRPlus k a θ + polarB k a θ / a) * Real.sin (θ - θ₀) +
      ((k / a) * (1 - 2 * a) * Real.cos θ * Real.sin (θ - θ₀) -
      (1 / a) * Real.sin θ * Real.cos (k * θ) *
        (Real.sinc (θ₀ - θ) / Real.sinc (k * (θ₀ - θ))) - k * Real.sin θ₀)
    have hg_lim : Tendsto g (𝓝[<] θ₀) (𝓝 ((1 / a - k) * Real.sin θ₀)) := by
      have h1 : Tendsto (fun θ ↦ -k * (polarRPlus k a θ + polarB k a θ / a) * Real.sin (θ - θ₀))
          (𝓝[<] θ₀) (𝓝 0) := by
        simpa using ((hsum_zero.const_mul (-k)).mul
          (((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin (θ - θ₀)).tendsto θ₀).mono_left
            nhdsWithin_le_nhds))
      have h2 : ContinuousAt (fun θ ↦ (k / a) * (1 - 2 * a) * Real.cos θ * Real.sin (θ - θ₀) -
          (1 / a) * Real.sin θ * Real.cos (k * θ) *
            (Real.sinc (θ₀ - θ) / Real.sinc (k * (θ₀ - θ))) - k * Real.sin θ₀) θ₀ :=
        ContinuousAt.sub (ContinuousAt.sub (by fun_prop) <| ContinuousAt.mul (by fun_prop) <|
          ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sinc (θ₀ - θ)).continuousAt).div
            ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sinc (k * (θ₀ - θ))).continuousAt)
            (by simp)) continuousAt_const
      have hval : (0 : ℝ) + ((k / a) * (1 - 2 * a) * Real.cos θ₀ * Real.sin (θ₀ - θ₀) -
          (1 / a) * Real.sin θ₀ * Real.cos (k * θ₀) *
            (Real.sinc (θ₀ - θ₀) / Real.sinc (k * (θ₀ - θ₀))) - k * Real.sin θ₀) =
          (1 / a - k) * Real.sin θ₀ := by
        have hkθ₀ : k * θ₀ = Real.pi := mul_div_cancel₀ _ hk0.ne'
        simp only [sub_self, mul_zero, Real.sin_zero, Real.sinc_zero, hkθ₀, Real.cos_pi]; ring
      rw [← hval]; exact h1.add (h2.tendsto.mono_left nhdsWithin_le_nhds)
    refine hg_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hθ₀_pos] with θ hθ
    obtain ⟨hre, him⟩ := polar_re_im k (polarRPlus k a θ) θ
    have hd : 0 < θ₀ - θ := sub_pos.mpr hθ.2
    have hkd_lt : k * (θ₀ - θ) < Real.pi := by
      have : k * (θ₀ - θ) = Real.pi - k * θ := by dsimp [θ₀]; field_simp [hk0.ne']
      linarith [mul_pos hk0 hθ.1]
    have hsinc_ne : Real.sinc (k * (θ₀ - θ)) ≠ 0 :=
      (Real.sinc_pos (abs_lt.mpr ⟨by linarith [Real.pi_pos, mul_pos hk0 hd], hkd_lt⟩)).ne'
    have hsin_kθ : Real.sin (k * θ) = k * (θ₀ - θ) * Real.sinc (k * (θ₀ - θ)) := by
      have : k * θ = Real.pi - k * (θ₀ - θ) := by dsimp [θ₀]; field_simp [hk0.ne']; ring
      rw [this, Real.sin_pi_sub, Real.sinc_of_ne_zero (mul_pos hk0 hd).ne',
        mul_div_cancel₀ _ (mul_pos hk0 hd).ne']
    have hsin_d : Real.sin (θ - θ₀) = -(θ₀ - θ) * Real.sinc (θ₀ - θ) := by
      rw [show θ - θ₀ = -(θ₀ - θ) by ring, Real.sin_neg, Real.sinc_of_ne_zero hd.ne',
         neg_mul, mul_div_cancel₀ _ hd.ne']
    have htrig : Real.cos θ * Real.sin θ₀ - Real.sin θ * Real.cos θ₀ =
        (θ₀ - θ) * Real.sinc (θ₀ - θ) := by
      rw [show Real.cos θ * Real.sin θ₀ - Real.sin θ * Real.cos θ₀ = -Real.sin (θ - θ₀) by
        rw [Real.sin_sub]; ring, hsin_d]; ring
    dsimp only [z, g]
    rw [hre, him, show k * (polarRPlus k a θ * Real.cos θ - 1) * Real.sin θ₀ -
      k * polarRPlus k a θ * Real.sin θ * Real.cos θ₀ =
      k * polarRPlus k a θ * (Real.cos θ * Real.sin θ₀ - Real.sin θ * Real.cos θ₀) -
        k * Real.sin θ₀ by ring, htrig, polarB_of_ne_zero hθ.1.ne', hsin_kθ, hsin_d]
    generalize θ₀ = t at hd hsinc_ne ⊢
    generalize Real.sinc (k * (t - θ)) = sc at hsinc_ne ⊢
    have hsk_ne : k * (t - θ) * sc ≠ 0 := mul_ne_zero (mul_pos hk0 hd).ne' hsinc_ne
    field_simp [ha.ne', hk0.ne', hd.ne', hsinc_ne, hsk_ne]; ring
  refine ⟨hr_top, hnorm, fun hk2 ↦ ?_⟩
  have hcos_ne : Real.cos θ₀ ≠ 0 := by
    rcases lt_or_gt_of_ne hk2 with hlt | hgt
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt
        (div_lt_div_of_pos_left Real.pi_pos hk0 hlt) (by linarith [hθ₀_lt, Real.pi_pos])).ne
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ₀_pos],
        div_lt_div_of_pos_left Real.pi_pos (by norm_num) hgt⟩).ne'
  have hmul := (hnorm.const_mul (-1 / Real.cos θ₀)).add_const
    (((1 / a - k) * Real.sin θ₀) / Real.cos θ₀)
  have h0 : -1 / Real.cos θ₀ * ((1 / a - k) * Real.sin θ₀) +
      (1 / a - k) * Real.sin θ₀ / Real.cos θ₀ = 0 := by field_simp [hcos_ne]; ring
  rw [h0] at hmul; refine hmul.congr fun θ ↦ ?_
  rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_ne]; ring

/-- Symmetric boundary asymptote at $-\theta_0 = -\pi/\kappa$ for $a > 0$ and $\kappa > 1$,
giving both the normal-form asymptote valid for all $\kappa > 1$ and the slope-intercept form
when $\kappa \neq 2$. -/
theorem tendsto_polar_asymptote_pos_neg {k a : ℝ} (hk : 1 < k) (ha : 0 < a) :
    let θ₀ := Real.pi / k
    let z : ℝ → ℂ :=
      fun θ ↦ (k : ℂ) * ((polarRPlus k a θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1)
    Tendsto (polarRPlus k a) (𝓝[>] (-θ₀)) atTop ∧
      Tendsto (fun θ ↦ (z θ).re * Real.sin θ₀ + (z θ).im * Real.cos θ₀) (𝓝[>] (-θ₀))
        (𝓝 ((1 / a - k) * Real.sin θ₀)) ∧
      (k ≠ 2 → Tendsto (fun θ ↦ (z θ).im + Real.tan θ₀ * ((z θ).re + k - 1 / a))
        (𝓝[>] (-θ₀)) (𝓝 0)) := by
  intro θ₀ z
  obtain ⟨hr_top, hnorm, hslope⟩ := tendsto_polar_asymptote_pos hk ha
  have hneg_map : Tendsto (fun θ : ℝ ↦ -θ) (𝓝[>] (-θ₀)) (𝓝[<] θ₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (-θ₀)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun θ (h : -θ₀ < θ) ↦ by change -θ < θ₀; linarith)
  refine ⟨(hr_top.comp hneg_map).congr fun θ ↦ by simp [polarRPlus_neg],
    (hnorm.comp hneg_map).congr fun θ ↦ ?_, fun hk2 ↦ ?_⟩
  · obtain ⟨hre1, him1⟩ := polar_re_im k (polarRPlus k a (-θ)) (-θ)
    obtain ⟨hre2, him2⟩ := polar_re_im k (polarRPlus k a θ) θ
    dsimp only [z, Function.comp_def]
    rw [hre1, him1, hre2, him2, polarRPlus_neg, Real.cos_neg, Real.sin_neg]; ring
  · simpa using (((hslope hk2).comp hneg_map).neg).congr fun θ ↦ by
      obtain ⟨hre1, him1⟩ := polar_re_im k (polarRPlus k a (-θ)) (-θ)
      obtain ⟨hre2, him2⟩ := polar_re_im k (polarRPlus k a θ) θ
      dsimp only [z, Function.comp_def]
      rw [hre1, him1, hre2, him2, polarRPlus_neg, Real.cos_neg, Real.sin_neg]; ring

/-- Concrete counterexample at $\kappa = 2$, $a = 1$ ($\theta_0 = \pi/2$): $\cos\theta_0 = 0$
(so $\tan\theta_0$ is undefined), while $\mathrm{Re}\,z(\theta) \to -1$ and
$\mathrm{Im}\,z(\theta) \to +\infty$, so no finite slope $m \in \mathbb{R}$ gives an oblique
asymptote $y = m(x + 2 - 1/a)$ along the vertical asymptote $x = -1$. -/
theorem prop_Omega_asymptote_kappa_two_vertical_counterexample :
    let θ₀ : ℝ := Real.pi / 2
    let z : ℝ → ℂ :=
      fun θ ↦ ((2 : ℝ) : ℂ) * ((polarRPlus 2 1 θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 1)
    Real.cos θ₀ = 0 ∧ Tendsto (fun θ ↦ (z θ).re) (𝓝[<] θ₀) (𝓝 (-1)) ∧
      Tendsto (fun θ ↦ (z θ).im) (𝓝[<] θ₀) atTop ∧
      ∀ m : ℝ, ¬ Tendsto (fun θ ↦ (z θ).im - m * ((z θ).re + 2 - 1 / 1)) (𝓝[<] θ₀) (𝓝 0) := by
  intro θ₀ z
  obtain ⟨hr_top, hnorm, _⟩ := tendsto_polar_asymptote_pos (k := 2) (a := 1) (by norm_num)
    zero_lt_one
  have hcos : Real.cos θ₀ = 0 := Real.cos_pi_div_two
  have hre : Tendsto (fun θ ↦ (z θ).re) (𝓝[<] θ₀) (𝓝 (-1)) := by
    have hval : (1 / (1 : ℝ) - 2) * Real.sin (Real.pi / 2) = -1 := by
      rw [Real.sin_pi_div_two]; norm_num
    rw [hval] at hnorm
    exact hnorm.congr fun θ ↦ by
      dsimp only [θ₀, z]; rw [Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have him : Tendsto (fun θ ↦ (z θ).im) (𝓝[<] θ₀) atTop := by
    have hsin : Tendsto (fun θ : ℝ ↦ 2 * Real.sin θ) (𝓝[<] θ₀) (𝓝 2) := by
      simpa [θ₀, Real.sin_pi_div_two] using
        ((by fun_prop : Continuous fun θ : ℝ ↦ 2 * Real.sin θ).tendsto θ₀).mono_left
          nhdsWithin_le_nhds
    refine (hr_top.atTop_mul_pos (by norm_num : (0 : ℝ) < 2) hsin).congr fun θ ↦ ?_
    dsimp only [z]; rw [(polar_re_im 2 (polarRPlus 2 1 θ) θ).2]; ring
  refine ⟨hcos, hre, him, fun m hbad ↦ ?_⟩
  have hlin : Tendsto (fun θ ↦ m * ((z θ).re + 2 - 1 / 1)) (𝓝[<] θ₀) (𝓝 0) := by
    convert ((hre.add_const 2).sub_const (1 / (1 : ℝ))).const_mul m; ring
  have him_nhds : Tendsto (fun θ ↦ (z θ).im) (𝓝[<] θ₀) (𝓝 0) := by
    simpa using hbad.add hlin
  have : (𝓝[<] θ₀).NeBot := nhdsLT_neBot θ₀
  exact not_tendsto_atTop_of_tendsto_nhds him_nhds him

end Papers.arxiv_2011_06199
