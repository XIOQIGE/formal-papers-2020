module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranadip Gangopadhyay, Anjali Shriwastawa,
   Bankteshwar Tiwari, "On equivalence of two non-Riemannian curvatures in warped product
   Finsler metrics", arXiv:2011.12045, https://arxiv.org/abs/2011.12045. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.VolumeDensity
public import Papers.arxiv_2011_12045.ECurvature

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Volume Forms, Isotropic $S$-Curvature, and Equivalence with Isotropic $E$-Curvature

Busemann--Hausdorff and Holmes--Thompson volume densities for warped product Finsler metrics
(Lemma 3.1), characterization of isotropic $S$-curvature via the radial ODE
`Φ_s + (m + 1) Ψ + g(r) s = (m + 2) c(x) φ` (Theorem 3.2), the equivalence between isotropic
$S$-curvature and isotropic $E$-curvature (Theorem 1.1), intended-domain non-vacuity witnesses,
and compiling counterexamples documenting source discrepancies.

## Main declarations

- **Volume form factors (Lemma 3.1 / `\label{lm1}`)**: `warpedBHFactor`, `warpedHTFactor`,
  `warpedBHTrigFactor`, `warpedHTTrigFactor`, `warpedBHFactor_eq_warpedBHTrigFactor`,
  `warpedHTFactor_eq_warpedHTTrigFactor`, `busemannHausdorffSigma_warpedFinslerOfPhi`,
  `warpedBHFactor_pos`, `holmesThompsonSigma_warpedFinslerOfPhi`, `warpedHTFactor_pos`.
- **Isotropic $S$-curvature ODE (Theorem 3.2 / `\label{eqn23}`)**:
  `warpedIsotropicSCurvatureODE`, `sCurvatureWith_warpedDensity`,
  `isIsotropicSCurvatureOn_warpedDensity_iff`, `isIsotropicSCurvatureOn_busemannHausdorff_iff`,
  `isIsotropicSCurvatureOn_holmesThompson_iff`.
- **Main equivalence (Theorem 1.1 / `\label{th01}`)**:
  `isIsotropicSCurvatureOn_implies_isIsotropicECurvatureOn_warped`,
  `isIsotropicECurvatureOn_implies_exists_warpedDensity_isotropicSCurvature`,
  `isIsotropicECurvatureOn_iff_isIsotropicSCurvatureOn_warpedDensity`.
- **Intended-domain witnesses & source-discrepancy counterexamples**:
  `euclidean_warpedBHFactor_eq_one`, `euclidean_warpedHTFactor_eq_one`,
  `nonRiemannian_warped_nonvacuity_witness`, `errata_det_prefactor_counterexample`,
  `errata_X_formula_counterexample`, `errata_sum_svj_counterexample`,
  `errata_bh_fraction_counterexample`, `errata_g_factor_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2011.12045`):
  - Lemma 3.1 (`\label{lm1}`, lines 270--324): `warpedBHFactor`, `warpedHTFactor`,
    `warpedBHTrigFactor`, `warpedHTTrigFactor`, `busemannHausdorffSigma_warpedFinslerOfPhi`,
    `holmesThompsonSigma_warpedFinslerOfPhi`.
  - Theorem 3.2 (`\eqref{eqn23}`, lines 325--358): `warpedIsotropicSCurvatureODE`,
    `sCurvatureWith_warpedDensity`, `isIsotropicSCurvatureOn_warpedDensity_iff`,
    `isIsotropicSCurvatureOn_busemannHausdorff_iff`, `isIsotropicSCurvatureOn_holmesThompson_iff`.
  - Theorem 1.1 (`\label{th01}`, lines 62--64 and 360--381):
    `isIsotropicSCurvatureOn_implies_isIsotropicECurvatureOn_warped`,
    `isIsotropicECurvatureOn_implies_exists_warpedDensity_isotropicSCurvature`,
    `isIsotropicECurvatureOn_iff_isIsotropicSCurvatureOn_warpedDensity`.

## Formalization notes

- In Lemma 3.1 (`\label{lm1}`, lines 275--276), line 275 inverts the `dV_{BH}` fraction proved
  in line 310, and line 276 evaluates `\upsilon` at `(r^2, r \cos t)` instead of `(r, \cos t)`
  (in `(r, s)` coordinates with `s = \cot t`, `k_{HT}(r)` is `warpedHTFactor`).
- In Theorem 3.2 (lines 330, 355) and Theorem 1.1 (line 380), `g(r)` is printed as
  `-r k'(r) / k(r)`; the exact logarithmic derivative of `k(r) \sigma_{\bar{\alpha}}` along `v`
  gives `g(r) = -k'(r) / k(r)` without the extra factor of `r`, and Theorem 1.1's converse holds
  for the warped density `k(r) \sigma_{\bar{\alpha}}` associated with the integration constant
  `g(r) = -k'(r) / k(r)`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Set Matrix MeasureTheory intervalIntegral FinslerGeometry
open scoped Topology ContDiff RealInnerProductSpace

namespace Papers.arxiv_2011_12045

/-! ### 1. Warped Product Volume Form Factors (Lemma 3.1) -/

section VolumeFormFactors

variable {m : ℕ}

/-- The Busemann--Hausdorff radial volume factor `k_{BH}(r)` in `(r, s)` coordinates for a warped
product Finsler metric `F = ᾱ φ(r, s)` in dimension `n = m + 1`:
`k_{BH}(r) = (∫_{-∞}^{∞} (1 + s^2)^{-(m+1)/2} ds) / (∫_{-∞}^{∞} φ(r, s)^{-(m+1)} ds)`. -/
noncomputable def warpedBHFactor (m : ℕ) (phi : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ s : ℝ, (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2))) /
    (∫ s : ℝ, (phi r s) ^ (-(m + 1 : ℝ)))

/-- Definitional formula for `warpedBHFactor`. -/
theorem warpedBHFactor_def (m : ℕ) (phi : ℝ → ℝ → ℝ) (r : ℝ) :
    warpedBHFactor m phi r =
      (∫ s : ℝ, (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2))) /
        (∫ s : ℝ, (phi r s) ^ (-(m + 1 : ℝ))) := rfl

/-- Evaluation formula for `warpedBHFactor`. -/
@[simp, grind =]
theorem warpedBHFactor_apply (m : ℕ) (phi : ℝ → ℝ → ℝ) (r : ℝ) :
    warpedBHFactor m phi r =
      (∫ s : ℝ, (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2))) /
        (∫ s : ℝ, (phi r s) ^ (-(m + 1 : ℝ))) := rfl

/-- The trigonometric cotangent form of the Busemann--Hausdorff radial factor (`\eqref{eqn9}`):
`k_{BH}(r) = (∫_0^π sin^{m-1}(t) dt) / (∫_0^π sin^{m-1}(t) / (sin(t) φ(r, cot t))^{m+1} dt)`. -/
noncomputable def warpedBHTrigFactor (m : ℕ) (phi : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t ^ (m - 1)) /
    (∫ t in Ioo (0 : ℝ) Real.pi,
      Real.sin t ^ (m - 1) / (Real.sin t * phi r (Real.cos t / Real.sin t)) ^ (m + 1))

/-- Definitional formula for `warpedBHTrigFactor`. -/
theorem warpedBHTrigFactor_def (m : ℕ) (phi : ℝ → ℝ → ℝ) (r : ℝ) :
    warpedBHTrigFactor m phi r =
      (∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t ^ (m - 1)) /
        (∫ t in Ioo (0 : ℝ) Real.pi,
          Real.sin t ^ (m - 1) / (Real.sin t * phi r (Real.cos t / Real.sin t)) ^ (m + 1)) := rfl

/-- The Holmes--Thompson radial volume factor `k_{HT}(r)` in `(r, s)` coordinates for a warped
product Finsler metric `F = ᾱ φ(r, s)` in dimension `n = m + 1`:
`k_{HT}(r) = (∫_{-∞}^{∞} φ(r, s) φ_{ss}(r, s) (φ(r, s) - s φ_s(r, s))^{m-1} ds) /
  (∫_{-∞}^{∞} (1 + s^2)^{-(m+1)/2} ds)`. -/
noncomputable def warpedHTFactor (m : ℕ) (phi phis phiss : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ s : ℝ, phi r s * phiss r s * (phi r s - s * phis r s) ^ (m - 1)) /
    (∫ s : ℝ, (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)))

/-- Definitional formula for `warpedHTFactor`. -/
theorem warpedHTFactor_def (m : ℕ) (phi phis phiss : ℝ → ℝ → ℝ) (r : ℝ) :
    warpedHTFactor m phi phis phiss r =
      (∫ s : ℝ, phi r s * phiss r s * (phi r s - s * phis r s) ^ (m - 1)) /
        (∫ s : ℝ, (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2))) := rfl

/-- Evaluation formula for `warpedHTFactor`. -/
@[simp, grind =]
theorem warpedHTFactor_apply (m : ℕ) (phi phis phiss : ℝ → ℝ → ℝ) (r : ℝ) :
    warpedHTFactor m phi phis phiss r =
      (∫ s : ℝ, phi r s * phiss r s * (phi r s - s * phis r s) ^ (m - 1)) /
        (∫ s : ℝ, (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2))) := rfl

/-- The trigonometric cotangent form of the Holmes--Thompson radial factor (`Lemma 3.1`):
substituting `s = cot t` (`ds = sin^{-2}(t) dt`) into `warpedHTFactor`. -/
noncomputable def warpedHTTrigFactor (m : ℕ) (phi phis phiss : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  (∫ t in Ioo (0 : ℝ) Real.pi,
      (1 / Real.sin t ^ 2) *
        (phi r (Real.cos t / Real.sin t) * phiss r (Real.cos t / Real.sin t) *
          (phi r (Real.cos t / Real.sin t) -
            (Real.cos t / Real.sin t) * phis r (Real.cos t / Real.sin t)) ^ (m - 1))) /
    (∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t ^ (m - 1))

/-- Definitional formula for `warpedHTTrigFactor`. -/
theorem warpedHTTrigFactor_def (m : ℕ) (phi phis phiss : ℝ → ℝ → ℝ) (r : ℝ) :
    warpedHTTrigFactor m phi phis phiss r =
      (∫ t in Ioo (0 : ℝ) Real.pi,
          (1 / Real.sin t ^ 2) *
            (phi r (Real.cos t / Real.sin t) * phiss r (Real.cos t / Real.sin t) *
              (phi r (Real.cos t / Real.sin t) -
                (Real.cos t / Real.sin t) * phis r (Real.cos t / Real.sin t)) ^ (m - 1))) /
        (∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t ^ (m - 1)) := rfl

private lemma lintegral_cot_one_dim (g : ℝ → ENNReal) :
    ∫⁻ s : ℝ, g s = ∫⁻ t in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (1 / Real.sin t ^ 2) *
      g (Real.cos t / Real.sin t) := by
  let f : ℝ → ℝ := fun t ↦ Real.cos t / Real.sin t
  have hsin_pos : ∀ t ∈ Ioo (0 : ℝ) Real.pi, 0 < Real.sin t := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt f (-1 / Real.sin t ^ 2) t := fun t ht ↦ by
    have hs := (hsin_pos t ht).ne'
    convert (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hs using 1
    have hsc := Real.sin_sq_add_cos_sq t
    field_simp [hs]
    linarith
  have hinj : InjOn f (Ioo (0 : ℝ) Real.pi) :=
    (strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        have ht' : t ∈ Ioo 0 Real.pi := by simpa [interior_Ioo] using ht
        rw [(hderiv t ht').deriv]
        exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (hsin_pos t ht'))).injOn
  have himg : f '' Ioo (0 : ℝ) Real.pi = univ := by
    ext u
    simp only [mem_image, mem_univ, iff_true]
    have hsq : 0 < u ^ 2 + 1 := by positivity
    set ρ := Real.sqrt (u ^ 2 + 1)
    have hρ : 0 < ρ := Real.sqrt_pos.mpr hsq
    have hu_lt : |u| < ρ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    have hq_lt1 : u / ρ < 1 := (div_lt_one hρ).mpr (lt_of_le_of_lt (le_abs_self u) hu_lt)
    have hq_gt : -1 < u / ρ := by rw [lt_div_iff₀ hρ]; linarith [(abs_lt.mp hu_lt).1]
    refine ⟨Real.arccos (u / ρ), ⟨Real.arccos_pos.mpr hq_lt1, Real.arccos_lt_pi.mpr hq_gt⟩, ?_⟩
    have hcos := Real.cos_arccos hq_gt.le hq_lt1.le
    have hsin : Real.sin (Real.arccos (u / ρ)) = 1 / ρ := by
      rw [Real.sin_arccos, show 1 - (u / ρ) ^ 2 = (1 / ρ) ^ 2 by
        have hρ2 : ρ ^ 2 = u ^ 2 + 1 := Real.sq_sqrt hsq.le
        field_simp
        linarith]
      exact Real.sqrt_sq (one_div_nonneg.mpr hρ.le)
    simp only [f, hcos, hsin]
    field_simp [hρ.ne']
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) hinj g
  rw [himg, Measure.restrict_univ] at hsub
  rw [hsub]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [abs_div, abs_neg, abs_one, abs_of_pos (sq_pos_of_pos (hsin_pos t ht))]

private lemma integral_cot_one_dim_of_nonneg {G : ℝ → ℝ} (hG_meas : Measurable G)
    (hG_nn : ∀ s, 0 ≤ G s) (hG_int : Integrable G) :
    ∫ s : ℝ, G s =
      ∫ t in Ioo (0 : ℝ) Real.pi, (1 / Real.sin t ^ 2) * G (Real.cos t / Real.sin t) := by
  have hsin_pos : ∀ t ∈ Ioo (0 : ℝ) Real.pi, 0 < Real.sin t := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hcot_meas : Measurable fun t : ℝ ↦ Real.cos t / Real.sin t :=
    Real.continuous_cos.measurable.div Real.continuous_sin.measurable
  have hH_meas : Measurable fun t : ℝ ↦ (1 / Real.sin t ^ 2) * G (Real.cos t / Real.sin t) :=
    (measurable_const.div (Real.continuous_sin.measurable.pow_const 2)).mul (hG_meas.comp hcot_meas)
  have hlint : ∫⁻ s : ℝ, ENNReal.ofReal (G s) =
      ∫⁻ t in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal ((1 / Real.sin t ^ 2) * G (Real.cos t / Real.sin t)) := by
    rw [lintegral_cot_one_dim]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [ENNReal.ofReal_mul (one_div_nonneg.mpr (sq_nonneg _))]
  have hG_fin : ∫⁻ s : ℝ, ENNReal.ofReal (G s) < ⊤ := by
    have hfin := hG_int.2
    rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ hG_nn)] at hfin
  have hH_fin : HasFiniteIntegral (fun t : ℝ ↦ (1 / Real.sin t ^ 2) * G (Real.cos t / Real.sin t))
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (hG_nn _)), ← hlint]
    exact hG_fin
  have hH_int : IntegrableOn (fun t : ℝ ↦ (1 / Real.sin t ^ 2) * G (Real.cos t / Real.sin t))
      (Ioo (0 : ℝ) Real.pi) := ⟨hH_meas.aestronglyMeasurable, hH_fin⟩
  have h1 := integral_eq_lintegral_of_nonneg_ae (μ := volume)
    (ae_of_all _ hG_nn) hG_meas.aestronglyMeasurable
  have h2 := integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg _)) (hG_nn _))
    hH_int.1
  rw [h1, h2]
  exact congrArg ENNReal.toReal hlint

/-- Equivalence between the `(r, s)` integral definition `warpedBHFactor` and the trigonometric
cotangent form `warpedBHTrigFactor` (`\eqref{eqn9}` / line 310 of `main.tex`). -/
theorem warpedBHFactor_eq_warpedBHTrigFactor (hm : 1 ≤ m) {phi : ℝ → ℝ → ℝ} {r : ℝ}
    (hphi_meas : Measurable (phi r)) (hphi_pos : ∀ s, 0 < phi r s)
    (hphi_int : Integrable fun s : ℝ ↦ (phi r s) ^ (-(m + 1 : ℝ))) :
    warpedBHFactor m phi r = warpedBHTrigFactor m phi r := by
  have hsin_pos : ∀ t ∈ Ioo (0 : ℝ) Real.pi, 0 < Real.sin t := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hnum_meas : Measurable fun s : ℝ ↦ (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)) :=
    (measurable_const.add (measurable_id.pow_const 2)).pow_const _
  have hnum_nn : ∀ s : ℝ, 0 ≤ (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)) := fun s ↦
    Real.rpow_nonneg (by positivity) _
  have hnum_int : Integrable fun s : ℝ ↦ (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)) := by
    have hdom : Integrable fun s : ℝ ↦ (1 + s ^ 2)⁻¹ := by
      simpa using integrable_inv_one_add_sq
    refine hdom.mono' hnum_meas.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hnum_nn s)]
    have h1s : 1 ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
    have hexp : -((m + 1 : ℝ) / 2) ≤ -1 := by
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith
    calc (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2))
        ≤ (1 + s ^ 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1s hexp
      _ = (1 + s ^ 2)⁻¹ := Real.rpow_neg_one _
  have hnum_eq : ∫ s : ℝ, (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)) =
      ∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t ^ (m - 1) := by
    rw [integral_cot_one_dim_of_nonneg hnum_meas hnum_nn hnum_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsp := hsin_pos t ht
    have h1cot : 1 + (Real.cos t / Real.sin t) ^ 2 = (Real.sin t)⁻¹ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq t
      field_simp [hsp.ne']
      linarith
    rw [h1cot, ← Real.rpow_natCast (Real.sin t)⁻¹ 2, ← Real.rpow_mul (inv_nonneg.mpr hsp.le),
      show ((2 : ℕ) : ℝ) * -((m + 1 : ℝ) / 2) = -(m + 1 : ℝ) by norm_num; ring,
      Real.rpow_neg (inv_nonneg.mpr hsp.le),
      show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by norm_cast,
      Real.rpow_natCast, inv_pow, inv_inv]
    have hm1 : m - 1 + 2 = m + 1 := by omega
    calc (1 / Real.sin t ^ 2) * Real.sin t ^ (m + 1)
        = (1 / Real.sin t ^ 2) * Real.sin t ^ (m - 1 + 2) := by rw [hm1]
      _ = Real.sin t ^ (m - 1) := by rw [pow_add]; field_simp [hsp.ne']
  have hden_meas : Measurable fun s : ℝ ↦ (phi r s) ^ (-(m + 1 : ℝ)) :=
    hphi_meas.pow_const _
  have hden_nn : ∀ s : ℝ, 0 ≤ (phi r s) ^ (-(m + 1 : ℝ)) := fun s ↦
    Real.rpow_nonneg (hphi_pos s).le _
  have hden_eq : ∫ s : ℝ, (phi r s) ^ (-(m + 1 : ℝ)) =
      ∫ t in Ioo (0 : ℝ) Real.pi,
        Real.sin t ^ (m - 1) / (Real.sin t * phi r (Real.cos t / Real.sin t)) ^ (m + 1) := by
    rw [integral_cot_one_dim_of_nonneg hden_meas hden_nn hphi_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsp := hsin_pos t ht
    have hpp := hphi_pos (Real.cos t / Real.sin t)
    rw [Real.rpow_neg hpp.le, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by norm_cast,
      Real.rpow_natCast, mul_pow]
    have hm1 : m - 1 + 2 = m + 1 := by omega
    calc (1 / Real.sin t ^ 2) * (phi r (Real.cos t / Real.sin t) ^ (m + 1))⁻¹
        = (1 / Real.sin t ^ 2) *
            (Real.sin t ^ (m + 1) / (Real.sin t ^ (m + 1) *
              phi r (Real.cos t / Real.sin t) ^ (m + 1))) := by
          field_simp [hsp.ne', hpp.ne']
      _ = ((1 / Real.sin t ^ 2) * Real.sin t ^ (m - 1 + 2)) /
            (Real.sin t ^ (m + 1) * phi r (Real.cos t / Real.sin t) ^ (m + 1)) := by
          rw [hm1]; ring
      _ = Real.sin t ^ (m - 1) /
            (Real.sin t ^ (m + 1) * phi r (Real.cos t / Real.sin t) ^ (m + 1)) := by
          rw [pow_add]; congr 1; field_simp [hsp.ne']
  rw [warpedBHFactor_def, warpedBHTrigFactor_def, hnum_eq, hden_eq]

/-- Equivalence between the `(r, s)` integral definition `warpedHTFactor` and the trigonometric
cotangent form `warpedHTTrigFactor` (`Lemma 3.1` of `main.tex`). -/
theorem warpedHTFactor_eq_warpedHTTrigFactor (hm : 1 ≤ m)
    {phi phis phiss : ℝ → ℝ → ℝ} {r : ℝ}
    (hups_meas : Measurable fun s : ℝ ↦ phi r s * phiss r s * (phi r s - s * phis r s) ^ (m - 1))
    (hups_nn : ∀ s : ℝ, 0 ≤ phi r s * phiss r s * (phi r s - s * phis r s) ^ (m - 1))
    (hups_int : Integrable fun s : ℝ ↦ phi r s * phiss r s * (phi r s - s * phis r s) ^ (m - 1)) :
    warpedHTFactor m phi phis phiss r = warpedHTTrigFactor m phi phis phiss r := by
  have hsin_pos : ∀ t ∈ Ioo (0 : ℝ) Real.pi, 0 < Real.sin t := fun t ht ↦
    Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hden_meas : Measurable fun s : ℝ ↦ (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)) :=
    (measurable_const.add (measurable_id.pow_const 2)).pow_const _
  have hden_nn : ∀ s : ℝ, 0 ≤ (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)) := fun s ↦
    Real.rpow_nonneg (by positivity) _
  have hden_int : Integrable fun s : ℝ ↦ (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)) := by
    have hdom : Integrable fun s : ℝ ↦ (1 + s ^ 2)⁻¹ := by
      simpa using integrable_inv_one_add_sq
    refine hdom.mono' hden_meas.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hden_nn s)]
    have h1s : 1 ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
    have hexp : -((m + 1 : ℝ) / 2) ≤ -1 := by
      have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      linarith
    calc (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2))
        ≤ (1 + s ^ 2) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1s hexp
      _ = (1 + s ^ 2)⁻¹ := Real.rpow_neg_one _
  have hden_eq : ∫ s : ℝ, (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)) =
      ∫ t in Ioo (0 : ℝ) Real.pi, Real.sin t ^ (m - 1) := by
    rw [integral_cot_one_dim_of_nonneg hden_meas hden_nn hden_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hsp := hsin_pos t ht
    have h1cot : 1 + (Real.cos t / Real.sin t) ^ 2 = (Real.sin t)⁻¹ ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq t
      field_simp [hsp.ne']
      linarith
    rw [h1cot, ← Real.rpow_natCast (Real.sin t)⁻¹ 2, ← Real.rpow_mul (inv_nonneg.mpr hsp.le),
      show ((2 : ℕ) : ℝ) * -((m + 1 : ℝ) / 2) = -(m + 1 : ℝ) by norm_num; ring,
      Real.rpow_neg (inv_nonneg.mpr hsp.le),
      show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by norm_cast,
      Real.rpow_natCast, inv_pow, inv_inv]
    have hm1 : m - 1 + 2 = m + 1 := by omega
    calc (1 / Real.sin t ^ 2) * Real.sin t ^ (m + 1)
        = (1 / Real.sin t ^ 2) * Real.sin t ^ (m - 1 + 2) := by rw [hm1]
      _ = Real.sin t ^ (m - 1) := by rw [pow_add]; field_simp [hsp.ne']
  have hnum_eq := integral_cot_one_dim_of_nonneg hups_meas hups_nn hups_int
  rw [warpedHTFactor_def, warpedHTTrigFactor_def, hnum_eq, hden_eq]

private noncomputable def splitEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin m) :=
  (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin m → ℝ))))

private lemma volume_preserving_splitEquiv (m : ℕ) :
    MeasurePreserving (splitEquiv m) volume volume :=
  ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin m))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))))

private lemma splitEquiv_symm_eq_joinVec (u : ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    (splitEquiv m).symm (u, w) = joinVec u w := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

private lemma lintegral_ball_norm_scale {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ w in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ρ, ENNReal.ofReal ‖w‖ =
      ENNReal.ofReal (ρ ^ (m + 1)) *
        ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖ := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ρ • ContinuousLinearMap.id ℝ _
  have himg : L '' Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 = Metric.ball 0 ρ := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      change ‖ρ • z‖ < ρ
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      linarith [mul_lt_mul_of_pos_left hz hρ]
    · intro hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      refine ⟨ρ⁻¹ • w, ?_, by change ρ • (ρ⁻¹ • w) = w; simp [smul_smul, mul_inv_cancel₀ hρ.ne']⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      calc ρ⁻¹ * ‖w‖ < ρ⁻¹ * ρ := mul_lt_mul_of_pos_left hw (inv_pos.mpr hρ)
        _ = 1 := inv_mul_cancel₀ hρ.ne'
  have hLdet : L.det = ρ ^ m := by
    change LinearMap.det (ρ • LinearMap.id) = ρ ^ m
    rw [LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin, mul_one]
  have hinj : InjOn L (Metric.ball 0 1) := fun x _ y _ hxy ↦ by
    have : ρ • x = ρ • y := hxy
    simpa [smul_smul, inv_mul_cancel₀ hρ.ne'] using congrArg (ρ⁻¹ • ·) this
  have hf_eq := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    Metric.isOpen_ball.measurableSet (fun _ _ ↦ L.hasFDerivAt.hasFDerivWithinAt) hinj
    (fun w ↦ ENNReal.ofReal ‖w‖)
  rw [himg] at hf_eq
  rw [hf_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun z _ ↦ ?_
  rw [hLdet, abs_of_pos (pow_pos hρ m), show L z = ρ • z from rfl, norm_smul,
    Real.norm_of_nonneg hρ.le, ENNReal.ofReal_mul hρ.le, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hρ.le m), pow_succ]

private lemma norm_ball_integral_pos_and_ne_top (hm : 1 ≤ m) :
    let C := ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖
    0 < C ∧ C ≠ ⊤ := by
  intro C
  have hne_top : C ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (by
    calc C ≤ ∫⁻ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, (1 : ENNReal) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hz
            exact ENNReal.ofReal_le_one.mpr hz.le
      _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) := by
          rw [setLIntegral_const, one_mul])
  let p : EuclideanSpace ℝ (Fin m) := (3 / 4 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
  have hp_norm : ‖p‖ = 3 / 4 := by simp [p, norm_smul, PiLp.norm_single]
  have hsub : Metric.ball p (1 / 8) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖z‖ ≤ ‖p‖ + ‖z - p‖ := by simpa [sub_eq_add_neg] using norm_add_le p (z - p)
    rw [← dist_eq_norm] at htri
    linarith [hp_norm, Metric.mem_ball.mp hz]
  have h1 : ENNReal.ofReal (1 / 2) * volume (Metric.ball p (1 / 8)) ≤ C := by
    calc ENNReal.ofReal (1 / 2) * volume (Metric.ball p (1 / 8))
        = ∫⁻ _ in Metric.ball p (1 / 8), ENNReal.ofReal (1 / 2) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in Metric.ball p (1 / 8), ENNReal.ofReal ‖z‖ :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun z hz ↦ ENNReal.ofReal_le_ofReal
            (by have hd : ‖p - z‖ < 1 / 8 := by rw [← dist_eq_norm, dist_comm]; exact hz
                have htri : ‖p‖ ≤ ‖z‖ + ‖p - z‖ := by simpa using norm_add_le z (p - z)
                linarith [hp_norm])
      _ ≤ C := lintegral_mono_set hsub
  exact ⟨lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    (Metric.measure_ball_pos volume p (by norm_num)).ne') h1, hne_top⟩

private lemma volume_tailVec_eq_zero (hm : 1 ≤ m) :
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      {y : EuclideanSpace ℝ (Fin (m + 1)) | tailVec y = 0} = 0 := by
  have hpre : {y : EuclideanSpace ℝ (Fin (m + 1)) | tailVec y = 0} =
      (splitEquiv m) ⁻¹' (univ ×ˢ {(0 : EuclideanSpace ℝ (Fin m))}) := by
    ext y
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, mem_singleton_iff, true_and]
    constructor
    · intro h
      ext j
      exact congrFun (congrArg WithLp.ofLp h) j
    · intro h
      ext j
      exact congrFun (congrArg WithLp.ofLp h) j
  rw [hpre, (volume_preserving_splitEquiv m).measure_preimage
    (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]
  have hzero_w : (volume : Measure (EuclideanSpace ℝ (Fin m))) {0} = 0 := by
    let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact measure_singleton 0
  simp [hzero_w]

private lemma lintegral_warpedBall_weighted (hm : 1 ≤ m) {G f : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ s, 0 ≤ G s)
    (hf_meas : Measurable f) (hf_pos : ∀ s, 0 < f s) :
    let C := ∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖
    ∫⁻ y in {y : EuclideanSpace ℝ (Fin (m + 1)) |
        tailVec y ≠ 0 ∧ ‖tailVec y‖ * f (y 0 / ‖tailVec y‖) < 1},
      ENNReal.ofReal (G (y 0 / ‖tailVec y‖)) =
    C * ∫⁻ s : ℝ, ENNReal.ofReal (G s * (f s) ^ (-(m + 1 : ℝ))) := by
  intro C
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {y | tailVec y ≠ 0 ∧ ‖tailVec y‖ * f (y 0 / ‖tailVec y‖) < 1}
  let F_int : EuclideanSpace ℝ (Fin (m + 1)) → ENNReal :=
    S.indicator fun y ↦ ENNReal.ofReal (G (y 0 / ‖tailVec y‖))
  have htail_meas : Measurable (tailVec : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin m)) := tailVecCLM.continuous.measurable
  have hratio_meas : Measurable fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y 0 / ‖tailVec y‖ :=
    (EuclideanSpace.proj (0 : Fin (m + 1))).continuous.measurable.div
      (continuous_norm.measurable.comp htail_meas)
  have hS_meas : MeasurableSet S :=
    (htail_meas (measurableSet_singleton 0)).compl.inter
      (measurableSet_lt ((continuous_norm.measurable.comp htail_meas).mul
        (hf_meas.comp hratio_meas)) measurable_const)
  have hF_meas : Measurable F_int :=
    (ENNReal.measurable_ofReal.comp (hG_meas.comp hratio_meas)).indicator hS_meas
  have hsymm_p : ∀ p : ℝ × EuclideanSpace ℝ (Fin m),
      (splitEquiv m).symm p = joinVec p.1 p.2 := fun p ↦ splitEquiv_symm_eq_joinVec p.1 p.2
  have hF_prod : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ F_int (joinVec p.1 p.2) := by
    simpa only [Function.comp_def, hsymm_p] using hF_meas.comp (splitEquiv m).symm.measurable
  have hprod : ∫⁻ y, F_int y = ∫⁻ w : EuclideanSpace ℝ (Fin m), ∫⁻ u : ℝ,
      F_int (joinVec u w) := by
    rw [← (volume_preserving_splitEquiv m).symm.lintegral_comp_emb
      (splitEquiv m).symm.measurableEmbedding F_int, Measure.volume_eq_prod]
    simp_rw [hsymm_p]
    exact lintegral_prod_symm' (fun p ↦ F_int (joinVec p.1 p.2)) hF_prod
  rw [← lintegral_indicator hS_meas, hprod]
  have hzero_w : (volume : Measure (EuclideanSpace ℝ (Fin m))) {0} = 0 := by
    let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    exact measure_singleton 0
  have hae_w : (univ \ {(0 : EuclideanSpace ℝ (Fin m))}) =ᵐ[volume] univ :=
    sdiff_ae_eq_self.mpr (by simpa using hzero_w)
  have hinner : ∀ w : EuclideanSpace ℝ (Fin m), w ≠ 0 →
      ∫⁻ u : ℝ, F_int (joinVec u w) =
        ∫⁻ s : ℝ,
          if ‖w‖ * f s < 1 then ENNReal.ofReal ‖w‖ * ENNReal.ofReal (G s) else 0 := by
    intro w hw
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hsub := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun s _ ↦ ((hasDerivAt_id s).const_mul ‖w‖).hasDerivWithinAt)
      (mul_right_injective₀ hwn.ne').injOn (fun u ↦ F_int (joinVec u w))
    have himg : (fun s : ℝ ↦ ‖w‖ * s) '' univ = univ := by
      ext u
      exact ⟨fun _ ↦ mem_univ u, fun _ ↦ ⟨‖w‖⁻¹ * u, mem_univ _, by
        dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hwn.ne', one_mul]⟩⟩
    dsimp only [id_eq] at hsub
    rw [himg, Measure.restrict_univ] at hsub
    rw [hsub]
    refine lintegral_congr fun s ↦ ?_
    rw [mul_one, abs_of_pos hwn]
    have hrat : (joinVec (‖w‖ * s) w) 0 / ‖tailVec (joinVec (‖w‖ * s) w)‖ = s := by
      rw [joinVec_apply_zero, tailVec_joinVec, mul_div_cancel_left₀ s hwn.ne']
    by_cases hcond : ‖w‖ * f s < 1
    · have hm_mem : joinVec (‖w‖ * s) w ∈ S := by
        refine ⟨by rw [tailVec_joinVec]; exact hw, ?_⟩
        rw [tailVec_joinVec, joinVec_apply_zero, mul_div_cancel_left₀ s hwn.ne']
        exact hcond
      simp only [hcond, ↓reduceIte, F_int, indicator_of_mem hm_mem, hrat]
    · simp only [hcond, ↓reduceIte, mul_eq_zero]
      right
      refine indicator_of_notMem (fun (h : joinVec (‖w‖ * s) w ∈ S) ↦ hcond ?_) _
      have h2 := h.2
      rw [tailVec_joinVec, joinVec_apply_zero, mul_div_cancel_left₀ s hwn.ne'] at h2
      exact h2
  have hswap : ∫⁻ w : EuclideanSpace ℝ (Fin m), ∫⁻ u : ℝ, F_int (joinVec u w) =
      ∫⁻ w : EuclideanSpace ℝ (Fin m), ∫⁻ s : ℝ,
        if ‖w‖ * f s < 1 then ENNReal.ofReal ‖w‖ * ENNReal.ofReal (G s) else 0 := by
    rw [← setLIntegral_univ, ← setLIntegral_congr hae_w,
      setLIntegral_congr_fun (MeasurableSet.univ.diff (measurableSet_singleton 0))
        fun w hw ↦ hinner w hw.2,
      setLIntegral_congr hae_w, setLIntegral_univ]
  rw [hswap]
  have hmeas_prod : Measurable (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      if ‖p.1‖ * f p.2 < 1 then ENNReal.ofReal ‖p.1‖ * ENNReal.ofReal (G p.2) else 0) :=
    Measurable.ite (measurableSet_lt ((continuous_norm.measurable.comp measurable_fst).mul
        (hf_meas.comp measurable_snd)) measurable_const)
      ((ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_fst)).mul
        (ENNReal.measurable_ofReal.comp (hG_meas.comp measurable_snd))) measurable_const
  rw [lintegral_lintegral_swap hmeas_prod.aemeasurable,
    ← lintegral_const_mul' C _ (norm_ball_integral_pos_and_ne_top hm).2]
  refine lintegral_congr fun s ↦ ?_
  have hfp : 0 < f s := hf_pos s
  set ρ := (f s)⁻¹
  have hρ_pos : 0 < ρ := inv_pos.mpr hfp
  have hball_eq : ∀ w : EuclideanSpace ℝ (Fin m),
      (if ‖w‖ * f s < 1 then ENNReal.ofReal ‖w‖ * ENNReal.ofReal (G s) else 0) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ρ).indicator
        (fun w ↦ ENNReal.ofReal (G s) * ENNReal.ofReal ‖w‖) w := by
    intro w
    by_cases hw : ‖w‖ * f s < 1
    · have hwm : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ρ := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [ρ]
        rw [← one_div, lt_div_iff₀ hfp]
        exact hw
      rw [indicator_of_mem hwm]
      simp only [hw, ite_true]
      rw [mul_comm]
    · have hwm : w ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) ρ := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [ρ]
        rw [← one_div, lt_div_iff₀ hfp]
        exact hw
      simp only [hw, ite_false, indicator_of_notMem hwm]
  simp_rw [hball_eq]
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_ball_norm_scale hρ_pos]
  have hpow : ρ ^ (m + 1) = (f s) ^ (-(m + 1 : ℝ)) := by
    rw [Real.rpow_neg hfp.le, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by norm_cast,
      Real.rpow_natCast, inv_pow]
  rw [hpow, ← mul_assoc, ← ENNReal.ofReal_mul (hG_nn s), mul_comm _ C]

private lemma unitBallVolume_eq_C_mul_integral (hm : 1 ≤ m) :
    let C := (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖).toReal
    unitBallVolume (m + 1) = C * ∫ s : ℝ, (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)) := by
  intro C
  have hC_props := norm_ball_integral_pos_and_ne_top hm
  let f : ℝ → ℝ := fun s ↦ Real.sqrt (1 + s ^ 2)
  have hf_meas : Measurable f :=
    Real.continuous_sqrt.measurable.comp (measurable_const.add (measurable_id.pow_const 2))
  have hf_pos : ∀ s : ℝ, 0 < f s := fun s ↦ Real.sqrt_pos.mpr (by positivity)
  have hball_ae : (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 : Set _) =ᵐ[volume]
      {y : EuclideanSpace ℝ (Fin (m + 1)) |
        tailVec y ≠ 0 ∧ ‖tailVec y‖ * f (y 0 / ‖tailVec y‖) < 1} := by
    have hdiff : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), tailVec y ≠ 0 →
        ‖tailVec y‖ * f (y 0 / ‖tailVec y‖) = ‖y‖ := fun y hy ↦ by
      have htn : 0 < ‖tailVec y‖ := norm_pos_iff.mpr hy
      have hfp_y : 0 < f (y 0 / ‖tailVec y‖) := hf_pos _
      have hsq1 : (‖tailVec y‖ * f (y 0 / ‖tailVec y‖)) ^ 2 = (y 0) ^ 2 + ‖tailVec y‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [htn.ne']
        ring
      have hsq2 : ‖y‖ ^ 2 = (y 0) ^ 2 + ‖tailVec y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.real_norm_sq_eq]
        rfl
      have hsq_eq : (‖tailVec y‖ * f (y 0 / ‖tailVec y‖)) ^ 2 = ‖y‖ ^ 2 := hsq1.trans hsq2.symm
      nlinarith [norm_nonneg y, mul_nonneg htn.le hfp_y.le,
        sq_nonneg (‖tailVec y‖ * f (y 0 / ‖tailVec y‖) - ‖y‖)]
    have hsub1 : (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) \
        {y | tailVec y = 0} ⊆
        {y | tailVec y ≠ 0 ∧ ‖tailVec y‖ * f (y 0 / ‖tailVec y‖) < 1} := fun y hy ↦ by
      refine ⟨hy.2, ?_⟩
      rw [hdiff y hy.2]
      simpa [Metric.mem_ball, dist_zero_right] using hy.1
    have hsub2 : {y : EuclideanSpace ℝ (Fin (m + 1)) |
        tailVec y ≠ 0 ∧ ‖tailVec y‖ * f (y 0 / ‖tailVec y‖) < 1} ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right, ← hdiff y hy.1]
      exact hy.2
    exact ae_iff.mpr (measure_mono_null (fun y hy ↦ by
      by_cases hty : tailVec y = 0
      · exact hty
      · exfalso
        exact hy ⟨fun hm1 ↦ hsub1 ⟨hm1, hty⟩, fun hm2 ↦ hsub2 hm2⟩)
      (volume_tailVec_eq_zero hm))
  have hvol_lint : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) =
      (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖) *
        ∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2))) := by
    rw [measure_congr hball_ae, ← setLIntegral_one]
    have h1_eq : (∫⁻ _ in {y : EuclideanSpace ℝ (Fin (m + 1)) |
        tailVec y ≠ 0 ∧ ‖tailVec y‖ * f (y 0 / ‖tailVec y‖) < 1}, (1 : ENNReal)) =
        ∫⁻ _ in {y : EuclideanSpace ℝ (Fin (m + 1)) |
          tailVec y ≠ 0 ∧ ‖tailVec y‖ * f (y 0 / ‖tailVec y‖) < 1}, ENNReal.ofReal 1 := by
      simp
    rw [h1_eq,
      lintegral_warpedBall_weighted hm measurable_const (fun _ ↦ zero_le_one) hf_meas hf_pos]
    congr 1
    refine lintegral_congr fun s ↦ ?_
    rw [one_mul]
    congr 1
    dsimp only [f]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hfin_int : ∫⁻ s : ℝ, ENNReal.ofReal ((1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2))) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hC_props.1.ne'] at hvol_lint
    exact measure_ball_lt_top.ne hvol_lint
  have hmeas_int : Measurable fun s : ℝ ↦ (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)) :=
    (measurable_const.add (measurable_id.pow_const 2)).pow_const _
  have hnn_int : ∀ s : ℝ, 0 ≤ (1 + s ^ 2) ^ (-((m + 1 : ℝ) / 2)) := fun s ↦
    Real.rpow_nonneg (by positivity) _
  rw [unitBallVolume_def, Measure.real, hvol_lint, ENNReal.toReal_mul,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn_int) hmeas_int.aestronglyMeasurable]

private noncomputable def blockDiag1 (Qmat : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ Qmat i' j') j) i

private lemma det_blockDiag1 (Qmat : Matrix (Fin m) (Fin m) ℝ) :
    (blockDiag1 Qmat).det = Qmat.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest : ∑ x : Fin m, (-1 : ℝ) ^ (x.succ : ℕ) * blockDiag1 Qmat 0 x.succ *
      ((blockDiag1 Qmat).submatrix Fin.succ x.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [blockDiag1]
  rw [hrest, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul, blockDiag1, Matrix.of_apply, Fin.cases_zero,
    Fin.succAbove_zero]
  have hsub : (Matrix.of fun i j : Fin (m + 1) ↦
      Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ Qmat i' j') j) i).submatrix Fin.succ Fin.succ = Qmat := by
    ext i j
    simp
  rw [hsub]

private lemma mulVec_blockDiag1 (Qmat : Matrix (Fin m) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) :
    WithLp.toLp 2 (blockDiag1 Qmat *ᵥ z.ofLp) =
      joinVec (z 0) (WithLp.toLp 2 (Qmat *ᵥ (tailVec z).ofLp)) := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [blockDiag1, mulVec, dotProduct, Fin.sum_univ_succ]
  · intro j
    simp [blockDiag1, mulVec, dotProduct, Fin.sum_univ_succ, tailVec_apply]

private noncomputable def matLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    ((Matrix.toLin' M).comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)

private lemma isMinkowskiNorm_comp_mulVec {n : ℕ} {F₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF₀ : IsMinkowskiNorm F₀) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) :
    IsMinkowskiNorm (fun y : EuclideanSpace ℝ (Fin n) ↦ F₀ (WithLp.toLp 2 (M *ᵥ y.ofLp))) := by
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM)
  let Munit := hM_unit.unit
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (matLin M).toContinuousLinearMap
  let Linv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (matLin Munit⁻¹.val).toContinuousLinearMap
  have hLinv_L : ∀ y : EuclideanSpace ℝ (Fin n), Linv (L y) = y := fun y ↦ by
    ext i
    change (Munit⁻¹.val *ᵥ (M *ᵥ y.ofLp)) i = y.ofLp i
    rw [mulVec_mulVec, show Munit⁻¹.val * M = 1 from Munit.inv_mul, one_mulVec]
  have hL_inj : ∀ y : EuclideanSpace ℝ (Fin n), L y = 0 ↔ y = 0 := fun y ↦
    ⟨fun h ↦ by simpa [hLinv_L] using congrArg Linv h, fun h ↦ by simp [h]⟩
  refine ⟨fun y ↦ hF₀.nonneg (L y), ?_, ?_, ?_, ?_, ?_⟩
  · change F₀ (L 0) = 0
    rw [map_zero]
    exact hF₀.map_zero
  · intro y hy
    exact hF₀.pos_of_ne_zero (fun h0 ↦ hy ((hL_inj y).mp h0))
  · intro y _ t ht
    change F₀ (L (t • y)) = t ^ (1 : ℝ) * F₀ (L y)
    rw [map_smul, Real.rpow_one]
    exact hF₀.smul_pos ht (L y)
  · have hmaps : MapsTo L ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
        ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) :=
      fun y hy h0 ↦ hy ((hL_inj y).mp h0)
    exact hF₀.contDiffOn.comp L.contDiff.contDiffOn hmaps
  · intro y hy w hw
    have hLy : L y ≠ 0 := fun h0 ↦ hy ((hL_inj y).mp h0)
    have hcd : ContDiffAt ℝ 2 (halfSq F₀) (L y) :=
      (hF₀.contDiffAt_halfSq hLy).of_le (by simp)
    have hmat := fundamentalMatrix_comp_mulVec M hcd
    have hPD := hF₀.fundamentalMatrix_posDef hLy
    have hsym_mat : (Mᵀ * fundamentalMatrix F₀ (L y) * M).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp only [Matrix.transpose_apply, Matrix.mul_apply]
      have hsym := hPD.isHermitian.eq
      have hsym' : (fundamentalMatrix F₀ (L y))ᵀ = fundamentalMatrix F₀ (L y) := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsym
      calc ∑ k : Fin n, (∑ l : Fin n, M l j * fundamentalMatrix F₀ (L y) l k) * M k i
          = ∑ k : Fin n, ∑ l : Fin n, M l j * fundamentalMatrix F₀ (L y) l k * M k i := by
              simp_rw [Finset.sum_mul]
        _ = ∑ l : Fin n, ∑ k : Fin n, M l j * fundamentalMatrix F₀ (L y) l k * M k i :=
              Finset.sum_comm
        _ = ∑ l : Fin n, (∑ k : Fin n, M k i * fundamentalMatrix F₀ (L y) k l) * M l j := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hkl : fundamentalMatrix F₀ (L y) l k = fundamentalMatrix F₀ (L y) k l :=
                congrFun (congrFun hsym' k) l
              rw [hkl]; ring
    have hPD_comp : (fundamentalMatrix (fun z : EuclideanSpace ℝ (Fin n) ↦
        F₀ (WithLp.toLp 2 (M *ᵥ z.ofLp))) y).PosDef := by
      rw [hmat]
      refine ⟨hsym_mat, fun v hv ↦ ?_⟩
      have hMv : M *ᵥ (v : Fin n → ℝ) ≠ 0 := fun h0 ↦ hv (Finsupp.ext fun i ↦ by
        have h0' : L (WithLp.toLp 2 (v : Fin n → ℝ)) = 0 := by ext j; exact congrFun h0 j
        have h0'' : (WithLp.toLp 2 (v : Fin n → ℝ) : EuclideanSpace ℝ (Fin n)) = 0 :=
          (hL_inj (WithLp.toLp 2 (v : Fin n → ℝ))).mp h0'
        exact congrFun (congrArg WithLp.ofLp h0'') i)
      have hsum_eq : (v.sum fun i xi ↦ v.sum fun j xj ↦
          star xi * (Mᵀ * fundamentalMatrix F₀ (WithLp.toLp 2 (M *ᵥ y.ofLp)) * M) i j * xj) =
          (v : Fin n → ℝ) ⬝ᵥ ((Mᵀ * fundamentalMatrix F₀ (WithLp.toLp 2 (M *ᵥ y.ofLp)) * M) *ᵥ
            (v : Fin n → ℝ)) := by
        simp [Finsupp.sum_fintype, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
      rw [hsum_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      change 0 < star (M *ᵥ (v : Fin n → ℝ)) ⬝ᵥ fundamentalMatrix F₀ (L y) *ᵥ (M *ᵥ (v : Fin n → ℝ))
      exact hPD.dotProduct_mulVec_pos hMv
    have hbil := dotProduct_mulVec_fundamentalMatrix_bilinear
      (F := fun z : EuclideanSpace ℝ (Fin n) ↦ F₀ (WithLp.toLp 2 (M *ᵥ z.ofLp))) y w w
    rw [← hbil]
    have hw_lp : w.ofLp ≠ 0 := fun h0 ↦ hw (WithLp.ofLp_injective 2 h0)
    have hpos_w := hPD_comp.dotProduct_mulVec_pos hw_lp
    rw [star_trivial] at hpos_w
    exact hpos_w

private lemma minkowski_bounds {n : ℕ} (hn : 1 ≤ n) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) :
    ∃ c₀ M₀ : ℝ, 0 < c₀ ∧ 0 ≤ M₀ ∧ ∀ y, c₀ * ‖y‖ ≤ F y ∧ F y ≤ M₀ * ‖y‖ := by
  have hsph_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by
      rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
  have hsph_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := fun u hu h0 ↦ by
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu
    norm_num at hu
  have hF_sph : ContinuousOn F (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    hF.contDiffOn.continuousOn.mono hsph_sub
  obtain ⟨u_min, hu_min, hmin⟩ := (isCompact_sphere 0 1).exists_isMinOn hsph_ne hF_sph
  obtain ⟨u_max, hu_max, hmax⟩ := (isCompact_sphere 0 1).exists_isMaxOn hsph_ne hF_sph
  refine ⟨F u_min, F u_max, hF.pos_of_ne_zero (hsph_sub hu_min), hF.nonneg u_max, fun y ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; simp [hF.map_zero]
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let u : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hyn.le), inv_mul_cancel₀ hyn.ne']
    have hy_eq : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hyn.ne']
    have hFy : F y = ‖y‖ * F u := by
      conv_lhs => rw [hy_eq]
      exact hF.smul_pos hyn u
    rw [hFy, mul_comm (F u_min) _, mul_comm (F u_max) _]
    exact ⟨mul_le_mul_of_nonneg_left (hmin hu_mem) hyn.le,
      mul_le_mul_of_nonneg_left (hmax hu_mem) hyn.le⟩

private lemma minkowski_continuous {n : ℕ} (hn : 1 ≤ n) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy0 : y = 0
  · subst hy0
    obtain ⟨_, M₀, _, hM₀, hb⟩ := minkowski_bounds hn hF
    have hM1 : 0 < M₀ + 1 := by linarith
    rw [ContinuousAt, hF.map_zero, Metric.tendsto_nhds]
    intro ε hε
    refine Filter.Eventually.mono (Metric.ball_mem_nhds 0 (div_pos hε hM1)) fun z hz ↦ ?_
    rw [dist_zero_right] at hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hF.nonneg z)]
    calc F z ≤ M₀ * ‖z‖ := (hb z).2
      _ ≤ (M₀ + 1) * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
      _ < (M₀ + 1) * (ε / (M₀ + 1)) := mul_lt_mul_of_pos_left hz hM1
      _ = ε := mul_div_cancel₀ ε hM1.ne'
  · exact hF.contDiffOn.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy0)

private lemma minkowski_fundamentalMatrix_smul {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : IsMinkowskiNorm F) {t : ℝ} (ht : 0 < t) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    fundamentalMatrix F (t • u) = fundamentalMatrix F u := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    t • ContinuousLinearMap.id ℝ _
  have hcomp_eq : F ∘ L = fun z ↦ t * F z := by
    ext z
    simp only [Function.comp_apply, L, smul_apply, ContinuousLinearMap.id_apply, hF.smul_pos ht]
  have htu : t • u ≠ 0 := smul_ne_zero ht.ne' hu
  have hd2_tu : ContDiffAt ℝ 2 (halfSq F) (t • u) :=
    (hF.contDiffAt_halfSq htu).of_le (by simp)
  have hd2_u : ContDiffAt ℝ 2 (halfSq F) u :=
    (hF.contDiffAt_halfSq hu).of_le (by simp)
  have hft_comp := fundamentalTensor_comp_continuousLinearMap L hd2_tu
  have hsq : halfSq (fun z ↦ t * F z) = fun z ↦ t ^ 2 * halfSq F z := by
    ext z; simp only [halfSq_def]; ring
  have hg1 : fderiv ℝ (halfSq (fun z ↦ t * F z)) =ᶠ[𝓝 u]
      fun z ↦ t ^ 2 • fderiv ℝ (halfSq F) z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hu] with z hz
    rw [hsq]
    exact (((hF.contDiffAt_halfSq hz).differentiableAt (by simp)).hasFDerivAt.const_smul
      (t ^ 2)).fderiv
  have hdf : DifferentiableAt ℝ (fderiv ℝ (halfSq F)) u :=
    (hd2_u.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hg2 : fderiv ℝ (fderiv ℝ (halfSq (fun z ↦ t * F z))) u =
      t ^ 2 • fderiv ℝ (fderiv ℝ (halfSq F)) u := by
    rw [hg1.fderiv_eq]
    exact fderiv_const_smul hdf (t ^ 2)
  ext i j
  rw [fundamentalMatrix_apply, fundamentalMatrix_apply]
  have h_eval := hft_comp (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [hcomp_eq] at h_eval
  have h_lhs : fundamentalTensor (fun z ↦ t * F z) u (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) =
      t ^ 2 * fundamentalTensor F u (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    change fderiv ℝ (fderiv ℝ (halfSq (fun z ↦ t * F z))) u (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) = _
    rw [hg2]
    rfl
  rw [h_lhs] at h_eval
  simp only [smul_apply, L, ContinuousLinearMap.id_apply, smul_eq_mul, map_smul] at h_eval
  have h_eval' : t ^ 2 * fundamentalTensor F u (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) =
      t ^ 2 * fundamentalTensor F (t • u) (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
    linarith
  exact (mul_left_cancel₀ (pow_ne_zero 2 ht.ne') h_eval').symm

private lemma minkowski_contDiffOn_det_fundamentalMatrix {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F) :
    ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ (fundamentalMatrix F y).det)
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := by
  have hentry : ∀ i j : Fin n,
      ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ fundamentalMatrix F y i j)
        ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := fun i j ↦ by
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (EuclideanSpace.single i 1))
    exact (ev.contDiff.comp_contDiffOn hF.contDiffOn_fundamentalTensor).continuousOn
  simp_rw [Matrix.det_apply]
  refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun σ s hσ ih ↦ ?_
  simp_rw [Finset.sum_insert hσ]
  refine ContinuousOn.add (ContinuousOn.const_smul ?_ (Equiv.Perm.sign σ)) ih
  refine Finset.induction_on Finset.univ (by simp [continuousOn_const]) fun i t hi iht ↦ ?_
  simp_rw [Finset.prod_insert hi]
  exact (hentry (σ i) i).mul iht

private lemma minkowski_integrableOn_det_fundamentalMatrix {n : ℕ} (hn : 1 ≤ n)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsMinkowskiNorm F) :
    IntegrableOn (fun y ↦ (fundamentalMatrix F y).det) (indicatrixBall F) := by
  obtain ⟨c₀, _, hc₀_pos, _, hb⟩ := minkowski_bounds hn hF
  have hcontF := minkowski_continuous hn hF
  have hopen : IsOpen (indicatrixBall F) := isOpen_lt hcontF continuous_const
  have hsub_ball : indicatrixBall F ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) c₀⁻¹ :=
    fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : c₀ * ‖y‖ < 1 := lt_of_le_of_lt (hb y).1 hy
      rwa [← lt_div_iff₀' hc₀_pos, div_eq_inv_mul, mul_one] at h1
  have hcd_det := minkowski_contDiffOn_det_fundamentalMatrix hF
  have hsph_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
      ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := fun y hy h0 ↦ by
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hy
    norm_num at hy
  obtain ⟨M, hM⟩ := (isCompact_sphere 0 1).exists_bound_of_continuousOn (hcd_det.mono hsph_sub)
  have hzero_n : (volume : Measure (EuclideanSpace ℝ (Fin n))) {0} = 0 := by
    let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact measure_singleton 0
  have hae0 : (indicatrixBall F \ {(0 : EuclideanSpace ℝ (Fin n))}) =ᵐ[volume] indicatrixBall F :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hzero_n)
  have hm0 : MeasurableSet (indicatrixBall F \ {(0 : EuclideanSpace ℝ (Fin n))}) :=
    hopen.measurableSet.diff (measurableSet_singleton 0)
  refine ⟨by
    rw [← Measure.restrict_congr_set hae0]
    exact (hcd_det.mono fun _ (hy : _ ∈ indicatrixBall F \ {0}) ↦ hy.2).aestronglyMeasurable
      hm0, ?_⟩
  rw [hasFiniteIntegral_iff_norm, ← setLIntegral_congr hae0]
  calc ∫⁻ y in indicatrixBall F \ {(0 : EuclideanSpace ℝ (Fin n))},
          ENNReal.ofReal ‖(fundamentalMatrix F y).det‖
      ≤ ∫⁻ _ in indicatrixBall F \ {(0 : EuclideanSpace ℝ (Fin n))},
          ENNReal.ofReal (max M 0) := by
        refine setLIntegral_mono' hm0 fun y (hy : _ ∈ indicatrixBall F \ {0}) ↦ ?_
        have hy0 : y ≠ 0 := hy.2
        have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let u : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
        have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hyn.le), inv_mul_cancel₀ hyn.ne']
        have hy_eq : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hyn.ne']
        have hscale : fundamentalMatrix F y = fundamentalMatrix F u := by
          conv_lhs => rw [hy_eq]
          exact minkowski_fundamentalMatrix_smul hF hyn (hsph_sub hu_mem)
        rw [hscale]
        exact ENNReal.ofReal_le_ofReal (le_trans (hM u hu_mem) (le_max_left M 0))
    _ = ENNReal.ofReal (max M 0) * volume (indicatrixBall F \ {(0 : EuclideanSpace ℝ (Fin n))}) :=
        setLIntegral_const (indicatrixBall F \ {(0 : EuclideanSpace ℝ (Fin n))})
          (ENNReal.ofReal (max M 0))
    _ = ENNReal.ofReal (max M 0) * volume (indicatrixBall F) := by rw [measure_congr hae0]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (measure_mono hsub_ball) measure_ball_lt_top)

/-- **Lemma 3.1 (Busemann--Hausdorff volume form of a warped product Finsler metric).**
In dimension `n = m + 1` (`1 ≤ m`), the Busemann--Hausdorff volume density of `F = ᾱ φ(r, s)` at
`x = (r, x̄)` equals `k_{BH}(r) √det(Abar(x̄))`. -/
theorem busemannHausdorffSigma_warpedFinslerOfPhi (hm : 1 ≤ m)
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {phi : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hAx : (Abar (tailVec x)).PosDef)
    (hFx : IsMinkowskiNorm (warpedFinslerOfPhi Abar phi x))
    (hphi_cont : Continuous (phi (x 0)))
    (hphi_pos : ∀ s : ℝ, 0 < phi (x 0) s) :
    busemannHausdorffSigma (warpedFinslerOfPhi Abar phi x) =
      warpedBHFactor m phi (x 0) * Real.sqrt (Abar (tailVec x)).det := by
  rcases exists_isUnit_transpose_mul_self_eq hAx with ⟨P, hP_unit, hP_eq⟩
  let Qmat : Matrix (Fin m) (Fin m) ℝ := hP_unit.unit⁻¹.val
  have hPQ : P * Qmat = 1 := hP_unit.mul_val_inv
  have hdet_P_sq : P.det ^ 2 = (Abar (tailVec x)).det := by
    calc P.det ^ 2 = Pᵀ.det * P.det := by rw [sq, Matrix.det_transpose]
      _ = (Pᵀ * P).det := (Matrix.det_mul Pᵀ P).symm
      _ = (Abar (tailVec x)).det := by rw [hP_eq]
  have hdet_Q : |Qmat.det| = (Real.sqrt (Abar (tailVec x)).det)⁻¹ := by
    have hpq1 : P.det * Qmat.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    have hq_eq : Qmat.det = (P.det)⁻¹ := eq_inv_of_mul_eq_one_right hpq1
    rw [hq_eq, abs_inv, ← Real.sqrt_sq_eq_abs, hdet_P_sq]
  let F0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    warpedFinslerOfPhi (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) phi (joinVec (x 0) 0)
  have hcomp_eq :
      (fun z ↦ warpedFinslerOfPhi Abar phi x (WithLp.toLp 2 (blockDiag1 Qmat *ᵥ z.ofLp))) =
      F0 := by
    ext z
    rw [mulVec_blockDiag1]
    by_cases htz : tailVec z = 0
    · simp [warpedFinslerOfPhi_def, F0, htz]
    · have hα_eq : baseAlpha Abar (tailVec x) (WithLp.toLp 2 (Qmat *ᵥ (tailVec z).ofLp)) =
          baseAlpha (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 (tailVec z) := by
        rw [baseAlpha_apply, baseAlpha_apply, riemannianNorm_apply, riemannianNorm_apply]
        congr 1
        have hPq : P *ᵥ (Qmat *ᵥ (tailVec z).ofLp) = (tailVec z).ofLp := by
          rw [mulVec_mulVec _ P Qmat, hPQ, one_mulVec]
        calc (Qmat *ᵥ (tailVec z).ofLp) ⬝ᵥ (Abar (tailVec x) *ᵥ (Qmat *ᵥ (tailVec z).ofLp))
            = (Qmat *ᵥ (tailVec z).ofLp) ⬝ᵥ ((Pᵀ * P) *ᵥ (Qmat *ᵥ (tailVec z).ofLp)) := by
                rw [← hP_eq]
          _ = (Qmat *ᵥ (tailVec z).ofLp) ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ (Qmat *ᵥ (tailVec z).ofLp))) := by
                rw [← mulVec_mulVec _ Pᵀ P]
          _ = ((Qmat *ᵥ (tailVec z).ofLp) ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ (Qmat *ᵥ (tailVec z).ofLp)) :=
                dotProduct_mulVec _ _ _
          _ = (P *ᵥ (Qmat *ᵥ (tailVec z).ofLp)) ⬝ᵥ (P *ᵥ (Qmat *ᵥ (tailVec z).ofLp)) := by
                rw [vecMul_transpose]
          _ = (tailVec z).ofLp ⬝ᵥ (1 *ᵥ (tailVec z).ofLp) := by rw [hPq, one_mulVec]
      have htzQ : tailVec (joinVec (z 0) (WithLp.toLp 2 (Qmat *ᵥ (tailVec z).ofLp))) ≠ 0 := by
        rw [tailVec_joinVec]
        intro h0
        apply htz
        ext j
        have h1 : P *ᵥ (Qmat *ᵥ (tailVec z).ofLp) = 0 := by
          rw [show (Qmat *ᵥ (tailVec z).ofLp) = 0 from congrArg WithLp.ofLp h0, mulVec_zero]
        rw [mulVec_mulVec _ P Qmat, hPQ, one_mulVec] at h1
        exact congrFun h1 j
      dsimp only [F0]
      rw [warpedFinslerOfPhi_of_tailVec_ne_zero htzQ,
        warpedFinslerOfPhi_of_tailVec_ne_zero htz,
        joinVec_apply_zero, tailVec_joinVec,
        warpedRatio_def, warpedRatio_def, joinVec_apply_zero, tailVec_joinVec,
        tailVec_joinVec, hα_eq]
  have hQ_det_ne : (blockDiag1 Qmat).det ≠ 0 := by
    rw [det_blockDiag1]
    exact fun h0 ↦ by
      have : |Qmat.det| = 0 := by rw [h0, abs_zero]
      rw [hdet_Q] at this
      exact inv_ne_zero (Real.sqrt_pos.mpr hAx.det_pos).ne' this
  have hF0_mink : IsMinkowskiNorm F0 := by
    rw [← hcomp_eq]
    exact isMinkowskiNorm_comp_mulVec hFx hQ_det_ne
  have hbh_scale := busemannHausdorffSigma_comp_mulVec (warpedFinslerOfPhi Abar phi x) hQ_det_ne
  rw [hcomp_eq, det_blockDiag1, hdet_Q] at hbh_scale
  have hC_props := norm_ball_integral_pos_and_ne_top hm
  let C := (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖).toReal
  have hball0_ae : (indicatrixBall F0 : Set _) =ᵐ[volume]
      {y : EuclideanSpace ℝ (Fin (m + 1)) |
        tailVec y ≠ 0 ∧ ‖tailVec y‖ * phi (x 0) (y 0 / ‖tailVec y‖) < 1} := by
    have hval : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), tailVec y ≠ 0 →
        F0 y = ‖tailVec y‖ * phi (x 0) (y 0 / ‖tailVec y‖) := fun y hy ↦ by
      have hα0 :
          baseAlpha (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 (tailVec y) = ‖tailVec y‖ := by
        have hsq : (tailVec y).ofLp ⬝ᵥ (tailVec y).ofLp = ‖tailVec y‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
          simp [sq]
        rw [baseAlpha_apply, riemannianNorm_apply, one_mulVec, hsq, Real.sqrt_sq (norm_nonneg _)]
      dsimp only [F0]
      rw [warpedFinslerOfPhi_of_tailVec_ne_zero hy,
        joinVec_apply_zero, warpedRatio_def, tailVec_joinVec, hα0]
    refine ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_) (volume_tailVec_eq_zero hm))
    by_cases hty : tailVec y = 0
    · exact hty
    · exfalso
      apply hy
      simp only [mem_indicatrixBall, mem_ofPred_eq, hval y hty, hty, ne_eq,
        not_false_eq_true, true_and]
  have hvol0_lint : volume (indicatrixBall F0) =
      (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖) *
        ∫⁻ s : ℝ, ENNReal.ofReal ((phi (x 0) s) ^ (-(m + 1 : ℝ))) := by
    rw [measure_congr hball0_ae]
    have hw := lintegral_warpedBall_weighted hm measurable_const (fun _ ↦ zero_le_one)
      hphi_cont.measurable hphi_pos
    simpa [one_mul, setLIntegral_const] using hw
  have hvol0_fin : volume (indicatrixBall F0) ≠ ⊤ := by
    obtain ⟨c₀, _, hc₀_pos, _, hc₀⟩ := minkowski_bounds (by omega) hF0_mink
    refine ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin (m + 1))))
      (r := c₀⁻¹)).ne (measure_mono fun y hy ↦ ?_)
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : c₀ * ‖y‖ < 1 := lt_of_le_of_lt (hc₀ y).1 hy
    rwa [← lt_div_iff₀' hc₀_pos, div_eq_inv_mul, mul_one] at h1
  have hden_fin : ∫⁻ s : ℝ, ENNReal.ofReal ((phi (x 0) s) ^ (-(m + 1 : ℝ))) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hC_props.1.ne'] at hvol0_lint
    exact hvol0_fin hvol0_lint
  have hden_meas : Measurable fun s : ℝ ↦ (phi (x 0) s) ^ (-(m + 1 : ℝ)) :=
    hphi_cont.measurable.pow_const _
  have hden_nn : ∀ s : ℝ, 0 ≤ (phi (x 0) s) ^ (-(m + 1 : ℝ)) := fun s ↦
    Real.rpow_nonneg (hphi_pos s).le _
  have hvol0_real : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).real (indicatrixBall F0) =
      C * ∫ s : ℝ, (phi (x 0) s) ^ (-(m + 1 : ℝ)) := by
    rw [Measure.real, hvol0_lint, ENNReal.toReal_mul,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hden_nn) hden_meas.aestronglyMeasurable]
  have hbh0 : busemannHausdorffSigma F0 = warpedBHFactor m phi (x 0) := by
    have hC_pos : 0 < C := ENNReal.toReal_pos hC_props.1.ne' hC_props.2
    rw [busemannHausdorffSigma_def, unitBallVolume_eq_C_mul_integral hm, hvol0_real,
      warpedBHFactor_def, mul_div_mul_left _ _ hC_pos.ne']
  rw [hbh0] at hbh_scale
  have hsqrt_pos : 0 < Real.sqrt (Abar (tailVec x)).det := Real.sqrt_pos.mpr hAx.det_pos
  calc busemannHausdorffSigma (warpedFinslerOfPhi Abar phi x)
      = Real.sqrt (Abar (tailVec x)).det *
          ((Real.sqrt (Abar (tailVec x)).det)⁻¹ *
            busemannHausdorffSigma (warpedFinslerOfPhi Abar phi x)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    _ = warpedBHFactor m phi (x 0) * Real.sqrt (Abar (tailVec x)).det := by
        rw [hbh_scale, mul_comm]

/-- Positivity of `warpedBHFactor m phi (x 0)` under the hypotheses of Lemma 3.1. -/
theorem warpedBHFactor_pos (hm : 1 ≤ m)
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {phi : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hAx : (Abar (tailVec x)).PosDef)
    (hFx : IsMinkowskiNorm (warpedFinslerOfPhi Abar phi x))
    (hphi_cont : Continuous (phi (x 0)))
    (hphi_pos : ∀ s : ℝ, 0 < phi (x 0) s) :
    0 < warpedBHFactor m phi (x 0) := by
  have hbh := busemannHausdorffSigma_warpedFinslerOfPhi hm hAx hFx hphi_cont hphi_pos
  have hpos_bh : 0 < busemannHausdorffSigma (warpedFinslerOfPhi Abar phi x) := by
    rw [busemannHausdorffSigma_def]
    refine div_pos (unitBallVolume_pos (m + 1)) ?_
    rw [Measure.real]
    refine ENNReal.toReal_pos ?_ ?_
    · have hcontF := minkowski_continuous (by omega) hFx
      have hopen : IsOpen (indicatrixBall (warpedFinslerOfPhi Abar phi x)) :=
        isOpen_lt hcontF continuous_const
      refine (hopen.measure_pos volume ⟨0, ?_⟩).ne'
      rw [mem_indicatrixBall, hFx.map_zero]
      exact zero_lt_one
    · obtain ⟨c₀, _, hc₀_pos, _, hc₀⟩ := minkowski_bounds (by omega) hFx
      refine ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin (m + 1))))
        (r := c₀⁻¹)).ne (measure_mono fun y hy ↦ ?_)
      rw [Metric.mem_ball, dist_zero_right]
      have h1 : c₀ * ‖y‖ < 1 := lt_of_le_of_lt (hc₀ y).1 hy
      rwa [← lt_div_iff₀' hc₀_pos, div_eq_inv_mul, mul_one] at h1
  rw [hbh] at hpos_bh
  exact pos_of_mul_pos_left hpos_bh (Real.sqrt_pos.mpr hAx.det_pos).le

/-- **Lemma 3.1 (Holmes--Thompson volume form of a warped product Finsler metric).**
In dimension `n = m + 1` (`1 ≤ m`), the Holmes--Thompson volume density of `F = ᾱ φ(r, s)` at
`x = (r, x̄)` equals `k_{HT}(r) √det(Abar(x̄))`. -/
theorem holmesThompsonSigma_warpedFinslerOfPhi (hm : 1 ≤ m)
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {phi phis phiss : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hAx : (Abar (tailVec x)).PosDef)
    (hFx : IsMinkowskiNorm (warpedFinslerOfPhi Abar phi x))
    (hphi_pos : ∀ s : ℝ, 0 < phi (x 0) s)
    (hphis : ∀ s : ℝ, HasDerivAt (phi (x 0)) (phis (x 0) s) s)
    (hphiss : ∀ s : ℝ, HasDerivAt (phis (x 0)) (phiss (x 0) s) s)
    (hphiss_meas : Measurable (phiss (x 0))) :
    holmesThompsonSigma (warpedFinslerOfPhi Abar phi x) =
      warpedHTFactor m phi phis phiss (x 0) * Real.sqrt (Abar (tailVec x)).det := by
  rcases exists_isUnit_transpose_mul_self_eq hAx with ⟨P, hP_unit, hP_eq⟩
  let Qmat : Matrix (Fin m) (Fin m) ℝ := hP_unit.unit⁻¹.val
  have hPQ : P * Qmat = 1 := hP_unit.mul_val_inv
  have hdet_P_sq : P.det ^ 2 = (Abar (tailVec x)).det := by
    calc P.det ^ 2 = Pᵀ.det * P.det := by rw [sq, Matrix.det_transpose]
      _ = (Pᵀ * P).det := (Matrix.det_mul Pᵀ P).symm
      _ = (Abar (tailVec x)).det := by rw [hP_eq]
  have hdet_Q : |Qmat.det| = (Real.sqrt (Abar (tailVec x)).det)⁻¹ := by
    have hpq1 : P.det * Qmat.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
    have hq_eq : Qmat.det = (P.det)⁻¹ := eq_inv_of_mul_eq_one_right hpq1
    rw [hq_eq, abs_inv, ← Real.sqrt_sq_eq_abs, hdet_P_sq]
  let F0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    warpedFinslerOfPhi (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) phi (joinVec (x 0) 0)
  have hphi_cont : Continuous (phi (x 0)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hphis s).continuousAt
  have hphis_cont : Continuous (phis (x 0)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hphiss s).continuousAt
  have hcomp_eq :
      (fun z ↦ warpedFinslerOfPhi Abar phi x (WithLp.toLp 2 (blockDiag1 Qmat *ᵥ z.ofLp))) =
      F0 := by
    ext z
    rw [mulVec_blockDiag1]
    by_cases htz : tailVec z = 0
    · simp [warpedFinslerOfPhi_def, F0, htz]
    · have hα_eq : baseAlpha Abar (tailVec x) (WithLp.toLp 2 (Qmat *ᵥ (tailVec z).ofLp)) =
          baseAlpha (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 (tailVec z) := by
        rw [baseAlpha_apply, baseAlpha_apply, riemannianNorm_apply, riemannianNorm_apply]
        congr 1
        have hPq : P *ᵥ (Qmat *ᵥ (tailVec z).ofLp) = (tailVec z).ofLp := by
          rw [mulVec_mulVec _ P Qmat, hPQ, one_mulVec]
        calc (Qmat *ᵥ (tailVec z).ofLp) ⬝ᵥ (Abar (tailVec x) *ᵥ (Qmat *ᵥ (tailVec z).ofLp))
            = (Qmat *ᵥ (tailVec z).ofLp) ⬝ᵥ ((Pᵀ * P) *ᵥ (Qmat *ᵥ (tailVec z).ofLp)) := by
                rw [← hP_eq]
          _ = (Qmat *ᵥ (tailVec z).ofLp) ⬝ᵥ (Pᵀ *ᵥ (P *ᵥ (Qmat *ᵥ (tailVec z).ofLp))) := by
                rw [← mulVec_mulVec _ Pᵀ P]
          _ = ((Qmat *ᵥ (tailVec z).ofLp) ᵥ* Pᵀ) ⬝ᵥ (P *ᵥ (Qmat *ᵥ (tailVec z).ofLp)) :=
                dotProduct_mulVec _ _ _
          _ = (P *ᵥ (Qmat *ᵥ (tailVec z).ofLp)) ⬝ᵥ (P *ᵥ (Qmat *ᵥ (tailVec z).ofLp)) := by
                rw [vecMul_transpose]
          _ = (tailVec z).ofLp ⬝ᵥ (1 *ᵥ (tailVec z).ofLp) := by rw [hPq, one_mulVec]
      have htzQ : tailVec (joinVec (z 0) (WithLp.toLp 2 (Qmat *ᵥ (tailVec z).ofLp))) ≠ 0 := by
        rw [tailVec_joinVec]
        intro h0
        apply htz
        ext j
        have h1 : P *ᵥ (Qmat *ᵥ (tailVec z).ofLp) = 0 := by
          rw [show (Qmat *ᵥ (tailVec z).ofLp) = 0 from congrArg WithLp.ofLp h0, mulVec_zero]
        rw [mulVec_mulVec _ P Qmat, hPQ, one_mulVec] at h1
        exact congrFun h1 j
      dsimp only [F0]
      rw [warpedFinslerOfPhi_of_tailVec_ne_zero htzQ,
        warpedFinslerOfPhi_of_tailVec_ne_zero htz,
        joinVec_apply_zero, tailVec_joinVec,
        warpedRatio_def, warpedRatio_def, joinVec_apply_zero, tailVec_joinVec,
        tailVec_joinVec, hα_eq]
  have hQ_det_ne : (blockDiag1 Qmat).det ≠ 0 := by
    rw [det_blockDiag1]
    exact fun h0 ↦ by
      have : |Qmat.det| = 0 := by rw [h0, abs_zero]
      rw [hdet_Q] at this
      exact inv_ne_zero (Real.sqrt_pos.mpr hAx.det_pos).ne' this
  have hF0_mink : IsMinkowskiNorm F0 := by
    rw [← hcomp_eq]
    exact isMinkowskiNorm_comp_mulVec hFx hQ_det_ne
  have hht_scale := holmesThompsonSigma_comp_mulVec (warpedFinslerOfPhi Abar phi x) hQ_det_ne
  rw [hcomp_eq, det_blockDiag1, hdet_Q] at hht_scale
  let ups : ℝ → ℝ := fun s ↦
    phi (x 0) s * phiss (x 0) s * (phi (x 0) s - s * phis (x 0) s) ^ (m - 1)
  have hdet_y : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), tailVec y ≠ 0 →
      (fundamentalMatrix F0 y).det =
        (phi (x 0) (y 0 / ‖tailVec y‖)) ^ (m + 1) * ups (y 0 / ‖tailVec y‖) := fun y hy ↦ by
    have hα0 :
        baseAlpha (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 (tailVec y) = ‖tailVec y‖ := by
      have hsq : (tailVec y).ofLp ⬝ᵥ (tailVec y).ofLp = ‖tailVec y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
        simp [sq]
      rw [baseAlpha_apply, riemannianNorm_apply, one_mulVec, hsq, Real.sqrt_sq (norm_nonneg _)]
    have hsr0 : warpedRatio (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) (joinVec (x 0) 0) y =
        y 0 / ‖tailVec y‖ := by
      rw [warpedRatio_def, tailVec_joinVec, hα0]
    have h1_pd : ((1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
      ⟨Matrix.isHermitian_one, fun v hv ↦ by
        obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
          by_contra h
          rw [not_exists] at h
          exact hv (Finsupp.ext fun j ↦ not_ne_iff.mp (h j))
        have hsum_eq : (v.sum fun i xi ↦ v.sum fun j xj ↦
            star xi * (1 : Matrix (Fin m) (Fin m) ℝ) i j * xj) =
            ∑ j : Fin m, v j * v j := by
          simp [Finsupp.sum_fintype, Matrix.one_apply]
        rw [hsum_eq]
        exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
          ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩⟩
    have hd := det_fundamentalMatrix_warpedFinslerOfPhi
      (Abar := fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) (x := joinVec (x 0) 0)
      h1_pd hy (fun s' ↦ (hphi_pos s').le)
      (Filter.Eventually.of_forall fun s' ↦ hphis s') (hphiss _)
    simp only [F0, joinVec_apply_zero, Matrix.det_one, hsr0] at hd ⊢
    rw [hd]
    dsimp only [ups]
    ring
  have hups_pos : ∀ s : ℝ, 0 < ups s := fun s ↦ by
    let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : e₀ ≠ 0 := fun h0 ↦ by
      have h := congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
      simp [e₀, EuclideanSpace.single] at h
    let ys : EuclideanSpace ℝ (Fin (m + 1)) := joinVec s e₀
    have htys : tailVec ys = e₀ := tailVec_joinVec s e₀
    have hys_ne : ys ≠ 0 := fun h0 ↦ he₀ (by
      have h0' : tailVecCLM ys = 0 := by rw [h0, map_zero]
      rw [← htys]; exact h0')
    have hys_norm : ‖tailVec ys‖ = 1 := by rw [htys]; simp [e₀, PiLp.norm_single]
    have hdet_pos := (hF0_mink.fundamentalMatrix_posDef hys_ne).det_pos
    rw [hdet_y ys (htys ▸ he₀), joinVec_apply_zero, hys_norm, div_one] at hdet_pos
    exact pos_of_mul_pos_right hdet_pos (pow_nonneg (hphi_pos s).le _)
  let G : ℝ → ℝ := fun s ↦ (phi (x 0) s) ^ (m + 1) * ups s
  have hG_meas : Measurable G :=
    (hphi_cont.measurable.pow_const (m + 1)).mul
      (((hphi_cont.measurable.mul hphiss_meas).mul
        ((hphi_cont.measurable.sub (measurable_id.mul hphis_cont.measurable)).pow_const (m - 1))))
  have hG_nn : ∀ s : ℝ, 0 ≤ G s := fun s ↦
    mul_nonneg (pow_nonneg (hphi_pos s).le _) (hups_pos s).le
  let S_ball : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {y | tailVec y ≠ 0 ∧ ‖tailVec y‖ * phi (x 0) (y 0 / ‖tailVec y‖) < 1}
  have hS_ball_meas : MeasurableSet S_ball := by
    have h1 : MeasurableSet {y : EuclideanSpace ℝ (Fin (m + 1)) | tailVec y ≠ 0} :=
      isOpen_ne.preimage tailVecCLM.continuous |>.measurableSet
    have h2 : Measurable (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦
        ‖tailVec y‖ * phi (x 0) (y 0 / ‖tailVec y‖)) :=
      (continuous_norm.comp tailVecCLM.continuous).measurable.mul
        (hphi_cont.measurable.comp ((EuclideanSpace.proj (0 : Fin (m + 1))).measurable.div
          (continuous_norm.comp tailVecCLM.continuous).measurable))
    exact h1.inter (measurableSet_lt h2 measurable_const)
  have hball0_ae : (indicatrixBall F0 : Set _) =ᵐ[volume] S_ball := by
    have hval : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), tailVec y ≠ 0 →
        F0 y = ‖tailVec y‖ * phi (x 0) (y 0 / ‖tailVec y‖) := fun y hy ↦ by
      have hα0 :
          baseAlpha (fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ)) 0 (tailVec y) = ‖tailVec y‖ := by
        have hsq : (tailVec y).ofLp ⬝ᵥ (tailVec y).ofLp = ‖tailVec y‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
          simp [sq]
        rw [baseAlpha_apply, riemannianNorm_apply, one_mulVec, hsq, Real.sqrt_sq (norm_nonneg _)]
      dsimp only [F0]
      rw [warpedFinslerOfPhi_of_tailVec_ne_zero hy,
        joinVec_apply_zero, warpedRatio_def, tailVec_joinVec, hα0]
    refine ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_) (volume_tailVec_eq_zero hm))
    by_cases hty : tailVec y = 0
    · exact hty
    · exfalso
      apply hy
      simp only [S_ball, mem_indicatrixBall, mem_ofPred_eq, hval y hty, hty, ne_eq,
        not_false_eq_true, true_and]
  have hint_det_lint : ∫⁻ y in indicatrixBall F0, ENNReal.ofReal (fundamentalMatrix F0 y).det =
      (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖) *
        ∫⁻ s : ℝ, ENNReal.ofReal (ups s) := by
    rw [setLIntegral_congr hball0_ae]
    have hcongr : ∀ y ∈ S_ball,
        ENNReal.ofReal (fundamentalMatrix F0 y).det =
        ENNReal.ofReal (G (y 0 / ‖tailVec y‖)) := fun y hy ↦ by
      rw [hdet_y y hy.1]
    rw [setLIntegral_congr_fun hS_ball_meas hcongr]
    change ∫⁻ y in S_ball, ENNReal.ofReal (G (y 0 / ‖tailVec y‖)) = _
    rw [lintegral_warpedBall_weighted hm hG_meas hG_nn hphi_cont.measurable hphi_pos]
    congr 1
    refine lintegral_congr fun s ↦ ?_
    have hpp := hphi_pos s
    dsimp only [G]
    rw [Real.rpow_neg hpp.le, show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by norm_cast,
      Real.rpow_natCast, mul_comm (phi (x 0) s ^ (m + 1)) (ups s),
      mul_inv_cancel_right₀ (pow_ne_zero (m + 1) hpp.ne')]
  have hdet_int_on : IntegrableOn (fun y ↦ (fundamentalMatrix F0 y).det) (indicatrixBall F0) :=
    minkowski_integrableOn_det_fundamentalMatrix (by omega) hF0_mink
  have hC_props := norm_ball_integral_pos_and_ne_top hm
  let C := (∫⁻ z in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1, ENNReal.ofReal ‖z‖).toReal
  have hdet_nonneg_ae : ∀ᵐ y ∂volume.restrict (indicatrixBall F0),
      0 ≤ (fundamentalMatrix F0 y).det := by
    have hzero_n : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) {0} = 0 :=
      measure_singleton 0
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero_n)] with y hy0
    exact (hF0_mink.fundamentalMatrix_posDef hy0).det_pos.le
  have hdet_lint_ne_top :
      (∫⁻ y in indicatrixBall F0, ENNReal.ofReal (fundamentalMatrix F0 y).det) ≠ ⊤ := by
    have h1 := hdet_int_on.2
    rw [hasFiniteIntegral_iff_ofReal hdet_nonneg_ae] at h1
    exact h1.ne
  have hups_lint_ne_top : (∫⁻ s : ℝ, ENNReal.ofReal (ups s)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top hC_props.1.ne'] at hint_det_lint
    exact hdet_lint_ne_top hint_det_lint
  have hups_meas : Measurable ups :=
    ((hphi_cont.measurable.mul hphiss_meas).mul
      ((hphi_cont.measurable.sub (measurable_id.mul hphis_cont.measurable)).pow_const (m - 1)))
  have hdet_real : ∫ y in indicatrixBall F0, (fundamentalMatrix F0 y).det =
      C * ∫ s : ℝ, ups s := by
    rw [integral_eq_lintegral_of_nonneg_ae hdet_nonneg_ae hdet_int_on.1,
      hint_det_lint, ENNReal.toReal_mul,
      integral_eq_lintegral_of_nonneg_ae (μ := volume) (ae_of_all _ fun s ↦ (hups_pos s).le)
        hups_meas.aestronglyMeasurable]
  have hht0 : holmesThompsonSigma F0 = warpedHTFactor m phi phis phiss (x 0) := by
    have hC_pos : 0 < C := ENNReal.toReal_pos hC_props.1.ne' hC_props.2
    rw [holmesThompsonSigma_eq_holmesThompsonIntegralSigma hF0_mink,
      holmesThompsonIntegralSigma_def, hdet_real, unitBallVolume_eq_C_mul_integral hm,
      warpedHTFactor_def]
    change (C * _)⁻¹ * (C * _) = _ / _
    rw [mul_inv, div_eq_inv_mul, ← mul_assoc, mul_right_comm C⁻¹ _ C,
      inv_mul_cancel₀ hC_pos.ne', one_mul]
    dsimp only [ups]
    exact (div_eq_inv_mul _ _).symm
  rw [hht0] at hht_scale
  have hsqrt_pos : 0 < Real.sqrt (Abar (tailVec x)).det := Real.sqrt_pos.mpr hAx.det_pos
  calc holmesThompsonSigma (warpedFinslerOfPhi Abar phi x)
      = Real.sqrt (Abar (tailVec x)).det *
          ((Real.sqrt (Abar (tailVec x)).det)⁻¹ *
            holmesThompsonSigma (warpedFinslerOfPhi Abar phi x)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
    _ = warpedHTFactor m phi phis phiss (x 0) * Real.sqrt (Abar (tailVec x)).det := by
        rw [hht_scale, mul_comm]

/-- Positivity of `warpedHTFactor m phi phis phiss (x 0)` under the hypotheses of Lemma 3.1. -/
theorem warpedHTFactor_pos (hm : 1 ≤ m)
    {Abar : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {phi phis phiss : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hAx : (Abar (tailVec x)).PosDef)
    (hFx : IsMinkowskiNorm (warpedFinslerOfPhi Abar phi x))
    (hphi_pos : ∀ s : ℝ, 0 < phi (x 0) s)
    (hphis : ∀ s : ℝ, HasDerivAt (phi (x 0)) (phis (x 0) s) s)
    (hphiss : ∀ s : ℝ, HasDerivAt (phis (x 0)) (phiss (x 0) s) s)
    (hphiss_meas : Measurable (phiss (x 0))) :
    0 < warpedHTFactor m phi phis phiss (x 0) := by
  have hht := holmesThompsonSigma_warpedFinslerOfPhi hm hAx hFx hphi_pos hphis hphiss hphiss_meas
  have hpos_ht : 0 < holmesThompsonSigma (warpedFinslerOfPhi Abar phi x) := by
    rw [holmesThompsonSigma_eq_holmesThompsonIntegralSigma hFx, holmesThompsonIntegralSigma_def]
    refine mul_pos (inv_pos.mpr (unitBallVolume_pos (m + 1))) ?_
    have hcontF := minkowski_continuous (by omega) hFx
    have hopen : IsOpen (indicatrixBall (warpedFinslerOfPhi Abar phi x)) :=
      isOpen_lt hcontF continuous_const
    have hdet_int := minkowski_integrableOn_det_fundamentalMatrix (by omega) hFx
    have hzero_n : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) {0} = 0 :=
      measure_singleton 0
    have hdet_nonneg_ae : ∀ᵐ y ∂volume.restrict (indicatrixBall (warpedFinslerOfPhi Abar phi x)),
        0 ≤ (fundamentalMatrix (warpedFinslerOfPhi Abar phi x) y).det := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero_n)] with y hy0
      exact (hFx.fundamentalMatrix_posDef hy0).det_pos.le
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      hdet_nonneg_ae hdet_int).mpr ?_
    have hsub_supp : indicatrixBall (warpedFinslerOfPhi Abar phi x) \ {0} ⊆
        Function.support (fun y ↦ (fundamentalMatrix (warpedFinslerOfPhi Abar phi x) y).det) ∩
          indicatrixBall (warpedFinslerOfPhi Abar phi x) := fun y hy ↦
      ⟨Function.mem_support.mpr (hFx.fundamentalMatrix_posDef hy.2).det_pos.ne', hy.1⟩
    have hae0 : (indicatrixBall (warpedFinslerOfPhi Abar phi x) \ {0}) =ᵐ[volume]
        indicatrixBall (warpedFinslerOfPhi Abar phi x) :=
      sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hzero_n)
    refine pos_iff_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub_supp)))
    rw [measure_congr hae0]
    refine hopen.measure_pos volume ⟨0, ?_⟩
    rw [mem_indicatrixBall, hFx.map_zero]
    exact zero_lt_one
  rw [hht] at hpos_ht
  exact pos_of_mul_pos_left hpos_ht (Real.sqrt_pos.mpr hAx.det_pos).le

end VolumeFormFactors


end Papers.arxiv_2011_12045
