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

public import Papers.arxiv_2011_05430.Counterexamples
public import Papers.arxiv_2011_05430.LimitPassage
public import Papers.arxiv_2011_05430.UniquenessBridge

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kružkov Entropy Admissibility, Main Uniqueness Theorem, and Non-Vacuity Witness

Completes the Main Theorem of Bressan–Shen (2020) inside `Papers.«arxiv-2011.05430»`:

1. **Smooth Kružkov regularization**: approximates Kružkov's modulus entropies $|u - k|$ by the
   $C^2$ strictly convex functions $\eta_\delta(u) = \sqrt{(u - k)^2 + \delta^2}$ as
   $\delta \to 0^+$, passing from `nonlocalTraffic_limit_convex_entropy_ineq` to full
   boundary-inclusive Kružkov entropy admissibility (`IsEntropyAdmissibleWeakSolution1D`).
2. **Main Theorem**: establishes Kružkov entropy admissibility, weak Cauchy conservation, and
   almost-everywhere uniqueness for every $L^1_{\mathrm{loc}}((0, +\infty) \times \mathbb{R})$
   limit `ρ` of uniform-BV nonlocal traffic solutions under `(A1)` (both for integral and
   `eLpNorm` $L^1_{\mathrm{loc}}$ convergence hypotheses).
3. **Joint intended-domain witness**: verifies all hypotheses of the Main Theorem simultaneously on
   the strictly non-affine quadratic velocity `quadTrafficVelocity` and the discontinuous BV
   stationary red-light queue `redLightQueueDensity`.

## Main declarations

* `nonlocalTraffic_limit_isEntropyAdmissibleWeakSolution1D`: boundary-inclusive Kružkov entropy
  admissibility of the $L^1_{\mathrm{loc}}$ limit `ρ`.
* `nonlocalTraffic_limit_isWeakCauchySolution1D`: distributional weak Cauchy conservation law for
  the limit `ρ`.
* `nonlocalTraffic_limit_entropy_admissible_and_unique`,
  `nonlocalTraffic_limit_entropy_admissible_and_unique_of_eLpNorm`: the complete Main Theorem of
  Bressan–Shen (2020) combining `[0, ρJam]` range, Kružkov admissibility, weak Cauchy conservation,
  and almost-everywhere uniqueness.
* `nonlocalTraffic_limit_witness_quadRedLightQueue`: joint non-vacuity witness on a non-affine
  velocity profile and discontinuous BV stationary queue.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* Section 1 Main Theorem (`\label{a1}`, `\label{1}`, `\label{2}`, `\label{id}`, `\label{Claw}`,
  `\label{TV}`): `nonlocalTraffic_limit_isEntropyAdmissibleWeakSolution1D`,
  `nonlocalTraffic_limit_isWeakCauchySolution1D`,
  `nonlocalTraffic_limit_entropy_admissible_and_unique`,
  `nonlocalTraffic_limit_entropy_admissible_and_unique_of_eLpNorm`.

## Formalization notes

* Section 2 (Steps 1 and 3) cites De Lellis--Otto--Westdickenberg (2004) and Panov (1994) for
  single-entropy uniqueness, which requires convex or concave flux (`Counterexamples.lean`). The
  proof here avoids that assumption by passing to the limit across all $C^2$ convex entropies and
  approximating $|u - k|$ by $\eta_\delta(u) = \sqrt{(u - k)^2 + \delta^2}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05430

open TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

section MainTheorem

private lemma deriv_snd_eq_fderiv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) := by
  have hg : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hd : HasDerivAt (fun y ↦ φ (p.1, y)) (fderiv ℝ φ p (0, 1)) p.2 :=
    ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 hg).congr_deriv (by simp)
  exact hd.deriv

private lemma memLp_top_uncurry_of_ae_Icc {ρJam : ℝ} {ρ : ℝ → ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable (Function.uncurry ρ)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hρ_range : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      ρ p.1 p.2 ∈ Set.Icc 0 ρJam) :
    MemLp (Function.uncurry ρ) ∞ (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :=
  memLp_top_of_bound hρ_meas ρJam (hρ_range.mono fun p hp ↦ by
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg hp.1]; exact hp.2)

private lemma locallyIntegrableOn_and_integral_l1_of_eLpNorm {a b : ℝ}
    {ρSeq : ℕ → ℝ → ℝ → ℝ}
    (hρSeq_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (ρSeq n))
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hρSeq_range : ∀ n, ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      ρSeq n p.1 p.2 ∈ Set.Icc a b)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable (Function.uncurry ρ)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hl1_eLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      Tendsto (fun n ↦ eLpNorm (fun p : ℝ × ℝ ↦ ρSeq n p.1 p.2 - ρ p.1 p.2) 1
        (volume.restrict K)) atTop (𝓝 0)) :
    LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume ∧
      ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
        Tendsto (fun n ↦ ∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0) := by
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hi_seq : ∀ (n : ℕ) {K : Set (ℝ × ℝ)}, IsCompact K → K ⊆ Ω →
      IntegrableOn (Function.uncurry (ρSeq n)) K volume := fun n {K} hK hK_sub ↦ by
    refine (integrableOn_const (C := max |a| |b|) hK.measure_lt_top.ne).mono'
      ((hρSeq_meas n).mono_set hK_sub) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hK_sub (hρSeq_range n)] with p hp
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hp.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hp.2]⟩
  have hK_int : ∀ {K : Set (ℝ × ℝ)}, IsCompact K → K ⊆ Ω →
      IntegrableOn (Function.uncurry ρ) K volume := fun {K} hK hK_sub ↦ by
    have hev := (hl1_eLp K hK hK_sub).eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hlt : eLpNorm (fun p : ℝ × ℝ ↦ ρSeq N p.1 p.2 - ρ p.1 p.2) 1 (volume.restrict K) < ⊤ :=
      (hN N le_rfl).trans ENNReal.one_lt_top
    have hm_diff : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ρSeq N p.1 p.2 - ρ p.1 p.2)
        (volume.restrict K) := ((hρSeq_meas N).sub hρ_meas).mono_set hK_sub
    have hfin : HasFiniteIntegral (fun p : ℝ × ℝ ↦ ρSeq N p.1 p.2 - ρ p.1 p.2)
        (volume.restrict K) := by
      rw [HasFiniteIntegral, ← eLpNorm_one_eq_lintegral_eNorm hm_diff]
      exact hlt
    have hi_diff : Integrable (fun p : ℝ × ℝ ↦ ρSeq N p.1 p.2 - ρ p.1 p.2)
        (volume.restrict K) := ⟨hm_diff, hfin⟩
    exact ((hi_seq N hK hK_sub).sub hi_diff).congr_fun (fun p _ ↦ by
      dsimp only [Pi.sub_apply, Function.uncurry]; ring) hK.measurableSet
  have hρ_loc : LocallyIntegrableOn (Function.uncurry ρ) Ω volume := fun p hp ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.prod isOpen_univ) p hp
    let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
    have hK_sub : K ⊆ Ω := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
      hK_int (isCompact_closedBall p (r / 2)) hK_sub⟩
  refine ⟨hρ_loc, fun K hK hK_sub ↦ ?_⟩
  have heLp_r : Tendsto (fun n ↦ (eLpNorm (fun p : ℝ × ℝ ↦ ρSeq n p.1 p.2 - ρ p.1 p.2) 1
      (volume.restrict K)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hl1_eLp K hK hK_sub)
  rw [ENNReal.toReal_zero] at heLp_r
  refine heLp_r.congr fun n ↦ ?_
  have hi_diff : Integrable (fun p : ℝ × ℝ ↦ ρSeq n p.1 p.2 - ρ p.1 p.2)
      (volume.restrict K) := (hi_seq n hK hK_sub).sub (hK_int hK hK_sub)
  rw [eLpNorm_one_eq_lintegral_eNorm hi_diff.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi_diff,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  rfl

private def smoothKruzkovEntropy (δ k u : ℝ) : ℝ :=
  Real.sqrt ((u - k) ^ 2 + δ ^ 2)

private lemma smoothKruzkovEntropy_pos {δ : ℝ} (hδ : 0 < δ) (k u : ℝ) :
    0 < smoothKruzkovEntropy δ k u :=
  Real.sqrt_pos.mpr (by positivity)

private lemma contDiff_smoothKruzkovEntropy {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    ContDiff ℝ 2 (smoothKruzkovEntropy δ k) := by
  refine ContDiff.sqrt (((contDiff_id.sub contDiff_const).pow 2).add contDiff_const)
    fun u ↦ by positivity

private lemma hasDerivAt_smoothKruzkovEntropy {δ : ℝ} (hδ : 0 < δ) (k u : ℝ) :
    HasDerivAt (smoothKruzkovEntropy δ k) ((u - k) / smoothKruzkovEntropy δ k u) u := by
  have hg : HasDerivAt (fun y : ℝ ↦ (y - k) ^ 2 + δ ^ 2) (2 * (u - k)) u := by
    have hd := (((hasDerivAt_id u).sub_const k).pow 2).add_const (δ ^ 2)
    refine hd.congr_deriv ?_
    dsimp only [id_eq]
    norm_num
  refine (hg.sqrt (by positivity)).congr_deriv ?_
  have hne : smoothKruzkovEntropy δ k u ≠ 0 := (smoothKruzkovEntropy_pos hδ k u).ne'
  dsimp only [smoothKruzkovEntropy] at hne ⊢
  field_simp [hne]

private lemma deriv_deriv_smoothKruzkovEntropy_nonneg {δ : ℝ} (hδ : 0 < δ) (k s : ℝ) :
    0 ≤ deriv (deriv (smoothKruzkovEntropy δ k)) s := by
  have hd_eq : deriv (smoothKruzkovEntropy δ k) =
      fun u ↦ (u - k) / smoothKruzkovEntropy δ k u :=
    funext fun u ↦ (hasDerivAt_smoothKruzkovEntropy hδ k u).deriv
  have hd_S := hasDerivAt_smoothKruzkovEntropy hδ k s
  have hS_pos : 0 < smoothKruzkovEntropy δ k s := smoothKruzkovEntropy_pos hδ k s
  have hd2 := HasDerivAt.div ((hasDerivAt_id s).sub_const k) hd_S hS_pos.ne'
  rw [hd_eq, show (fun u ↦ (u - k) / smoothKruzkovEntropy δ k u) =
      ((fun x ↦ id x - k) / smoothKruzkovEntropy δ k) from rfl, hd2.deriv]
  have hsq : smoothKruzkovEntropy δ k s ^ 2 = (s - k) ^ 2 + δ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have heq : (1 * smoothKruzkovEntropy δ k s -
      (id s - k) * ((s - k) / smoothKruzkovEntropy δ k s)) / smoothKruzkovEntropy δ k s ^ 2 =
      δ ^ 2 / smoothKruzkovEntropy δ k s ^ 3 := by
    dsimp only [id_eq]
    field_simp [hS_pos.ne']
    linarith [hsq]
  rw [heq]
  positivity

private lemma abs_smoothKruzkovEntropy_le {δ : ℝ} (hδ : 0 < δ) (k s : ℝ) :
    |smoothKruzkovEntropy δ k s| ≤ |s - k| + δ := by
  rw [abs_of_pos (smoothKruzkovEntropy_pos hδ k s)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [← sq_abs (s - k)]
  nlinarith [abs_nonneg (s - k), hδ]

private lemma abs_deriv_smoothKruzkovEntropy_le_one {δ : ℝ} (hδ : 0 < δ) (k s : ℝ) :
    |deriv (smoothKruzkovEntropy δ k) s| ≤ 1 := by
  rw [(hasDerivAt_smoothKruzkovEntropy hδ k s).deriv, abs_div,
    abs_of_pos (smoothKruzkovEntropy_pos hδ k s)]
  refine (div_le_one (smoothKruzkovEntropy_pos hδ k s)).mpr ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  linarith [sq_nonneg δ]

private lemma tendsto_smoothKruzkovEntropy (k s : ℝ) :
    Tendsto (fun m : ℕ ↦ smoothKruzkovEntropy ((m + 1 : ℝ)⁻¹) k s) atTop (𝓝 |s - k|) := by
  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  have hsq : Tendsto (fun m : ℕ ↦ (s - k) ^ 2 + ((m : ℝ) + 1)⁻¹ ^ 2) atTop
      (𝓝 ((s - k) ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add (hinv.pow 2)
  have hrt : Tendsto (fun m : ℕ ↦ Real.sqrt ((s - k) ^ 2 + ((m : ℝ) + 1)⁻¹ ^ 2)) atTop
      (𝓝 (Real.sqrt ((s - k) ^ 2 + 0 ^ 2))) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa [smoothKruzkovEntropy, Real.sqrt_sq_eq_abs] using hrt

private lemma tendsto_deriv_smoothKruzkovEntropy (k s : ℝ) :
    Tendsto (fun m : ℕ ↦ deriv (smoothKruzkovEntropy ((m + 1 : ℝ)⁻¹) k) s)
      atTop (𝓝 (Real.sign (s - k))) := by
  have hEq : (fun m : ℕ ↦ deriv (smoothKruzkovEntropy ((m + 1 : ℝ)⁻¹) k) s) =
      fun m : ℕ ↦ (s - k) / smoothKruzkovEntropy ((m + 1 : ℝ)⁻¹) k s :=
    funext fun m ↦ (hasDerivAt_smoothKruzkovEntropy (by positivity) k s).deriv
  rw [hEq]
  rcases lt_trichotomy s k with hlt | rfl | hgt
  · have hlim := (tendsto_const_nhds (x := s - k)).div (tendsto_smoothKruzkovEntropy k s)
      (abs_ne_zero.mpr (sub_ne_zero.mpr hlt.ne))
    have hval : (s - k) / |s - k| = Real.sign (s - k) := by
      rw [abs_of_neg (sub_neg.mpr hlt), div_neg, div_self (sub_ne_zero.mpr hlt.ne),
        Real.sign_of_neg (sub_neg.mpr hlt)]
    rwa [hval] at hlim
  · simp [Real.sign_zero]
  · have hlim := (tendsto_const_nhds (x := s - k)).div (tendsto_smoothKruzkovEntropy k s)
      (abs_ne_zero.mpr (sub_ne_zero.mpr hgt.ne'))
    have hval : (s - k) / |s - k| = Real.sign (s - k) := by
      rw [abs_of_pos (sub_pos.mpr hgt), div_self (sub_ne_zero.mpr hgt.ne'),
        Real.sign_of_pos (sub_pos.mpr hgt)]
    rwa [hval] at hlim

private lemma integral_sign_mul_deriv_eq_kruzkovFlux_sub {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (k : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ∫ s in (0 : ℝ)..u, Real.sign (s - k) * deriv F s =
      kruzkovFlux F k u - kruzkovFlux F k 0 := by
  have hFc : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have hint_sgn : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ Real.sign (s - k) * deriv F s)
      volume a b := fun a b ↦ by
    refine intervalIntegrable_iff.mpr ?_
    have hsgn_meas : Measurable (fun s : ℝ ↦ Real.sign (s - k)) := by
      have hsub : Measurable (fun s : ℝ ↦ s - k) := measurable_id.sub_const k
      rw [show (fun s : ℝ ↦ Real.sign (s - k)) = fun s ↦
          if s - k < 0 then (-1 : ℝ) else if 0 < s - k then 1 else 0 from by
        ext s
        split_ifs with h1 h2
        · exact Real.sign_of_neg h1
        · exact Real.sign_of_pos h2
        · have heq : s - k = 0 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
          simp [heq, Real.sign_zero]]
      exact Measurable.ite (measurableSet_lt hsub measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const hsub) measurable_const measurable_const)
    have hm : AEStronglyMeasurable (fun s ↦ Real.sign (s - k) * deriv F s)
        (volume.restrict (Set.uIoc a b)) :=
      hsgn_meas.aestronglyMeasurable.mul hFc.aestronglyMeasurable
    obtain ⟨MF, hMF⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      hFc.continuousOn (s := Set.uIcc a b)
    have hfin : volume (Set.uIoc a b) ≠ ⊤ := by
      rw [Real.volume_uIoc]
      exact ENNReal.ofReal_ne_top
    refine (integrableOn_const (C := max MF 0) hfin).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [norm_mul, Real.norm_eq_abs (Real.sign _)]
    have habs_sgn : |Real.sign (s - k)| ≤ 1 := by
      rcases lt_trichotomy (s - k) 0 with h | h | h <;>
        simp [h, Real.sign_of_neg, Real.sign_of_pos, Real.sign_zero]
    calc |Real.sign (s - k)| * ‖deriv F s‖
        ≤ 1 * max MF 0 := mul_le_mul habs_sgn
          ((hMF s (uIoc_subset_uIcc hs)).trans (le_max_left MF 0)) (norm_nonneg _) zero_le_one
      _ = max MF 0 := one_mul _
  have hderiv_pos : ∀ a b : ℝ, a ≤ b → k ≤ a →
      ∫ s in a..b, Real.sign (s - k) * deriv F s = F b - F a := fun a b hab hka ↦ by
    have hcongr : ∀ s ∈ Set.Ioc a b, Real.sign (s - k) * deriv F s = deriv F s := fun s hs ↦ by
      rw [Real.sign_of_pos (sub_pos.mpr (hka.trans_lt hs.1)), one_mul]
    have hcongr_ae : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → Real.sign (s - k) * deriv F s = deriv F s :=
      Filter.Eventually.of_forall fun s hs ↦ by
        rw [Set.uIoc_of_le hab] at hs
        exact hcongr s hs
    rw [intervalIntegral.integral_congr_ae hcongr_ae]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hF.differentiable one_ne_zero s).hasDerivAt) (hFc.intervalIntegrable a b)
  have hderiv_neg : ∀ a b : ℝ, a ≤ b → b ≤ k →
      ∫ s in a..b, Real.sign (s - k) * deriv F s = -(F b - F a) := fun a b hab hbk ↦ by
    have hae : ∀ᵐ s ∂volume, s ≠ b := by rw [ae_iff]; simp
    have hcongr : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b →
        Real.sign (s - k) * deriv F s = -deriv F s :=
      hae.mono fun s hs hmem ↦ by
        rw [Set.uIoc_of_le hab] at hmem
        have hlt : s < k := (lt_of_le_of_ne hmem.2 hs).trans_le hbk
        rw [Real.sign_of_neg (sub_neg.mpr hlt)]; ring
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hF.differentiable one_ne_zero s).hasDerivAt) (hFc.intervalIntegrable a b)]
  rcases le_or_gt k 0 with hk0 | hk0
  · rw [hderiv_pos 0 u hu hk0, kruzkovFlux_apply, kruzkovFlux_apply]
    simp [hk0, hk0.trans hu]
  · rcases le_or_gt u k with huk | huk
    · rw [hderiv_neg 0 u hu huk, kruzkovFlux_apply, kruzkovFlux_apply]
      rcases eq_or_lt_of_le huk with rfl | hlt
      · simp [not_le.mpr hk0]
      · simp [not_le.mpr hk0, not_le.mpr hlt]
    · rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sgn 0 k) (hint_sgn k u),
        hderiv_neg 0 k hk0.le le_rfl, hderiv_pos k u huk.le le_rfl, kruzkovFlux_apply,
        kruzkovFlux_apply]
      simp [not_le.mpr hk0, huk.le]; ring

private lemma tendsto_convexTrafficEntropyFlux_smoothKruzkov {vExt : ℝ → ℝ}
    (hvExt : ContDiff ℝ 1 vExt) (k : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun m : ℕ ↦ convexTrafficEntropyFlux vExt (smoothKruzkovEntropy ((m + 1 : ℝ)⁻¹) k) u)
      atTop (𝓝 (kruzkovFlux (trafficFlux vExt) k u - kruzkovFlux (trafficFlux vExt) k 0)) := by
  let F : ℝ → ℝ := trafficFlux vExt
  have hF : ContDiff ℝ 1 F := contDiff_trafficFlux_of_contDiff hvExt
  have hFc : Continuous (deriv F) := hF.continuous_deriv le_rfl
  obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hFc.continuousOn (s := Set.Icc 0 u)
  have hrew : (fun m : ℕ ↦
      convexTrafficEntropyFlux vExt (smoothKruzkovEntropy ((m + 1 : ℝ)⁻¹) k) u) =
      fun m : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ) u,
        deriv (smoothKruzkovEntropy ((m + 1 : ℝ)⁻¹) k) s * deriv F s := funext fun m ↦ by
    rw [convexTrafficEntropyFlux_apply, intervalIntegral.integral_of_le hu]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [deriv_trafficFlux (hvExt.differentiable one_ne_zero s)]
  rw [hrew, ← integral_sign_mul_deriv_eq_kruzkovFlux_sub hF k hu,
    intervalIntegral.integral_of_le hu]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max MF 0) ?_ ?_
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
  · refine Filter.Eventually.of_forall fun m ↦ ?_
    have hcd1 : ContDiff ℝ 1 (smoothKruzkovEntropy ((m + 1 : ℝ)⁻¹) k) :=
      (contDiff_smoothKruzkovEntropy (by positivity) k).of_le (by norm_num)
    exact ((hcd1.continuous_deriv le_rfl).mul hFc).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun m ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul (abs_deriv_smoothKruzkovEntropy_le_one (by positivity) k s)
      ((hMF s ⟨hs.1.le, hs.2⟩).trans (le_max_left MF 0)) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · refine Filter.Eventually.of_forall fun s ↦ ?_
    exact (tendsto_deriv_smoothKruzkovEntropy k s).mul tendsto_const_nhds

private lemma integral_Ioi_prod_deriv_snd_zero {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
      funext (deriv_snd_eq_fderiv hφ)]; fun_prop
  have hdx_cs : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp ↦
      Classical.byContradiction fun hnp ↦ hp (by
        change deriv (fun y ↦ φ (p.1, y)) p.2 = 0
        rw [deriv_snd_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp)
  have hi : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) Ω volume :=
    (hdx_c.integrable_of_hasCompactSupport hdx_cs).integrableOn
  have hprod : Integrable (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    change Integrable _ (volume.restrict Ω) at hi
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi
  change ∫ p, deriv (fun y ↦ φ (p.1, y)) p.2 ∂volume.restrict Ω = 0
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod _ hprod]
  have hslice : ∀ t : ℝ, ∫ x : ℝ, deriv (fun y ↦ φ (t, y)) x = 0 := fun t ↦
    integral_deriv_eq_zero_of_hasCompactSupport (hφ.comp (contDiff_const.prodMk contDiff_id))
      (HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
        fun x hx ↦ ⟨(t, x), subset_tsupport φ hx, rfl⟩)
  simp only [hslice, integral_zero]

private lemma isEntropyAdmissibleWeakSolution1D_of_convex_limit {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v) {ρ₀ : ℝ → ℝ}
    (hρ₀_meas : AEStronglyMeasurable ρ₀ volume) (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_loc : LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume)
    (hρ_range : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), ρ p.1 p.2 ∈ Set.Icc 0 ρJam)
    (hconv : ∀ (η : ℝ → ℝ), ContDiff ℝ 2 η → (∀ s ≥ 0, 0 ≤ deriv (deriv η) s) →
      ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → (∀ p : ℝ × ℝ, 0 ≤ φ p) →
        0 ≤ (∫ x : ℝ, η (ρ₀ x) * φ (0, x)) +
          ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
            (η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
              convexTrafficEntropyFlux v η (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) :
    IsEntropyAdmissibleWeakSolution1D (trafficFlux v) ρ₀ ρ := by
  have hρJam : 0 < ρJam := hv.ρJam_pos
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let vExt : ℝ → ℝ := extTrafficVelocity ρJam v
  have hvExt_cd : ContDiff ℝ 1 vExt := contDiff_extTrafficVelocity hv
  have hF_cd : ContDiff ℝ 1 (trafficFlux vExt) := contDiff_trafficFlux_of_contDiff hvExt_cd
  have hρ_mem_top : MemLp (Function.uncurry ρ) ∞ (volume.restrict Ω) :=
    memLp_top_uncurry_of_ae_Icc hρ_loc.aestronglyMeasurable hρ_range
  have hflux_ext_loc : LocallyIntegrableOn
      (trafficFlux vExt ∘ Function.uncurry ρ) Ω volume := by
    obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn
      hF_cd.continuous.continuousOn (s := Set.Icc 0 ρJam)
    have hmem : MemLp (trafficFlux vExt ∘ Function.uncurry ρ) ∞ (volume.restrict Ω) :=
      memLp_top_of_bound (hF_cd.continuous.comp_aestronglyMeasurable hρ_loc.aestronglyMeasurable)
        (max MF 0) (hρ_range.mono fun p hp ↦ (hMF _ hp).trans (le_max_left MF 0))
    intro p hp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.prod isOpen_univ) p hp
    let K : Set (ℝ × ℝ) := Metric.closedBall p (r / 2)
    have hK_sub : K ⊆ Ω := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hres : (volume.restrict Ω).restrict K = volume.restrict K :=
      Measure.restrict_restrict_of_subset hK_sub
    have hmemK : MemLp (trafficFlux vExt ∘ Function.uncurry ρ) ∞ (volume.restrict K) :=
      hres ▸ hmem.restrict K
    have : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall p (r / 2)).measure_lt_top⟩
    exact ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
      hmemK.integrable le_top⟩
  have hadm_ext : IsEntropyAdmissibleWeakSolution1D (trafficFlux vExt) ρ₀ ρ := by
    rw [isEntropyAdmissibleWeakSolution1D_iff]
    refine ⟨hρ_mem_top, hflux_ext_loc, fun k φ hφ hsupp hφ_nn ↦ ?_⟩
    let ηm : ℕ → ℝ → ℝ := fun m ↦ smoothKruzkovEntropy ((m + 1 : ℝ)⁻¹) k
    have hstep : ∀ m : ℕ, 0 ≤ (∫ x : ℝ, ηm m (ρ₀ x) * φ (0, x)) +
        ∫ p in Ω, (ηm m (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          convexTrafficEntropyFlux vExt (ηm m) (ρ p.1 p.2) *
            deriv (fun y ↦ φ (p.1, y)) p.2) := fun m ↦ by
      have hc := hconv (ηm m) (contDiff_smoothKruzkovEntropy (by positivity) k)
        (fun s _ ↦ deriv_deriv_smoothKruzkovEntropy_nonneg (by positivity) k s) φ hφ hsupp hφ_nn
      have hcongr_m : (fun p : ℝ × ℝ ↦ ηm m (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          convexTrafficEntropyFlux v (ηm m) (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)
          =ᵐ[volume.restrict Ω] fun p ↦ ηm m (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
            convexTrafficEntropyFlux vExt (ηm m) (ρ p.1 p.2) *
              deriv (fun y ↦ φ (p.1, y)) p.2 :=
        hρ_range.mono fun p hp ↦ by
          dsimp only
          rw [convexTrafficEntropyFlux_extTrafficVelocity_eq_on_Icc hv (ηm m) hp]
      rwa [← integral_congr_ae hcongr_m]
    have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
      rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
        funext (deriv_fst_eq_fderiv hφ)]; fun_prop
    have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
      rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
        funext (deriv_snd_eq_fderiv hφ)]; fun_prop
    have hφ0_cs : HasCompactSupport (fun x : ℝ ↦ φ (0, x)) :=
      HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd)
        fun x hx ↦ ⟨(0, x), subset_tsupport φ fun h0 ↦ hx (by simp [h0]), rfl⟩
    have hdt_cs : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) :=
      HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp ↦
        Classical.byContradiction fun hnp ↦ hp (by
          change deriv (fun s ↦ φ (s, p.2)) p.1 = 0
          rw [deriv_fst_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp)
    have hdx_cs : HasCompactSupport (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) :=
      HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun p hp ↦
        Classical.byContradiction fun hnp ↦ hp (by
          change deriv (fun y ↦ φ (p.1, y)) p.2 = 0
          rw [deriv_snd_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp)
    have hi_φ0 : Integrable (fun x : ℝ ↦ φ (0, x)) volume :=
      (hφ.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        hφ0_cs
    have hi_dt : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) Ω volume :=
      (hdt_c.integrable_of_hasCompactSupport hdt_cs).integrableOn
    have hi_dx : IntegrableOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) Ω volume :=
      (hdx_c.integrable_of_hasCompactSupport hdx_cs).integrableOn
    let Cη : ℝ := ρJam + |k| + 1
    have hCη_nn : 0 ≤ Cη := by dsimp only [Cη]; positivity
    have hlim0 : Tendsto (fun m : ℕ ↦ ∫ x : ℝ, ηm m (ρ₀ x) * φ (0, x)) atTop
        (𝓝 (∫ x : ℝ, |ρ₀ x - k| * φ (0, x))) := by
      refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ Cη * ‖φ (0, x)‖)
        (fun m ↦
          (((contDiff_smoothKruzkovEntropy (by positivity) k).continuous.comp_aestronglyMeasurable
            hρ₀_meas).mul
            (hφ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
        (hi_φ0.norm.const_mul Cη) (fun m ↦ hρ₀_range.mono fun x hx ↦ ?_)
        (Filter.Eventually.of_forall fun x ↦
          (tendsto_smoothKruzkovEntropy k (ρ₀ x)).mul tendsto_const_nhds)
      rw [norm_mul]
      have hδ1 : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hb : ‖ηm m (ρ₀ x)‖ ≤ Cη := by
        rw [Real.norm_eq_abs]
        have h1 := abs_smoothKruzkovEntropy_le (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹) k (ρ₀ x)
        have h2 : |ρ₀ x - k| ≤ ρJam + |k| :=
          (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hx.1]; exact hx.2) le_rfl)
        dsimp only [Cη]; linarith
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    obtain ⟨MdF, hMdF⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hF_cd.continuous_deriv le_rfl).continuousOn (s := Set.Icc 0 ρJam)
    let Cψ : ℝ := ρJam * max MdF 0
    have hCψ_nn : 0 ≤ Cψ := mul_nonneg hρJam.le (le_max_right MdF 0)
    have hψm_cont : ∀ m : ℕ, Continuous (convexTrafficEntropyFlux vExt (ηm m)) := fun m ↦ by
      have hηm_cd : ContDiff ℝ 2 (ηm m) := contDiff_smoothKruzkovEntropy (by positivity) k
      have hηm1 : ContDiff ℝ 1 (ηm m) := hηm_cd.of_le (by norm_num)
      have hWm : Continuous (convexAuxPotentialW vExt (ηm m)) := by
        have hd : ∀ s : ℝ, HasDerivAt (convexAuxPotentialW vExt (ηm m))
            (convexLegendreDefect (ηm m) s * deriv vExt s) s := fun s ↦ by
          have hc : Continuous (fun r : ℝ ↦ convexLegendreDefect (ηm m) r * deriv vExt r) :=
            ((continuous_id.mul (hηm1.continuous_deriv le_rfl)).sub hηm1.continuous).mul
              (hvExt_cd.continuous_deriv le_rfl)
          rw [convexAuxPotentialW_def]
          exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
            (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt
        exact Differentiable.continuous fun s ↦ (hd s).differentiableAt
      rw [show convexTrafficEntropyFlux vExt (ηm m) =
          fun r ↦ vExt r * ηm m r - vExt 0 * ηm m 0 + convexAuxPotentialW vExt (ηm m) r from
        funext (convexTrafficEntropyFlux_eq hvExt_cd hηm_cd)]
      exact ((hvExt_cd.continuous.mul hηm1.continuous).sub continuous_const).add hWm
    have hlimD : Tendsto (fun m : ℕ ↦ ∫ p in Ω,
        (ηm m (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          convexTrafficEntropyFlux vExt (ηm m) (ρ p.1 p.2) *
            deriv (fun y ↦ φ (p.1, y)) p.2)) atTop
        (𝓝 (∫ p in Ω, (|ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          (kruzkovFlux (trafficFlux vExt) k (ρ p.1 p.2) -
            kruzkovFlux (trafficFlux vExt) k 0) * deriv (fun y ↦ φ (p.1, y)) p.2))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun p : ℝ × ℝ ↦ Cη * ‖deriv (fun s ↦ φ (s, p.2)) p.1‖ +
          Cψ * ‖deriv (fun y ↦ φ (p.1, y)) p.2‖)
        (fun m ↦
          (((contDiff_smoothKruzkovEntropy (by positivity) k).continuous.comp_aestronglyMeasurable
            hρ_loc.aestronglyMeasurable).mul hdt_c.aestronglyMeasurable).add
            (((hψm_cont m).comp_aestronglyMeasurable hρ_loc.aestronglyMeasurable).mul
              hdx_c.aestronglyMeasurable))
        ((hi_dt.norm.const_mul Cη).add (hi_dx.norm.const_mul Cψ)) ?_ ?_
      · refine fun m ↦ hρ_range.mono fun p hp ↦ ?_
        have hδ1 : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hb1 : ‖ηm m (ρ p.1 p.2)‖ ≤ Cη := by
          rw [Real.norm_eq_abs]
          have h1 := abs_smoothKruzkovEntropy_le (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹) k
            (ρ p.1 p.2)
          have h2 : |ρ p.1 p.2 - k| ≤ ρJam + |k| :=
            (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hp.1]; exact hp.2) le_rfl)
          dsimp only [Cη]; linarith
        have hb2 : ‖convexTrafficEntropyFlux vExt (ηm m) (ρ p.1 p.2)‖ ≤ Cψ := by
          rw [convexTrafficEntropyFlux_apply, intervalIntegral.integral_of_le hp.1]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hint_s : IntegrableOn
              (fun s ↦ deriv (ηm m) s * (vExt s + s * deriv vExt s))
              (Set.Ioc 0 (ρ p.1 p.2)) volume := by
            have hc : Continuous (fun s ↦ deriv (ηm m) s * (vExt s + s * deriv vExt s)) :=
              (((contDiff_smoothKruzkovEntropy (by positivity) k).of_le
                (by norm_num)).continuous_deriv le_rfl).mul
                (hvExt_cd.continuous.add (continuous_id.mul (hvExt_cd.continuous_deriv le_rfl)))
            exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
          calc ∫ s in Set.Ioc 0 (ρ p.1 p.2),
                ‖deriv (ηm m) s * (vExt s + s * deriv vExt s)‖
              ≤ ∫ _ in Set.Ioc 0 (ρ p.1 p.2), max MdF 0 := by
                refine setIntegral_mono_on hint_s.norm
                  (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
                  measurableSet_Ioc fun s hs ↦ ?_
                rw [norm_mul, Real.norm_eq_abs (deriv (ηm m) s),
                  ← deriv_trafficFlux (hvExt_cd.differentiable one_ne_zero s)]
                have hs_Icc : s ∈ Set.Icc 0 ρJam := ⟨hs.1.le, hs.2.trans hp.2⟩
                exact (mul_le_mul (abs_deriv_smoothKruzkovEntropy_le_one (by positivity) k s)
                  ((hMdF s hs_Icc).trans (le_max_left MdF 0)) (norm_nonneg _) zero_le_one).trans_eq
                  (one_mul _)
            _ = ρ p.1 p.2 * max MdF 0 := by
                rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                  ENNReal.toReal_ofReal hp.1, smul_eq_mul]
            _ ≤ Cψ := mul_le_mul_of_nonneg_right hp.2 (le_max_right MdF 0)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hb2 (norm_nonneg _)
      · filter_upwards [hρ_range] with p hp
        exact ((tendsto_smoothKruzkovEntropy k (ρ p.1 p.2)).mul tendsto_const_nhds).add
          ((tendsto_convexTrafficEntropyFlux_smoothKruzkov hvExt_cd k hp.1).mul tendsto_const_nhds)
    have hshift_eq : (∫ p in Ω, (|ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          (kruzkovFlux (trafficFlux vExt) k (ρ p.1 p.2) -
            kruzkovFlux (trafficFlux vExt) k 0) * deriv (fun y ↦ φ (p.1, y)) p.2)) =
        ∫ p in Ω, (|ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux (trafficFlux vExt) k (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) := by
      have hi1 : IntegrableOn (fun p : ℝ × ℝ ↦ |ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          kruzkovFlux (trafficFlux vExt) k (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) Ω
          volume := by
        obtain ⟨MF, hMF⟩ := isCompact_Icc.exists_bound_of_continuousOn
          hF_cd.continuous.continuousOn (s := Set.Icc 0 ρJam)
        have hi_a : IntegrableOn
            (fun p : ℝ × ℝ ↦ |ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1) Ω volume := by
          refine (hi_dt.norm.const_mul (ρJam + |k|)).mono'
            ((continuous_abs.comp_aestronglyMeasurable
              (hρ_loc.aestronglyMeasurable.sub aestronglyMeasurable_const)).mul
              hdt_c.aestronglyMeasurable) ?_
          filter_upwards [hρ_range] with p hp
          rw [norm_mul, Real.norm_eq_abs, abs_abs]
          have h2 : |ρ p.1 p.2 - k| ≤ ρJam + |k| :=
            (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hp.1]; exact hp.2) le_rfl)
          exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        have hi_b : IntegrableOn (fun p : ℝ × ℝ ↦
            kruzkovFlux (trafficFlux vExt) k (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) Ω
            volume := by
          refine (hi_dx.norm.const_mul (max MF 0 + |trafficFlux vExt k|)).mono'
            (((continuous_kruzkovFlux hF_cd.continuous k).comp_aestronglyMeasurable
              hρ_loc.aestronglyMeasurable).mul hdx_c.aestronglyMeasurable) ?_
          filter_upwards [hρ_range] with p hp
          rw [norm_mul, Real.norm_eq_abs]
          have hk_bd : |kruzkovFlux (trafficFlux vExt) k (ρ p.1 p.2)| ≤
              max MF 0 + |trafficFlux vExt k| := by
            have habs : |kruzkovFlux (trafficFlux vExt) k (ρ p.1 p.2)| =
                |trafficFlux vExt (ρ p.1 p.2) - trafficFlux vExt k| := by
              rw [kruzkovFlux_apply]; split_ifs <;> simp [abs_sub_comm]
            have hfp : |trafficFlux vExt (ρ p.1 p.2)| ≤ MF := by
              simpa only [Real.norm_eq_abs] using hMF _ hp
            rw [habs]
            exact (abs_sub _ _).trans (add_le_add (hfp.trans (le_max_left MF 0)) le_rfl)
          exact mul_le_mul_of_nonneg_right hk_bd (norm_nonneg _)
        exact hi_a.add hi_b
      have hi2 : IntegrableOn (fun p : ℝ × ℝ ↦
          kruzkovFlux (trafficFlux vExt) k 0 * deriv (fun y ↦ φ (p.1, y)) p.2) Ω volume :=
        hi_dx.const_mul _
      have hrew : (fun p : ℝ × ℝ ↦ |ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          (kruzkovFlux (trafficFlux vExt) k (ρ p.1 p.2) -
            kruzkovFlux (trafficFlux vExt) k 0) * deriv (fun y ↦ φ (p.1, y)) p.2) =
          fun p ↦ (|ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            kruzkovFlux (trafficFlux vExt) k (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) -
            kruzkovFlux (trafficFlux vExt) k 0 * deriv (fun y ↦ φ (p.1, y)) p.2 :=
        funext fun _ ↦ by ring
      rw [hrew, integral_sub hi1 hi2, integral_const_mul, integral_Ioi_prod_deriv_snd_zero hφ hsupp,
        mul_zero, sub_zero]
    have hfinal := ge_of_tendsto (hlim0.add hlimD) (Filter.Eventually.of_forall hstep)
    rwa [hshift_eq] at hfinal
  have hflux_eq : ∀ s ∈ Set.Icc 0 ρJam, trafficFlux vExt s = trafficFlux v s := fun s hs ↦ by
    rw [trafficFlux_apply, trafficFlux_apply]
    dsimp only [vExt]
    rw [extTrafficVelocity_eq_on_Icc hs]
  exact (isEntropyAdmissibleWeakSolution1D_congr_on_Icc hflux_eq hρ_range).mp hadm_ext

/-- **Main Theorem (Kružkov Entropy Admissibility of the Nonlocal-to-Local Limit)**:
for any admissible velocity `v` (`IsAdmissibleTrafficVelocity ρJam δStar v`), any sequence of
nonlocal traffic solutions `ρSeq n` with `ε n → 0⁺` taking values in `[0, ρJam]` and satisfying
uniform spatial total variation bounds `(TV)`, any locally integrable limit `ρ` of `ρSeq n` in
$L^1_{\mathrm{loc}}((0, +\infty) \times \mathbb{R})$ is a boundary-inclusive Kružkov
entropy-admissible weak solution of `∂ₜ ρ + ∂ₓ(ρ * v(ρ)) = 0` with initial datum `ρ₀`. -/
theorem nonlocalTraffic_limit_isEntropyAdmissibleWeakSolution1D {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v)
    {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0))
    {ρ₀ : ℝ → ℝ} (hρ₀_meas : AEStronglyMeasurable ρ₀ volume)
    (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    {ρSeq : ℕ → ℝ → ℝ → ℝ}
    (hsol : ∀ n, IsNonlocalTrafficSolution (ε n) v ρ₀ (ρSeq n))
    (hρSeq_range : ∀ n, ∀ t ≥ 0, ∀ᵐ x ∂volume, ρSeq n t x ∈ Set.Icc 0 ρJam)
    {M : ℝ} (hM : 0 ≤ M)
    (h_bv : ∀ n, ∀ t > 0, eVariationOn (ρSeq n t) Set.univ ≤ ENNReal.ofReal M)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_loc : LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume)
    (hl1 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      Tendsto (fun n ↦ ∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0)) :
    IsEntropyAdmissibleWeakSolution1D (trafficFlux v) ρ₀ ρ := by
  have hρ_range := ae_mem_Icc_of_tendsto_l1_loc
    (fun n ↦ (hsol n).locallyIntegrableOn.aestronglyMeasurable)
    (fun n ↦ (hsol n).ae_mem_Icc_uncurry fun t ht ↦ hρSeq_range n t ht.le) hρ_loc hl1
  exact isEntropyAdmissibleWeakSolution1D_of_convex_limit hv hρ₀_meas hρ₀_range hρ_loc hρ_range
    fun η hη hη'' φ hφ hsupp hφ_nn ↦
      nonlocalTraffic_limit_convex_entropy_ineq hv hε_lim hρ₀_meas hρ₀_range hsol hρSeq_range
        hM h_bv hρ_loc hl1 hη hη'' hφ hsupp hφ_nn

/-- **Weak Cauchy Conservation of the Nonlocal-to-Local Limit**: under the hypotheses of
`nonlocalTraffic_limit_isEntropyAdmissibleWeakSolution1D`, the limit `ρ` satisfies the
distributional weak Cauchy conservation law `IsWeakCauchySolution1D (trafficFlux v) ρ₀ ρ`. -/
theorem nonlocalTraffic_limit_isWeakCauchySolution1D {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v)
    {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0))
    {ρ₀ : ℝ → ℝ} (hρ₀_meas : AEStronglyMeasurable ρ₀ volume)
    (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    {ρSeq : ℕ → ℝ → ℝ → ℝ}
    (hsol : ∀ n, IsNonlocalTrafficSolution (ε n) v ρ₀ (ρSeq n))
    (hρSeq_range : ∀ n, ∀ t ≥ 0, ∀ᵐ x ∂volume, ρSeq n t x ∈ Set.Icc 0 ρJam)
    {M : ℝ} (hM : 0 ≤ M)
    (h_bv : ∀ n, ∀ t > 0, eVariationOn (ρSeq n t) Set.univ ≤ ENNReal.ofReal M)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_loc : LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume)
    (hl1 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      Tendsto (fun n ↦ ∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0)) :
    IsWeakCauchySolution1D (trafficFlux v) ρ₀ ρ := by
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hρ_range := ae_mem_Icc_of_tendsto_l1_loc
    (fun n ↦ (hsol n).locallyIntegrableOn.aestronglyMeasurable)
    (fun n ↦ (hsol n).ae_mem_Icc_uncurry fun t ht ↦ hρSeq_range n t ht.le) hρ_loc hl1
  have hadm := nonlocalTraffic_limit_isEntropyAdmissibleWeakSolution1D hv hε_lim hρ₀_meas
    hρ₀_range hsol hρSeq_range hM h_bv hρ_loc hl1
  have hflux_eq : ∀ s ∈ Set.Icc 0 ρJam,
      trafficFlux v s = trafficFlux (extTrafficVelocity ρJam v) s := fun s hs ↦ by
    rw [trafficFlux_apply, trafficFlux_apply, extTrafficVelocity_eq_on_Icc hs]
  have hadm_ext : IsEntropyAdmissibleWeakSolution1D
      (trafficFlux (extTrafficVelocity ρJam v)) ρ₀ ρ :=
    (isEntropyAdmissibleWeakSolution1D_congr_on_Icc hflux_eq hρ_range).mp hadm
  have hρ₀_mem : MemLp ρ₀ ∞ volume := memLp_top_of_bound hρ₀_meas ρJam
    (hρ₀_range.mono fun _ hx ↦ by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  have hweak_ext := hadm_ext.isWeakCauchySolution1D
    (contDiff_trafficFlux_of_contDiff (contDiff_extTrafficVelocity hv)).continuous hρ₀_mem
  rw [isWeakCauchySolution1D_iff]
  refine ⟨hadm.locallyIntegrableOn, hadm.locallyIntegrableOn_flux, fun φ hφ hsupp ↦ ?_⟩
  have hD_eq : (∫ p in Ω, (ρ p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
      trafficFlux v (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2)) =
      ∫ p in Ω, (ρ p.1 p.2 * deriv (fun s ↦ φ (s, p.2)) p.1 +
        trafficFlux (extTrafficVelocity ρJam v) (ρ p.1 p.2) *
          deriv (fun y ↦ φ (p.1, y)) p.2) :=
    integral_congr_ae (hρ_range.mono fun p hp ↦ by dsimp only; rw [hflux_eq _ hp])
  rw [hD_eq]
  exact hweak_ext.weak_eq hφ hsupp

/-- **Full Paper Main Theorem (Bressan–Shen 2020, Section 1)**:
let `v` satisfy `(A1)` (`IsAdmissibleTrafficVelocity ρJam δStar v`), let `ρSeq n` be a sequence
of nonlocal traffic solutions with `ε n → 0⁺` valued in `[0, ρJam]` and satisfying the uniform
BV bound `(TV)`, and assume `ρSeq n → ρ` in $L^1_{\mathrm{loc}}((0, +\infty) \times \mathbb{R})$.
Then:
1. `ρ(t, x) ∈ [0, ρJam]` almost everywhere on `(0, +∞) × ℝ`,
2. `ρ` is a boundary-inclusive Kružkov entropy-admissible weak solution of
   `∂ₜ ρ + ∂ₓ(ρ * v(ρ)) = 0` with initial datum `ρ₀`,
3. `ρ` is a weak Cauchy solution of `∂ₜ ρ + ∂ₓ(ρ * v(ρ)) = 0` with initial datum `ρ₀`,
4. `ρ` agrees almost everywhere on `(0, +∞) × ℝ` with any other `[0, ρJam]`-valued
   entropy-admissible weak solution for `(trafficFlux v, ρ₀)`, and
5. `ρ` agrees almost everywhere on `(0, +∞) × ℝ` with the unique global 1D Kružkov entropy
   solution `u` constructed for `(trafficFlux (extTrafficVelocity ρJam v), ρ₀)`. -/
theorem nonlocalTraffic_limit_entropy_admissible_and_unique {ρJam δStar : ℝ} {v : ℝ → ℝ}
    (hv : IsAdmissibleTrafficVelocity ρJam δStar v)
    {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0))
    {ρ₀ : ℝ → ℝ} (hρ₀_meas : AEStronglyMeasurable ρ₀ volume)
    (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    {ρSeq : ℕ → ℝ → ℝ → ℝ}
    (hsol : ∀ n, IsNonlocalTrafficSolution (ε n) v ρ₀ (ρSeq n))
    (hρSeq_range : ∀ n, ∀ t ≥ 0, ∀ᵐ x ∂volume, ρSeq n t x ∈ Set.Icc 0 ρJam)
    {M : ℝ} (hM : 0 ≤ M)
    (h_bv : ∀ n, ∀ t > 0, eVariationOn (ρSeq n t) Set.univ ≤ ENNReal.ofReal M)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_loc : LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume)
    (hl1 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      Tendsto (fun n ↦ ∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0)) :
    (∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), ρ p.1 p.2 ∈ Set.Icc 0 ρJam) ∧
      IsEntropyAdmissibleWeakSolution1D (trafficFlux v) ρ₀ ρ ∧
      IsWeakCauchySolution1D (trafficFlux v) ρ₀ ρ ∧
      (∀ ρ' : ℝ → ℝ → ℝ,
        (∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
          ρ' p.1 p.2 ∈ Set.Icc 0 ρJam) →
        IsEntropyAdmissibleWeakSolution1D (trafficFlux v) ρ₀ ρ' →
        Function.uncurry ρ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)]
          Function.uncurry ρ') ∧
      ∃ u : ℝ → ℝ → ℝ,
        IsKruzkovEntropySolution1D (trafficFlux (extTrafficVelocity ρJam v)) ρ₀ u ∧
        Function.uncurry ρ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)]
          Function.uncurry u := by
  have hρ_range := ae_mem_Icc_of_tendsto_l1_loc
    (fun n ↦ (hsol n).locallyIntegrableOn.aestronglyMeasurable)
    (fun n ↦ (hsol n).ae_mem_Icc_uncurry fun t ht ↦ hρSeq_range n t ht.le) hρ_loc hl1
  have hadm := nonlocalTraffic_limit_isEntropyAdmissibleWeakSolution1D hv hε_lim hρ₀_meas
    hρ₀_range hsol hρSeq_range hM h_bv hρ_loc hl1
  have hweak := nonlocalTraffic_limit_isWeakCauchySolution1D hv hε_lim hρ₀_meas hρ₀_range hsol
    hρSeq_range hM h_bv hρ_loc hl1
  have hρ₀_mem : MemLp ρ₀ ∞ volume := memLp_top_of_bound hρ₀_meas ρJam
    (hρ₀_range.mono fun _ hx ↦ by rw [Real.norm_of_nonneg hx.1]; exact hx.2)
  obtain ⟨u, hu_kruz, _, hu_prod, hu_adm, _⟩ :=
    exists_unique_traffic_entropy_solution hv hρ₀_meas hρ₀_range
  refine ⟨hρ_range, hadm, hweak, fun ρ' hρ'_range hρ'_adm ↦ ?_, u, hu_kruz, ?_⟩
  · exact traffic_entropy_solution_unique_ae hv hρ₀_mem hρ_range hρ'_range hadm hρ'_adm
  · exact traffic_entropy_solution_unique_ae hv hρ₀_mem hρ_range hu_prod hadm hu_adm

/-- Companion formulation of `nonlocalTraffic_limit_entropy_admissible_and_unique` assuming only
space-time `AEStronglyMeasurable` regularity on `ρ` and $L^1_{\mathrm{loc}}$ convergence
measured in `eLpNorm (·) 1 (volume.restrict K)`. -/
theorem nonlocalTraffic_limit_entropy_admissible_and_unique_of_eLpNorm {ρJam δStar : ℝ}
    {v : ℝ → ℝ} (hv : IsAdmissibleTrafficVelocity ρJam δStar v)
    {ε : ℕ → ℝ} (hε_lim : Tendsto ε atTop (𝓝 0))
    {ρ₀ : ℝ → ℝ} (hρ₀_meas : AEStronglyMeasurable ρ₀ volume)
    (hρ₀_range : ∀ᵐ x ∂volume, ρ₀ x ∈ Set.Icc 0 ρJam)
    {ρSeq : ℕ → ℝ → ℝ → ℝ}
    (hsol : ∀ n, IsNonlocalTrafficSolution (ε n) v ρ₀ (ρSeq n))
    (hρSeq_range : ∀ n, ∀ t ≥ 0, ∀ᵐ x ∂volume, ρSeq n t x ∈ Set.Icc 0 ρJam)
    {M : ℝ} (hM : 0 ≤ M)
    (h_bv : ∀ n, ∀ t > 0, eVariationOn (ρSeq n t) Set.univ ≤ ENNReal.ofReal M)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_meas : AEStronglyMeasurable (Function.uncurry ρ)
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hl1_eLp : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      Tendsto (fun n ↦ eLpNorm (fun p : ℝ × ℝ ↦ ρSeq n p.1 p.2 - ρ p.1 p.2) 1
        (volume.restrict K)) atTop (𝓝 0)) :
    (∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), ρ p.1 p.2 ∈ Set.Icc 0 ρJam) ∧
      IsEntropyAdmissibleWeakSolution1D (trafficFlux v) ρ₀ ρ ∧
      IsWeakCauchySolution1D (trafficFlux v) ρ₀ ρ ∧
      (∀ ρ' : ℝ → ℝ → ℝ,
        (∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
          ρ' p.1 p.2 ∈ Set.Icc 0 ρJam) →
        IsEntropyAdmissibleWeakSolution1D (trafficFlux v) ρ₀ ρ' →
        Function.uncurry ρ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)]
          Function.uncurry ρ') ∧
      ∃ u : ℝ → ℝ → ℝ,
        IsKruzkovEntropySolution1D (trafficFlux (extTrafficVelocity ρJam v)) ρ₀ u ∧
        Function.uncurry ρ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)]
          Function.uncurry u := by
  obtain ⟨hρ_loc, hl1⟩ := locallyIntegrableOn_and_integral_l1_of_eLpNorm
    (fun n ↦ (hsol n).locallyIntegrableOn.aestronglyMeasurable)
    (fun n ↦ (hsol n).ae_mem_Icc_uncurry fun t ht ↦ hρSeq_range n t ht.le)
    hρ_meas hl1_eLp
  exact nonlocalTraffic_limit_entropy_admissible_and_unique hv hε_lim hρ₀_meas hρ₀_range hsol
    hρSeq_range hM h_bv hρ_loc hl1

/-- **Joint Intended-Domain Non-Vacuity Witness**: instantiates every hypothesis of
`nonlocalTraffic_limit_entropy_admissible_and_unique` simultaneously on the strictly non-affine
velocity `quadTrafficVelocity` (`deriv (deriv quadTrafficVelocity) 0 ≠ 0`) and the discontinuous
BV stationary queue `redLightQueueDensity` (`redLightQueueDensity (-1) ≠ redLightQueueDensity 1`,
`eVariationOn = 1`), yielding entropy admissibility, weak Cauchy conservation, and uniqueness of
the stationary queue for the local conservation law. -/
theorem nonlocalTraffic_limit_witness_quadRedLightQueue :
    IsEntropyAdmissibleWeakSolution1D (trafficFlux quadTrafficVelocity)
        redLightQueueDensity (fun _ ↦ redLightQueueDensity) ∧
      IsWeakCauchySolution1D (trafficFlux quadTrafficVelocity)
        redLightQueueDensity (fun _ ↦ redLightQueueDensity) ∧
      (∀ ρ' : ℝ → ℝ → ℝ,
        (∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
          ρ' p.1 p.2 ∈ Set.Icc (0 : ℝ) 1) →
        IsEntropyAdmissibleWeakSolution1D (trafficFlux quadTrafficVelocity)
          redLightQueueDensity ρ' →
        Function.uncurry (fun _ : ℝ ↦ redLightQueueDensity)
          =ᵐ[volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)] Function.uncurry ρ') := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  let ρ : ℝ → ℝ → ℝ := fun _ ↦ redLightQueueDensity
  have hρ_mem : MemLp (Function.uncurry ρ) ∞ volume := by
    refine memLp_top_of_bound
      (measurable_redLightQueueDensity.comp measurable_snd).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hm := redLightQueueDensity_mem_Icc p.2
    rw [Function.uncurry_apply_pair, Real.norm_of_nonneg hm.1]; exact hm.2
  have hres := nonlocalTraffic_limit_entropy_admissible_and_unique
    isAdmissibleTrafficVelocity_quadTrafficVelocity hε_lim
    measurable_redLightQueueDensity.aestronglyMeasurable
    (Filter.Eventually.of_forall redLightQueueDensity_mem_Icc)
    (fun n ↦ isNonlocalTrafficSolution_redLightQueue (by dsimp only [ε]; positivity))
    (fun _ _ _ ↦ Filter.Eventually.of_forall redLightQueueDensity_mem_Icc)
    zero_le_one
    (fun _ _ _ ↦ by rw [eVariationOn_redLightQueueDensity, ENNReal.ofReal_one])
    ((hρ_mem.locallyIntegrable le_top).locallyIntegrableOn _)
    (fun _ _ _ ↦ by simp only [ρ, sub_self, abs_zero, integral_zero, tendsto_const_nhds])
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.1⟩

end MainTheorem

end Papers.arxiv_2011_05430
