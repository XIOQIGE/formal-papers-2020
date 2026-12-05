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

public import Papers.arxiv_2011_05430.EntropyBalance

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Local Limit Passage for Convex and Quadratic Entropies

Establishes the $\varepsilon_n \to 0^+$ limit passage for the nonlocal traffic flow Cauchy problem
$$\partial_t \rho + \partial_x\bigl(\rho \, v(q_\varepsilon)\bigr) = 0, \qquad
  q_\varepsilon(t, x) = \int_x^{+\infty} \varepsilon^{-1} e^{(x - y)/\varepsilon} \rho(t, y)\,dy$$
under the admissibility assumptions `(A1)` and uniform spatial total variation bounds `(TV)` in
`Papers.«arxiv-2011.05430»`:

1. **Extension equivalence and limit range**: lifts `IsNonlocalTrafficSolution` on `[0, ρJam]`
   between `v` and its global $C^1$ Lipschitz extension `extTrafficVelocity ρJam v`, and deduces
   `ρ(t, x) ∈ [0, ρJam]` almost everywhere on `(0, +∞) × ℝ` from $L^1_{\mathrm{loc}}$ convergence.
2. **Step 3 ($\varepsilon_n \to 0^+$ limit passage)**: passes to the $L^1_{\mathrm{loc}}$ limit in
   `nonlocalTraffic_convex_entropy_ineq` and `nonlocalTraffic_quadratic_entropy_ineq`, using
   `tendsto_nonlocalTrafficAvg_spacetime_l1_loc` to drive the nonlocal remainders to zero.

## Main declarations

* `isNonlocalTrafficSolution_extTrafficVelocity_iff`: equivalence of nonlocal traffic solutions
  for `extTrafficVelocity ρJam v` and `v` when `ρ` takes values in `[0, ρJam]`.
* `ae_mem_Icc_of_tendsto_l1_loc`: preservation of almost-everywhere `[a, b]` range bounds under
  $L^1_{\mathrm{loc}}((0, +\infty) \times \mathbb{R})$ convergence.
* `nonlocalTraffic_limit_convex_entropy_ineq`: boundary-inclusive distributional entropy inequality
  for the $L^1_{\mathrm{loc}}$ limit `ρ` across every $C^2$ convex entropy `η`.
* `nonlocalTraffic_limit_quadratic_entropy_ineq`,
  `nonlocalTraffic_limit_quadratic_entropy_ineq_interior`: boundary-inclusive and interior Step 3
  quadratic entropy inequalities for `η(ρ) = ρ² / 2`.

## Source correspondence

* Source paper: `main.tex` (arXiv:2011.05430v1).
* Section 1 (`\label{1}`, `\label{2}`, `\label{id}`, `\label{TV}`):
  `isNonlocalTrafficSolution_extTrafficVelocity_iff`, `ae_mem_Icc_of_tendsto_l1_loc`.
* Section 2 Step 3 (`\label{eep}`, `\label{J34}`):
  `nonlocalTraffic_limit_quadratic_entropy_ineq`,
  `nonlocalTraffic_limit_quadratic_entropy_ineq_interior`,
  `nonlocalTraffic_limit_convex_entropy_ineq`.

## Formalization notes

* Section 2 (Steps 1 and 3) cites De Lellis--Otto--Westdickenberg (2004) and Panov (1994) for
  single-entropy uniqueness, which requires convex or concave flux (`Counterexamples.lean`).
  Extending Step 3 to all $C^2$ convex entropies (`nonlocalTraffic_limit_convex_entropy_ineq`)
  prepares the smooth Kružkov approximation in `MainTheorem.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_05430

open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

/-! ### Section 1: Velocity-Extension Solution Equivalence and $L^1_{\mathrm{loc}}$ Limit Range -/

section RangeAndEquivalence

/-- Range-restricted equivalence between `IsNonlocalTrafficSolution ε (extTrafficVelocity ρJam v)`
and `IsNonlocalTrafficSolution ε v` whenever `ρ t x ∈ [0, ρJam]` almost everywhere for each
`t ≥ 0`. -/
theorem isNonlocalTrafficSolution_extTrafficVelocity_iff {ε ρJam : ℝ}
    {v ρ₀ : ℝ → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hρ_range : ∀ t ≥ 0, ∀ᵐ x ∂volume, ρ t x ∈ Set.Icc 0 ρJam) :
    IsNonlocalTrafficSolution ε (extTrafficVelocity ρJam v) ρ₀ ρ ↔
      IsNonlocalTrafficSolution ε v ρ₀ ρ := by
  rw [isNonlocalTrafficSolution_iff, isNonlocalTrafficSolution_iff]
  refine and_congr_right fun hε ↦ and_congr_right fun _ ↦ and_congr_right fun hloc ↦ ?_
  have hcongr : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      extTrafficVelocity ρJam v (nonlocalTrafficAvg ε (ρ p.1) p.2) =
        v (nonlocalTrafficAvg ε (ρ p.1) p.2) := fun p hp ↦
    extTrafficVelocity_eq_on_Icc
      (nonlocalTrafficAvg_mem_Icc hε (hloc p.1 hp.1.out.le).aestronglyMeasurable
        (hρ_range p.1 hp.1.out.le) p.2)
  have hΩ_meas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioi.prod MeasurableSet.univ
  refine forall_congr' fun φ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  refine iff_of_eq (congrArg (fun z ↦ (∫ x : ℝ, ρ₀ x * φ (0, x)) + z = 0)
    (setIntegral_congr_fun hΩ_meas fun p hp ↦ ?_))
  rw [hcongr p hp]

/-- Any locally integrable space-time limit `ρ` on `(0, +∞) × ℝ` of measurable `[a, b]`-valued
profiles `ρSeq n` in $L^1_{\mathrm{loc}}((0, +\infty) \times ℝ)$ takes values in `[a, b]` almost
everywhere on `(0, +∞) × ℝ`. -/
theorem ae_mem_Icc_of_tendsto_l1_loc {a b : ℝ} {ρSeq : ℕ → ℝ → ℝ → ℝ}
    (hρSeq_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (ρSeq n))
      (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hρSeq_range : ∀ n, ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ),
      ρSeq n p.1 p.2 ∈ Set.Icc a b)
    {ρ : ℝ → ℝ → ℝ}
    (hρ_loc : LocallyIntegrableOn (Function.uncurry ρ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) volume)
    (hl1 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      Tendsto (fun n ↦ ∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0)) :
    ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), ρ p.1 p.2 ∈ Set.Icc a b := by
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let K : ℕ → Set (ℝ × ℝ) := fun m ↦
    Set.Icc (((m : ℝ) + 1)⁻¹) ((m : ℝ) + 1) ×ˢ Set.Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)
  have hK_mem : ∀ m : ℕ,
      ∀ᵐ p ∂volume.restrict (K m), ρ p.1 p.2 ∈ Set.Icc a b := fun m ↦ by
    have hKm_comp : IsCompact (K m) := isCompact_Icc.prod isCompact_Icc
    have hKm_sub : K m ⊆ Ω := fun p hp ↦
      ⟨lt_of_lt_of_le (by positivity) hp.1.1, trivial⟩
    have : IsFiniteMeasure (volume.restrict (K m)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hKm_comp.measure_lt_top⟩
    have hi_seq : ∀ n : ℕ, IntegrableOn (Function.uncurry (ρSeq n)) (K m) volume := fun n ↦ by
      refine (integrableOn_const (C := max |a| |b|) hKm_comp.measure_lt_top.ne).mono'
        ((hρSeq_meas n).mono_set hKm_sub) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hKm_sub (hρSeq_range n)] with p hp
      rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
      exact abs_le.mpr
        ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hp.1],
         by linarith [le_abs_self b, le_max_right |a| |b|, hp.2]⟩
    have hi_ρ : IntegrableOn (Function.uncurry ρ) (K m) volume :=
      hρ_loc.integrableOn_compact_subset hKm_sub hKm_comp
    have heLp : Tendsto (fun n ↦ eLpNorm
        (fun p : ℝ × ℝ ↦ Function.uncurry (ρSeq n) p - Function.uncurry ρ p) 1
        (volume.restrict (K m))) atTop (𝓝 0) := by
      have hconv : Tendsto
          (fun n ↦ ENNReal.ofReal (∫ p in K m, |ρSeq n p.1 p.2 - ρ p.1 p.2|))
          atTop (𝓝 (ENNReal.ofReal 0)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hl1 (K m) hKm_comp hKm_sub)
      rw [ENNReal.ofReal_zero] at hconv
      refine hconv.congr fun n ↦ ?_
      have hdiff_i : Integrable (fun p : ℝ × ℝ ↦ Function.uncurry (ρSeq n) p - Function.uncurry ρ p)
          (volume.restrict (K m)) := (hi_seq n).sub hi_ρ
      rw [eLpNorm_one_eq_lintegral_eNorm hdiff_i.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hdiff_i]
      congr 1
    have htim : TendstoInMeasure (volume.restrict (K m))
        (fun n ↦ Function.uncurry (ρSeq n)) atTop (Function.uncurry ρ) :=
      tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.coe_ne_top heLp
    obtain ⟨ns, _, hns_ae⟩ := htim.exists_seq_tendsto_ae
    have hseq_mem : ∀ᵐ p ∂volume.restrict (K m), ∀ k : ℕ, ρSeq (ns k) p.1 p.2 ∈ Set.Icc a b :=
      ae_all_iff.mpr fun k ↦ ae_restrict_of_ae_restrict_of_subset hKm_sub (hρSeq_range (ns k))
    filter_upwards [hns_ae, hseq_mem] with p hp_lim hp_mem
    exact isClosed_Icc.mem_of_tendsto hp_lim (Filter.Eventually.of_forall hp_mem)
  rw [ae_iff, Measure.restrict_apply' (measurableSet_Ioi.prod MeasurableSet.univ)]
  have hcover : {p : ℝ × ℝ | ¬ ρ p.1 p.2 ∈ Set.Icc a b} ∩ Ω ⊆
      ⋃ m : ℕ, ({p : ℝ × ℝ | ¬ ρ p.1 p.2 ∈ Set.Icc a b} ∩ K m) := by
    intro p ⟨hp_not, hpΩ⟩
    have hp1 : 0 < p.1 := hpΩ.1
    obtain ⟨N, hN⟩ := exists_nat_gt (max (p.1⁻¹) (max p.1 |p.2|))
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hinv_lt : ((N : ℝ) + 1)⁻¹ < p.1 := by
      rw [inv_lt_comm₀ hN1_pos hp1]
      exact (le_max_left _ _).trans_lt (hN.trans (by linarith))
    have hp1_le : p.1 ≤ (N : ℝ) + 1 :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hN.le.trans (by linarith))
    have hp2_le : |p.2| ≤ (N : ℝ) + 1 :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hN.le.trans (by linarith))
    exact Set.mem_iUnion.mpr ⟨N, hp_not, ⟨hinv_lt.le, hp1_le⟩, abs_le.mp hp2_le⟩
  refine measure_mono_null hcover (measure_iUnion_null fun m ↦ ?_)
  have hres := ae_iff.mp (hK_mem m)
  rwa [Measure.restrict_apply' (measurableSet_Icc.prod measurableSet_Icc)] at hres

end RangeAndEquivalence

/-! ### Section 2: Step 3 ($\varepsilon_n \to 0^+$) Limit Passage for Convex and Quadratic -/

section StepThreeLimitPassage

private lemma setIntegral_Ioi_prod_eq_strip {F : ℝ × ℝ → ℝ} {R : ℝ}
    (hF_supp : ∀ p : ℝ × ℝ, p ∉ Set.Icc (-R) R ×ˢ Set.Icc (-R) R → F p = 0) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, F p =
      ∫ p in Set.Ioc (0 : ℝ) R ×ˢ Set.Icc (-R) R, F p := by
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) R ×ˢ Set.Icc (-R) R
  have hS_sub : S ⊆ Ω := fun _ hp ↦ ⟨hp.1.1, trivial⟩
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Icc
  have hcongr : Set.EqOn (S.indicator F) F Ω := fun p hp ↦ by
    by_cases hpS : p ∈ S
    · exact Set.indicator_of_mem hpS F
    · rw [Set.indicator_of_notMem hpS]
      refine (hF_supp p fun hm ↦ hpS ⟨⟨hp.1, hm.1.2⟩, hm.2⟩).symm
  rw [← setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) hcongr,
    setIntegral_indicator hS_meas, Set.inter_eq_right.mpr hS_sub]

private lemma tendsto_setIntegral_Ioi_prod_of_l1_loc {F : ℕ → ℝ × ℝ → ℝ} {F_lim : ℝ × ℝ → ℝ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hF_lim_meas : AEStronglyMeasurable F_lim (volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)))
    (hF_bd : ∀ n, ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |F n p| ≤ C)
    (hF_lim_bd : ∀ᵐ p ∂volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ), |F_lim p| ≤ C)
    (hF_supp : ∀ n, ∀ p : ℝ × ℝ, p ∉ Set.Icc (-R) R ×ˢ Set.Icc (-R) R → F n p = 0)
    (hF_lim_supp : ∀ p : ℝ × ℝ, p ∉ Set.Icc (-R) R ×ˢ Set.Icc (-R) R → F_lim p = 0)
    (hl1 : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ →
      Tendsto (fun n ↦ ∫ p in K, |F n p - F_lim p|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, F n p) atTop
      (𝓝 (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, F_lim p)) := by
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let S : Set (ℝ × ℝ) := Set.Ioc (0 : ℝ) R ×ˢ Set.Icc (-R) R
  have hS_sub : S ⊆ Ω := fun _ hp ↦ ⟨hp.1.1, trivial⟩
  have hS_fin : volume S ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioc_lt_top.ne measure_Icc_lt_top.ne
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  let δ : ℝ := min (R / 2) (ε₀ / (4 * (2 * R + 1) * (C + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos hR) (div_pos hε₀ (by positivity))
  have hδ_le_R : δ ≤ R := (min_le_left _ _).trans (half_le_self hR.le)
  have hδ_bd : δ ≤ ε₀ / (4 * (2 * R + 1) * (C + 1)) := min_le_right _ _
  let K_lo : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) δ ×ˢ Set.Icc (-R) R
  let K_hi : Set (ℝ × ℝ) := Set.Icc δ R ×ˢ Set.Icc (-R) R
  have hK_lo_sub : K_lo ⊆ S := fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.le.trans hδ_le_R⟩, hp.2⟩
  have hK_hi_sub : K_hi ⊆ S := fun p hp ↦ ⟨⟨hδ_pos.trans_le hp.1.1, hp.1.2⟩, hp.2⟩
  have hK_lo_meas : MeasurableSet K_lo := measurableSet_Ioo.prod measurableSet_Icc
  have hK_hi_meas : MeasurableSet K_hi := measurableSet_Icc.prod measurableSet_Icc
  have hK_disj : Disjoint K_lo K_hi :=
    Set.disjoint_left.mpr fun p h1 h2 ↦ h1.1.2.not_ge h2.1.1
  have hK_union : K_lo ∪ K_hi = S := by
    ext ⟨t, x⟩; constructor
    · rintro (h | h)
      · exact hK_lo_sub h
      · exact hK_hi_sub h
    · intro h
      by_cases ht : t < δ
      · exact Or.inl ⟨⟨h.1.1, ht⟩, h.2⟩
      · exact Or.inr ⟨⟨not_lt.mp ht, h.1.2⟩, h.2⟩
  have hK_hi_comp : IsCompact K_hi := isCompact_Icc.prod isCompact_Icc
  have hK_hi_Ω : K_hi ⊆ Ω := hK_hi_sub.trans hS_sub
  have hi_strip : ∀ {G : ℝ × ℝ → ℝ}, AEStronglyMeasurable G (volume.restrict Ω) →
      (∀ᵐ p ∂volume.restrict Ω, |G p| ≤ C) → IntegrableOn G S volume := fun hm hbd ↦
    (integrableOn_const (C := C) hS_fin).mono' (hm.mono_set hS_sub)
      ((ae_restrict_of_ae_restrict_of_subset hS_sub hbd).mono fun _ hp ↦ Real.norm_eq_abs _ ▸ hp)
  have hi_lim_S : IntegrableOn F_lim S volume := hi_strip hF_lim_meas hF_lim_bd
  have hlo_vol : volume.real K_lo = δ * (2 * R) := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Icc,
      sub_zero, sub_neg_eq_add, ← two_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hδ_pos.le, ENNReal.toReal_ofReal (by linarith)]
  have hlo_le : ∀ {G : ℝ × ℝ → ℝ}, AEStronglyMeasurable G (volume.restrict Ω) →
      (∀ᵐ p ∂volume.restrict Ω, |G p| ≤ C) → |∫ p in K_lo, G p| ≤ C * (δ * (2 * R)) :=
    fun {G} hm hbd ↦ by
      have hi_lo : IntegrableOn G K_lo volume := (hi_strip hm hbd).mono_set hK_lo_sub
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
      have hfin_lo : volume K_lo ≠ ⊤ := ne_top_of_le_ne_top hS_fin (measure_mono hK_lo_sub)
      calc ∫ p in K_lo, ‖G p‖
        _ ≤ ∫ _ in K_lo, C := setIntegral_mono_ae_restrict hi_lo.norm (integrableOn_const hfin_lo)
            ((ae_restrict_of_ae_restrict_of_subset (hK_lo_sub.trans hS_sub) hbd).mono fun _ hp ↦
              (Real.norm_eq_abs _).trans_le hp)
        _ = volume.real K_lo * C := by rw [setIntegral_const, smul_eq_mul]
        _ = C * (δ * (2 * R)) := by rw [hlo_vol, mul_comm]
  have hCδ_lt : C * (δ * (2 * R)) < ε₀ / 4 := by
    have hmul1 : C * (δ * (2 * R)) ≤ (C + 1) * ((2 * R + 1) * δ) := by
      have h1 : δ * (2 * R) ≤ (2 * R + 1) * δ := by
        nlinarith [hδ_pos]
      exact mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    have hmul2 : (C + 1) * ((2 * R + 1) * δ) ≤ ε₀ / 4 := by
      have h2 := mul_le_mul_of_nonneg_left hδ_bd (by positivity : 0 ≤ (C + 1) * (2 * R + 1))
      refine h2.trans_eq' (by ring) |>.trans (le_of_eq ?_)
      have hne1 : (2 * R + 1 : ℝ) ≠ 0 := by positivity
      have hne2 : (C + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    have hstrict : C * (δ * (2 * R)) < (C + 1) * ((2 * R + 1) * δ) := by
      have hp1 : 0 < (2 * R + 1) * δ := by positivity
      nlinarith
    exact hstrict.trans_le hmul2
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hl1 K_hi hK_hi_comp hK_hi_Ω) (ε₀ / 2) (half_pos hε₀)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hi_n_S : IntegrableOn (F n) S volume := hi_strip (hF_meas n) (hF_bd n)
  rw [Real.dist_eq, setIntegral_Ioi_prod_eq_strip (hF_supp n),
    setIntegral_Ioi_prod_eq_strip hF_lim_supp]
  change |(∫ p in S, F n p) - ∫ p in S, F_lim p| < ε₀
  rw [← hK_union,
    setIntegral_union hK_disj hK_hi_meas (hi_n_S.mono_set hK_lo_sub) (hi_n_S.mono_set hK_hi_sub),
    setIntegral_union hK_disj hK_hi_meas (hi_lim_S.mono_set hK_lo_sub)
      (hi_lim_S.mono_set hK_hi_sub)]
  have hlo_n := hlo_le (hF_meas n) (hF_bd n)
  have hlo_l := hlo_le hF_lim_meas hF_lim_bd
  have hhi_lt : |(∫ p in K_hi, F n p) - ∫ p in K_hi, F_lim p| < ε₀ / 2 := by
    have hhi_i : (∫ p in K_hi, F n p) - ∫ p in K_hi, F_lim p =
        ∫ p in K_hi, (F n p - F_lim p) :=
      (integral_sub (hi_n_S.mono_set hK_hi_sub) (hi_lim_S.mono_set hK_hi_sub)).symm
    have hnorm : |∫ p in K_hi, (F n p - F_lim p)| ≤ ∫ p in K_hi, |F n p - F_lim p| :=
      Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hlt
    rw [hhi_i]
    exact hnorm.trans_lt hlt
  have hrew : ((∫ p in K_lo, F n p) + ∫ p in K_hi, F n p) -
      ((∫ p in K_lo, F_lim p) + ∫ p in K_hi, F_lim p) =
      (∫ p in K_lo, F n p) - (∫ p in K_lo, F_lim p) +
        ((∫ p in K_hi, F n p) - ∫ p in K_hi, F_lim p) := by ring
  rw [hrew]
  have htri : |(∫ p in K_lo, F n p) - (∫ p in K_lo, F_lim p) +
      ((∫ p in K_hi, F n p) - ∫ p in K_hi, F_lim p)| ≤
      |∫ p in K_lo, F n p| + |∫ p in K_lo, F_lim p| +
        |(∫ p in K_hi, F n p) - ∫ p in K_hi, F_lim p| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith

private lemma deriv_snd_eq_fderiv {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) := by
  have hg : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hd : HasDerivAt (fun y ↦ φ (p.1, y)) (fderiv ℝ φ p (0, 1)) p.2 :=
    ((hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 hg).congr_deriv (by simp)
  exact hd.deriv

private lemma deriv_fst_zero_of_outside_box {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {R : ℝ}
    (hR_supp : tsupport φ ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R) {p : ℝ × ℝ}
    (hp : p ∉ Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :
    deriv (fun s ↦ φ (s, p.2)) p.1 = 0 := by
  have hnp : p ∉ tsupport φ := fun hm ↦ hp (hR_supp hm)
  rw [deriv_fst_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp

private lemma deriv_snd_zero_of_outside_box {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {R : ℝ}
    (hR_supp : tsupport φ ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R) {p : ℝ × ℝ}
    (hp : p ∉ Set.Icc (-R) R ×ˢ Set.Icc (-R) R) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
  have hnp : p ∉ tsupport φ := fun hm ↦ hp (hR_supp hm)
  rw [deriv_snd_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hnp]; simp

/-- Step 3 ($\varepsilon_n \to 0^+$ limit passage) for general $C^2$ convex entropies: any
$L^1_{\mathrm{loc}}((0, +\infty) \times \mathbb{R})$ limit `ρ` of uniform-BV nonlocal traffic
solutions `ρSeq n` under `(A1)` satisfies the boundary-inclusive distributional entropy inequality
for every $C^2$ entropy `η` convex on `[0, +∞)`. -/
theorem nonlocalTraffic_limit_convex_entropy_ineq {ρJam δStar : ℝ} {v : ℝ → ℝ}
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
      Tendsto (fun n ↦ ∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0))
    {η : ℝ → ℝ} (hη : ContDiff ℝ 2 η) (hη'' : ∀ s ≥ 0, 0 ≤ deriv (deriv η) s)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hφ_nn : ∀ p : ℝ × ℝ, 0 ≤ φ p) :
    0 ≤ (∫ x : ℝ, η (ρ₀ x) * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          convexTrafficEntropyFlux v η (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) := by
  let Ω : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.univ
  let vExt : ℝ → ℝ := extTrafficVelocity ρJam v
  let WExt : ℝ → ℝ := convexAuxPotentialW vExt η
  let ψExt : ℝ → ℝ := convexTrafficEntropyFlux vExt η
  have hvExt_cd : ContDiff ℝ 1 vExt := contDiff_extTrafficVelocity hv
  have hvExt_nonpos : ∀ s ∈ Set.Icc 0 ρJam, deriv vExt s ≤ 0 := fun s _ ↦
    deriv_extTrafficVelocity_nonpos hv s
  have hη1 : ContDiff ℝ 1 η := hη.of_le (by norm_num)
  have hW_cd : ContDiff ℝ 1 WExt := by
    have hd : ∀ s : ℝ, HasDerivAt WExt (convexLegendreDefect η s * deriv vExt s) s := fun s ↦ by
      have hc : Continuous (fun r : ℝ ↦ convexLegendreDefect η r * deriv vExt r) :=
        ((continuous_id.mul (hη1.continuous_deriv le_rfl)).sub hη1.continuous).mul
          (hvExt_cd.continuous_deriv le_rfl)
      rw [show WExt = fun r ↦ ∫ a in (0 : ℝ)..r, convexLegendreDefect η a * deriv vExt a from rfl]
      exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
        (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt
    refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hd s).differentiableAt, ?_⟩
    rw [show deriv WExt = fun s ↦ convexLegendreDefect η s * deriv vExt s from
      funext fun s ↦ (hd s).deriv]
    exact ((continuous_id.mul (hη1.continuous_deriv le_rfl)).sub hη1.continuous).mul
      (hvExt_cd.continuous_deriv le_rfl)
  have hψ_cd : ContDiff ℝ 1 ψExt := by
    rw [show ψExt = fun r ↦ vExt r * η r - vExt 0 * η 0 + WExt r from
      funext (convexTrafficEntropyFlux_eq hvExt_cd hη)]
    exact ((hvExt_cd.mul hη1).sub contDiff_const).add hW_cd
  have hρSeq_Ω_meas : ∀ n, AEStronglyMeasurable (Function.uncurry (ρSeq n)) (volume.restrict Ω) :=
    fun n ↦ (hsol n).locallyIntegrableOn.aestronglyMeasurable
  have hρSeq_Ω_range : ∀ n, ∀ᵐ p ∂volume.restrict Ω, ρSeq n p.1 p.2 ∈ Set.Icc 0 ρJam := fun n ↦
    (hsol n).ae_mem_Icc_uncurry fun t ht ↦ hρSeq_range n t ht.le
  have hρ_Ω_range : ∀ᵐ p ∂volume.restrict Ω, ρ p.1 p.2 ∈ Set.Icc 0 ρJam :=
    ae_mem_Icc_of_tendsto_l1_loc hρSeq_Ω_meas hρSeq_Ω_range hρ_loc hl1
  have hqSeq_Ω_meas : ∀ n, AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2) (volume.restrict Ω) :=
    fun n ↦ aestronglyMeasurable_nonlocalTrafficAvg_uncurry (ε n) (hρSeq_Ω_meas n)
  have hqSeq_Ω_range : ∀ n, ∀ᵐ p ∂volume.restrict Ω,
      nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 ∈ Set.Icc 0 ρJam := fun n ↦ by
    filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with p hp
    exact nonlocalTrafficAvg_mem_Icc (hsol n).ε_pos
      ((hsol n).locallyIntegrable hp.1.out.le).aestronglyMeasurable
      (hρSeq_range n p.1 hp.1.out.le) p.2
  have hq_l1 := tendsto_nonlocalTrafficAvg_spacetime_l1_loc (fun n ↦ (hsol n).ε_pos) hε_lim hM
    (fun n t ht ↦ ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h_bv n t ht), h_bv n t ht⟩)
    hρSeq_Ω_meas hρ_loc.aestronglyMeasurable hl1
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_supp : tsupport φ ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := fun p hp ↦ by
    have hb := hR₀ hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs] at hb
    have hR_ge : R₀ ≤ R := (le_max_left R₀ 0).trans (by dsimp only [R]; linarith)
    exact ⟨abs_le.mp ((le_max_left _ _).trans (hb.trans hR_ge)),
      abs_le.mp ((le_max_right _ _).trans (hb.trans hR_ge))⟩
  have hdt_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ φ (s, p.2)) p.1) = fun p ↦ fderiv ℝ φ p (1, 0) from
      funext (deriv_fst_eq_fderiv hφ)]; fun_prop
  have hdx_c : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ φ (p.1, y)) p.2) = fun p ↦ fderiv ℝ φ p (0, 1) from
      funext (deriv_snd_eq_fderiv hφ)]; fun_prop
  obtain ⟨Mdt, hMdt⟩ := hsupp.isCompact.exists_bound_of_continuousOn hdt_c.continuousOn
  obtain ⟨Mdx, hMdx⟩ := hsupp.isCompact.exists_bound_of_continuousOn hdx_c.continuousOn
  let Cdt : ℝ := max Mdt 0
  let Cdx : ℝ := max Mdx 0
  have hdt_bd : ∀ p : ℝ × ℝ, |deriv (fun s ↦ φ (s, p.2)) p.1| ≤ Cdt := fun p ↦ by
    by_cases hp : p ∈ tsupport φ
    · exact (Real.norm_eq_abs _ ▸ hMdt p hp).trans (le_max_left Mdt 0)
    · rw [deriv_fst_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hp]
      simp [Cdt]
  have hdx_bd : ∀ p : ℝ × ℝ, |deriv (fun y ↦ φ (p.1, y)) p.2| ≤ Cdx := fun p ↦ by
    by_cases hp : p ∈ tsupport φ
    · exact (Real.norm_eq_abs _ ▸ hMdx p hp).trans (le_max_left Mdx 0)
    · rw [deriv_snd_eq_fderiv hφ p, fderiv_eq_zero_of_notMem_tsupport hp]
      simp [Cdx]
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hη1.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hvExt_cd.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hW_cd.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hψ_cd.continuous.continuousOn (s := Set.Icc 0 ρJam)
  obtain ⟨Lη, hLη⟩ := exists_lipschitzOnWith_of_contDiff hη1 0 ρJam
  obtain ⟨Lv, hLv⟩ := exists_lipschitzOnWith_of_contDiff hvExt_cd 0 ρJam
  obtain ⟨LW, hLW⟩ := exists_lipschitzOnWith_of_contDiff hW_cd 0 ρJam
  obtain ⟨Lψ, hLψ⟩ := exists_lipschitzOnWith_of_contDiff hψ_cd 0 ρJam
  let F_rem : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    (η (ρSeq n p.1 p.2) * (vExt (ρSeq n p.1 p.2) -
        vExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2)) +
      (WExt (ρSeq n p.1 p.2) - WExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2))) *
      deriv (fun y ↦ φ (p.1, y)) p.2
  let C_rem : ℝ := (2 * max Mη 0 * max Mv 0 + 2 * max MW 0) * Cdx
  have hC_rem_nn : 0 ≤ C_rem := by dsimp only [C_rem, Cdx]; positivity
  have hF_rem_lim : Tendsto (fun n ↦ ∫ p in Ω, F_rem n p) atTop (𝓝 0) := by
    rw [← show (∫ _ in Ω, (0 : ℝ)) = 0 from integral_zero (ℝ × ℝ) ℝ]
    refine tendsto_setIntegral_Ioi_prod_of_l1_loc hC_rem_nn hR_pos (fun n ↦ ?_)
      aestronglyMeasurable_const (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ by simp [hC_rem_nn])
      (fun n p hp ↦ by
        dsimp only [F_rem]; rw [deriv_snd_zero_of_outside_box hφ hR_supp hp, mul_zero])
      (fun _ _ ↦ rfl) (fun K hK hK_sub ↦ ?_)
    · exact (((hη1.continuous.comp_aestronglyMeasurable (hρSeq_Ω_meas n)).mul
        ((hvExt_cd.continuous.comp_aestronglyMeasurable (hρSeq_Ω_meas n)).sub
          (hvExt_cd.continuous.comp_aestronglyMeasurable (hqSeq_Ω_meas n)))).add
        ((hW_cd.continuous.comp_aestronglyMeasurable (hρSeq_Ω_meas n)).sub
          (hW_cd.continuous.comp_aestronglyMeasurable (hqSeq_Ω_meas n)))).mul
        hdx_c.aestronglyMeasurable
    · filter_upwards [hρSeq_Ω_range n, hqSeq_Ω_range n] with p hpρ hpq
      dsimp only [F_rem, C_rem]
      rw [abs_mul]
      have h1 : |η (ρSeq n p.1 p.2)| ≤ max Mη 0 :=
        (Real.norm_eq_abs _ ▸ hMη _ hpρ).trans (le_max_left Mη 0)
      have h2 : |vExt (ρSeq n p.1 p.2) -
          vExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2)| ≤ 2 * max Mv 0 :=
        (abs_sub _ _).trans (by
          linarith [(Real.norm_eq_abs _ ▸ hMv _ hpρ).trans (le_max_left Mv 0),
            (Real.norm_eq_abs _ ▸ hMv _ hpq).trans (le_max_left Mv 0)])
      have h3 : |WExt (ρSeq n p.1 p.2) -
          WExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2)| ≤ 2 * max MW 0 :=
        (abs_sub _ _).trans (by
          linarith [(Real.norm_eq_abs _ ▸ hMW _ hpρ).trans (le_max_left MW 0),
            (Real.norm_eq_abs _ ▸ hMW _ hpq).trans (le_max_left MW 0)])
      have h12 : |η (ρSeq n p.1 p.2) * (vExt (ρSeq n p.1 p.2) -
          vExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2))| ≤ 2 * max Mη 0 * max Mv 0 := by
        rw [abs_mul]
        exact (mul_le_mul h1 h2 (abs_nonneg _) (le_max_right Mη 0)).trans_eq (by ring)
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add h12 h3)) (hdx_bd p) (abs_nonneg _)
        (by positivity)
    · let K_const : ℝ := (max Mη 0 * (Lv : ℝ) + (LW : ℝ)) * Cdx
      have hK_const_nn : 0 ≤ K_const := by dsimp only [K_const, Cdx]; positivity
      have hupper : Tendsto (fun n ↦ K_const *
          ((∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|) +
            ∫ p in K, |nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 - ρ p.1 p.2|))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := K_const)).mul
          ((hl1 K hK hK_sub).add (hq_l1 K hK hK_sub))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun n ↦ ?_
      have hfinite : volume K ≠ ⊤ := hK.measure_lt_top.ne
      have hi1 : IntegrableOn (fun p : ℝ × ℝ ↦ |ρSeq n p.1 p.2 - ρ p.1 p.2|) K volume := by
        have hi_n : IntegrableOn (Function.uncurry (ρSeq n)) K volume :=
          (integrableOn_const (C := ρJam) hfinite).mono' ((hρSeq_Ω_meas n).mono_set hK_sub)
            ((ae_restrict_of_ae_restrict_of_subset hK_sub (hρSeq_Ω_range n)).mono fun _ hp ↦ by
              rw [Function.uncurry_apply_pair, Real.norm_of_nonneg hp.1]; exact hp.2)
        exact (hi_n.sub (hρ_loc.integrableOn_compact_subset hK_sub hK)).abs
      have hi2 : IntegrableOn
          (fun p : ℝ × ℝ ↦ |nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 - ρ p.1 p.2|) K volume := by
        have hi_q : IntegrableOn
            (fun p : ℝ × ℝ ↦ nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2) K volume :=
          (integrableOn_const (C := ρJam) hfinite).mono' ((hqSeq_Ω_meas n).mono_set hK_sub)
            ((ae_restrict_of_ae_restrict_of_subset hK_sub (hqSeq_Ω_range n)).mono fun _ hp ↦ by
              rw [Real.norm_of_nonneg hp.1]; exact hp.2)
        exact (hi_q.sub (hρ_loc.integrableOn_compact_subset hK_sub hK)).abs
      have hi_remK : IntegrableOn (fun p : ℝ × ℝ ↦ |F_rem n p - 0|) K volume := by
        refine (integrableOn_const (C := C_rem) hfinite).mono' ?_ ?_
        · exact ((continuous_abs.comp_aestronglyMeasurable
            (((((hη1.continuous.comp_aestronglyMeasurable (hρSeq_Ω_meas n)).mul
              ((hvExt_cd.continuous.comp_aestronglyMeasurable (hρSeq_Ω_meas n)).sub
                (hvExt_cd.continuous.comp_aestronglyMeasurable (hqSeq_Ω_meas n)))).add
              ((hW_cd.continuous.comp_aestronglyMeasurable (hρSeq_Ω_meas n)).sub
                (hW_cd.continuous.comp_aestronglyMeasurable (hqSeq_Ω_meas n)))).mul
              hdx_c.aestronglyMeasurable).sub aestronglyMeasurable_const)).mono_set hK_sub)
        · filter_upwards [ae_restrict_of_ae_restrict_of_subset hK_sub (hρSeq_Ω_range n),
            ae_restrict_of_ae_restrict_of_subset hK_sub (hqSeq_Ω_range n)] with p hpρ hpq
          rw [sub_zero, Real.norm_eq_abs, abs_abs]
          dsimp only [F_rem, C_rem]
          rw [abs_mul]
          have h1 : |η (ρSeq n p.1 p.2)| ≤ max Mη 0 :=
            (Real.norm_eq_abs _ ▸ hMη _ hpρ).trans (le_max_left Mη 0)
          have h2 : |vExt (ρSeq n p.1 p.2) -
              vExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2)| ≤ 2 * max Mv 0 :=
            (abs_sub _ _).trans (by
              linarith [(Real.norm_eq_abs _ ▸ hMv _ hpρ).trans (le_max_left Mv 0),
                (Real.norm_eq_abs _ ▸ hMv _ hpq).trans (le_max_left Mv 0)])
          have h3 : |WExt (ρSeq n p.1 p.2) -
              WExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2)| ≤ 2 * max MW 0 :=
            (abs_sub _ _).trans (by
              linarith [(Real.norm_eq_abs _ ▸ hMW _ hpρ).trans (le_max_left MW 0),
                (Real.norm_eq_abs _ ▸ hMW _ hpq).trans (le_max_left MW 0)])
          have h12 : |η (ρSeq n p.1 p.2) * (vExt (ρSeq n p.1 p.2) -
              vExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2))| ≤ 2 * max Mη 0 * max Mv 0 := by
            rw [abs_mul]
            exact (mul_le_mul h1 h2 (abs_nonneg _) (le_max_right Mη 0)).trans_eq (by ring)
          exact mul_le_mul ((abs_add_le _ _).trans (add_le_add h12 h3)) (hdx_bd p) (abs_nonneg _)
            (by positivity)
      have hmono := setIntegral_mono_ae_restrict hi_remK ((hi1.add hi2).const_mul K_const) ?_
      · simp only [Pi.add_apply] at hmono
        rw [integral_const_mul, integral_add hi1 hi2] at hmono
        exact hmono
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hK_sub (hρSeq_Ω_range n),
          ae_restrict_of_ae_restrict_of_subset hK_sub (hqSeq_Ω_range n)] with p hpρ hpq
        rw [sub_zero]
        dsimp only [F_rem, K_const]
        rw [abs_mul]
        have hv_d := hLv.dist_le_mul _ hpρ _ hpq
        rw [Real.dist_eq, Real.dist_eq] at hv_d
        have hW_d := hLW.dist_le_mul _ hpρ _ hpq
        rw [Real.dist_eq, Real.dist_eq] at hW_d
        have hq_tri : |ρSeq n p.1 p.2 - nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2| ≤
            |ρSeq n p.1 p.2 - ρ p.1 p.2| +
              |nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 - ρ p.1 p.2| := by
          rw [show ρSeq n p.1 p.2 - nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 =
              (ρSeq n p.1 p.2 - ρ p.1 p.2) -
                (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 - ρ p.1 p.2) by ring]
          exact abs_sub _ _
        have h1 : |η (ρSeq n p.1 p.2)| ≤ max Mη 0 :=
          (Real.norm_eq_abs _ ▸ hMη _ hpρ).trans (le_max_left Mη 0)
        have hsum : |η (ρSeq n p.1 p.2) * (vExt (ρSeq n p.1 p.2) -
            vExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2)) +
            (WExt (ρSeq n p.1 p.2) - WExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2))| ≤
            (max Mη 0 * (Lv : ℝ) + (LW : ℝ)) *
              (|ρSeq n p.1 p.2 - ρ p.1 p.2| +
                |nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 - ρ p.1 p.2|) := by
          have ha1 : |η (ρSeq n p.1 p.2) * (vExt (ρSeq n p.1 p.2) -
              vExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2))| ≤
              max Mη 0 * ((Lv : ℝ) *
                |ρSeq n p.1 p.2 - nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2|) := by
            rw [abs_mul]
            exact mul_le_mul h1 hv_d (abs_nonneg _) (le_max_right Mη 0)
          calc |η (ρSeq n p.1 p.2) * (vExt (ρSeq n p.1 p.2) -
                vExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2)) +
                (WExt (ρSeq n p.1 p.2) - WExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2))|
              ≤ (max Mη 0 * (Lv : ℝ) + (LW : ℝ)) *
                  |ρSeq n p.1 p.2 - nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2| := by
                linarith [abs_add_le
                  (η (ρSeq n p.1 p.2) * (vExt (ρSeq n p.1 p.2) -
                    vExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2)))
                  (WExt (ρSeq n p.1 p.2) - WExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2))]
            _ ≤ (max Mη 0 * (Lv : ℝ) + (LW : ℝ)) * (|ρSeq n p.1 p.2 - ρ p.1 p.2| +
                  |nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 - ρ p.1 p.2|) :=
                mul_le_mul_of_nonneg_left hq_tri (by positivity)
        calc |η (ρSeq n p.1 p.2) * (vExt (ρSeq n p.1 p.2) -
              vExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2)) +
              (WExt (ρSeq n p.1 p.2) - WExt (nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2))| *
              |deriv (fun y ↦ φ (p.1, y)) p.2|
            ≤ ((max Mη 0 * (Lv : ℝ) + (LW : ℝ)) * (|ρSeq n p.1 p.2 - ρ p.1 p.2| +
                |nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 - ρ p.1 p.2|)) * Cdx :=
              mul_le_mul hsum (hdx_bd p) (abs_nonneg _) (by positivity)
          _ = (max Mη 0 * (Lv : ℝ) + (LW : ℝ)) * Cdx *
                (|ρSeq n p.1 p.2 - ρ p.1 p.2| +
                  |nonlocalTrafficAvg (ε n) (ρSeq n p.1) p.2 - ρ p.1 p.2|) := by ring
  let F_lhs : ℕ → ℝ × ℝ → ℝ := fun n p ↦
    η (ρSeq n p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
      ψExt (ρSeq n p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2
  let F_lhs_lim : ℝ × ℝ → ℝ := fun p ↦
    η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
      ψExt (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2
  let C_lhs : ℝ := max Mη 0 * Cdt + max Mψ 0 * Cdx
  have hC_lhs_nn : 0 ≤ C_lhs := by dsimp only [C_lhs, Cdt, Cdx]; positivity
  have hF_lhs_lim : Tendsto (fun n ↦ ∫ p in Ω, F_lhs n p) atTop (𝓝 (∫ p in Ω, F_lhs_lim p)) := by
    refine tendsto_setIntegral_Ioi_prod_of_l1_loc hC_lhs_nn hR_pos (fun n ↦ ?_) ?_ (fun n ↦ ?_) ?_
      (fun n p hp ↦ ?_) (fun p hp ↦ ?_) (fun K hK hK_sub ↦ ?_)
    · exact ((hη1.continuous.comp_aestronglyMeasurable (hρSeq_Ω_meas n)).mul
        hdt_c.aestronglyMeasurable).add
        ((hψ_cd.continuous.comp_aestronglyMeasurable (hρSeq_Ω_meas n)).mul
          hdx_c.aestronglyMeasurable)
    · exact ((hη1.continuous.comp_aestronglyMeasurable hρ_loc.aestronglyMeasurable).mul
        hdt_c.aestronglyMeasurable).add
        ((hψ_cd.continuous.comp_aestronglyMeasurable hρ_loc.aestronglyMeasurable).mul
          hdx_c.aestronglyMeasurable)
    · filter_upwards [hρSeq_Ω_range n] with p hpρ
      dsimp only [F_lhs, C_lhs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMη _ hpρ).trans (le_max_left Mη 0)) (hdt_bd p)
          (abs_nonneg _) (le_max_right Mη 0)
      · rw [abs_mul]
        exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMψ _ hpρ).trans (le_max_left Mψ 0)) (hdx_bd p)
          (abs_nonneg _) (le_max_right Mψ 0)
    · filter_upwards [hρ_Ω_range] with p hpρ
      dsimp only [F_lhs_lim, C_lhs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMη _ hpρ).trans (le_max_left Mη 0)) (hdt_bd p)
          (abs_nonneg _) (le_max_right Mη 0)
      · rw [abs_mul]
        exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMψ _ hpρ).trans (le_max_left Mψ 0)) (hdx_bd p)
          (abs_nonneg _) (le_max_right Mψ 0)
    · dsimp only [F_lhs]
      rw [deriv_fst_zero_of_outside_box hφ hR_supp hp,
        deriv_snd_zero_of_outside_box hφ hR_supp hp]
      ring
    · dsimp only [F_lhs_lim]
      rw [deriv_fst_zero_of_outside_box hφ hR_supp hp,
        deriv_snd_zero_of_outside_box hφ hR_supp hp]
      ring
    · let K_c : ℝ := (Lη : ℝ) * Cdt + (Lψ : ℝ) * Cdx
      have hupper : Tendsto (fun n ↦ K_c * ∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|)
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := K_c)).mul (hl1 K hK hK_sub)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) fun n ↦ ?_
      have hfinite : volume K ≠ ⊤ := hK.measure_lt_top.ne
      have hi1 : IntegrableOn (fun p : ℝ × ℝ ↦ |ρSeq n p.1 p.2 - ρ p.1 p.2|) K volume := by
        have hi_n : IntegrableOn (Function.uncurry (ρSeq n)) K volume :=
          (integrableOn_const (C := ρJam) hfinite).mono' ((hρSeq_Ω_meas n).mono_set hK_sub)
            ((ae_restrict_of_ae_restrict_of_subset hK_sub (hρSeq_Ω_range n)).mono fun _ hp ↦ by
              rw [Function.uncurry_apply_pair, Real.norm_of_nonneg hp.1]; exact hp.2)
        exact (hi_n.sub (hρ_loc.integrableOn_compact_subset hK_sub hK)).abs
      have hi_diff : IntegrableOn (fun p : ℝ × ℝ ↦ |F_lhs n p - F_lhs_lim p|) K volume := by
        refine (integrableOn_const (C := 2 * C_lhs) hfinite).mono' ?_ ?_
        · exact ((continuous_abs.comp_aestronglyMeasurable
            ((((hη1.continuous.comp_aestronglyMeasurable (hρSeq_Ω_meas n)).mul
              hdt_c.aestronglyMeasurable).add
              ((hψ_cd.continuous.comp_aestronglyMeasurable (hρSeq_Ω_meas n)).mul
                hdx_c.aestronglyMeasurable)).sub
              (((hη1.continuous.comp_aestronglyMeasurable hρ_loc.aestronglyMeasurable).mul
                hdt_c.aestronglyMeasurable).add
                ((hψ_cd.continuous.comp_aestronglyMeasurable hρ_loc.aestronglyMeasurable).mul
                  hdx_c.aestronglyMeasurable)))).mono_set hK_sub)
        · filter_upwards [ae_restrict_of_ae_restrict_of_subset hK_sub (hρSeq_Ω_range n),
            ae_restrict_of_ae_restrict_of_subset hK_sub hρ_Ω_range] with p hpρn hpρ
          rw [Real.norm_eq_abs, abs_abs]
          have hb1 : |F_lhs n p| ≤ C_lhs := by
            dsimp only [F_lhs, C_lhs]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMη _ hpρn).trans (le_max_left Mη 0))
                (hdt_bd p) (abs_nonneg _) (le_max_right Mη 0)
            · rw [abs_mul]
              exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMψ _ hpρn).trans (le_max_left Mψ 0))
                (hdx_bd p) (abs_nonneg _) (le_max_right Mψ 0)
          have hb2 : |F_lhs_lim p| ≤ C_lhs := by
            dsimp only [F_lhs_lim, C_lhs]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]
              exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMη _ hpρ).trans (le_max_left Mη 0))
                (hdt_bd p) (abs_nonneg _) (le_max_right Mη 0)
            · rw [abs_mul]
              exact mul_le_mul ((Real.norm_eq_abs _ ▸ hMψ _ hpρ).trans (le_max_left Mψ 0))
                (hdx_bd p) (abs_nonneg _) (le_max_right Mψ 0)
          exact (abs_sub _ _).trans (by linarith)
      have hmono := setIntegral_mono_ae_restrict hi_diff (hi1.const_mul K_c) ?_
      · rw [integral_const_mul] at hmono; exact hmono
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset hK_sub (hρSeq_Ω_range n),
          ae_restrict_of_ae_restrict_of_subset hK_sub hρ_Ω_range] with p hpρn hpρ
        dsimp only [F_lhs, F_lhs_lim, K_c]
        have hη_d := hLη.dist_le_mul _ hpρn _ hpρ
        rw [Real.dist_eq, Real.dist_eq] at hη_d
        have hψ_d := hLψ.dist_le_mul _ hpρn _ hpρ
        rw [Real.dist_eq, Real.dist_eq] at hψ_d
        rw [show (η (ρSeq n p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
            ψExt (ρSeq n p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) -
            (η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
              ψExt (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) =
            (η (ρSeq n p.1 p.2) - η (ρ p.1 p.2)) * deriv (fun s ↦ φ (s, p.2)) p.1 +
              (ψExt (ρSeq n p.1 p.2) - ψExt (ρ p.1 p.2)) * deriv (fun y ↦ φ (p.1, y)) p.2 by
          ring]
        have ha1 : |(η (ρSeq n p.1 p.2) - η (ρ p.1 p.2)) * deriv (fun s ↦ φ (s, p.2)) p.1| ≤
            (Lη : ℝ) * Cdt * |ρSeq n p.1 p.2 - ρ p.1 p.2| := by
          rw [abs_mul]
          exact (mul_le_mul hη_d (hdt_bd p) (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have ha2 : |(ψExt (ρSeq n p.1 p.2) - ψExt (ρ p.1 p.2)) *
            deriv (fun y ↦ φ (p.1, y)) p.2| ≤
            (Lψ : ℝ) * Cdx * |ρSeq n p.1 p.2 - ρ p.1 p.2| := by
          rw [abs_mul]
          exact (mul_le_mul hψ_d (hdx_bd p) (abs_nonneg _) (by positivity)).trans_eq (by ring)
        calc |(η (ρSeq n p.1 p.2) - η (ρ p.1 p.2)) * deriv (fun s ↦ φ (s, p.2)) p.1 +
              (ψExt (ρSeq n p.1 p.2) - ψExt (ρ p.1 p.2)) * deriv (fun y ↦ φ (p.1, y)) p.2|
            ≤ (Lη : ℝ) * Cdt * |ρSeq n p.1 p.2 - ρ p.1 p.2| +
                (Lψ : ℝ) * Cdx * |ρSeq n p.1 p.2 - ρ p.1 p.2| :=
              (abs_add_le _ _).trans (add_le_add ha1 ha2)
          _ = ((Lη : ℝ) * Cdt + (Lψ : ℝ) * Cdx) * |ρSeq n p.1 p.2 - ρ p.1 p.2| := by ring
  have hstep : ∀ n : ℕ, ∫ p in Ω, F_rem n p ≤ (∫ x : ℝ, η (ρ₀ x) * φ (0, x)) +
      ∫ p in Ω, F_lhs n p := fun n ↦
    nonlocalTraffic_convex_entropy_ineq hv.ρJam_pos hvExt_cd hvExt_nonpos
      ((isNonlocalTrafficSolution_extTrafficVelocity_iff (hρSeq_range n)).mpr (hsol n))
      hρ₀_meas hρ₀_range (hρSeq_range n) hη hη'' hφ hsupp hφ_nn
  have hlim_ineq : 0 ≤ (∫ x : ℝ, η (ρ₀ x) * φ (0, x)) + ∫ p in Ω, F_lhs_lim p :=
    le_of_tendsto_of_tendsto hF_rem_lim (tendsto_const_nhds.add hF_lhs_lim)
      (Filter.Eventually.of_forall hstep)
  have hcongr_Ω : (fun p : ℝ × ℝ ↦ F_lhs_lim p) =ᵐ[volume.restrict Ω]
      fun p ↦ η (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
        convexTrafficEntropyFlux v η (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2 := by
    filter_upwards [hρ_Ω_range] with p hp
    dsimp only [F_lhs_lim, ψExt]
    rw [convexTrafficEntropyFlux_extTrafficVelocity_eq_on_Icc hv η hp]
  rw [integral_congr_ae hcongr_Ω] at hlim_ineq
  exact hlim_ineq

/-- Step 3 quadratic entropy limit inequality (boundary-inclusive): for any admissible velocity
`v`, uniform-BV sequence `ρSeq n` of nonlocal traffic solutions converging in
$L^1_{\mathrm{loc}}((0, +\infty) \times \mathbb{R})$ to `ρ`, and non-negative $C^1_c$ test
function `φ`, the limit `ρ` dissipates `(quadraticTrafficEntropy, quadraticTrafficEntropyFlux v)` up
to $t = 0$. -/
theorem nonlocalTraffic_limit_quadratic_entropy_ineq {ρJam δStar : ℝ} {v : ℝ → ℝ}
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
      Tendsto (fun n ↦ ∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0))
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hφ_nn : ∀ p : ℝ × ℝ, 0 ≤ φ p) :
    0 ≤ (∫ x : ℝ, quadraticTrafficEntropy (ρ₀ x) * φ (0, x)) +
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        (quadraticTrafficEntropy (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
          quadraticTrafficEntropyFlux v (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) := by
  have hη'' : ∀ s ≥ 0, 0 ≤ deriv (deriv quadraticTrafficEntropy) s := fun s _ ↦ by
    have hd1 : deriv quadraticTrafficEntropy = id := funext fun r ↦
      (hasDerivAt_quadraticTrafficEntropy r).deriv
    rw [hd1, deriv_id]
    exact zero_le_one
  have hlim := nonlocalTraffic_limit_convex_entropy_ineq hv hε_lim hρ₀_meas hρ₀_range hsol
    hρSeq_range hM h_bv hρ_loc hl1 contDiff_quadraticTrafficEntropy hη'' hφ hsupp hφ_nn
  simpa only [convexTrafficEntropyFlux_quadraticTrafficEntropy] using hlim

/-- Interior Step 3 quadratic entropy inequality matching the displayed inequality
`0 ≤ ∬ (η(ρ) ∂_t φ + ψ(ρ) ∂_x φ)` in Section 2 Step 3 of Bressan–Shen (2020) for test functions
supported in `(0, +∞) × ℝ`. -/
theorem nonlocalTraffic_limit_quadratic_entropy_ineq_interior {ρJam δStar : ℝ} {v : ℝ → ℝ}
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
      Tendsto (fun n ↦ ∫ p in K, |ρSeq n p.1 p.2 - ρ p.1 p.2|) atTop (𝓝 0))
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hsupp_int : tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) (hφ_nn : ∀ p : ℝ × ℝ, 0 ≤ φ p) :
    0 ≤ ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      (quadraticTrafficEntropy (ρ p.1 p.2) * deriv (fun s ↦ φ (s, p.2)) p.1 +
        quadraticTrafficEntropyFlux v (ρ p.1 p.2) * deriv (fun y ↦ φ (p.1, y)) p.2) := by
  have hlim := nonlocalTraffic_limit_quadratic_entropy_ineq hv hε_lim hρ₀_meas hρ₀_range hsol
    hρSeq_range hM h_bv hρ_loc hl1 hφ hsupp hφ_nn
  have h0 : ∫ x : ℝ, quadraticTrafficEntropy (ρ₀ x) * φ (0, x) = 0 := by
    have hzero : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦
      eq_zero_of_notMem_tsupport fun hm ↦ lt_irrefl (0 : ℝ) (hsupp_int hm).1
    simp [hzero]
  rwa [h0, zero_add] at hlim

end StepThreeLimitPassage

end Papers.arxiv_2011_05430
